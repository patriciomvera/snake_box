import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s40706 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8389566573) (lf 57349) (lf 57349)) (node (lf 10671579275) (lf 6862972500923845558288) (lf 10671579275) (lf 10671579275)) (node (lf 12819292327) (lf 1004392886386851854) (lf 12819292327) (lf 12819292327)) (node (lf 15101272217) (lf 6272640659568023879692) (lf 15101272217) (lf 15101272217))) (node (node (lf 79790579942186610048679940) (lf 3473695) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 88859811084653856798556166) (lf 14227767324) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 105015911243935) (lf 1044951123033391140) (lf 105015911243935) (lf 105015911243935)) (node (lf 942183) (lf 87970862989332) (lf 942183) (lf 942183))) (node (node (lf 113809185431691) (lf 3440975) (lf 113809185431691) (lf 113809185431691)) (node (lf 130303739125901) (lf 123156845821996) (lf 130303739125901) (lf 130303739125901)) (node (lf 1044945627757707400) (lf 1071979319612260414) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 136904835915977) (lf 1071961175657136190) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 46732801122323) (lf 3506559) (lf 46732801122323) (lf 46732801122323)) (node (lf 26941055115281) (lf 116561923440716) (lf 26941055115281) (lf 26941055115281)) (node (lf 696403) (lf 8707610875103090622472) (lf 696403) (lf 696403)) (node (lf 16577896691) (lf 8707718980185845383210) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 1335431) (lf 9408965512754617893054) (lf 1335431) (lf 1335431)) (node (lf 105014166282395) (lf 10200776728) (lf 105014166282395) (lf 105014166282395)) (node (lf 16644472984) (lf 1071979316391034894) (lf 16644472984) (lf 16644472984)) (node (lf 2056413) (lf 8560081960708442816524) (lf 2056413) (lf 2056413))) (node (node (lf 1138699) (lf 3244331) (lf 1138699) (lf 1138699)) (node (lf 57727112241161) (lf 783713204902936606) (lf 57727112241161) (lf 57727112241161)) (node (lf 1613893) (lf 116009617457190) (lf 1613893) (lf 1613893)) (node (lf 1990851) (lf 9002893894868871446548) (lf 1990851) (lf 1990851))) (node (node (lf 7600842263877932630150) (lf 3440987) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 34637904994343) (lf 109962840309806) (lf 34637904994343) (lf 34637904994343)) (node (lf 59928820162573) (lf 1099009165123027054) (lf 59928820162573) (lf 59928820162573)) (node (lf 16846250155) (lf 747687703466000420) (lf 16846250155) (lf 16846250155))) (node (node (lf 117110136283269) (lf 139651063988252) (lf 117110136283269) (lf 117110136283269)) (node (lf 92487031319406406267060242) (lf 139653010145376) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 8117540287063797563540) (lf 8560145008904202862600) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 136905641320661) (lf 8707908134668730171440) (lf 136905641320661) (lf 136905641320661)))) (node (node (node (lf 4630683653) (lf 3227913) (lf 4630683653) (lf 4630683653)) (node (lf 123156108132496) (lf 10201563160) (lf 123156108132496) (lf 123156108132496)) (node (lf 1126004372998013082) (lf 1062965520469164052) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6510321693) (lf 8781695091172493295628) (lf 6510321693) (lf 6510321693))) (node (node (lf 42333143965709) (lf 3309875) (lf 42333143965709) (lf 42333143965709)) (node (lf 129204227498123) (lf 11677319208) (lf 129204227498123) (lf 129204227498123)) (node (lf 8412634141899923931268) (lf 1044951123436044330) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443580645) (lf 882796797167697958) (lf 16443580645) (lf 16443580645))) (node (node (lf 10035389073414974177288) (lf 3178861) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 91277957880799342247591950) (lf 123157382692916) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 990904631520952460) (lf 6493893499862860808200) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1957999) (lf 9002803831672416895012) (lf 1957999) (lf 1957999))) (node (node (lf 10671546515) (lf 13087752250) (lf 10671546515) (lf 10671546515)) (node (lf 1482805) (lf 950363984107126792) (lf 1482805) (lf 1482805)) (node (lf 1777875) (lf 6493893502061884063756) (lf 1777875) (lf 1777875)) (lf 16712130803))) (node (node (node (lf 2617368583) (lf 3227925) (lf 2617368583) (lf 2617368583)) (node (lf 88255274414894044227608610) (lf 954857684640038940) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1564735) (lf 14966587472) (lf 1564735) (lf 1564735)) (node (lf 1827023) (lf 855761999895183374) (lf 1827023) (lf 1827023))) (node (node (lf 7527046280383705464964) (lf 3178821) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7315234859) (lf 109959484866600) (lf 7315234859) (lf 7315234859)) (node (lf 57729796874309) (lf 1099000916437008432) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257863) (lf 855780696961564720) (lf 15638257863) (lf 15638257863))) (node (node (lf 792713258540826760) (lf 3309941) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 105015105904783) (lf 112162668904506) (lf 105015105904783) (lf 105015105904783)) (node (lf 1071978770998051014) (lf 1071944681372106760) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 140203773452463) (lf 7010555472807673069606) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 88520954929289) (lf 17047249022) (lf 88520954929289) (lf 88520954929289)) (node (lf 134702322573461) (lf 1004392886252634124) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510288981) (lf 855771899526365196) (lf 6510288981) (lf 6510288981)) (lf 16712114393)))) (node (node (node (node (lf 90119) (lf 2089087) (lf 90119) (lf 90119)) (node (lf 837756402512576650) (lf 102264245534736) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 16577388711) (lf 1004396184921784334) (lf 16577388711) (lf 16577388711)) (node (lf 778333) (lf 6494019602851450667020) (lf 778333) (lf 778333))) (node (node (lf 110510650499207) (lf 3195173) (lf 110510650499207) (lf 110510650499207)) (node (lf 127005875364007) (lf 17046683676) (lf 127005875364007) (lf 127005875364007)) (node (lf 140200551833775) (lf 1071972720797663268) (lf 140200551833775) (lf 140200551833775)) (node (lf 1892581) (lf 6567779561946705330196) (lf 1892581) (lf 1892581))) (node (node (lf 96217938927759) (lf 3244369) (lf 96217938927759) (lf 96217938927759)) (node (lf 130303739076749) (lf 7822320301741961707564) (lf 130303739076749) (lf 130303739076749)) (node (lf 1663051) (lf 1062965523690389572) (lf 1663051) (lf 1663051)) (node (lf 1117020816129425608) (lf 1062957274937262148) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 46732801155093) (lf 3244417) (lf 46732801155093) (lf 46732801155093)) (node (lf 1369121227842879504) (lf 139651667968076) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1728659) (lf 765686708812726280) (lf 1728659) (lf 1728659)) (node (lf 16846315699) (lf 1044928579018293290) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 1597579) (lf 8389599329) (lf 1597579) (lf 1597579)) (node (lf 105014031999119) (lf 954846689523728408) (lf 105014031999119) (lf 105014031999119)) (node (lf 3959840811) (lf 950349691261059092) (lf 3959840811) (lf 3959840811)) (node (lf 1826971) (lf 8560090967907697573900) (lf 1826971) (lf 1826971))) (node (node (lf 9597722763) (lf 3457327) (lf 9597722763) (lf 9597722763)) (node (lf 57727649128457) (lf 100066161770526) (lf 57727649128457) (lf 57727649128457)) (node (lf 97926681115941660810297348) (lf 1062972118746890278) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876069) (lf 765702107344224292) (lf 1876069) (lf 1876069))) (node (node (lf 1187857) (lf 3408225) (lf 1187857) (lf 1187857)) (node (lf 61027123601455) (lf 123156980039726) (lf 61027123601455) (lf 61027123601455)) (node (lf 100344237589254090412032012) (lf 6272523563778688778248) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68726792233005) (lf 6494019616045590200356) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7822230218758660702340) (lf 13087637548) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 102816485367955) (lf 7822338331533634011208) (lf 102816485367955) (lf 102816485367955)) (node (lf 729171) (lf 8707745983091911983112) (lf 729171) (lf 729171)) (node (lf 136905641205941) (lf 1044939574134571070) (lf 136905641205941) (lf 136905641205941)))) (node (node (node (lf 11074084997) (lf 3195149) (lf 11074084997) (lf 11074084997)) (node (lf 319523) (lf 774706000279355420) (lf 319523) (lf 319523)) (node (lf 8389091381) (lf 122606553661476) (lf 8389091381) (lf 8389091381)) (node (lf 8389369933) (lf 666610815545278478) (lf 8389369933) (lf 8389369933))) (node (node (lf 81000834017446539126980612) (lf 3424567) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8633913991695816810658) (lf 954862082686615592) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 5302198343) (lf 1098994318964588586) (lf 5302198343) (lf 5302198343)) (node (lf 15906676933) (lf 1071947981517602854) (lf 15906676933) (lf 15906676933))) (node (node (lf 79724190736521) (lf 3309933) (lf 79724190736521) (lf 79724190736521)) (node (lf 105015240155307) (lf 954862085371232308) (lf 105015240155307) (lf 105015240155307)) (node (lf 1062970472097415308) (lf 8559928836122088685576) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 13503584176538450182190) (lf 8707718976887310499876) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 12282159239) (lf 13691805772) (lf 12282159239) (lf 12282159239)) (node (lf 29140480991253) (lf 116007604191240) (lf 29140480991253) (lf 29140480991253)) (node (lf 1777815) (lf 720657313635139596) (lf 1777815) (lf 1777815)) (lf 17114783987))) (node (node (node (lf 13355786375) (lf 3408153) (lf 13355786375) (lf 13355786375)) (node (lf 99517413499013) (lf 95665833492508) (lf 99517413499013) (lf 99517413499013)) (node (lf 34638576082975) (lf 134155385176180) (lf 34638576082975) (lf 34638576082975)) (node (lf 12986944728738600517712) (lf 8781532962685419290638) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1171471) (lf 3342661) (lf 1171471) (lf 1171471)) (node (lf 3288702989) (lf 6862972516317008347180) (lf 3288702989) (lf 3288702989)) (node (lf 99135754527527676485877828) (lf 116010422763570) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040911015) (lf 1062946279820984368) (lf 16040911015) (lf 16040911015))) (node (node (lf 1204243) (lf 3408249) (lf 1204243) (lf 1204243)) (node (lf 131404458746023) (lf 136351925076026) (lf 131404458746023) (lf 131404458746023)) (node (lf 8781650092016033906830) (lf 6493992579054663139336) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040960177) (lf 8560145025396877279270) (lf 16040960177) (lf 16040960177))) (node (node (lf 10805780629) (lf 7822104113566684741648) (lf 10805780629) (lf 10805780629)) (node (lf 134702322458773) (lf 950357387305697292) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510288969) (lf 1062937482385784844) (lf 6510288969) (lf 6510288969)) (lf 8523849851)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8523735103) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10478164980977407000588) (lf 116557896908816) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 16711606453) (lf 1004407180038225934) (lf 16711606453) (lf 16711606453)) (node (lf 679963) (lf 765688907835981836) (lf 679963) (lf 679963))) (node (node (lf 110511187370117) (lf 3326245) (lf 110511187370117) (lf 110511187370117)) (node (lf 1035923583015338118) (lf 116556554731548) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1144019321196298414) (lf 950352991003951142) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1876131) (lf 6494019607249497178132) (lf 1876131) (lf 1876131))) (node (node (lf 113810124955787) (lf 3473749) (lf 113810124955787) (lf 113810124955787)) (node (lf 1062946280693907596) (lf 6863008546213539004462) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 13758980235) (lf 134154579509328) (lf 13758980235) (lf 13758980235)) (node (lf 7449960491) (lf 134151156957264) (lf 7449960491) (lf 7449960491))) (node (node (lf 83418980840616371454885892) (lf 10939990040) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11879702701) (lf 13825441870) (lf 11879702701) (lf 11879702701)) (node (lf 102762089264516544363790356) (lf 7010555456314998652936) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 68727597867093) (lf 855780691592855600) (lf 68727597867093) (lf 68727597867093)))) (node (node (node (lf 872488965) (lf 3219847) (lf 872488965) (lf 872488965)) (node (lf 8191210140627843072142) (lf 100065759117336) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 138001528610995) (lf 950356288330924052) (lf 138001528610995) (lf 138001528610995)) (node (lf 2056395) (lf 882782498147827724) (lf 2056395) (lf 2056395))) (node (node (lf 10403045515) (lf 3244337) (lf 10403045515) (lf 10403045515)) (node (lf 90068884478223274941366282) (lf 112160789856286) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 112713432342661) (lf 1099000915765919782) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047258149) (lf 882795697656070180) (lf 7047258149) (lf 7047258149))) (node (node (lf 26939175854089) (lf 3514795) (lf 26939175854089) (lf 26939175854089)) (node (lf 61026049810471) (lf 954858786836348974) (lf 61026049810471) (lf 61026049810471)) (node (lf 130305886871749) (lf 630578719991365640) (lf 130305886871749) (lf 130305886871749)) (node (lf 13429788191944442740780) (lf 8560054952304818077732) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 2080579607) (lf 13087653934) (lf 2080579607) (lf 2080579607)) (node (lf 133603213631667) (lf 122606285029384) (lf 133603213631667) (lf 133603213631667)) (node (lf 729111) (lf 1098953083654373384) (lf 729111) (lf 729111)) (node (lf 1117027414004498612) (lf 1062977062656868432) (lf 1117027414004498612) (lf 1117027414004498612)))) (node (node (node (lf 13221601413) (lf 3326221) (lf 13221601413) (lf 13221601413)) (node (lf 1368227) (lf 102258474024988) (lf 1368227) (lf 1368227)) (node (lf 3557138461) (lf 122606956314666) (lf 3557138461) (lf 3557138461)) (node (lf 15101305037) (lf 792721504877281294) (lf 15101305037) (lf 15101305037))) (node (node (lf 112709673787531) (lf 3195197) (lf 112709673787531) (lf 112709673787531)) (node (lf 1417261) (lf 13690830888) (lf 1417261) (lf 1417261)) (node (lf 15503843527) (lf 1004410480854859824) (lf 15503843527) (lf 15503843527)) (node (lf 15369543845) (lf 855777398426681386) (lf 15369543845) (lf 15369543845))) (node (node (lf 97316511015049) (lf 3244399) (lf 97316511015049) (lf 97316511015049)) (node (lf 97318524477583) (lf 112162400469046) (lf 97318524477583) (lf 97318524477583)) (node (lf 61028197556295) (lf 747685508200841224) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040943791) (lf 1062939679261327396) (lf 16040943791) (lf 16040943791))) (node (node (lf 1261021641035644936) (lf 14228676692) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 7852171301) (lf 1044957718224109576) (lf 7852171301) (lf 7852171301)) (node (lf 1827015) (lf 666609716033650700) (lf 1827015) (lf 1827015)) (lf 16577781943))) (node (node (node (lf 11208417415) (lf 3522841) (lf 11208417415) (lf 11208417415)) (node (lf 1026919682631049378) (lf 837769590141796380) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 69823216672815) (lf 1004396186398179364) (lf 69823216672815) (lf 69823216672815)) (node (lf 1013431976714764448) (lf 8707908115977032499214) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 25840603766799) (lf 3457353) (lf 25840603766799) (lf 25840603766799)) (node (lf 7315234853) (lf 810742499248603180) (lf 7315234853) (lf 7315234853)) (node (lf 128106595147973) (lf 1098994319501459506) (lf 128106595147973) (lf 128106595147973)) (node (lf 1908841) (lf 882803394237464626) (lf 1908841) (lf 1908841))) (node (node (lf 10134659219) (lf 3187075) (lf 10134659219) (lf 10134659219)) (node (lf 8781505959783715651750) (lf 112163608428616) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53331750412361) (lf 8560027915313891016712) (lf 53331750412361) (lf 53331750412361)) (node (lf 130857723297968) (lf 8781695105466144456742) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 119307817394313) (lf 9664004112) (lf 119307817394313) (lf 119307817394313)) (node (lf 11437260579116744491030) (lf 116007872626700) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 5973286937) (lf 6493992581253686394892) (lf 5973286937) (lf 5973286937)) (lf 17114816747)))) (node (node (node (node (lf 1335429) (lf 1148555360443678942) (lf 1335429) (lf 1335429)) (node (lf 10551960982613777399822) (lf 139647641436176) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 16644489396) (lf 1044957718626762766) (lf 16644489396) (lf 16644489396)) (node (lf 104576584825608356753915930) (lf 9002776796880513089548) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 900799099506311300) (lf 3260711) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 22542605918217) (lf 7527046288075924013086) (lf 22542605918217) (lf 22542605918217)) (node (lf 565315) (lf 1004400584578973734) (lf 565315) (lf 565315)) (node (lf 1892515) (lf 8707655917696434176020) (lf 1892515) (lf 1892515))) (node (node (lf 113811198697607) (lf 3424599) (lf 113811198697607) (lf 113811198697607)) (node (lf 26941189349415) (lf 9371765740242601426990) (lf 26941189349415) (lf 26941189349415)) (node (lf 1679437) (lf 1099005866588143720) (lf 1679437) (lf 1679437)) (node (lf 15906726059) (lf 1071986464424575084) (lf 15906726059) (lf 15906726059))) (node (node (lf 117110136283283) (lf 548892) (lf 117110136283283) (lf 117110136283283)) (node (lf 1466419) (lf 14228095060) (lf 1466419) (lf 1466419)) (node (lf 119311307415701) (lf 8707655911099364409352) (lf 119311307415701) (lf 119311307415701)) (node (lf 68727329169461) (lf 8707746005082144538672) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 1409392645) (lf 3318163) (lf 1409392645) (lf 1409392645)) (node (lf 123705863954577) (lf 113259898847256) (lf 123705863954577) (lf 123705863954577)) (node (lf 138001260109995) (lf 1004407180440879124) (lf 138001260109995) (lf 138001260109995)) (node (lf 1810525) (lf 1062926485121794060) (lf 1810525) (lf 1810525))) (node (node (lf 13624500363) (lf 3162419) (lf 13624500363) (lf 13624500363)) (node (lf 96218878664843) (lf 136350046027806) (lf 96218878664843) (lf 96218878664843)) (node (lf 125908377247941) (lf 950363986388828202) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852564549) (lf 1071946882005975076) (lf 7852564549) (lf 7852564549))) (node (node (lf 44531361882121) (lf 3309923) (lf 44531361882121) (lf 44531361882121)) (node (lf 34637770711055) (lf 109963242962996) (lf 34637770711055) (lf 34637770711055)) (node (lf 121509793800333) (lf 720654014831771656) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906676909) (lf 7231916400593078714404) (lf 15906676909) (lf 15906676909))) (node (node (lf 10268893331) (lf 918841538447507508) (lf 10268893331) (lf 10268893331)) (node (lf 8929061901273753084066) (lf 1004393985495842824) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 974919) (lf 9003074032256896827400) (lf 974919) (lf 974919)) (lf 1117027413064843444))) (node (node (node (lf 7231862348606289805445) (lf 3440913) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 29140078370853) (lf 810742494416699420) (lf 29140078370853) (lf 29140078370853)) (node (lf 1423169371576303644) (lf 122607493185586) (lf 1423169371576303644) (lf 1423169371576303644)) (node (lf 778319) (lf 1044923084010487822) (lf 778319) (lf 778319))) (node (node (lf 112711552868493) (lf 3326269) (lf 112711552868493) (lf 112711552868493)) (node (lf 59926672416811) (lf 16643981352) (lf 59926672416811) (lf 59926672416811)) (node (lf 1646665) (lf 1062965522348212272) (lf 1646665) (lf 1646665)) (node (lf 7047274535) (lf 1062942981286101034) (lf 7047274535) (lf 7047274535))) (node (node (lf 97317584773261) (lf 3482023) (lf 97317584773261) (lf 97317584773261)) (node (lf 131403519221903) (lf 136351656640566) (lf 131403519221903) (lf 131403519221903)) (node (lf 100949364644900102929432590) (lf 855771899257929736) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 17114718415) (lf 8781695104366632828964) (lf 17114718415) (lf 17114718415))) (node (node (lf 1261056275853262856) (lf 16644595832) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 12148170901) (lf 950340894631034892) (lf 12148170901) (lf 12148170901)) (node (lf 1630359) (lf 747685508469276684) (lf 1630359) (lf 1630359)) (lf 13872496543863466164312))) (node (node (node (lf 22541666230281) (lf 3522845) (lf 22541666230281) (lf 22541666230281)) (node (lf 1368103) (lf 954865381221548060) (lf 1368103) (lf 1368103)) (node (lf 11732696719070832476190) (lf 950363985986175012) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 876645) (lf 765699907515662356) (lf 876645) (lf 876645))) (node (node (lf 81604190059559036492267526) (lf 3440973) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 97318390292621) (lf 109962706092076) (lf 97318390292621) (lf 97318390292621)) (node (lf 128106595131529) (lf 1044951124778221630) (lf 128106595131529) (lf 128106595131529)) (node (lf 13282196222757367775272) (lf 1071954578587369522) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 12013756563) (lf 3383707) (lf 12013756563) (lf 12013756563)) (node (lf 1450033) (lf 136352864600136) (lf 1450033) (lf 1450033)) (node (lf 44535388905489) (lf 6494001586253917896712) (lf 44535388905489) (lf 44535388905489)) (node (lf 15839592624) (lf 792726998274670634) (lf 15839592624) (lf 15839592624))) (node (node (lf 2080612379) (lf 954842291477217296) (lf 2080612379) (lf 2080612379)) (node (lf 12819292339) (lf 1098994316951322636) (lf 12819292339) (lf 12819292339)) (node (lf 16711885013) (lf 8560027917512914272268) (lf 16711885013) (lf 16711885013)) (lf 1144052310303654074))))) (node (node (node (node (node (lf 90117) (lf 1024117) (lf 90117) (lf 90117)) (node (lf 12550660251) (lf 95667175669776) (lf 12550660251) (lf 12550660251)) (node (lf 12819292311) (lf 950350790370050062) (lf 12819292311) (lf 12819292311)) (node (lf 16711885001) (lf 747674509326467084) (lf 16711885001) (lf 16711885001))) (node (node (lf 79791760605864921497911300) (lf 3490079) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 88859811120682653817520134) (lf 15033171996) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 140200551866543) (lf 1044957720103157796) (lf 140200551866543) (lf 140200551866543)) (node (lf 942187) (lf 1044923084413141012) (lf 942187) (lf 942187))) (node (node (lf 87420906365063) (lf 3457359) (lf 87420906365063) (lf 87420906365063)) (node (lf 97318390243469) (lf 136350985551916) (lf 97318390243469) (lf 97318390243469)) (node (lf 8560262138234951729288) (lf 1099000917376532542) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16712016101) (lf 1098982773421408318) (lf 16712016101) (lf 16712016101))) (node (node (lf 29139004497941) (lf 3539327) (lf 29139004497941) (lf 29139004497941)) (node (lf 11215841098488869093392) (lf 123158993305676) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1745107) (lf 8781397851398063046664) (lf 1745107) (lf 1745107)) (node (lf 16846332147) (lf 882798990822244394) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 1597575) (lf 8523849849) (lf 1597575) (lf 1597575)) (node (lf 88521357582479) (lf 86871619387416) (lf 88521357582479) (lf 88521357582479)) (node (lf 1531963) (lf 1098994317085540366) (lf 1531963) (lf 1531963)) (node (lf 1810587) (lf 8707655913298387664908) (lf 1810587) (lf 1810587))) (node (node (lf 1006739467) (lf 3260715) (lf 1006739467) (lf 1006739467)) (node (lf 26940786647049) (lf 9371729702649489375262) (lf 26940786647049) (lf 26940786647049)) (node (lf 46734412161093) (lf 1044951123167608870) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990819) (lf 1071938082557263892) (lf 1990819) (lf 1990819))) (node (node (lf 7600842271574581174410) (lf 3539291) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 26941189316623) (lf 112161863598126) (lf 26941189316623) (lf 26941189316623)) (node (lf 51132458639373) (lf 5239505895649074839560) (lf 51132458639373) (lf 51132458639373)) (node (lf 15772246187) (lf 8560036937906308562980) (lf 15772246187) (lf 15772246187))) (node (node (lf 810731505810817156) (lf 10940039198) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 102816619602099) (lf 16644014200) (lf 102816619602099) (lf 102816619602099)) (node (lf 9003002018649834406036) (lf 8707718961494147710984) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 136905641320629) (lf 9003074054247129382960) (lf 136905641320629) (lf 136905641320629)))) (node (node (node (lf 4630814725) (lf 3260681) (lf 4630814725) (lf 4630814725)) (node (lf 1008894837821472912) (lf 139648178307096) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1126002723126591642) (lf 1071972719723921428) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6241820749) (lf 9003056020057410568204) (lf 6241820749) (lf 6241820749))) (node (node (lf 42334217707533) (lf 3326259) (lf 42334217707533) (lf 42334217707533)) (node (lf 102816082649227) (lf 918829986595848232) (lf 102816082649227) (lf 102816082649227)) (node (lf 8412670170696942895236) (lf 1062965521945559082) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241477) (lf 91270203179046) (lf 15638241477) (lf 15638241477))) (node (node (lf 10035389090457605750796) (lf 3195245) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 91277957943850287122169870) (lf 136351522422836) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1062962225558880396) (lf 6567680476157833232392) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 69826438324303) (lf 9002812838871671652388) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 12282159251) (lf 13423108168) (lf 12282159251) (lf 12282159251)) (node (lf 3557187621) (lf 1004407179635572744) (lf 3557187621) (lf 3557187621)) (node (lf 1827033) (lf 7010402336126691033100) (lf 1827033) (lf 1827033)) (lf 17114800375))) (node (node (node (lf 9597689991) (lf 3277077) (lf 9597689991) (lf 9597689991)) (node (lf 88255274378863047984037892) (lf 1144008871808172060) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 34638576148527) (lf 129756533358700) (lf 34638576148527) (lf 34638576148527)) (node (lf 2089183) (lf 8707718964792682594318) (lf 2089183) (lf 2089183))) (node (node (lf 918828891648401546) (lf 3227973) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 59926403964941) (lf 116556554731560) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535120437257) (lf 950363986925699122) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257831) (lf 882802294725836848) (lf 15638257831) (lf 15638257831))) (node (node (lf 792721505079378060) (lf 3342709) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 131404458746027) (lf 113262180548666) (lf 131404458746027) (lf 131404458746027)) (node (lf 999912930287337614) (lf 1098966279136378888) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 140203773255855) (lf 792724799251415078) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 10805780631) (lf 1008919577168183374) (lf 10805780631) (lf 10805780631)) (node (lf 12148056213) (lf 950352989259120652) (lf 12148056213) (lf 12148056213)) (node (lf 5973385289) (lf 882793497290637324) (lf 5973385289) (lf 5973385289)) (lf 16712016089)))) (node (node (node (node (lf 155655) (lf 8523833455) (lf 155655) (lf 155655)) (node (lf 15944730714125) (lf 109960827043856) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015642841255) (lf 1004399483456716814) (lf 105015642841255) (lf 105015642841255)) (node (lf 761931) (lf 6567806579146423091212) (lf 761931) (lf 761931))) (node (node (lf 110511187370119) (lf 3227941) (lf 110511187370119) (lf 110511187370119)) (node (lf 127005338427527) (lf 954873077803057180) (lf 127005338427527) (lf 127005338427527)) (node (lf 140200551833759) (lf 1071979317867429924) (lf 140200551833759) (lf 140200551833759)) (node (lf 1925349) (lf 7231862348601457147924) (lf 1925349) (lf 1925349))) (node (node (lf 113810124972175) (lf 3375445) (lf 113810124972175) (lf 113810124972175)) (node (lf 792728653582860428) (lf 9371864818334892130348) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5302231115) (lf 1071972722945146948) (lf 5302231115) (lf 5302231115)) (node (lf 1925227) (lf 127554087092304) (lf 1925227) (lf 1925227))) (node (node (lf 46732801187861) (lf 3277185) (lf 46732801187861) (lf 46732801187861)) (node (lf 1369121227842846736) (lf 116562057658446) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1744981) (lf 8560054936911655288840) (lf 1744981) (lf 1744981)) (node (lf 9224480056519836713138) (lf 1062942977796210730) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 1597587) (lf 211114689232992) (lf 1597587) (lf 1597587)) (node (lf 8191075032088930599054) (lf 94568200896536) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 34638576115755) (lf 950350790772703252) (lf 34638576115755) (lf 34638576115755)) (node (lf 1728715) (lf 855760900383555596) (lf 1728715) (lf 1728715))) (node (node (lf 10403029131) (lf 3522863) (lf 10403029131) (lf 10403029131)) (node (lf 1400875) (lf 102265185058846) (lf 1400875) (lf 1400875)) (node (lf 97926681115943859833552900) (lf 1071972720931880998) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315726437) (lf 792723705108496420) (lf 7315726437) (lf 7315726437))) (node (node (lf 9346855575561) (lf 3440993) (lf 9346855575561) (lf 9346855575561)) (node (lf 61026184060943) (lf 136351119769646) (lf 61026184060943) (lf 61026184060943)) (node (lf 100344827885064449117683724) (lf 6493884492663606050824) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13429788191944845590572) (lf 6567806592340562624548) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 954862087049461892) (lf 837765199141748782) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 133603213615283) (lf 9372063005305799114848) (lf 133603213615283) (lf 133603213615283)) (node (lf 778329) (lf 1044909887320621064) (lf 778329) (lf 778329)) (node (lf 136905641074869) (lf 1098982770468323390) (lf 136905641074869) (lf 136905641074869)))) (node (node (node (lf 13221568645) (lf 3244301) (lf 13221568645) (lf 13221568645)) (node (lf 352291) (lf 10603446300) (lf 352291) (lf 352291)) (node (lf 3959791645) (lf 116009618112550) (lf 3959791645) (lf 3959791645)) (node (lf 6241755165) (lf 738678309348737038) (lf 6241755165) (lf 6241755165))) (node (node (lf 81000834017453136196747268) (lf 3506487) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 8633859947400709554314) (lf 12214255656) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13893181639) (lf 1004400585250062384) (lf 13893181639) (lf 13893181639)) (node (lf 15906676901) (lf 1098969579281874982) (lf 15906676901) (lf 15906676901))) (node (node (lf 88520417992845) (lf 3342701) (lf 88520417992845) (lf 88520417992845)) (node (lf 97318524510351) (lf 102266795671606) (lf 97318524510351) (lf 97318524510351)) (node (lf 1695823) (lf 8781289765007005958152) (lf 1695823) (lf 1695823)) (node (lf 13503516619794991923246) (lf 8560172045895129923620) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 6715326495144419672198) (lf 13825761358) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 64324987412517) (lf 74773166686216) (lf 64324987412517) (lf 64324987412517)) (node (lf 1728711) (lf 6272559594774731063308) (lf 1728711) (lf 1728711)) (lf 16577880247))) (node (node (node (lf 10134610055) (lf 3424537) (lf 10134610055) (lf 10134610055)) (node (lf 125906229502117) (lf 837768490630152220) (lf 125906229502117) (lf 125906229502117)) (node (lf 69823216705583) (lf 950350791846445092) (lf 69823216705583) (lf 69823216705583)) (node (lf 123709890961569) (lf 1044913185855504398) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 25839664226315) (lf 3375433) (lf 25839664226315) (lf 25839664226315)) (node (lf 7315267629) (lf 95669054717996) (lf 7315267629) (lf 7315267629)) (node (lf 99135164195684672269221896) (lf 1044951123972915250) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577781927) (lf 1071953479075741744) (lf 16577781927) (lf 16577781927))) (node (node (lf 1543675923) (lf 3424633) (lf 1543675923) (lf 1543675923)) (node (lf 131403384938639) (lf 12483264570) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535523156041) (lf 7010501413119470108680) (lf 44535523156041) (lf 44535523156041)) (node (lf 16040927409) (lf 8707718977986822127654) (lf 16040927409) (lf 16040927409))) (node (node (lf 10268876937) (lf 8264825971336519286800) (lf 10268876937) (lf 10268876937)) (node (lf 1098977826827436180) (lf 950363984375562252) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8120967257) (lf 1098966279404814348) (lf 8120967257) (lf 8120967257)) (lf 8389615675)))) (node (node (node (node (lf 1106053) (lf 115457101795695841518534718) (lf 1106053) (lf 1106053)) (node (lf 1302559) (lf 123154966773776) (lf 1302559) (lf 1302559)) (node (lf 16711606425) (lf 950367283044712462) (lf 16711606425) (lf 16711606425)) (node (lf 1007691) (lf 8560054939110678544396) (lf 1007691) (lf 1007691))) (node (node (lf 110511187435657) (lf 3162407) (lf 110511187435657) (lf 110511187435657)) (node (lf 1035927981061849222) (lf 10603528222) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1144019321196298398) (lf 1004396186532397094) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1925351) (lf 7231889370199221420052) (lf 1925351) (lf 1925351))) (node (node (lf 113811198697611) (lf 3539285) (lf 113811198697611) (lf 113811198697611)) (node (lf 1062944631225090188) (lf 100067235512366) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15772278987) (lf 1062977069569114216) (lf 15772278987) (lf 15772278987)) (node (lf 16040960235) (lf 1062977066146562152) (lf 16040960235) (lf 16040960235))) (node (node (lf 83418980840616371656237060) (lf 13087473688) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 11879702673) (lf 139651802185806) (lf 11879702673) (lf 11879702673)) (node (lf 102762974726248130400632852) (lf 7231916385199915925512) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727597867061) (lf 8560145030894435418160) (lf 68727597867061) (lf 68727597867061)))) (node (node (node (lf 1409359877) (lf 3227907) (lf 1409359877) (lf 1409359877)) (node (lf 8191210140077751713934) (lf 102264782405656) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 105015911211163) (lf 1004399483859370004) (lf 105015911211163) (lf 105015911211163)) (node (lf 1663131) (lf 8560172032700990390284) (lf 1663131) (lf 1663131))) (node (node (lf 11476787339) (lf 3260721) (lf 11476787339) (lf 11476787339)) (node (lf 90068884532266470469812234) (lf 113260301500446) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 125908377215173) (lf 950356289807319082) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852630117) (lf 90170691551268) (lf 7852630117) (lf 7852630117))) (node (node (lf 44531361898505) (lf 3539297) (lf 44531361898505) (lf 44531361898505)) (node (lf 34637770743823) (lf 1144009971320455214) (lf 34637770743823) (lf 34637770743823)) (node (lf 112713566560397) (lf 8559919828922833928200) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726093) (lf 8707628904894762926116) (lf 15906726093) (lf 15906726093))) (node (node (lf 3691192343) (lf 95665833664558) (lf 3691192343) (lf 3691192343)) (node (lf 133602945163411) (lf 950349690455752712) (lf 133602945163411) (lf 133602945163411)) (node (lf 680007) (lf 8707908112678497615880) (lf 680007) (lf 680007)) (node (lf 1117027414004367540) (lf 1071986461069115472) (lf 1117027414004367540) (lf 1117027414004367540)))) (node (node (node (lf 11074183301) (lf 3293455) (lf 11074183301) (lf 11074183301)) (node (lf 1400995) (lf 327708) (lf 1400995) (lf 1400995)) (node (lf 8389042221) (lf 116010289201200) (lf 8389042221) (lf 8389042221)) (node (lf 14832804045) (lf 801728704132038670) (lf 14832804045) (lf 14832804045))) (node (node (lf 112711552835723) (lf 3244349) (lf 112711552835723) (lf 112711552835723)) (node (lf 26941055131685) (lf 13825065000) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893165191) (lf 96762593935408) (lf 13893165191) (lf 13893165191)) (node (lf 9003074085041038983332) (lf 882798996190953514) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 97317584773263) (lf 3260783) (lf 97317584773263) (lf 97317584773263)) (node (lf 131403519221927) (lf 113261912113206) (lf 131403519221927) (lf 131403519221927)) (node (lf 100949364644900102929465414) (lf 765699906710355976) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 17114718439) (lf 1071946878650286116) (lf 17114718439) (lf 17114718439))) (node (node (lf 10330573011789929414664) (lf 15033720928) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 7852171285) (lf 1062965519663857672) (lf 7852171285) (lf 7852171285)) (node (lf 2023647) (lf 8559955859918876213260) (lf 2023647) (lf 2023647)) (lf 9372063017957968363702))) (node (node (node (lf 13356032135) (lf 3375389) (lf 13356032135) (lf 13356032135)) (node (lf 1026915284114751620) (lf 12214255644) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 69823216672799) (lf 950356289404665892) (lf 69823216672799) (lf 69823216672799)) (node (lf 123709958095008) (lf 8781695092272004923406) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 43432789811215) (lf 3539273) (lf 43432789811215) (lf 43432789811215)) (node (lf 59926403915789) (lf 100067101294636) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595147913) (lf 1004410481794383934) (lf 128106595147913) (lf 128106595147913)) (node (lf 66527500509225) (lf 97867272945714) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 10403094675) (lf 3219847) (lf 10403094675) (lf 10403094675)) (node (lf 8781442908838841073806) (lf 113263120072776) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 44535523123217) (lf 8707601867903835865096) (lf 44535523123217) (lf 44535523123217)) (node (lf 130857723297968) (lf 9003074048749571244070) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 14563942553) (lf 900799095143464976) (lf 14563942553) (lf 14563942553)) (node (lf 11437512784544503578662) (lf 1044957718492545036) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 8120901657) (lf 6567779557548658819084) (lf 8120901657) (lf 8120901657)) (lf 17114816699)))) (node (node (node (node (lf 1597573) (lf 1148555360443547838) (lf 1597573) (lf 1597573)) (node (lf 10551960982613777367054) (lf 7527172381168909221904) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 136351657132184) (lf 1062965520066510862) (lf 136351657132184) (lf 136351657132184)) (node (lf 1827037) (lf 7010555458514021908492) (lf 1827037) (lf 1827037))) (node (node (lf 900803497552822404) (lf 3326247) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 57727112241189) (lf 6715398556030482104350) (lf 57727112241189) (lf 57727112241189)) (node (lf 1614019) (lf 950363986120392742) (lf 1614019) (lf 1614019)) (node (lf 1990891) (lf 9002812830075578630164) (lf 1990891) (lf 1990891))) (node (node (lf 113811198828687) (lf 3539287) (lf 113811198828687) (lf 113811198828687)) (node (lf 34637904994347) (lf 102266258800686) (lf 34637904994347) (lf 34637904994347)) (node (lf 42336231399437) (lf 1099005867393450088) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846282987) (lf 1099008062188847212) (lf 16846282987) (lf 16846282987))) (node (node (lf 99516071190661) (lf 1597468) (lf 99516071190661) (lf 99516071190661)) (node (lf 92484965266054652776169490) (lf 139652204838996) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 134704738771093) (lf 801715505831755784) (lf 134704738771093) (lf 134704738771093)) (node (lf 112434676557187077582389300) (lf 1044931877553176624) (lf 112434676557187077582389300) (lf 112434676557187077582389300)))) (node (node (node (lf 2483134469) (lf 3350935) (lf 2483134469) (lf 2483134469)) (node (lf 123705863905425) (lf 116558433779736) (lf 123705863905425) (lf 123705863905425)) (node (lf 855786745484361882) (lf 950367283447365652) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6510321749) (lf 1071933684510752780) (lf 6510321749) (lf 6510321749))) (node (node (lf 7453250302387237781643) (lf 3195187) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 129204361732267) (lf 10604216350) (lf 129204361732267) (lf 129204361732267)) (node (lf 117111747289221) (lf 1004407181917274154) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852564517) (lf 765703206855852070) (lf 7852564517) (lf 7852564517))) (node (node (lf 44533509398541) (lf 3228009) (lf 44533509398541) (lf 44533509398541)) (node (lf 61027123585063) (lf 112162266251316) (lf 61027123585063) (lf 61027123585063)) (node (lf 130305886822541) (lf 6051171642093026263048) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906480301) (lf 792723699739787300) (lf 15906480301) (lf 15906480301))) (node (node (lf 10671562903) (lf 12215148598) (lf 10671562903) (lf 10671562903)) (node (lf 8929043885775664726162) (lf 950352988990685192) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 581655) (lf 720654015100207116) (lf 581655) (lf 581655)) (lf 8523817079))) (node (node (node (lf 1105927) (lf 3457297) (lf 1105927) (lf 1105927)) (node (lf 55528894308389) (lf 819749693805658140) (lf 55528894308389) (lf 55528894308389)) (node (lf 1423205655862738988) (lf 116011228725310) (lf 1423205655862738988) (lf 1423205655862738988)) (node (lf 1040479) (lf 1062937482520002574) (lf 1040479) (lf 1040479))) (node (node (lf 112711552835717) (lf 3162431) (lf 112711552835717) (lf 112711552835717)) (node (lf 3020251173) (lf 1015848) (lf 3020251173) (lf 3020251173)) (node (lf 57729259987013) (lf 1062972119417978928) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449927719) (lf 1071950180540858410) (lf 7449927719) (lf 7449927719))) (node (node (lf 97317584773257) (lf 3178869) (lf 97317584773257) (lf 97317584773257)) (node (lf 105015105904807) (lf 12214829110) (lf 105015105904807) (lf 105015105904807)) (node (lf 100949364644899552838074382) (lf 87970057682952) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 17114718383) (lf 9003074047650059616292) (lf 17114718383) (lf 17114718383))) (node (node (lf 1261056275853246472) (lf 1335420) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 16443154611) (lf 116009215295500) (lf 16443154611) (lf 16443154611)) (node (lf 2023575) (lf 765699906978791436) (lf 2023575) (lf 2023575)) (lf 16712130805))) (node (node (node (lf 40133852274697) (lf 3359007) (lf 40133852274697) (lf 40133852274697)) (node (lf 30239724216359) (lf 13422362652) (lf 30239724216359) (lf 30239724216359)) (node (lf 105015911309487) (lf 1004407181514620964) (lf 105015911309487) (lf 105015911309487)) (node (lf 942181) (lf 792721505279934484) (lf 942181) (lf 942181))) (node (node (lf 81605370723237347941498886) (lf 3457357) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 130304007577771) (lf 112161729380396) (lf 130304007577771) (lf 130304007577771)) (node (lf 128107668906121) (lf 1044957721847988286) (lf 128107668906121) (lf 128107668906121)) (node (lf 13282196222757233557544) (lf 1098976176351641650) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 7748434236364146507923) (lf 3408255) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 26941189365801) (lf 13422788680) (lf 26941189365801) (lf 26941189365801)) (node (lf 53331750395921) (lf 7010510420318724866056) (lf 53331750395921) (lf 53331750395921)) (node (lf 1990771) (lf 8560081977201117233194) (lf 1990771) (lf 1990771))) (node (node (lf 3959660571) (lf 1008885487810969616) (lf 3959660571) (lf 3959660571)) (node (lf 12282388647) (lf 950340894765252622) (lf 12282388647) (lf 12282388647)) (node (lf 14564368537) (lf 8707601870102859120652) (lf 14564368537) (lf 14564368537)) (lf 1024123))))) (node (node (node (node (node (lf 155653) (lf 1024109) (lf 155653) (lf 155653)) (node (lf 12550627475) (lf 98965710602256) (lf 12550627475) (lf 12550627475)) (node (lf 16577454263) (lf 1004393985898496014) (lf 16577454263) (lf 16577454263)) (node (lf 14564270233) (lf 8560036924712169029644) (lf 14564270233) (lf 14564270233))) (node (node (lf 79791760605869319544422404) (lf 3522847) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 88859811120685952352403462) (lf 16643981340) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 140200551866527) (lf 1062965521542905892) (lf 140200551866527) (lf 140200551866527)) (node (lf 942147) (lf 1062937482922655764) (lf 942147) (lf 942147))) (node (node (lf 96216999387271) (lf 3490127) (lf 96216999387271) (lf 96216999387271)) (node (lf 130304007577765) (lf 11543740460) (lf 130304007577765) (lf 130304007577765)) (node (lf 1044953874296258696) (lf 116011630723140) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 15638241481) (lf 107762877595716) (lf 15638241481) (lf 15638241481))) (node (node (lf 46731190542357) (lf 3178881) (lf 46731190542357) (lf 46731190542357)) (node (lf 1369121227842879528) (lf 136353133035596) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1728707) (lf 6494019600652427411464) (lf 1728707) (lf 1728707)) (node (lf 16443662515) (lf 8560172049193664806954) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 1204363) (lf 8523849825) (lf 1204363) (lf 1204363)) (node (lf 105014166282383) (lf 10200875032) (lf 105014166282383) (lf 105014166282383)) (node (lf 4228341811) (lf 116009215361044) (lf 4228341811) (lf 4228341811)) (node (lf 1827019) (lf 8781442889593360089100) (lf 1827019) (lf 1827019))) (node (node (lf 2885787659) (lf 3309867) (lf 2885787659) (lf 2885787659)) (node (lf 57727649128485) (lf 98966650126366) (lf 57727649128485) (lf 57727649128485)) (node (lf 55531042086981) (lf 1044957720237375526) (lf 55531042086981) (lf 55531042086981)) (node (lf 1597603) (lf 1098959680724140052) (lf 1597603) (lf 1597603))) (node (node (lf 7600842271574581174406) (lf 3318163) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 61026184060967) (lf 113261375242286) (lf 61026184060967) (lf 61026184060967)) (node (lf 59928551661581) (lf 720652915320127496) (lf 59928551661581) (lf 59928551661581)) (node (lf 9224444023324234301610) (lf 8707610890496253411364) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 954846693886673028) (lf 13087522846) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 100617462112403) (lf 139654620758136) (lf 100617462112403) (lf 100617462112403)) (node (lf 9002984002601856041108) (lf 882780299124572168) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 134706483601589) (lf 882809985938522174) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 9463472261) (lf 3293449) (lf 9463472261) (lf 9463472261)) (node (lf 123156108083344) (lf 7822320290746845429784) (lf 123156108083344) (lf 123156108083344)) (node (lf 9224227823600260169882) (lf 1098994317488193556) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8389369941) (lf 9003074034455920082956) (lf 8389369941) (lf 8389369941))) (node (node (lf 42334217805837) (lf 3359031) (lf 42334217805837) (lf 42334217805837)) (node (lf 129205167055019) (lf 12080021544) (lf 129205167055019) (lf 129205167055019)) (node (lf 8412670172895966150788) (lf 1071972721200316458) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241445) (lf 1044926383753330726) (lf 15638241445) (lf 15638241445))) (node (node (lf 10035389090457605750792) (lf 3244397) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 91277957943850287122137102) (lf 12080611380) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1062970472097464460) (lf 7231763262812585050120) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 69826438291535) (lf 855774094523088932) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10671546503) (lf 13423370312) (lf 10671546503) (lf 10671546503)) (node (lf 3557187605) (lf 950367282642059272) (lf 3557187605) (lf 3557187605)) (node (lf 1777863) (lf 639588118269378572) (lf 1777863) (lf 1777863)) (lf 16712130791))) (node (node (node (lf 10134560903) (lf 3293461) (lf 10134560903) (lf 10134560903)) (node (lf 88255274414891845003001860) (lf 11677319196) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 34638576148511) (lf 129757338665068) (lf 34638576148511) (lf 34638576148511)) (node (lf 1826975) (lf 882783597659455502) (lf 1826975) (lf 1826975))) (node (node (lf 918828891447050372) (lf 3260741) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3288703013) (lf 136347764326440) (lf 3288703013) (lf 3288703013)) (node (lf 57729259970569) (lf 1004407182454145074) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577847527) (lf 96767761317936) (lf 16577847527) (lf 16577847527))) (node (node (lf 792721505079378056) (lf 3252619) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 131403384971407) (lf 116560715481146) (lf 131403384971407) (lf 131403384971407)) (node (lf 1071978770998050958) (lf 6125057697579801018376) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 9372022478413690945710) (lf 8560081975002093977638) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10268893321) (lf 83572547584016) (lf 10268893321) (lf 10268893321)) (node (lf 16443154597) (lf 950356287794053132) (lf 16443154597) (lf 16443154597)) (node (lf 8120901717) (lf 87970326118412) (lf 8120901717) (lf 8120901717)) (lf 1121531563521933528)))) (node (node (node (node (lf 155659) (lf 8523800687) (lf 155659) (lf 155659)) (node (lf 1946378261) (lf 112159850332176) (lf 1946378261) (lf 1946378261)) (node (lf 9076653868811560468630) (lf 950357387439915022) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 761883) (lf 7010528436916257636364) (lf 761883) (lf 761883))) (node (node (lf 84122371432581) (lf 3260709) (lf 84122371432581) (lf 84122371432581)) (node (lf 819750800901554310) (lf 109959484866588) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 140200551768223) (lf 1098994318561935396) (lf 140200551768223) (lf 140200551768223)) (node (lf 1990885) (lf 9002749779680795328532) (lf 1990885) (lf 1990885))) (node (node (lf 113811198713999) (lf 3391829) (lf 113811198713999) (lf 113811198713999)) (node (lf 1062946280693907620) (lf 98967723868206) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 13893214411) (lf 1098994320709419076) (lf 13893214411) (lf 13893214411)) (node (lf 7449976939) (lf 129753110380624) (lf 7449976939) (lf 7449976939))) (node (node (lf 83417800140907063963435012) (lf 10939924496) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1369121227708629008) (lf 123159127523406) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 64327135043605) (lf 8707628889501600137224) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007157) (lf 8707908131370195288106) (lf 2007157) (lf 2007157)))) (node (node (node (lf 7158066364012550996100) (lf 211114555015264) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8191210140627843104918) (lf 95667712540696) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 105015911276715) (lf 1004393986301149204) (lf 105015911276715) (lf 105015911276715)) (node (lf 2056403) (lf 8560145011103226118156) (lf 2056403) (lf 2056403))) (node (node (lf 11476770955) (lf 3178801) (lf 11476770955) (lf 11476770955)) (node (lf 90067113590792198824411146) (lf 9371783745845017919518) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 117111747322053) (lf 1071979318001647654) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852597349) (lf 801730904363253796) (lf 7852597349) (lf 7852597349))) (node (node (lf 26939175854093) (lf 3473761) (lf 26939175854093) (lf 26939175854093)) (node (lf 34637770743847) (lf 11677958190) (lf 34637770743847) (lf 34637770743847)) (node (lf 100344827939109294114947084) (lf 7010393326728413020168) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13429720636300764741676) (lf 7010528450110397169700) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 954862087250813060) (lf 11678277678) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 133602810945683) (lf 950337595827666952) (lf 133602810945683) (lf 133602810945683)) (node (lf 729159) (lf 1062924286098538504) (lf 729159) (lf 729159)) (node (lf 134705544077493) (lf 1098986069003206724) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 10000375941) (lf 3260685) (lf 10000375941) (lf 10000375941)) (node (lf 417827) (lf 95660598951964) (lf 417827) (lf 417827)) (node (lf 8389091373) (lf 122606687879206) (lf 8389091373) (lf 8389091373)) (node (lf 8389369885) (lf 747685508603494414) (lf 8389369885) (lf 8389369885))) (node (node (lf 81000834017453136398098436) (lf 3522871) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 8633913990596238000266) (lf 12482723880) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 15503794375) (lf 1004407182319927344) (lf 15503794375) (lf 15503794375)) (node (lf 16443547845) (lf 792727003643379754) (lf 16443547845) (lf 16443547845))) (node (node (lf 97316511015053) (lf 3162479) (lf 97316511015053) (lf 97316511015053)) (node (lf 131403519221931) (lf 9371783759039157452854) (lf 131403519221931) (lf 131403519221931)) (node (lf 44535523106831) (lf 666607517010395144) (lf 44535523106831) (lf 44535523106831)) (node (lf 17114718443) (lf 8707745998485074772004) (lf 17114718443) (lf 17114718443))) (node (node (lf 1253401) (lf 13826023502) (lf 1253401) (lf 1253401)) (node (lf 64324987412501) (lf 122604673957896) (lf 64324987412501) (lf 64324987412501)) (node (lf 2023635) (lf 6493920523659648335884) (lf 2023635) (lf 2023635)) (lf 17114783975))) (node (node (node (lf 11208351879) (lf 3473689) (lf 11208351879) (lf 11208351879)) (node (lf 125906229436549) (lf 12080021532) (lf 125906229436549) (lf 125906229436549)) (node (lf 69823216705567) (lf 1004393987374891044) (lf 69823216705567) (lf 69823216705567)) (node (lf 123709958095064) (lf 1062927584633421838) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 43431850270731) (lf 3408201) (lf 43431850270731) (lf 43431850270731)) (node (lf 59926672416781) (lf 9371729710346070769708) (lf 59926672416781) (lf 59926672416781)) (node (lf 99135754527527676485877768) (lf 1062965522482430002) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15503777959) (lf 1098975076840013872) (lf 15503777959) (lf 15503777959))) (node (node (lf 1812111379) (lf 3449251) (lf 1812111379) (lf 1812111379)) (node (lf 131404458745999) (lf 139650460008506) (lf 131404458745999) (lf 131404458745999)) (node (lf 53331750412365) (lf 7231862342004387381256) (lf 53331750412365) (lf 53331750412365)) (node (lf 15906709681) (lf 1044926379995037734) (lf 15906709681) (lf 15906709681))) (node (node (lf 14563877013) (lf 9663905808) (lf 14563877013) (lf 14563877013)) (node (lf 1499191) (lf 1004407179904008204) (lf 1499191) (lf 1499191)) (node (lf 6510288921) (lf 6125057699778824273932) (lf 6510288921) (lf 6510288921)) (lf 8523833403)))) (node (node (node (node (lf 1138821) (lf 140204578824383) (lf 1138821) (lf 1138821)) (node (lf 10551960965571011592206) (lf 136349106503696) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 16711590041) (lf 78070896263182) (lf 16711590041) (lf 16711590041)) (node (lf 614427) (lf 8707628891700623392780) (lf 614427) (lf 614427))) (node (node (lf 684626317392527492) (lf 3211559) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 8486322024707295297670) (lf 86869740421150) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1144019321196232862) (lf 1004399485067329574) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1990887) (lf 8707628896098669903892) (lf 1990887) (lf 1990887))) (node (node (lf 96217938911367) (lf 3359063) (lf 96217938911367) (lf 96217938911367)) (node (lf 1062946280693858444) (lf 7822239238048180518958) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 13893197963) (lf 1062977070374420584) (lf 13893197963) (lf 13893197963)) (node (lf 16846266603) (lf 1071984265401319528) (lf 16846266603) (lf 16846266603))) (node (node (lf 99516071190675) (lf 286748) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879686289) (lf 123159530176596) (lf 11879686289) (lf 11879686289)) (node (lf 102762974708232082422267924) (lf 792708306576998408) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 66528305913909) (lf 882802289357127728) (lf 66528305913909) (lf 66528305913909)))) (node (node (node (lf 2483101701) (lf 3252619) (lf 2483101701) (lf 2483101701)) (node (lf 88521357598865) (lf 109961363914776) (lf 88521357598865) (lf 88521357598865)) (node (lf 138001528610987) (lf 950357387842568212) (lf 138001528610987) (lf 138001528610987)) (node (lf 2056347) (lf 8707745985290935238668) (lf 2056347) (lf 2056347))) (node (node (lf 13624270987) (lf 3309873) (lf 13624270987) (lf 13624270987)) (node (lf 90068884532267569981440010) (lf 116558836432926) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 117111478853765) (lf 1004399485335765034) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315693637) (lf 1044925284241702948) (lf 7315693637) (lf 7315693637))) (node (node (lf 44533509398543) (lf 3162467) (lf 44533509398543) (lf 44533509398543)) (node (lf 61027123585067) (lf 100067638165556) (lf 61027123585067) (lf 61027123585067)) (node (lf 130305886871693) (lf 8707493781512778776584) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906726061) (lf 8781415881189735350308) (lf 15906726061) (lf 15906726061))) (node (node (lf 2080563207) (lf 12080930868) (lf 2080563207) (lf 2080563207)) (node (lf 133603213598867) (lf 1004392885984198664) (lf 133603213598867) (lf 133603213598867)) (node (lf 679959) (lf 8781695088973470040072) (lf 679959) (lf 679959)) (lf 9150688575524852891828))) (node (node (node (lf 13221666949) (lf 3326223) (lf 13221666949) (lf 13221666949)) (node (lf 1466531) (lf 112155286634524) (lf 1466531) (lf 1466531)) (node (lf 8389042205) (lf 122607358967856) (lf 8389042205) (lf 8389042205)) (node (lf 123160135106764) (lf 855771899660582926) (lf 123160135106764) (lf 123160135106764))) (node (node (lf 95117487743109) (lf 3277117) (lf 95117487743109) (lf 95117487743109)) (node (lf 3288703019) (lf 14227767336) (lf 3288703019) (lf 3288703019)) (node (lf 15503777927) (lf 122607358312496) (lf 15503777927) (lf 15503777927)) (node (lf 1892455) (lf 93469226434602) (lf 1892455) (lf 1892455))) (node (node (lf 88520417976457) (lf 3285391) (lf 88520417976457) (lf 88520417976457)) (node (lf 105015240155279) (lf 116560447045686) (lf 105015240155279) (lf 105015240155279)) (node (lf 100948774286038799349235726) (lf 792721504474628104) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040911055) (lf 1098968476817162276) (lf 16040911055) (lf 16040911055))) (node (node (lf 1261056275853262868) (lf 15033983072) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 64324987297813) (lf 1071972718918615048) (lf 64324987297813) (lf 64324987297813)) (node (lf 1826967) (lf 8707529812508821061644) (lf 1826967) (lf 1826967)) (lf 2039929))) (node (node (node (lf 7305658333200028598407) (lf 3391773) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1026919682161262724) (lf 12482723868) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 69823216607263) (lf 1004399484933111844) (lf 69823216607263) (lf 69823216607263)) (node (lf 123709958062240) (lf 738678309751390228) (lf 123709958062240) (lf 123709958062240))) (node (node (lf 43433863553039) (lf 3375437) (lf 43433863553039) (lf 43433863553039)) (node (lf 7315234829) (lf 102266124582956) (lf 7315234829) (lf 7315234829)) (node (lf 128107668906181) (lf 104459175329854) (lf 128107668906181) (lf 128107668906181)) (node (lf 13282196222757368004648) (lf 1044932980823097394) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 12013707411) (lf 3416479) (lf 12013707411) (lf 12013707411)) (node (lf 8781505959783715651726) (lf 116561655005256) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 53331750412305) (lf 8781388844198808289288) (lf 53331750412305) (lf 53331750412305)) (node (lf 15973843120) (lf 7010555475006696325162) (lf 15973843120) (lf 15973843120))) (node (node (lf 14563877001) (lf 918813493921382416) (lf 14563877001) (lf 14563877001)) (node (lf 11437512784544503578646) (lf 1062965519932293132) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101272277) (lf 7010501415318493364236) (lf 15101272277) (lf 15101272277)) (lf 16846315707)))) (node (node (node (node (lf 1138823) (lf 1148555359906676926) (lf 1138823) (lf 1138823)) (node (lf 86441664369572064459407374) (lf 7822320286348798918672) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 136351657132184) (lf 1062972117136277518) (lf 136351657132184) (lf 136351657132184)) (node (lf 1810643) (lf 7231916387398939181068) (lf 1810643) (lf 1810643))) (node (node (lf 900803498022609030) (lf 3162411) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 26940786663433) (lf 6862972508620426952734) (lf 26940786663433) (lf 26940786663433)) (node (lf 1630403) (lf 1004407181648838694) (lf 1630403) (lf 1630403)) (node (lf 1925315) (lf 855765298430066708) (lf 1925315) (lf 1925315))) (node (node (lf 6420178585566483398790) (lf 3359067) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 26941189349391) (lf 837765196524503086) (lf 26941189349391) (lf 26941189349391)) (node (lf 59928820162629) (lf 1099008065611399276) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943819) (lf 6494001601647080685604) (lf 16040943819) (lf 16040943819))) (node (node (lf 117108257235077) (lf 8322048028) (lf 117108257235077) (lf 117108257235077)) (node (lf 92487031319406406334308386) (lf 136354475212896) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 134704470204565) (lf 7231979435594699227144) (lf 134704470204565) (lf 134704470204565)) (node (lf 112434528969722038816768052) (lf 1062946276331094064) (lf 112434528969722038816768052) (lf 112434528969722038816768052)))) (node (node (node (lf 4630618117) (lf 3547567) (lf 4630618117) (lf 4630618117)) (node (lf 88521290481808) (lf 123155503644696) (lf 88521290481808) (lf 88521290481808)) (node (lf 1126004372998078634) (lf 116008409497620) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6510321741) (lf 1098955282677628940) (lf 6510321741) (lf 6510321741))) (node (node (lf 1155085) (lf 3227955) (lf 1155085) (lf 1155085)) (node (lf 102815948431499) (lf 139648580960286) (lf 102815948431499) (lf 102815948431499)) (node (lf 8412670172896167502018) (lf 950367284923760682) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6778560549) (lf 792724804620124198) (lf 6778560549) (lf 6778560549))) (node (node (lf 44533509398537) (lf 3309929) (lf 44533509398537) (lf 44533509398537)) (node (lf 61026049777679) (lf 113261777895476) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306960629901) (lf 6124958618387998687240) (lf 130306960629901) (lf 130306960629901)) (node (lf 130307497500845) (lf 8560081973902582349860) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10268893319) (lf 13087719478) (lf 10268893319) (lf 10268893319)) (node (lf 8929061900174174208146) (lf 1004399483054063624) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 974871) (lf 6051171644292049518604) (lf 974871) (lf 974871)) (lf 8121147447))) (node (node (node (lf 1006706695) (lf 3522833) (lf 1006706695) (lf 1006706695)) (node (lf 55528088969221) (lf 11543085084) (lf 55528088969221) (lf 55528088969221)) (node (lf 11658900732827557789724) (lf 122608298491966) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 778271) (lf 1071944681774759950) (lf 778271) (lf 778271))) (node (node (lf 774698310208405636) (lf 3350935) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 59926403964965) (lf 17046683688) (lf 59926403964965) (lf 59926403964965)) (node (lf 40136939708425) (lf 1071979318672736304) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040927463) (lf 1098971778305130538) (lf 16040927463) (lf 16040927463))) (node (node (lf 6493974569610265067656) (lf 3228021) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 96218744414351) (lf 139650191573046) (lf 96218744414351) (lf 96218744414351)) (node (lf 131405532717199) (lf 1044923083607834632) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040714415) (lf 8560054953404329705510) (lf 16040714415) (lf 16040714415))) (node (node (lf 84122774184073) (lf 1597564) (lf 84122774184073) (lf 84122774184073)) (node (lf 99517816152213) (lf 122606285062156) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798002143725928598) (lf 792721504743063564) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 16712130793))) (node (node (node (lf 40134926016521) (lf 3408159) (lf 40134926016521) (lf 40134926016521)) (node (lf 88858040197222780681601030) (lf 13690830876) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 105015911309471) (lf 950367284521107492) (lf 105015911309471) (lf 105015911309471)) (node (lf 827459) (lf 801728704534691860) (lf 827459) (lf 827459))) (node (node (lf 87420906365067) (lf 3359055) (lf 87420906365067) (lf 87420906365067)) (node (lf 95119232770189) (lf 113261241024556) (lf 95119232770189) (lf 95119232770189)) (node (lf 1044953874296258756) (lf 1062972120357503038) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16712016103) (lf 1044939577892864062) (lf 16712016103) (lf 16712016103))) (node (node (lf 1220629) (lf 3441023) (lf 1220629) (lf 1220629)) (node (lf 26941189365777) (lf 139651399532616) (lf 26941189365777) (lf 26941189365777)) (node (lf 53331750363153) (lf 747672310303211528) (lf 53331750363153) (lf 53331750363153)) (node (lf 8255348851) (lf 8707655929791062081578) (lf 8255348851) (lf 8255348851))) (node (node (lf 3959676955) (lf 94567664025616) (lf 3959676955) (lf 3959676955)) (node (lf 12282388631) (lf 122606285078542) (lf 12282388631) (lf 12282388631)) (node (lf 15101272265) (lf 8781388846397831544844) (lf 15101272265) (lf 15101272265)) (lf 8389615733))))) (node (node (node (node (node (lf 548869) (lf 8389566573) (lf 548869) (lf 548869)) (node (lf 12550627467) (lf 100065222246416) (lf 12550627467) (lf 12550627467)) (node (lf 12282290327) (lf 950352989393338382) (lf 12282290327) (lf 12282290327)) (node (lf 16711884953) (lf 8707610877302113878028) (lf 16711884953) (lf 16711884953))) (node (node (lf 84122371432583) (lf 3178789) (lf 84122371432583) (lf 84122371432583)) (node (lf 100617059360903) (lf 1015836) (lf 100617059360903) (lf 100617059360903)) (node (lf 105015642808479) (lf 1062972118612672548) (lf 105015642808479) (lf 105015642808479)) (node (lf 106994141370981130044981282) (lf 1098966279941685268) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 113809185431687) (lf 3539279) (lf 113809185431687) (lf 113809185431687)) (node (lf 130304007577741) (lf 139649520484396) (lf 130304007577741) (lf 130304007577741)) (node (lf 1044953874296242312) (lf 1044951125180874820) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16712016073) (lf 1044942876427747396) (lf 16712016073) (lf 16712016073))) (node (node (lf 46730922074117) (lf 3211649) (lf 46730922074117) (lf 46730922074117)) (node (lf 11215841098488869093392) (lf 13691224140) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1990867) (lf 7231889363602151653384) (lf 1990867) (lf 1990867)) (node (lf 16577880243) (lf 8707746001783609655338) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1335435) (lf 8523817057) (lf 1335435) (lf 1335435)) (node (lf 87421577519247) (lf 918817891967893528) (lf 87421577519247) (lf 87421577519247)) (node (lf 4228341803) (lf 122606285127700) (lf 4228341803) (lf 4228341803)) (node (lf 2056415) (lf 9002803818478277361676) (lf 2056415) (lf 2056415))) (node (node (lf 2885804043) (lf 3326251) (lf 2885804043) (lf 2885804043)) (node (lf 57727112224777) (lf 6863008537417445982238) (lf 57727112224777) (lf 57727112224777)) (node (lf 97926681079912863791333380) (lf 1062965521677123622) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8929278100447367282850) (lf 747687708834709540) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7600842271574514024582) (lf 3375457) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 34637904994319) (lf 116559910174766) (lf 34637904994319) (lf 34637904994319)) (node (lf 100344827939109294114947140) (lf 6051162634893771505672) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941613) (lf 8781397866791225835556) (lf 1941613) (lf 1941613))) (node (node (lf 954862087250813074) (lf 11544059948) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 133602945179827) (lf 17046683772) (lf 133602945179827) (lf 133602945179827)) (node (lf 9003002017000365523092) (lf 8560172030501967134728) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905641205973) (lf 8560172060188781084734) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 10000343173) (lf 3178765) (lf 10000343173) (lf 10000343173)) (node (lf 303139) (lf 8265042148516679974936) (lf 303139) (lf 303139)) (node (lf 3959857181) (lf 116009483894820) (lf 3959857181) (lf 3959857181)) (node (lf 6241820701) (lf 720657313769357326) (lf 6241820701) (lf 6241820701))) (node (node (lf 80999653353768227677749252) (lf 3408183) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 6862972516324592599178) (lf 900818886352863272) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1630279) (lf 1071979318270083114) (lf 1630279) (lf 1630279)) (node (lf 16443613413) (lf 1062940782262845478) (lf 16443613413) (lf 16443613413))) (node (node (lf 10035389090457605734408) (lf 3260781) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 97318524510375) (lf 139650057355316) (lf 97318524510375) (lf 97318524510375)) (node (lf 8707854107422429315212) (lf 639585919246123016) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69826438094895) (lf 8560145024297365651492) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 12282224791) (lf 13691543628) (lf 12282224791) (lf 12282224791)) (node (lf 7852171315) (lf 74772361379848) (lf 7852171315) (lf 7852171315)) (node (lf 2023641) (lf 8559928838321111941132) (lf 2023641) (lf 2023641)) (lf 16712130743))) (node (node (node (lf 11208302727) (lf 3375385) (lf 11208302727) (lf 11208302727)) (node (lf 88255274414894044026257412) (lf 918829986595848220) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 69823216705591) (lf 130856850292846) (lf 69823216705591) (lf 69823216705591)) (node (lf 1843297) (lf 8560172033800502018062) (lf 1843297) (lf 1843297))) (node (node (lf 918828891648401540) (lf 3293509) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 26941055082509) (lf 6641611587432091074604) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729796874249) (lf 950367285460631602) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911047) (lf 1044931881311469616) (lf 16040911047) (lf 16040911047))) (node (node (lf 792721505079361672) (lf 3375481) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 105015105872015) (lf 123157785346106) (lf 105015105872015) (lf 105015105872015)) (node (lf 1071978770998018190) (lf 6272631650169745866760) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16040960233) (lf 9002803832771928522790) (lf 16040960233) (lf 16040960233))) (node (node (lf 88520954912905) (lf 7379382255796850196496) (lf 88520954912905) (lf 88520954912905)) (node (lf 16443154581) (lf 1004399483322499084) (lf 16443154581) (lf 16443154581)) (node (lf 5973385241) (lf 1044923083876270092) (lf 5973385241) (lf 5973385241)) (lf 2056315)))) (node (node (node (node (lf 548883) (lf 8523800639) (lf 548883) (lf 548883)) (node (lf 1946329101) (lf 113259361976336) (lf 1946329101) (lf 1946329101)) (node (lf 12282405017) (lf 950363984509779982) (lf 12282405017) (lf 12282405017)) (node (lf 680011) (lf 7231889365801174908940) (lf 680011) (lf 680011))) (node (node (lf 110510650499205) (lf 3309861) (lf 110510650499205) (lf 110510650499205)) (node (lf 1035927981531652258) (lf 112158508154908) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 860289795624386718) (lf 1099000915631702052) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1876163) (lf 747678907372978196) (lf 1876163) (lf 1876163))) (node (node (lf 96217938911371) (lf 3424597) (lf 96217938911371) (lf 96217938911371)) (node (lf 8707655931444491223180) (lf 810743598760230958) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15772262603) (lf 129756532932688) (lf 15772262603) (lf 15772262603)) (node (lf 7315742763) (lf 130852622024784) (lf 7315742763) (lf 7315742763))) (node (node (lf 83418980840614172431630340) (lf 13087408144) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 97318524526737) (lf 136353267253326) (lf 97318524526737) (lf 97318524526737)) (node (lf 102762974726248130400632900) (lf 8781415865796572561416) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 68727329415253) (lf 9003074050948594499626) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 1089541) (lf 3187075) (lf 1089541) (lf 1089541)) (node (lf 8191210140627843104910) (lf 98966247473176) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 105015911276699) (lf 950352989795991572) (lf 105015911276699) (lf 105015911276699)) (node (lf 1728667) (lf 8707718963693170966540) (lf 1728667) (lf 1728667))) (node (node (lf 13624254603) (lf 3211569) (lf 13624254603) (lf 13624254603)) (node (lf 90068884532267570048622626) (lf 109961766567966) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 125907840344261) (lf 1098994318696153126) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047258181) (lf 855774099891798052) (lf 7047258181) (lf 7047258181))) (node (node (lf 44531361898509) (lf 3490145) (lf 44531361898509) (lf 44531361898509)) (node (lf 25841409253391) (lf 139649654702126) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344827939109294114897932) (lf 7231754255613330292744) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 110016824868412175078228012) (lf 765702101975515172) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1237015) (lf 11677491246) (lf 1237015) (lf 1237015)) (node (lf 102816619585683) (lf 950340894362599432) (lf 102816619585683) (lf 102816619585683)) (node (lf 974937) (lf 1071931485487497224) (lf 974937) (lf 974937)) (node (lf 1117027414004498644) (lf 8707908145663846449220) (lf 1117027414004498644) (lf 1117027414004498644)))) (node (node (node (lf 11074117765) (lf 3293453) (lf 11074117765) (lf 11074117765)) (node (lf 1351843) (lf 98959536488476) (lf 1351843) (lf 1351843)) (node (lf 8389091357) (lf 116009886548010) (lf 8389091357) (lf 8389091357)) (node (lf 15101305045) (lf 765699907113009166) (lf 15101305045) (lf 15101305045))) (node (node (lf 95117487743115) (lf 3178813) (lf 95117487743115) (lf 95117487743115)) (node (lf 8633913991695749628042) (lf 13422362664) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 13490512007) (lf 950367285326413872) (lf 13490512007) (lf 13490512007)) (node (lf 16443547813) (lf 801734202898137130) (lf 16443547813) (lf 16443547813))) (node (node (lf 88520417992841) (lf 3211631) (lf 88520417992841) (lf 88520417992841)) (node (lf 105015240155303) (lf 109963377180726) (lf 105015240155303) (lf 105015240155303)) (node (lf 61028331806735) (lf 738678308946083848) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040943823) (lf 1044925280483409956) (lf 16040943823) (lf 16040943823))) (node (node (lf 13745439023113) (lf 14228414548) (lf 13745439023113) (lf 13745439023113)) (node (lf 3557072917) (lf 1044951121154342920) (lf 3557072917) (lf 3557072917)) (node (lf 1728663) (lf 7231790286609372577804) (lf 1728663) (lf 1728663)) (lf 17114783927))) (node (node (node (lf 13355835527) (lf 3490073) (lf 13355835527) (lf 13355835527)) (node (lf 810742502000967812) (lf 918833285130780700) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 34638307647519) (lf 950352990869733412) (lf 34638307647519) (lf 34638307647519)) (node (lf 1013431976714764448) (lf 1098956382189256718) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 43431850270727) (lf 3424585) (lf 43431850270727) (lf 43431850270727)) (node (lf 3020201997) (lf 98967589650476) (lf 3020201997) (lf 3020201997)) (node (lf 99135754527527676485861384) (lf 1071972721737187378) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 9076870068535266164902) (lf 855781796473192498) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 3422724115) (lf 3539321) (lf 3422724115) (lf 3422724115)) (node (lf 7010555477762724118670) (lf 954865383906115642) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 44535523155985) (lf 738665111048454152) (lf 44535523155985) (lf 44535523155985)) (node (lf 15973843176) (lf 8707908129171172032550) (lf 15973843176) (lf 15973843176))) (node (node (lf 10805780617) (lf 86871082516496) (lf 10805780617) (lf 10805780617)) (node (lf 34638307680295) (lf 950367282910494732) (lf 34638307680295) (lf 34638307680295)) (node (lf 8120901705) (lf 6272631652368769122316) (lf 8120901705) (lf 8120901705)) (lf 17114816755)))) (node (node (node (node (lf 1204357) (lf 140204310388927) (lf 1204357) (lf 1204357)) (node (lf 10551960982613777399830) (lf 9664692240) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12215287960) (lf 1044951121556996110) (lf 12215287960) (lf 12215287960)) (node (lf 1007643) (lf 8781415867995595816972) (lf 1007643) (lf 1007643))) (node (node (lf 7379382255801213173892) (lf 3227943) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26940786663461) (lf 94568603549726) (lf 26940786663461) (lf 26940786663461)) (node (lf 1144019320927797406) (lf 950357389050527782) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1892547) (lf 7231916391796985692180) (lf 1892547) (lf 1892547))) (node (node (lf 113810124955783) (lf 3408215) (lf 113810124955783) (lf 113810124955783)) (node (lf 1433647) (lf 819750798014988334) (lf 1433647) (lf 1433647)) (node (lf 8634004080183119200394) (lf 1071984268823871592) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906726091) (lf 1099005863165591656) (lf 15906726091) (lf 15906726091))) (node (node (lf 117108257235091) (lf 1335324) (lf 117108257235091) (lf 117108257235091)) (node (lf 97318457409680) (lf 136353669906516) (lf 97318457409680) (lf 97318457409680)) (node (lf 102762974726246480931749908) (lf 8560081958509419560968) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 68727329300565) (lf 8560172052492199690288) (lf 68727329300565) (lf 68727329300565)))) (node (node (node (lf 4630585349) (lf 3293443) (lf 4630585349) (lf 4630585349)) (node (lf 123705863954585) (lf 112160387203096) (lf 123705863954585) (lf 123705863954585)) (node (lf 102816351084699) (lf 950363984912433172) (lf 102816351084699) (lf 102816351084699)) (node (lf 9224371956932425629850) (lf 1044912086343876620) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 11476885643) (lf 3326257) (lf 11476885643) (lf 11476885643)) (node (lf 102816082665643) (lf 123155906297886) (lf 102816082665643) (lf 102816082665643)) (node (lf 125907571875973) (lf 950357389318963242) (lf 125907571875973) (lf 125907571875973)) (node (lf 7315693605) (lf 1062939682751217700) (lf 7315693605) (lf 7315693605))) (node (node (lf 26939175837705) (lf 3228003) (lf 26939175837705) (lf 26939175837705)) (node (lf 61026049810447) (lf 102266661453876) (lf 61026049810447) (lf 61026049810447)) (node (lf 130306960629957) (lf 5460875831733246869512) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906676941) (lf 7010555471708161441828) (lf 15906676941) (lf 15906676941))) (node (node (lf 3691241495) (lf 13087703092) (lf 3691241495) (lf 3691241495)) (node (lf 6863008549520194945170) (lf 950350789967396872) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 778311) (lf 8781713103371979554824) (lf 778311) (lf 778311)) (lf 1103514964915290292))) (node (node (node (lf 13221798021) (lf 3375377) (lf 13221798021) (lf 13221798021)) (node (lf 1351717) (lf 8321826844) (lf 1351717) (lf 1351717)) (node (lf 8388976669) (lf 116010423418930) (lf 8388976669) (lf 8388976669)) (node (lf 794719) (lf 87970460336142) (lf 794719) (lf 794719))) (node (node (lf 112709673787525) (lf 3309885) (lf 112709673787525) (lf 112709673787525)) (node (lf 26941055131661) (lf 15033172008) (lf 26941055131661) (lf 26941055131661)) (node (lf 8486430125394151096454) (lf 1044957720908464176) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449944167) (lf 1044928582776586282) (lf 7449944167) (lf 7449944167))) (node (node (lf 97316510998665) (lf 3342703) (lf 97316510998665) (lf 97316510998665)) (node (lf 131404458762415) (lf 123157516910646) (lf 131404458762415) (lf 131404458762415)) (node (lf 100949364644900102929465358) (lf 801728703729385480) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040911023) (lf 8707908128071660404772) (lf 16040911023) (lf 16040911023))) (node (node (lf 10330573011789929414664) (lf 16644333688) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12148170917) (lf 1098994316682887176) (lf 12148170917) (lf 12148170917)) (node (lf 2023623) (lf 738678309214519308) (lf 2023623) (lf 2023623)) (lf 8121131113))) (node (node (node (lf 1122313) (lf 3440925) (lf 1122313) (lf 1122313)) (node (lf 8412526040113556504708) (lf 918836583665713180) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11732696719070832541742) (lf 950357388916310052) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 843877) (lf 747685509006147604) (lf 843877) (lf 843877))) (node (node (lf 43433863667727) (lf 3391821) (lf 43433863667727) (lf 43433863667727)) (node (lf 97318390292645) (lf 7527109346167288709164) (lf 97318390292645) (lf 97318390292645)) (node (lf 119310502109321) (lf 122608297836606) (lf 119310502109321) (lf 119310502109321)) (node (lf 13282128667113555558440) (lf 1062947379332612146) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 12013723795) (lf 3359103) (lf 12013723795) (lf 12013723795)) (node (lf 8781505959783715618958) (lf 123158724870216) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 53331750395977) (lf 6272640657369000624136) (lf 53331750395977) (lf 53331750395977)) (node (lf 15973810352) (lf 7231916403891613597738) (lf 15973810352) (lf 15973810352))) (node (node (lf 7969714099905612644488) (lf 927820693310341136) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11437512784544503480342) (lf 1062972117002059788) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14564368585) (lf 738667310071709708) (lf 14564368585) (lf 14564368585)) (lf 16846250171)))) (node (node (node (node (lf 1204359) (lf 1148553160883421374) (lf 1204359) (lf 1204359)) (node (lf 88521357615247) (lf 918813497142902800) (lf 88521357615247) (lf 88521357615247)) (node (lf 16644489368) (lf 1071972719321268238) (lf 16644489368) (lf 16644489368)) (node (lf 1810635) (lf 792710505600253964) (lf 1810635) (lf 1810635))) (node (node (lf 900803498022609028) (lf 3195179) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 57727649128487) (lf 95668115193886) (lf 57727649128487) (lf 57727649128487)) (node (lf 1663171) (lf 950367284655325222) (lf 1663171) (lf 1663171)) (node (lf 1925283) (lf 882786896194338836) (lf 1925283) (lf 1925283))) (node (node (lf 7600770206283894702214) (lf 3391835) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 61026184060971) (lf 9371783754641110941742) (lf 61026184060971) (lf 61026184060971)) (node (lf 44535388872717) (lf 1099008066416705644) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943787) (lf 7010510435711887654948) (lf 16040943787) (lf 16040943787))) (node (node (lf 117110136316053) (lf 13087244316) (lf 117110136316053) (lf 117110136316053)) (node (lf 92487031319405306755432466) (lf 15033401440) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 9003002018649834406084) (lf 855758701360300040) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 112434676543674628493180980) (lf 1071953475720052784) (lf 112434676543674628493180980) (lf 112434676543674628493180980)))) (node (node (node (lf 2483200005) (lf 3178761) (lf 2483200005) (lf 2483200005)) (node (lf 123156108132504) (lf 136349643374616) (lf 123156108132504) (lf 123156108132504)) (node (lf 1126004372998078618) (lf 1044951121959649300) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8389402717) (lf 8707908114877520871436) (lf 8389402717) (lf 8389402717))) (node (node (lf 24740957921293) (lf 3277107) (lf 24740957921293) (lf 24740957921293)) (node (lf 129205167038635) (lf 11543085096) (lf 129205167038635) (lf 129205167038635)) (node (lf 7822338331541218279556) (lf 116009885892650) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906709733) (lf 801732003874881574) (lf 15906709733) (lf 15906709733))) (node (node (lf 10035244958226898321416) (lf 3342697) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 61027123585039) (lf 116560312827956) (lf 61027123585039) (lf 61027123585039)) (node (lf 1062970472097464516) (lf 6272532570977943535624) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1067481769849749676) (lf 8707655926492527198244) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 12282175639) (lf 12483584058) (lf 12282175639) (lf 12282175639)) (node (lf 8929061901273685835922) (lf 950357387037261832) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 103367511432038938879508502) (lf 6272532573176966791180) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 8523800631))) (node (node (node (lf 2617319431) (lf 3178773) (lf 2617319431) (lf 2617319431)) (node (lf 88253503491431971867082756) (lf 918828887084204060) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1423205655460020252) (lf 14161281104) (lf 1423205655460020252) (lf 1423205655460020252)) (node (lf 1843423) (lf 792711605111881742) (lf 1843423) (lf 1843423))) (node (node (lf 918813498284261508) (lf 3547567) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3020251149) (lf 954873077803057192) (lf 3020251149) (lf 3020251149)) (node (lf 57729259986953) (lf 1098994319367241776) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577798375) (lf 801737501433020464) (lf 16577798375) (lf 16577798375))) (node (node (lf 720655664502898824) (lf 3277173) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 131403384971431) (lf 109963645616186) (lf 131403384971431) (lf 131403384971431)) (node (lf 131405532684431) (lf 1062937482117349384) (lf 131405532684431) (lf 131405532684431)) (node (lf 140203773485231) (lf 8707628905994274553894) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10268893333) (lf 17046986878) (lf 10268893333) (lf 10268893333)) (node (lf 134702322573477) (lf 950349690724188172) (lf 134702322573477) (lf 134702322573477)) (node (lf 1777753) (lf 801728703997820940) (lf 1777753) (lf 1777753)) (lf 16712114409))) (node (node (node (lf 40134926082057) (lf 3440927) (lf 40134926082057) (lf 40134926082057)) (node (lf 88859811120685952419553314) (lf 13825064988) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 140200551866551) (lf 122606553006116) (lf 140200551866551) (lf 140200551866551)) (node (lf 876647) (lf 855771900063236116) (lf 876647) (lf 876647))) (node (node (lf 96216999387275) (lf 3408207) (lf 96216999387275) (lf 96216999387275)) (node (lf 130303739125925) (lf 116559775957036) (lf 130303739125925) (lf 130303739125925)) (node (lf 972888033719779464) (lf 1071972722542493758) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 15638257865) (lf 1062953976402378814) (lf 15638257865) (lf 15638257865))) (node (node (lf 46730922074131) (lf 3473791) (lf 46730922074131) (lf 46730922074131)) (node (lf 26941189333009) (lf 113263388508236) (lf 26941189333009) (lf 26941189333009)) (node (lf 12396576851988690042896) (lf 8560036922513145774088) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7852679219) (lf 9002803834970951778346) (lf 7852679219) (lf 7852679219))) (node (node (lf 10671579283) (lf 7527046280379342618640) (lf 10671579283) (lf 10671579283)) (node (lf 16577388723) (lf 950349690858405902) (lf 16577388723) (lf 16577388723)) (node (lf 16711950553) (lf 9002749775282748817420) (lf 16711950553) (lf 16711950553)) (lf 8389615725))))))
set_option maxRecDepth 524288 in
private def p40706 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b2c17f8270a067093c168906304dd2b0e8089077158636c24ffc3c1204e365412789ff05a209c413786cb009e36b4812c2ed1a6127fe1e0907b1b4a409c6ca824f13fe1b2c138827506120bfc00b801b005e014c6988d891a9a02941e983c51b62366c3c283bb07da419c1fd90611afa227444f882f1062225481987b1053e1f7c6d549ff878241ec6d28499049e36b48088db10d6627fc83b8ac31b1241f413a802f009e014c6988d4d014a1494812907fa0920aca83ed0111b6241dc5618d891b5a1acc1e09027049e1a341e383d3100e366c6a68fc51f722504833882f113a418283dc24f00ae1b4413a50798d66126401e852509561e6439750779b5a0f04127903104de36940278d3120eb150c2928afa93ff40446d88dad0782409c6ca824f0e161c343878daf1b122b0c818826f1b4a005402782cb1a62150c1b2852513fd2b0e6d683c1204e365412782fd1a620f1c1e98d9b1a9a014c0ba82750d1a1b143688fb9077a36ac6d2854307f60fe415b85251afa2b0c6cf50119b5a0f048138d95049e1b3c1388275002e006c017804f00ae014c6988da50a86353429290110e161c343878daf1b120f146cd8785206a0eec353842d056e0fec36e8d9f1afa36ac561c29f06422b0a808cdad0d6a149424c86cf204e1cb44a2883511c612ac2c583c51b3640443ef8778a0e70a040308d46a0e320d444b506f83d2356a836c49d00de157c37384d6a0d71c3c15750698e2a1c5c31b506185a2409c8308d94a0cf36246ca8ffd0636102c6cf5065912625c44565063809e34c481382e91b29418682f82af1a621c3c1848daca0bf029416b82aca067126413f86770daa1b6c81286a71b5e14943898daca04f409c8194549849e0d1c82e82730d121a2c2a4505d8026005414886930595416e1a382c8a0b305bc1cd50578e221c3c6d790558ed236b2811c32d1b120c5c19d83392045414e10780a505be11641569051a092233a827c49b00ae1b44260504d8936015c36884c2a09717e42d2483990722192824c9711139411e44a903f92e622ea81bc1591ab51526148801d0595150e2a4861f0a85409e127830506060bdc6d68d311b1240dc8138da50da240fc13a50458a221512821c01f099e06a43028504a083089411e503fa04e369436883051b5a0c0c69882f71b1240dc38782d107820f8c6a6884707ae366a81ec9492077249442748478072083c24d80a5049610a40b782b3113a20bc423885f0196064428c858b0989409e1818d3105ee362405283051b5a1c3c12582d10d6a149401e90272076366c21482b3113a20bc423894101961cbc10788071a9a0fa46d8503b807a12641ee83df1a9a36c4107858d019612ac425903992ca238a813c3031a6200f41828dad0a4a1ad424c82f71b1240dc052870f04960b4412782750d1a1b3c6d888070e5e25044a2882f106a227447182b30956108c214858d1b36409c6a65037814a1c3c12582d1049e005c017805704d2014c6d28d4d09321ad4292820f0196211c425882f106a227447182b30956108c214858d1b3636c481ac785077940ce12790311b4a40cc00a802f009e014c6988d4d206a09c41e083d707ca366c6d8824d02de1dfc2c6820f0322217c41788b9073e108c21484251b12367c1a482c6a06b014c6a6804f1a6200bc00b80150932093c345868d0d521b1436586cf04da36ac6d68db10a4a163425588e111c620bc41a8893126a212c81a8d89014a0b8c10780caa06b0b2c18b834d06960d1c6d78d471afa1c3436b806104921a1c142877f07da0eec6cd5033a0623694127826f04e60f041f183d707ca1a2c35486cb1a9a366c6d88dad02de1634126877f100e1e7c4ad882f11720e7c2118429084a36246cf8349059140c612780570da209ca817c945205b2594445502b8d6e00fc13350298e4602e4166502782ea0ef2812c84711c2032c0c584aaa047351c6d790218166407e38f82caa03b1cb480dc89d12e225024ffcd3106f2351c0b0812d13fd406632785f50cdd405e1258061065e0a0280ac857202725e443d41258b7e21fc4b689188247048c00e8124a0231e141ef87b4a01f35bc806c3cf1a99402e02f86d90501402605c8636a00f02cc38c82cea00b1ba4801c7130ec9400632f88190c621582574c2d508522ba27ffc95911e13ff66be8d95063236227fdc65f0bfa19ba6b8c29f052e35c27fcc65f0bfe19c27ebc65f1fad3fde3308fd489eb02b417c80dc89e313d427885dc99a3334466785dc97d72fac5f685dc9feb1c841654ff38cc6125c63d4ff188863fbe3fb87f50d4d3fb67e082331fd7080401645078db20a0a280c5070b8a14027f4c49b0b3a1b342624fe78e3a1c6c31b46fb92ea243237cc6fb0cee1be27f2c6470b223f8e108890f1fc325b443b4fdf8c820844334887512ea24a27eec50b0a513f6e2fe865f1fa6187c3364fd98cc2132c7ebc50d0ac53f5626585669fa7132c32f85629fa31fcc40e4fcf8cbe19443364fcd8a1a14fa7e5c6630f9e1fcc410836508813f2638f82ce9f8f07644c0c87b12f2219a21ec8831262260221dc43d0c6a10ea7e2c70f0e553f0e36b87110e953f060e081ff04653efe1b582948c13080c11645ab8b0216ac30485929f7b06dc10b40af815602bc31b4fbb84960cd421382ae9f7305d41dd4fb7848e098a7dac04d01bd) (q (ReplayFast.packedGroup 6 0x36c41ed88311b5a1adc1308263201e00bc0218175218e3692418c2550f0a20c41ed816b1ade091c5e48bcd0d8e14dc12f8263201e1af43588fb91b4a36ac1ff849b00aa167427884c28a6f1b1c0b58d6f005e010c01f803b1b4a3534698849b0b3a14da5e5c2470d760f4413048359afa365441a8bcb07820f6486050d79b5a43564038fc4a04f409c6d68daf21a71c3439550c5814604b406350c182d635bc1238d9505ca353401f90c0906b224c0b58d6f048e0fb441a827d0cee000486290b704c543160b582e51add2f2e6ca825502d635bc86283b707761e146d882e502d635bc35d8423048e0f44130888b12ca234c5e550d18846433e403845aa18b36540ba90c4a19b146439650cb82d635bc16882d3059a3622862c16b1ade0b940b58d6f1a9a00fc123900f2183097c85bc88912e622bc1c250b5848e0b4c1565079859e362241ac16b1ade091c1f683fb1afa0a5c13f41df814a05ac6b78d9f048e077c21382ac83bf221c0b58d6f0076091c4508835117a42d46be81df04ce097c35b86b1052e43146d6483187b60ff40bb83ba83bf228441a88bd216a35f444f8831112a2504470888702d635bc01d8d9f17922f341e090b71b5a1c3c35b8fb7053636ac8608db107960f5483c8d9b1a9a369424d86c300aa43243ee88010e5e146426084f107fa077c20b50c98d86106421083fd07fe07b427885dd0dc21c22860cd7d02d635bc443803b0d6e3edc14d8dab07821f7c3608419084206fc8608d9b081a0f243e58d4d203a1ed42ce8da4a1831b0486050b7878205ac6b78247216e36c436390c91f6e19dc358827f1b560fbc8608d9aa19305ac6b78297053643166ca90c38eda36aa85ec5f70bb942de0b583d11add42d6443816b1ade00ec6cf8bc9179a094485a8dab0dc642dc6cd90bd0782430c8628da5203a36b48648db107aa35341fd82931f7201c403987870bba1f8c20c50c98d7e4302863c59d035543160b58d6f218a0f446d850c58d860f0486050c3878205ac6b786a90d7636c4860c785217f1f7c3d850bd8dc609440b58d6f048e099c35486b70d761af46d68db11b4a1e1424d90bb8e6a1a9a85bd0b51b561b8c128888702d635bc01d8247085642dc133867b0d6e1aec35e839d073e36b46d88da507da05bc1498d4d00261cec7f450b7a16a36ac37188e102d635bc1e083c9079635346d887df0d821c2426c90b71b4a42e62ce87b8a16f05ac6b7803b09321af4254858b0f7142d6443816b1ade00ec12386b112c6099a859c073052542c602a8fe892c70f04128816b1ade403c1e183d11b3636c41fd87851f7120ee41d8962927722c44b2893aa15f081c102802ca15b1f5c6d850ab8496109c82950a988520e7a853c24b112622741408009056142964038db0a14736b4850c8070e5d425e4509071202d41863888daea04f201c6d64bcb9006116a5e3c12d07052b0e1948384937334c46d6849b1b4a150c29289b894df081421f49ff8f0a36c24adc2251ab5248e124831704fe0a041f780611b3e0d846a3487192ca2512417c58b0b1a36943bec49b0a6f14ec262453189321ae42c684aa8a4714dc298863682d7409c6ca824f02d60b442918273009e0ba4698452382d6409c6ca86cb05d636b20b5ca6f1b6220bc017804f1a62015c6d280531a9a200c0b5416d92e222e20b5c20f13fe2f2c5e3845f0b1a1ae424c88d3106a2184471895d0322064c25484ab0f3e05ac0b685f10a46146c3be86191246076441ec83d10e120be5378db113fe409c12790971a9a2b0c6d686b3100e428c1eb8d9b049a1dfc0b7895b105e22e41cf84291b12428413982fd1a62083c01c845f210a23648339060a147093c13a90a18d8a1de284fc6310a8942163cf819112c320e44b050619586425c6a68a6f1b62162c2c68da5093641824adca6f1b622b0c6d688070d66425c6a689ff1282256c3cf858b0b1a369424d86d120c3131428c90849587425c6a68a6f1b6227fc12786cb04e609d417f83d71b122b0c6cd824b08521dfc0b7839f20c2427645e89651141426e38686d721331cac49ac687128225c449a5077a0ee22e284bd027049e0f8c13a90958d8a424e3658778a1230da46cf508fa0de1082846c3671a8d422e03785dca113126c262508780e61772842ca6f1b6236b440386b30e61420e24c84ab0f3e4206472907d92aa257a83bc971119d4076387824b014a149480e502580da0a42424c389109240464b988ae94df404481982fd0d9e0bfc12790251a6236b44ff805704d2014c6d285431a9a14941078a6ea0671b3c1279032a0231b3c127901120670f9413850118d9e409c12790110622013c812c3e504e9407680e82b0a0233624367824f2022108c2148d9b07be40d400b8274a0230f948084ac39b12409c6ca8ffd063a2b0c0368d46a0230c246988d8904961b3c4ff824f04ea004c0298d4d20a62b0e6c490271b2a093c18b8ffd063e0a443748dae93ff093c1e0903313fe108c81282d1158609d400b90771b62404481a82ff1b3610a46c450778782093c561827500a641f2561d02505a240cc4ff824f0d962b0c6c48429210140961e090271b2a093c138826f0d96013c6d6902520ed42066cd84230782109c6cf83f907720edc3c281751b6241f61e98d4ca0cf20ec4a5506392e2224a819c24b1b120f0412790331586) (ReplayFast.packedGroup 6 0x35bc12382db0eda1da46d58daf0d621c4436b82b311422594445893712c6001c01f86871a9a1dec1ec8fb892c705ac6b786b1048e258a81ad03701cd409e6c4841d204e34c481b80e0a04f05ac6b782db001a108c20e8247007602943b687691b5636bc3588711056622844b2888b12c7099c131896310612f2e012801702f22f2c168800d02d635bc5e48bcd05de0b6c1788d311b1236b421c80e50a6b14d429e8636979705ac0ba8d4d001a0ed41d48169002e009420e900f179636b481a90271b621b1c432c16b1ade00fc12387b10f6e1f7c2c58dab03221ac44328267124a223a813c16b1ade00fc12386bb204d415e2668504a06b083c6ad8d3102b20c1c06e4bcb82ea05ac8078d6f048e3534815888b12ca234c0068423100a116a418c29b1af91a7618b832d09e30a346be400d883a05ac6b7800d04aa2f2c1dc87851b620edc0ba8d4d07aa13c441887d5048e1aec01f8267111a2554431817902d2431c20d820f039a34c434e818e97970fec6be83f91b3e0fb4278800d083a09540b58d6f21ca36c43c29035004a05d46a6900f007e415c5e5816b1ade091c35886d90536099c86e8971110d4396006816b1ade0f44536816b1ade0f4459b844f1689438e0ba90e1809a068a86ec16b1ade091c449889d04fe20bc18b833b1b123f246d750d990222e9a86bc76b0eda36bc6d686db0e1a0cec868c8110e91415e0b58d6f048e1a2c35486c104ce36ac44386d9053625c4449905704fe0cb46c450c789e2003412a816b1ade091c1dc83b70f0a05a40ba8db11a9a1aec01f83d5204f099c446895510c606340e6841689e305ac6b7825509e21072006c41d04aa05ac6b7800d09e30bbc16d82f11a6236246d680ad0e32431a006c16b1ade0f6c6d886bb07b2353401f83c1083a09541238267110e25c4449889d204e003427883bf07da0fe41fd8d9f1afa20bc6c482f9015a431c16390230e3e432e1a58daf1a8e1b6c851c061050920be1968427055e0ab433f8009050913c60b58d6f048e1aec1e0803f04ce222c4b28945004a005c6ad815909ea037406f8d89060e13c234ec02b002e00945e48bcd0b1616346d2882f0d3a3622417c2f9218e40a43458721098a14e431b469d8b1a36940b58d6f048e1aec01f8267111625944a2869d0d92435a34ec58d1b4a162c015801702d635bc35d84c5105e13c628c8dad100e1c3c397400da04e05ac6b7824707b636c435d83c107b2353401f8267111625944a2888712e2227420e869d1afa003414d84f0a0e71b7c353469d883a09541fd83bf003e0a341a9834f068e36bc6cf8fbb1b11003669883d91a9a083c813816b1ade091c1ed8db10d760f0401f8267111625944258945110e25c4449841d001a1a7482b86d909e313c46d5505784aa05ac6b7824720ae0b3c01280b3077e351c1f680610505415e0b58d6f048e0c5c1a590728d3b34c444e816b1ade091c6c480a5018e04a434e905705611c2e3b48dae8d3b36240b58317066236bc1cb87690625003669883d91a9a083c813816b1ade091c1ed8db10d760f0401f8267111a2554431888b12ca212c4a2888712e22274449841d0e16428c28c800d018e04a434e8d8905620c5c1988daf0e260c4c1cb469d8e1605ac6b786bb0e3236b4403872a801b1a74345816b1ade00fc12a82470012003405281911b12162c2c6871f1b4a36bc26286db002e0a0c1f683bea1471c2c0b58d6f0d76032c0528d890e32428a863c2f90599409e20e83c107b235341ed8db1106205ac6b782470d7600fc133888b12ca251427887d71b553ff6267802c90631dec0b58d6f048e1aec01f8267111a25544af88030f3513c60b58d6f0d761dac3b69026883b09540b58d6f048e2f245e68d9510620a5c1528d7d1b560fec3718293003a007c0398071083a0edc1df83c107b20f6c346869b0f0e35346d890cb0bba00fc35d82670fc6223c384892509b213c44738da5106b12642c684a8883b36540b58d6f10620a5c6be83fb04aa0a946d586e3052601b46a3807100e6008c00f828f062e091c5e48bcd084610741dd83c107b20f6c6a68db1007e1aec41a82e51b12099c162888b0d4e259435f88d321a236b241ac24705a6029c15688a112ca222c133441d8d1a1e1c1d585dd0fc6107430287089063365441a8ffd10620c5c86c483187f60954863828d08460fec12a816b1ade004c00e801f00da0eec6a383c107b636c441888871112222c4b8897312ca227445788d321ba362418e90df814e42d286ec16b1ade0b942168d9f064e43441c18dad025204b4698830101b9431e21183fb04aa2f245e686950d360ed43c3878507560a546d88013003a01cc038806d0bba351c86e8d89059610b41688d9f064e431a86ec16b1ade1aec123831d05a6029c15688a112ca222c13083d51a9a07b40d150db84aa1a4c34d8295003e0efa7ddc7111f753ff66ca883507f63ff486cc16b1ade0b94863d0b71061430610790c4a12305ac6b782e5048e0ac485a8711084e42446d74ffd84aa0c5c7fe9079803a009414a8695077d3ff618b82551ffa0a5400f806d077e351c34d831d20f13ff618b86930dd20b3c6d7831f1b1120d66ca82551afa20d418b83231ffa0c941908d471b5e367c059871f085a0b3a41acd95106a25c44438830979742fc6d5483182d635bc12382e51796))) (q (ReplayFast.packedGroup 6 0x1c44262495d9b5e351c4adc711066e029c15848d586a21b8c812486580c20cbc1238865050219dc33f8261086213c2432c247112622544b88973110e227c130867909e101ae03585dc8f6b17142e390008b33255446a44f1814e0cbc15844c586621b6c853442f84aa0d3c205828e883b193c2d141df816641fa006c42f07f635f41fc8d9f001a0ebc1d883a307da107412a816b1ade077c2cc8d89098a0b4487582f11a6236b4056871909e20b2a262c5991b1205ac8078d4d084635bc12384c5110e222c4b889651126234c3da8db110ca408c573834d2195219617d82f91b5a34c4403820f08b91ed66a6816b1ade091c4ad8dab05361b6413f82832046016c00582fb05f20af469889b9005a083c02c86cd10c913160b58d6f1a9a00fc8078247098916660b58d6f1a9a00fc807824705b6257c4b88887098b099c4b186bb1b56256c6d841df885e0fec6be83f91b3e0fb420e816b1ade091c262859905a20bec1838d891a620cb44af897103bd1666262800d02d635bc5e48bcd0b3236945788d8905b62f345e4841d001a13142cc8da515e2362421783fb1afa0fe46cf83a307da05ac6b7824712be25c4443895d15da258c35d87b492bb05ac6b7803b1a6214ec4ae4af18d9210dc21c87190a461cfa576c00d085e0e8c0b58d6f048e2f245e6826712c60f443dacdab1b621f7c8644599898a10bc1fd8d7d07f2367c1f6841d02d635bc12380430b32362416d87b5110e25c44afc893113a20ba3dac96321851a760b58d6f05b6091c7dd82ad1b5e029c1ac8d468b33095421783fb1afa0fe4262800d083a2f245e68437087216648758d310a6a25722cccd9f20462bac278c34d21b91316217800d075e0e8c0b58d6f1b5a0bc44af8d31098a13c483a8da489e32c3c0b58d6f1b5a0bc42ce8db107a22bc2262c16b1ade0954006842f07460ff41fc83af07f635f46d684f1110e25c4449895f1a6200ec12383ed05e222746cf882f1b12223c49288e70d6e0ffc5e48bcd057a1ed419c8d47098a162c4ff8da5093601542cc908b005913160b58d6f048e10bc1f682f109e2221c4b8889d07f635f41fc8d9f112620bc6c4800d057a095420e83a3075e257c698888b12ca212c4a2894d15da1a7428c85251b4a126c02a84c5097e00b436190428d3b05ac6b7803b048e032c00490350d3a0a0a81ac16b1ade1adc33f872c8f6b05ac6b78247085e0fb46d682f109e2221c4b8889d07f635f41fc8d9f112620bc6c4800d056e0e8c1d7895f1a62223c49288e70f6a2c3c6d285430a4a2c8a5e5c67f05092c3e02a81aa8f6b05ac6b7803b1b5a1adc2c589ff1b4a16746d883d1100e2c3a278c16b1ade10bc00683af074613c401d895f1a6113c63da896512a205ac6b782f1085e0fec6be83f91b3e10744b184f08f6b05ac6b782f10d6e10bc00683af07620e8c1238bc9179a238c4af8d310076099c4b183d11b5636c43ef86c121921ed46d2858b13ff126429284aa92bf013483781a292bb013481a495b8d8242fa34ec29b09e3435c6d5442f82d635bc2178dad05e205ac6b784f11a6200ec2178dad17961c2c6d886bb001a108c12a824713fe201c133888b111a25944aa88d312be11741078aed1a9a162c1ec8fb90ef61e7a278c42f1b5a05ac6b78bcb0e1636c435d800d0846107412a824709e20be46c489ff100e1c3c4ae8267110e222c4b88965113a251483582b30e5e0c5c34e80a1014e14646cf8d47029a037c009895b023925762178dad083a13c417c8d890e1e2f2c3858db1100e27fc0b58d6f0d7600342118255048e000c01f82b31a9a22841ec8fb912ca1dec4ae879b0faa1062278c42f1b5a2f2c3858db102d635bc278803f1a9a0f644ff8af1900e2bc2278cbcb13fe10bc6d6816b1ade2f2c3858db10d760034211824704ce222c4b288d3219d10c68248886885f05ac6b78bcb0e1636c435d800d0846107412a8247086213c41038437040610bc6c48d9f13fe0b6c34e90e704ce221c4b8889d1f760ab46d780a5014e34c46a38307029a0d6406e90e980260472873c16b1ade00bc021803b1b4a34c429d830701c91c2e12a83db0f0a0eea34ec333065a1a746a3806d1af910c65e5800d083a09540b58d6f048e1e2421c8431077636246cf83c107b20f6c16d8d4d1b6200fc35d8267110e25c444e8fbb0e1513c65e5841d04aa05ac6b78bc9179a13c428c85230a6a369469886bd0086439c87590e921d605ac6b780430d7a12645e5824713fe2bb4133858b111e12ac876c92511cd43ae0b582ef1add43a60b58d6f048e032c4258965111627fc13350e7814202940518d891a8e0bec38c907f86960b2a576c20f1a9a356c1ec81e9034d13c60068423083a2bb427849ff84aa05ac6b783c107a227fc1dd4aed85f636241838d31014a05ac6b7803b05a2091c3b687691b5636bc4b1871120fe221a278c00d083a09540b58d6f179a13c421687191b3e439c16580ad016634c46a382ef0ed236bc7e8833f10222bb2873c00d085a10741a3834d21ba35f2872d063110d43766d78d9f02d635bc5e6876d1b563f44863c29b204f204456e44f182d635bc6c482db204e00bc0098d89001a108c20e825502d635bc123876d0ed236ac6d789630e22221c4b8889d055e0c5c19884f0a06f1a3434d873ea04f409c0508d89001a108c20e825502d6) (q (ReplayFast.packedGroup 6 0x1cb2003c42b08f209740038d9f062e00346cd816b1ade091c01f816f2056099c6d686770cf219ec1cf88bf12aa254c3b390d11b5d11e621583a11afa1b8c12880010252097418b800d1b3605ac6b78247110e222c4b88965113a22e4469845908b611e42628d4d02de083c82c839f1a620fb43bd868305260abc009801d0046362406e850785761a9a262c25d0856222c4b288d308b611e4447892511ce0e846be86e302d635bc40288031b5a36c429b83e70fbe09fc3dc87091b4a162c26c84990d7a12a223cc6bf0d8242946d64477926221ba215c00d1b3605ac1e18d6e879702b406e43a1801e36540b58d6f052e00346cd80071b3e0fbc12e8317048e09844438971112622e413e800b07350e0e2ec84fe84cb05b4443400184ba003c6ca80071b3e0c5c0068d9b02d635bc12382651a8e00046be836b06ba36bc6c48711055e096e44f8973115e0e22000c3ef052e0e0c458896504b60002132c00f1b2a001c6cf8317001a366c0b58d6f048e09946be83ef052e01841c1906504f909fe36690b884cb09740078d95000e367c18b800d1b3605ac6b7827f07820f246a68265115a22cc4b88955113a236c4c590df1b120d7c6d7881108ee11e41f682131ab607a420d823f0faa199c415427f84ba003c6ca80071b3e0c5c0068d9b02d635bc13f8daf06be362405390b5113e25cc457826484ff091c4088389116222b44b28971111622f44a6827f04ce00141cf86830d021d2213fc6770cf21d22132c00f1b2a0c5c1c4425d800e039e6cf800d084a366a007c0071b3e00346cd8425001a366c12e8db10efe05ac6b786bb07960c5c12383a11b12039c6be835306a209946d78d47014e0ad44508965111622f449b839f000a003c133868705ba1b5c13f40e7874236240068d9b04ba36c43bf816b1ade0f2c0038d9f062e091c1f7839d117e255444c88a30856351c1ac8daf0e221b6c073442b814e01845e582b4874300346cd825d1b621dfc0b58d6f0796001c6cf8317048e0d2c1a3834d1a8e35f46d783ef00c21b6c1ce9047050909760b58d6f0742097435b86b104ff430c6d6425b8cf619dc1238897117a09fc12d839c874319fc1d08daf098a41521d0c00d1b36001c6cf8425062e05ac6b7824704ca35f433f800d1b36001c6cf83ef0e2236241a58d4700c20a1444a897311761a0c1e1839c84cb0d1c1a990611b1109760038d9f062e00346cd816b1ade091c12e826507da0fbc6be834706a60d446c48daf1a8e10ac36b80a71b560ad4450876d12ca36b444582dd109d09961328daf06a635f436c876b1b55099634080071b3e0c5c0068d9b02d635bc12386db0dae35f46d5834706a236246a3842b014e0ad44508965117a0e841ce816f078235343ef908e84bb09746d684c504ca36ba262c0071b3e0c5c0068d9b02d635bc123834d06a60d646c48d7d1a8e141c1f78061114241c4142426584ba36b40038d9f062e00346cd816b1ade091c2628973113e141c6c4834b068e351c6be806107de09941424507848e10ac16e906a898b001c6cf8317129e434212ec76d1b5614dc12e42d3829a0372132c897102225944a8874884bb001c6cf800d1b3605ac6b782470786097416d8d8906960d1c6a38d7d00c20fbc14d850721ca099212ec00d1b3605ac6b783c3000e367c2128317048e099c443897111262274157869d1b1235f41a583ef2146351a073c28500120ad2003c16b1ade13140738d89000e0b4c16e8d951b5a0d3c6be829b2185039e262816b1ade0d241ad8d95052e35f2003c4c502d635bc123800712ca22840738d95052e35f41b4836712b9001e2628317001a366c0b58d6f048e222c44b893704ba19f41a7835506ae35f46a38daf0536018438886db1b560a141f680071b621f7c42784191b5a0f0429b8266800f091c1e5877f000e099a427c16b1ade091c3ef884e8cfb097445e888b098a05ac6b78d95052e0a946be8dab06d219f43ba484f88320f041f3902b1a9919f60068d9b02d635bc123867d1b620f2c3bf8267000a42a233ec40102d635bc12387df0a6e099c1e0841884bb22f441984c5001a366c0b58d6f048e19ec12d825d1a9a05bc854425d82d635bc35d8db10d6e36b435e8da5098a097433e8679062e091c02a859d1fd2146429d8d31014a0ac44528925109e03244328d95069e0d546be8d4700c200441f3816903552196262816b1ade0a5c096908d1af913160068d9b02d635bc12384c51afa0d3c1ad836906ce36546c48daf1a8e0b4c388895b1142229c4b288dd1116252c13083c107920f2c6a68db110ca1aa435e86b11b4a36ac2ce87df0f7121960068d9b02d635bc13083cb1b620f246a6824704c600bc02185371b4a36b48668fe88003091c445889704c6000413e44c5924636240068d9b02d635bc1e182db124636240b58d6f04c221944438d4712e20db42628dae800f001c3434923801a366c0b58d6f06920d8c6ca8daf0db6248c4498971110e0b940068d9b02d635bc1e1826182d635bc123825f04c200bc021803f00761adc35d8da51a9a34c46d68db10a763fa2587c719015a0c041664af1a0222222576c0b70c6d2b9e1a487190591039e1ab906101cd26e612a907881cf05ac6b78247062e0d5415880a71a8d038e071801501cd1a7618b83470d3a36224b1c71920b5257e36687b0898b) (ReplayFast.packedGroup 6 0x1644891c90d12ea21a40e84a9795f22c0c57f91290bc61604895823704762a5c4fe81f91f9e2bec25180c11fca062c891512b8cbe19d2432c4c91fba13ac43288f6a2532be45808b03160a178c3268825160e1f0c892c26115e9440e5818b0515df1054575c45515dd098633186570fe60984881881910362bcc5758759090a2bf454b857101ee07e40db866910f60852891c41515dd448643784e8960744843318b051606098457a4b039606107a837d06f0fb141e607e8103005938c62f9864d20f12c0e5818b051c6218048914e31960a38c457ac44f15e938c65818b05224a2afc890866d0c9e2bfc3c8865115f6187c3318675046e08ec54b89fd01c6030422a8aef1c62239c57e856f01e638f46e283db0246120c83f4e3195f62bfc4d48af90de6128c2bc8e371c621b0c25e512783764042892cb03160a448e4148b00a2432c0c5828823160d447e11b8896a23b197c11b8676a23719740d88216a23315c487a4fe9849e3fa288bc17d03a123be4b688ee91bf36bc0e8487991be21e288ac1bb046a024c0fb50b7891a42da45ec9651179437686e89fca22708d40dd8665072604240b2822b010e02340ff8feaa223197c11c8672a1ef01f487b510f8cc61d6440c881d0bae1f3c247810d0acd4436379807d094613ba12ec66509160972885c6650eb2042c40c85d70acd442647e88ea9fab19947ea510781ae00b27eac11b1fa944162c08590a207120c40d51018362060c32390ff8f2a20aa336c65f0cd943f632390fb830a20aa87cc07d028d43de85f814511de25b442c50f5899213b2879c8fd10ad42463259090a1e321fc877cdb107ed20de0088925106d43ae35f86a6a1cf06c40ea50e580f207627dec65d08e63ef286fc66304c1437657d80e3018215ec6f250d78cba11bc7de48e78996239a868c6050126059c0b280a901ca014402684ff0bb207da6c1cfff10d9217646f885c9aeb36d46ba829b1b0523f64bc88fc9173011406e41db84a622e20e8c1db0b620742867c471204119c632f82370ce143363f28bcd0d3942de33190b6a19715d432086570a16430c42b885b12f2256447e892d0aaa16b433445af8b6216bc1fb50c98b0217940c587950c8e164a2cfc5830b3d430e060856f028511e62c18478a17f1bcc2f7807d099215cc27650b9895e150a85bc75b103942d63e286fd0fc942ce2ee87e50e0e135a7e5c6630f86206a4bbc7cf1f9625da6c8cd911ec20a6479b50a98d2e00b2498c109048924162f390189157237c45548c98cb6232c464893112da24144be85570c26204a810c27b07ed3f864bf88a992b222a22d1c5830b453f2e3f9847f0406428c2208fcb204121ae32580c110d63f8410850a782fa074a83cc581030a41e2852c1a1033200b2851c665038e080c119509181820842847c50d0c6d42361fd83eaa117191c0c281b1105541fe3108623087d41e63c88592912f199444b50758cbe19c2466c6230c362332837c6fb12d1418604680870059416e2c084a30b1d23164bc88c48ce31804338475f8ebe412a82ac4c9122b25e448a85bea0971f243e686a6a08f233c22e50438cbe17f4336503592fe240e4ac8902a04706143c8882aa03f01ec0ec5019830a0752808c665090a18222d1c19f0b4522667f78898a01f161c31b489988f610fc22083b111314006057802c9fd31b141384fd38bd215f4334441d8b061072442c8df11093eee328866e9b6325b44644daf925636b64b6886a9b371e644154d7d8f8a1f0435348e78eb2158246dc65703fa19a44938979036211a446d487b91ce21ea6a6c7f10fde1a9a5e6c5870fde1e2a5e5c6570aee19a25e4c583209525de33187f3090a20824b8c5830ca6168a4aec5830b45167e256859e92a7160c2cf492f926224ba4a8c67d10d1253e4c081d4813f198c246875b103d027604e8013013d1a76381869c8ec31d7c3b086a6929b1e8c3d486a692971b043db4937874610ea491c3a3087d243e3a688ed8ea61a9a473c979124d236e43d8216919b071c11648bf840203f4115482b8bce160441548bb91be233245cc719059522c64bc8976913f1c1c3bc489d8256084244cc2c50d4d225e23e81c70c110a26144840c91271c1c3bb426188fe0982445c4cb0a09220e060807b1a4921d6277886f921a21964ba88ec909f25b4487482b8b2607543bdc90d12ea21a23a4c6dd10311a763e186630dfa1a9c3f8874d103119fe49888828cfb25d443a46778376182229bc65f203113162f6866884c7010c13144798ca612b42d0442b8a2a3f4a1d0c0ad06be407a13fc6ed0dd61772130c7f304bb1f3c40d402f8d5a1f5c37a400f84a21bb485940078d3e1a4c0338290800305ac6b7800f1b2a0b940004005809a0392000c00f1b2a0c5c0b58d6f085600046d582a5216e0982000c42b02d635bc123847900021aa4361826700863692000c42b08f209740038d4d000200346cd816b1ade091c017839f000a099c35e86bb1b4a36c41f387df04fd00be0068d9b0ef61dfc6d883e7217d00060078d95000210ac23c83a11afa04a418b816b1ade091c45f8955128e228c262867904ce00bc001803b212234c46c480ad01ba0d7c1808daf0e1a36b2262c42b074235f4000812904ba003c6ca831702d635bc12382af1b120d746a3812d1a62013405680dd01be0c0428c8dad0d6e)))) (q (q (ReplayFast.packedGroup 6 0x45d634a87ae89df13bc437c86f0b1d0e960e183a4a05721fc480902aa2e716ec0ec5171a09620628b7c4a10a8515767f3855d0a2d45b62658562a2d714442a05169836607628b3c4c90aa9459602584bea2c7143c31b50598bb2158a0e4c1c920b145862ff866ca2bf17143364fe38c9a06147f18e30a2bb06c40fc8214a2b7249c8098214a2b340d42a95157894644148aac52722a723ec48851218c86128c8909104a2a30704016514f8456080c248514d817600b21d2c3a502f51ee628685608f671ee434687b2a29717fc8954af19f6e2bc41c6513b8a16155289bc6150aa9445e0e0817aa21f21bc275510d922a242a885c6e905292c063258185160143de3e7881aa1bb17cc0c28e3121a71dec0e950cf8c9e17d433650b380ae1b4413b50838a16154a82ec641228d2c1e4a9895d03421302581c05509812c062519105122620f44824afd8bfe3f3a57cc1b312092bd66d6890494571c9c3b849fd8d8612f2486c0111095098652e8b03121a17e413089fd15ea28ac29b8b010afa43742ba8af9095a2bf43838b05899613f2515caf5157e28ac13089fd00f22974582864d121a2c0c29b8d5b160202748a390dd1b5e420a57ac261048a29744868b03134f17e482e4261934e2be452e890d16062c1432685f920ba2c044128b0704c22bd2855c04700961682575c0690bb926a625c8952934f2bac52e890d0a6e2c0452e890d160617e458289a71352209489d8b06a10717e488b847895d729744868b030bf2269c4d4905d047e19943838aeb02b61ddc3bc871320d61cfc256859f09fa1e8426686a6a0d71b1c364905f8fca175c27e4aeb8e0e17e42c18b051352141444585d90bae133426790b30f562baa82ec64f0cd941660e1802ca0a7149c2a988fd11e9211e1e28846a057196489b501d8ae643da805d10b221d3fce35c9082905f09244174fed8496414a7f2c6651fd93f7e2c08fe48caf195c7ef4fd38bc644327dfc7bf219d236e2f688da9ae30b8c80e4ae7863642aa4ffc6651fe5262e32b8fd284c71af4131496384a2258a4bcc6ab21a525d61298ae689e3092427849738d6a27fa4b6c29d1ae125ae126905892cb0a8480549598496417a4abc24b20d52556129905c9287091c815493f846e292a10cc65d043109f6124827c927309447df439d849a0e721cfc24d073d0e6e126839a85030924140428584920a12158c24b05610ab612582ac8567092c15942af84960aba15ac24b0569129e24c84a68953126425444ab893212aa2cac5810b29099e12382668aab19642aa45938b02164a2c7c5810b1d165e2c08596843b197410e42158cba085210dc65d0435204e32d88128ab719642ad45598cb215622a9c6590aa5155e32c855684bf091c12f401192ca0042430c96510c121064b2884091a325cc468488992e62222492c973128523ee4ac88fa90b7256442d491792da245a490c96d12d524664ba891891ef25d447b491b92f2246a46ec8dd12ad247e46e893e91d323744744853924a214a422c925108924764aa898a90c72554431468792721a1a30cc9210c31246e48e86189233247c30c45bf923616fa48bc9190b7d20ce48b85be802320cc00842838db209241415149836e085e32e8216a28f17b4334c6570cd1167e2fb86530b3d45160dd822c8e93198c3a451158c0a445233bc6650ced14c6020853092b7092c4ad41df84a6077a812c25120490e8612983a0a00f094c8034ff584a63fd27e8c6631fa13f261298fc884ef093c13b4275849e09d225ec49b0979130e24d84c28f17161c3c5417b8b1205ea138c24f04e109ce127827284df093c137429384a20a4a14ac25105290b1e12982c68ce7197c339466f8cbe19ba148c25105210a3e128828e851b094414645a78b06169a2d0c5830b4116962c185a48a2f127c28b44bf893612fa260c49b0981158e330856289af127426b42cf84a60b3a164c25305910b3612982cc8597094c16545658cc215922b0c6610ac1159e33085668ad319842b448218cc6208240cc66310312076331881c9adf05ac6b743bd84aa0ef21dfc255077d0eee12a83ba876f09541db43b984aa0ee27dcc2551f7108c633282308457199411546098cca1822116c665045908be332822e9037198c40d481f8cc6207a8a1c5fd11c5428e23e90a2979b1f245e64b0f84a62c3a46ac25111a940a612990288a930bdc2a451418bfa3f3a7e0c6651f8144fe0dc81f6a21b15e4886513d838e121c119c665046544ee3e187070fca198c2c187ab0f4e1e8420b890f103e20642018d4d227313342ee5137842a18542aa51358f1a1f92899c01f035144c60d984c58bda195c0ec8daf098944be2868544a25b1c1c3f25129808a0252892c48b119943fe0d983f68e931f343a45019831243fa7ddc6df0e112bfe327904295f7198426585dc84c317a43e1826095e71f0c04f48bf8cca22fa54bc1b310552436581890d152d2bbe2c68cde921b2bfc582870715de28ac582864d121a06cc579841115d524360c285918bce180c2c0882b20321e3443487e512ea175c48684fd09421642471c65f1f7519d632f86030ce921c643888e2952f2bfc5818b0515f22a5c2e385ff1602178c3268825224a2c1a54bcaff15f22c1455f9129152e28ac0c2864d225a128c7e78afa91e323c44ac886d03a144b603f85e30b02) (q (ReplayFast.packedGroup 6 0x4aca96dc34d05954b661df83eaa3cb03cc80e4f1d8032009c06e4d798aee47926b2cd79054a0a7c1548d649af33c74153829b1af13c7678e8d68a5af3d041778e26a5ab02b4874d0e901bd4b4e00b80de9ef73dec16a82e51e613dee79e82db1ef53cae38f92249c433cac71082e51bf13cae17782e91e79382e7148fb91ba537ce6f982db05de382a6f9cf2b05be37ca968c2df05b637da967ce1105de3cba966d2cd05be0bbc79952cd9c2a0b6c6fd52cb865a0aba964c78d21f94b1e009801f034902c610f80b102394b169628f8105be38ba962c2e105ea3832958c6cb256209ca961c6cb04e53cde14d829f1e6d46d62f091b4a583217449952bf86be0a3a95ec0c1028d4aee6ed82db1bad4ae6027826ea56f1c7c1644f1d85423c7295ac02503554ace3658270a563006400d904a92731ba449c52af8aae182c33452ad903a207c3e68d4c8c1f183c48b52ab822e044401652a980a24a9e05480dea54b02b406f52a380a6015c2d052a1852a1f343748820a53f1d5c3bb529d9102240c43f865d01e6132448b929b8c1e15528d5d1ab10f94a662fa864f25261e147dc9294a52f1e1436387b0a52b1ec436685a0a52725744a9817500aa068a948c6210c461102947c75b103e20742e387cd0c4216844ae86cd1a994a3600980dea517145401652898ace15942ec92878c6608ca23cc5f708f14a162fb8504a5070b2c38f87190ee94a061918ec8a4ff013402885a0a2b31d1c264850b22b2204a93ed26720f23fae9338231045e07147f5527ba096207a93cc0ff020a00b2927c04f249d49de05481208ebf206c3af881c89bb15f426e52758eb21dda939c8070a590ee634683b8a4e31bdc48f8890a3cb128c264863b23c949be76f84291d9949b6318853ea4d7080c1174e7d89a6041c2b14b119cfa0f145884e7d9cfa0f3c756526990f6451a933c1ff038208b288bc1ff222d24f637b8083108a24f2932c04501bd498e47e856d24c3142c2ab525f856e10ea8a8c1c522a1253e0c285e703f2253a92ec1090461401e18a90070615415632c9054a4b71d6c3b851e59fba479447c925991de1f5c27452578ca219ca837c5e520de164a87dc647036643ea914c1f92235479e2f9807b22d1366e0c48d9aa34348a410e51338c86128c8f34b11878639d24a7c1b7129e4522556c4c923412a9e816884a953b2a7417282db05de382254eca9d1be20b7c7944a9d85aa0ba46f74a9b82e2072a4b7ce2705be3dfa4b3c013226516ae02986cf04ed137e26f85ab08ea11ac55345ab953611b458844df89b6119c2398a9c89b711bc23184711559075e2c084db1216244c37d8915107a25a40eb84df0fb116560d8894f2235137603d84c489b716042d5859509ba075c433883d122a25bc26d44dd89ba139448a89670fb1468603d91a08dbf1b8436f85dca4ab06c44a7525391ee14b2928c6430a5a454c2c9524f8d96493a45dc8bb1225493e1848276a49b06cc0ea524b8946441258ac47308ea2c52924c0150595366e3228d9aa48f128c8f252458602076a921c2b70881490615f86a6a47f36ec69c81371ca1486e90d84fca47b1d6c40f523b8306075291cc7590f7146960d89239234906b603c81d0834f06b400b81a6a4732bd443f52378c0648d638384fc9b3706cc6cd489d802a025a43cc1b103f2179c0c286472336164c4858913202621e444e8214a2af178c8ab498195f226047de5233809e0372918c0b3005948be08d8568a45b1c7c1af82caa4571d743bb5229a30a1562913c61f0cd9489605682caa447231443352218eba159290fc067225148764878818a437012c8445219893e18da90bc0f7042948563ad8fd089b7136c3ec5213817a12842a052118c7619a2907c7590ac1483680989271315482e2e28560a41311bc078821aa40f353440c520583fa480e2348218a4031b1c8ffc7130d4d47f61d191fb8fe610fa8d7c0f3235e155a8fcc2c5088147de0798140a3eb03cc10a51a583fa46928f9c079226147c636484c0a3df128c0c58fdea3db18047e751e19032206c3a0846123c215627dec1f91f7916d644285b5042947ae0fc8216a3d3135c2ee51e78b1e454c29751e58c863f748a9858ea3c7128c6f151e1920e221410c51b3a36608528efc6cd0979477605480dca3b71fcc41051d98bae14128ebc4cb0ac14756285891aa3a71f043c551d18b8e176c0fb51cf80a212fa8e6c6330a89297636684c284c3297413050838992420a8e5c1070059472626186c90a89471e119810f821e0454016493980da24e28e2c14b0ac5440e43d866894bb440c52e51c38f8620628e0c3b10f1546fe3689088a37b15ec33451bb9e163b0c14d8eb2a373240c49651b5a36a164a8dbd105236b1bec4948668a36716ec2aa51b188ca07f48a451af8c2a08528d6c5fd225546ae33e8210a353122c11651a7894214a243ac4a30c8621d488251a588da446a8d1c051098146860d880f303a6467e6d6902aa33b02a4070519ba1a6164a8ccc8ef09d5465e32281890f32164a8cac4a102fa16828b9d17309d5464e3188546a3231f3c2458820a31f06140e8518d80c6025a8c5c48523131fcc40d51879036206423087410436155c8c2c9031101460e02580450a85460629f8051098545fe02680dca2fb1f2c1d3878aa2f71a9c8bcc5130e9e15828bbc2030465) (ReplayFast.packedGroup 6 0x2ed299cc2a505464e0a672c401207e2ccc63d82a5054633ec9be8bc295434d7431486270cc619945508ce5092e333499c8b33087e0f5c9ba8cdd26ae2c62672c40f15424c2462a4aa186364d743318665268a1dac1ca8aa1092e104460cc6630cbe2e9c5cf882717452a8632f86651542103c81f824316663172550c6650cc2048c3148627162e33945998aa1087e306460283d705363002672ccfb193a0a849a14aa199ca2a829a2c6650cc20e5409193491842198c9aa9345092d4d566808ce516314d2618d86610cc62cb480dcba70e8e2e42802cfc52036256a599c6630cca40149aa8b18962f1ba41474aa18cc619945998aa108e62c5a992c45f018e235e81d88d6a5ff06541d24d1581664d2244ac3d7087d0cb6036828c8637225418d8d15065a4bfc9b79325204a4de637186e90eed4dde5e182a919f54dbe9af8cbb06324dfa9afc32116314c9631486270882324c9928c9ca5ff0cb418d935d25fe02cc9a49379064d4ce666686290c4e32d42209325884e4016331866516320cee555847516d90cb644a831b1a2a3334330866326ee4dfc19d832d19690cee44a935d26f20cec9ba8cdc9a2b22549ae86630cca125499682bd25fe4d249bc8c95864e32545de829918e90c9e1938297053a2ed2193cbb9054631b218dc895064e0c6c99686650cc6125c44a832718164d742008c0526f20a5c6004c0994322094509431b9816304418d8b1906424dbc9928c048637304431486271812110418d935e912b0c9c3328661072a048c9b38bfc864f225419383950cc2199454f8b1f964a03cc5014895912a2c7c19386610cc64ce465d8337065e340464e90051a294e16386872ca6730bec68ac80519f92c7e44a8b1f19cb1994672846b08ea11c4555903f155133963318665157a198433180f717252c7e44a8b198cc619949af903f26710cce2398b12864f22543148627270a1104193833316323332199c895270a0c9c314862708820ccc58ccd151547198c33284df15462c7c58c4333912a4d741998c9d052e31ec1f29388866722549c28cbb26ba0b441998d0112b6228445e8ce52713200c6814fc38a9e3f0a672c3c107ca31ec1f383db054a0a8c61c8ce5270605bc21483ed07350cce9ae86610cc64dd48028cfd100e0f94681432786660c9c18e8cba866733341998cb4a70b2254074935d26f24dd49b7937f8cc6197c6654d158822345281fc6290c4e248a68ac66319532cbc4118b2a912b4d74331865f0cca125c24a932d07da108c1d1840126f232a49918d15112a3254656832b19952256331865f112a0c8c665cb29104a2cba44ac0610782332c66e9371067a1b6c1f382851866225481f896a9a2b4cb43328663092e197c20782fb047e4dfa654d37305f632a49c2829b1a294e1e0338290a70b20146435383851e0a34371806717a14e06033828c98d3200c634537f900a31929bcc2ff26f134564028d14a6fb019c9bdc6e305214de61f28d1f900a200c68f5377900a336a68dc8031a3532a64028ca8a6eb4dd41869323264a4dca9bac6610cc61d9c8029373a6e64dd463682a519494dd614f829719054dce63a8cd7053632529b8c80319c1322e6368325191510f6096838c87e710f4409432d865a0fcc8028c94a6df4dbc9abd35706520cea9abd35719994dbe6108d01064e33729b6c5e916e94dae55e9369904a2ada993c65f0cca4c9a553caa7018d4d9e32f866504814d9601186a6a6c711b456e536188e6119c555535f8cc6199458d8a9f08da2cba9aec6630cbe4d6e56d8add104a2b5a97fc35d25fd4cbe02f932ea6b311945b6433b862e0cfc19d8c0b25fe32529abc31706560c9460892ff19394d56234846b15794d4e3748290a6a31dfc1ce534f8666029c158534d89ce1bda9a5d327092d4c2e330866501524c2a9a4c6610cca4d1e0318126a68b197c3328c67081e090a9a1c65f0cca31745e181ef04854d0638882b0a617052498546d78dae1bda99fc12901bd4cce3869332a65b198c332932d092d4cf6033802ca67711c42378abca6732c4c54f8473165d4cde2358a9ea66b11a45974b1f88ca2c7a999c8050e554cc60a68122a65f1b6c140532da62a125226fc6630cca137a995c0a9023d4ca632f8665047e3122993c40f047d4c9633086630e3e1ba43b253238cc2198c38f86dd0ec94c860598fc8a63f07e43208210a63b197c332931b83de08fa98cc415047d4c563148627262948462f09210a62f0f5c22153158746110a989ca5326232b6c2278acca61f2b5c569856d15a14c3637b889b923e226a985c063023d4c2632f8665047d4c1e4038a56a60b1ba481253038076097a97fc6610cca4bfa980c3170cc2199418d8327198e308497fc0b300da049a1f9cccd196a0cd466e43f187e616f41f84a9b8c06181c04d41dd83ba2a6a97ec0b306ba0b2a97dc07300da158a97cc71905f6077a97bc6d70d6249c401d8fb6a0cb018483252f586ca0b2a832c6d906460e1c832828091c7180411d88e2a5e71e141dd52f1808a052495352ef8eaa13442b052ed8ca6143439b84b90a7d4bae27c86c30096130a8fbc56f23ed44ce2f19132a5d31afc36387e4a1371aac84d52e780da4a8210bc5ad0b7619a443d8216a5cb17ec046819d03ed4b8e16482cf015a0c52970c04b0d8613e426052df85fa013c07252dd85fe))) (q (ReplayFast.packedGroup 6 0xe4c5078cf702664d0a599c895067e0c6c1308b31069630441a68d010a9e33da598c6290c4e32ec220932305be2fb258ccc5105c20b6c599496392c6314244ac6630cc222545c98665157a2c6419f8bb514324d9c5984bb587260cfa44acb19067e2ed423086290c4e22545f58aa1087e199432f8ab70c36170c1ec83db12ba2f8420a882715712f8632f866517c12fae23085d30cbe1754332861b0b86103420783d907b625745f0c23f18092256230833f0cbe11b45f0903f16ce104444a4be188e6118433086290c4e2a845a98441069a0d2c1c98a0701e620446104bb586a60d1c4088cc696632cc41a58c50966731245ee92c318c92c66314862708c20aac2208aa1082218a4313846105561104331865f084e2db45b38895904e2da219fc6290c4e0cfc44a846108822cca4b1c2df17b9225619f831b0c52189c2e885d30baa170c44a8963088232ec16f932317d5258e19f932c912b0c6c130433f97ee0c6c44a89631e564cc462e8c6717fa0cfc58c4963912a0c6c1308bf70c52189c4b1843f07562ed438c82cb00521da43b68be1261131a65d28747171d2f8638c82530ba2174c2a486cb0dde1a9a5dac31b04c20f5c5f049638636098459982c917da1c6417a8cfc912b4d9c0ac831b04c22fdc5da88950a922f844b18719207e0b2c00e828c976b1984331866502a62b4c5498add158203dc23a8c10912b0c6c1308bf70c52189c1cb815902b62ed444a82c70592005498e4bb597c21db45da4bf78cc6197c332934b269231a25f0ccad17c20bc45fb4c69863609849aa930907ca31a2998c6610cca4cc29aac6630cca104424b5349863602b49228f2b04c21dbc98a9338a68b02b4922533998ca0bc46244ca58c52189c641c25504a6110a636c78b0d4d2f4639286a6977331541728c4892cb09244b2426584ca0e7a5dacbb918da320c1508bb4977332945dc829b17a1329614c82a719494ca61d18496a43f055c90f4c8f80ce02525decc8f17794c9e34982ca99e718a431386630cca10fc221840119e533561728cd4a6474c8c67e8b0f19760b6c63d92c3809e4b0a991c2e105e232ec63d80ad059a013c98ec68b04e54c56362930b809e09ca984cbdd05de3122980c15306aa048a860c711055d42a62008d798dc60a3a6b8c77f073d2f9e6b88be705ca2f826b8c2ef05d231d268dc6c10e1134560fe911a9a0717bc6bc4cfb8d8a335a679c35b092d335e0248272995b0bbc6564cb18a42297a656c2f5190d32762c68a90864f108c249431b86360e441934c9985760ae465893650525323e6478bd10546320a647c2a52689268641289a099171ba41494c4d807243025e1cc1917862e94613c82517392f0e331865f1052208c5d0432797860c9c6138c4d191631a66348c189917198c3328411191d31366458327184e4d74331866507ca313420887df092633ec1528c7a989b0f945e18c8b064e309c9ae86630cca31342078c8f89263172626c41f189a100462e4c4d989a0a5c6244c8b98aa2f0e1938c270cc619945e18c8f19992f0e1938c2706364d7431385d30cc6199464582512612103c0f7849326ee2f0c37182a3052631ec011806d04d60f5c1f2878b0d4e0aec3a88374954f2a9c1334c8b864e309c33186651916323e993849299174d7464e829d263a2f0a5d8c9dd104a2752193c6270c520c6c15b844307520954220931526ba0f6c1eb83d906160c341938c8b191e315464c8bb10546312264cd30b1931323e9b98c8f195a2ef2658c697051600b25decc75177a0a9c66b4cada6520a8c1528bd0991f011403380950526033c8544c8b8c52189c18d82b70882110c1ed83d707b20c2c1868327262a4d742ea85c3082a07dc9858c8b1932306468d82a51006323a64cc76718720dcc649c6e305250c9e30d85c312ba0c6c9ae865f0cca4c2420a81ef19160c9c1b487390e76090406a8777211217442e186e309fe1c22645d371183130e6033806306e5309e18d86290c4e1184921865f0cca309c61c9369157530e6613865f08da2dac4128b66984f198c5448b6d089e2e9a602c66514962ad45118185184d2d3655a84a3155d2cc60798bfc9543198c3328aa126c22a8e9ac8abc9543198c3328aa916ba27fe2368b4a91a71ad46b844df8dc6136e033829285631c3c158431ba6ba198c3328aa113fe0c6c26d828f051a2a8c3718067092e4dda26dc8d307ae0c6c4ff8aa126ba198c33284970c52189c21f84db193a0a7c192831919f634049918cba89b7198c332832109b6137c64c842516992a8e1948b1726010c6e4ff88d315420c6c9ae8c050c52189c30d85c307ae0f941f1895d191610fc5518c9d1a0630e414e829f178633ec9758cf30b1a2cc2645c6630cca125a602c6630cca0a3c14686e300ce0f5c24b86290c4e10fc551937693ff104418d8c1891a72a841bc935d26ea33944698411180a0a5c64589fe985b055412149ff8cc6197c4ff4c05a6ba2a841bc88d30822339419393750cc6197c6568c0513ff2ca459788271655234e9ae8aa106f233949ba831b05a2198c33289ff052e32b424b88d2980b0cac18f8c051a2a324a469c3c10c52189c64e83291546108c21f845b07b60f644698cb1185a40b435d803f04cd27fe9ae8aa119ca31b43318665092e4d7c4ff4ce599ca0a3c14686e300ce4ce464193458552) (q (ReplayFast.packedGroup 6 0x1b408e539789464e5c84153d1a4fe037a25ac4b5215649fc95180588f6b1ed43ac861f0c4215849e7c5d71031420e2b59082a79b12b42fb8ffd011213fa9e5d0af0c6d46668cc892aa7931a9c399850f058a1c924afc5a112be25729e3c2b725214f162b6913aa77f1d649dd49ff88e627fa9cbd397277d4f0e25193bea783217448953b18a164ec29dfc5e50c86163a804d0090c6d4ef63e89138a65b0bf499653bb8f9e11fc8ed53b98d9212f29dbd071109540263f990090882145e3918516a76b15bc7ee53b39fde18da9d8c56f0aa916d647f89070b6a24629d7c5cd103148562419214883b17d420e53ad8bfa132c27f53ab84d60c327fec49d1ff94ea62bc8146a74f215c0a1521b899617f490d91b6a74b1b2435f84fca7471f3c244923ca02b40540a147b58eb21ed433653a18f9e20629cfc75b06e54e762859022a7372114041532988864ca42205399a1da12a29cbc90312214e5603f81d8a727013c984539184fe0a4a34bc6970d421f4c8cb4a2980c604724f4ca2900fa27a28dfc057237d4e3e38c82cea71b0f8c9c5c05304e94e26054811c8ff31a2c34687f8a70705d41de537f8d121f4a9bec7870fa54dde146828f00e209fa9bacfa305ca3d6a9b9c0b9059d182e38c82cc8a5f093c129830a8a5714ac305852ea6e305d41ec83baa6df1b2c13a47838f061fe29b4c06301294d9e345869b0f5d4d963678303261541de83b8458a6bf102c1df535d85f24cb29acc6cd00a242229abc7cf103d170e2e18636a6ab142c8c3534b8e8e03d493053498e320b229a1c61f23ad4cc603b816484ef1b2c13b532d815a03828e5c10123954c8e15e8440a63741ec28053098d9e09d297ac6c70f5d45c63ac9170a5bf0adc1ba52db8eba04342b24c7b8cc2132c63d52d1856e0dc24f3c5770af6279a8b8c26324ea18c4289870522e134562348d14a59f1d943bb52bf899a1bba945c2690629492e39480c30a59491607991e0a477132c5f5523788760fec1b850098cc61fcc8048440a41342ac0fb51fd8026005408e51b78bfa222a8dac50b01e608548c28554a3530ef420647959e7e0b6c7be47938f2a1e4c3c88b3e8f2b2d143ca8b98a32f12742c285dca2d3033c06a802ca27f17ec0cb913e9c4f0ea485e4dcd9c4e16346e651218d161a4c38450bd837205ea79ccf3905e23e62835c4cf00e9419628284ff20a71b0c844503f80c6011404c50238b02190c48c4f718bde1924251879110df21bc2744f658eba475a7acc48124d53c9e24086089e471d747fb4db58f9e1f241dd4d7f846208bc2e486230cdd35d60e384870461359633785c50b92158c319822a9a3f190c9254d01853e419267ec1b3247502d630f80b490eb178c43a4cf78bc64482672c6bf20d50cce23a833299c318ec8da4cdd836e482266dc47f23f933562f9916898cb198c6324cd18dd24afa0eec06503b9333638f92da998f02b496f4cbb809209ba65ac1c72351239e2f3919684c7198c4734247848e098a4bac2fb12e925ce01e8972995b178431d91b6976b17d45da45ab87d216aa652c3ab179932563269022990f159c2b284d3251531fe3e687c91a9a243c40e4c7b8b0642f22aec637016b02d42ae4c758a16414a638c2030455319e4ee882913b131962c2849d0c0e1f0c2ee4c518bea193c4a94c0b981635d415082a71e4d302e6da8f7105323d624b6cd65181625b479182a31afd312696892ce9867095c17892cc985b10cc31b4c21a5c60c3260cc49b093a024c30284fe9823127c24e920e981735946cb8f3d05323d92602c49b093a48da5fec5f90b412fde3038585093a1f1c0df85dc97db272425189d097d7040428a856297871d043788770976b193c2d04b3189064622550c0b30e3e4bd24b1c013003a03822e9c5d305ca0bc466d45d398ea0bac643431b867e0c6c130896317ce2ed45508ca50ba64d745fb8bb902aa32545de8cf30dc6339416a82e505d60eac1498c71190e008c16290ea8ba70cfc18d826112c62f9c3308c7505b60bc465a8cdb015a49142e9835b06c20d8c6058cdd17863254569854f16612f0e19f831b04c2258c5f38bed1771174e19f831b04c2258c5f38c7505e2336c5da8aa10c52189c21f8bfd07b2174a30dcadd152611cc56545d3986617442e985d50c36170c1ed841512ba33845e1858d19a21df602886c90ef92a86331866509262a845f54bfd8cbe199411f8bb897ef258c18d8261067e4d9c5dc4beb98f60b946664b3199aa31fa58cc7570ea21a9a4b1c24f0636098419f896307ae0f8c5f582730d161a3c3658b1916622fb462a82eb18c92fb632f866503de30b2598c65f0cca4c6c5984b198baa18a40bd831b04c20cfc5f680ad16312fb631486270ba2175401682cd059610fc679836100e92fae18d8261067e013c58ccb310cbe199411f841516312f864128ba297bb115c5cf4bc38cc6197c5cd8b95104e2e5a598cc5505d22f724b1c31b04c218a431383d707ca110c5e18b31154210444b186cb1a3e30624b1c6270c520f5c221831b04c22f0c5988aa10cbe103c3328273009e08fc4b14bc38c4e0f5c31484430cc619942498bb588222c66331865f1785225656c8ad50f222b6a19fc33f07260c6c19f8895069209849b38b18966720945c84b1998a20b7c58c48958636098444a833f0cc22cc41a58c111666) (ReplayFast.packedGroup 6 0x12ae2558190a9d3007400a8291057209caa73d2a925e213faa72c6350465538e07b81b7043553863618708a03f17c480f54df8c0a3ff4016808b09fd537631e857b228d50c63ae877492f724644bd8812a74f018c93b41ff83fe08aa8b5c0f3235e4e9a891c1892246239a4b0c8fd202607e4a1841bd837a08d4081822a896b024c3028653095a11e425a84ff032e3ff4068916a831f05bc2c6877f031e25843cf544f831e12aea2784aa9f730fe41db418d82de06321f0c3e11f71536e00f80250241535e00a94d6a9b31d0493054d781662b7aa6ac0b3059d534e0fc847506854b069608142a9a3019c14a54cf890a080c8c48fd10bb62a8411954cda6de0c4413754cb809253263628274a98f02cc16352098bf6067490454c583fa06dc232821ca7170fa49c5534d8d561b649a654c383de02526fdc063012e00540904df19bf637c2804c48504061fcc3319008a9831e443ec54bf80fa15e40b552e7847246b2950d2a125ce071411945a38bf6168aa5ec20f03211c8639082cca52b17ec329929512e10d1613d83448e2b1c6438a8440a97715842b284d3023952e600e82908f631edc5fe87b0818f00e410780c6a96f0f9498454b580c20c8c14054b3841e297a6fdc2e505e20bbc7114df19bf60bac17a8df09bf73cfc1748dfaa9633c541958e58a95f09fc8f454ad8f7e0fdaa55c721059152a632c863d23a9529e285856f01ea155c87990c2a94b05cc0d154998b06161c3db514f846e06ec8a79498a94715ec8818cdca9431ef481045518b66154448c549f8f9e2082a4ed0df0f9e0b3c39088189acb042c6b282390c3e188c2b1949b8bb208aaa3ec6110439185e10d82190b7616f430a86170ab640d440954338aea51f49578927286552660dd82370461525e3f98818866b1c4419a82aea92b005c00983bb0d2a0a4a4abc2e112ad524e2168fc88e471c8c1655491830a1652a47cb5d291b20945ad548b96c611b45c95489973220945cd544d96f620945be5433843608642d89432a35f23f480991aea55f220495789030b5a15624d4c7a70bf226a26b2c2391ac902d631980b499cb180c67253738bc251328e0c7cb2381347e2f18d1ea07f052481f50db8e464dca4dcc40b06b610b44dc90db059d32661288c9883af17c40eb484785be211a94ec573253945662b5915889df178c2774b018bce2c028f7c5e323dd466e2f3919a90cb15ac43245b98b72204aa43c50f0e4952161ef94838f0a1edaa40c43f08860d8424b53f781e64fdc2ab547f8fe6470aa3ec57528d951ee0c48ce08907120c8ed54798eb6470a56fc31126de0c2a4fcc9f900f62b7aa3bc2b7071e0c426e2cdc5026e397aa28c76328a151d64128a408f2f0e4c3cb4be197c22e92a39cac101ee2b4aa38c5f912e149e638385008f2f49e40b0478f80fe44c2343c78f0f2e1a1aa37c0230052127408e8562a8db23f480980f3226f086c10c85bb226d51ae0d8821aa8d31b0c3b9546782aa1402a32c6e50fa55176382945ca65b013c99654638b921032a30c4691695517e1bf8144a8bb1bfc35352198b0a4862a2dc73b0a89516650594578aea2dcaa2ac57d0ae2283aa29c6f300fa42fc2768b91098e48e2a28c10d288d513e43188e4a89b18ec2c7544b8aea2e4aa24c7410eed511e2868564a767160c330850d25de4eca847c661211d46ce47e90130c2e184c8d944bb89761682a22c50d1ec9510e330850d25de3f3439b8733201d51062869220a87f175c03a51af81e646bc2dd8558a40707f4901543d80fa13b2a1dc4830ebd50e633092ef201d0d0e10c834311522202306c81910361d0423092af0432183430a86692372155aa1bc5750c7a19a4493901311fa50c28dec63d23794ece97693b2a86b14349778661099645e48078737095e3f32807c6a71fde403aa19c60d0cd150c6285942f81e646ca957c8812026240c49392aea40703c4901542d8a1a098aa15c4d10acd501ea0390f4a8530ebc0bd54279b563d3c14c8f6ca003173c0de9000a84b13442ee514988de07e48a45423979a243aa10c4291dad507e2258260a83b06e40ca81f6851311ec144541b830a164a057c0af01c9146e28d90228b4f25742d385f7209d31fe63f881a915722ac49954198a1a39f2a0bc6c9211150560ba81ab80a606aaa09c5c50ac5411e0b69046928f16644a352df88f64b7a713c1951c4d12d6302819d0969504612a825108194f561d193d4a81f0a74997540d84aa094c21d540b8802206aa04c10d0eba159aa03cfff1259501639d9403872a0c52a00c6610a1a4bb49778fef0c6e39f485744eb899215ac27553ff89063f429fec06d052544fe89f802ca04306dc2379020a7f71b243638952a1e306dc23790d704f643c26c1cd8321e94fe602681a4a7ef241c4428214a7eb18849f9c81b10321d6c24753f188f20f9c2cf53ef88ea2c829f6c56d01ee498223fc7cf08fe4fb28d3c50b234d4fb648791daa7d706dc10e53e9897615027e3c1b11f8e08529f3c4ad0a8101ae037806aa7cb018c01653e38182128c7ef53e183f23f7a15ac33705694f7e2698fd6951b2a4454684a3151d389e1028e26a39347242a0531d809e02b417e931d0595405680a8218a7bb021c8b48162a7b740f439644b98f5a12e42d353d98d62099a9ebc48324bd19ee1cf867b04cd4f5623d925ea7a7))))) (q (q (q (ReplayFast.packedGroup 6 0x2c5a2cac1fd0b2956de02a84beab6b08ec8a5549183f2179ca4850e5836643929d9c653276553164658477120919fe465867f298953ce3df94f2ab671ef4a79487580fe061443a55b18d821ebcad7c6950e1113be03e84ee9a5b34b46fa82a31c3556b62bd91f289df190c27755a588ea56928d0c1f92341569ea678e72ab4b07e42ca45bf8cb216fa926c7472aed36be2b88189242236bc92655958c7a19a2a27c747294d4d96a5d8122a02f55f45a24ed38ac61d9273cc21301f1226e36191a290ab1b6437b889b202d03ee36d854f01f61d2c46e8854831f163435a816f031e1ca4a2748e5854223924b2c401162d1e7e170879e91cb1b6427286b5261a25923cfd5a50e4e0b4475488e509b24d947699595009e0bac766879f04de0f8c73c479f80821e7a41ac04110694d96ad28ea920fb0b4481848e5ab4a3aa439382d111ca3b5c98a959491cb569475482d111ca3b7602983e304dd2396ad38d532b4a3aa416890311da6139401b95ad0e4e39e4aca879fa0623b4c35a804f26ca09bc76e83c10b1a20d4472907d100e1e7c3bf83d71d9d569ead395ad85d63b32ad3d5a51d520b4402487272b2a055cad355ab80ca079404a55a9803a0372ad3ce9b01b9569639395a09ae305bc6b842d381520b4aacad5951bb60b846f455a39d520b8475b55a185e20b6c76c559f83d61082acec5d70fc9566e16f82ef1d5156661f292b2ab2f0b7c76b559585ea0b7c76c559385aa376aac8c2d101c542162c6804102de1dfc1e690849fe71634020877f079a3fcaac7c4cb160a31ec8bc84b31af9563611c8896ab17067c20e558986a24f4a913c5fd244e475a89bc8ff10fa44daabbd5771a3d32d665a863504b9464665a86352321561e1228241037645daac2c07b0ae60502ac1d1510bb908760db87bf08e60872ac0c4c90ae61562abfc62d238516be47f89010df636c42d78592a497142c92550cd8f864332abec825168d55ee240911caaf306148825577921623f484155758f864622580c1b116012c1e32785f50f5631449f38b06aae718d4117541b8c8e506a8fbc0c112c2215c8fb55718f5651c2ab7c48122ed55b602280972ad7007406f452b900e14aa108c647030a0842ab4c57322cd559e3a38812aacb192c06093b4aac71f0c8c55561a14a2572aafc1bb046a31c2aaec23b2665491e26c84a30af237948e78f04a1f317bc3c8924687030e0487c555b81e255622d1c7ab0b45556623a8218aaaf18742ee555592c221caaa9d2030af6440aaa7c1890b2952960848f58a7cf1b0c3f253cd8d121b743db87e482e7553c319862308f24f9c25a8173294a03449e690a495eb2bd443b55518bae13faaa7c6330c4612c406b8540aa9b180c282538b8d9e4e2c21d929107be1e1483d87b0a9a703c4a694f838d9e4e2a739c2030fe612142204e6b9cd63c8415094269cd7095c15394269cd307e40798fc69ccb39947354d4b9ce639a42728d4a9ccb351c2728e649b133e0c2728d88aa97194c256853eaa93542c3b75547891a046c41086310c6a15a42ec82328c1f2204481887f0cba132407b860f0ab555161bf8344aa872a74aa0c30b04c154fe036835d051954f6814871915da0b32a9dc12b03a554e60108027024154de2c383bc843b4a7410e4f619bba04ac6aa4f379e6e3d82553c29303ca09fa179c2f30d6e2a9a3c9c79317462e5c3cc8b42aa6b09441298372aa672c6c54f8465162540060dc9000aa631d648e1552fa1be52ac95b8818aa5b05640a6822aaa57179c0fc818b0b2954a63b5950aaa4f08041155323805a42bc99144ef8af2128c27755258e9e475a8d0c4c90ae603cc8d0531b8e0e4c6c4b65523810e024c0f291e8aa4308d4893551f8c0e1f0c0dd8665046e41d430e86210c4617748e1906d0455547611b9332a6030894980551b83e6078c2ee551983d6011c0a89368aa2f06ec11b8c708b7f13242f985bf107a407aa8ac7bd21e1544e43e88811232240c2d9855aa8fb19744808907122e2214a3e5511a2c61a9a892c2370c024494337550f80e60a42a86c6210cd9542e34e87ef238554261aa836d0eed541e240843ea93f17fc3e187e4a3331cdc35350978bd213242b891990cd12f460e38931845a24c41194a45a93e1f3c982840c8d07425c27846798f86207a132c6790d0609941334a1d86ba1b8c81249f98b0a161c315862d17a127a64f489f900fe01e450e49e993d22912a82c6c309854d3e387934eaa07147427184a6969316345a453338c0244aa840c03f079e40ba4a1c6b7007e4ccc4a1479d8b1a20d4840879c8aff153c2bf4c5d8b92101ca7b4c5b98ba316c2ee467b914240b445e867aa05f1adc8175501a92a09d2a7fc42508523b42a7ec70f056553ee37194f6a9f31cec2a154f7801e0a4c03885dca7332e844148ba6a667223c2c6939892870f544a1502f85e24ccc8178266a9eb319c4ea54f383f243c227cc4f929c153c65968b2910522caa940d4f11dd64a0472e54f1a9e20cac19e8ebca9e339441928e4c9e872ddc2b98b8c9d37007400a80989d1b0bfc67d4e759d1a39ec73a82971ced3a36746820f1bad3a361078ddd052e3762744ce89079e0f441e18e9a9d133a241e283d31e853a2674483c71d1953be0978ddca59b007400a80949bdf4b3417a82e11bdd53b63c0878707d553ae0fa84fb0139) (q (ReplayFast.packedGroup 6 0x53062f294c0a4971924925552f816657e2842c6b9210921be321886e955b17c455655258fe2573aa81c63d2b59524e2f39578a8df1f3ca9754338d6a540a6b8c15b29850b66079943285630b64158496586d225921e6c3cd1ae1506e2f3941a8a27144ca9248358d7220d2a02c3632925470624f91c0816b18ac05a52fd809252da961c3032629145e18492c2817302e428b472381721c8a4d4c65313513046608802a86fb0df4130528586ba409434992fca46f11ec91b51578c86455a8f5c0d928094706a37802a85131f441444f6d8c8247aa7b1c1bb25ca49f24b9c7f5238123a66f888e1862a0982428c70f014a238487688e92092252442882b30e5e113c06548718d5e14944b988710e613d3e028877d0a764a148f8436b86d64c12158c31d014e0ac225dc65309753c867908f631e760a7c7a74f6385360a5c7cd4f219eda3d8c1528f20948f0424a63479d8d721e72117c6650c6e173c116402984a6005401480b31fd50806a6382c7040208ba4f5cf0d0a4a3c124f3c9e713d615e4523524b8ade492a990c3652641551e26c84d6939b2aec55a8791157114a63b19546805700ac3ea8c6713ba00ac294899b139a2754867899313a248663c8908a939b27544e6852913361804aae89dd131e575c7e789c8a33f17942c086590992467a556c57315591a5e300823c8a53583c29489d50056269434b92192c35220e00d8023012e00a406f89931392266c4c78883138958ae2ed918aa43306bc4c989dd133632544e8864f24321fcc88f561b934a00a4011961b090a40448bb823902423f441b28e72ac37586c015511f9046278234bc9a50cca00ac3ea81bb2c1e58acb168601223e1a5ab16c52913a958ae4d2960f0a52121488e89d4ab971ef40d989148b43254c1f485a0ab0f497c9e383e10b414686ac3926aa32f176c49849a180ee0502294c02b0faa319a105d08311fe23dc325850b0cb2128cabb9023041614a2015c02b134a27644d085ff0cbe2734b07962b13c21f0caba9497232e572c2308741180a06bcada899b138a46844c7562b934258b432789d10b0218e44cd81f9139a19644ee87e90ca227242858619109e2764602962b138a56d45f685e32af2264ab16c9d922c22682b15c9cd131e26844ec8afd1392575c4cd562983f208621f9c4730f7e0fcc7de56278f3e3ba2015d62713b2268424d801b0052008c57e8c0501be263c4e489c513360304b148237132600ac04b807b17da34bab14c98f1392030424d853717da378a4d0c9a113a9589e4d089d92b822752b08c5e9210623f4b0849a193b22684b07d60f1381589607b9558ac47194c5fe49a193425714b10c7c316612686ae289a12c42199c2c2849d0cc61f0ca8d823e934300a4b108023024e273460289a1134a395c07b89b0934327342b889c4933f26844cf5621aac657164ee882513c1485e0d881f9242d46be3a09580a20719040fc857501e64abc8d795c49cbb15c488143319c9a393c1988e5cac3f3de41728f2ea4bb08d40dd848d24b953e606c94f8ac3b0e54130554b8e76552ab0dc9e110462772902c0f7240958663289110ac2f08e429b45ab976a16ac6285615891609740e394e4a8bf03d4a2f5613a9fe3bbab08c9272b2944de45885bd102537be2f485712ba130ce1308c331bdd16a631e850b0aea19640fe80f3226e50dc2d48918a3d7440c8f55075846e41d2b07c99b089e2772b06c8f51216149cb05c8010b1d41d63289074ac1303046f14c6583763192ae6cfff09d556562b695948057126c00d802b176a573462855cba1be462cae556078f564fdab02c5fb0b41486633282032431568e5da83e718a14fde2fd93f6a32f197c2ff9196ab435684ad156038c5a189c2ee51198bd24462960d2c10cd14e66079885721852eae9cc8be1175542ee39c90baac031b1c35355ff86a24092afec8dd114d03ee38680faabf717fc3f254858d9e5212afcc22506c228a2afbc6590a16246c8da50d38bc6434c68f55f5861a1d9c4b655f3825a3492946d4b70fc949de054928d24ed57c66a984291aad4dfe3c0937f0f5d442626484a30a1613ac8848554abdf23ec29455ed83f617c425180c12bd706147ef55e99abe20046b155e78e761dd21dcc3b904e9579626484a300fe443aaf1c0490135578608d9440abbf18cc29f53f7833e1692793c1bb046a3c9a94ec7ab083947de2b791f6a36b23d4296510f8c8e17c48879578a2b31fa448bc7bf08e2456210ec5e301e60872308d29d122e18448fa45b38c9607e432d850b0ade46d48fa93f70b6621f44058918aaab07e4aaa9090abbb122c9ab519f922a242c9e1501f81e615cc26481b1233e407aaebc6490a1615bc4b080c111ea575aaedc461292157661128122a95f175c3e0917aa10f421ca57486f8bc6128c2b584c910dd4f060c2807b1a3e4f0495e55d7900a14b21fac0c10f7e3ef40db847310fa21fc33e8db1263e0f141fa43e18f0a0f82aeac77924021dda7dfc1b31f7d574e0548fb4a94718f4a5155d18c8207e488190d6a4b3496448055cf8e9a1c92ae6c7ab0345572e011802b0396465aae4c07b099203d42b9814521e61562ae3c5e30b25538e23794e2ab8b085449395c38b6219a2ae0c239229556fe2518864aaff198c58b957f26ed3a9e75382a51d8956f61518ea6ab770a9478f55b986d2) (ReplayFast.packedGroup 6 0xbe627803f0dee3304358803503de00bc0ad809d09b21b5c648829b0db249c47db46d7806a056c0f7809d0dee172c2e0921f061f012c27e402f806a07bc0178c07007e1bdc6608ae504ae32cc18582a5008a05547db888720c6064c6478c9083271b64a5a402f807e1bdc660803515ca095c0c9802f189e07bc1878cb3054a3edc448891f061601149f2918d04a213644a18c90861f00d40f7825715ca064c03186f719820b442e092cd013a590426c8be3061e0d641a88cc519220a6c97b430f960a0482017c035005e3324031803f0b06012c52e84d92c861bdc66086b119660a947db8891061e247c64886d72c99064e0a88149061500be01a802f0326053c62748458096505a0c9c02f15ca0b4401f86f719821ac41ea8267111e43b40c98845197a20d42708cbe908b00d4572862f0c5616142c4804b061e3244128806722d245320c9c02f108a00d2017cae505a200fc37b8cc10d620f541338891123e064c65e89fb005e3242187c6f719821b6414d80350096224448f888720c62b9412b8583196652d4603830f098613644a1430f8d221b249f2830e805f1bdc66086d9053600ba4fdc0350096019cb23809492871ac414d964e83272b94168803f0dee330435883d504ce223c876888d10c600d42c68531106a136428c85830326284237bc8d50dee30ba0c9c09d1d3607340c980c124ca2f8a46ac035008e58e237bccbf11aa1bdc01a858325d632f457282570b0e250c659830b13f6301c09a8a110b1a33243ef87ae93f700d402288d52c8e4da24a1cae505a200d42c192eb197a010c35e83cf04ce2244833888f2076235412b894313f61db418949fb8c5618740228307015214fc06f4943997a0b44603894317c60c1c661851d270a1dac6624943825e028c06348d591aa313c12b8ae5006a056c18548d5ac7a00d237bc0350d7e1bdcb1e803515ca095c187884582b6313a37bc6c119921afc6618691006a160c9758cbd15ca0b4412b86f7180e4f941879519189e30bc0f7894309b2027237bc0350b064bac65e86bf0d821874315853f198632fc28e86f719922b94168812f17c6313c0f78f7d013a30bc26c89428def33246618807143d00d631585cb0c3a17045dd86f7197e2114603813311aa00d435f86c3198614fc65e84ff0a3a138c50d40358dee2eec01a829919221b8c128965119661db43b589f8806b235465f8bbb108a301c099805d0b9618ac2b1964b006a3edc4fb89fb111e15c49cd48d595ca59441ca8cb2908b5944659964917761bdcb288cb311aa324414c80351f6e221c831932f1122419c44790ed197e2b94168862d0c56161c2c285830b961db43b58cc3198a158439286b728664e14a9c945d197a14644fe46f797763304b1f8cc1197e21145dd8035054e3edc448891f0d6259446598ae5027204cc5f18c07060e330c9a686f6908b2eec01a82a71f6e224448f888f108a1ac4b288cb3197e139c041805d00be301c37bcc912bfe1b5437b5651977632fc09e803505463edc44488af15ca0b441c6564f8db21bdab26c36b1989503e192940e9f6f2b941688fb704be1aec35883c11992252c660532f862e0d641a88cc5265e32428ffc6dd23fd487e2c2858904a2019c016862f0c56487c04a81510175590e6b88c4ea7f310049c04ae5a7f2590cb258ae50f1a17042e688270fca42d43b68703198620043b589db13f1209e4138c26ac93054c6274ae5ac864fe431685cd103620643c685c10ed21dac6618cc10fca259440087d715ca0a6c64856338ed220629fcccc927f258cc36396432c9609841778be32c92313c2c38583048a10543d7564b8c3a17043365633999258cc9fcd3f904c159260ac8c4e9297161c2c1894aac8f07bc6275643ac8632cab22c58d185d590e1728260ac770fe49794281a96a0a04b1d8c06a3ff161c2c286bf23fd590602285cb0b8213f404d563f89ce32fab1ec155189d58ee1128317091d58e6b1c8c4ea7cb01142c2858901524f92b1cc5830b12079c0d25637a7f232141708c6ea7f30bc416d8cc29efb160c2c493f88b8717042e1457f826615fa07dc12f01f5388e32985448aff14742bf4e099c460bd41708e089c47388c16f8f7cac6b413c7c189529a0b149468256338d8e5262a1dc5211a112eae1358312904f1f545d5882728754c060318d70a0b7178c82d4c27974a309c5d1440582a6089411e822502a64c042028240a877208c5cf5301844a054c9808661048250ec300866d0c3e1884b1888190abe546a43dc87b240558c62eb88170ac158be3e687c9217558b630f8560868707e41a1561b816604726d2c5791b491016867822506aa125c202849502a64704b0d93010cc2104c0f9840f0cda0e5c3d9861d0c3e25cca8d92ef00de157c08e876f004e42eab0dd30106aa054c112876b047a09043da8601092a125c336861f0c42188ca5d80b307f2110ab07cb972bf32e644118b9aab9f2e1c4118b88ab5b2dec2518b98aaf32e145c18829170d50ee30e8153044a08f412086010cd947c624793a1092930b626c91f0921310d461640fb80c203ea2bfd43309c640e4484857e81f70cf405180faa0e71f2c8394e1d82ea06926e6cdcd1c3947ee10191faa7cf12f48ef93e6a7871e449e14c5d8bb631722dbc7f328750bce01d82f28aa316dc2a854bd807252f2a6bc0a929ad))) (q (ReplayFast.packedGroup 6 0x2efc62b8129181a018c01a429585ae0aac1bc80bd2a81096e00582d7014a0a54371825b186a310c61f831f08be41244568385054a0a161eb8c2884b70b5c05283c100722b9c107828508460db422f825b114a338c81d90c5181a0e76200839b86ce0cb21b6c5870b120e72142c2ab078218bc31682851fda110c1d18317063e0c741968c1e852b18bc00582ab078218b41b6839b0846110c1d18fed062e0c7c18e829500da307a1ceccef26be33fa1cdc20f07822b9c01c82d7014a096c6778ce308be229481d80c7218a04dc6068bbf06ce4e1a1b6c00b186a0ab61558379017a0f5caa1425b8b0e16241fd83be801710a4317862d05560e64221828507362fec09682d7014a002c615836d04b60ab21cdc4290c5e18b4155839908860a1416b80a5001630ac1b682ad184a4124456806d05ae0aac1bc80bd071204a409b8baf006a55021b6c317063e0c74621930517f50a1616b80a50782083c5288fed06fe031c07cc8d708b1002e21483c106323fb41e082d70852029418c82ad114222f4838800b07de0fb4452885304f218b431782ab0732110c1bc8c3701f2310ca078baf184a07bc1428bfb06e6210a142c225029e08f207cc3c108520c6416b80a5055a228445e907100160fb405e80f9025204dc0968baf17f630940f7904080170e6c1ce800b0d020a1207cc42906320ab445288530c5a18bc155839908860de42c3858506da2fec03080f90426124c2478261061609ac4df876086db18b431782ab0732110c21483790b0a16241b68ae913562804247830b04d241e24a1c6e906d20a5246ac5870b0a4802431c62d275d217e14f8c809087123c09680611cf120fe13582608cf70f3484e82ac8567228445e83cc84cb099433d82b28d570734041445f863e4d02140c129025a02640318bfa806b0124a61402f8c56160c30e81a8801300bc637803507c600220c7c58d16c900263558009005e31bc01a83e519920f5c65b8c2f0b062e6422f81852c8e2902004c0091986063c65982eb006a00bc63783d7196e18b4317844304c220fc65c826b049e2eec1408cc115b60a7464886e312ca27e241fc42516d50a065dd818f19661bc4154963f05022b82004c009005e145c637473188ae0982355c02f18de1aac00446f7a0ee25aa355c517100a330a22fc18f196600240178c6f0a2e330c17588070d6600d41e08583210a117c65e88d9237e419c28c87308507200c8424009831e32cc5f182e9006a00bc6378009010309a413040098b06162400481a50101020e0a7936881032f8c617820f0c3a00d40178c6f0c56160c1f28cc9010232f48df85450e7640c2040c58d150100260c78cb317c60ba401a83c1005e31bc317862d0b9e17040e68083185e00e410783d707ca103c65b8443199205bc0c6877f10be218c0b6884d10860e7c8628425180e32e4b238bbb03ee04dc11280c7091e00241b38081053a3242041c02f18de0f8c01ac5890b0e18b4317803511aa110a01ac5870b120ef465b8083197210941418035177600bc637804f29923304140963f16bd0a0e2c4802f18de160c0d58be30b0e16241de8cb7010632e42128c2f041e0f1453540838b0e16241de8cb7031e32cc0178c6f01060a0c5f1840119221aac0248053177630bc14e820f078a293a355c18f005e53346374283996e00d45dd802f18de493c661804f07da063c65994c90802330464882a90d5658fc02f86d9261a0a0a041c5870b120ef465b86f70b0e16241de8cb701062f8c01a8bbb005e31bc027818f1966532466082a912950a062e585c10a0900d60178c6f249e1bdc661802f18de160c97e803520f633246178cbd100e2d22041c18f005e31bc05e808317760124a664083817a161c2c483bd196e063c0178c6f0106324437b828100a62b7c76e4281831e32cc17480bd185e083c52c8a4f15be0aa40098c931981020e018818f196604dc2c38589077a32dc37b818f19660a7403b802f18de160c2e585c11286020c282904c8107330436c818f19660a7402f8cbd09ca020c41f8c4f20c60a024a5ccc100ee00bc63785cb0b8241ec65e850309ca2b1a4a1c02f18de160c362894312964e3465e8ac92c8a33224a1c02f20f631ba0c7c02f18de18bc31685870b12063c1eb83bd11ab0eec36bc3f90881063e0178c6f031e0c14661830317c618ac2c1861d196e23541f183e5185e33241078807210a1b5a46ac02f18de063c65b86f7060a330c1818be30c56187483d8cbd0a8e149459d46f7805e31bc1e283c7185e3e0c664418f805e31bc8198cc9031e00bc76e8c6e831f00bc637862f0c5a160c6179031197a16340c78cc1262a3fa45f183d7196e110c107908514f21134530418f985e00bc6379031197a163437b8bbb0066160c2e585c10de213942818b0911aa07344a18be3009e145c1378cc307820f5c0c78cb69287160c584862b0c3a02f44a185411751250e0628a8a91ab172c2e086f70de2140c5dd8cbd09ca18ac2c1861d13d2313c0ac8be3197e150428f8ba88def00bc63780490c5e18b42c194b7199200d461786f719ae32ec81886cb07ae32f46618cb7088616344039085283e2dba37bc02f18de00d46178049296e332431585830c3a0c0c1828be31986201c1078a910b1a1b5e65e81a98a8a46fa01ac0490b0616241f181eb035100be01788d5185d) (q (ReplayFast.packedGroup 6 0x2124862445d8b9e54fc317938106b608cc2c38589054a305c67c90c508ba212c64c902d0096099c35e8d0686db0fb422f83fb080231dc1b68c7888bf0fb415283fb080233ac67c836d884a1bda191c323054a0a8c5e7432397660aa46404321850a096c07c8321270e0a3c107832308020db2191c45f0646322222fc2a317aa0c8e1948a6486430a14174862f017a096c07c800b00120de431685cd0b9e0d741ad882104660c8c149806706da0c84107845c8643161c2c482b706424b6222eca5b14c611cc524436d98f20a8c5e0432380160024142908d017a0de4191832184a6161c2c282bb2c020c52142c00b00120c8412d80f9050a0f9410782e908ba094c2c38585107e1a9ca74845f17aa2f4c5eb836d100e0aec8128a6906562eb222fc5850b12012499e428588ba0aa41f2820f05d200e405e82851a320f5c50e802f19e2308c686824d02de028c02e90c509322432142c0bd050a2874017820f0b060f5c22f8ced19ce201c64e445f841e00e4126816f05060ba46848c13100e028c02e90c5133a243222ec2530b0e161438c86cb0d4d0c8612d80f9001600242c186d50dc60c841548d1707ae0f946758d19049a1dfc174820f08b20bfc8188a610b1a341a22ccd191a261c3440386b30e56267449a43218dc6096c07c800b00120c845ea8bcf05d2083c1eb83e5177e2f5c126877f06da0bfc5e98807133a426a1b6c583206229842c68bc48643002c0048689009209cc17f86e3061703e4142c3790ee5096e07c800b0012094c1e085850b12310c12d825706161a243718c3f05520a145d783e5186a01240338c45049a1dfc139802d05d20bfc05982b918822fec403832b1366426a185c3c10016002412d825701f2310c12985870b0a0c2c5d782a9050a30fc1f28c35143a1b146228bfb0d4e0ba419587191882201c13082bf057642a458e8425186d0c2e12980bd0c5e18b431585850b1217342e7861d00924e1c033802d06ba0d6c16182b929d220841198c3720621b2c62082950a8e0bb457b8a9908da2c2a12dc2530b0e16142c180c718520b9c15282a3187e2ebc50e86e325d62fec61d80a3025a1af4133888f2076032414a81938e3243aa07cc00b001203e40c98c2904b60a5c1518c2b175e1ba416bc35f270d096e005800901f2031c0c98c2905ce096c5fd825306f202f41e085870b0a097c44488af061630ac37482ad21760c5212dc0f9032630a4005800906d630ac14b836504b60c84560425b878203e40c98c29018e0b9c1b58c2b052e097c448891f001600241298379154202f4990831523fe30fc35886d90b0e160c61b82d7085a1a241f586f50faa1eba0c9c193041e03e4005800904a60de455080bd26420c548ff80c705a2108c1b5825b14a60bce14b885e85af002c004825306f22a8407c80bd062a161c2c290ba84b70f0412d8c6b04be0db4446425b86d611620c9c0f900160024174820f03260b5c12d8bff18060a8c374835f270e2eb212dc0f9018e002c0048379017a0f04051812d218a212c816825b062a0ab463582f3194d096e12991ff04b62354374845998d60a94651425b87820fac12d8c6b07f6334216bc19305d203e4063800b00120f0422e90c5109621348168599260631ac16b842308b111761e08bff1806097c16b888d08460db62cc84588327002c00480f9018e094c0c9829714a50c8e174826083270ba41bc80bd17fe431442590710646320414f8192864747fc470430b825a0c8c1c342d78dd20d7ca5c8fc8855b1ba41af94b9245903e607c84610c5e02f430e83e507ae002c00482530e3e0c2c316862b0b0e16142c182e905ae0db461f8c45053e0ab4550932105fe09ac620880714ae2b8c4878c25044a2a54a408545187a52442078521144d0ab6129871f06160ab21b6c2e906c60f941eb82530e3e0c2c107836d08ba098417f845f053e344c60b8807064629a222fca4d14ae0c8c4038c1a88bb308c68c8323053e29321b6c20f04a61c7c18583c115424c8417f842306da347468c829f07df201452b436d841e0db46758ced053e4c1a1b6c20f05d202f431585830c3a05bc1e688c102da20e446794bd08ba163440381a91a110b5e17480f912ca002c004836307ca0f5c1e08caf1856325c10782d715424c8417f8423194e0f34403904685af083c17482d7084600e46578c9718060f34862903b11810b5e107803905d20f041b692b71f9232bc60182ff014204b46538807264903e61eb800b0012094c38f830b078218bc31685cd0b9e10fc990836d081a0ba416b8c9b1856325c6018039041e109407c90c485af0ba4316862f087e0b5c1f782ac85af303c67c82d7053e4edc0c943ef841e117c606842507de29c222fc321041e00e417490c5109a40ec2cc88b508b22f1c212829f19d50db638f82530b0e1614374835f0d4e09ac95b430b8b0e161436e86c50d4d0ab65fd82ad187d0b5e61b8c4d181d0ab60968d00852b31042928c3a84b74f6413386bb1a31031e01d8039185100d628f943a80170ab401a800b05ae02941558379017a161c2c28c35041e33a409d80c7207622d412d871304c20c2c135824f0d4e47fc3748ceb192e0c6414f838684b733a405e862b0c3a33b41888545196100d614a825b00160b5c05282ad19de30d464b845f0072083c45088a520e240eca0780c7218a) (ReplayFast.packedGroup 6 0x16822d3d2a32c6a4c242d34bad8c0208dc0dd81f6975319448474b6f937e276c227899696931d54a15445d809e53220c4c45d0312288258ec45108a62a1a585cb37168a113c5364b0989021d749444b03948651d451e4af7a9122e5257ad0fb150d2ba64ed89df104a274a573c10b0aca159c319949a95cb188c2214ae395c60b9496b4ae39e820ba46ff4ac9ac3e0b6c5644ae183ea548a49ec68d2b5d1b66009801d01c9017e02f86d912792b7e16d8d8494bf127c52f4ac9ac3e0b5479d4ac7958e0b6c1728ecc958f3aac16a8ea89587127424f856100552afe13087958f2a2afc16a82eb1e652afe79f82e11e511e5617282f10f29293e527826095330eac20d4a6f875229ba54ac7570dfe1dda513c0ad144d2a3605682cc951729ac2b04a718b8a5672535caa10eba1c8c2b14a698c86416a533ca5b0ee9298e3a6877494c31dd436e877894bf12742b1802a94b71d740158b1894b307e40d88af50421295e32c939c94ab15dc7b6496f92de0ba416a8e1894a305849908774949f382416a82eb05d23852526cd6b053a3c7a1d9c6a30f9600b41d9878a94931a543e891a89457043c7f54a27808a039250fc79f1db1286e085856484130b1ca6380b7045505e60bc820894031b7c38449fb804a005c06e49f5802a4ad20d1c047034527ae2518577195927a6028950493670de409e81311b8926ae7898f0909c23c324cec68922e9257e15b8260929706c42f68f6c926b12dc280492d84fe4e1a48fc02525a5243e0d990d2921b014c9c1868d04e923b6b0994ff084e3b3a46bc6230ce123563e183211035233e1d5878a916f1beca0d48b589821692456c7f318fd229639d94f901b247ac188904d21b6388a435c18510d624121c0c0bf070122462509372859353740d8915a842b215c42d9013125a570c10a420785961c8c16482070c6d223ea99888f08c611bc555488fa8c22aa2446c55d046521ee30187c3225921866288b030839217e2f888ef1b5a45ca429c48523f521361ef930890971ad401e84a6909302cc0904843908604d409e8d38908735540998e508fe33b946ad81371bc91bde3b585048deb0c1481846db8bf2130a1d6c3ad0f151aee129940518d91aae4f58de48d071eb44ae46818fde1fc43b0927a86570c7c1958ed129aa39522c2c6d90d05099e3f787f104cd14c643d82808a431cec06c854488bf104c59a445d8316060c51d4449947a20a451f438790522e5a190c3870642113c2244459a19e2cfa224c321070e1fcc22a8b36887b17e417987a70fc90fbea669542871b15c43c7438794da0c843f9836d889229d20c4c18915010c861908a86864703d45344321968a1fcc185c44716d50bce36186c112a50a5682c8232850b175c40f4283802e0262140c641131509a61bc8a2a84cf23b493d425fa0c207da12dc5f512bd092637384d6835306ec11b822c831b188482140f9953a0982066d0cf034d031e2c49536806b14348c0912e806300d46828d0e80170f040668031018e0ba40d4825f111222bc07c800b001206346218ac3071a10f461b8129026e2fec5d7952f184906a60188c29031b03341078a5281931a4c812403185d2002c00480cd157e0bfc018830a8147310468e858d1a1100c601880bd031a00bc06680a3052a00d410781a904b5028e67d82d1009202f430e818d0c5600bc2a380cd01f229541078c43188230ec61286b5050a00f44a28949207240ec25384d9050227d4064814f01462fea018c0bd0c3a0634315802f0a8e03340188baf178a2f4c107852514a900c605e818d005e03340188295041e092412dc3ef1a11092605e802f006a06a62928d0e80630ba405e861d031a18ac0178547019a03e452a820f188631040188c3b0d6a0a12018c031026e25044a4906720c640ec45b940f01920e1c61580a3062e1b8c8128bfa831b1b140058009017a18ac30e871905fe40c40c640cd8016002417481a905ce002c00481a9019a0bcc0c98297053a2ecc2c192eb18521c6412980bd0c5618742a0820f0b064bac63e86bf0b0e16142c1945d0dfa2a343d78803191906a617480cd053a0a5c1bc80bd0c56160c30e81a918520bcc5d98c8525d6151c63e8525062a52ca0d4c2e9019a0a7c14e824901f2002c00483d707ca06a461f8d1719d6346410786db0efe11620d4c61d017a18ac017854704b62ebc5e98bd7041e06a212dc0bd0c3a18ac0178547009233ec12d8c4119da3474684820f0505096e124825b188630ec61a8c450db61c3424c86b5050a1dfc49a425b84a616142c48039041e06a46908d0d064a1ad4292828514ce252415c903b005a43140318c228353092440386b3133a2a3c2928d0b19ce1b6c386877f213106362a0873e819b0ba413380bd0c56160c30e83210352096c1908ca704ce30ac01c80f9195602f41e0862b0c3a327c2a386b50a4a0a144a289492072218481d8531195e083c1ef90c5019a297c64b8c03026e09a40c68bb70d56312a190c26700160024173c2ff04c1099e12d858318d60b9c15282a319462edc9758c9f04ce147c6504267878231ac61580390d7a099c44790ed0b06129c29884d9195e1f7cad842858e1a1494396419384a6161c2c2819284b70a1412d80f9001600241e082e906421a24371820f064600e431685cd06da54fc9c0831706b6208422e8bff025a)))) (q (q (ReplayFast.packedGroup 6 0x436c57682cea5ef29d42368a88a5b3299453a846b15114b5e4f680f314fd4b4e542879115014b462858918a54b4a945c452b588da2daa952c46d16c14a8e6e48de30b1a37aa94dc64b0c9a2e1a5a6cb4d15614a3e5b28b690f222daa48cc65d123221f447f942ea51727bc0608ab0a5132cec2518b38a4f702fc0628a0ca2671ca4899527188ea54aa904d18d13e201fc505518d80f601e45674c179fde4632466c487037623349048c16a2df02f48b7525981ea12ea927c0c115a1491e0e48c7a911b1994446460f8bde183a921d215104d2f4e1c88bd2a47f00ac0858a5ea27f4b9489f522f85a2569a8dac015236948b69cb9259210514a62948bbea43f0e5406c8166a41b14343b252018c8e192c5c04935811e24d28ffc6fb23f712848ba51e9a2ca56dc5d651e1a7ba05928eac239177d46d628891c8a3532ffc29f51a782fa01dc5d64c7998f219c260bc1bb182d46868758880982f121c60b5199a34e2ed28c6d24108813d8e11a8f62a30315bcaaa51138c7a554a3cec0410f39321e5618c86a08b33fc8894c5d81a24112584c11b161115fe01b857e8b9f173c62e49618ade258267fc49d19fd3b461b28ed0888b1fcc222490d87ba2432425c5251095233e3fa88cea2f70c14acc51758c8e524a312c037286506762fd819c816b189405a51738ea61d343ac802b0d4d286e3ac8c9d1436459e318900aa2c74f54ac3515b8b16491a8a6c7c5295d44ee5619548a25b179caa750018baa4002438c5f32b950bb61768870841715ac1054fc3866e3f0a735c0771cd543e62b590f89ec348fc7b081312be5441e32785f5062a0c3405693d08fa31f4488351099ffa141258ccfef16324f22883c5d70f9645ea879c39125a143ae48184baa15351f425d509d8f924fca84cc48d0d012f5e246875b251e2f5c64d414780f615cc0a3508d8752445a842d0f32b0931363a38c4c84bf445c12f50798cc21f44a12505b8a2211e4256819729bd41663ac94972c5e1dd225dc50b0975097e0dd8235117e097a67fc68f0d4233fa823c48d0eb6042464d4bd783420664087475f893a127c5eb46818d021d7a820c7c31f6e1eac3d09040916b51c445a50418f860c8490e5031864251e2662c23d0a6d2ea666290af175140b611d85369fdb0c54188826b057a0afc35d4fc194b61dda7dbc5f90f4e1c0c3f24f7d8bf21f9279fc00f12d912ee2b59166833b067425d4f33994a1d863b084829e5308dc29b4ed98bf21eacab04c8f8e8e323a768c06f0abe212274dcfef2a2139e60cb819d021d388e3e28d7d1fde458a70cc6fd09ad25c64b883e323d538562bb878e9c131cec1304dff8212444411c8623225617241154d2198f219ba68cc5e30ad644225ead4f922862f5268bc65128b5344e2bc93c09a1f19648ea4d0b8a1214fa684c3910ee9341e39d839523d653e43b987072099341639985429a031f143e090ba979f1cec5e74cff94b6127c917802a99f353e41304cf78af201f495e4cef8b92176c3f24ceb80ee222a674c7070c062c12671c10b2abd33260e98139042100d63288034998b04649ef4cc38bba09fca874cc1840612049214cbf8236310a5e8c48717a104963df865b1f7a06dc0924931840612044984cbd899215ac47e913a99731d647fb4cb78bc64f8a659c237224d32c6264856b19ed25de11c8cb4920b122c3e781c728220e8c48293d712ed2916328912e920b071c52290a28ef7191c482877b292532be0ad815124d532ae165801504e5329e7e083ba9947097420d4ca1977e0914294c153193108c6246823124ce00ac5154231891a14a408d85db04611d8e2e385c90ec5327e1228bbe993b12147e84c9b903e20742ed94e49933462c24285db22ed11162428203088930a62b78c28992f3af477382a11aa932460228e9b01bd06e6209802b0c0e1f0c33187070fbe1a74866858703720eda647c0f52a893236186845d062106e600f81b923d13226186939306212afe1868abe8c1b03dc2b8860c8ec7206c31a822c8ec31d8c0158760990335348e14c7f8642097263ec62f045531e6311822a98ef142c07b91e10b76461a635ca5710f9313e24681a98ce2188c0d4437d98d62e5c593837d156a3034afc81f921be2d543de90f115a922b622b8b9886fb313cb078c6b164e2e5c4e889cf14761ed45c58c0d090a2efc86f8fd1231222b411c8b550e82171c5088fcf01ea2e0463794a716ea0de4617837c98df19642f991e70ae6132443388fd2536572a636d07f208531aeb079215181b30345b24c4f870e2e52626c0f52b01312e0818074988706ecab74c3f890a468261ec239294930ee952830c986f15bc7304c35899a1d92617c7390e0a1de2615c0132ad530a6060864b0a1625848da4c258af2000260fc6310c6610fa60dd0e524463efa4f4c7790a7e27a42a2426784ce31fa60bd267021e08c2609c73b29f24bac3bc4c0f8916099c12e4c0d889e2e62603c3212385300e906955a97ff1ccc8cc4bfb81b64a2a373c71f0dce1d925f1d4f920f647aa5ebc56900552f5682691ea8e7b1a9c39e93aa948b0e8c3f98a4497a71cec3b84bcf81b251da5e3c0d1220d0e1e1c38b98978b11545cc4bc1926621741c04bbfac5640425ddc41111a92ede1b390248b4f16842d34bb397660bc417a8df8976738fc1778f56975f02e448445a1a09e) (q (ReplayFast.packedGroup 6 0x4162194c329065506760ce905aa3f333fc5eb405f8542017a452c395114921461718850a2b714648ad4c8f88e2323a5eac53717a90ece35083b298270e54609425b8c9e096a087c11b0056043a3fbc7f723f159562078b5cab931d1cae45631aa0647cc5c385752bc22e42a08c0772a994e562f99394a6db105441352b782a61dd2916c393201b1dd43bb86fd17fd3df674c8f990b1a3e8a799c5e126d91d863e187610f463cca6a1c58d1dc5111612a8253088a26fa142c50d050934ee3d58f7c981f4adc10485db2a45122e2459411181d0a163ac82852c62525a25cc19f0ca612e2142c759050a48e269bc0f516590f2669d8d370792350a63ac4a30bc6132491648c58946190c63a414581ea15bc66a886710da231447e885b201a49841928144997b32f447a55ef8fd6595230ac9110c2a57bab2ac1fb1235594e20a823c994f428c653565193fa4ee43bc5223a61a29fa48ac07f1f7e488c0ec45278a1613242b5891511ea149a41bc5e3106d593e8a585ff0e0e07bc445564d847a452a899c0c52265592e8678b96aa73162c0c2953898eb132463a53a9881e2d6a478c07b275113ae628841d094205f447884eaac4b433c6a45185989a4614b12502b83fa29d2308c4c90bde19740db87bd0c2240aab24c8231485591e1be8a908fb3290c51f8823148116f62de87d8a21f132403d8573221d16fe53981b30f7a16fab22c25d16b558fe322963eac87019c04d56419a1e242aadfc5e7030a074a2d1c64f0b454d8e5e38542a6c307e45554553898e154a99bc46d266d434e03f90d2a56b355477382a71d552a8e5499363159927fe4ff8aa316b943fe87f8ba6a48f2aec2398b5aa1ff4ad455d49ff93fe43fa91dd23b248d28ae9338a2aa1ff4d84554500d8f7a43fa288d00d1add034e28880d31a2d20de32195be8e8b355477184e51dcd1a1e41b87450d0d3c467888eed027a358ab1fc6491701348e09a813b1a45370609c8dc0ac7b19bc2ec962c9a930df45404c6998d2159a69ecd3d1a9158e650a8b790af22e127a5ca7f13da15bc53e4d3d9a7a0a6c69d4c698aca171430f866e93ef31a459542dd9f5e3d2c16e8f8493e727cc7fb89f6ac6b13643844e158c7a3852a05c7cf281558bea59943a98671004619430f861e0252655c68919554eae20393aaac571b2c184873e81c70c24071561f80ce104c30382930d1242d420a9499154d584e39c80e2970756bc5c14cab8d261cfa553c0670c0e2a9a17fc71905fe1b2c65555afab5e15dc2b68b72a5d317142eb92e8aac3161c3f7956110354e9e0a493a6aac3198c40a9560876f05dc1db5369813a4da4187c603061d583e0248274ac030274894860300d213f2affc82513b557f62fc87a10fc907fe0e081fe92eb4be43af871904a6412c956949712e9227600e889cabe7005c1db52dd85fe1afc38c82530dfa35f496e82730d4e253400a88cf0c15577e1fe81caa40f1584b1884d1240d572e4e995c393ae20a44ed55af96ee15ac5c65471a09651c2a07d40f0ddd56a62bd8ad0a713052c0368225271156761b58160ab33104441355878e06209a7e1d5fd1f85560e00995a8a87f176ca1f556b82aa4992919c0ad05fa48ca52ac5e914a93ee62168fb8aac318dc48480b71f91555628e872ca90f2064a43904aaaa7209c3ad94f0aaa3026caa7c06515d55526024930881bb0b4406e5545942e01f45bd55418c46577a924c27104de1a2c924509f8c42427a8c9c621232554e60c48a2ea39b188c8e65537837608caa99c6c50edd30d6301954d111630d2a97c2412b4154ae2e39550a64f0a34147801d264d548e40c9497295530ce431866326ae207c2e3937686270c4c61955198bea169aa88d367133a1d92a87c4cb29cd3f363288fcca9ff07c40f085dca9d3093c6be894d29cb0f5c3c554df803a005404d54cda5a64e5aa63ca6514a60dfc4f654c3a5a62a1aa5ec56b14fd52e692b86971f9d4f3634a93cca96b2e7c5ab8b411b362e52a59d46109462bda599cb331725522ea458ab2a727093c4a69392a95f1994ac154a7a2a208ca604cc09142d52963728764a9371b743628708a9272864a40ca1710462852769d3210e3e436c769547d95ae2b6c4148ad8a8ef1ee4a3ac5c51f9d259e4b38a9a891312249ab54718dde481a9e9c0b327a531e611b8c78a8c351345bb543b970e2e244128b82a8672a14541942f90522a1aa15d0cf237d50965438a8510462a22527c311149d505e5418a87104a2a22681cb9f17462e645bd8b911a062e1aa07c5c50fc94fbe1128242a7c7285c50a93df9052284a665cccb16594e1637187e32709130626c84c0a7a70d749e953dd84a63fbc39053d785ee0d3438f8caaa7a3029417180caa7930d3438f9224a7830144169522585f2489216bc6dd05ad4ede83f8540a75f07bc12253ab881217729cec6cb060a335a9cdc2f71541468e36491a2a70b1f74a7b5383955e4fbc5be535f96ae2ca413d8ad69fdb51fc3a9874d0fe6253465290bb1fd94d363ac947ea6831bec5344c9b891a1d6c64d49e38ad6278a070c2d101c11e763bf879ca67b01149b4532f94ea2a242338a72a64b03d453f446394ea29942318a7298f306ec63c530da5b604343ae8567260f187c8af530593ca28d403e8a24963f4c1458f80f101ee283a982c9ef156603d454f53038e32) (ReplayFast.packedGroup 6 0x3b24a1d946103d62f8c98d82611dba33343b495a08b5f52240c587470f7e09ec32088c907e252b42dd8559078e16ba2e6c1d9197e2e442c18c4301d212041018cff0c0e06ec3328b7b09762e1c2288653135209842e6908721e506f6383958e832f080c0de81bb117e31c433b819725ca44fc81f802d03d6054488b842d07dd17ee2ba80f50e8e484449388fd1162155c30982b68123181c383888b0122022c01681110a2a45b22cfc07d28bd13e620a81d884bf097cae1842303b20e5620a873084bf108c3988cb10b3e199ca0f842303b219040cf841529ea25c42278bd70bd653c412f93e3072a523c23c957928fa03042bd8fe11fb22e421cac59f03b210543338423283e32c412f93e329ea2f5ca7889710bd6113c2be8281125624cc477885d072a55e4651947c872b1054681425f882a53d45eb819f0bf6160c0dd8665046a13e40cb83951436103c12f9579184251f4500886b07ae56bc7904cb183b2199c211936d0e61167e211859f0e612f0eabb8bc319611f9e1ca889e8b3f167c2f587d50cce507c22781fb084619045cc94f5104e160467b93e31ec6523c6849579018215ec8de892728fa3f645c894a91fc21f9c85b94f09fb332e48b880e906f24b02684c667104e507c2278641285a1cec5c885751fb234247f0947c9a1353c4aa98d089fc315d407a837f25813f6605e820f0a8612846564f638b3e1f54333844f283e33dc9f18b990bd615f4140892b11de3d8cabc8fd328f93d8e3ea88271a07514ca3e4cf78cce209ca7a8b9903b213e48238a1b2af231f468195ad2b5e083c6564c8f991e3f8415b4bc1841e33822cfcbc103b1067632984ad0b3e06743d091a899470dfc67b4c4b974e2dec5c88c4d16593066a2a9458832f44540cb8093183206ec11a92e50bf622fc7b19045189610044354c7d8126445430281bb046a22fc0cd8195081e21ac6254c3b98760c52625c02d1ffa312a5e0c42312e2113c2238415168924c6320857d1782262a435c665065a31f49bb448b8f8a44e20ecc48b0cce21ac12281d91261122e0ec848b1946106a245c86b03b2328cafe86670c8230242458dad1256451c14094dd0aea5184a1d8b330e0e180c7ec916f9116132c9b44ca38cce21ac12281d9112e1cc2498cbbf0e6121ae0ec886b0642328c0ec886b0f86462c398486b90d6076420b448b8bda405c2458cfd291921ae0ec8667038e57f443589312146225c074810b029e054c33388271996405c599916f28c21c1c44f87770e2630d28b7c5710992417449388fd0ab21d1c54bc455174d21ae0ec873196161154185448b968e33f45ae42b78f7e11c4ab341d983b20adc33382450e6232d45df848b0c8253d49f1892f16de25c423b882903662dac26e81fb291e21ac1be91f911be55e4a81947c91bf1cec2cf954b0f4a1eb431890db22e6521a435c1b30cce2be443588692af21cec8b7448b8e62199c1228641125e11dc0d9848b181a1eac43d948f2412027426e8d631006285a245c92f08ee06cc5b787312592341c39d848b0f521e8c8b9913a8917199c23b8185048a190443d948f2412027424595e9142d1cc633388270cce0914afe8c0908221cc4a1d94dd018224a437d88df283652243d58deb26b630ac89480791ac5237e333880316b6540c9ad47318cce57f46048411048a190439d873129121eac2cf935b231a0274a3095e90afa47cc5ad47318e7610443338641030a122ca3087070ef20e4466594c5104a200c54b8b5c891701ec46f898a856f07643988c11072a411c24582b7083d25c65b4844f1745122e0e390df0f9e308424544f9872a304439d80d929f21de4530852f0622538427c84af04ce12145284731856e199c41342b78e62199c0ec8641056e558c50d8411125e06cc4b88d07259230343d5887b262256bc3c7948ea59306144f5948f259221eaa47cb5f089e2dea683cb87089e2d824b8c3950e760364a7c82bf0ef20c449758a50856f1cc40ec86672b8a232c15b94890f5617e420890b526b60afca1d897128c23854a474ceb904a2d724b8c3950e0e416c85d8778925f2d2c2278b5a857f17e43d58970856f232cae283950cce162c0c282b7287627aca30860308221c1c61787790eee1cd415f48cbabfe277a15fc1851afa1f943c6894d21f633843aa856d16a50ade1ca873b1a0e0364609831102c2298452882b7057e042c3b247318e6228fc4148a408e6357f4ab184779466113c52041d983b2569caf341d98cce209c33387312bce080c32084112bfa076467f848112621fdca0685c90bb62d6c9ad963118122c241c98b91071a513438387e5152a25320ecc4110e62080c33285ed0cce571466589db174e2d6c0d9965729121eac2fc90b526b659647df89152876232ca26892f08ee1c1caca81d919d62e42b2cc7ab0b06194c4d485cd119e3a6ab2bc667298b2d6c0d98ba726b653147df55fd8cce2c0aaf7c3931be10dee596847116b50d161bd8344abcf0984a8cc45708962daa610c68b04d61ce4610549d900643ea8b7c6fb0cfa08448b7917498eb1934af74c0fa99e303a24fc56b18e9067624f819ca7130e54af348c58ad6231299ec64f2a31468e244949ca0b71f04afe505986ce4e222eac1492679173e2ea85ce9c4714ec8d14cff8d4a33fa2e6c5cd1c4506e637e81b88d771c7c35d432b872a))) (q (ReplayFast.packedGroup 6 0x6c6a64a5f80363fba4f0c01b1fc9277600d8ff08d4f006c353402d803600b24ecc01b0ca6160ca0047298a1629a4251872922a92756905912a8e3b061438e49d193a23d5c16d8f8c93a30bc41708f308df31be417882f51bed27260ab89c90a8a194c97549c982ae150a4e2c9c505ca0bc47d049c59eae0bac79e49c185aa359a4dec01b26c526de1708f76936b2ef4a7b49a59eb60bac7a0499b8bb2172427f49938626500c13095ef0595263e1308313199a37c249dd337266a2af245fc6c72905220e22a8a16845f333c5778c30844f49ac11782270c111d8679a82ef1c2d1be67a882ef1c710e2e1c5893b0df11d7e3cf8f0c8d4b276c4da8455132d14be048899681f3094c127852f01f11a86310926c8d1f006c129923080574acc137804f149d008e1778f3080372774011802b0f6a006c88f89d8893b118487b888e893706dc52a401b8036304452f923f01d2008cada8afd219e27244c989e1134a266c4ee89d10cb607e48ae87e9012f146c43e4023976230444f0401b893a27544c787610036008c6028097136e126c57e90cf138a27245f688be893b57143338761180a00ac35086a5093a1a3c91c91730ebe19e49f78882936f1d844c9499f89c236823b0c761133e27748a583c10056275441289e113630c84a984761933e00ac3308bf7093612744c789bd133626dc4ee960713a2452c4ea85e1104a27843b0923913911d8604889a50d4a1a3c22794a313821d844d8499f9586319411b899f13a92b0e8e0802b0eba2b0a19cce5106723b824cfc091133d0cee19d8b1a98330dfca6945bd958a306452945b18b6216f2656c2532481328e7b782991b6530662238acc906339aca1388311add2e0e60c8b8298cf299454484751495312e62582f105de37a2625cdd705ea3ada621c2d51b9616347074c1785d20b7c748858d1eed2f5eb1382d5143d2f065e082e505e23ba25e0ceab05d63ada4d5c79f13552bae16f8f74952f37741728dd68f2b160c32980d727950f2e6f883cb0f2927ae2ec84fc93d3566c95d49158366245228dc6fb0cfa084428d9174935307e48d59228919307e49f547878f0e48a245fc07b1b4921ae03d886a876b3fbc857802d087e0ed460b48b18fd2204a455c64d03161e64ae3486b8c8e0614a0d919b226e242a245c60309151e9e81f83768f0f06c443f8dad2b7d1cee0748c78885710ac932467fa94203c433f471d8366434a1dcd5f3077119de0d987bd0f22467a186c0270032093c129852f01be1cec1864669900a36e21a0d2b50682353c1548eb48c2739dc14f8e828c2317f483245fb851e35e49bb86890f8a52643f245cda2821cec32889e90eea298438e920c8b7720146af45af8ce6187c977455981e61842283d04b231113e60c281ac89731e1c9b84445851e0a3434a8395803e0eea1c3d5ab15d602520a0c07902810ce619c8ebc86f70a7c6a84341a56a0a941518d5c862b3a1c1078dea8623503499142bf8e7653e415f877914c212b4a70426b862a0c4413585068507007c141425f830a21f443f867d1b5a33220ecc92b1b5a24a433e8927202607e40c281b122ba54ec10841bd88ea52420cbc8032115024633381d90376065c1a0837b025206f40489011187e462c64e80e90f921d043ac825f070e55e41ca85eb105246f45c89263124d0e560de83410122199c0cb81d90376404490a918b0f92097c1bd8129193a1d641c39579187e03a4a788b8f21960dfca3e438783d24a5212fc091037a32743ac81970682319c12f8445090a099c86f92150fe6080c950866706f604a461f81d909721eb473988532af24fdc424857b01821b0c954806328fa38dc00682a11c050d0604881bd193a1d643a0866706f604a461f80e921be48540cb86411ce60e1ca7882ab0bc251f41bf839510522d6c5c8827b0aea0d044558668872b199c0cb8091037a32743ac921506f651f41c385e129e219045c78ba30aea3f844018bc086f7065c0ec8667037a0244a9093e2837b065c12f819d96d220a45b5419783b20e54ab180919196024208ac18b13d50246333882709f2405c54b95c50cce13e439881d90c0e06ec3328641104a065c50b8091188632fc0748b330aea04542c18e79037a1c1c245819d2876142c865837906f623d447b88fd125215542d691bc86f7142c060905b2aca14b425087270b4a1dc43d38a5a837b13e44128197142e024408a86670e62076465f8b33188603a480b94610502249c47e91af0b990456333873103b232fc5998575188604540748481202e181ca448413031648446708cad124e1e3425088fd216a1144149826121e61d04ac0855928c2131c91a4091904a065c50b95c50cce076430381bb1996104c5ad837b01222bdc2d781bd28c116be33384f90e62571410193b328760a04499885d19464d6a048c4f9202e57140ec86070376199c0c585af28c21c1c2898091160a16242508afb195a35f42bd84af287516be3338ccb0c0e15f4670878d216a4d6c147827b1d8607a4747437b904a07640cb866708262d6c6658a172b8a181c0dd8665166617ec57b858306f6122c0ce943b289e0dfc9ad437b8cce518462591b90501065e41284f9202e5714333873103b2181c0dd8235117e104caaf8ce31e4e065c9ad886b06f62d6c0748b331996522413d8747031616bc2b685711cee) (q (ReplayFast.packedGroup 6 0x8e45ee9155193245a20e0cc4320fa0e4c12785c90bb207140e081c7137a0a3436587330eda1da47b78fcf22d1310eb0c8c4322d1418636287729887310c83090010ef1418606b9002988714840b0804919f6310c3ad90030ee5310e621915120c24032621c52102c201248018a4e8a7b45cc3bb4521849e14843288c430d96382429e822504ce45a27fac6ef0d4d14f62908c430a7a1ccc70486cb0ca2188466b81670ed23fd2621cc43211a052c8a8d07d0a854236621907d1886150c0a6877515422f5a621c0fd0206093c67c8057005a361483d45218212310c00b900322a258742908cf901b218c4287907b149e5354537908d044a0664866cc13219945466218017200641f413985430d8a05343bc50038d9609cc7044c43821203f4081824f005a2f1c8018057009245442878cf90a86076c8b18c4322223fd68b48ff5103145a6a0b8bdd81222f72621c7690ece1d4c88881670a0208d46218b0326b601fca305163849e040c5e380fd005a015c2a186cb2006143c024810b0212458c3b4876502ce08941335163849e040c5e380fd005a015c2a18bff19f23fbc36590030a1e454402491631afa2534a72516382124094365810b0206093c8b1876d0a02444426b8f6f104d458e0b38239044a209c7fa8820a2ab29d42268a8687d30fa4a429116a007093c0168bc7200545463188621009e400e02b85409b0b0f8c1eb911693b332ac80146618362466a00dc65325da143473e92ef0cc2297c4ec801b27d10b461688d84a0670b448194a8d85a22a324c7c2d1131d40de168903680570b440154cad85a24ae2130ccad04c10f2e16883caa29b516c13043b5876a098289fd25f04c10c361868260a00f401c1304bfb97f6098239ec73d04c117362e682608a43148413042bf857e098261dcc3b04c11f9e3f3826086230c441304cab85a232aa89cc2d123393086610826091bf237c1304c0f85a2303a89bd38904c122e616888b881a7034c13042ad85a20ab288fc2d12491289e1688a269e3b0b4478e511585a2560a4b1c2d112c5441e168952299af0b4466b50f785a24c2a879c2d1264d434e16893c0a1a30b448bf4f3585a23cd276cced904c1433690f826097a72f4c1304e8f9d1e0982865d10704c10cae19582609a0334041304cc1998209825eacbd504c12f3e5e7826083b70b440ed4d179a2e0982646cc8d04c132266448260985f30bc13040af85a202ba65dc2d119752f8e5f182608db30b4436c4c1398260982535c2d114d52a2e1688a8a8b570b442d5420785a2081a104c2d104112296452826093f70b444fd420185a2080285dc2d12a792eae5d58260a1670b449424a4785a2291a305c2d10c1542be8b182609dbb0b4476e50a5abea0982707ce0f04c10b4e16882d2a1330b448594fe985a23fa2839c2d128dd418616894ce8e430b44390505b85a252aa825d4d704c11c8e1688722a08b47ac1305041a5be0982814d3c704c1403e9ea826084ef0b4413b500d85a24d22608cc1104c133ee1688cfaa0030b4498a4f2b85a23caa666c2d119992a861688aa09feb0b449584ff185a247727f7c2d125653fb616892829fd70b4486841df85a2077a002c2d100090e8616883a09fcb0b44814495585a225527bec2d11fe90c261848260860b0c1413042fd85fa0982181c30304c10c1e183826086030c0413040db81b6098217bc2f704c10bee17d826085f30be413042bb8576098215cc2b904c10b06160826084e30b44138427385a209ca137c2d104dd0e5e1688396858f0b4416347358e6a09821c8c39104c10e3e1c782608e7f0b4439f40e585a20392166c2d105990b2e16882ca8e731ce413040cf819e098206ac0d504c10af615e82609c8b49cca0d4e35aaae19b206cc0d904c109ae1358260839f15ac25186430b0220dc7ee88f511f2415442781cf1a3d37564b08c2901e6215c17590c29b9b549c0164d8582ae22e22d2c3e307ca1692694cddd05d637a2621cc4305d20b546944c439a560b7c6c24c1798860ba41758e351c8a16346ea496f982e25ba621cf7d05ea373260bcc17188637323cac71f0d4d006e00d8794995b006c65643b580360ed2135c01b04d51cf600d873c9fc3006c95545078036141a63ec01b18f90c4600d83109fb3006c9164fa18036403246fc01b11bd28ae00d8a2a9eef006c91d4f7580364b727b7c01b28e13d8e00d92069eb7006ca744f4180364e4a79ec01b25593cd600d93dc9e63006ca574f278036529a640c01b19013b6600d8fec919b006c4664e9b80363a6a3e8c01b0fa13b2600d90989d1f006c8f0432b80360caa743c01b20812c6600d8b189753006c5d44d018036340273cc01b1db12f1e00d8bc69cef006ca114bff80362ffa6bec01b1af91aee00d86ba9cd7006c8e342678036099a340c01b0d01385e00d90729c1f006c85d4deb803645326e5c01b2ba936e600d91ca82e7006c0b94d79803645426b7c01b2199353600d95289a13006c80045b7803616da681c01b2a1533fe00d945c99ef006ca21479780361e5a671c01b2869338600d900e9993006ca1c4cbf80364eca23fc01b08fd32c600d921c98cb006c8b84c11803645a20e4c01b0391301600d90ae97ef006c93e4bed80363faa4a6c01b12992ef600d90609763006c85248998036226234ec01b0d392bbe00d904a9587) (ReplayFast.packedGroup 6 0x304b14887d0cfa23dc37d9091031614ac5bc91a9882a2ce2295c579094614ac53450e987aa04643da8abb17462a1c5d38b87142e2cb4b2780c101e211d42098b7b092e432e2bc8e6125aa38aa6f8ce5f07aa047408c87b51be22aec5438ba7170e285c59681f92ab621fc477906116f63f4c56d506183de46da6f8c58b07aa180408e81190f6a58fc4118b2f157a2a245c48455168e37c44859013229259526f8c7910bca1f542c793c309422c146f84f1180c61a3a72fd33307ab04643da823d229614dc6a483d517462e9450a8ab9170a2a145958a3f2c7e11d40608a29830a26a21eac3d5047a452c08e81190f6a28a434b912b1b83187ca094a29847a14dc6a48e5f016647f49e990e9145246dc25f89b30f223c4417d8dc1156229f443c8a369b8337043554f118fe23c4454b87b307ca25b26ddd1a920c236ec09d8e50a0c304d4a77484390863b9472b81311ab5397e50c8823142d0f5611e81190e462a2c141c5c52255047608c811d0ed648b434b80b30c3e4d9208ec119023a0a0c1ea80b323fa30ec3b3923087ab0f54830856298332e9c5448455168d0f5608e828302320f5461d801511c249942e2922d225608f43a084cb00a2432c3da89b3246a397c60c8b2f17122df45cd8add01e2128c03e8d449833046408e828307aa432c4708c3b00a2132c3da922d0e821714895823d002a49944d992351832397e5588a9f155e2d34549857906fe3e5260cc7b5023a0a0c08c83d52196132c91687410b8a44ac11e8c3b002a23849328051136648d41558e5f164229ec60c8ace9cbf1ed408e828302320f5486584cb245a1d042e2912b047a30ec00a88e124ca01444d992352476299453e94c71cbd48ee41187e907e6115491c8b5914922cd291cc40f08262d0a91aca1913de27b43f483f308aa281c2078a049be336945bc4dc1ac7215e46d2c82316f926ce5bd8b872b5a285c56d95451b490f563b3922c85070f546f8411d82324cb408e872319f62a2c269961b025e285c22b89ec823b047412989b30092532c52482831fb6526a141cff70506321a4d9d32d0f6a04bc4f689b329262926b29914a9367285c22a8a04825f37040b589b3025d047608c80b3023a01bc8bc94d523fa28a417386c504a6532452492350f2a1dd291ac6c50d2a1fd47ad893c949317f467f9065149214da918d36520c3187c34bc66d0d2e19ca6a0c94d119d04be0978d409cbf03c42bc8e5e9f9b0e8c60f4dc593da29f453d8a53184b01f46124d239b8200040978d231a8104663ae8119245934b66968f9c9b8337146e04f6b88420e8c20f4d999b320bac1788d689b3336641728d729a5b0bc479d4a97959e15e456843a79ed60ba454b4119821a0d2c08c83a71be21c643ae8d2d0d7e48aa7b5ca9705de3aaa6f8cdf1079656440288fcc9a5b51dc39f87748b7b2bf43ba877707ab1c6435f873e874f04641a5811b06ba0d84086875d0f6a257c1d3914b047a1dd43bb8b0f082a104c11e89ff0fbe07bc0f483d51b2216f21eac5bd13fe34b458583d502762ea644189ec949308f43d2958a8b5f2c3c3ba43a792be0d2c08d835d06c204343ae825317521dd4524823d0e721f442d78e0f1ed60e9c2104f6ba41658f42064a498e721f4430081bf081a103c52480c71c1e2bec49e922a9b4735446aa82971a9d32fe7b58f490532368a5d4c34b0eba1dd41a5875d0cbe1ce491592271f761c2426892ef0c3e18ac20f951b0ce504661a580b30eba04643ba8a458c160b9a08cc75d06962ea408681190166257c1628cbf148a1cfc3ae834b0ee9338e71c82eb1c3d2ea63659060948b094c3dc8651148a14342e584d10d96150479a8057175132fe129804f265a30143288cbf19c6413467b522d8ace4c1c2b2521f8122294a15ac711014e0ad290ecc05088526ce69189b302d5483654280911739482e2e394629a4726cc69147958dba1e52903cb57012229ca509ca13012227b28f9c6c1140147ae62483491c5547866f282ef1d65477655490df1555472e80989271102240caca85ad27893b6e198832f067a3b6a44eca29024614548eb889ca38f071c1db51c1853e56ea222c40b088946f626c809aa373284450584a3141946be5779496a11b25b40f58416a0f31e2c7074d2b9cee209a675cb5b19d62d5a288d36b15750f261e48dc50a2204be09a812f1a553716099908c87930f246e0cdc5027a37027d5c663104d24ee5048a1908d6280a19dc93b06753d161fd8444949341e42c48a4887ab27fc2498fab1d3a0f547a2518da31a0dd28d5c96d26b546a67728de5025a395a241caef0905467632c9512a3373ae47588e4b1a9e15fc759518d88020dca462c741118945fe38c873ea2e303dc1a2426384c618c4a984801a106231447f880126813376b1090df161a337459a42d9aafa1fccaba91c32a6211843a082d9167945568aa8b42a2af024453647e78aea15c42b68a0516722cec70487e69787142c8ab87271785458e0bd802ca2ab20a45a2515188ee2882846c9b31b8a04ac70f4f278e3e0b32621c2cd04063c9a609d4b5147914862908a8297bb54648aa49bd8e3e0b2a290cb67089e2e7a0e2cd7d0fc907060e0961d19f241ec0e282bf209907160e080d92c3a33e42908161095a304a0e0cc4320fa07040e2952d0a2e55020e2cc430a4241f42a1939d02be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6965be80d396f6208c5bc4035806a034c685837922821a840739075050e06945c88ba716f62904ae48b2c834b0a1c0d2803501a6342c1bc91410d42039c83a832308ae29fc5328a212b922a22191c45714f50a1e3fc81a5834a433c01a80d31a1645043508afd20ea04a470483910ede027444c95b10cd22e445bd85731a8e107c19190a311c10696328866d0b92433c01a80d31a1645043508afd01ce41d409487690ed60694319823306ae544404e88990cd22e445d18b7b0ae642b46d541a58ed2151429f805109861a2434586910eca0e441ab911513c1034e8a086a120ea2b7c06982870a1257844af8bfb034a0004887948f089e15cc5b14bfb97222dec2b981a500012386470844f1a6e2e42470cb1b01ea2d8a191c32317210a1e350907522820886094809c81a72b7c09486a1061a034c470803515fa41d42848d7917f608844f0836f050e107a5fdd13d083d2b7e57e86a120ea2b7a470cafd0d4241d44708adf806a2f7454ed0a3083d24f656f8d6891c338245fd8ea28ff300d43508bdd090245dc2e48fce8e7b4c9453245cd96ba2d644118b5a8a1f0df453c45099f9e039c2fa85cc834b454403d8111a91e29ea06dc29b1af500d6350812915fa039c83a81111c12238428780db0e7a13d4181839106f202f47518225043e03a4328865f219e19b48a085c1113204fc42b88fd0a121dbc7f381a5211e00d43fc869108760ea47f041a58252536c3b281a5133a0fac334800d172215cc5bd45098d422bf483a91411132433c328876b2a0a56c4a3b853f0cd214245c8956916f51cf657e80e70d4241d475181111c12087c09486510cbe0c34867866d22821dd453087790b9a17047f38365127a1cf2470d1830105143e8a081110d4208942878e090a86433c826450f9a2e143c7048afd0d4241d406988e106260e447e682ce82231a84112821f044641d432890cf02223a8c8a081291fe247248da86310a1e2f74a06844114de39ac165489982523a72144c3a9075e106a088cafd0d4241d4144821f022204a400a8013024232145ee42898d42087c11281110252005400981210032088c3288a9d11323f5c6fd85450e6e0a24305510f94fe15cc53d4fd78d422bf483a841e91332a74350821f044a044409480150026048400c822315fa41d432880511132107a7e6cf6b183d22666fd853f0e6e2c3c144c89907460a226fdcfcd1fc92a7635090751d4512c622b84511689044686786a10222578409486511bf60064258805119ee2f72258c50d0ca244bc2a081db0962413454e876928ed37ee28686511fe245048e447d9a3da039c57e87d89a1751d47eb46a1825252e2307c09d02462c7c74e8d3881cf039c57e8a8501ce194457e860f1f9e171c34b918b12e1039e07386a11f9e183c2e386510d2e462ca8c46a1a41237ec57e8fcf0c02433c073837d0c1e171c32890430f6a382434b809f2316342c5bd8b91165a443c07a84a118de1a84b224d0b889e38c458d8b6316be242c07a8573221e132447e84a11a161552904cfcf01ce183c2e386510d2e285c8c59189889e28226fdcfcf0c02039c30785c70ca21a5c8c584768b7f115c52040e79f9e1804510860f24ae3f3c30085c7219e194482187b515fa1a5c4f68d4914f629fc04f918b00f616042b98a750b7e08946fd80e68b7f58542df460f9f9e18042e390cf0ca2410c88890cb23fa46245108a8714f6292c0d8860f089a29d2307c7b514fe4854a4b90df14ca1d0453994e30f7a183a8c4d0cf15fa3f3c3008d490ca2410c86591110b8e115c5208abb17ba576c8c451fda19e2bf43289043219643a65d184571509432e67c904d208941860ad809c9d472bf42104e9f88aa2b6a74ed2092609321620f842118f711ec49b4883910631cc1758c8491070b941788cd88cd3200c334486b971215e45be452b823a433c3da852b229617fc57e9161046e187c31181a7110617642eb84cb27ce2c540c48c7b0aca08cc3a084611d3a21ac5d44e9d9d3e38ac72f95ad0946398622a8a809cbf29f422a8b869c5729ec22a8b7a90d737c472f879910d6115453d486b8af229f45c48a370fd221aa63dc4cb044a157c63d8e2b1751397e5c0857916e938ae6f8845514fa15e453d4df1970e15e45bd4c7b9d3a3a8c4088ba708aa2a2258ac1a714da281459f8b3b16724a24a9c85791d3d220e08e852b229608dc8b0861f0c3a17fc32f8563044617743e384168a570474a8e8420883b2d144118b4287ab15842b38225183d0476a5c87b50a56047486795f8823b14ac0f0811d170a269c5c041e1950a269c540411d823a0f5472f852b03c204643da964b219e104c5938ab5173628445ba8497162a03c406090ca83c3180408c87b504a646dcb278b0503c2079c0458b97083a586c2598c7b1fee1f443c094648a57397c1ea811d20c237c487483d50a562e1453e8455082a2cea295cdf107aa1ed42958abd151228645d28b7d03f203048f78415168d14ae6f883d50a5627b450a8883082a2812295cdf10b160f5408c87b50a56292c54f8ab925162abc5a685790826125c55484711c5514ae6f8858b07aa04643da852b1656299459080c10af2128c2098497066638ae7d291cf1c5514ae2c58df121d20f5408c87b501e211d42958a8514f615e42518413092e39847d291fd097d14ae23a80f103f2) (q (ReplayFast.packedGroup 6 0x3362117c24f0b12172c2e084ff09fa33ec117484b806222b400482d510952a4645390670e5522b629f8cc6909700c4127830905fa18ac2c385cb0c3a170427e870719fe54943368826845f022460840318b96170427f8e0d00624e744568eb7045e212c0058bf8915b3834018939d0c5e18b42c18e49109622b417393171819212e117800b1c5d00c629f858310963924547880717322e1c0188e2e951f2fd41078c40909714fc2c1884b17022a4442888031a3921464288525100e3432428c80717f1212e7068e8909b2028c4258e2f1c1a14fc05184d91d12212c4038031151d212e6868bf9007a212c35a85250016214411782f700113a267528eb701463a2417a8bf89d6f160c5404ea59c9222b4744c0a305ea38be5ec858d17dd22b62c188ac9c1b38347174e49988a083c5fc4e2f8b82172c27f49f98dfe27e2706c5cb0b82532c27e453f8c56172c30e85c10a7e150427f84fd19f60c225efc2db17bd36f66de8f2d05de36fa6dec2df1b7d2bae6de8aea9bfb1c4c39f4dd19b7a386a6dfce0d05b637d25f2cbe505ca2f7a49ec2ef1e7509de1eb83bb002e09da3b0c76105be0b6c6fe43fd927a0b941fe4d6987f6136a4e0c3eb1d12098a1fec9c11ad10ede3f185dd07fa0eda6dec2e905aa38326dac19f2c09318e63182f1188d337641091db20b5089e7a482ef1c5d00a6391820100523df41134c7f89ce138c7194b479dfe0bd46f04b419daa0b6c7594b3f9d6a0bbc6f34b3b9d660bc47864b35966a0b841788f2e966b3e2c16d8f50962b359c1708d7295db38e416f8f8a954b1b2c0298272945f565c76b8de705b6145c75a498b9316384c17a8f8c93170b8416f8e3e8047008c16f898a940b36fc16d8dbc93170b6c6fc48fb8e46242416347ffa42a0b2a3f3d03725e912c638c86cb0e7d116635f8776858f1c8c82d8aed058d008e0118e12889b113417082db1e91113679682f11f0110768cd8eb685b3354c16d8d4e84c7117c5a0845908be2d0480b82d9145e10742268b0d0962098c49390131a2a337459b426388be2d0420e8b450c7e0b6451784b11316451c59c857504c62cf216ccb4508be2d045368091154a10742588825168e0b647e6445f883a1134258812914da117c59e87b5229614ac8b08b450fce08dc22788fb166d1f9e2588035167604a420e845f167a1e4c59c8579219e2cfc53680c1019a54e458a91cf1ba11e4e2ff8fdb2c9e1c1c8b7445f806a2cec2588a6d018210742268b0d0252152c2b780f508be19d48678b45167e16042d48aa5046e069ca9c8e4924ee374222fc44d161a12c407a8035167629b40608b39097623fc48388f710ba55942509289167e14dc5da817d2b0a4604517823715491076536845f154a113458684b1083a2cf407a9155168200d459d856f0182258442b814306fe2b1222fd15516822d0c5a28823168e31fc22f8c790835117e20e84b1089a2d0c5a28823168e04a4a6d8b0b10a636d48c5441da2aa2d043da841d168d11668ab8aa4889b11645a08a6d01222a942268b4488b329b42588129006a2cec22c87b50ff21d745a390cf154a1a5c9138b45167e07e430f8b390b02178c65b95390ac2131c411812508be2d0a22ccb3d08b200d459d84b114da410c310864f168a2cfc2c085a9154a115c6608b0a8b53192c0fc8c290ffe321222ccb3d006a2cec5368b3908b216a4552957b161516a625891f700fa2b1222ccb39167a29b4258803516760304517807b106e1162226c4b10d4a18fcabe88290ff648543ad93a316862cdc59a8d03089a46c4232839117a6404c59d89270b52262c59e8c65167112c62588aa5140a29b40488b41006a585c6b295c12aba4b9c59d8b3f167a1ecc3c981a72a722ce42b58ea4896329b47eb8b41202e3f747eb8b41064240c44d88c071f962c342588b3d0e82118407b87e7255e58a27eecfd722aa2d027ebcfd7145e433c59f8a6d032e2d127ebd55d1409025e0fc809724513f3619087d50f8648e49f94a29818a28a27b1ca5b0ee13d6e05981da9db700d4ac84bd5aa6218c43ac920f22764ba45ea4ea3871e41026d5d1170059258e4b191289a831a8c6a04d4784f23b6a15fd61d057d073e2f881ce8f8b1f14a0748b58bf222d22cfc5730b3d15662b98558922b17c448a4aa788262a9a69bd2e3157d345e0a595d28f2b094c3ca44b987fe12e2685c47b281a297c21f87f707621a9a3c2c2550f0a1a9a275c5f109d5149e32c8526997b1a347ad4c858ade4b420dcc6a503712fee3e4956097ab3d8c79e4ae5a1a60be2194c31706512b7e37293cc8d4315bc25186a1026e04c465e8fdc8ff3046c3fc412b922204acae648fba522104c24b412b922223ec48588fd0946190c9da812b0975264e365953291c34ee48df91cf097a1a2c4c947f98eba48b23ecd1a128d51a8668c812d106d1426707839104d50c8e36f9056850f188457240e78a6e2e6201ac03515fa0a1c50a80e710460a1c01a8a16850f039c3ec81cd0ca22bf48fe85f306460a1c5438509219e35240c291a522022dac5a295a516b60e8c0d88b2d08f629643bd8c1f242514260e689812c490c8e328828722222aea143c0e7104647f2073c0e715fa0c8c1438ba48647039c5d342878fb2073401a80e715fa0a1c5448a1917aa08e455e81b1192a5892143c0e708ae2a2201ac03524ad) (ReplayFast.packedGroup 6 0x27441538d8c8b572fa42ff8035062a0e4c1c884150b5644ac39f871922c208f453b8bdc8b5710542ff803507260e4417882ef0fee3a7404e86f51a690c565f4839307220c5401a87f7184641f487b8cd70b56105474e83e507ae31043348a17170e030cad68d2e988300d439f871922c230c61438bdc98470e441c987f7006a302461182f505be105474e809d1ae645fc6b34c23872610543fb8e9d013a349a3fbc4150bfe0e4c1c88675208618843118bdd047a320ca83848107b60eac3fb90b50d4d302601a8a8e862b0c541c88bf994a6115c56d4bef87ce1f92498c347126220c460588111742512c50c493186920d1c3cecbef1e8d0c565f483c10faa0e4c1c88c0908ae308c498907d21ee335c1398053082a09146f18d251b920f5c1f28e9d1bbe0c5426c879c92630e441c9845718462fe4ac88bdd173e285c5ad9621012224c45d38abb16f64fc420a8b9913022c0a611c0bf142d30261c88bdd2c42505a5fcc415048a375a5facb1d04c511362268f471d5e0d1c0f78bef9e3e0a846b5485187262b5c4f885750afa21445699445159d2fa61318b1d07212f964ff92c4844f089c17a82f11be92f661208c4a970709146254b098fe6209a54bca9713e12bd61c88827155b48545ee4a8f872656441c84a799706252253bc481252129b600a827293f3487c56b4949813a3a7400048ad8afa15d42bd946116665114a1d48ab9e8615f4a2b4851ab522b5a425c24123a120760d78a188ef73c947ab82a11ae508ce1198ca7238d1c761a683128deb44ac0ac95908daf02b41a4881d1fa21c8235ccbe505d20bbc639453f9a6e149e38f8713157d10f650389f104f6280a1e4c349161e1dc21a1c2870cd907863e185ff07921fcca3f87530e9a10f41e4957508c2558c0f0834304c6115455d8a1703f255748678a41225a2e621e4c1e10e6207841a184110792117e504844f142d0f263e183c883c3078454343c9ab824fd48b041e18792558cb10957521be51fc23087530e9a078221ecd410cda188c641894d0d3a527a0f0c343006a1ed43ea89ed14e6265c53f8a7d14ca292caae80f7144207843ec8d9b14f629b44a6887a87930d0c3e185ff13da5704336862127e610441e4434388be149cab183c9006a0d0c21e85272ac6547c57987b5082222648a885970a7e303449793110e3a523a2cbcd0714f914fe53f873d1502346453d4527825229243da8c070e82098c22f8343006a10f422a8a7f14fa2a044008a7a88bf0d0c01a87b50f86117c293903106422aec6f88a8717222e1c59681f918ed149e22f8343087a1ed420a8abb17322a1c5c88b7b14820614556445f868610f401a95632a3e29045b58b99150e2decaf68b86868704a43da887b208619d457f878d0c423f2c8e194790ea61d341a1823d2ac6097422f83c914822d6c57a8b9888bf2dbc4a643c984c60db622a836c86871d0409486752bb2118482186230c421c1c01a951d082610540f481ef091e098c280907b0d9a4d643c283c908860de43b482ab02522c7c72f845f15762cb41a18a8688bf11544028a7f0ade39b221ec0350f86193c21e8b0710c21a9474343bb80c600b20d7c8091812433c01a8a0d142e1924a4085ff1422452c4f681af0e0e0eec433890b0a4e1404aa684a10bae45d43f289e50f1a10542cb818b08bd149e03b81ef231e27921ddc035141a52040d78793141e1c1c4f68a110b02285c32487e90bfe343c0fc89ef2a3a27941dd877b21fa12843c6905e877727940d98a0708222ea422f41afa90227b45088a17006a282c8dc83bb121606bc8c443bb93da45d445589e5082a117a0d7d0132902458401a8a0d142e28444f68a0b237206bc50786230c42115422f83bb2a3a2c2420889e51406281c48a89f0877727b440489ef023a3ef49948c7b140d06be2f185810c921fa432d850b100215ac158880d0e8e23f463a891b20aa280c25d8a0903f206bc074956f13dd0ac6324960c845f178c2c0864920aa149c485960a83571c7c3b8418f806a209a063d05108b5028e2928a7c806300c41818cad07ae013c139868b17ba18bc3168443087e0d2491240318146160c2c480c7035600c2063c6cf293100c62c1802f209a028c0c7862f0c5a161c2c480311d12031c1dd82f70dad063e7f783048147160c017904d0c5e18b41f183d707ca00c4182822f0012110c0518e490b060b7c2258bef031e2f62117c6cb060a09cc00a862f0c5a0bfc3058349087d028e3178583005e413431682ab0886160c16f8bef17b22fe45f4858d045d00c630e862f0b0600bc826862d0c56151c74482f70012110c01880a310a2201c7248cf1085229da051c583151e33b4051822f885229e2018c583005e41345c38b6b2b5a10a4673402f805e00c436883e5293100be2c18031237e08bc83e80570da253241eb802f05621df412789f9006a1c1c69542b1806241f42c191bf0c5618748a6422f806241f401880570b0646fc11790030ef108be2c191bf0c56187437a83030a8900be17e82e7005d00c670683e31c1a0f942e585c109fe14fc1178d0d006222b40048cdf05aa0c2468e86b5188a010426c824f27ca308c15888a12072129c28e8d108a7f00c429f85cb0b824b0c181850302ae5642117c031115a002429f84d91096333c35c822f2b211ae6618883521da252435c830921aa))) (q (ReplayFast.packedGroup 6 0xad453b8826856b02fc16d853b0eda06bc1c9809f04860e4416c850105690b6e1c883932b2202fa15ac3931d39008e0d78393013e090c05f839100460acc3ad86d72b421db439b86c912c60b642808e9c813f06bc15a82b3216e123404f8635232d0ad61c882b504062f7215ac1af17a109c66a782f11abd096658a82f105b636320d7cc09017d030e5c98a190ade2e2205fc271017e00d41c98391018649ec0d78313140a1da43b08c49245a153c22b8b90835f0ad41c980bf06a2030c1c8845708a2098c01a834d04b20acc1a481af17ba37c41d18c6c86a30d341c98391017e00d4061927b0542115c1a68355174d030e13880bf006a0e4c1c889ed14fa030c1a8834d02323d2c1aa82a115110d561c88e3b102247aa1a8c03506261da4624922d1e9509c605f803507260e44138927b13da030c53e427186960e4462483590ec20d5405f8dbf102200d41c982b504b328645c4886b0ade489c5c940bf87260e44138876d0ed20a84159881d017e09641a3834f07f61d846de8df3087620442128b6c817f02fca0b433f8822098a12cc39104b238ec6fb8e031c6e431c8f542a1867e0e4212cc85107260e4415982a104b2098c207824506a10a866f68df90542349c9d78dd6867f4ffc5ee427187260e445c1831317b20d2c64d8270862b0acc15acaad07210ace1598315067e08dc46b82b4867f107c011833f0d8a1b3c18a82b30bfe45844c987e50c460d5c2ed8452867f008c1c9833f0f3e0274672841e8f3f008c19f86c90eda0c548678393006a1fdc1c8433f80460cfc381841e867f0c5401a839107260accac8831306960d2401186910d160cfc04e92cd0bfa0b346219177009627aa19fc315006a0e441c9959106260d241138347069a0cfc5fc454785ea349a229c691082e36141368e6a862b0e448b482b2856b06ec115835522890ace15a882700460c5436786cb072241f415a82b30726114c12184171dba0f5c2a38bdd246610ea2a3cb4713fe41fc60f8bfd0a8e505c93d845725462e62229c023062a1b143678391056a0e4c30384150fca3b7465d884a862b0ad4011839307220c54229873717b1114e18a82b507260e445ec82b5104e0e441c98023056a0c545f4845306961da420a8ce525d2159c53c4453904e312420a8ce50486279a226d35b04b224c218ac31500460e441c987372b210c5615a80230d221a2c3448315089a2534413444d80460c543608263082e0ad4159839126b6096422684530e3b491c5d34315856a0e4c1c8952f056a008c1a683150d861dba18ad5870da50c3e01a856f17090ad6159802307260e4415a86cb13263b6c1a68697252227ca15ac0350566008c1c983911db60c3c08c82b50eda1c0c18a430f8d2e4a445ee42b580460e441c98edb056a1b248678035061e252420f430fa29608f420a8bf4856b1c743b742b387260c3c20f964d00460c3c20f84170f52124c211835706aa0d241c9839104861e7c56195a1143e3c6472d8f1b1dba0f5c15a8e8505663bda561c34900460e4c1c886cb0e6e33945a089e793d2258ca1d935b28c2279c03f82d8861f31cc5618391061e209a561c34900462b0c3b686c506252b0e5f483571586008c365876e958710541a4802307260e4418986c70d921cdc9fb882712934ccc0f787f78a0225244d945ab94a62b545678adb15a2225489944c590462b6219fcc0b0fee20443bd8805174d09c663c916884af094c1628482804713141a482530046099c413839104e241f4262834904a6099c13b85ab04ae008c1c980352a3a046418a4271898a0d24129826704ee16ac12b802307260e442a1833f2a3a18043368119062a09c45ee83d720fd0c5618a86f8898b008c2628af4951f171c2eb84ff1f7513161c882770b560c4c13883d7049e095ca8e86010cda187c310828713e61d6c26249f389262f924a4c4571b891c5e31892ef158516ae0118a8f006a2bd20c7c05107260e4436b818f26b91316a92835395de2062099c13309c6153c14c89f284ef0e4412b8277061e0cfa1a8cb3f0536376213bc277067f008c57a42778ed2095c0118393072200d4a8e873f206e1a5c38c871717ba4854948828706aa09dc2b28c49062b524c7a5845716b62e9c5c38b91157606dc2d9430f806a180437a42578046107a0eacedb104d008e1c9839117d20cfc18a85ab03aa31cc26280230eda1c1c04e8c4480470e4417882db04ae008c3b4835313a20a6c7af402387220bbc16d839300460d44007830f0ace553474e89491b1e34fc2a78c76861f0e4c04e8067061d008e620802314ee1dba011c25700460a6c70044c584ae0e4c1c88253069a0d2c1a384c50eda1c646be8c231d3a02744a48d3d1816153c63b94470e7d31de4558a0e9847180c61144c5868e0d241a6839105e2095c1c9876f0cf21c1c3ef8e9d013a36dc33490d9197d07562d58be91596214456d839313e22b5c1c881d5082a28920eac63f0bda06cc8a384dd098a24a44958acf00ee23dc37d8dad0c061c1c44581d515a605f49258ad108f21404aa68ad50942175c89a937298e710545f44c4585e20b6c12b96371b1a4e1414c8f5e988331047ae82991b153106153829b1aed036e06d8f690532368206dc2a701b5308e3f292bf129929de4b1853b2c011fde17887f7068e328c153829b1b011fde17882db04ae) (q (ReplayFast.packedGroup 6 0x9de3f7909c835f207450b8277054227bc3da8a0f13da00d4506921521be280c58f8a07035e11bc4649043110243ac5054c419856442a1aac75b06a9302e03192cd0241302605480df24ee013c1b28abe85a7013c1694bfd86a20c0a5f4ca1106052f96a8e809c97b30f5c7a24bd1a0020bf2241c6c10f090b3624182cc9777012426d868904e5116622c873e968f293c47487750ef22a8467d8160963b00d4258430f861e2e3a2dbc035163a098c5ee80f90b6e45a44138b15129a1e8c3ab8fd885670acc17282e91bed2c5612083a69617276c22b899693f70c2c58549e582ae4b0c83e850083ab2794ac88035075e54bc5a381d51ce62f721d7c9e52b2200d44fd80ad21a203744e08051162a2eec011954117a22f0412283af2a6d2f461208bc09777279479583510ee92e0e6548b2c95330ec454c4b4793ca0d4407d8778967f366c5a749f3973e285c2be8b7a93cb0d4447440fba00227cc3b5870701f60d440a681592b421f74883914b2b421c8c2b2946119962cfc5c88b9f203615c44f28fb2967f115ca0b4b1587f210b41df869b059927ce3ba9001157e02b437e87030fba149c3ca8f271a822fd2233c3131fd2293c12786c506a203ec37e8d4d08220f5c57a849113e64b14ae0846695eb277421d8203092d2bb60d8901895d7440c55c4ac381ee3f1a01ec03d0a4a4f4435a870f27b5258e0238962955b24c40498a611a351136728844d1c9d29e673b881894ef2e545c5856d1701287e011925a8fc307cc3f08420943335e463846e58dca4df2509cc99127232721ddc04501520eea508c15706a128167e1895a93d708fc0e082448a0f1c7c283436d8122505a185c36d06162a1a4f3c5c723b127961788f52934b2aec5d38b99165a2a1c9388a40933f4a448b04993ab6a069a0d5c1ab149d0ebe55087748723009439182c71efa081431b425b8bea193c4af913f25320ec41d7929304b64a5c8708390931b233c35342e195da0bd41708e1092cf0d7c9a949638bf2259a49ec00f235524c6b0e8778911f27fc233d32f0122481c5d0846716cd1d8e15182971af510f621e8f468e3755d45b78679127a24c43a98fcb0e361d8c4a688d48ec71f0c33c923d2aea258c29f876b2c3a078443d87e50c0e02741228e9d17761d8c4478d5892c7093c133883f11a925260488a86927b3f2c3f786792aea24c45b789338ea6383a498d57517b9235e3d48266915b22b46cf8fa509ca3ea2456c8ad1b3a139c7d348ad89c6267a428cc1f1fc9212e34590f68f930bac1708e908f3f1f243cf47f79d2a0b5474c479f8f3e3e8a3e4c2eb05aa3e3a3cfc2e11efd1e767bc82df1c3d1d861f586a48dc31b8417482df1d991b86ac98ddc8daf1b5c77482e91bd11b5e17a8d2887bb0f74a0a4615a37e450c826455395d63742256cb0f087214d2235c6350c5218bc31184372175114e9ba82f11349113618c8e4c887b3da414b8f9285c7361c1718d2e883b172c2c38ff4881b1d042a943979442024451e42c993f24d7c04882c887030e040fd9360870340ac52542c994e609ec532425fa49e27c2073cb9f0bda2a1c3208ba7157606c40fc80e7165a300c23a955b01e2209c5bd894b04be0b242ba8b99170e2e442568ce881cf2e9c55d81b1150e07e4073802321fe11cc5ad839720ba249c499901310ba47d48ae8b9101d23c8c3ae8b7b20820e0456d43978af615f42ba8b8716f651145c840e7950e48a443e867d01ce2e7c456894a81cf2a1c0fc8397150e030410880e6872f00d45c3418f8ade063a1c9ca2d146611ac52143919f060c4a1acc0231ec505c600f858902e24e421abc1c908190d56011877486a3008c1cb434b8182192c65b8d1f094618521a4d15322e90c561278253157d0b6e1f594ed077d036e06d879c85a343ec8458aa8856b34b417582e51ea10ace49e8e1e84e320744f682a10482117c3f993df142a51fcb109531162e10f40918b1f1c9906be40e81e1142a1ef40db864f142209c40d78a0a854320741508a11142627b40f08a15142e09dc65989e51c62244c41e90df15f2281a150d0cf142509de22f89ec84e327b40fc86210f7a084c1f6898d13e243c4501921500461d6c9f987770eea115c3e4873519fd06be0f08a15142e1e443288a0d233e1ed4507418f8c9603048c0896102fa23d48cc416b8ef2526c3ba402382d603ec01186cb04ee0e4439f8719031d05ae07d80230d9609dc28b83911fde41f40c78bdd069237ec1d193b681f705ac07d9215056503ee07d840f17d103ee0d7834706960d241a6839100460e4c138816b058a428c11e80fa82d72f741c840fba0fa093c3b7899319f63fa470b83a301f6482c1c1840c81f748cc74e816b1ac235446af8d3901f63492138c1af06920d341598679083d06be0d7875b0566063e0c78390835f0e4415082b3031f2c745ee8c7b04c504ce027913880470e4405f8393062a4e8c0ea8c730045027e83580750dc25382011c1af07260e4404f824300464e8c15a95a1069a04cc04e876f0e0e209a099c0bf035e0e4c04f839104860ad4ad0834706960d34138876f167604cc0c787071d3904ce20e82f11e323b1c78481331cb50ad61c980bf0722564405f8023056a0b441a587690eda4e8c0d7839307225104413844d067d0b4605682d107210ad63b68023274606bc1c980bf0722) (ReplayFast.packedGroup 6 0x97c4fc8a9314a62b5c82e89272026485c560864103f20ff40e6823f09b21f5401187071e160e2c77243fd836215d493491f484bf294c1fe8adb10462b642ff8447006a097c56889f1098a073432d84d50cda433c11e862115aa16040c284d70f262b4c285856f0c32115c47e8c75159a33049a58ac089af27c456784d70695186632688f512163912306c1850695135e01a8a96898b2b6c5298447006a1314567825f144a0ff426b8a9303f200d4568882315b2433c56a91ef082a2b1226bca2507fa08dc26a44c587fa2b6c2628a5315b600d45688a25088e27c48a58793046e2b4caeb8a92888f00d456d83fd15a2135452984d715aa2b6c1fe87e91012196c11c823b088e2a4c512809708aa118430d8aa3158a16ae1d1907e89af193c22344d59046452c56c444787fa2b6c8b084c487fb294c1fe8acf006a2b4456e81e115b21ed45698adb088e097c87c90cf15a9111e5298add07fa2b3c01a8ad10f6a2b4c2b581e12aba28948678ad50b560614b0e8bc287fb00d452983fd15b910b692e8c7c87fb2b4432581e115b22b6c8d687b515fe2b4c56a88950a161794216880507f910b657f8ad50b021ed456986592aba4b9c5128a93283607e442787fb0c310ff6568850b04be27c4aeb856f1526494411b818514490fd62cc845a87a33bb46a18e7a8617188c10190ba83270c2c4748035032645a420a83b7847e0e9a185c8e90e6e094c3f791731f410a2e5648f7b09ce0ff20f1c14b158d06e626a828b0ddd0456011842d022a23540c9cbf51c1104560f186fd0e061c1c21680230d4a045447495430ece1c640c98d7d0d4e06e432f85ff17ea04648b0895f0c421f7c8e983b70bb2135c843801f00de3ee41bb41b9885a008c08a95430372078c383826314fa29ec54185770566257c18541b984c6114422a844712be2daa08ac1e30dfa1c1c216802304c61a9405e81b907a2114422a8447173e2dec5c38b6b012215dc4af8abb0bd232340fc81151c1e195c5cc87a1079e0f4c7aa43d18e0e098c7158e5f0e0e226c86783f504c62f140c584a31d160f443ef8ea087eb27d44c98fb483732fd453e83f503c61c1c53d802b14a606e403e881d2aba505a0dcc1e314fa0fd43838a7b14a6008c015860d0ece0c043d881b925e2324461c8c931d4627ea3d8cc25000220742bb955d1505183621680230c190fd60f1842d004600ac5fa83f50c1b183455f470b8fbe19a21fac70714f6294c510807f00461d9c1fa8c25000220742bb856b24462a0a1fac1b9008a590a0f1cbf5085a008c13186a50bf6340439c8e0913f6257caa1893d03c617fc3f283f5082e56d448f870b050e410c7fc8e23192207a44da87b087eb11ec4cf41e38056505c131842d004627ec4af9543017a11545cf80911576078c52081830bda439c4a8931e83c717ec1318455173e024455d802b174e382472f842d08262d6c38e81b707ea29545d48e2b0126078a49ece9f14a50626867818891ab2afc5fa860c885b10b401188d50ef10e561fd8395052523562168bf50046183464648bf80fa19a2306c95f13f517ee01187788b4f322464687e4885b2fd439c960f17ea098c704842d1cbe27ec211866705ce0c2401183170faa41ec9b7927900a64cf42d38455105a2e64ad68985031641246e78e9712b23a4a2d3c26324f238ac5298a871502169c0d7955d144201fc89145a7984a397a216cbf50056098c83d936f0092505c4fd8455173e49e4704802b28764dbc029801720f60b9c1319461022a2bdc2fc85a717920a1cb1d929087c303ec47441e3804600ac49e954c83730c0481f83728057235460389b107c218343e186a503c61f946b7876707f2105c0dc842d157e00ac64641e3967e105c352860d17ea098c0f089b1206227ecab183e111aa3a1c45f8a3b17c62cfc33185fb0fbe0c843e18b1103c607bc609896d15962a4c0db9473261e2b449aa8ad29827301c4d8860d0f86198c946907b0d9e004c93c949904921772588c26303c21a944d8903113f6558c1f088d51d0e22fc51d8c070e9a1d4c5888f4125fa059a588c6a50c1a2fd413181e1136240c44fd956307c2235474388bf14762f8c33185fb08c22c440f5908d21622b2c56b8a9324f206dc9878f331eda294a51dc241147522fe2169485117e2afa1f0c6a50c1a1f0c0f082631a9a008c3f289b11d0e2cfc4fd956317ea58741208123163e28ec1f094851c8e0f3c7254b3fa1be27ea51dc123163e394c1e283c31c8e3e0c725460d8c06181c2fc85df0f86078413189fb21be558c3f996212a6218323ccca392aee28ea306cc130c1a2dd45bd8b3f1469183665487f30f322e2c593860d15691e6622a8a210f32366ca3d857116a532a65208b9f17322e446d78b5a83571cd40d54ca3a8fe31ee43d87530e9a25325efc7f30f863b647e549b58b0e1a544da896c951b2f7c5464c778f9e3372639c159267131c68b48bbf17b9141e64e84850a0e39ca28fc51f041e4412636c0910a4131265cf8a4112962aea622c1bb0411310e602916297af145c5eb47f79afa35023e4c7c90fed2f7e17a8ce2951b3e741748e389097212c5464a0f96ee024453d4a0d847e27a2503c0911719280e101848108811d860ac95a08013002416f8bde84ab09543b04947928e116a4f7ce2717791e9e3ab8a9526f21e9a256c46b0959)))) (q (q (ReplayFast.packedGroup 6 0x20cc2a6915c88e7285434b963926860c3a150c519046630f415096390ade3f545c74233a1d21d04542875d171e08cc01a8bcf241a2e745758a1484672a143ae8b8f12be1d0490a8ba5170a08cc24f8ab908e615b42b58b9d01a62e8c3f483f316b211ec948904288e72a1424f8ab903f2142c3258023242a2e9432d84c5201e2d643df84731746334c3f4897a898b2a145a184551745127e61e920c84672a145c2875d171e1d5c011895f0e82275c50a80c10ade45ac55c82030902280c89f87f514be383c55f8a4f181220fc1194397a19e1ed401a839703c20444069861b035e131424f8b8f16fe2e2c5c893c312223ffc7e981d2893f06bc01a9201093e2e0412f91f6893f06bc01a81e1093e2e142ac8b510cf3437c68344c58f6a00d40f084c48c371ed401a839703c20444069955d06fa160430d8ab915622acc5a68a230cb2132433c917503f6242c43891dc8c37557401a81e103f2186c33c8b85146e48645c34679aaba078432b8185147e290410790f88caf128c2b585e31fbe2f0c062961c8c371ed401a8b7f160228e2262cab915624a2c5598ab521f22aea24fc0c112c2128c47a93b4872f0444069803514fa433c54086430f6a29fc2b584c903c22a141cb8a8729863dc439493970de25874a2443978c8629fc52589ed25ae1a8480e81d282230e5c08887b5006a078406984c517462e1c5c885ef0cb213248678b992b5a127c3a095dd16b61ef430d8a41046e31e4627955d23d249dcb0482a08c3716040d9910d22e913160cc844f072f04443da803503c2034c5438a8514fa29fc1cb8a73098a193cb0b86710542288403d8cd510ce23f425d80e919361cf2262ca850f7a4b4c5408a69233e242c0d988fd14421cec25d439782221ed453f803514fa07845428a8701a64494aee90cf0e8253346a441118c360244a19861b03ae18fc088920703a6034c2238397036613741508a1b071a131230dc19908461482088c1110331176e5ff9590822304442118521034b0244a194199833206941508b6b23aa075a0d2c19901a62dac0d28cb303ad13165038a7e83af25245cf41a58252327c0d290df0f6a32640748a4116b631bc5c841a5aac62e8a0ccc0d3033206940eb8a0916ce07845b48a75098a28cc03d8a7503c200d43da8b6116c6030441b9624898b034c11b80350f6a2d845b18537018243e45b241d7834a06640eb84c52315167e01a8b84898b1f3c659848583c2107a0ebc48503ae3f4461f82a1165203a406987410eb22e34ac0846d920e074c42e859e84bf01f40e941d79ce648bc4af41a5834a558c64c952123aa3284242940d177e48bc283814b0e7205ac47441a58332034c5b38d6516c6196453a81e116d208e4b0b955d196a35249478a33169606140d987bd03ad06660488a750122199cab194328223104401540d381a6282c12f81112aba28d2088c0d31416097c0888aaf0472066429b8b748333097c0698a0b02222abc11c8199229606920ccca7b0b0213145b8825f01a6282c0888aaf1aca2dcc285865916f607845bc8e31121631d48ea8b5e822313145b88b7b03320c5c53d821308da2dd426a81110bb6062e32e92290316025a26ac1850bce1974326914908de21f404b86fb0ffa164a262c03504bd062e43e87fd116d034e0c58b7d01a613540c5846d16ea2df40cc8415146a179c2088b4f1836074a236d0cf04bd062e0c58aaf04be29ec2368a351966523a236ca7b08da2dd412f81e116f2062c5578b7b1c62244c715948f107a2ce44828af9169d11b612f80350f6a062c5578a7b0b06193c804948e8317097c53d818b16ea131426a85a316f211b45be80350f6a2dc40c78b728bb72d3c86f938289ab38ac59c44c583162dd412f8213025233120c5c19901e229ec0c58a350bce45740c29254831729ec0fc819904be13145bc81e116fa556c43e867d006a2dc4848818b235113162368b7d04be29ec5bd80350f6a2dc4aeb8b7288db208c5bd419996422dec53d819916fa48542278b5e833311b45578a7b098a2dec4118b79291e045412f8035146a29ec4e18481040610445a7949d16ea4a7458381a10332176c73544c588da2abc5bd825f189e2df4411838b16f111b626a8a0b16f6097c2628b7903c22df43f485ff14f6197408a955d1f9e28d48678b7116ea025c239846d169e2d7c22b900e89ab097c2628b79042604a45248114898b2dec6d28a7b242a523a12fc25f16f22ddc4148b7a84bf29ec12f8b4f141e2abc5bb84c51642452443f8dad0c3628d42f68cfd16722deca30811108ae135230dc44728c1097e12f94608c1f39f460244d596422ddc5078aaf21be2d3c237882916f2111c9a684d509af08fc30744d58f861fcc8e190df169e283c5578b7714f6270c223934d0e9a1d4cb0e8a351a821a9c5ef894b129e3edc06c8a76898b2ddc08892152899097e86f811083a7097c0e98a2526b651f4223c41500550e2e20a811483a7097ca3e825f03a64d6c3ac947f2625074e529825f13f22a4c0fc8ad70c822b4c1fe89f103a615c49878acf07162fe4b0e438b913e2fe470441d384be2b5c4fc8a9314a619040fc8ad307fa27c40e6823f0362252c82e8461124e24ac8098dad242e457456080e907162b3c01181d315a258443a08679204d074e99885ed0c82425cadf81d309422b540be96228717) (q (ReplayFast.packedGroup 6 0x1b0c25780d30ef2008c0ab82cb04b22cd427389d0896f41f429d805106a20f2a25ac6fd0ee500be29d84b5005e220c1a884b5096e00be2c1802f209912de29d888302b2318a25ac53b0a6614e48478637063642642e98c73063642642e980230cca048c58f8c1d05e2300224fc6f1287a074a23dc52f13a50afe04980d285431c9c462428b86a20bda12ac28b042b140406941438d22093c35187af04a904fe2f4863d1795046e09f8a15150a085408d955d0541046e10a811b17462a145ce8825093e2e9208dc1d30b3e28fc5d18143171e04fc50a811b16562a1415f8239157207e490b887d2c960c3e37d8a570ffa506a15fc143171e2a1429b8b97235a034c2b595e4842b2e8c09f8a1516b20c3c15f847b157208e492b8b85042a0c3c5d18b59057e04fc50a847b25ce2ae223dcba316b20afc51f8143171e046c5958a8501ee11bc23d8b8509aa1f645cb8aff01a511ee5ac8ba3006a0afe51f8143171e04fc50a811b16562a145ce920d047e17b455c95d108aa15b45a18b8508ae0afc866430f96b22e8c0a18b8f027e285408d8b2b150a275c187823b046a2e7455c80f7229221f48e586fb170a37bc06984b5172e115c401889119f10c3e5ac8ba302862e3c09f8a1502362cac54289d7061e2e749068ab901ee45248e58b8508f62e5c25a8def01a511ee2c5845721990c3e5ac8ba3027e28544718b85235a08560a18b8f02362cac069839722b22e920a1c13f142a0c3c0a18a85042a2ae40fc865d2aba28fc23d8b85096e21f428d87fb174512de542811b165645249148d1516b211d45b490df174911ee328850d24ae3f3c2e2856301d2052c8ae854123fe21f2187c143061e085455c811b16562a145ce85e12ba22d64150c49f104d050e10a8ab90542050c06942a1972e0c3c10a8ab9027e285408d8b2b150a0a8451f902d173a17a4ae88b5908f6127e86f897088f704fc50a82a1147e40b461342a1861e085455c811b16562a141508ba508ea252c8678b9c854317c418782151572046c5958a85219e2e7432088db05410c3e1878215157204fc50a811b16562a14aae90cf147e2e5c0c285e70c8e1ed45d28475006a48a44d48b8510fa1bec28f430f861e034c5428b9d0aee2e144b88285104d0c3e10a81431571085609f8a151aca48320a1c143173a433c08d8b2b02862e743da8ba508ea2e8c3f48035170a197409f8a15150a2e5c04b955d147d050e542813f142a275c5f08ba308ae5874632413f827e2e7424f81430af615f45c2821501a5050e08d8b2b027e483455c8a8503f22e74320814301a617a42988c032ba20c3a0a1c49f027e2e740a18b85042b50b45f04143950a04fc9068ab903f22e74320811b165603c410a80c108f6050a24fc11b165604fc9068ab901e204a41208b9d171e048c2ba8e5685435744150430f974a0a865b490df16b104fe0a3812902362cac54289d7006a2e1406082a1157208f40fc80f10c022e8c2278b69061e15bcb1c8b8f0a261ed408e81d3174a0dfcaad888110b604fc22a80771686222c20787050dfe33fc1d58af4861f0a845428ab91746046c59580f103f200d45c280c1061e1ed45d28475202a11ee1bf81d2861f04a408d8b8f024630542d442a1950a00d45c280c1028e046c5958237147e127c1508b8f01ea142c187811115fe2e5c5d1844f0c322da447e94d919390c3e08d8b2b05422e3c07a849f061e2d6401a8b85174a27dc23887bf24c2240c4bf88b117450a860a38237147e0a84187814708f62a1224fc30f028e2a1401a8b85025215bcb1c8b8f08f71ed42fe9043244e3f6c30e822504462bec372907f12e10c3e0a38237147e275c0e38233054217f4821861d08f60c3c26585131fb62bec08b87cb0fa233fc9d291b7160a1de425b8d7088f70a848678b97208618745d185fd150a00d45c280c10252275c23d84cb1fb62beca7387d1274a201471c447b950a030408d8b2b171e27dc07a850b24c20e0e47e861885432a1401a8b850252034cb1c860d2c95097607a908524b1096e101847d124508ce08890430c4209720a3ca850a6e2e5c92b91ad170a034c060915a82372a144b8924302362a1401a8b850c96051c55c87f9171e30f450a82332086034c3508b970bea0304240911d147e17c403d88650942254c5d18457215e096a119c147157218848748cc0828f2a1401a8b85242a2e941098147142a433c34b8ba3172e187caeb8581171e1d7408e8f650ac24a4406984c708f6178c0928b58828f2a140fc8035170a48545d2955d219e28fc9868b97028e2e3c0c2865701a6410c5d187e9031611541f98461168616ac5ac411b950a48545d282330542490c0118035170a046c40e849f15723b947cf823b147e051e32d88111016433c04b8b9682372a149218035170a008c1199215174a04a4060811b245a2e3c2398ab909020dd44af95911c4a204470d411b950a490c01a8b850182008c1508233242a2e94074811b157207e480a88111f3d046e0748a85248600d45c28023054248545d28481223a046c51f8b8f028e142c47e855710223e420a3c0c110ae23d40a390c3257a559406980e900ee12842fe838322ed11ce4b0939885434854413859f150a48545d28ba30fd208cc32d851905422ae40fc90cf172e1604239955d261a28fc5c781b1012e146c2f3880f10fa) (ReplayFast.packedGroup 6 0x12d414a85c10ce608b43aa87b50cbe0eb425b93451da610cc21a855d02c2047423e95b8896f1ed401a954320b2158c3188633096e100424844b78836428c6b28c40896b094412783ac852b1d5438984b6845b1ddc3aa8713006a02dc8db90cf2772034c456822d052a19b48b085c50c0212d4a0684b79c1e1a9c53586cb04a912d623580b7236e034c01a90cf0f6a0cec96c8d6506fa0e4c49d848b895e341a14ac22d0eee1d5414a8b6f07232f7470742958c46188411687770eaa11ac64192911c1e372c9a28b1d072108b601a80b7236e433c9dc80d3115a1ddc389846b0f6a1a34245822d06764a4483f9345023a0d5c1d8816112720eb2116c6230c42161c86780d30f6a00d432f951d1aca06bc14a906d044608b433585dd0f821f2c372843f0969088e2e4822322550a56311861f0529122e01a80b7236e433c9dc80d3115a1ddc389846b0ce619b42e285c90c02122c25b92870ac512de6b281af0d461a343da8035016a087c66484b5a5b2341c23b8c0d095f15e4306448b8cda18042e291610ce6161c351868d006a02dc8db90cf2772034c45687770eaa11ac3da865f0d2e0cec52f848b0c66158c0a584af153210ea257c68d0e260d5cace83ac89171574220934502c111ae011922a883b125419d88ac8837110c22083b1092d0ede9c6801704ea0f5c1d290bd083d0eb64b681d2859b04649a240dd81ba0eb41d9841a81bb1ecc1f3878502f502de06e80b7008a00d439c8edb02aa44ac07285c517d5037601a82cd076e1ce4867921b01ba02721dbc3b7006a37f4166841c876f0b341db841d86a21dda1dbc6c70d960e421d0c71905963d6c00a8025190d0b3616686cb0d8e1ce41c8922d02a21dda1c8c7692a8638845718a6b0fae29c408d4357806a1cfc17342cda19e00d46b2955d261a01dc3da82cd029e056c9168b4901f21c4c39f82c71a0217fc3f2894d04c626941ab91231cc10d5e22a8a20861711d43c342cd9aca557498690cf0f6a452c163c11b1a922e0c10282c7174e2a2452181b121b90b1e4118475150e1e1c5204205957a208c55d40b7816e080e0a481552256370433940b7816e03760f79332816f433c01a921b2ad9015686780350ef21dbc02a86d3243602dc1898157192102de04f8be50239027e011961d2aba537c4de4055a19e00d48b2804b235a4c047ed404d8d121a2c3b290cf006a01343698051097e132c2fe8fdb25e24192026c6890d161d9402a90cf006a1a44378876b0e061c1455f811b01a602b42f7809f138205f40268fb52aba3594963841f1a920a441ab8461015702ac05b86430c8e29f205bc59320de242c3dd9013157a2a249148a428157352440194c3139a5244520409f815a433c01a80ab013e3dacaae9264815700d40268fb52aba387204fcf6b2aba2eb408e4055806a1a3434485c70bae44ac336861f0ac6345c0a589c125520ffc36987030fa5002601a80090c4618bc31486351616037404f853b0d921ccc83e9543016e0c2c23590bb040e081458a83b7177a1e5c02a85b71381027e06e82c7006a027c4749099104e23a420a89eb0dad027e06e8009006a41f404f8775157e02ac793820305e1027e00484b703a6037483e8abf16160b3455086230c6a01446848abf01563c9c1d08205180a2ef44b683e1013d0b363ba80dda0fa0e4402882cd058e002401a80dd02b256849e4876f01f6209a06ec0ab01b90e4616691cd00110b3601182c7001200d429d873320fa18a431786350c46081c2458826858f0b34163824f04a610741c88312883b0b1c16680090c6a00d43b491c32b950b1e16680090c6a0b1c364873315de58ca163c009058e47321c8c76106a10b1e166835102b241f4ad08051059a008c00486350c5218bc31193c909ea0b1c47d8c7715ca055c602881b21e650fa166c009072241f420e8abf14c618d4314862f0c46081c166875b28d110761c8907d001214ec3648733059a550a1c8c3150a7603e2178c23f17810b3631a86290c5e188c10380b70eb60b320c9c81504cd00be8b4922f17b9002683e802f006a064c178802300120e443b48fab0a46218c413439186a20c4c41394f128fa41cc5ee811b286614a422b8abb2b662d6a004c02f20fa064c00482f197ce23a435c85228013064c83e802f006a008c00482530e46074c5fa83910df2151432982f1083a2ecc3b78ccd055a1c7c00a84b5095e105406994df09ce151c3bd44b597ba10546be84c509861f94651878d22d2505c57b8b032116144220ec03504a641f46a691692632312a178c0230e461514329835120fa0bbc178841d0e0627243838d3509860a644aa8e06883b2ecc3b7829b055a381a1c8d07d03262fd418d800904a6008c36487330eda1da42918d7d083a10448794009805e0024189852306362fd20c9d07d005e00d40c9839117ba1fcc245d16917ea10545064391806a12d20c9c02f213e064c1a8876900461db4364862d0c4e1884834803504a6076c80688fb072225d400e801514be1fd44138d7d098a42d428d848b2ae22fd2245c4c5216a29743db90570916024c2088caf0395146e5f7859d0f6d131630186da832700bc83e9543006a064c25acb0917b900be01a85390a7600bc25b8c5d20fa131428d8abf0e423cd47be8b090eae12d228dc02302b23df4ad044c5a0fa14e429d8c5d0d16))) (q (ReplayFast.packedGroup 6 0x1dac2eb80e3199a4f5c00a86cf251a352405a8ba715762cb454381bd148102d6334845700fe2882058d61d015e020c06980a9006a028c32791bf00b208b40af876b2736038a057c0a30c3e02c42b184d3015d02c603180af8092020c04d955d0131020e05480350146193c8df861f00b2132c2fe916d275a475c27e806300921daca65912b149e020c9908e270d1d02a601a80a30c9e46fc30f80a922da4bc49d640a98146187c01a804f01524884089810d01bd02a605480af029605348a5805902d502be05480a3006a331c30f85630b8a02bc37a961c815f028c30f85650ac617642e2874f1aca4bbc31186210c3a093c02c87b50cbe1de436286a7083627ec055c24f0d8a02bc35340a9806a331c027959101be0c0c05480aa815f32f450040ab8146187c2b185d70bb217142b2874f25de188430e824f00b21de436286a7015632f42d340ab8d8a197c50040a3806a028c08380ab009e4a9a055c0ab00b21dbc08380a300b21ed401a875d0e9e1a5c08b80af149e00c433990432a3a088c20290610162087c446938b0f0502be01a80a3016a1d543a78107015e197c99081010a55041e05780ab00b224c2080c24f107e02046028ce0815f028c01a8107020202bc02780e4815f041c05180ab00b202bc0a8815320fa46dc33780d30b8a038c8bc81de820f016405580a3006a04cc1a880ae81c70b844c584e109ce0b8c6d440af8ee62a8452740a3815601643bc80a322c202bcb0e86972a2e2a72057c351015e1ed4051802301c6410c06980310156458402c865f1aca041c00a811b03a61bcc4c58ccd0e461592083c24f04e609bc3458207265218cc30740af81c600c401a865f009e02bc18140e38c62041a051c0ab0f6a00d40df80232086034c82780a306063b6c6b281570839028e5ee8035037e410c82780ab22c20164b0e81af267a034c0e9807d02361bcc3368601013a369c6d98d3301c6028a0dfc0ab00b21de2055c0ab20861b148b08b490e11041e8af85628157410c8b0949b0ce606fc08390430156458408e852b022e089413086310e46436c0408a6f0621098636292ef0e1106fe0df81072086458402c8a4f219e19cc336860120c256c410fc1af01a6016401a81d31d3a52fc3348b86837f01649618774820f01643ba80b782a619ca055c059004650c202cc0b70ece48b4055810d045a01641128697016e1d9c30f822d245a016411280ab021a08f497792270d7e1c2420a82948157041c02c80b70ece08b491682250f6a125c91386bf0cbe02acaae8601037e1a5c30e8a00815702dc3b3822d00b21ed49168225020e02ac8678263023626944118c188157041c02c80b70ece08b491682250f6a125c24a8461244e00d486786bf0de20e8c10f91790ac2187c31886330cda110c2ef860106ae56c44e0817d023602ac6a4421f816e1d9c08392270d7e197c2e285d90b962802083c059016e1d9c116922d044a1ed424b849522c2187c31086231906041c1309328820f1bf45fa87df12e6383a02cc33b13f60cec3528289020e087c05b87670c3e158426992ef0c4600d491390cf277248b435f871525221cfc1668357016601641da433b816e1afc083861f25de1d9c913870907420cec10f85610bae08b43108035245a1db43da84110fbe0e4c0d78d65029627fc07c826101f2550c2a983d720f10e4e069889907250e86083861f281a0984948439397ba2dbc707878b001a15e42cb433b820e02dc3b3861f25de489c35f833b082a1c2219dc1070c42188caae821f05122eb408e844113f50a5697780b70ece489c91686bf0eda1c245fa8115209652ea144c1070c3e4bbc05b8767244e48b486786bf0eda1c241448bf51326033482581152a3a52ea144c0b70eda00d43b3922d045a345c07c861f04c20f8caa14261816e1d9c2b085d725de48b435f81190e32253438c94d50742233c130421f816e1d9c916803525e208b40a7861f0ac2134c913876d01320274024951d023a550a083c0b70ece08b4916866d020e053ca7541078cda171408387f928121a5a083c0b70ece19b42e285610c6618c48bc860122c200d491390cf277248b435f8107281a110421f934506ae0a2410f80b70d7e19b42e2917906ae458430090cf05124d143b38035244e4ee49168d651fc214ac1ec8058843f1a5c6dc805907b20332083c0b70ece19b42e285610a2a18cc31885c122c208b491686bf0eda1ed432f9303043e3594083814b067603e4aa1855313f602041db802c843f02dc33687670c02458491390cf0f6a06bc0698035284a038e1be8d07095e11da05bc7b5006a02dc8db80d3219e4ee423580e306f21da491692f9045a054c20281af115a0a5433691610d2e1714300821f0ac218c422092d906fa122c1c94295a19e4a4419d92d92a3a341c6068d1308ed08b689586730b8a58b2071c0b70eee08b4071861f052a0eb497d840112850a5607186230c4202dc23584b5045a1ddc3aa8713006a433c3da86cb06ae58ac353873f052a125424889fb1aca45f404083e9035e3f8409742958f6a106c4ee951d1aca06bc097822522962a62071c0b708d612d41168777236e00d486793b90f6a19cc33685c5052a10d40718495092e25cc1f287e081c710d4339822d016e00d46b28225035e038c0974435816e00d48db90cf27721ddc33685c508d6) (q (ReplayFast.packedGroup 6 0x1dc129800d00b21b9c40d8461083e10841fc907319b624cc5e6878d023635241c085e522a2020ca0d8a7f14962b0c53240839216244c809883d223607440c28a4a80ab0154041934502ae1dd2041c0550106452c8d69333013e1dd43b7961d29be4484165409fa66646b404f94df03b5027e38c93332296003417d816300c602cca6a81272b1a107a041c05504a6197c0ad823b0472020c8b085ff112616f430e86210eea1ddc38c8d010dfa02bcaa78e0f29be55443ef878b059e005c1d881ca8107015402cc2390476056c03b8253219e1dd43bb87190d7e0b1c8d78267059e537c0c691f080ab00d402a805902b6020c0f0811b219e027c5a38767163a1f9c71087d715c5027e04181e100b208e411d815b00aa027c86f823b083d027e3a9871f001a00d405c8253059e007404f82670d4e2bbc2478bfb0cd6100c057409f8e7230bcaf188e88107016438f800d0eca027c16780150dba1a2411c823b00ee00d48679089010619ac27e94de813f003438f94a500b208e411d8077006a02e404f80ab092e10cc20180af0cd6170a057c65f1c6902ae11c823b00ee197c041861d0cd641fc2ee954f02ee577a041d0cf0105027e8678621010745841634059a296046c29b80550e3e1d0403b800d006a46b4895809f2666034c2e4816300c602cc5509321024e4044ac686090eca5444a028a6105ce27040be8d492b9e1734487879880ab1c7c0069345015a48940aa8fc922964ccc530876521be107a006c0590106003402a81af0156587410188e8815701540d78059010600340558119006a289c39188e91516056c14140ab957e055c18940558156034c094800d0106016401a80af06260474a8e8054815f17f426594e70855015605580d3025200340418059006a4b3493288e900aa1dac913405580b2020c01a800d219e02ac06985fd099613f490d86cd00a902ae26c8129001a020c02c803501523244189951d023902a626c8220809b108c69b400d816a034c867808300b21ed401a804d0b8a177c2ff8601001a046c6a488e9017a02c40d78d650146208c55d8a87170e2904ad681f92bd5028e5448a4317122af40c284a327c1013605a80af0eaa1d3c86780a30232094c04180590f6a00d402684d301564f243b580cd020e58740d780a903a64d4c4188df110d6037c4a68668820f034c4c78bb30df2005427384e1097e35b41778d2e819b02ac051852b17ea5872055c0a3023202bc02c808311d21d3c69b80ad009a157c2ec80b501a61d5486782530f6a00d433686210c4618e405581af0a5604747da8bad22ee50144e0894d016304cc08d40ab80b2028c08c80af010623a4795874f1a6e02f426985d9219e094c3da80351aca3044aae80ab14de0ea4230849702f610440be8d4901622aec54389a9148102ae0669429082d01360418059001a23a4026866d2256187c8e2404d80b2020c00688e9006a028c08c87b5015e1d547698a6b057a3ed408e852b0e9e197c336912b0ef2187430f8563044608942ee907f29da120c0268794801b003405780a314d61d5405a874f219e094c02c80352c3a14ac05489b30cd22534055400d815e028c53581190f6a1d5476982bd016a433c0418059006a477cadb88e1138206bc08e951d113200343348df0816b02bc867808300b200d426585fd275a419437b805111d102be051811904a602bc08e80b522c219c408380d30a26132c2fe888b1fee3fec67f94d515320f52083c0a3016a433c8b080af023a19c46a4811b035e1ed401a8106816b028c057811d0a5606bc86782530f6a00d430f85610aca475c2e284d30166034c05a914b028e044c099cd49020f041c08bca87170e12bc5204113975a50740cd802c820f352441181019512290c2578b88816b187c8eb80d3014602bc08e81af219e01643da8035046e1dbc3ba89fd06f226cc05a88990e1502d66a480b501bf208c08d40b59512290c6898b88815f0164057861f0aca4adc057861f13a902be02c80a30232020c05787232c3a1dd2058c11b10462a245218b8903162af2057c5610aca17143378153029623a2051d0cf0106016418980350146473c02884cb0c2102a60d7825f01a5028e05180a9275a034c041805906262afc01a80af166a096437a84e70bfe56c44e840af81524eb4069808300b22afc0118313006a58740d78c2b03a601f405591610c3e4bbc14887df0ede20c43a78579138e253472f82628157074c069811b2b621bcc4028db281534eb4069808300b22afc05186690152587412f81ae8153020c02c8313157e075459a814d02b2139c2718c690ed60b72051d3ad010601641898abf006a26cc3b0961c8107016401a80a30c9e46fc04180d3015e02c40d781d300fa02a433489b2815300d4051864f0106034c05881af015e02a40e994bf0c461884a4284430b2d02a605480b1051502a605881af015e020c05480a30c3e4bbc32786210c3a093c02c865f025e293c3bc8775212a02cc295811d26421d3c5508081022e088c7f083b501560fa42e386ba81635574051861f1cfa3594057808301524bbc310861d049e016432f80b1149e1de43ba816b02c2294436287950e9e157c2ff8deb197a1774a64801703961f7c4b940b18146074caae861f25b63594057808301a602a401a864f237e01643da961d016219ac0a985650ac6) (ReplayFast.packedGroup 6 0x9920aec1631b76041a0abc15d1ec2041a0a9cbd7158d051e2e481c929f504ce0dd8060823b0ffc1f540eb86a20c1a050c9b71f31017e3228791036220ac0c387bd0bca538c237887d10fe1bec4908dad1b62163ca608cd507ee129402f406d830a198202ed141170e2a1c94d8abb015604a40c7805c80c307fc6e6405d884630344fd844f020e0174290857b2422178449381d9202629048d893a880bb108c60681d30b02113c0fd800d172211cc6148c8506fe1c9c3f68b2d06aa2e9a02dc65d0426160422781fb0846078487f8ba70fda321404b8b912c9e290201bc5370c29004600180bd20fa0b7c17a8f851f5e4e7497c815e8007000c1a8907d0022055c0ac850101a600dc02d84e31e0d016e001835100220564785403780060d44008815702b23572008c00306a20044699815b1bcd00460088e1300060d4483e81531b8e38cc01b8e3f00b6447c1a68e410afe38da02dc3d7006e38fc001907d1c6638a41f183e51ba6390c4038ff30a3a38da01bc0111c26008c17f4011800641f4155898b273a051a001c303060a0bdc7098e3f0e1e016c83d8e330006371c030838f002234cc02482751c6e1a2428e93871c0a0474278401185ee0c0c70980031b8e029c02d907b1c66126412583051c7e017401b806d1c5210a4a7e88a1114600442cc816f1ba63e0c7218807078e116a036c3030006371c17b8e1300b641ec71983051c7e1c3c1cc806d01d6381427888a12072189471b406d80b6098a030c2f70606384c0018dc7014e0c1471f805b20f638cc35a84990e1e092c083806d1c0a04cc197806109e222848389039014234cc0d78037002e014c0088dd303020f4c1e284a91c8638a403e92f307da09f2050c30300da3814099805b17e600c402495491c860f1c1e98e291ba612e40f5959f12c60e1a001c3031c6e0c0c02d907b02a601b470283051c7e38cc35a82f71c261c3c28e872d1282251482490390c4a34cc024806301420264a7e84d90006129a0a9c151028f38dc2808d3318fe034a02dc303028e3814036805b1b8e054c6f3405b8606051c702806d071e0f0417b8e1304960c1471f80a7031a38a421494fd1142228c45e859908b6201c7218f831ba605bc4b5839f07da1a149c0828d1a66016c0198010831b0c0c0a38e0500da0e3c04083c1060a38fc17b8e13109a390c403818d1c5a109c0638206831b10bc20586950dd20a34720801f12b60efc451842307e9051e17b83031c26076c17b83031c260c1471f870f033613c496581471b8d04ce0df826281430c0c17b8e13060a38fc38784291c52213472188070d663f144a0904909e206346e3406d86a20c0c1458e13060a38fc0368e2d084e081c4518599014238a4075820308b602044038b372716390a075ce29078203ac72183d31ba60fec9c6868d1c1503ae1e0884d07f65252050ce3f1c2638b42138399026610ec59b83c7078a390c7c18dd280db0d44181828b1c260c1471f870f049e041c1a782211c5210a405a821f1c8622847c1895729fa374c05080eb078a371c131806d2b1202046d54221869e0d4422283c10102080a10fc8bd04961c3c05a8e431f06374c1e2816f12d60e7c1f6868527020cb41468d331b8e016c01980a7002104ce21483c1040e228c2cc8132840f0cd49a78e4106d6371a101c35106060a2c70983051c7e213472188070d66080c716842708b623648338fc484070d441a7842f08161ba41968e41200a371a0dfc3030516384c1828e3f037e066c0edc42907ae38a20dfc35106060a2c70983051c7e1c3c2788dc707ae38a421492cb028d06be1a883030516384c1828e3f04ea4c2434686a91c86201c1318fc507a60f1c4a08e0b1c52418c82483fb07da0fe4702882f1c59066e4518599078204ce099845a831b109c0a3ce2d080a379a08ec70f0092229c833811d2a9209d472186a92141047608e8133900e0f94721411d8782228c2cc88a720ce1c3c397845b0d6610a472183df1c51046627280d28227132c0694107835e20744f6845f142e437c13840cd8bfa034a05cd04301a502d61e386b3100e251c395409fa1be027c0558a8717222dac5cf81d7019a02d406985770e622aec3ea840f274653c42348c48815700345c8409f813e25dc0eb409f950e2dac0fd93a3165a2aec23480ab170e00d45cf85eb0c82027c05c8e5d01a502ae55d8a870faa02acaae90cf14825244b2340ab950e192c5cf85eb015503365c380cd28a22e42066c035173e2a1c5b5809f0896229205ccb6b240a2cb205ac75923ae4efc8b340abab2a249c4948b2d11fa15b407b93ed278a46cc2a8409f8faa199ca1986671052276c04f823f2746437c5ee873111be433204fc09321be2f74b0e8e0901b22944527406980d20442044c11b0cce01a4414811b03a62d6c55d95b329e101a6034848d011200ac20c4089a5ce11ec216841f01071c1c43d87c30c0655fc63d87a918461a4c640406981064b9c4e9826701064b9c54189d300d2046c5ab8705011224d45ca8bf7046a28f40d98c9503ad02262fb84b30a0213f4044808f0bb22fdc0a789e081070244333847b00d250bc08d40698056235c43d4059879630ea02ac00d00aa1714034912b02b6027c02c8083049213cc3bc409f801a0784373877711263862041c0550b8a19b43118621225608e4aae90cf0bae))))) (q (q (q (ReplayFast.packedGroup 6 0x33ac24b80111ca9026e55f95430136053406e80e3022a03ec6be80a3028e1bf42ff87e507b60d0a0a6c7372c25051e08a954301ba038c20a8d7d0146091437e87570372053207dc1152a86026c55f8bdd1c1230ac20a80fb0a4209140a3814d83a644a41a04147820e44a438380d3113215f400040fbaa86026c08a8abf17ba38246158415001a10440e9912901f642941b983712296089499540fbaa862afc5ee8e0918564de414940dd9e3a0c32051c94d1afa263204dc0e32a862afc04d80fb0d7e1d9c05193a3208e485413b80dd01a62dbc79e86a708c21b8c3a483730c42052c3398bdd1c12039206ec0e316de33fa051cabf2a86026c07d87670d7e038c05e88270cbe0034aae8dff006a433c22c877d1a92035406780a301a61bfc82185fd235a1874310862302960554a9a8373151e13fc67f8147099e03747fe40a38236179405140fb823602f43bb875b0eba209caae8dff006a433c3be8d490bca03ec06980a38146208c3dd8b911482073c5c340fba8ce46b204dc0e32a862afc08a809b01a633943838a951126180c3ad80fb129a071207dc4b502aa452c574409baa862afc04d876701f654d40a58b6f2296485457440fb957e1d9c37e86bf022a0c6c071894d1a0635f435388cf0b0e10449c2837306e20424249409b957e550c26c8e23022a038c3bb87570eb61d7407d804502aa452c0a6841503a6026c790802101b650ec06c873717fe1fdc5ee414d8636587cb2140fb8eb61d5c0718abf075a095425a83690822074c6808e0f129a015446789b50bfe223a072c11b104e55e4a199047242a24bc290882909362aea071c5272a862afc349869f0d362ffc39a86d901ca038c3bb8c9303c60dca072cabf2a861a6c34f86930bb61cd2071c527246e1a6c349869f07222afa018c031157e23a4056800501b255ac97883151d1e10540ca80d5010e04cc4f78179155a0faa018c8e9000a03649788abf015a55ac18a8e8f032a42f497f841513de0c6c3bc88e901b24bc455f80ad2ad60c5474785890126448469b877514c20d54372875d15c100164748abf000a3664056814d1171001655f88e9015a001402883cb04060392002c00500ee038c1f0927902a1001601881d501f600c40718bdd157e23a40568035000a0ad41f584e301a63dac11d8fea81f700c455f83af104e2f7455f88e9015a03ec34587fe81f700c45ee8ca508a62afc18a847f22e601a412b82f127ee530c01781d2806301dc0718bdd157e23a405680fb0f561eb43d2815f000a2ed40ac817301a500be018802e82e70c5441391732a56525a0afc0fb02be1e943d6807701c62f7444183150636194c6da81990b360564069817313360c8c74d419988462ed423c82f1033245a20afcabf11d202b4ac890d10ca606ba07dc07701c6057c2808bdd157e23a405686c10e0e1bfc3d793670f020b2c07d80352b22557420f8d0b0c46410a0afc0d302b3138c15a415181a613944e2414d82aa2f02071cf3905d6038a07dcb31104d038e79c82e51e99028605082d505d63e1a06dc4d92b5d02de28080d31cca139c2708d4480ab22b410a4029a92e123c40f401188de0ccc59740038022074c00180232c3a00a45ee87f3005e00c45328a73036e11bc02a821b08de21fc4408db1115252841a2811b0e8251fa02ac0e901ee29fc3ac93cf0acd00c65ee845703f22cb45ad90d72a2a11bc440811b115251fc9a6874122e22e42017cabb08ae292a014c0110046000c01481d32c3a505c22b8ba715762cb4a798b5a8053197c00881d30006008cb0e802f229645845fa85ff03c2056c0ac861d0c42188c24b937717ba00a421f83d7044e1db406d402faaba004420f402998ce115c38e40118006008cb0e80112aba00a4867803517ea00bc018845724022e9c55d8b2d170e2e6423a8a2880631044a12402f8b7e2882014c0292c390046b0e80110053437c5ee4011a82e5874228959904c5000e0018239005e5872001c0232c3a000c00887690eda2b9c0148031142205340e982d9168201541538a2e80ab392c75c8ea90a9e0cdc59240318052000c4f4961c80530044011961d1eb64d140af8055040d0046001961d002205346254011ac3a008c0088c0f0062000c01490a3189658749e4876f01f6107a018c2090402071c2484029aabe3112008c0032b425872001d61d20fa070400185172586331c4f289ab01a5000eb0e8bf52c3a093c0e98023043e054411083d70052046c0188a4703be225c20f8c7d01a64484379801100060bd47d884e31b6500c6b0e8c312c3a02dc638402987ca088410f815104460704018961d20fa008c93c80d3045a00a423380e2805319943918a47121200a2116cbc92b821952110d61d043e054483e876d25f21404069822103a61054116422187ae087c0a8961d20fa1db428080d325f2074c1108411045b046c3798a2e844345ec0a8961d20fa1db4280811101a61b2c97c8769049e008c196841f2b821f1457a888f092222b210fc24f2c3a057c024822100c204cc10f95e28443587412780130441088e76e961c8443007450c8bdc843f17642e4907d19f613f2103cc712c39080e004904483b70c7418f8d4a83b33e542728f9a83934a9455841bf8a06034a0d7cbb52c0a09145e0419b806a50aa0c6cd571aa657c46b18d5f03031c3c05a40a7814e) (q (ReplayFast.packedGroup 6 0xce40a1c111091d04ce0338063003e198c011875b242a30e443183770792553c8f98bd105b5039e0f7840f03ea014c02295ab000a198c04c80e700461d6c90a823118ca218c99593910b5e0dca073c045013200149c080e7274e50b4a8740e7800a04cc65c80d081af20a455b40d180362c7ca3e94f102363934048d35f04f6020e4148b5a80eb008c9cf4053808a006c0108027225202640f5814327e24992015c7671a05006e002802b0822006c029800300d208fc03a802104a2009c127825316de026c9a689ad024e272c4d180f7089901d6029800517aa00ac2088069003601d490a8ca301a6020c5118a3d146228e45108def1459020e00287c3005601d4a3f874d0ea6028c7db841101062e7c5ab8b95293a2a0a041c0050f8600ac03a947f0e9a1d4c0518fb71a821a7465180d3242a014c5ea841100d2074c041802f1c1e24c2041ca8114e629fc31d838c80eb0014015841100a601a4001871b04ee123c34e809080a70014015841100361c6c03a8053010609dc247869d004602463ad8776810700ac90a8ca3269a135a03ac01b048a041c00281d3004200645b78b0b13b6264404a947f061a201403c87691abd014e0158af30106044200dc447000b006c4139417082200146658011174233ac5cf88030036014c57b882726b601d420a8b0280eb506c45d8fbe80a70c6c00889d3000a209c2c185f90f561044a0b8521216a4d7c5cf9377100a115c4018f730e721cd4051401b8022098c5cf8455282d004600d80d3000a332c413941701221444029810700ea03c406882630822004409187070c06222c265841526d10346a0b851103f2209c0028ccb08aa2e9c073955b160621fc2098db119d64d6c3df902080a7505c048851103f21904413801b01a61c1c30188cb000a332c001889f112633943898c351afa01dc04780930fca2c0c3c685ed00da3f1c57b80f71a762ccc7bb84168037232c002882709b2014c2bb857d0ae250ec083800316661434a0c92ef003600245fa8bdd028e035c0688bc7180a3fb41d4828719ed006e865801b1149051e0048bf517ba150c68287370145014e2f4805316060db428880051996209ca0b95d1082633aa03ad41701220902029d35b104e014c6758075228e24ac19f8dad00fe07440c1941680eb1904a0b4053800a332c48a878f0c7e2e9a002c023000a014c03a943b1c121de203ac827022a014c0a3841119d64d6c538807507162c0c31e9503020e5024599856d1c2a44c4a0880d2828f209c02980751196045401187a90f463f0209fc411022901d603a8520814310f48e08f3680eb274c0298005104e0454011895f014250ec03a80d301f604fc0518757112504fe34d873506b103ee41f8739157d02864af811500462f4c70487510eae2afc41f80a280eb2e7c28c84d9104e014c002895f014258bc011965100ea274c08a88030eee3eb43ab87a31b95028608a80230bf2026c82785a480eb014c0028827022a008c3bc87770e6a382439c87570eba028c4f1943a80a7014ca1d882726b61c1c06986f1022a505c94d807516de14842bb85e9027e24ac47780a1166603ec083940925b6131c269861f0a2a13a473c94b281f71484413870701a6505c0488511027e24ac47783810bd215dc24f82170822223a050c0d3223201fc9b6847680eb209c37e8703000a0454011895f0136093c0a38a5f0ea21cd4392863307ae2772029c82726b61c1c06986fd0e061bc400281150046382418a943100a62afc52780d9020e505c03e88ab00ea14840a3869b163101d61408b330bd2501a029c023000a3824a18882726b61c1c069811512be014c20a9045160610440838ceb282e148432088ab0f1d001641381150142094c002871900ea05345ee407580461ddc00280a102a20074305825326b601d4011835f06ca0d8c07d41518142094c413811502a24d6c208807500460a4c3bb836506c603ec5ee415180464a7a03ac0a1000a1c641298827022a008c0298f750d96028c6be875703720542002c0a1104e0454011800500a6104403a40a18046056455f8a4f104e41f487b86cf0f3e3b745e487c915ee16340504159904e008c0af815920fa145c5528bc912de2bda0afc8270046026a0acc82707ca0452029c24f104e0454011817302b21bf47ba8bd100a61e8c5ee826a80a705cc0ac882717a23dd408a802302f20204029805702bd05e6413811507c6209c0b9815926b61c1c069824f022a09cc15d8415160601fc37e80231eea2f4413585871afa0c6c0bd81790b8a554433481d682f705cc0ac88270e0e22d4a82935b01a6093c08a827305761054581807f0dfa008c7ba8bd104d6161c6be831b02f60f5c20887e30f1627fcaa891932c5e36720bdc411092505e62c382b9104e1f8c7984173904e0454011883f0d961b44367884b1dba057e5e48c1715ed05662fd80dd948a29b41734075904e0454162814712be03740a8801304e61b2c367877119de29c4668836500e9051e12786c5028d054616182c5022a4a7c127894d01460f8c1eb8cef04da310a06ec2c312be0b141278827022a012466b8cfb0d121b3c06e8cef1dba301401683d702f5053635f81478dfa028a07dc827022a0dbc1bb82c512be1d5c3ae800501461d9c39b8ce51e4256bca1d40dd904e0454010895f014633ec84940118a22) (ReplayFast.packedGroup 6 0x34cad6864f0ce256145204033934249e200dc05d000a016c00d81072aba024486789a51689006e543805b165a2aec0fc80110faa0014333805d105a26244208035170e00345c88ba7230247dc2d9801b230a00cc0da81b10109016e55d80110faa00143338a87105a2474459898711a200d45c3929b001a2e4418b811507820244083847323ee063c6ea83851732116c02d954481232a1c55d800500ba00445d3955d219e29045cc841113022d6a008c05d174e2a1c4ed811b00222e7c006803517222e1c04f80032aba29048678b99030a034455d81f9234a440432b8b6b04c6034c0489043017a03143118c2f01ae2a544af85090756277206bc09f150e00445cf805d001a2e448678b99174e5574520818501a22aec0de8b2c81a3433c5cc8035170e37fc9738b2d249a034a04fc107013e2a1c0088b9f00ba00d45c380c1001a2e4408d8ba7157607e44b091f7031e21cc47a890b00ee2e641089565219216042f28a41094256b41318601081e13fc5ad84c70249027e5438011173e017401a8b87001a2e44083856f0182142c94d8ba701a218843278b9901ae034c8d682371482038c2968727013e21dc4808211269607ec5968b6b00463304ac88a8c813f061404f810681c72a1c5cc818511f2027e6d6809e81b703041a493b481af2a1c0088b9f006a2e1c0068b910ade030441b8117234e0d2a068ca8700222e7c01a8b87001a2e44083856f01824a6c08d86712086290406985f300f612bc4328b9909422ed40be809321ea23cc41e809f835a074a049c5f500f615bc28586f10052240442c88f9210614b4478874104d1004602e866700210176002805d072d02465438abb1482433c52c8b9880bb01740838a8713b6000c01a955d25ce2bfc5c38a4115762e6452c9491018a1184617826680bb0e5c0498091242a0172049cb2d150e024c5ad80911576078408d809d83f254540e9409381220e5c86f805d80ba2daa048c09104662d6a048d51d07da1212045c23b020d020e083823b0009014e3338004805f09dc70740258576038a00fc049003e009497e960f271a0ecc31a83a4805336b442f919503a1006e1bf944e800b00a400d947d000a014c90a94f121be046ca19809103f254540418b56805300bc083801b000a014c90a94f128fa0dfc86f841f083200a48938c9d193239cc4298a1303e6044416481d71da20f6c40186f71ecd014e02985208113181406940538036069400d8053033a2d9a029c091005e041c00d800503fa022402981b1023650cc290808b0be6113c32094f109ba0ff488980d3172250b4abc4089812200bc083801b023650cc4fd808b089e103ca78808916b5024600d8abb01ae2ae2045c0052746008c083801b023650cc5b785210bd624bc4148b6b157611940db8f6d13e615d46328b90811319fca3e4053803611245204031899242a2017c01b000a046ca19803100d200bc90a94f100a6274c5ab8ab7173e1ef40db846f08ae0cac5c680f7119221fc6d8935f07ed014e00d8005005e4854a78803100d250cc08d88290bd62aec5ad95d10112034c2bb8def2af20a145c8402f800a00c4034801b2866046c5b7852117ba24bc13b802f105217ac55d8b9116d606dc2328f6d0ada15c4abc80d3226e036470490b922e500c600d811b000a437c018402980360014029802921be046c018c5211052027a017c0030eb249d480587750d7e1c5a014c09100a6000c01880f900361064045800528fa107c9c081eb03de50cc034802f1cea1cd439c83e507ae2bbc73b80288123014c0018031003623a420f809302d500c600d80530832000c048841f012605ac01840918a2e001400d805301221d9c034808b0ea653443ac800328fa107c790809301a6006c002943301b600bc70495788123000c33188630eee1dd420f86bf03ea024c0f28a008117006c00293a3083e014c0029047242a4e8c3ad801b0126034c08d94330a422f744978829226e2aec5b5846501c9014e029801b01ce0012029c053020e006c002808b03ea07bc0f2840f28fa046ca19809d01a21d6409994f1270200a42eb87b92af203040488dd882671d6443186630046485407c8bdd04ee142434486930dbe134413f8f6e81a3006c08d8107000a198c06880230eb6485407c88630a422f741c08277105217ac2848abb17221b7ca1b8bd32af103469c0812301a102768938c6c8117014c00d800502661d6c04583510ed2107c96690df1f922eac189824f07ca45cc0c9917c8117006c00281330eb653c43a9808b013a041ca3e841f18164e1c1bf8cb5029904ce002801b0116027400d813329e2001420f92cd181646449ab840123462c7c198413380360014075d3a3083d027620f87592746464404e889d1971022e002824301164e8cb0a95dd0eb2302a045c01b083d014e00d80050116014c073cb3f0831022e00d947d020e001420f809d225217549d1961500ce32e4a788243163e0dfc0a68e4d06a22ff417c8d471c961dac14d8e5880a7014c02295ab003651f400281f503d6103c0f780e700c6019c0458133028e0d4407582f902b2050c5f6815082b3022c0338063000a449c0a8c01b29e2041c0a883311a8e03c476388051575054608380050eb22c7c4558e56828f041c00d94f106fe00140a39127029b39449408759163d051e00d94f1000a))) (q (ReplayFast.packedGroup 6 0x34a092c60301a503d63c88e310df625a42d890fc81571a6c65e409d8ad62f0a04bc1c3285101a60028069012e113c0554069801a027404b8b63012e004403480f521be2e4a07ac0f500d103c608d80f1172503d64118411023503c64118010813b003404b8b3d08aa004204bc005012e03c408d8011024a208c04e955d219e0df45218e310286242c069901325ce485c55e409d8022041c0a080d301ea02720a0c0f10236049400880972bae08140608823028643e4b248f29173503d604b80f1024a17f4008811b0a32197c2a58069020e03d4060856f1046050460a844f16da428c2d48abc8283277c03483170246536c93b81c717e24ef4227845716da11f412d893714be212415e87050026018c884412f957a422c521412580d208cc1cb8097024a041c2b780c1062e152c0918b1f0022192c03490df0702305440287fb2bed049600880f1012e142c3258069062e04bc86f955d2086433c09283810c420df424e93a10432062c3a0919d0fd628ca097c069002203dc092c3ed089e4772078c0690822037e008809d88aa098a04bc035012e041c00880030a9601a418b90cf013a1de43bb80df072e2e24411811b0bfe10444ec873515be1d9206fc035012e041caae8a37219e2e04008806925ce2ac407b915d08aa21f413186fb0822037a04ec035012e041c8678b812aba28dc008809d25ce2ac407b915d10fa1c1c37d80df9c62046a04ec035219e2e04aae8a370022034c1cb8b891046046cae081d3156201fc1854097802200d404b8b89013a034c2368c4c813b00d404b8b89013a19d406f409d813a00d404b8b8900d208dc51b80df006a074c867841100f22e048918262813b00d404b8b89025201a455881f9230a034c8d68011047a208c209811a812f00d433c8069862e01a404b854b000a00d4aae810701ea03c41cb81e115fe046c90080112a3a048c0928b51013a2ac2092c50b018215bc60a85a910061fec4028ab52bee1794106925081e30c5c03480970a960014aae8107006a03c411b914f24ee4a6c0a08b5116ba04bc092414180d2001404b955d020e00d40a08b890266323c0e94141800a00d4034860101e208dc94d8317012e152caae914f24ee06ec08380c1023214dc5cd8141025f04bc47f41418ade004407a865f24b24ec406984c70cea2fc408d85dd0f224dfc71e412f8ade030428588f7276a14b425087270d5504660998125206a0ada078c31700d2025c2a580052aba041c01a812301e20c5c03480970a960014aae8123092e041c01a811908de04bc5c4874702660fca097c0f5186d04660348097000a557408381f901ea00d45a88b5d0c96142c3a38133233a5562078c317092e03d45548ab1267630da04bc005012e034c034800d16a603c40f091ad023608dc04e8ab281e3025c0698011001a2d4c01a8b7f00d22e4c0788ab3046e452c06f40f1826600440068069062e084c24b80c3042611c418b812901e20304091882307e6115c4028dc302361d0473183071125025e04b8005023200345c94119800a13641cb4097800a01a404b80c3aaba041a04bc809006a00345bf8579018204a403484d9062e025c11b914f24ee14dc5c591e923c5025e01a800d16fe03040948b5308e21efc0998317163e2acc0fc9149036e0fcc80a887f064a43ba034c00500d2003409780c317262d4c0d984710232034c04b90cf1715025e00281330cb6003401a8b7f095e025c0838ab32b8204e606f801082330014006803516fe192c00890cf10462e2c08d81850e0e1642061c12f000a01a401a80c316a22e243df847102661d1c09c8812818704bc0028069001a00d4285814116ba050c0698011219e2e6c26a8abd25ce041c06180c101ea04640e941438ad6050c0838003219e2e6c0c28bc28287030412e4141800a04cc3a381410286034c10590cf16a9050e0a0850b025e001400890cf16aa065c55492e7020e03042b7838302490506099812f056e04e64be8db11f7e074a097c00500d2003401a8a31148628dc51c8133122e04bc06941338fd20042097c00d14721d1c01a8a3700221fa41f982b7144625fc9738903020e04962b7934a80d3001418b8069132200341cb91ad002204bc11e844f024a28ca097c00500d20e5c8d68a3103c2046c11c809d144501a600281e102360c5c006839715fe00441be8e311216244c809883d0222113c4dd8b531696485c5548069024b141c64c918b0e0a302c4f341198282215c42c88fd1b5a15542d690e4822f201c0084111839a2be46a440e7825e03960b0810681c73b7c1e38eec81af14dc0024037806e0012068d0cf0009031602084aa813f1e7417482d51c2102466aa87f102723772042c00d000901766c484e109ce361a02dcf891f0a138c6c540598a02034c02c805b03b2365202dc4e109ce364a02cc50101a63e6c6cb84e31f2d00ce01a80048037140408c4011802201745d38a8713b600142ff800d1722006cae08033165a008c08a80591732016c06991ad0e0e104411b87790eee2d6c52090fb19ca1d443c681c480b72a1c008800500ba006cae08ba7001a2e440198b2d0046045402c8b99006a2e1c083856f01822f0c41b91a7022d016601a85ff0c9e4a743d59043034221842d093fb00b100ce01a8b872b82041c2b780c101ea4d2c47f890711ee2174ab284a10066) (q (ReplayFast.packedGroup 6 0x49bc776870d016901061fd8bd927020d0201fcc5318aa00fc02083fb07ae003c83d841708322a9c3038745037d010676f80410186041421284011dc1010606e8e7b1dbe0f1401f8ee708460104022913f12be25941b38ecd1dd602ec3888ee904c602d41f28eec808b003c5dd907d0e8a06fc0928089083d01062118e7b1dbe05bc1e283ed080225ac89f88c1118641f481990ed107220ec77183d11dda1abc020883503221dfc37984570f3500fe06e82511dce0d04033803f07f6100476f80d903521094061913f05860e9c0228c05012e00b201fce7b1d560f3c01f806718a6315426d8c8b0d2a3bac053810f077e005c0bb827f153604c60fa841e821f3aac18b8c5318aa108c087895f086e10e41d38bc10a6a32aa087c1531d9a4f6421890c0814f136c73d8eab079e00fc76f816f020a108c087835b06ce054c76680a71ca1043e89f87a7074d041676f80c3019210941ad8ee081bb09446298c5501ba0d0403381eb008e041426d8417083e0f6454d827f02e20774515810f1eb20d6c064410581ba0d04033804703d646f4755825107f6100476f81a9084a0f0c0618c05087e41fc082826308222c2206ecedd01ba0fec2008edf1dc244fc0be40dda71a1a241f1907b001e136c20b874503da06fa063cee912ae201c06340bb84a20c240ab806700920fbc90e8c050c6202ec0168e270385032606c839b0192030c06e84291c9d037606480d9018649bc06e95f10262059206ec0c309be508415284df2b72030c06e84291d5204b628b877281bb03740968dda81bb10a406140c981b2054c061926f1d9e0e740648e5281b323b421d80c2819303246ab806709be322c77a8ef9140a3bca064cc5918ae04c415482a31dea3ab437193850d8a4e342e7841f2c6a071a003c00706ba0324a6a40078186037406c8ef5000e3bbc09ac35b27f1036606e806726f60b5c18b80d91df1037606e81d281b3394c76f80d91bbe04b6096816281b33b7c0cc8b0f1d5a2f0477b8ef30d6e1c3409a838901b222bc97089252aaa3bc206ecedf1aae055c15181991d59001e23088ed08462f7421281d301ba0bdc7568007054e355a003c34718b2315c03393872702001c37682cf002a000c9d581f5012903762128edf08c223b421181d305520a946ab8ead25fa037477d81171ded06ee0dd8010838702540b141bb8846113c539932f08ca2084ab98a4a83533bf475782a51dc1061620483fb0802101cb018c5b030a4eac3178c57087e05f20c2ccf318b205f621280c282bf17fc002413982be070a061c0c300090416066866e81ff06d40848d748187433c0068b63006a2d8407f856f0a1604145b680c316ca29d403484af01b6030458d80cd0942008c008861911fa05f40b9813882fb1ddc206817a81ff00345b1803516c2142c0828b6d0266196c061800314ea192c8678b650b02061404e80cd225606d40088aab070206c422a90231a1e2cdc434890b2b7e38c403b80ff02350416867810502fa06d406181cd03c2143c08d8035001a08cc5b08b6322562d2c0088677019905f606181cd03c2143c08d8aab00221e4453a908b018504160f0811b0186073453a8011020a143c7188913107a13e40e941058bea193c4df8a7500d22c6c082848d0d020bcc9fd8a1e820b29d40f080c3039a2aac0e0853701860734287928f10f1030e0618b1b00d229d2061ca33000a00345b1810516da078408d89bf01864e8c3ad8023189e2d2c13b8aab0ab20d543bb816b07210416002803516c204145198005018615bc0068b62820b2d8408288090352124c4ff8cf5000a0034099817d16c506a6519818faa3a0012082ca33000a29d40348b1b006a00340998b6116c604145b2858102fa121c0d4417d946629d432580c315560e0464241059466001453a8069163626fc061818f155608dc46640ff800a29d44df81bb16ca01a458d929d01fe0044326817d17ba06e40f080c3146614dc07281b5017a2aac4d4841113fd03fe07f8105176106ee5ee8a7500d22c6c0dc80c3146606143238581000a07845b6865b006a0034099914b16c22d8c0da850b013a0e0448d8173121647ec10a40c381860012046c2b901750186043808d0376042403041d18de6073e8a5811a838f02240de81f6838b05cc37e9546838705040bd412981a6414c0bc40998252026204ac1290129038609480e0823f04a408f4121825204820e0c1290479048e094812282cf04a41a8410782ce041a0b1c163020d05960b28106811f023c08341bd857e041a06cc0d9020d06e61c781068297052c083415b82b6041a086c10d020d04260848106836b08e408341498292041a081c103020d041608281068217042c08340fd81fa041a067c0cf020d035606a810682ab05540834087810e041a046c08d020d03fe07f8106829f053c08340038006041a0d7c4a3045d02ae34a80aa8257178c09540db8c96036a0d6ce65042906962568300823b047416d415382a61b8205bc6f1016d037636580dc833b12c4173419990960bf205fc0bf2a85065e362938c8133136404c419589b212f20c9c4d90985060e26c84be81a71414069417b89fa034a0bcc4ff01a5023e04780d282e71c1c069416b8dfe034a0b0c70501a5057e38080d282b313cc069415189f6034a0a6c4f701a5051e2fb80d28287133c0694141899a) (ReplayFast.packedGroup 6 0xd1c9a28b3a80130be40568ec30012008c9a240099e1a2cec9618be9009e3c2c6ad88e51e0a000c00480e0803f0c5c9a282f927922cec7878549067a3b0a005c1d3000f001c01f800b02a6019403b801f01220a7475d8ec3027a041c06a851708ba52dc76383d71d96037475f4091800e019400f80770122145c22e8ee907ca029a032c00b02a600fc00380971aa6019405a851708ba357c1f283d71ac603746ab40978016054c01f8007012e2afcaa187671c12001429b912b266619cc8a585c70b924bc4310862306e6206411582c6812f001c02480970a2e0574031800522564ccc8de8150812f001c3628a61000a44ac8a5963502a1002e01f8007001601945e880971aaa349417482e7014902d66928d55020e04ec6ad40a58b76004204bc00b000e00fc0328bd1012e3af46ec8137020d025e003803f001601945e8829d0123024408340659b46007e00f8299053a3aaa00fc03f2b7a3af2005c03f000e1bc400f815100161f8c0fa80050a6e00d46a492eb0236025c760400b800e007c0a8800b0fc607d40328297000e1bc40028537006a3524975811b1d62025e2518011146e03d453e4065800e001429b801110063bb4360899d2c69007e89580048017001ca65804917a21b140cb801f0016025c032815902ba018c78880b31b0a022420f83b7037a389c319811f26421582044d14b00090196024808903ca01948de40978fc604c2044d4cb0636012436286df2c6a1f7420a8041aa9e46f2005cc5300162f6a00fc00700923a345e886c502ba3c4400f87950ee900fe003803f0082137c024806729960314200840f01b202545e88a1d02c50116402801080830104003803f0dc628745db80c501b100fe003803f008a010426f83fb08020362022c007007e1b8c5db93fd07f6036201fc007143a0574022803f06be0c043ba4045800e287437193870083210c0b2403f800e2f0435f87190e7e00e692b8004800f00fc01c8341014a3a9c0208abf178204d40d4808900ce2afc5e0800712be4d4c3b94041807e00e40528ea7068201140a9954300820a947548eb31c124bc47258a051d721ba44b28d6901b1010601c8153068200fc0528ea71dae3c2c020840112ca4fe426d8f1506ce1b543888e5912b6153c45388dd29621d2a020c039068200fc0528ea72a863b5c75a825101b206a46b48041012e109c3748e8301860dd41e783bb0752098a052c29f052e3ad204bc17503d60f640d1404580720d040228301011204d40d48097000e0dac1ae80b32a7e409460f88970dda15849a34097811200e41a0806700ee06a4003895f24d6307c9c0938726a64eec3768c67030a15a403485df03ea2c9454f8a2d1cd2058a003c0c3084a001a044c039068235a44dc83fb00821bac37481a92a7e257c0dd80c2808b00e41a0803f17720e9c17290b3055a4d147598e4b188e3ae41ad854f008a35a40d28caa808b21449108b9108ae29fa01cc045014a00e428b86cb0112054c8598cd702ad022617380d908020e7405d80c8807302d4052804500720bf406c8965025900e604480b5014a011401f8a4f00ce012497e824f0072100404b802d057a0b0415c80c3000e4d4c212824d1dfa3c0c77f8f010efe201c84d8329135d00e652792fd2702136c668953f12be0d6c34480c3000e4e342128e7f1dfa3c0c6f08eff1e02395401c820f100e25e481e90c4812f293c033804925fa093c063895f180a4e1c04b86892719031e2008a4f0186001c2128f03022e3bfa044c0b5014a011401f80c70112055a063c04f05fa52dc0c682a91e263c5c77a80dd1dad02d60528153055a1dca052c03f008a029405a92fd018e032c14f81171d8d03762148180814b02d497e80c70092145c365936f271a335c1e0861305ce037414f8de71dae3bd40528319085219ea06ecebf1bb23aec3bf816f041e10a483b839e808b00fc1eb80c5016a4bf402480c719764dbc02240c79d960a7c78b40c587ae0fec0629500808b0f5c01f8045149e031c7a283fb12be0ee2063c3d720f6031c065c1171e25031e14f8dd91d823b1c40382ed0b1616341ee8612808b0f5c01f804f04ea1a2402280c5016b02d4154837a818b1a343448394816b3b1414e8d5c808b00fc0228d690c260f4c131404583d6438a01fcee7007e325c75e829b1d564bf40248eed0d5a02d418b804507ae32ecb07936f0d1a3ba440380c51d9a0374387842315220aba062d07b1dc63bb44af82fd121a0ef46ee8e7b07a205a4292820f07a60312022cee7007e325c75e80b5062e0a6c75592fd1dda038c06380450d96335c1734045807e325c77380451d79031e76f81531d9a49bc06385170d9637749c680a50cf639ea05ac29b1d564bf47768049016a054c76680450a2e1b2c9b78ddd271a0f041eb80a51cf63b7c937816f0072083c1e688c1207620e406581910a32162c42283d0808b0a6c0228eaa81bb0f5c06183b9084e0fe477040b585fe011697e8eed022e3ba201fcee7007e010476f804507da100420380d91dc210940618609016a0d04755806726a64eec3b980dd268a0e9a06ec3c3084a0c046ee8c67007601a410793d9161a39ec44383e702da4d4477640b585fe4c74774808902ae4bf4053c1171dd902261b58772808b00fc0208edf27020a3458b832d0682055c0098eeb008a145c98e94b71dd2)))) (q (q (ReplayFast.packedGroup 6 0xe40e98005011601a40108a2d00022a7c0d88033164615ac032811b00fe17c443a90f5164e23cc94e883d214d019603f85f10de6360c9ca4021800a00b4045806f0e6a1ce400880210ece0194044c1e10912107a032c005219e00b4045800101121bf48b086210c460194048402180de004439c873503720014016808b0042000486787770eb61d5c52d8089129a1f04afd4021804200648de84b48113046c1be88230f2204ba037c01103720c54002877914c21dd43a8806f00eb20fcb1a86a722c21884055406f814a2afa036c0c3089e0042032cc83014500e6002802d011600e40068a3880c300d45bf40398072021402180f080730014016808b03c2046c00880390362034464a837c80730014000800d156500b6000800500d214dc01c9201005a2a7c5918b270022018403b800500d200348a5803f02361e440368a2d037a074c0e8886e80c301a4000802d00722c8c00880050a6e2c9c044811b00c202f422b80cf01aa0034001803f02ca43e409380cd00de04a2030c003020d00b602780648003001400081b524ae0004016808d011e02f403a8005036a000c8a5831502360044049810902ca018420f4093800a00340348b23007e43e4043408f800a00040da802d009e000c0b18a4f11d2041c0408d851e21021e066912a805b000403a802d002101d600281b50a6e013c0348b27139e06e4084816500ea01842ff837c805b000400281b5005a073a03ac1b502c6348406780d51af100b60008093009e00140da806900ea499c6bf80e90212042c08180fd135a2c8c01f802d01aa000c08380771a32023a03ac0010006208c0008005036a01a403a808702c901d64118001000a06d4034807502c6021e0848229165e404404840758faa001400081b5029207fc027830101aa033c0468069010e00b412889ad00ea277a043c087083d024e00281b524ad00f6240913e8003063c000811b007a001401a929b002202340538023004e024c8fc9648812700140468093006a008c013801123f2208c5ae4093800a00d4011802725360044006882323f22e4c0498b88814f001401a800d00d228b45918b13007e024e060856f0be6001432780b923ce01ec264886d1ffe024c276403d82360234034837d007a28b458981b3192a004201ec011009e024401180050902257c81480fb007a02e204ac6890d1a142201ec005006a008c0138ec9000a00d40584027804e006499f80f880030234008803d03a600043d580950046004422b83e501360296227809992be030a04bc023000a05cc25a800a800300140068043006a01a40008a2d1646025403c864f09d602e2000c005001a010c04b81730ae601f400040978046115c00285ff0fca12d468088bf00150256002800d008600d40348a2d16462c9c06d84a3094205cc10a403d800a07842ff8035001a02a405c81730c9e00f453890b502f6012c42290890ede1de434580230ec900f600280a90172193c30e81730bfe197c034878d0fb600f404a8019001628b458990fb164d0236208808c80af013c2278056811b023400280ff0236103c9d1800d006a004494d882314862e4c5c485f30182025c05c810100f60df443284a12b45025e008862104b6024622780c2811b001403482331705019e2c4862b0c5e0234016406583a606e40034057a01e030a027c4570021010e01f804300ae078408a804f007e2e4451c80570bfe00d45bf90cf22c244ac5c581b51566062c230948b08ae40a202bc0531719013e0028043147200fc5c889cb0bfe00d45bf800b095e01ec5c5929d0c9e1eac0d089530152130433484570e7101160218a39007e272c10981c10a6e00d40058b8b095e2dfa021c38b007d002e08a80230bfe05cc3bc87770e261d5c4a687e514e2002c6be403f80d22c9201bc089006d00ee5948069150500de004811b000a19cc01a800d225618842e380cd0022208c00d8069006e20643ad8b230ad62c9201bcb890ad62e4a00dd4bd14f9002e364817a801300dc759800b1e0a00245a0801b000e091c44488af2a8602f455f8e091dca1af40218005070a14dc999914b22562bc46a48069019a456c53e401b806e3acc0058f050086006c3b6876b00ca3c3200dc0030016006c0029333225602a4066400b806600ec3618009006e002c189805101ae4222005c03b0eda002a01dc009006e00ec55f954301ae1df201ec1432a9e034a01dc009006e2d0401d83130e723824002912b219e0654066403b801200dc5a080031e163b5402883071e1a1c3c01d803d0132018c0338e571d8646ec2c2403d806e00ec0118c5f18c2053401e81d323760a34203892c807b00dc7598f0b0d62002476a806300ce395c76191bb10a900ee01b8eb31e16356c15381d2806f002476a800b00761d7c16f939d1bca4b0c01b403b80160c1478683031bca002476a803b1e0a00f403488d2806f00dc00d403b8016002476a83051e1a1c3c1818de500ae1b4483d938d07ae3a044238ef280373c2c6ad801b1e090026004803b02ba000c01f816705ed00fe004803b02ba478417d80451e1900ee0048de5007e3b9497c8f0d05ea0bdc759803b009e01967878005210240bc29b93331d020f040d3404f8ed60dac8dd81d2807f0de4005401f964601a453e40098016002417c92f905a62cea004ce570016007c17c80090a92) (q (ReplayFast.packedGroup 6 0x494a012c033001e000c00b84b5019e001c074810d0212052c2848757002200243f58215008a00b406c80690c92197428585b50975005e00380cf0006005c0a580f90a121d5c37e80050116022404940178006005c18a87672a69005e00b80250eb6024a012c00f019e000c01286e306ee0dcc0588774804b033c0018060802f003c06780030dfa1c0c0e9801704a2093c12990a52a69005e7078a66800f098c5fa8083000e005c11f81150236433c01980112c7e010c01f8aed0059005e01380d10f120092003c02b012e020c1318bf5002e1a9411f8007007e00b403e85f303121652015c1150235009608480270152030a00bc6950d121a9400b87cd064232c200bc1150125003e070813f0046055407c80e1029e010400b80bf149e0124680800f0ece057c9464017800a0384011815501f204540208095057635f420a802b013201fc18d81b50016458400685ff064e187401291bd03a6005c0248047039602ac9c881c501410106019802302aa03e4070809f000a002c0068000801f002401180f91a0202fc1b98c3900924dbc26d800f00ce2a6c18d801929fe0102070c093010603aa015c0230eb644ec0158776813f00cc04f82b3033a2a3200ac0130029037e0f783ac80fb108c03e40ab884602aa02ec42300b90376211938e81b7108c13b40d988460e0206bc4230a7d030e65380c281a3330406140cf88462f72065c423200d03262118c20810f108c043407f884601fa03bc42300ed031e21189fa818b588406140c19ce6030a05dd18b018502d690a80c28167108c24a40ad88461242054c4810185005600a812080d70394112810680a33264061404b819a05e2012d54f00d6039200cc125027100260118777000a02b405280190012002c57e89a70329002600480928033094c86780a8801302b40f080090d32006407c963500a202e2004c0ad014a009402580092a1a0d4a028c5390c9e4222025c0510096099c05288e92a8602c618083611a460392056c6c928d102ae0e584170bba1f6c08e40a9957e1df4aa1407d80fa00b2053c4c103061b3432785f50a6e19a44ae81e70151018e0598063024102960cd8004814701142b78068812f06d4002405d85fa4c84073405ba96e539200dc21500ba016a000c0010035024e00094248123000439e408f8002530a046c00118cd021e000846280ff0004997407d80024bda03bc00125b101be000893e80db00044cb4069800229fa02bc0011505013e0008a72808b000453e404380022a0201fc001144100f60008a88807300044cc403580022652017c00114c900b60008a4a804f00f4061402182824b3a004c0cd0bea064a000c0df009e001401a8000800f4e8c90a802f06a9000601c80210002001400381c1146e00340048a38800f001c0028021005a105420781d3004e033405c90cf2256187431081e903de010c0b58161008a099c02b803f29da205c030ce0f0ee900fe002800d081e0084000865f00d2546c9f98b31098e2a7c591803f03f215bc9224057810246fc1eb94b7151e29e2022c005082a003408d8011004200041028823100a2e246148b928087085406991bf1e7d00b60168005006a008c00f402d800201a40168023153d00b6002800d06f200842398044800f0084002802d0c9e17d42c180010cbe01a40e98043000e07042d18db5033e046c008868300661304013808124fe550c0068823089e030c4af8baf04ce2cba021c021000a00b432785f50002010c0cf81c10cdd010e1bc81d30042010c0168005253a046c8f2800d008b008c01f4043800a00b40008039144617d43278db5033e1a0c0e9802100fa00cc55884c1018215e493f90ab1a6100b60108001000a00b455a800d006a2acc55880c104be20da016c0430236074c379802100fa0044000800500d200d4022879109de00b459185730ab242fc5a888eb201e4e8c0e4946c808b001401a800d170247dc5c54043808601a40228411162501160e980450066015a022c02100fa00148fb804480af00e41c58a36808700140f08021008607e40028035005a2e0410e8b88808706dc0028021008616cc022c00d0089010e00281e1007210545214039804200e400081cd038200140068057008600262b7800880af00e40028021000207340e0800d0182002402b856f03f22aca02bc11b039a001429b837d1fc6004201cc021000207340e08005010e00840008005006a00b480f8ab0805b00140068060804300148678011000a00b4045802106fa046c01980010f2200e4558908b146d00e6036806f000a00b4045802106fa160408d80332402013c01c86590002142c03b8e311216244c63a883d018604448078b5d155207e402b407780da008408d8005005a022cb24406d80de4854036406f800a00b4045802106fa046c0008069153e28b490c801080cb437c06140578b0238c43f49640804300cc002802d0116000403481e10022008454f8a2d16462c9c597818b08220cca010c021012e01dc0198039000a00b4045800100220194037837d02361e44002802d0116000402b844f0186208c1689215148501be000802d000a022c01c803300ee0044032815b02aa03e4010800a80cb01a454f8a2d16462c9c0fc81b1061e21a4adf4021809e00cc01c800500d2008459180650de2000c86787790eee0a845934065805a) (ReplayFast.packedGroup 5 0xdc0298001036a015a000c02d0006001408d809300660004008808b007e01140068069016a0194017804f219e03dc23780430fb2017a001c00300ae022c01f400380060014019800d03c20114017808d007a01a409987470a1603dc30b8881110a240c4c185b90ab5000e01981b1000203140088005001a433c022806d007a01a4021800b035e20344004001819e001404581b5219e00040068011005e1fac00c4001800200140da80130006003c0038009002e024c20881d300fe0c9c6c887631499000600281b50002093c00d80070012005c34a869b00ea05cc0494019803200cc00f401b8066001486781b501160044017801f0fd6003400cc03f005a0364034804318d63452009c0010026001400380090b0e0c6c0da801701261f042ff841129f5005e9d180da8027001401980010dc60a44038807300260a3c9c38003219e414c02580170f8e17fc05740178dc6005cb1a87750d8a035a00bc6e3051e1d9c61980928003000c00c800102aa003caa188e901ba007400b8967010a00cc001801901be000400b874100221fac0078005036a433cb1f8045005e01a401f802d01b2142c68a80f72339000600c800300021ddc00183ad0eb60d7c04d8092800300cc00c80250d36161c3468003075a01340139345029603540158021042a016400d8427005e015418e8401035a02b43ac8000804300cc34d868d1e9e13040a181130042442c3f7940a805700cc001804d268a0eb4015877d1e9e13040a385d90bae1744661402b8006085402c801b03b600ba00cc02b00320294001877905ce0c2400d80e5084e01540359509016500ae00c80250d1a1a6c06380810075006600187770092003c0aa824f00061de40d587390056006434a803b010a1d9201dc24f0fde2bbc02d402b80061de439c960e804b00cc00184b50012011401780251c1e1dcc06b80a500ba016400d8a4f063a052c0d680b71ce21474733402580060094530402781960392012c0090006009403b8027014a0c2402a806b0165009e0019379075900963448003096a14f200cc0250012000c0aa8a4f2a86383c00c87530eed006605280490032024c680928c8033006401e802f03a607c401f8915009e104404940198032024a012c0090006032400b871f22e61a9c3748755000600941738a60804b00cc03b8003008a01a40e98f21014215b405981b50075005e00187768013000c0078007019e005c25a800914b603ec41f835f07590026012800f0006005c3b88033019e002410a8003096a1c9c39a8e0f0022039405e962b06020eb400d8045231a09e4376842708521924027856707e201a400088c70a16))) (q (ReplayFast.packedGroup 4 0x433c0218581019a44ac00181e1011e02e431c8621002201a4022850b00da028c0c7806f024639bc40287fb133a39b448c87e71c1e03643c08065230e06dc02740078066001400181e10236003403480450002001c048802f0976003c483803f110a063c01685592406019402740078066001400181e1023617bc022800d00d2000405a93a3009e1ef4003803f189e00b407981b708ca00c2003c005000600340348001203e003c01680e91935000e0198039006a0114002800d00d2000401e800701d2024407980ed01de008c0168c79007e002403d85f10126045400886490006010c251809d100204ac2c7818702fe1d0c3434009800200140068007012201b40058092800f00cc01e806d008a001400680690002001c01f80090126002c209802f0232013a004c033000e00fc0c7802d007a00140068069008a142c00080a30976241c00488850086024c2d18115005e02343a38616800f00cc01e806d008a001400680690002003c06690cf0022024c02181730016001c01788ff02321bec02788e7067d003e0198005001a01a4022850b0002028c25d807b1202002402185f50c9e00a2004c8fd0946178c1588010800f00cc000856f0a164ec42ab84c70e82034c0bd88450edd000e019800500021eac94e8c510342029c0198c2c8003) (q (ReplayFast.packedGroup 2 0x4002800d014601a4022850b0006001c05c90cf0022188431c80430b02002405a90b70fd6036448c802c801300cc0028007019a44ac00181e1219e046c022800d00d200040178009007e0704119804f0016021c0a2807903a5002e0198051018202ec00a80630bae04a2004c033000200140068091000e) (ReplayFast.packedGroup 0 0x66)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40706 : (runProg 6 (evenMask 217) (s40706,get4 s40706 0) p40706).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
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
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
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
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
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
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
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
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 39] [40] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  intro h16 h30 h32 h64 h78 h84 h92 h96 h104 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s40706 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u64 Z3169 64),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u109 Z659 109),Z4815,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u92 Z1391 92),Z6112,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u107 Z2275 107),Z6946,(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨Z162,Z3464,Z162,Z162⟩,⟨Z959,(R (R (R Z5151 u32 32) u78 78) u96 96),Z959,Z959⟩,⟨Z1612,Z6330,Z1612,Z1612⟩,⟨(R u49 Z2496 49),(R (R Z7182 u16 16) u104 104),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z330,Z3683,Z330,Z330⟩,⟨Z1131,(R (R Z5468 u32 32) u96 96),Z1131,Z1131⟩,⟨(R Z1886 u104 104),Z6620,(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨Z2662,(R Z7374 u16 16),Z2662,Z2662⟩⟩,⟨⟨Z469,Z3885,Z469,Z469⟩,⟨Z1213,(R (R Z5762 u32 32) u96 96),Z1213,Z1213⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6802,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u113 Z2921 113),Z7608,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3263,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z753,(R (R (R Z4911 u32 32) u78 78) u96 96),Z753,Z753⟩,⟨(R (R u92 (R Z1465 u84 84) 92) u96 96),Z6160,(R (R u92 (R Z1465 u84 84) 92) u96 96),(R (R u92 (R Z1465 u84 84) 92) u96 96)⟩,⟨(R u109 Z2316 109),Z6977,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z194,Z3521,Z194,Z194⟩,⟨Z999,(R Z5233 u126 126),Z999,Z999⟩,⟨Z1731,(R Z6378 u104 104),Z1731,Z1731⟩,⟨(R u113 Z2518 113),Z7276,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z349,Z3737,Z349,Z349⟩,⟨Z1153,(R (R Z5542 u32 32) u96 96),Z1153,Z1153⟩,⟨Z1959,Z6702,Z1959,Z1959⟩,⟨(R u113 Z2725 113),(R Z7405 u104 104),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z505,(R Z4188 u78 78),Z505,Z505⟩,⟨Z1280,(R (R Z5782 u32 32) u96 96),Z1280,Z1280⟩,⟨Z2203,Z6858,Z2203,Z2203⟩,⟨Z2975,Z7678,Z2975,Z2975⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3353,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z827 u78 78) u96 96),(R (R (R Z5019 u32 32) u96 96) u126 126),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨(R Z1516 u94 94),Z6218,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2333 45),Z7028,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z262,Z3560,Z262,Z262⟩,⟨Z1078,(R (R (R Z5330 u32 32) u84 84) u96 96),Z1078,Z1078⟩,⟨Z1780,Z6430,Z1780,Z1780⟩,⟨(R u113 Z2550 113),(R Z7313 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z375 u16 16),Z3810,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1171,(R (R Z5612 u32 32) u96 96),Z1171,Z1171⟩,⟨(R Z1991 u104 104),Z6736,(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨Z2787,Z7432,Z2787,Z2787⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4516 u32 32) u96 96),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1307,Z5998,Z1307,Z1307⟩,⟨(R u107 Z2226 107),Z6889,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u107 Z3028 107)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3415,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z905,(R Z5096 u78 78),Z905,Z905⟩,⟨Z1572,(R (R Z6272 u16 16) u104 104),Z1572,Z1572⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7146 u104 104),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z296,Z3632,Z296,Z296⟩,⟨(R u30 Z1104 30),(R (R Z5388 u84 84) u126 126),(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨Z1849,Z6488,Z1849,Z1849⟩,⟨(R u113 Z2604 113),(R Z7335 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z402 u104 104),Z3848,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1188,(R (R Z5709 u32 32) u96 96),Z1188,Z1188⟩,⟨(R Z2043 u104 104),(R Z6776 u16 16),(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨Z2831,Z7504,Z2831,Z2831⟩⟩,⟨⟨Z596,(R (R Z4588 u32 32) u96 96),Z596,Z596⟩,⟨Z1343,Z6044,Z1343,Z1343⟩,⟨(R u43 Z2243 43),(R Z6924 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u92 Z3094 92)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3211,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z665 u78 78),(R (R Z4849 u32 32) u96 96),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u92 Z1395 92),Z6120,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u45 Z2297 45),Z6959,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z174,Z3489,Z174,Z174⟩,⟨Z980,(R (R (R Z5156 u32 32) u78 78) u96 96),Z980,Z980⟩,⟨Z1616,Z6338,Z1616,Z1616⟩,⟨(R u113 Z2506 113),Z7191,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z334,Z3691,Z334,Z334⟩,⟨Z1140,Z5475,Z1140,Z1140⟩,⟨Z1890,Z6638,Z1890,Z1890⟩,⟨(R Z2678 u84 84),(R Z7379 u16 16),(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨Z475,Z3889,Z475,Z475⟩,⟨(R (R Z1225 u32 32) u56 56),(R (R Z5767 u32 32) u96 96),(R (R Z1225 u32 32) u56 56),(R (R Z1225 u32 32) u56 56)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6812 u104 104),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u113 Z2937 113),(R Z7618 u104 104),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u64 Z3276 64),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z767,(R Z4946 u84 84),Z767,Z767⟩,⟨(R u30 Z1471 30),Z6174,(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u109 Z2321 109),Z6987,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3540,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1008,(R (R Z5248 u32 32) u96 96),Z1008,Z1008⟩,⟨Z1755,Z6388,Z1755,Z1755⟩,⟨Z2522,(R Z7294 u16 16),Z2522,Z2522⟩⟩,⟨⟨Z353,Z3759,Z353,Z353⟩,⟨Z1157,(R (R Z5546 u32 32) u96 96),Z1157,Z1157⟩,⟨Z1965,Z6718,Z1965,Z1965⟩,⟨Z2754,Z7411,Z2754,Z2754⟩⟩,⟨⟨Z509,(R (R Z4332 u32 32) u96 96),Z509,Z509⟩,⟨Z1286,Z5790,Z1286,Z1286⟩,⟨(R u43 Z2210 43),Z6865,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2987,(R Z7803 u104 104),Z2987,Z2987⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3373,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z5058 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u30 Z1526 30),(R Z6236 u16 16),(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R u45 Z2337 45),(R Z7047 u104 104),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z270,Z3575,Z270,Z270⟩,⟨Z1090,(R Z5346 u84 84),Z1090,Z1090⟩,⟨(R u43 Z1789 43),Z6442,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2554 113),(R Z7317 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z380,Z3816,Z380,Z380⟩,⟨Z1176,(R Z5641 u126 126),Z1176,Z1176⟩,⟨(R Z1995 u104 104),Z6743,(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨(R Z2809 u56 56),Z7464,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4560 u32 32) u96 96),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1315,(R Z6006 u104 104),Z1315,Z1315⟩,⟨(R u107 Z2230 107),(R Z6901 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u107 Z3037 107)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3433,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z926,(R (R Z5113 u78 78) u126 126),Z926,Z926⟩,⟨Z1586,(R Z6288 u16 16),Z1586,Z1586⟩,⟨(R Z2457 u16 16),Z7155,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z300,Z3641,Z300,Z300⟩,⟨(R u30 Z1109 30),Z5420,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z1858,(R Z6510 u104 104),Z1858,Z1858⟩,⟨(R u113 Z2614 113),(R Z7339 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z406,Z3859,Z406,Z406⟩,⟨Z1192,(R (R Z5714 u32 32) u96 96),Z1192,Z1192⟩,⟨Z2048,Z6781,Z2048,Z2048⟩,⟨(R u120 Z2870 120),Z7541,(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R u92 Z603 92),Z4745,(R u92 Z603 92),(R u92 Z603 92)⟩,⟨Z1353,Z6058,Z1353,Z1353⟩,⟨(R u43 Z2247 43),(R Z6928 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u64 Z3220 64),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z693 u16 16),(R (R Z4862 u32 32) u96 96),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u92 Z1443 92),Z6140,(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R u45 Z2308 45),(R Z6965 u104 104),(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z182,Z3496,Z182,Z182⟩,⟨(R Z985 u84 84),(R (R Z5181 u78 78) u126 126),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1620 u96 96),Z6350,(R Z1620 u96 96),(R Z1620 u96 96)⟩,⟨(R u113 Z2510 113),Z7215,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z341,Z3712,Z341,Z341⟩,⟨(R Z1145 u94 94),Z5521,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R u109 Z1925 109),(R Z6666 u104 104),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2694 49),(R (R Z7386 u16 16) u104 104),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z484,(R (R Z4082 u32 32) u96 96),Z484,Z484⟩,⟨(R u120 Z1231 120),(R (R (R Z5772 u32 32) u96 96) u126 126),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z2177,Z6821,Z2177,Z2177⟩,⟨Z2958,(R Z7661 u104 104),Z2958,Z2958⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3320,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z775,(R (R Z4992 u32 32) u96 96),Z775,Z775⟩,⟨Z1505,Z6186,Z1505,Z1505⟩,⟨(R u109 Z2325 109),(R Z7016 u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u65 Z231 65),Z3547,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1065,(R (R Z5269 u32 32) u96 96),Z1065,Z1065⟩,⟨Z1770,Z6396,Z1770,Z1770⟩,⟨(R u49 Z2526 49),(R Z7300 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z359,Z3763,Z359,Z359⟩,⟨Z1161,(R Z5575 u126 126),Z1161,Z1161⟩,⟨Z1975,(R Z6725 u104 104),Z1975,Z1975⟩,⟨(R Z2760 u56 56),Z7418,(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4384 u32 32) u96 96),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1293,(R Z5968 u16 16),Z1293,Z1293⟩,⟨(R u43 Z2214 43),(R Z6872 u104 104),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2994 u126 126),(R Z7833 u104 104),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3380,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z5077 u78 78) u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u30 Z1536 30),(R Z6244 u16 16),(R u30 Z1536 30),(R u30 Z1536 30)⟩,⟨(R u109 Z2357 109),(R Z7056 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z277,Z3599,Z277,Z277⟩,⟨Z1095,(R (R (R Z5374 u32 32) u84 84) u96 96),Z1095,Z1095⟩,⟨(R u107 Z1827 107),Z6468,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2558 113),(R Z7324 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z385,Z3821,Z385,Z385⟩,⟨Z1180,(R (R Z5664 u32 32) u96 96),Z1180,Z1180⟩,⟨Z2008,(R Z6765 u16 16),Z2008,Z2008⟩,⟨(R u120 Z2817 120),(R Z7475 u104 104),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R Z4568 u32 32) u96 96),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u30 Z1325 30),Z6012,(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨(R u107 Z2235 107),(R Z6911 u104 104),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u107 Z3045 107)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3439,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z931 u84 84),(R Z5127 u78 78),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1590,Z6300,Z1590,Z1590⟩,⟨(R Z2484 u128 128),Z7163,(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨Z308,Z3656,Z308,Z308⟩,⟨(R u30 Z1113 30),(R Z5441 u126 126),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z1866,Z6526,Z1866,Z1866⟩,⟨Z2628,(R Z7346 u16 16),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z434 65),Z3866,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1196,(R (R Z5753 u32 32) u96 96),Z1196,Z1196⟩,⟨Z2054,Z6788,Z2054,Z2054⟩,⟨(R (R u120 Z2888 120) u128 128),Z7558,(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩,⟨⟨Z609,(R (R (R Z4789 u32 32) u84 84) u96 96),Z609,Z609⟩,⟨(R Z1381 u28 28),(R Z6078 u104 104),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u43 Z2251 43),Z6934,(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3258 u128 128),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z748 u16 16),(R (R Z4867 u32 32) u96 96),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R u92 (R Z1461 u84 84) 92) u96 96),Z6152,(R (R u92 (R Z1461 u84 84) 92) u96 96),(R (R u92 (R Z1461 u84 84) 92) u96 96)⟩,⟨(R u45 Z2312 45),Z6969,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R Z190 u84 84),Z3503,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z992,Z5214,Z992,Z992⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6360,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2514 113),Z7234,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z345,Z3719,Z345,Z345⟩,⟨Z1149,Z5531,Z1149,Z1149⟩,⟨Z1943,Z6682,Z1943,Z1943⟩,⟨(R u113 Z2714 113),(R Z7392 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z495,(R (R (R Z4151 u32 32) u78 78) u96 96),Z495,Z495⟩,⟨Z1254,(R (R (R Z5777 u32 32) u96 96) u126 126),Z1254,Z1254⟩,⟨Z2196,Z6825,Z2196,Z2196⟩,⟨Z2965,Z7669,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3326,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z812,(R (R Z5014 u32 32) u96 96),Z812,Z812⟩,⟨Z1510,Z6204,Z1510,Z1510⟩,⟨Z2329,(R Z7023 u104 104),Z2329,Z2329⟩⟩,⟨⟨(R u65 Z239 65),Z3553,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1071,(R (R Z5274 u32 32) u96 96),Z1071,Z1071⟩,⟨Z1774,Z6418,Z1774,Z1774⟩,⟨(R u49 Z2530 49),(R Z7304 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z366,Z3773,Z366,Z366⟩,⟨Z1165,(R (R Z5608 u32 32) u96 96),Z1165,Z1165⟩,⟨Z1987,(R Z6732 u16 16),Z1987,Z1987⟩,⟨(R u120 Z2773 120),Z7427,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u107 Z542 107),Z4440,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1302,Z5976,Z1302,Z1302⟩,⟨(R u43 Z2222 43),Z6879,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R Z2998 u126 126)⟩⟩,⟨⟨⟨Z87,Z3394,Z87,Z87⟩,⟨Z894,(R Z5089 u78 78),Z894,Z894⟩,⟨(R (R u30 Z1540 30) u32 32),(R Z6252 u16 16),(R (R u30 Z1540 30) u32 32),(R (R u30 Z1540 30) u32 32)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7063 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z289,Z3604,Z289,Z289⟩,⟨Z1099,(R (R (R Z5379 u32 32) u84 84) u96 96),Z1099,Z1099⟩,⟨Z1837,Z6478,Z1837,Z1837⟩,⟨(R u49 Z2579 49),(R Z7328 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z393,Z3830,Z393,Z393⟩,⟨Z1184,(R (R Z5669 u32 32) u96 96),Z1184,Z1184⟩,⟨Z2021,(R Z6771 u16 16),Z2021,Z2021⟩,⟨(R u120 Z2821 120),Z7480,(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R Z4580 u32 32) u96 96),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u92 Z1336 92),Z6034,(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u107 Z2239 107),(R Z6918 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R Z3076 u28 28)⟩⟩,⟨⟨⟨Z158,Z3458,Z158,Z158⟩,⟨Z936,(R Z5142 u78 78),Z936,Z936⟩,⟨(R Z1596 u32 32),Z6318,(R Z1596 u32 32),(R Z1596 u32 32)⟩,⟨(R u49 Z2491 49),(R Z7175 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z321,Z3674,Z321,Z321⟩,⟨Z1124,(R (R Z5464 u32 32) u96 96),Z1124,Z1124⟩,⟨Z1879,Z6610,Z1879,Z1879⟩,⟨(R Z2653 u56 56),(R Z7350 u16 16),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨(R u65 Z449 65),Z3881,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1201,(R (R Z5758 u32 32) u96 96),Z1201,Z1201⟩,⟨Z2062,Z6794,Z2062,Z2062⟩,⟨(R (R u120 (R Z2892 u104 104) 120) u128 128),(R Z7572 u104 104),(R (R u120 (R Z2892 u104 104) 120) u128 128),(R (R u120 (R Z2892 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u45 Z622 45),(R Z4793 u84 84),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u92 Z1387 92),Z6094,(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u107 Z2271 107),Z6941,(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R Z3153 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u64 (R u30 Z3171 30) 64),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u109 Z660 109),(R (R Z4816 u32 32) u96 96),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u92 Z1392 92),Z6114,(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u107 Z2276 107),(R Z6953 u104 104),(R u107 Z2276 107),(R u107 Z2276 107)⟩⟩,⟨⟨Z164,Z3465,Z164,Z164⟩,⟨Z960,(R (R (R Z5152 u32 32) u78 78) u96 96),Z960,Z960⟩,⟨Z1613,Z6332,Z1613,Z1613⟩,⟨(R u49 Z2499 49),(R Z7183 u16 16),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z331,Z3684,Z331,Z331⟩,⟨Z1133,(R (R Z5470 u32 32) u96 96),Z1133,Z1133⟩,⟨Z1887,Z6624,Z1887,Z1887⟩,⟨(R u120 Z2665 120),(R Z7375 u16 16),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨Z471,Z3886,Z471,Z471⟩,⟨(R Z1222 u32 32),(R (R Z5763 u32 32) u96 96),(R Z1222 u32 32),(R Z1222 u32 32)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6803,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u113 Z2924 113),(R Z7612 u104 104),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u64 Z3265 64),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z755,(R (R Z4927 u32 32) u96 96),Z755,Z755⟩,⟨Z1466,Z6162,Z1466,Z1466⟩,⟨(R u109 Z2317 109),Z6978,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3522,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1001,Z5234,Z1001,Z1001⟩,⟨Z1742,Z6382,Z1742,Z1742⟩,⟨(R u113 Z2519 113),(R Z7280 u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z350,Z3741,Z350,Z350⟩,⟨Z1154,(R (R Z5543 u32 32) u96 96),Z1154,Z1154⟩,⟨Z1961,Z6713,Z1961,Z1961⟩,⟨(R u113 Z2726 113),Z7406,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4214 u32 32) u96 96),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1281,(R (R (R Z5786 u32 32) u96 96) u126 126),Z1281,Z1281⟩,⟨Z2204,Z6859,Z2204,Z2204⟩,⟨Z2976,Z7683,Z2976,Z2976⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3355,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z828 u96 96),(R (R Z5020 u32 32) u96 96),(R Z828 u96 96),(R Z828 u96 96)⟩,⟨(R Z1517 u94 94),Z6222,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2334 45),Z7029,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z263,Z3561,Z263,Z263⟩,⟨Z1082,(R Z5332 u84 84),Z1082,Z1082⟩,⟨Z1781,Z6434,Z1781,Z1781⟩,⟨(R u113 Z2551 113),(R (R Z7314 u16 16) u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3811,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1172,(R (R Z5614 u32 32) u96 96),Z1172,Z1172⟩,⟨(R Z1992 u104 104),Z6737,(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨Z2801,Z7442,Z2801,Z2801⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4554 u32 32) u96 96),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u30 Z1312 30),Z6000,(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨(R u107 Z2227 107),Z6893,(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u107 Z3031 107)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3417,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z906,(R Z5101 u78 78),Z906,Z906⟩,⟨Z1583,(R Z6278 u16 16),Z1583,Z1583⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7148,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R Z297 u78 78),Z3635,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1105,(R (R Z5406 u84 84) u126 126),Z1105,Z1105⟩,⟨Z1850,Z6502,Z1850,Z1850⟩,⟨(R u113 Z2605 113),(R Z7336 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z403 u104 104),Z3849,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨Z1189,(R (R Z5710 u32 32) u96 96),Z1189,Z1189⟩,⟨(R Z2044 u104 104),(R Z6777 u16 16),(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨Z2833,(R Z7506 u104 104),Z2833,Z2833⟩⟩,⟨⟨(R u92 Z597 92),Z4654,(R u92 Z597 92),(R u92 Z597 92)⟩,⟨(R u92 Z1347 92),Z6050,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u43 Z2244 43),(R Z6925 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u92 Z3098 92)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u64 Z3213 64),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z676,(R (R Z4859 u32 32) u96 96),Z676,Z676⟩,⟨Z1397,Z6124,Z1397,Z1397⟩,⟨(R u45 Z2299 45),Z6960,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z176,Z3491,Z176,Z176⟩,⟨Z981,(R Z5159 u78 78),Z981,Z981⟩,⟨Z1617,Z6340,Z1617,Z1617⟩,⟨(R u113 Z2507 113),Z7195,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z335,Z3707,Z335,Z335⟩,⟨(R Z1142 u94 94),Z5487,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u45 Z1892 45),Z6642,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2681,(R (R Z7383 u16 16) u104 104),Z2681,Z2681⟩⟩,⟨⟨Z478,Z3890,Z478,Z478⟩,⟨(R (R Z1226 u32 32) u56 56),(R (R Z5768 u32 32) u96 96),(R (R Z1226 u32 32) u56 56),(R (R Z1226 u32 32) u56 56)⟩,⟨Z2155,Z6813,Z2155,Z2155⟩,⟨Z2942,(R Z7619 u104 104),Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u64 (R (R Z3289 u32 32) u56 56) 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z772,(R (R Z4956 u32 32) u96 96),Z772,Z772⟩,⟨Z1477,Z6178,Z1477,Z1477⟩,⟨(R u109 Z2322 109),(R Z7010 u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u65 Z225 65),Z3543,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1042,(R (R Z5258 u32 32) u96 96),Z1042,Z1042⟩,⟨Z1756,Z6390,Z1756,Z1756⟩,⟨(R u49 Z2523 49),(R Z7295 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z354,Z3760,Z354,Z354⟩,⟨Z1158,(R (R Z5548 u32 32) u96 96),Z1158,Z1158⟩,⟨Z1966,Z6719,Z1966,Z1966⟩,⟨(R Z2756 u56 56),Z7412,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R Z510 u78 78),Z4378,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1287,Z5867,Z1287,Z1287⟩,⟨(R u43 Z2211 43),(R Z6869 u104 104),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z2988,(R Z7806 u104 104),Z2988,Z2988⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3375,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z5063 u32 32) u78 78) u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u30 Z1527 30),(R Z6238 u16 16),(R u30 Z1527 30),(R u30 Z1527 30)⟩,⟨(R u45 Z2338 45),(R Z7053 u16 16),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z272,Z3578,Z272,Z272⟩,⟨Z1091,(R (R (R Z5353 u32 32) u84 84) u96 96),Z1091,Z1091⟩,⟨(R u107 Z1815 107),Z6452,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2555 113),(R Z7318 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z381,Z3817,Z381,Z381⟩,⟨Z1177,(R (R Z5653 u32 32) u96 96),Z1177,Z1177⟩,⟨Z1996,Z6745,Z1996,Z1996⟩,⟨(R Z2810 u56 56),Z7469,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z559,(R (R Z4562 u32 32) u96 96),Z559,Z559⟩,⟨Z1316,(R Z6007 u104 104),Z1316,Z1316⟩,⟨(R u107 Z2232 107),Z6904,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u107 Z3041 107)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3434,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z927,(R Z5116 u78 78),Z927,Z927⟩,⟨Z1587,Z6294,Z1587,Z1587⟩,⟨Z2474,(R Z7158 u104 104),Z2474,Z2474⟩⟩,⟨⟨Z303,Z3652,Z303,Z303⟩,⟨(R u30 Z1110 30),(R (R Z5421 u32 32) u96 96),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z1859,Z6514,Z1859,Z1859⟩,⟨(R u113 Z2616 113),(R Z7340 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3860,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1193,(R (R (R Z5715 u32 32) u96 96) u126 126),Z1193,Z1193⟩,⟨Z2050,Z6785,Z2050,Z2050⟩,⟨(R u120 Z2873 120),Z7542,(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R u92 Z605 92),Z4746,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R Z1358 u94 94),Z6070,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u43 Z2248 43),(R Z6930 u16 16),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3237,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z724,(R (R Z4863 u32 32) u96 96),Z724,Z724⟩,⟨(R u92 Z1449 92),Z6142,(R u92 Z1449 92),(R u92 Z1449 92)⟩,⟨(R u45 Z2309 45),Z6966,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z185,Z3498,Z185,Z185⟩,⟨(R Z986 u84 84),(R (R (R Z5198 u32 32) u84 84) u96 96),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1621 u96 96),Z6352,(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R u113 Z2511 113),Z7220,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z342,Z3715,Z342,Z342⟩,⟨(R Z1146 u94 94),(R (R Z5522 u32 32) u96 96),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u109 Z1930 109),Z6674,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2708 113),(R Z7388 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z485,(R (R Z4084 u32 32) u96 96),Z485,Z485⟩,⟨(R u120 Z1237 120),(R (R Z5773 u32 32) u96 96),(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨Z2178,Z6822,Z2178,Z2178⟩,⟨Z2959,Z7662,Z2959,Z2959⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3321,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z776,(R (R Z5002 u32 32) u96 96),Z776,Z776⟩,⟨Z1506,Z6188,Z1506,Z1506⟩,⟨(R u109 Z2326 109),Z7017,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3548,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1067,(R (R Z5270 u32 32) u96 96),Z1067,Z1067⟩,⟨Z1771,Z6402,Z1771,Z1771⟩,⟨(R u49 Z2527 49),(R (R Z7301 u16 16) u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z360,Z3764,Z360,Z360⟩,⟨Z1162,(R Z5586 u126 126),Z1162,Z1162⟩,⟨Z1976,Z6726,Z1976,Z1976⟩,⟨(R u120 Z2763 120),Z7419,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4415 u126 126),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1296,Z5970,Z1296,Z1296⟩,⟨(R u43 Z2216 43),Z6874,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R Z2995 u126 126),(R Z7837 u104 104),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3388,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R (R (R Z5078 u32 32) u78 78) u84 84) u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u30 Z1537 30),(R Z6246 u16 16),(R u30 Z1537 30),(R u30 Z1537 30)⟩,⟨(R u109 Z2360 109),(R Z7057 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z283,Z3601,Z283,Z283⟩,⟨Z1096,(R (R (R Z5375 u32 32) u84 84) u96 96),Z1096,Z1096⟩,⟨(R u107 Z1828 107),(R Z6469 u104 104),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2574,(R Z7325 u16 16),Z2574,Z2574⟩⟩,⟨⟨Z387,Z3822,Z387,Z387⟩,⟨Z1181,(R (R Z5665 u32 32) u96 96),Z1181,Z1181⟩,⟨Z2017,(R Z6766 u16 16),Z2017,Z2017⟩,⟨(R u120 Z2818 120),(R Z7476 u104 104),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4570 u32 32) u96 96),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u30 Z1326 30),Z6014,(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨(R u107 Z2236 107),Z6912,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3047⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3451,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z932 u84 84),(R (R (R Z5128 u32 32) u78 78) u96 96),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1591,Z6302,Z1591,Z1591⟩,⟨(R (R Z2485 u104 104) u128 128),Z7164,(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩⟩,⟨⟨Z309,Z3660,Z309,Z309⟩,⟨Z1114,(R (R Z5444 u32 32) u96 96),Z1114,Z1114⟩,⟨Z1873,Z6604,Z1873,Z1873⟩,⟨Z2648,(R (R Z7347 u16 16) u104 104),Z2648,Z2648⟩⟩,⟨⟨(R u65 Z437 65),Z3868,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1197,(R (R Z5754 u32 32) u96 96),Z1197,Z1197⟩,⟨Z2056,Z6789,Z2056,Z2056⟩,⟨(R u120 (R Z2889 u104 104) 120),Z7562,(R u120 (R Z2889 u104 104) 120),(R u120 (R Z2889 u104 104) 120)⟩⟩,⟨⟨(R u92 Z610 92),(R Z4790 u84 84),(R u92 Z610 92),(R u92 Z610 92)⟩,⟨(R Z1382 u28 28),Z6084,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u43 Z2252 43),Z6935,(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3260 u128 128),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z749 u16 16),Z4868,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R u92 Z1462 92) u96 96),Z6154,(R (R u92 Z1462 92) u96 96),(R (R u92 Z1462 92) u96 96)⟩,⟨(R u109 Z2313 109),Z6974,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R Z191 u84 84),Z3506,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z993,Z5223,Z993,Z993⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6370,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2515 113),Z7246,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z346,Z3724,Z346,Z346⟩,⟨Z1150,(R (R Z5532 u32 32) u96 96),Z1150,Z1150⟩,⟨Z1950,Z6684,Z1950,Z1950⟩,⟨(R u113 Z2718 113),(R Z7393 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z499,(R (R (R Z4152 u32 32) u78 78) u96 96),Z499,Z499⟩,⟨Z1275,(R (R Z5778 u32 32) u96 96),Z1275,Z1275⟩,⟨Z2197,(R Z6833 u104 104),Z2197,Z2197⟩,⟨Z2968,(R Z7673 u104 104),Z2968,Z2968⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3328,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z821,(R (R Z5015 u32 32) u96 96),Z821,Z821⟩,⟨(R Z1513 u94 94),Z6206,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2330 45),(R Z7024 u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z244,Z3555,Z244,Z244⟩,⟨Z1072,(R (R (R Z5275 u32 32) u96 96) u126 126),Z1072,Z1072⟩,⟨Z1775,Z6420,Z1775,Z1775⟩,⟨(R u49 Z2531 49),(R Z7307 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z369,Z3795,Z369,Z369⟩,⟨Z1166,(R (R Z5609 u32 32) u96 96),Z1166,Z1166⟩,⟨Z1988,Z6733,Z1988,Z1988⟩,⟨(R u120 Z2776 120),(R Z7428 u104 104),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4474 u32 32) u96 96),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1304,Z5978,Z1304,Z1304⟩,⟨(R u43 Z2223 43),(R Z6885 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u43 Z3005 43)⟩⟩,⟨⟨⟨Z88,Z3395,Z88,Z88⟩,⟨Z898,(R Z5090 u78 78),Z898,Z898⟩,⟨(R (R u30 Z1541 30) u32 32),(R Z6262 u16 16),(R (R u30 Z1541 30) u32 32),(R (R u30 Z1541 30) u32 32)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7064 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z292,Z3606,Z292,Z292⟩,⟨(R u30 Z1100 30),(R (R (R (R Z5380 u32 32) u84 84) u96 96) u126 126),(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z1840,Z6480,Z1840,Z1840⟩,⟨(R u49 Z2588 49),(R Z7329 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z396,Z3842,Z396,Z396⟩,⟨Z1185,(R (R (R Z5670 u32 32) u96 96) u126 126),Z1185,Z1185⟩,⟨Z2022,(R (R Z6773 u16 16) u104 104),Z2022,Z2022⟩,⟨(R u120 Z2822 120),Z7484,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (R (R Z4582 u32 32) u96 96) u126 126),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u92 Z1337 92),(R Z6038 u16 16),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u107 Z2240 107),(R Z6919 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u92 Z3082 92)⟩⟩,⟨⟨⟨Z159,Z3460,Z159,Z159⟩,⟨Z941,(R (R (R Z5148 u32 32) u78 78) u96 96),Z941,Z941⟩,⟨Z1609,Z6320,Z1609,Z1609⟩,⟨(R u49 Z2492 49),(R Z7176 u16 16),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z323,Z3675,Z323,Z323⟩,⟨Z1125,(R (R Z5465 u32 32) u96 96),Z1125,Z1125⟩,⟨Z1883,Z6612,Z1883,Z1883⟩,⟨(R Z2654 u56 56),(R Z7351 u16 16),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z455,Z3882,Z455,Z455⟩,⟨Z1202,(R (R (R Z5759 u32 32) u96 96) u126 126),Z1202,Z1202⟩,⟨Z2064,Z6798,Z2064,Z2064⟩,⟨Z2893,Z7573,Z2893,Z2893⟩⟩,⟨⟨(R u45 Z628 45),(R Z4794 u84 84),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u92 Z1388 92),Z6102,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u107 Z2272 107),Z6942,(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u64 (R u30 Z3162 30) 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u64 (R u30 Z3173 30) 64),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u109 Z663 109),(R (R Z4828 u32 32) u96 96),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u92 Z1393 92),Z6116,(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u107 Z2277 107),Z6954,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z165,Z3467,Z165,Z165⟩,⟨Z962,(R (R (R Z5154 u32 32) u78 78) u96 96),Z962,Z962⟩,⟨Z1614,Z6334,Z1614,Z1614⟩,⟨(R u49 Z2502 49),(R Z7184 u16 16),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z332,Z3686,Z332,Z332⟩,⟨Z1134,(R (R (R Z5471 u32 32) u96 96) u126 126),Z1134,Z1134⟩,⟨(R Z1888 u104 104),(R Z6630 u104 104),(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨(R u120 Z2666 120),(R (R Z7377 u16 16) u104 104),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z472,Z3887,Z472,Z472⟩,⟨(R (R Z1223 u32 32) u56 56),(R (R Z5765 u32 32) u96 96),(R (R Z1223 u32 32) u56 56),(R (R Z1223 u32 32) u56 56)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6806,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u113 Z2928 113),Z7613,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u64 Z3267 64),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z758,(R (R (R Z4942 u32 32) u84 84) u96 96),Z758,Z758⟩,⟨(R u30 Z1467 30),(R Z6170 u16 16),(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u109 Z2319 109),Z6979,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3524,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1002,(R (R Z5237 u32 32) u96 96),Z1002,Z1002⟩,⟨Z1748,Z6384,Z1748,Z1748⟩,⟨(R u113 Z2520 113),(R Z7281 u104 104),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z351,Z3756,Z351,Z351⟩,⟨Z1155,(R (R Z5544 u32 32) u96 96),Z1155,Z1155⟩,⟨Z1962,(R Z6715 u16 16),Z1962,Z1962⟩,⟨Z2731,Z7407,Z2731,Z2731⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4216 u32 32) u96 96),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1283,(R (R Z5787 u32 32) u96 96),Z1283,Z1283⟩,⟨Z2205,(R Z6863 u104 104),Z2205,Z2205⟩,⟨Z2982,(R Z7797 u104 104),Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3357,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z829 u78 78) u96 96),Z5023,(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨Z1518,Z6226,Z1518,Z1518⟩,⟨(R u45 Z2335 45),Z7032,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z267,Z3572,Z267,Z267⟩,⟨Z1083,(R (R (R Z5342 u32 32) u84 84) u96 96),Z1083,Z1083⟩,⟨Z1782,Z6438,Z1782,Z1782⟩,⟨(R u113 Z2552 113),(R Z7315 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3813,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1173,(R (R (R Z5615 u32 32) u96 96) u126 126),Z1173,Z1173⟩,⟨(R Z1993 u104 104),Z6741,(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨Z2804,(R Z7462 u104 104),Z2804,Z2804⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4556 u32 32) u96 96),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u30 Z1313 30),Z6002,(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨(R u107 Z2228 107),(R Z6895 u104 104),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u107 Z3033 107)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3418,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z907,(R (R (R Z5105 u32 32) u78 78) u96 96),Z907,Z907⟩,⟨Z1584,(R Z6280 u16 16),Z1584,Z1584⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7152 u104 104),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R Z298 u78 78),Z3637,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u30 Z1106 30),(R (R Z5415 u84 84) u126 126),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨Z1853,Z6504,Z1853,Z1853⟩,⟨(R u113 Z2612 113),(R (R Z7337 u16 16) u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z404 u104 104),Z3854,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨Z1190,(R (R Z5711 u32 32) u96 96),Z1190,Z1190⟩,⟨(R Z2046 u104 104),Z6779,(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨Z2839,Z7507,Z2839,Z2839⟩⟩,⟨⟨(R u92 Z599 92),(R (R Z4741 u32 32) u96 96),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u92 Z1348 92),Z6054,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u43 Z2245 43),(R (R Z6926 u16 16) u104 104),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u64 Z3216 64),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u30 Z677 30),(R (R Z4860 u32 32) u96 96),(R u30 Z677 30),(R u30 Z677 30)⟩,⟨Z1412,Z6126,Z1412,Z1412⟩,⟨(R u45 Z2301 45),Z6963,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z178,Z3493,Z178,Z178⟩,⟨(R Z983 u84 84),(R (R Z5163 u78 78) u126 126),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1618,Z6342,Z1618,Z1618⟩,⟨(R u113 Z2508 113),Z7200,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z336,Z3708,Z336,Z336⟩,⟨(R Z1143 u94 94),(R (R Z5511 u32 32) u96 96),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u109 Z1918 109),Z6646,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2682 49),(R (R Z7384 u16 16) u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z480,(R (R Z4010 u32 32) u96 96),Z480,Z480⟩,⟨(R (R Z1227 u32 32) u56 56),(R (R Z5769 u32 32) u96 96),(R (R Z1227 u32 32) u56 56),(R (R Z1227 u32 32) u56 56)⟩,⟨Z2175,Z6814,Z2175,Z2175⟩,⟨Z2946,Z7623,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u64 (R (R Z3290 u32 32) u56 56) 64),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z773,(R (R Z4969 u32 32) u96 96),Z773,Z773⟩,⟨Z1503,Z6180,Z1503,Z1503⟩,⟨(R u109 Z2323 109),Z7011,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3545,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1063,Z5267,Z1063,Z1063⟩,⟨Z1768,Z6392,Z1768,Z1768⟩,⟨(R u49 Z2524 49),(R Z7296 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z356,Z3761,Z356,Z356⟩,⟨Z1159,(R (R (R Z5549 u32 32) u96 96) u126 126),Z1159,Z1159⟩,⟨Z1967,Z6723,Z1967,Z1967⟩,⟨(R Z2757 u56 56),Z7415,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4382 u32 32) u96 96),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1290,Z5958,Z1290,Z1290⟩,⟨(R u43 Z2212 43),(R Z6870 u104 104),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2992,(R Z7821 u104 104),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3376,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z5074 u78 78) u84 84),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u30 Z1528 30),(R Z6240 u16 16),(R u30 Z1528 30),(R u30 Z1528 30)⟩,⟨(R u45 Z2339 45),(R Z7054 u16 16),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z273,Z3579,Z273,Z273⟩,⟨Z1093,(R (R (R Z5363 u32 32) u84 84) u96 96),Z1093,Z1093⟩,⟨(R u107 Z1818 107),Z6464,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2556 113),(R Z7320 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z382,Z3818,Z382,Z382⟩,⟨Z1178,Z5662,Z1178,Z1178⟩,⟨Z2003,(R Z6758 u104 104),Z2003,Z2003⟩,⟨(R u120 Z2815 120),Z7470,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z565,(R (R Z4564 u32 32) u96 96),Z565,Z565⟩,⟨Z1317,(R Z6008 u104 104),Z1317,Z1317⟩,⟨(R u107 Z2233 107),Z6905,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u107 Z3042 107)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3436,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z929,(R (R (R Z5117 u32 32) u78 78) u96 96),Z929,Z929⟩,⟨Z1588,Z6296,Z1588,Z1588⟩,⟨(R (R Z2482 u104 104) u128 128),(R Z7159 u104 104),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩⟩,⟨⟨Z304,Z3653,Z304,Z304⟩,⟨Z1111,Z5430,Z1111,Z1111⟩,⟨Z1862,Z6518,Z1862,Z1862⟩,⟨(R u113 Z2617 113),(R Z7341 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z411 1),Z3861,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1194,(R (R Z5716 u32 32) u96 96),Z1194,Z1194⟩,⟨Z2051,Z6786,Z2051,Z2051⟩,⟨(R u120 Z2879 120),(R Z7552 u104 104),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨(R u92 Z607 92),(R (R (R Z4758 u32 32) u78 78) u96 96),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1360,Z6072,Z1360,Z1360⟩,⟨(R u43 Z2249 43),Z6932,(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3252,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z746 u16 16),(R (R Z4865 u32 32) u96 96),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u92 Z1455 92),(R Z6145 u104 104),(R u92 Z1455 92),(R u92 Z1455 92)⟩,⟨(R u45 Z2310 45),Z6967,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R Z188 u84 84),Z3500,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z988,(R (R Z5206 u84 84) u126 126),Z988,Z988⟩,⟨(R Z1622 u96 96),Z6356,(R Z1622 u96 96),(R Z1622 u96 96)⟩,⟨(R u113 Z2512 113),Z7223,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z343,Z3716,Z343,Z343⟩,⟨(R Z1147 u94 94),Z5526,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u109 Z1931 109),Z6676,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2712 113),(R Z7389 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z488,(R (R (R Z4149 u32 32) u78 78) u96 96),Z488,Z488⟩,⟨(R u120 Z1243 120),(R (R Z5774 u32 32) u96 96),(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨Z2179,(R Z6823 u104 104),Z2179,Z2179⟩,⟨Z2962,(R Z7667 u104 104),Z2962,Z2962⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3322,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z808,(R (R Z5012 u32 32) u96 96),Z808,Z808⟩,⟨Z1507,Z6190,Z1507,Z1507⟩,⟨(R u109 Z2327 109),Z7018,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3550,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1068,(R (R Z5271 u32 32) u96 96),Z1068,Z1068⟩,⟨Z1772,Z6404,Z1772,Z1772⟩,⟨(R u49 Z2528 49),(R Z7302 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z363,Z3765,Z363,Z363⟩,⟨Z1163,(R (R Z5588 u32 32) u96 96),Z1163,Z1163⟩,⟨Z1979,Z6727,Z1979,Z1979⟩,⟨(R u120 Z2764 120),Z7420,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u43 Z530 43),(R (R Z4430 u32 32) u96 96),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1299,Z5972,Z1299,Z1299⟩,⟨(R u43 Z2218 43),Z6875,(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z2996⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3390,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5080 u78 78) u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u30 Z1538 30),(R Z6248 u16 16),(R u30 Z1538 30),(R u30 Z1538 30)⟩,⟨(R (R Z2381 u78 78) u126 126),(R Z7060 u16 16),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩⟩,⟨⟨Z285,Z3602,Z285,Z285⟩,⟨(R u30 Z1097 30),(R (R (R Z5376 u32 32) u84 84) u96 96),(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨(R u107 Z1830 107),(R Z6472 u104 104),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2575,(R (R Z7326 u16 16) u104 104),Z2575,Z2575⟩⟩,⟨⟨Z390,Z3823,Z390,Z390⟩,⟨Z1182,(R (R Z5666 u32 32) u96 96),Z1182,Z1182⟩,⟨Z2018,(R Z6767 u16 16),Z2018,Z2018⟩,⟨(R u120 Z2819 120),(R Z7477 u104 104),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R Z4572 u32 32) u96 96),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1327,Z6018,Z1327,Z1327⟩,⟨(R u107 Z2237 107),Z6913,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3052⟩⟩,⟨⟨⟨Z139,Z3452,Z139,Z139⟩,⟨(R Z933 u84 84),(R (R (R Z5138 u32 32) u78 78) u96 96),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1592,Z6304,Z1592,Z1592⟩,⟨(R (R Z2486 u104 104) u128 128),(R Z7173 u16 16),(R (R Z2486 u104 104) u128 128),(R (R Z2486 u104 104) u128 128)⟩⟩,⟨⟨Z310,Z3671,Z310,Z310⟩,⟨(R u30 Z1115 30),(R (R Z5454 u32 32) u96 96),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z1877,(R Z6605 u104 104),Z1877,Z1877⟩,⟨(R Z2650 u56 56),(R Z7348 u16 16),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨(R u65 Z440 65),Z3875,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1198,(R (R Z5755 u32 32) u96 96),Z1198,Z1198⟩,⟨Z2058,Z6790,Z2058,Z2058⟩,⟨(R (R u120 (R Z2890 u104 104) 120) u128 128),Z7570,(R (R u120 (R Z2890 u104 104) 120) u128 128),(R (R u120 (R Z2890 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u92 Z611 92),(R Z4791 u84 84),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R Z1383 u28 28),Z6086,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u107 Z2269 107),Z6938,(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3261 u128 128),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z750,Z4870,Z750,Z750⟩,⟨(R u92 (R Z1463 u84 84) 92),Z6156,(R u92 (R Z1463 u84 84) 92),(R u92 (R Z1463 u84 84) 92)⟩,⟨(R u109 Z2314 109),Z6975,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R Z192 u84 84),Z3517,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z995,Z5224,Z995,Z995⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6372,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2516 113),(R Z7266 u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z347,Z3733,Z347,Z347⟩,⟨Z1151,(R Z5540 u126 126),Z1151,Z1151⟩,⟨Z1955,Z6694,Z1955,Z1955⟩,⟨(R u113 Z2719 113),Z7399,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z500,(R (R Z4183 u78 78) u126 126),Z500,Z500⟩,⟨Z1276,(R (R Z5780 u32 32) u96 96),Z1276,Z1276⟩,⟨Z2201,Z6856,Z2201,Z2201⟩,⟨Z2970,(R Z7674 u104 104),Z2970,Z2970⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3339,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z824 u78 78) u96 96),(R (R Z5016 u32 32) u96 96),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨(R Z1514 u94 94),(R Z6210 u104 104),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2331 45),(R Z7025 u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z247,Z3557,Z247,Z247⟩,⟨Z1076,(R (R Z5276 u32 32) u96 96),Z1076,Z1076⟩,⟨Z1778,Z6422,Z1778,Z1778⟩,⟨(R u49 Z2532 49),(R Z7308 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z372,Z3799,Z372,Z372⟩,⟨Z1167,(R (R Z5610 u32 32) u96 96),Z1167,Z1167⟩,⟨Z1989,Z6734,Z1989,Z1989⟩,⟨Z2779,Z7429,Z2779,Z2779⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4476 u32 32) u96 96),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1305,Z5984,Z1305,Z1305⟩,⟨(R u43 Z2224 43),Z6886,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u43 Z3009 43)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3399,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z899,(R (R (R Z5092 u32 32) u78 78) u96 96),Z899,Z899⟩,⟨(R u30 Z1544 30),(R Z6264 u16 16),(R u30 Z1544 30),(R u30 Z1544 30)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7065 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R Z294 u78 78),Z3613,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1102,(R (R (R Z5381 u32 32) u84 84) u96 96),Z1102,Z1102⟩,⟨Z1841,Z6484,Z1841,Z1841⟩,⟨(R u113 Z2602 113),(R Z7330 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z400,Z3845,Z400,Z400⟩,⟨Z1186,(R (R Z5671 u32 32) u96 96),Z1186,Z1186⟩,⟨Z2038,(R Z6774 u16 16),Z2038,Z2038⟩,⟨(R u120 Z2823 120),Z7496,(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨Z593,(R (R (R Z4584 u32 32) u96 96) u126 126),Z593,Z593⟩,⟨Z1341,(R Z6040 u16 16),Z1341,Z1341⟩,⟨(R u107 Z2241 107),(R Z6920 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u92 Z3087 92)⟩⟩,⟨⟨⟨Z160,Z3462,Z160,Z160⟩,⟨Z957,(R (R (R Z5149 u32 32) u78 78) u96 96),Z957,Z957⟩,⟨Z1610,Z6322,Z1610,Z1610⟩,⟨(R u49 Z2493 49),(R Z7177 u16 16),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z328,Z3680,Z328,Z328⟩,⟨Z1127,(R (R Z5466 u32 32) u96 96),Z1127,Z1127⟩,⟨(R Z1884 u104 104),Z6616,(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨(R u120 Z2659 120),(R Z7372 u16 16),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨Z459,Z3883,Z459,Z459⟩,⟨Z1204,(R (R Z5760 u32 32) u96 96),Z1204,Z1204⟩,⟨Z2067,(R Z6800 u104 104),Z2067,Z2067⟩,⟨(R u49 Z2898 49),Z7574,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4803 u32 32) u96 96),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u92 Z1389 92),(R Z6108 u16 16),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u107 Z2273 107),Z6943,(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u30 Z3165 30)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u30 Z3176 30),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u109 Z664 109),(R (R Z4839 u32 32) u96 96),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u92 Z1394 92),Z6118,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u107 Z2278 107),Z6955,(R u107 Z2278 107),(R u107 Z2278 107)⟩⟩,⟨⟨Z172,Z3488,Z172,Z172⟩,⟨Z979,(R (R (R (R Z5155 u32 32) u78 78) u96 96) u126 126),Z979,Z979⟩,⟨Z1615,Z6336,Z1615,Z1615⟩,⟨(R u49 Z2505 49),(R Z7186 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z333,Z3688,Z333,Z333⟩,⟨Z1137,(R (R Z5472 u32 32) u96 96),Z1137,Z1137⟩,⟨(R Z1889 u104 104),Z6634,(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨(R u120 Z2671 120),(R Z7378 u16 16),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨Z474,Z3888,Z474,Z474⟩,⟨(R Z1224 u56 56),(R (R (R Z5766 u32 32) u96 96) u126 126),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6811,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u113 Z2934 113),Z7614,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u64 Z3270 64),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z761,(R Z4944 u84 84),Z761,Z761⟩,⟨(R u30 Z1468 30),(R Z6172 u16 16),(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u109 Z2320 109),Z6980,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3525,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1005,Z5247,Z1005,Z1005⟩,⟨Z1754,Z6386,Z1754,Z1754⟩,⟨(R u113 Z2521 113),(R Z7293 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z352,Z3758,Z352,Z352⟩,⟨Z1156,(R (R Z5545 u32 32) u96 96),Z1156,Z1156⟩,⟨Z1964,Z6716,Z1964,Z1964⟩,⟨Z2734,Z7408,Z2734,Z2734⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4330 u32 32) u96 96),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1284,(R (R (R Z5788 u32 32) u96 96) u126 126),Z1284,Z1284⟩,⟨Z2206,Z6864,Z2206,Z2206⟩,⟨Z2986,Z7798,Z2986,Z2986⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3372,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5024,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u30 Z1525 30),(R Z6234 u16 16),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u45 Z2336 45),(R Z7037 u16 16),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z268,Z3574,Z268,Z268⟩,⟨Z1089,(R Z5343 u84 84),Z1089,Z1089⟩,⟨Z1784,Z6440,Z1784,Z1784⟩,⟨(R u113 Z2553 113),(R Z7316 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z379 u16 16),Z3814,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1175,(R (R Z5616 u32 32) u96 96),Z1175,Z1175⟩,⟨Z1994,(R Z6742 u104 104),Z1994,Z1994⟩,⟨Z2807,Z7463,Z2807,Z2807⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4558 u32 32) u96 96),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u30 Z1314 30),(R Z6005 u104 104),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨(R u107 Z2229 107),Z6896,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u107 Z3035 107)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3432,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z908,(R Z5107 u78 78),Z908,Z908⟩,⟨Z1585,(R Z6284 u16 16),Z1585,Z1585⟩,⟨Z2435,Z7153,Z2435,Z2435⟩⟩,⟨⟨(R Z299 u78 78),Z3639,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1107,Z5418,Z1107,Z1107⟩,⟨Z1856,Z6506,Z1856,Z1856⟩,⟨(R u113 Z2613 113),(R Z7338 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z405 u104 104),Z3858,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1191,(R (R Z5712 u32 32) u96 96),Z1191,Z1191⟩,⟨(R Z2047 u104 104),Z6780,(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨(R u120 Z2867 120),Z7510,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z602,Z4742,Z602,Z602⟩,⟨(R u92 Z1349 92),Z6056,(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u43 Z2246 43),(R Z6927 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3105⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u64 Z3218 64),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u30 Z688 30),(R (R Z4861 u32 32) u96 96),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u92 Z1442 92),Z6138,(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u45 Z2306 45),Z6964,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z180,Z3495,Z180,Z180⟩,⟨(R Z984 u84 84),(R (R Z5170 u78 78) u126 126),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1619 u96 96),Z6344,(R Z1619 u96 96),(R Z1619 u96 96)⟩,⟨(R u113 Z2509 113),(R Z7209 u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z340,Z3710,Z340,Z340⟩,⟨Z1144,(R Z5519 u126 126),Z1144,Z1144⟩,⟨(R u109 Z1924 109),(R Z6658 u104 104),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2688 49),(R (R Z7385 u16 16) u104 104),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z483,(R (R Z4012 u32 32) u96 96),Z483,Z483⟩,⟨Z1230,(R (R Z5771 u32 32) u96 96),Z1230,Z1230⟩,⟨Z2176,Z6815,Z2176,Z2176⟩,⟨Z2952,Z7628,Z2952,Z2952⟩⟩⟩,⟨⟨⟨Z35,Z3318,Z35,Z35⟩,⟨Z774,(R (R Z4981 u32 32) u96 96),Z774,Z774⟩,⟨Z1504,Z6182,Z1504,Z1504⟩,⟨(R u109 Z2324 109),Z7012,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3546,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1064,(R (R Z5268 u32 32) u96 96),Z1064,Z1064⟩,⟨Z1769,Z6394,Z1769,Z1769⟩,⟨(R u49 Z2525 49),(R Z7299 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z357,Z3762,Z357,Z357⟩,⟨Z1160,(R (R Z5550 u32 32) u96 96),Z1160,Z1160⟩,⟨Z1969,Z6724,Z1969,Z1969⟩,⟨Z2759,(R Z7417 u104 104),Z2759,Z2759⟩⟩,⟨⟨Z512,(R (R Z4383 u32 32) u96 96),Z512,Z512⟩,⟨Z1292,Z5962,Z1292,Z1292⟩,⟨(R u43 Z2213 43),(R Z6871 u104 104),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2993 u126 126),Z7823,(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3378,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z5075 u78 78) u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u30 Z1529 30),(R Z6242 u16 16),(R u30 Z1529 30),(R u30 Z1529 30)⟩,⟨(R u109 Z2356 109),(R Z7055 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z276,Z3598,Z276,Z276⟩,⟨Z1094,(R (R (R Z5373 u32 32) u84 84) u96 96),Z1094,Z1094⟩,⟨(R u107 Z1819 107),Z6466,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2557 113),(R Z7321 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z384,Z3820,Z384,Z384⟩,⟨Z1179,(R (R Z5663 u32 32) u96 96),Z1179,Z1179⟩,⟨Z2006,(R Z6764 u16 16),Z2006,Z2006⟩,⟨(R u120 Z2816 120),(R Z7474 u104 104),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨Z567,(R (R Z4566 u32 32) u96 96),Z567,Z567⟩,⟨(R u30 Z1324 30),Z6010,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u107 Z2234 107),Z6910,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u107 Z3044 107)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3437,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z930 u84 84),(R Z5119 u78 78),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1589,Z6298,Z1589,Z1589⟩,⟨(R Z2483 u104 104),(R Z7161 u104 104),(R Z2483 u104 104),(R Z2483 u104 104)⟩⟩,⟨⟨Z307,Z3654,Z307,Z307⟩,⟨(R u30 Z1112 30),(R (R Z5433 u32 32) u96 96),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z1863,Z6522,Z1863,Z1863⟩,⟨Z2626,(R Z7345 u16 16),Z2626,Z2626⟩⟩,⟨⟨(R u1 Z414 1),Z3864,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1195,(R Z5741 u126 126),Z1195,Z1195⟩,⟨Z2053,(R Z6787 u104 104),Z2053,Z2053⟩,⟨(R (R u120 (R Z2887 u104 104) 120) u128 128),Z7557,(R (R u120 (R Z2887 u104 104) 120) u128 128),(R (R u120 (R Z2887 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u92 Z608 92),(R (R Z4774 u32 32) u96 96),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨Z1371,Z6074,Z1371,Z1371⟩,⟨(R u43 Z2250 43),Z6933,(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3255,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z747 u16 16),(R (R (R Z4866 u32 32) u96 96) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R u92 (R Z1460 u84 84) 92) u96 96),Z6150,(R (R u92 (R Z1460 u84 84) 92) u96 96),(R (R u92 (R Z1460 u84 84) 92) u96 96)⟩,⟨(R u45 Z2311 45),Z6968,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z189,Z3501,Z189,Z189⟩,⟨Z990,(R (R Z5212 u32 32) u96 96),Z990,Z990⟩,⟨(R Z1623 u96 96),Z6358,(R Z1623 u96 96),(R Z1623 u96 96)⟩,⟨(R u113 Z2513 113),Z7231,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z344,Z3718,Z344,Z344⟩,⟨Z1148,(R Z5530 u126 126),Z1148,Z1148⟩,⟨Z1939,Z6678,Z1939,Z1939⟩,⟨(R u113 Z2713 113),(R Z7390 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z489,(R (R (R Z4150 u32 32) u78 78) u96 96),Z489,Z489⟩,⟨(R (R Z1248 u84 84) u96 96),(R (R Z5776 u32 32) u96 96),(R (R Z1248 u84 84) u96 96),(R (R Z1248 u84 84) u96 96)⟩,⟨Z2180,Z6824,Z2180,Z2180⟩,⟨Z2963,Z7668,Z2963,Z2963⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3325,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z810,(R (R Z5013 u32 32) u96 96),Z810,Z810⟩,⟨Z1509,Z6202,Z1509,Z1509⟩,⟨(R u109 Z2328 109),(R Z7022 u104 104),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u65 Z237 65),Z3551,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1070,(R (R Z5272 u32 32) u96 96),Z1070,Z1070⟩,⟨Z1773,Z6406,Z1773,Z1773⟩,⟨(R u49 Z2529 49),(R Z7303 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z365,Z3769,Z365,Z365⟩,⟨Z1164,(R (R Z5598 u32 32) u96 96),Z1164,Z1164⟩,⟨Z1986,Z6731,Z1986,Z1986⟩,⟨(R u120 Z2772 120),Z7426,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4432 u32 32) u96 96),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1301,Z5974,Z1301,Z1301⟩,⟨(R u43 Z2219 43),Z6878,(R u43 Z2219 43),(R u43 Z2219 43)⟩,(R Z2997 u126 126)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3392,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z883,(R (R (R Z5086 u78 78) u84 84) u126 126),Z883,Z883⟩,⟨(R u30 Z1539 30),(R Z6250 u16 16),(R u30 Z1539 30),(R u30 Z1539 30)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7062 u16 16) u104 104),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z286,Z3603,Z286,Z286⟩,⟨Z1098,(R (R (R Z5377 u32 32) u84 84) u96 96),Z1098,Z1098⟩,⟨Z1833,Z6476,Z1833,Z1833⟩,⟨(R u49 Z2576 49),(R Z7327 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z391,Z3825,Z391,Z391⟩,⟨Z1183,(R (R Z5667 u32 32) u96 96),Z1183,Z1183⟩,⟨Z2020,(R Z6768 u16 16),Z2020,Z2020⟩,⟨(R u120 Z2820 120),Z7479,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R Z589 u28 28),(R (R Z4578 u32 32) u96 96),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u92 Z1335 92),Z6022,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u107 Z2238 107),(R Z6917 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u64 Z3063 64)⟩⟩,⟨⟨⟨Z141,Z3454,Z141,Z141⟩,⟨Z934,(R Z5140 u78 78),Z934,Z934⟩,⟨(R Z1594 u32 32),Z6306,(R Z1594 u32 32),(R Z1594 u32 32)⟩,⟨(R u49 Z2490 49),(R Z7174 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z320,Z3672,Z320,Z320⟩,⟨Z1122,Z5456,Z1122,Z1122⟩,⟨Z1878,(R Z6608 u104 104),Z1878,Z1878⟩,⟨(R Z2651 u56 56),(R Z7349 u16 16),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u65 Z446 65),Z3880,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1199,(R (R Z5756 u32 32) u96 96),Z1199,Z1199⟩,⟨Z2060,Z6793,Z2060,Z2060⟩,⟨(R (R u120 (R Z2891 u104 104) 120) u128 128),Z7571,(R (R u120 (R Z2891 u104 104) 120) u128 128),(R (R u120 (R Z2891 u104 104) 120) u128 128)⟩⟩,⟨⟨Z613,(R Z4792 u84 84),Z613,Z613⟩,⟨(R Z1385 u28 28),Z6088,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u107 Z2270 107),(R Z6940 u104 104),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3262 u128 128),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z752,(R Z4881 u126 126),Z752,Z752⟩,⟨(R (R u92 (R Z1464 u84 84) 92) u96 96),Z6158,(R (R u92 (R Z1464 u84 84) 92) u96 96),(R (R u92 (R Z1464 u84 84) 92) u96 96)⟩,⟨(R u109 Z2315 109),(R Z6976 u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R Z193 u84 84),Z3519,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z996,(R (R Z5225 u32 32) u96 96),Z996,Z996⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6374,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2517 113),(R Z7272 u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z348,Z3735,Z348,Z348⟩,⟨Z1152,Z5541,Z1152,Z1152⟩,⟨Z1956,Z6696,Z1956,Z1956⟩,⟨(R u113 Z2720 113),Z7403,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z501,(R (R Z4184 u78 78) u126 126),Z501,Z501⟩,⟨Z1279,(R (R (R Z5781 u32 32) u96 96) u126 126),Z1279,Z1279⟩,⟨Z2202,(R Z6857 u104 104),Z2202,Z2202⟩,⟨Z2971,(R Z7675 u104 104),Z2971,Z2971⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3351,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z826 u78 78) u96 96),(R (R Z5018 u32 32) u96 96),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨(R Z1515 u94 94),Z6214,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2332 45),Z7027,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z261,Z3559,Z261,Z261⟩,⟨Z1077,(R (R (R Z5317 u32 32) u84 84) u96 96),Z1077,Z1077⟩,⟨Z1779,(R Z6426 u104 104),Z1779,Z1779⟩,⟨(R u113 Z2549 113),(R Z7309 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z374 u16 16),Z3800,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1168,(R (R Z5611 u32 32) u96 96),Z1168,Z1168⟩,⟨(R Z1990 u104 104),Z6735,(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨(R Z2785 u126 126),Z7430,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4514 u32 32) u96 96),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1306,Z5986,Z1306,Z1306⟩,⟨(R u43 Z2225 43),Z6888,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u43 Z3018 43)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3412,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z904,(R Z5094 u78 78),Z904,Z904⟩,⟨(R (R u30 Z1545 30) u32 32),(R (R Z6270 u16 16) u104 104),(R (R u30 Z1545 30) u32 32),(R (R u30 Z1545 30) u32 32)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7112 u104 104),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R Z295 u78 78),Z3620,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u30 Z1103 30),(R Z5384 u84 84),(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z1847,Z6486,Z1847,Z1847⟩,⟨(R u113 Z2603 113),(R Z7332 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z401 u104 104),Z3847,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1187,(R (R Z5708 u32 32) u96 96),Z1187,Z1187⟩,⟨Z2041,(R Z6775 u16 16),Z2041,Z2041⟩,⟨Z2828,Z7497,Z2828,Z2828⟩⟩,⟨⟨(R u92 Z594 92),(R (R Z4586 u32 32) u96 96),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1342,Z6042,Z1342,Z1342⟩,⟨Z2242,(R Z6921 u16 16),Z2242,Z2242⟩,(R u92 Z3093 92)⟩⟩,⟨⟨⟨Z161,Z3463,Z161,Z161⟩,⟨Z958,(R (R (R Z5150 u32 32) u78 78) u96 96),Z958,Z958⟩,⟨Z1611,(R Z6328 u104 104),Z1611,Z1611⟩,⟨(R u49 Z2495 49),(R Z7180 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z329,Z3682,Z329,Z329⟩,⟨Z1128,(R (R Z5467 u32 32) u96 96),Z1128,Z1128⟩,⟨(R Z1885 u104 104),Z6618,(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨(R u120 Z2660 120),(R Z7373 u16 16),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z463,Z3884,Z463,Z463⟩,⟨Z1207,(R (R Z5761 u32 32) u96 96),Z1207,Z1207⟩,⟨(R Z2072 u56 56),Z6801,(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R u49 Z2902 49),Z7576,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u109 Z657 109),Z4805,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u92 Z1390 92),Z6110,(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u107 Z2274 107),Z6944,(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R u30 Z3167 30)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40706 ok40706)
