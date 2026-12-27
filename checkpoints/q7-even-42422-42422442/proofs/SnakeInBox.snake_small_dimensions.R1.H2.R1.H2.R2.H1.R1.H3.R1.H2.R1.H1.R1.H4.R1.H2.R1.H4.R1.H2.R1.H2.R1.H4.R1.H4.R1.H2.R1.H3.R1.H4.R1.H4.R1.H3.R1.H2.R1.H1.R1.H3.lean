import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s29299 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522833) (lf 57349) (lf 57349)) (node (lf 59926672416805) (lf 112155286634520) (lf 59926672416805) (lf 59926672416805)) (node (lf 117111478853765) (lf 950357387037261832) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676901) (lf 7674674288259443916838) (lf 15906676901) (lf 15906676901))) (node (node (lf 1138699) (lf 3391829) (lf 1138699) (lf 1138699)) (node (lf 3288719405) (lf 1117009263874179096) (lf 3288719405) (lf 3288719405)) (node (lf 14027432139) (lf 116012436029500) (lf 14027432139) (lf 14027432139)) (node (lf 130307900154029) (lf 9002866888664269963312) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1237015) (lf 13086556184) (lf 1237015) (lf 1237015)) (node (lf 101717107957927) (lf 900822184887795752) (lf 101717107957927) (lf 101717107957927)) (node (lf 696403) (lf 7674647250169005228040) (lf 696403) (lf 696403)) (node (lf 132507057660081) (lf 9003074085033454960744) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1026915284114751620) (lf 1116999922454822970) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 11658900736126696767532) (lf 8855392018564662329398) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 1810525) (lf 8707655917696434176020) (lf 1810525) (lf 1810525)) (lf 16980599027))) (node (node (node (lf 1335431) (lf 3211559) (lf 1335431) (lf 1335431)) (node (lf 1433647) (lf 819750793317302296) (lf 1433647) (lf 1433647)) (node (lf 57729796874309) (lf 950350791846445092) (lf 57729796874309) (lf 57729796874309)) (node (lf 1908841) (lf 7010555475006696325162) (lf 1908841) (lf 1908841))) (node (node (lf 1679533) (lf 3514795) (lf 1679533) (lf 1679533)) (node (lf 7583834161) (lf 1134993975837786142) (lf 7583834161) (lf 7583834161)) (node (lf 100949364644900102929465358) (lf 6051171642093026263048) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129856929839) (lf 8560226096787239862322) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1302683) (lf 131954482479128) (lf 1302683) (lf 1302683)) (node (lf 9076653869361651826838) (lf 1080976068271767592) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003002017000365523092) (lf 7674701293364533772296) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 13724918087124272316500)) (node (node (lf 8486322024707295297670) (lf 1135014321366990912) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 106115691405495) (lf 7822320312737077985344) (lf 106115691405495) (lf 106115691405495)) (node (lf 794719) (lf 6789167521225479897124) (lf 794719) (lf 794719)) (lf 16980599029))) (node (node (node (lf 13221568645) (lf 3277107) (lf 13221568645) (lf 13221568645)) (node (lf 61026049810447) (lf 1135007169977434136) (lf 61026049810447) (lf 61026049810447)) (node (lf 114912455598217) (lf 950360687853895722) (lf 114912455598217) (lf 114912455598217)) (node (lf 1117020816129425608) (lf 1062942977796046890) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 927828394254614662) (lf 3244399) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 11289920815357025861650) (lf 8265006123018195828766) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 53331750412361) (lf 7010501413119470108680) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040714415) (lf 9003083065844430651448) (lf 16040714415) (lf 16040714415))) (node (node (lf 105014031999119) (lf 1135014319085289502) (lf 105014031999119) (lf 105014031999119)) (node (lf 11511308769138242289688) (lf 9150449846254446313516) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 1108004269683425430) (lf 7674584203072756809742) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 16712130803)) (node (node (lf 57727112224777) (lf 1080977173353726030) (lf 57727112224777) (lf 57727112224777)) (node (lf 105015642808479) (lf 8855392024062220468288) (lf 105015642808479) (lf 105015642808479)) (node (lf 1925349) (lf 828752495416639524) (lf 1925349) (lf 1925349)) (lf 2072801))) (node (node (node (lf 11208351879) (lf 3178821) (lf 11208351879) (lf 11208351879)) (node (lf 131403384971431) (lf 1116998268757737496) (lf 131403384971431) (lf 131403384971431)) (node (lf 13893214411) (lf 1062965522348212272) (lf 13893214411) (lf 13893214411)) (node (lf 9224444023324234301610) (lf 7674674293757002055728) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10134659219) (lf 3408249) (lf 10134659219) (lf 10134659219)) (node (lf 16443187349) (lf 9298239963929923944478) (lf 16443187349) (lf 16443187349)) (node (lf 114912858317001) (lf 6494019600652427411464) (lf 114912858317001) (lf 114912858317001)) (node (lf 13577312604388730732592) (lf 1099008059235991612) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 303139) (lf 1080971124630487086) (lf 303139) (lf 303139)) (node (lf 138001528610995) (lf 8265060175009817395246) (lf 138001528610995) (lf 138001528610995)) (node (lf 16711885001) (lf 1062927584633257998) (lf 16711885001) (lf 16711885001)) (lf 13872496542763149099064)) (node (node (lf 129204227498123) (lf 783713199668314136) (lf 129204227498123) (lf 129204227498123)) (node (lf 106115691389105) (lf 8265069198701746569292) (lf 106115691389105) (lf 106115691389105)) (node (lf 7315726437) (lf 8707908128071660404772) (lf 7315726437) (lf 7315726437)) (lf 3162371)))) (node (node (node (node (lf 90119) (lf 3277077) (lf 90119) (lf 90119)) (node (lf 11068532865974057410596) (lf 138546786926616) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 8412670170696942895236) (lf 116007604027400) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892455) (lf 936839987327369254) (lf 1892455) (lf 1892455))) (node (node (lf 1171595) (lf 3359063) (lf 1171595) (lf 1171595)) (node (lf 62125695688745) (lf 1135030259721961496) (lf 62125695688745) (lf 62125695688745)) (node (lf 130306155323589) (lf 134154579509308) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057627309) (lf 9002893910262034235440) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 12282159251) (lf 107214866432024) (lf 12282159251) (lf 12282159251)) (node (lf 135802505339063) (lf 918839882200645672) (lf 135802505339063) (lf 135802505339063)) (node (lf 1728659) (lf 7231952413996934955016) (lf 1728659) (lf 1728659)) (lf 16174948529)) (node (node (lf 88859811120685952419553314) (lf 918839888039215168) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 35738356244535) (lf 7600923351756606799930) (lf 35738356244535) (lf 35738356244535)) (node (lf 6241820749) (lf 1062930883168141332) (lf 6241820749) (lf 6241820749)) (lf 2056427))) (node (node (node (lf 1597579) (lf 3162411) (lf 1597579) (lf 1597579)) (node (lf 61026184060971) (lf 1008901980485435416) (lf 61026184060971) (lf 61026184060971)) (node (lf 57729796874249) (lf 950373881590972452) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500509225) (lf 8707655929791062081578) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 3154370575) (lf 3178857) (lf 3154370575) (lf 3154370575)) (node (lf 132504104607919) (lf 7084333437505344225310) (lf 132504104607919) (lf 132504104607919)) (node (lf 131405666967695) (lf 8707502788712033533960) (lf 131405666967695) (lf 131405666967695)) (node (lf 13503516619794991923246) (lf 1044936275599523896) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10671579283) (lf 138551552344088) (lf 10671579283) (lf 10671579283)) (node (lf 35737953558553) (lf 1117015860944044072) (lf 35737953558553) (lf 35737953558553)) (node (lf 581655) (lf 8707745983091911983112) (lf 581655) (lf 581655)) (lf 16712114419)) (node (node (lf 57727112241189) (lf 1008916280780783688) (lf 57727112241189) (lf 57727112241189)) (node (lf 106115691372719) (lf 9298059838636526469184) (lf 106115691372719) (lf 106115691372719)) (node (lf 12986944728738600517712) (lf 8707628904894762926116) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 16980484317))) (node (node (node (lf 11074183301) (lf 3309881) (lf 11074183301) (lf 11074183301)) (node (lf 97318524510375) (lf 927843783054671896) (lf 97318524510375) (lf 97318524510375)) (node (lf 128107668971721) (lf 950373881993625642) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449976939) (lf 8707718980185845383210) (lf 7449976939) (lf 7449976939))) (node (node (lf 122889) (lf 3408241) (lf 122889) (lf 122889)) (node (lf 12550824083) (lf 7822320294045380313118) (lf 12550824083) (lf 12550824083)) (node (lf 6510223439) (lf 8707601867903835865096) (lf 6510223439) (lf 6510223439)) (node (lf 62129856946257) (lf 1098982770468175932) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 104464276177038) (lf 113262784528424) (lf 104464276177038) (lf 104464276177038)) (node (lf 136352328261814) (lf 9298113870836938735660) (lf 136352328261814) (lf 136352328261814)) (node (lf 5973385241) (lf 7674611224670521081870) (lf 5973385241) (lf 5973385241)) (lf 2023667)) (node (node (lf 57728185999369) (lf 1080980471888609364) (lf 57728185999369) (lf 57728185999369)) (node (lf 7084410014100092207262) (lf 9150593972437638709312) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1925351) (lf 8707691955289546227748) (lf 1925351) (lf 1925351)) (lf 2040001))) (node (node (node (lf 7305658333200028598407) (lf 3342661) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 105015105872015) (lf 1080973869248479256) (lf 105015105872015) (lf 105015105872015)) (node (lf 13893197963) (lf 950367285460631602) (lf 13893197963) (lf 13893197963)) (node (lf 62129722466349) (lf 9002839867066505691184) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7748434236364146507923) (lf 3506553) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134152768077972) (lf 1008900880973791272) (lf 134152768077972) (lf 134152768077972)) (node (lf 132505178595529) (lf 7674611221371986198536) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192107185) (lf 8707800055974254477374) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1351843) (lf 1008913531129298998) (lf 1351843) (lf 1351843)) (node (lf 138001260109995) (lf 8264979114614571089974) (lf 138001260109995) (lf 138001260109995)) (node (lf 104576584825608356753915930) (lf 8781587005880947834894) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 136905775456441)) (node (node (lf 8633913991695816810658) (lf 900806791724777496) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 106115624272048) (lf 9298167931624653324364) (lf 106115624272048) (lf 106115624272048)) (node (lf 7852630117) (lf 8560054953404329705510) (lf 7852630117) (lf 7852630117)) (lf 3285391)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408159) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11611234469) (lf 864785690750451736) (lf 11611234469) (lf 11611234469)) (node (lf 13893181639) (lf 1044951121154342920) (lf 13893181639) (lf 13893181639)) (node (lf 16040927463) (lf 8560145025396877279270) (lf 16040927463) (lf 16040927463))) (node (node (lf 11476787339) (lf 3391835) (lf 11476787339) (lf 11476787339)) (node (lf 3288703017) (lf 837756396002148382) (lf 3288703017) (lf 3288703017)) (node (lf 130306960629957) (lf 950373883738456132) (lf 130306960629957) (lf 130306960629957)) (node (lf 9298240007368016167116) (lf 8707908134668730171440) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 819742003734659206) (lf 109964249595928) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015642841239) (lf 1080969471201902632) (lf 105015642841239) (lf 105015642841239)) (node (lf 102762089264516544363790356) (lf 8781478916191355863048) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16577896691)) (node (node (lf 100617059360903) (lf 927848738507571264) (lf 100617059360903) (lf 100617059360903)) (node (lf 35738356211743) (lf 9298023806540972556346) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101305037) (lf 6789149506826970382372) (lf 15101305037) (lf 15101305037)) (lf 2072701))) (node (node (node (lf 2483101701) (lf 3326251) (lf 2483101701) (lf 2483101701)) (node (lf 34637904994319) (lf 837769590141796376) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912455614661) (lf 950356289538883622) (lf 114912455614661) (lf 114912455614661)) (node (lf 108807751456828358694338600) (lf 8707664936990316838954) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 96217938911371) (lf 3342697) (lf 96217938911371) (lf 96217938911371)) (node (lf 1080969475564880044) (lf 8264961087021922041886) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1071971074416656526) (lf 666607515668217864) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 132507192058031) (lf 8560226100085774745656) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12550627467) (lf 864780749256523806) (lf 12550627467) (lf 12550627467)) (node (lf 66524279136281) (lf 8264961094718503436332) (lf 66524279136281) (lf 66524279136281)) (node (lf 2023641) (lf 8707800026287440527368) (lf 2023641) (lf 2023641)) (lf 16712114405)) (node (node (lf 31338833174537) (lf 927853686511222860) (lf 31338833174537) (lf 31338833174537)) (node (lf 12953575599) (lf 9150503900445091135552) (lf 12953575599) (lf 12953575599)) (node (lf 843877) (lf 792723698397610020) (lf 843877) (lf 843877)) (lf 2056383))) (node (node (node (lf 2617319431) (lf 3277117) (lf 2617319431) (lf 2617319431)) (node (lf 105015240155303) (lf 1116994970222805016) (lf 105015240155303) (lf 105015240155303)) (node (lf 8560262142083443769540) (lf 1098994318964588586) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16846266603) (lf 8560226092389193351210) (lf 16846266603) (lf 16846266603))) (node (node (lf 5436219407) (lf 3506545) (lf 5436219407) (lf 5436219407)) (node (lf 12416606373) (lf 8265060166213724373022) (lf 12416606373) (lf 12416606373)) (node (lf 5436448841) (lf 6789149491433807593480) (lf 5436448841) (lf 5436448841)) (node (lf 62129856716849) (lf 1098986069003108412) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 6509813785) (lf 136352529055784) (lf 6509813785) (lf 6509813785)) (node (lf 67624193466427) (lf 6863008546213539004462) (lf 67624193466427) (lf 67624193466427)) (node (lf 8120901705) (lf 7674638246268285353998) (lf 8120901705) (lf 8120901705)) (lf 16577781943)) (node (node (lf 90068884532267570048622626) (lf 1117015863829921888) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 4362592317) (lf 9298276011418640646208) (lf 4362592317) (lf 4362592317)) (node (lf 1990891) (lf 1062939679261163556) (lf 1990891) (lf 1990891)) (lf 16980582641))) (node (node (node (lf 4899282953) (lf 3391821) (lf 4899282953) (lf 4899282953)) (node (lf 7010555477762724118670) (lf 1008918473160097816) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 59928820162629) (lf 1071972721737187378) (lf 59928820162629) (lf 59928820162629)) (node (lf 110016382146554406048989228) (lf 1044931877553012784) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1243039678052057092) (lf 3391869) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 34638441930803) (lf 864786790262095912) (lf 34638441930803) (lf 34638441930803)) (node (lf 132506252353741) (lf 792708305234821128) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175194321) (lf 8781713133058793504830) (lf 16175194321) (lf 16175194321))) (node (node (lf 1351717) (lf 878307492936286266) (lf 1351717) (lf 1351717)) (node (lf 1126004372998013082) (lf 7600923349557583544374) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1810587) (lf 6493992585651732906004) (lf 1810587) (lf 1810587)) (lf 16712016089)) (node (node (lf 1417261) (lf 1008893184392282136) (lf 1417261) (lf 1417261)) (node (lf 1663171) (lf 9150593983432754987092) (lf 1663171) (lf 1663171)) (node (lf 7852564517) (lf 7010555472807673069606) (lf 7852564517) (lf 7852564517)) (lf 3482023)))) (node (node (node (node (lf 1335429) (lf 3260709) (lf 1335429) (lf 1335429)) (node (lf 130304007577765) (lf 1008900880973791256) (lf 130304007577765) (lf 130304007577765)) (node (lf 13893165191) (lf 950352989393338382) (lf 13893165191) (lf 13893165191)) (node (lf 16040911015) (lf 8781587019075087368230) (lf 16040911015) (lf 16040911015))) (node (node (lf 1417355) (lf 3408225) (lf 1417355) (lf 1417355)) (node (lf 7583703085) (lf 954849988058611742) (lf 7583703085) (lf 7583703085)) (node (lf 8707854109071898132676) (lf 1071984268823871592) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9298226494919463764140) (lf 8707691962986127622194) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 3825410057) (lf 116561319460888) (lf 3825410057) (lf 3825410057)) (node (lf 7010591510958326464662) (lf 1008916274136809512) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134704470204565) (lf 1044909887320457224) (lf 134704470204565) (lf 134704470204565)) (lf 9224480056519836713138)) (node (node (lf 819750800901554310) (lf 1080969474624847936) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 34638576082975) (lf 9150593969139103825978) (lf 34638576082975) (lf 34638576082975)) (node (lf 1810645) (lf 8560036937906308562980) (lf 1810645) (lf 1810645)) (lf 14020088513050675347516))) (node (node (node (lf 4630814725) (lf 3211569) (lf 4630814725) (lf 4630814725)) (node (lf 25841409253391) (lf 954863182198259736) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912455614601) (lf 1062965521677123622) (lf 114912455614601) (lf 114912455614601)) (node (lf 136905372803273) (lf 855777391849996330) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 113810124955783) (lf 3260781) (lf 113810124955783) (lf 113810124955783)) (node (lf 63225878470707) (lf 7379562407478526738462) (lf 63225878470707) (lf 63225878470707)) (node (lf 44535523156041) (lf 6272631650169745866760) (lf 44535523156041) (lf 44535523156041)) (node (lf 16040943823) (lf 8781695115361749106744) (lf 16040943823) (lf 16040943823))) (node (node (lf 1302559) (lf 954870333990141982) (lf 1302559) (lf 1302559)) (node (lf 66524279021593) (lf 7527136367765052981292) (lf 66524279021593) (lf 66524279021593)) (node (lf 1728663) (lf 9003056017858387312648) (lf 1728663) (lf 1728663)) (lf 16443547861)) (node (node (lf 26940786647049) (lf 1135019269370642508) (lf 26940786647049) (lf 26940786647049)) (node (lf 12819325111) (lf 8855365002464456196160) (lf 12819325111) (lf 12819325111)) (node (lf 942183) (lf 8560081973902582349860) (lf 942183) (lf 942183)) (lf 16846348527))) (node (node (node (lf 10134560903) (lf 3350935) (lf 10134560903) (lf 10134560903)) (node (lf 131404458762415) (lf 927847081589604376) (lf 131404458762415) (lf 131404458762415)) (node (lf 8560262142083443769480) (lf 950363986791481392) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040943819) (lf 9003074050948594499626) (lf 16040943819) (lf 16040943819))) (node (node (lf 663601) (lf 3277173) (lf 663601) (lf 663601)) (node (lf 16443138213) (lf 8855446048566051340318) (lf 16443138213) (lf 16443138213)) (node (lf 62128917192777) (lf 8560036922513145774088) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129454063665) (lf 1062977062656868412) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 532505) (lf 864786790463569966) (lf 532505) (lf 532505)) (node (lf 67624059232299) (lf 7822284274044454305838) (lf 67624059232299) (lf 67624059232299)) (node (lf 14564368585) (lf 7010591488410552565774) (lf 14564368585) (lf 14564368585)) (lf 13872496543863466164312)) (node (node (lf 102816082665643) (lf 1135039060579942512) (lf 102816082665643) (lf 102816082665643)) (node (lf 4362575929) (lf 8265069196502723313736) (lf 4362575929) (lf 4362575929)) (node (lf 1990819) (lf 8560172045895129923620) (lf 1990819) (lf 1990819)) (lf 16980385985))) (node (node (node (lf 109960357789828) (lf 3408207) (lf 109960357789828) (lf 109960357789828)) (node (lf 8781505959783715618958) (lf 1008919572671741976) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12249124497688531386436) (lf 1062965522885083192) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 132507057873101) (lf 7231979457584931782704) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1220741) (lf 3506557) (lf 1220741) (lf 1220741)) (node (lf 65424767508519) (lf 1008906378532012072) (lf 65424767508519) (lf 65424767508519)) (node (lf 1080987069898670284) (lf 8560081958509419560968) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 132507057856721) (lf 8781695128555888640080) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10773348921001831055364) (lf 927848738104918074) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 68723839311931) (lf 9150449851752004452406) (lf 68723839311931) (lf 68723839311931)) (node (lf 2056395) (lf 765693304540315668) (lf 2056395) (lf 2056395)) (lf 9187586568371679461560)) (node (node (lf 33538124898341) (lf 94560953106456) (lf 33538124898341) (lf 33538124898341)) (node (lf 97926681115941660810297348) (lf 116009886015530) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241477) (lf 8707655927592038826022) (lf 15638241477) (lf 15638241477)) (lf 3375377))))) (node (node (node (node (node (lf 90117) (lf 3178773) (lf 90117) (lf 90117)) (node (lf 59927477755949) (lf 116553870016536) (lf 59927477755949) (lf 59927477755949)) (node (lf 8412670172896167502018) (lf 828737103797354504) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443547845) (lf 8560118003799113007142) (lf 16443547845) (lf 16443547845))) (node (node (lf 2885804043) (lf 3424597) (lf 2885804043) (lf 2885804043)) (node (lf 62125695688749) (lf 1135023662652096536) (lf 62125695688749) (lf 62125695688749)) (node (lf 130305886871749) (lf 127557509644348) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057823949) (lf 7674728336952530599984) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 3691192343) (lf 107214061027352) (lf 3691192343) (lf 3691192343)) (node (lf 135802102669491) (lf 1008908577555300392) (lf 135802102669491) (lf 135802102669491)) (node (lf 1745107) (lf 9002812823478508863496) (lf 1745107) (lf 1745107)) (lf 16175145169)) (node (node (lf 1368103) (lf 1135009371618508858) (lf 1368103) (lf 1368103)) (node (lf 1423205656064114732) (lf 8855446061760190873654) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 6510321749) (lf 828743699323617300) (lf 6510321749) (lf 6510321749)) (lf 16980599019))) (node (node (node (lf 1597575) (lf 3227943) (lf 1597575) (lf 1597575)) (node (lf 26941189349415) (lf 837765192095219736) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535120437257) (lf 950352990869733412) (lf 44535120437257) (lf 44535120437257)) (node (lf 66528037642313) (lf 7231916403891613597738) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 112161729888388) (lf 3539297) (lf 112161729888388) (lf 112161729888388)) (node (lf 91882494649641645491191848) (lf 8264916051025648255006) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 100949364644900102929432590) (lf 6789041405042750504968) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129856700463) (lf 8707800049377184710706) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1269907) (lf 136350381572120) (lf 1269907) (lf 1269907)) (node (lf 9076653868811560468630) (lf 1008922871206674472) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 974937) (lf 8560145008904202862600) (lf 974937) (lf 974937)) (lf 13724936101522781798484)) (node (node (lf 26940786663461) (lf 918844288233209928) (lf 26940786663461) (lf 26940786663461)) (node (lf 106115691405487) (lf 8265042170506912530496) (lf 106115691405487) (lf 106115691405487)) (node (lf 778319) (lf 765702100633337892) (lf 778319) (lf 778319)) (lf 16980599021))) (node (node (node (lf 1220741) (lf 3359031) (lf 1220741) (lf 1220741)) (node (lf 34637770711055) (lf 864793387331960856) (lf 34637770711055) (lf 34637770711055)) (node (lf 128107668906181) (lf 116009885728810) (lf 128107668906181) (lf 128107668906181)) (node (lf 1117024664621465800) (lf 1071950177185005610) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 927837190347636870) (lf 3260783) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 12550856883) (lf 8855301933377975222302) (lf 12550856883) (lf 12550856883)) (node (lf 62127843434569) (lf 7231862342004387381256) (lf 62127843434569) (lf 62127843434569)) (node (lf 8855513644349823500462) (lf 882809985133166652) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 87421510402190) (lf 105564055535656) (lf 87421510402190) (lf 87421510402190)) (node (lf 12953526455) (lf 9298023798844391161900) (lf 12953526455) (lf 12953526455)) (node (lf 6510288981) (lf 8707601871202370748430) (lf 6510288981) (lf 6510288981)) (lf 2040055)) (node (node (lf 31339370061833) (lf 1117005970372755534) (lf 31339370061833) (lf 31339370061833)) (node (lf 12819292335) (lf 9150539929242110165056) (lf 12819292335) (lf 12819292335)) (node (lf 1990885) (lf 7010591500505180471332) (lf 1990885) (lf 1990885)) (lf 2072769))) (node (node (node (lf 13355835527) (lf 3195205) (lf 13355835527) (lf 13355835527)) (node (lf 105015105904783) (lf 1135012667535654936) (lf 105015105904783) (lf 105015105904783)) (node (lf 15772262603) (lf 1071972721602969648) (lf 15772262603) (lf 15772262603)) (node (lf 1941613) (lf 8560118009296671146032) (lf 1941613) (lf 1941613))) (node (node (lf 12013707411) (lf 3424633) (lf 12013707411) (lf 12013707411)) (node (lf 16443023509) (lf 783720896249823272) (lf 16443023509) (lf 16443023509)) (node (lf 123709085573325) (lf 6789167505832317108232) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507192107241) (lf 7674728344649111994430) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 319523) (lf 878304194132918326) (lf 319523) (lf 319523)) (node (lf 105015911211163) (lf 8855446057362144362542) (lf 105015911211163) (lf 105015911211163)) (node (lf 761931) (lf 1071934784022216718) (lf 761931) (lf 761931)) (lf 136905775554793)) (node (node (lf 102816082649227) (lf 819741997224149016) (lf 102816082649227) (lf 102816082649227)) (node (lf 12953575609) (lf 8855365009061525962828) (lf 12953575609) (lf 12953575609)) (node (lf 7852597349) (lf 8781713118765142343716) (lf 7852597349) (lf 7852597349)) (lf 3187075)))) (node (node (node (node (lf 155655) (lf 3293461) (lf 155655) (lf 155655)) (node (lf 97318390292645) (lf 783720896249823256) (lf 97318390292645) (lf 97318390292645)) (node (lf 8412670172895966150788) (lf 936823494854443016) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449944167) (lf 1044926379994873894) (lf 7449944167) (lf 7449944167))) (node (node (lf 1269899) (lf 3408215) (lf 1269899) (lf 1269899)) (node (lf 4362477615) (lf 1117024657037197336) (lf 4362477615) (lf 4362477615)) (node (lf 14027432133) (lf 1044951124778221630) (lf 14027432133) (lf 14027432133)) (node (lf 139104127590605) (lf 8560226095687728234544) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10671546503) (lf 105564055535640) (lf 10671546503) (lf 10671546503)) (node (lf 101717107859607) (lf 927847081589604392) (lf 101717107859607) (lf 101717107859607)) (node (lf 1744981) (lf 7674674271766769500168) (lf 1744981) (lf 1744981)) (lf 8892402629997261095088)) (node (node (lf 88859811084653856798556166) (lf 918841539252813888) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 35738356244527) (lf 7822284280641524072506) (lf 35738356244527) (lf 35738356244527)) (node (lf 8389369941) (lf 8707908119275567382548) (lf 8389369941) (lf 8389369941)) (lf 2056379))) (node (node (node (lf 1597587) (lf 3195179) (lf 1597587) (lf 1597587)) (node (lf 34637904994343) (lf 1080959575597105176) (lf 34637904994343) (lf 34637904994343)) (node (lf 99135754527527676485877828) (lf 1044951123033391140) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 108807751488355205487820872) (lf 8781442906086034505770) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 5301854223) (lf 3211625) (lf 5301854223) (lf 5301854223)) (node (lf 105564995961004) (lf 8264925058224903012382) (lf 105564995961004) (lf 105564995961004)) (node (lf 131405532717199) (lf 9002650693891923230728) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175194347) (lf 1062950674377441336) (lf 16175194347) (lf 16175194347))) (node (node (lf 10671579275) (lf 819744752982736926) (lf 10671579275) (lf 10671579275)) (node (lf 66524816023607) (lf 1135043453861691432) (lf 66524816023607) (lf 66524816023607)) (node (lf 103367511432038938879508502) (lf 8781532959386884407304) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 139104664576213)) (node (node (lf 31339370061863) (lf 1080973874818842696) (lf 31339370061863) (lf 31339370061863)) (node (lf 106115691372703) (lf 7822338327135587500096) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101305041) (lf 8781415881189735350308) (lf 15101305041) (lf 15101305041)) (lf 1139548161054703836))) (node (node (node (lf 13221666949) (lf 3178813) (lf 13221666949) (lf 13221666949)) (node (lf 105015240155307) (lf 954865381221548056) (lf 105015240155307) (lf 105015240155307)) (node (lf 119311039013001) (lf 1044951123436044330) (lf 119311039013001) (lf 119311039013001)) (node (lf 7315742763) (lf 7674728333653995716650) (lf 7315742763) (lf 7315742763))) (node (node (lf 3288457225) (lf 3441009) (lf 3288457225) (lf 3288457225)) (node (lf 16308986035) (lf 8265042151815214858270) (lf 16308986035) (lf 16308986035)) (node (lf 7583965263) (lf 8781388844198808289288) (lf 7583965263) (lf 7583965263)) (node (lf 62129856946225) (lf 936856480001851452) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 855771350710796430) (lf 123156241842216) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1531963) (lf 8855446056262632734764) (lf 1531963) (lf 1531963)) (node (lf 6510288969) (lf 8707628892800135020558) (lf 6510288969) (lf 6510288969)) (lf 16577880247)) (node (node (lf 1400875) (lf 1117009268907638868) (lf 1400875) (lf 1400875)) (node (lf 1581121) (lf 9298167925027583557696) (lf 1581121) (lf 1581121)) (node (lf 1990887) (lf 8781478931584518651940) (lf 1990887) (lf 1990887)) (lf 1974497))) (node (node (node (lf 1122313) (lf 3408201) (lf 1122313) (lf 1122313)) (node (lf 131404458746023) (lf 1117002666804314136) (lf 131404458746023) (lf 131404458746023)) (node (lf 8634004080183119200394) (lf 950373882530496562) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 68726792233005) (lf 855780690384879664) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1220629) (lf 3187075) (lf 1220629) (lf 1220629)) (node (lf 134152365310100) (lf 1080958476085461032) (lf 134152365310100) (lf 134152365310100)) (node (lf 132506252353743) (lf 8560054936911655288840) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175194345) (lf 8781587032269226901566) (lf 16175194345) (lf 16175194345))) (node (node (lf 1368227) (lf 1080963977066709046) (lf 1368227) (lf 1368227)) (node (lf 855786745484361882) (lf 9297996782744185028662) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1810643) (lf 9003056021156922195982) (lf 1810643) (lf 1810643)) (lf 16712114409)) (node (node (lf 8633859947400709554314) (lf 918821190502694936) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 565315) (lf 9298239989218691383372) (lf 565315) (lf 565315)) (node (lf 7315693637) (lf 6567833615037838524454) (lf 7315693637) (lf 7315693637)) (lf 3318163)))) (node (node (node (node (lf 1106053) (lf 3178789) (lf 1106053) (lf 1106053)) (node (lf 130303739125925) (lf 900814488306286616) (lf 130303739125925) (lf 130303739125925)) (node (lf 15503794375) (lf 1062965519663857672) (lf 15503794375) (lf 15503794375)) (node (lf 16577798375) (lf 8707718977986822127654) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624270987) (lf 3473755) (lf 13624270987) (lf 13624270987)) (node (lf 62125695672361) (lf 864777994169024542) (lf 62125695672361) (lf 62125695672361)) (node (lf 14832738501) (lf 1044951125986181200) (lf 14832738501) (lf 14832738501)) (node (lf 9298240007368016167084) (lf 8781695110963702595632) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 3825410071) (lf 112161125400600) (lf 3825410071) (lf 3825410071)) (node (lf 135802505322675) (lf 1116998268757737512) (lf 135802505322675) (lf 135802505322675)) (node (lf 102762974726248130400632852) (lf 9002839845076273135624) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16443662515)) (node (node (lf 127005875364007) (lf 954870336271843392) (lf 127005875364007) (lf 127005875364007)) (node (lf 35738356146207) (lf 8265060181606887161914) (lf 35738356146207) (lf 35738356146207)) (node (lf 1843421) (lf 747687702123823140) (lf 1843421) (lf 1843421)) (lf 68727732019261))) (node (node (node (lf 4630585349) (lf 3391789) (lf 4630585349) (lf 4630585349)) (node (lf 61027123601455) (lf 864791188308672536) (lf 61027123601455) (lf 61027123601455)) (node (lf 128106595147973) (lf 792724800258048038) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789404873) (lf 828755793951522858) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 113810124955787) (lf 3178861) (lf 113810124955787) (lf 113810124955787)) (node (lf 131954281685166) (lf 7084387480700872769566) (lf 131954281685166) (lf 131954281685166)) (node (lf 1071971074416623758) (lf 7674512142180183867400) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16175194319) (lf 8707800052675719594040) (lf 16175194319) (lf 16175194319))) (node (node (lf 1269909) (lf 878307491057238046) (lf 1269909) (lf 1269909)) (node (lf 35737953443865) (lf 8855256905078282829868) (lf 35737953443865) (lf 35737953443865)) (node (lf 1777815) (lf 8781587002582412951560) (lf 1777815) (lf 1777815)) (lf 16712114389)) (node (node (lf 57728185999399) (lf 1008918479804039244) (lf 57728185999399) (lf 57728185999399)) (node (lf 12953575583) (lf 9298077853035035983936) (lf 12953575583) (lf 12953575583)) (node (lf 876645) (lf 7010555471708161441828) (lf 876645) (lf 876645)) (lf 2023663))) (node (node (node (lf 2617368583) (lf 3162431) (lf 2617368583) (lf 2617368583)) (node (lf 97318524477583) (lf 1135009369000722456) (lf 97318524477583) (lf 97318524477583)) (node (lf 7969930299079227113608) (lf 950357389721616432) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906726091) (lf 8707800044979138199594) (lf 15906726091) (lf 15906726091))) (node (node (lf 401417) (lf 3178869) (lf 401417) (lf 401417)) (node (lf 12416606357) (lf 8855355976573503766558) (lf 12416606357) (lf 12416606357)) (node (lf 62128917192781) (lf 747672308961034248) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129722695761) (lf 1044949469739221052) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 532511) (lf 138549404860456) (lf 532511) (lf 532511)) (node (lf 33539064487979) (lf 7084369475098456277038) (lf 33539064487979) (lf 33539064487979)) (node (lf 5973286937) (lf 8707655914397899292686) (lf 5973286937) (lf 5973286937)) (lf 2039929)) (node (node (lf 90068884478223274941366282) (lf 1117015865977405536) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 35738356228145) (lf 7600977402648716738632) (lf 35738356228145) (lf 35738356228145)) (node (lf 1925315) (lf 1098968476816998436) (lf 1925315) (lf 1925315)) (lf 16980582625))) (node (node (node (lf 40134926082057) (lf 3457357) (lf 40134926082057) (lf 40134926082057)) (node (lf 8781505959783715651750) (lf 1080976068271767576) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 59929625468997) (lf 1098994319501459506) (lf 59929625468997) (lf 59929625468997)) (node (lf 110016824868412175078228012) (lf 1062946276330930224) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1243039678253408260) (lf 3416479) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 31339772796967) (lf 1008901980485435432) (lf 31339772796967) (lf 31339772796967)) (node (lf 132506252353737) (lf 7010555456314998652936) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175194289) (lf 8707800059272789360708) (lf 16175194289) (lf 16175194289))) (node (node (lf 10773096719422698307588) (lf 900822190994817082) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1126002723126591642) (lf 7822284278442500816950) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1728715) (lf 738671706776043540) (lf 1728715) (lf 1728715)) (lf 16712016057)) (node (node (lf 26941055131685) (lf 1080950779503951896) (lf 26941055131685) (lf 26941055131685)) (node (lf 1613893) (lf 9150666041026793046100) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 7231916401692590342182) (lf 6778560549) (lf 6778560549)) (lf 3514795)))) (node (node (node (node (lf 1597573) (lf 3309861) (lf 1597573) (lf 1597573)) (node (lf 15906250925) (lf 1080958476085461016) (lf 15906250925) (lf 15906250925)) (node (lf 8486430125394151096454) (lf 950360685974847502) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577781927) (lf 8707908129171172032550) (lf 16577781927) (lf 16577781927))) (node (node (lf 1679499) (lf 3440993) (lf 1679499) (lf 1679499)) (node (lf 4362477609) (lf 1008893184392364062) (lf 4362477609) (lf 4362477609)) (node (lf 1695823) (lf 1099005866588143720) (lf 1695823) (lf 1695823)) (node (lf 9298240007367613317292) (lf 1062947375842558002) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 5973155865) (lf 123156241842200) (lf 5973155865) (lf 5973155865)) (node (lf 9076653869361651925158) (lf 1117002666804314152) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9003002018649834406084) (lf 1062924286098374664) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 2007157)) (node (node (lf 1035927981531652258) (lf 1080971125838446656) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 34638307647519) (lf 9298167921729048674362) (lf 34638307647519) (lf 34638307647519)) (node (lf 16980353229) (lf 8707610890496253411364) (lf 16980353229) (lf 16980353229)) (lf 14020088513050675216444))) (node (node (node (lf 1122437) (lf 3162419) (lf 1122437) (lf 1122437)) (node (lf 61026049810471) (lf 1008906378532012056) (lf 61026049810471) (lf 61026049810471)) (node (lf 128106595147913) (lf 1098994318696153126) (lf 128106595147913) (lf 128106595147913)) (node (lf 9150666052579048063176) (lf 882798990016872490) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 113811198697607) (lf 3342701) (lf 113811198697607) (lf 113811198697607)) (node (lf 11289668611578869858322) (lf 7527136360068471586846) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 53331750412365) (lf 6493992579054663139336) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040943791) (lf 9003056044246666379320) (lf 16040943791) (lf 16040943791))) (node (node (lf 4228112399) (lf 1008913529518686238) (lf 4228112399) (lf 4228112399)) (node (lf 11511056563710617518104) (lf 7822284272944942678060) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 2023623) (lf 6125057700878335901710) (lf 2023623) (lf 2023623)) (lf 9298276040563618513108)) (node (node (lf 57727649128485) (lf 954876383787122766) (lf 57727649128485) (lf 57727649128485)) (node (lf 105015911243935) (lf 9150512907644345892928) (lf 105015911243935) (lf 105015911243935)) (node (lf 942187) (lf 8707655926492527198244) (lf 942187) (lf 942187)) (lf 137455464202430))) (node (node (node (lf 11208302727) (lf 3408193) (lf 11208302727) (lf 11208302727)) (node (lf 131403519221903) (lf 954868679756480536) (lf 131403519221903) (lf 131403519221903)) (node (lf 8560262142083443753096) (lf 950367285326413872) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040943787) (lf 8707664940288851722288) (lf 16040943787) (lf 16040943787))) (node (node (lf 1225023082331226120) (lf 3309941) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 16443138197) (lf 9150593953745941037086) (lf 16443138197) (lf 16443138197)) (node (lf 6510223433) (lf 8707610875103090622472) (lf 6510223433) (lf 6510223433)) (node (lf 13577312605488510992464) (lf 1071984262045827132) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 794649) (lf 878307492130979886) (lf 794649) (lf 794649)) (node (lf 34638576115755) (lf 8265006131814288850990) (lf 34638576115755) (lf 34638576115755)) (node (lf 16711885013) (lf 8707691943194918322190) (lf 16711885013) (lf 16711885013)) (lf 13872496543863466164280)) (node (node (lf 96218878664843) (lf 1135043458626453624) (lf 96218878664843) (lf 96218878664843)) (node (lf 4362575921) (lf 8855365006862502707272) (lf 4362575921) (lf 4362575921)) (node (lf 1597603) (lf 8560226089090658467876) (lf 1597603) (lf 1597603)) (lf 16711950529))) (node (node (node (lf 109960357789828) (lf 3440975) (lf 109960357789828) (lf 109960357789828)) (node (lf 8781505959233624260750) (lf 1135020364117164056) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12249124504285802504266) (lf 1071972722139840568) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 132507057873069) (lf 8560145030894435418160) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 14295408773) (lf 3383707) (lf 14295408773) (lf 14295408773)) (node (lf 34638307680295) (lf 1116992771199516712) (lf 34638307680295) (lf 34638307680295)) (node (lf 1080987069898670280) (lf 8707655911099364409352) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132507057856689) (lf 8781713142954398154832) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10773348923200854310916) (lf 954870335869190202) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 68723570860077) (lf 9298023804341949300790) (lf 68723570860077) (lf 68723570860077)) (node (lf 1663131) (lf 792714902304587796) (lf 1663131) (lf 1663131)) (lf 2056315)) (node (node (lf 59926403964965) (lf 100059182333976) (lf 59926403964965) (lf 59926403964965)) (node (lf 97926681115943859833552900) (lf 950349690455752712) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241445) (lf 8707664934791293583398) (lf 15638241445) (lf 15638241445)) (lf 3408145))))) (node (node (node (node (node (lf 155653) (lf 3195157) (lf 155653) (lf 155653)) (node (lf 59927477723173) (lf 123151745089560) (lf 59927477723173) (lf 59927477723173)) (node (lf 7822338331541218279556) (lf 950360685572194312) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443547813) (lf 8707691956389057855526) (lf 16443547813) (lf 16443547813))) (node (node (lf 2885902347) (lf 3473749) (lf 2885902347) (lf 2885902347)) (node (lf 35737416622121) (lf 1080987063388209176) (lf 35737416622121) (lf 35737416622121)) (node (lf 13758980293) (lf 129756532932668) (lf 13758980293) (lf 13758980293)) (node (lf 132507057823917) (lf 8560172052492199690288) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 3691241495) (lf 107214597963800) (lf 3691241495) (lf 3691241495)) (node (lf 105015777091751) (lf 1135009369000722472) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728707) (lf 828737102253850632) (lf 1728707) (lf 1728707)) (lf 16175145137)) (node (node (lf 30239724216359) (lf 1135014320964337722) (lf 30239724216359) (lf 30239724216359)) (node (lf 1423205656265465900) (lf 9150593966940080570422) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 6510321741) (lf 8707691946493453205524) (lf 6510321741) (lf 6510321741)) (lf 16980598971))) (node (node (node (lf 1204363) (lf 3260711) (lf 1204363) (lf 1204363)) (node (lf 34637904994347) (lf 864786790262095896) (lf 34637904994347) (lf 34637904994347)) (node (lf 57730333745221) (lf 950356289404665892) (lf 57730333745221) (lf 57730333745221)) (node (lf 66528037642281) (lf 7674638261661448142890) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1171471) (lf 3162467) (lf 1171471) (lf 1171471)) (node (lf 106114751783085) (lf 6715398556030482104350) (lf 106114751783085) (lf 106114751783085)) (node (lf 131405666967755) (lf 639585917903945736) (lf 131405666967755) (lf 131405666967755)) (node (lf 13503521126143666995246) (lf 8781587025672157134898) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1269899) (lf 136352529055768) (lf 1269899) (lf 1269899)) (node (lf 1515577) (lf 1117009263874179112) (lf 1515577) (lf 1515577)) (node (lf 680007) (lf 9002866866674037407752) (lf 680007) (lf 680007)) (lf 13724936103172250566740)) (node (node (lf 31338833174565) (lf 927851487487967304) (lf 31338833174565) (lf 31338833174565)) (node (lf 106115691405471) (lf 8855337980866691924032) (lf 106115691405471) (lf 106115691405471)) (node (lf 778271) (lf 7674611236765148987428) (lf 778271) (lf 778271)) (lf 16980549869))) (node (node (node (lf 1351813) (lf 3211577) (lf 1351813) (lf 1351813)) (node (lf 61027123585063) (lf 900822184887795736) (lf 61027123585063) (lf 61027123585063)) (node (lf 119310502109321) (lf 950363986388828202) (lf 119310502109321) (lf 119310502109321)) (node (lf 1117024664621449416) (lf 1098971775351881770) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 927837191354310794) (lf 3285391) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 12282388627) (lf 9150449838557864919070) (lf 12282388627) (lf 12282388627)) (node (lf 5436465225) (lf 7674584199774221926408) (lf 5436465225) (lf 5436465225)) (node (lf 1974385) (lf 1044939574134423612) (lf 1974385) (lf 1974385))) (node (node (lf 104464276209814) (lf 107215269134376) (lf 104464276209814) (lf 104464276209814)) (node (lf 16711622839) (lf 8265060173910305767468) (lf 16711622839) (lf 16711622839)) (node (lf 5973385289) (lf 7674593210272011567118) (lf 5973385289) (lf 5973385289)) (lf 16712130791)) (node (node (lf 57728186064937) (lf 1135020368882270286) (lf 57728186064937) (lf 57728186064937)) (node (lf 12819292319) (lf 9298113881832055013440) (lf 12819292319) (lf 12819292319)) (node (lf 1876163) (lf 7674674287159932289060) (lf 1876163) (lf 1876163)) (lf 2040049))) (node (node (node (lf 11208417415) (lf 3260741) (lf 11208417415) (lf 11208417415)) (node (lf 131404458746027) (lf 954873077803057176) (lf 131404458746027) (lf 131404458746027)) (node (lf 13758980235) (lf 1098994319367241776) (lf 13758980235) (lf 13758980235)) (node (lf 68727060930637) (lf 8707691961886615994416) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 12013723795) (lf 3449251) (lf 12013723795) (lf 12013723795)) (node (lf 101167016476820) (lf 837764092583575592) (lf 101167016476820) (lf 101167016476820)) (node (lf 132505178595533) (lf 765686707470549000) (lf 132505178595533) (lf 132505178595533)) (node (lf 16175194349) (lf 8560172060188781084734) (lf 16175194349) (lf 16175194349))) (node (node (lf 352291) (lf 900827140072210486) (lf 352291) (lf 352291)) (node (lf 138001528610987) (lf 9150593962542034059310) (lf 138001528610987) (lf 138001528610987)) (node (lf 1007709) (lf 8560226076996030562318) (lf 1007709) (lf 1007709)) (lf 16712130793)) (node (node (lf 129205167055019) (lf 837756396002066456) (lf 129205167055019) (lf 129205167055019)) (node (lf 12953575601) (lf 8265096220299510841420) (lf 12953575601) (lf 12953575601)) (node (lf 7047258181) (lf 9003074047650059616292) (lf 7047258181) (lf 7047258181)) (lf 3219847)))) (node (node (node (node (lf 155659) (lf 3408153) (lf 155659) (lf 155659)) (node (lf 11879686315) (lf 819749693805658136) (lf 11879686315) (lf 11879686315)) (node (lf 1630279) (lf 950373879711924232) (lf 1630279) (lf 1630279)) (node (lf 7047274535) (lf 1062940778772791334) (lf 7047274535) (lf 7047274535))) (node (node (lf 1400971) (lf 3424599) (lf 1400971) (lf 1400971)) (node (lf 62126769446959) (lf 1135039055815114776) (lf 62126769446959) (lf 62126769446959)) (node (lf 14832771277) (lf 1062965523287736382) (lf 14832771277) (lf 14832771277)) (node (lf 130307497500845) (lf 8707800048277673082928) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 12282224791) (lf 107215269134360) (lf 12282224791) (lf 12282224791)) (node (lf 135802102669479) (lf 954868679756480552) (lf 135802102669479) (lf 135802102669479)) (node (lf 64327135043605) (lf 8560117987306438590472) (lf 64327135043605) (lf 64327135043605)) (lf 1990771)) (node (node (lf 88859811120682653817520134) (lf 927847087293972544) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 35738356244511) (lf 8265006138411358617658) (lf 35738356244511) (lf 35738356244511)) (node (lf 8389369933) (lf 6272640672762163413028) (lf 8389369933) (lf 8389369933)) (lf 16846315707))) (node (node (node (lf 7158066364012550996100) (lf 3244331) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941189316623) (lf 1116988373152940056) (lf 26941189316623) (lf 26941189316623)) (node (lf 99135754527527676485877768) (lf 1062965521542905892) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 108807751488355205487820840) (lf 9002803834970951778346) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 5301985295) (lf 3228009) (lf 5301985295) (lf 5301985295)) (node (lf 1080969475564880044) (lf 6863008537417445982238) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1071971074416656582) (lf 6272559592575707807752) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 132507192090799) (lf 7674701319752812838968) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12550660251) (lf 878301993499017246) (lf 12550660251) (lf 12550660251)) (node (lf 31339772715033) (lf 6863008545114027376684) (lf 31339772715033) (lf 31339772715033)) (node (lf 1777875) (lf 9002893888271801679880) (lf 1777875) (lf 1777875)) (lf 16443662549)) (node (node (lf 26940786663433) (lf 1117002671837872200) (lf 26940786663433) (lf 26940786663433)) (node (lf 12953575607) (lf 8265060184905422045248) (lf 12953575607) (lf 12953575607)) (node (lf 15101272273) (lf 6567833613938326896676) (lf 15101272273) (lf 15101272273)) (lf 2056439))) (node (node (node (lf 13221798021) (lf 3195197) (lf 13221798021) (lf 13221798021)) (node (lf 97318524510351) (lf 1008908577555300376) (lf 97318524510351) (lf 97318524510351)) (node (lf 128107132035209) (lf 1062965521945559082) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449960491) (lf 8560172049193664806954) (lf 7449960491) (lf 7449960491))) (node (node (lf 401423) (lf 3457393) (lf 401423) (lf 401423)) (node (lf 16308920467) (lf 8855337962174994251806) (lf 16308920467) (lf 16308920467)) (node (lf 53331750395977) (lf 6272640657369000624136) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856913489) (lf 1044942872669356092) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 253977) (lf 123158389325864) (lf 253977) (lf 253977)) (node (lf 34638710399027) (lf 9150593961442522431532) (lf 34638710399027) (lf 34638710399027)) (node (lf 8120967257) (lf 792711603769704462) (lf 8120967257) (lf 8120967257)) (lf 2023655)) (node (node (lf 32438747504683) (lf 1080987066810892384) (lf 32438747504683) (lf 32438747504683)) (node (lf 35738356260921) (lf 9150666030031676768320) (lf 35738356260921) (lf 35738356260921)) (node (lf 1892547) (lf 936838887815741476) (lf 1892547) (lf 1892547)) (lf 1974465))) (node (node (node (lf 2751668233) (lf 3424585) (lf 2751668233) (lf 2751668233)) (node (lf 131403384938639) (lf 1135017065582231576) (lf 131403384938639) (lf 131403384938639)) (node (lf 1679437) (lf 1044951123972915250) (lf 1679437) (lf 1679437)) (node (lf 110016824881924623630630988) (lf 882802288551755824) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1243006692703223812) (lf 3219847) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 134152767963284) (lf 1135001672419213352) (lf 134152767963284) (lf 134152767963284)) (node (lf 123709085556937) (lf 8707628889501600137224) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507192074449) (lf 8707908142365311565886) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1400995) (lf 1080971125167358006) (lf 1400995) (lf 1400995)) (node (lf 1126004372998078634) (lf 7379562420672666271798) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1810635) (lf 8781713106670514438158) (lf 1810635) (lf 1810635)) (lf 16712114361)) (node (node (lf 8633913990596238000266) (lf 927828389891653656) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1614019) (lf 8855446074954330406990) (lf 1614019) (lf 1614019)) (node (lf 7315693605) (lf 6789194543922755797030) (lf 7315693605) (lf 7315693605)) (lf 3350935)))) (node (node (node (node (lf 1138821) (lf 3195173) (lf 1138821) (lf 1138821)) (node (lf 15906218155) (lf 918828887084204056) (lf 15906218155) (lf 15906218155)) (node (lf 13490512007) (lf 1071972718918615048) (lf 13490512007) (lf 13490512007)) (node (lf 15638257863) (lf 8560226090190170095654) (lf 15638257863) (lf 15638257863))) (node (node (lf 11476885643) (lf 3318163) (lf 11476885643) (lf 11476885643)) (node (lf 4362477613) (lf 900806791724859422) (lf 4362477613) (lf 4362477613)) (node (lf 15906480325) (lf 1062965524495695952) (lf 15906480325) (lf 15906480325)) (node (lf 8855504637150434525356) (lf 8781713125362212110384) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1677893641) (lf 112163272884248) (lf 1677893641) (lf 1677893641)) (node (lf 100617327796375) (lf 1135012667535654952) (lf 100617327796375) (lf 100617327796375)) (node (lf 134704738771141) (lf 882780298319200264) (lf 134704738771141) (lf 134704738771141)) (lf 16577880243)) (node (node (lf 127005338427527) (lf 1008911880586788928) (lf 127005338427527) (lf 127005338427527)) (node (lf 34638576148527) (lf 8265096210403906191418) (lf 34638576148527) (lf 34638576148527)) (node (lf 14832804045) (lf 7010510435711887654948) (lf 14832804045) (lf 14832804045)) (lf 68727329366077))) (node (node (node (lf 2483200005) (lf 3506477) (lf 2483200005) (lf 2483200005)) (node (lf 61026184060943) (lf 900819985864507416) (lf 61026184060943) (lf 61026184060943)) (node (lf 110514274869385) (lf 116009617293350) (lf 110514274869385) (lf 110514274869385)) (node (lf 136904835915977) (lf 8560118005998136262698) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 113811198697611) (lf 3195245) (lf 113811198697611) (lf 113811198697611)) (node (lf 131954281685164) (lf 7379535385880762466334) (lf 131954281685164) (lf 131954281685164)) (node (lf 1071970524325265550) (lf 8707529810309797806088) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16175194287) (lf 8781587028970692018232) (lf 16175194287) (lf 16175194287))) (node (node (lf 1810581) (lf 900827138461597726) (lf 1810581) (lf 1810581)) (node (lf 66524816023593) (lf 9150404810258172526636) (lf 66524816023593) (lf 66524816023593)) (node (lf 1728711) (lf 9002947931467330224136) (lf 1728711) (lf 1728711)) (lf 16980549861)) (node (node (lf 57727112241161) (lf 1080976073842098252) (lf 57727112241161) (lf 57727112241161)) (node (lf 105015911309487) (lf 7822347334334842257472) (lf 105015911309487) (lf 105015911309487)) (node (lf 942181) (lf 7231916400593078714404) (lf 942181) (lf 942181)) (lf 2023615))) (node (node (node (lf 4765048839) (lf 3211583) (lf 4765048839) (lf 4765048839)) (node (lf 131403519221927) (lf 900825483422728216) (lf 131403519221927) (lf 131403519221927)) (node (lf 8560226109437932765320) (lf 950360688256548912) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906726059) (lf 8781587021274110623786) (lf 15906726059) (lf 15906726059))) (node (node (lf 663561) (lf 3195253) (lf 663561) (lf 663561)) (node (lf 16443187379) (lf 9298077834343338311710) (lf 16443187379) (lf 16443187379)) (node (lf 6510223437) (lf 7010510420318724866056) (lf 6510223437) (lf 6510223437)) (node (lf 62129722695729) (lf 1062963868517138492) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 794655) (lf 138551552344104) (lf 794655) (lf 794655)) (node (lf 33539064487963) (lf 7084387489496965791790) (lf 33539064487963) (lf 33539064487963)) (node (lf 8120901657) (lf 9002803819577788989454) (lf 8120901657) (lf 8120901657)) (lf 66528440295481)) (node (node (lf 90068884532266470469812234) (lf 1135030264486920288) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 4362592305) (lf 8265060189303468556360) (lf 4362592305) (lf 4362592305)) (node (lf 1925283) (lf 8560145024297365651492) (lf 1925283) (lf 1925283)) (lf 16980582593))) (node (node (node (lf 79791760605869319544422404) (lf 3490125) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8781442908838841073806) (lf 1117004865827602456) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100344827939109294114947140) (lf 116010825252920) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 110016824881924623227781164) (lf 1071953475719888944) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 1220755) (lf 3441021) (lf 1220755) (lf 1220755)) (node (lf 34638441930791) (lf 1135002771930857512) (lf 34638441930791) (lf 34638441930791)) (node (lf 1008921229322191048) (lf 7231916385199915925512) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 132507191877809) (lf 8707908145663846449220) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10773348923201055662114) (lf 900827140340645946) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 9224227823600260169882) (lf 8265006136212335362102) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2056403) (lf 6494019607249497178132) (lf 2056403) (lf 2056403)) (lf 16711884985)) (node (node (lf 33538393350187) (lf 1116979577059786776) (lf 33538393350187) (lf 33538393350187)) (node (lf 46734412161093) (lf 9150666047623862812768) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906709733) (lf 7674638259462424887334) (lf 15906709733) (lf 15906709733)) (lf 3383707)))) (node (node (node (node (lf 1138823) (lf 3326245) (lf 1138823) (lf 1138823)) (node (lf 15906218149) (lf 1116987273641295896) (lf 15906218149) (lf 15906218149)) (node (lf 1646665) (lf 1062965520066510862) (lf 1646665) (lf 1646665)) (node (lf 15503777959) (lf 6789194546121779052586) (lf 15503777959) (lf 15503777959))) (node (node (lf 1417349) (lf 3473761) (lf 1417349) (lf 1417349)) (node (lf 62126769446953) (lf 1080950779504033822) (lf 62126769446953) (lf 62126769446953)) (node (lf 61028331806735) (lf 1071986467847127148) (lf 61028331806735) (lf 61028331806735)) (node (lf 1957999) (lf 8560145031993947045938) (lf 1957999) (lf 1957999))) (node (node (lf 84628054252196339615170568) (lf 123158389325848) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 9076653869361651925142) (lf 1135017065582231592) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8117540287063797563540) (lf 1071931485487333384) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 68727597867093)) (node (node (lf 1035923583015338118) (lf 1116999922857476160) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 96111964126363120197550110) (lf 9298276008120105762874) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1810637) (lf 8781397866791225835556) (lf 1810637) (lf 1810637)) (lf 14020088513050138345532))) (node (node (node (lf 10000343173) (lf 3195187) (lf 10000343173) (lf 10000343173)) (node (lf 34637770743823) (lf 1080963973643681816) (lf 34637770743823) (lf 34637770743823)) (node (lf 119311039013061) (lf 950356289807319082) (lf 119311039013061) (lf 119311039013061)) (node (lf 1117024664621465828) (lf 936842186350624810) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 113811198828687) (lf 3162479) (lf 113811198828687) (lf 113811198828687)) (node (lf 11289920815357227327522) (lf 7600923336363444011038) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 62127843434573) (lf 6789140484234552836104) (lf 62127843434573) (lf 62127843434573)) (node (lf 16040911055) (lf 8781713129760258621496) (lf 16040911055) (lf 16040911055))) (node (node (lf 86441664369572064459407374) (lf 1080971123556745246) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 11511308769138242404392) (lf 8265006130714777223212) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1630359) (lf 6272631653468280750094) (lf 1630359) (lf 1630359)) (lf 2023543)) (node (node (lf 31338833158153) (lf 1008919577168183374) (lf 31338833158153) (lf 31338833158153)) (node (lf 12819325103) (lf 9298086860234290741312) (lf 12819325103) (lf 12819325103)) (node (lf 106994141370981130044981282) (lf 8781442902787499622436) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 2072825))) (node (node (node (lf 13355786375) (lf 3440961) (lf 13355786375) (lf 13355786375)) (node (lf 105015105904807) (lf 1008911876090232856) (lf 105015105904807) (lf 105015105904807)) (node (lf 1663051) (lf 950373882396278832) (lf 1663051) (lf 1663051)) (node (lf 16846250155) (lf 828759092486406192) (lf 16846250155) (lf 16846250155))) (node (node (lf 1204243) (lf 3252619) (lf 1204243) (lf 1204243)) (node (lf 12416491669) (lf 9298167906335885885470) (lf 12416491669) (lf 12416491669)) (node (lf 7583965257) (lf 8781397851398063046664) (lf 7583965257) (lf 7583965257)) (node (lf 13577312605488510795824) (lf 1099005860212703292) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 6510092313) (lf 927848737299611694) (lf 6510092313) (lf 6510092313)) (node (lf 105015911276715) (lf 9150449847353957941294) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101272265) (lf 936826793187835918) (lf 15101272265) (lf 15101272265)) (lf 13872496543863466033208)) (node (node (lf 129204361732267) (lf 86864103194648) (lf 129204361732267) (lf 129204361732267)) (node (lf 4362543153) (lf 8855446071655795523656) (lf 4362543153) (lf 4362543153)) (node (lf 8929278100447367282850) (lf 8707800041680603316260) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 16175079617))) (node (node (node (lf 13422895238) (lf 3457359) (lf 13422895238) (lf 13422895238)) (node (lf 1450033) (lf 1008922871206674456) (lf 1450033) (lf 1450033)) (node (lf 12249124504285802504260) (lf 1098994319904112696) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 139104127639757) (lf 8707718983484380266544) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1745045) (lf 107212987154456) (lf 1745045) (lf 1745045)) (node (lf 93696104730989123407855638) (lf 1135007169977434152) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1080987069898653896) (lf 9002803816279254106120) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 16175177937) (lf 9003074071839315427408) (lf 16175177937) (lf 16175177937))) (node (node (lf 15369347237) (lf 1008913531397734458) (lf 15369347237) (lf 15369347237)) (node (lf 68723839311917) (lf 8265060179407863906358) (lf 68723839311917) (lf 68723839311917)) (node (lf 2056347) (lf 7010555462912068419604) (lf 2056347) (lf 2056347)) (lf 8389615675)) (node (node (lf 59927477723179) (lf 105557411561496) (lf 59927477723179) (lf 59927477723179)) (node (lf 117111747322053) (lf 950352988990685192) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443613413) (lf 828753594928267302) (lf 16443613413) (lf 16443613413)) (lf 3457297))))) (node (node (node (node (node (lf 548869) (lf 3227925) (lf 548869) (lf 548869)) (node (lf 11068532859376786292772) (lf 136347495235608) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 8412634141899923931268) (lf 828737104602660872) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15369543845) (lf 8781478932684030279718) (lf 15369543845) (lf 15369543845))) (node (node (lf 5033517067) (lf 3490133) (lf 5033517067) (lf 5033517067)) (node (lf 3288719401) (lf 1117015860944044056) (lf 3288719401) (lf 3288719401)) (node (lf 15906480331) (lf 130856044576828) (lf 15906480331) (lf 15906480331)) (node (lf 139104396091565) (lf 8707746005082144538672) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10671546515) (lf 102265520603160) (lf 10671546515) (lf 10671546515)) (node (lf 105015777091735) (lf 900825483422728232) (lf 105015777091735) (lf 105015777091735)) (node (lf 1990867) (lf 7010591485112017682440) (lf 1990867) (lf 1990867)) (lf 132506789224625)) (node (node (lf 88858040197222780681601030) (lf 900827140743299136) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1564735) (lf 9298239977124063477814) (lf 1564735) (lf 1564735)) (node (lf 8389402717) (lf 855765297222090772) (lf 8389402717) (lf 8389402717)) (lf 2056435))) (node (node (node (lf 1335435) (lf 3326247) (lf 1335435) (lf 1335435)) (node (lf 26941189349391) (lf 927837185984806936) (lf 26941189349391) (lf 26941189349391)) (node (lf 57729259970569) (lf 116009483075620) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129453998121) (lf 8560081977201117233194) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 3154239499) (lf 3228003) (lf 3154239499) (lf 3154239499)) (node (lf 132503030849709) (lf 6862972508620426952734) (lf 132503030849709) (lf 132503030849709)) (node (lf 114912858300559) (lf 7674485120582419595272) (lf 114912858300559) (lf 114912858300559)) (node (lf 110620845065368920025317422) (lf 936849882932019256) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1532059) (lf 138549404860440) (lf 1532059) (lf 1532059)) (node (lf 35737953558569) (lf 1080987063388209192) (lf 35737953558569) (lf 35737953558569)) (node (lf 974919) (lf 7674728314962298044424) (lf 974919) (lf 974919)) (lf 136905641320661)) (node (node (lf 22542605918217) (lf 954873085252239432) (lf 22542605918217) (lf 22542605918217)) (node (lf 12953575611) (lf 9150485886046581620800) (lf 12953575611) (lf 12953575611)) (node (lf 1843297) (lf 8560054952304818077732) (lf 1843297) (lf 1843297)) (lf 16980549853))) (node (node (node (lf 1613957) (lf 3277113) (lf 1613957) (lf 1613957)) (node (lf 61026049777679) (lf 918836583665713176) (lf 61026049777679) (lf 61026049777679)) (node (lf 128106595131529) (lf 950367284923760682) (lf 128106595131529) (lf 128106595131529)) (node (lf 1925227) (lf 8560145027595900534826) (lf 1925227) (lf 1925227))) (node (node (lf 927837191354310790) (lf 3342703) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 16308953267) (lf 9298023791147809767454) (lf 16308953267) (lf 16308953267)) (node (lf 62128917192783) (lf 8560027915313891016712) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856946281) (lf 1062953972912341052) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 104464276209806) (lf 109964249595944) (lf 104464276209806) (lf 104464276209806)) (node (lf 16711688377) (lf 8265096202707324796972) (lf 16711688377) (lf 16711688377)) (node (lf 8120901717) (lf 8707610878401625505806) (lf 8120901717) (lf 8120901717)) (lf 16712130743)) (node (node (lf 57727649128457) (lf 1008922877850550356) (lf 57727649128457) (lf 57727649128457)) (node (lf 12819226783) (lf 8855446067257749012544) (lf 12819226783) (lf 12819226783)) (node (lf 1876131) (lf 8560118002699601379364) (lf 1876131) (lf 1876131)) (lf 2040033))) (node (node (node (lf 13356032135) (lf 3293509) (lf 13356032135) (lf 13356032135)) (node (lf 131403384971407) (lf 1008916274136809496) (lf 131403384971407) (lf 131403384971407)) (node (lf 15772278987) (lf 950360688390766642) (lf 15772278987) (lf 15772278987)) (node (lf 68727060930605) (lf 8781478938181588418608) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 12013756563) (lf 3473785) (lf 12013756563) (lf 12013756563)) (node (lf 134152768077988) (lf 864785690750451752) (lf 134152768077988) (lf 134152768077988)) (node (lf 123709085573321) (lf 7231889363602151653384) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507192107217) (lf 8560226103384309628990) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 417827) (lf 927848737836482614) (lf 417827) (lf 417827)) (node (lf 102816351084699) (lf 7084387493895012302902) (lf 102816351084699) (lf 102816351084699)) (node (lf 1007691) (lf 8707800029585975410702) (lf 1007691) (lf 1007691)) (lf 16712130745)) (node (node (lf 6862972516324592599178) (lf 864777994168942616) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12953526449) (lf 8855446073854818779212) (lf 12953526449) (lf 12953526449)) (node (lf 7047258149) (lf 6494019617145101828134) (lf 7047258149) (lf 7047258149)) (lf 3252619)))) (node (node (node (node (lf 548883) (lf 3490073) (lf 548883) (lf 548883)) (node (lf 130304007577771) (lf 837764092583575576) (lf 130304007577771) (lf 130304007577771)) (node (lf 5302198343) (lf 936823495659749384) (lf 5302198343) (lf 5302198343)) (node (lf 7449927719) (lf 7674701309857208188966) (lf 7449927719) (lf 7449927719))) (node (node (lf 1663115) (lf 3359067) (lf 1663115) (lf 1663115)) (node (lf 7583703087) (lf 783713199668396062) (lf 7583703087) (lf 7583703087)) (node (lf 15906513101) (lf 1071972722542493758) (lf 15906513101) (lf 15906513101)) (node (lf 139104127393965) (lf 8781587024572645507120) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 12282159239) (lf 109962102112280) (lf 12282159239) (lf 12282159239)) (node (lf 105015642841255) (lf 1008911876090232872) (lf 105015642841255) (lf 105015642841255)) (node (lf 102762974726248130400632900) (lf 8707691939896383438856) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 7852679219)) (node (node (lf 88859811120685952352403462) (lf 927847081589628992) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 35738356211759) (lf 9150449853951027707962) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101305045) (lf 6494001601647080685604) (lf 15101305045) (lf 15101305045)) (lf 16846250171))) (node (node (node (lf 1089541) (lf 3260715) (lf 1089541) (lf 1089541)) (node (lf 61026184060967) (lf 1135002771930857496) (lf 61026184060967) (lf 61026184060967)) (node (lf 99135754527527676485861384) (lf 950352991003951142) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 108807456308923179341512744) (lf 8560090984400371990570) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 43433863667727) (lf 3309929) (lf 43433863667727) (lf 43433863667727)) (node (lf 131953275027628) (lf 7084369466302363254814) (lf 131953275027628) (lf 131953275027628)) (node (lf 936862535504150670) (lf 6789068426640514777096) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 132507192058063) (lf 8707718987882426777656) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 12550627475) (lf 878304192522305566) (lf 12550627475) (lf 12550627475)) (node (lf 66524279136297) (lf 7084369473998944649260) (lf 66524279136297) (lf 66524279136297)) (node (lf 1777863) (lf 8560226073697495678984) (lf 1777863) (lf 1777863)) (lf 16980582645)) (node (node (lf 57727649128487) (lf 1135017070347386952) (lf 57727649128487) (lf 57727649128487)) (node (lf 106115691307167) (lf 8855355995265201438784) (lf 106115691307167) (lf 106115691307167)) (node (lf 123709823844560) (lf 6789194542823244169252) (lf 123709823844560) (lf 123709823844560)) (lf 2056431))) (node (node (node (lf 1105927) (lf 3244349) (lf 1105927) (lf 1105927)) (node (lf 131403519221931) (lf 1080966172666970136) (lf 131403519221931) (lf 131403519221931)) (node (lf 128107668906121) (lf 1071972721200316458) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040960235) (lf 8707746001783609655338) (lf 16040960235) (lf 16040960235))) (node (node (lf 663567) (lf 3482023) (lf 663567) (lf 663567)) (node (lf 8929061901273685835922) (lf 9150485867354883948574) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 62127843418185) (lf 6494001586253917896712) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856913457) (lf 1062957271447273532) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 4362330137) (lf 131954482479144) (lf 4362330137) (lf 4362330137)) (node (lf 34638710399019) (lf 9298167914032467279916) (lf 34638710399019) (lf 34638710399019)) (node (lf 6510288921) (lf 7010555459613533536270) (lf 6510288921) (lf 6510288921)) (lf 2023607)) (node (node (lf 90067113590792198824411146) (lf 1080987068958376032) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 35738356260913) (lf 9298239982621621616704) (lf 35738356260913) (lf 35738356260913)) (node (lf 1892515) (lf 1044925280483246116) (lf 1892515) (lf 1892515)) (lf 1843393))) (node (node (node (lf 4899151881) (lf 3457353) (lf 4899151881) (lf 4899151881)) (node (lf 131404458745999) (lf 954875276826345496) (lf 131404458745999) (lf 131404458745999)) (node (lf 59928551710789) (lf 1062965522482430002) (lf 59928551710789) (lf 59928551710789)) (node (lf 110016824881924623630630956) (lf 936845484885508144) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 10182981044251920580612) (lf 3375485) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1499191) (lf 837765192095219752) (lf 1499191) (lf 1499191)) (node (lf 132505178579145) (lf 6789194527430081380360) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192074417) (lf 8781695118660283990078) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1466531) (lf 864793393975787578) (lf 1466531) (lf 1466531)) (node (lf 1126004372998078618) (lf 7527136373262611120182) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 2056413) (lf 6272631656766815633428) (lf 2056413) (lf 2056413)) (lf 136905641238713)) (node (node (lf 8633913991695749628042) (lf 954849988058529816) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1630403) (lf 8855446078252865290324) (lf 1630403) (lf 1630403)) (node (lf 7852564549) (lf 792724797909237798) (lf 7852564549) (lf 7852564549)) (lf 3449251)))) (node (node (node (node (lf 1204357) (lf 3227941) (lf 1204357) (lf 1204357)) (node (lf 11879686309) (lf 954857684640038936) (lf 11879686309) (lf 11879686309)) (node (lf 15503843527) (lf 1098994316682887176) (lf 15503843527) (lf 15503843527)) (node (lf 15638257831) (lf 8707800042780114944038) (lf 15638257831) (lf 15638257831))) (node (node (lf 13624500363) (lf 3375457) (lf 13624500363) (lf 13624500363)) (node (lf 62126769446957) (lf 927828389891735582) (lf 62126769446957) (lf 62126769446957)) (node (lf 15906611405) (lf 1062977069569114216) (lf 15906611405) (lf 15906611405)) (node (lf 9298240007368015970476) (lf 9003074054247129382960) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 3825410069) (lf 113262784528408) (lf 3825410069) (lf 3825410069)) (node (lf 105015642742935) (lf 918844280247222312) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311307415701) (lf 936823494652952584) (lf 119311307415701) (lf 119311307415701)) (lf 16846315699)) (node (node (lf 127005875298439) (lf 1008913531800387648) (lf 127005875298439) (lf 127005875298439)) (node (lf 34638576148511) (lf 8855446063959214129210) (lf 34638576148511) (lf 34638576148511)) (node (lf 16980353237) (lf 7674593222366639472676) (lf 16980353237) (lf 16980353237)) (lf 14020088513050675347548))) (node (node (node (lf 4630683653) (lf 3178801) (lf 4630683653) (lf 4630683653)) (node (lf 34637770743847) (lf 927841584031383576) (lf 34637770743847) (lf 34637770743847)) (node (lf 128107132035271) (lf 950373881725190182) (lf 128107132035271) (lf 128107132035271)) (node (lf 136904835899593) (lf 8707691958588081111082) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 96217938911367) (lf 3244397) (lf 96217938911367) (lf 96217938911367)) (node (lf 1466419) (lf 8264979101420431556638) (lf 1466419) (lf 1466419)) (node (lf 1712209) (lf 6125057697579801018376) (lf 1712209) (lf 1712209)) (node (lf 132507191861423) (lf 8707908139066776682552) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 14765211796) (lf 927848736225869854) (lf 14765211796) (lf 14765211796)) (node (lf 66524816023577) (lf 8264979109117012951084) (lf 66524816023577) (lf 66524816023577)) (node (lf 2023635) (lf 8707908112678497615880) (lf 2023635) (lf 2023635)) (lf 16980549845)) (node (node (lf 31339370061861) (lf 1117004870861127756) (lf 31339370061861) (lf 31339370061861)) (node (lf 105015911309471) (lf 8265069192104676802624) (lf 105015911309471) (lf 105015911309471)) (node (lf 876647) (lf 7674638258362913259556) (lf 876647) (lf 876647)) (lf 1958079))) (node (node (node (lf 9597689991) (lf 3244351) (lf 9597689991) (lf 9597689991)) (node (lf 105015240155279) (lf 918839882200645656) (lf 105015240155279) (lf 105015240155279)) (node (lf 8560262138234951729288) (lf 116010288382000) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16846282987) (lf 8707908131370195288106) (lf 16846282987) (lf 16846282987))) (node (node (lf 5436219401) (lf 3228021) (lf 5436219401) (lf 5436219401)) (node (lf 12013838485) (lf 8265096195010743402526) (lf 12013838485) (lf 12013838485)) (node (lf 7583965261) (lf 7674593206973476683784) (lf 7583965261) (lf 7583965261)) (node (lf 62129722499121) (lf 1071971067906097212) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 6510092319) (lf 1008913530458210348) (lf 6510092319) (lf 6510092319)) (node (lf 33539064422427) (lf 7600923345159537033262) (lf 33539064422427) (lf 33539064422427)) (node (lf 15101272277) (lf 828740400788733966) (lf 15101272277) (lf 15101272277)) (lf 66528306077753)) (node (node (lf 90068884532267569981440010) (lf 1117024662070427760) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 35738222010417) (lf 8855355999663247949896) (lf 35738222010417) (lf 35738222010417)) (node (lf 1990851) (lf 7674728330355460833316) (lf 1990851) (lf 1990851)) (lf 16980517057))) (node (node (node (lf 9195012228) (lf 3359055) (lf 9195012228) (lf 9195012228)) (node (lf 8781505959783715651726) (lf 1135019264605519896) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12249052440094493458500) (lf 950373882933149752) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 139104396091627) (lf 1098975073886765104) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 14295408787) (lf 3473789) (lf 14295408787) (lf 14295408787)) (node (lf 31339772698647) (lf 864791188308672552) (lf 31339772698647) (lf 31339772698647)) (node (lf 1080978823360118984) (lf 7674638242969750470664) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 16175177961) (lf 8707908152260916215888) (lf 16175177961) (lf 16175177961))) (node (node (lf 88255274378863047984037892) (lf 918841538850160698) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35738222026797) (lf 8855301946572114755638) (lf 35738222026797) (lf 35738222026797)) (node (lf 1728667) (lf 6789167512429386874900) (lf 1728667) (lf 1728667)) (lf 136904835801273)) (node (node (lf 59926672416811) (lf 1134993975837704216) (lf 59926672416811) (lf 59926672416811)) (node (lf 97926681079912863791333380) (lf 9298240000213807661152) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443580645) (lf 8560081975002093977638) (lf 16443580645) (lf 16443580645)) (lf 3293449)))) (node (node (node (node (lf 1204359) (lf 3162407) (lf 1204359) (lf 1204359)) (node (lf 1062946280693907620) (lf 1135001672419213336) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 57729259987013) (lf 950352989795991572) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076870068535266164902) (lf 792726996932493354) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1679493) (lf 3490145) (lf 1679493) (lf 1679493)) (node (lf 7583703081) (lf 1116979577059868702) (lf 7583703081) (lf 7583703081)) (node (lf 100948774286038799349235726) (lf 1099008065611399276) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129856929871) (lf 8707718984583891894322) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 3959676955) (lf 131952334995480) (lf 3959676955) (lf 3959676955)) (node (lf 9076626847213796245654) (lf 1008918473160097832) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9003002018649834406036) (lf 7231979435594699227144) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 13724936103172250681444)) (node (node (lf 1035927981061849222) (lf 1135012670153392192) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 11732417495893667069982) (lf 7600959383852160712768) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 2072797) (lf 6494019616045590200356) (lf 2072797) (lf 2072797)) (lf 14020088509751603462204))) (node (node (node (lf 11074084997) (lf 3227955) (lf 11074084997) (lf 11074084997)) (node (lf 61027123585067) (lf 1116992771199516696) (lf 61027123585067) (lf 61027123585067)) (node (lf 128107132035269) (lf 950357389318963242) (lf 128107132035269) (lf 128107132035269)) (node (lf 1080992019110461640) (lf 1044928579018129450) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 783713206178758790) (lf 3211631) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 11289920813158002606098) (lf 7822284265248361283614) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 5436465229) (lf 738665109706276872) (lf 5436465229) (lf 5436465229)) (node (lf 16040911023) (lf 9003074058645175894072) (lf 16040911023) (lf 16040911023))) (node (node (lf 105014032031887) (lf 1116999920575774750) (lf 105014032031887) (lf 105014032031887)) (node (lf 11511308769138242404376) (lf 8855301941074556616748) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 2023575) (lf 6789140487533087719438) (lf 2023575) (lf 2023575)) (lf 8121147447)) (node (node (lf 57728185999397) (lf 1008919579315667022) (lf 57728185999397) (lf 57728185999397)) (node (lf 12819325087) (lf 8265096213702441074752) (lf 12819325087) (lf 12819325087)) (node (lf 1892581) (lf 9002803831672416895012) (lf 1892581) (lf 1892581)) (lf 2072817))) (node (node (node (lf 10134610055) (lf 3547567) (lf 10134610055) (lf 10134610055)) (node (lf 96218744414351) (lf 1080969471201902616) (lf 96218744414351) (lf 96218744414351)) (node (lf 5302231115) (lf 1044951123838697520) (lf 5302231115) (lf 5302231115)) (node (lf 15772246187) (lf 7010591507102250238000) (lf 15772246187) (lf 15772246187))) (node (node (lf 3422724115) (lf 3375481) (lf 3422724115) (lf 3422724115)) (node (lf 16443187365) (lf 9150666011339979096094) (lf 16443187365) (lf 16443187365)) (node (lf 7584096337) (lf 9002758780282980319240) (lf 7584096337) (lf 7584096337)) (node (lf 13577312605488242360368) (lf 1071986461069115452) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 794689) (lf 1008913530592428078) (lf 794689) (lf 794689)) (node (lf 105015911276699) (lf 9298023799943902789678) (lf 105015911276699) (lf 105015911276699)) (node (lf 16711950553) (lf 1044913185855340558) (lf 16711950553) (lf 16711950553)) (lf 13872496543862660726840)) (node (node (lf 102815948431499) (lf 774706000279355416) (lf 102815948431499) (lf 102815948431499)) (node (lf 11806208975238779568176) (lf 9150593976835685220424) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1876069) (lf 8781587017975575740452) (lf 1876069) (lf 1876069)) (lf 1135043461647171776))) (node (node (node (lf 13422895236) (lf 3490127) (lf 13422895236) (lf 13422895236)) (node (lf 35737416622125) (lf 1080980466318344216) (lf 35737416622125) (lf 35737416622125)) (node (lf 114912724082885) (lf 116011630624828) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104127639725) (lf 8781505959779352690736) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 14295408773) (lf 10939072536) (lf 14295408773) (lf 14295408773)) (node (lf 105015777091763) (lf 864793387331960872) (lf 105015777091763) (lf 105015777091763)) (node (lf 1728595) (lf 6789203534629336137736) (lf 1728595) (lf 1728595)) (node (lf 16175177905) (lf 8781713156148537688168) (lf 16175177905) (lf 16175177905))) (node (node (lf 15369281669) (lf 1080971125435793466) (lf 15369281669) (lf 15369281669)) (node (lf 1423172670715281452) (lf 9298086854736732602422) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 1126020867216195738) (lf 7674638249566820237332) (lf 1126020867216195738) (lf 1126020867216195738)) (lf 2072827)) (node (node (lf 33538393350181) (lf 109955994943512) (lf 33538393350181) (lf 33538393350181)) (node (lf 125907840344261) (lf 950356287525617672) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906676933) (lf 7010591501604692099110) (lf 15906676933) (lf 15906676933)) (lf 3490065))))))
set_option maxRecDepth 524288 in
private def p29299 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x349c01b83eb02d2066c0ce804f00c2329c04188d5153e34841878d0101be1c3c00887210fca1f8246ac2ef1ede32cc3028d35042e0afc7b085fb08aa202c7b18d0b1a5e1d5c2ef887b067e348418788d4981705a41248c0b030216fc2e08f6c90f7085c0b4816502ce33a46808249181606042df85c103360b0c43d4c0b802600540ce85c903d52d2610b816906962a7c674824910f6079c2e0801503012a7e1a78d1690f709240f4433f9ede085c7b08d270fde34d47b18d0b02d201140c085fb0c0234bc698875710f60cfc68b48d59a021c3c54f872110761f9647588d2867f32cc28685ef1a160f343ca872511aa1f944228f09067d21ee3008d310b7e1fbc69a82bf042e3d8c685816905de067c0cd8061044209246538ce91a2e020c0fe83cd0f2a21ec1c04a9f81be0aea121c237048633a2446c7e910810916093836e8487088412282431ead222630285e290f7073c430cf73109520160b481808feb3c2407642bf857e34d43f7c605042e178e0b48f76883f0b6468042bf99ae085c0b48805057e3de469742bf842e3d8c68582f51a42345c0b1860d03660afc3c887951a6218041f286ff0d26191c32786551a6633a411d82f9194e020c06388210fca20ac0eb837b03a50be612b82b085ef0f6450842bf842e3d8c68581b30c1a1d5c2f18f6f19660afc318841d10161c9446987e3103e085c7b18d0b0eae178c7b78cb30366183415f8631083a202c39288d90fd2219431682f905ee2184212841f1a4d10961f6804d0c0e101a20fcf6f1966107440582171ec6342c0d987570bc61c6c6078c0b181a0fac1f98037084a107c1fd852b111222343fa87ef112e21ec7ba8f7f153e34c423986690b522d243e98b46953f22f4362860d181e180434a86470c9e19546998ce9153e031c354845f093d3dfe10b8f631a1606cc59248619ede32cc23688611a4e0fac01b83fa90c3085c7b18d0b05ea348443084951a61218636388498f6e34ca405c50b0a1a349c336c3ed009a181c20442bf842e3d8c68587570bc60bd469082bf1a023dbc659816911561f9445a88d50e4a1c7c285850d0b76349c1f6804d0c0e102c2368d17092a34c4339866d03fa1b1c6748d33011a0d741258f20900b335c7b78cb3042e3d8c6858f611a4e0fac2f780370a1a3df469787570c1a06cc7bf87250f22201440f87e310c222a41fd862d08da1b1433286971a61201668581b30c1a058c659818908b60884005880b0d8a18b445587e5100a3c24077480b9966342c15683cb067a3c2442480ef0fd71fac4054f7f836618340b188d311aa1f8c3f2881f108a22ac0c4833d0c5a08841e586c505593df610b8f7b82d23de62fd8f77808a06027bac5990a413dce4758828857f058c7b78cb3042e3d8c68580df0e1e0bcc15f883b0fc621844698f611a4e0fac2f780370a1a1c841fc87530eae107469787050c853dbe10b816900923dbc698860103013dc641088ed10793dbe02482171ec6342c0b482d705c6345c6808d350f2a059c38785e9030216fc2e085fb1a5e1d5c38f88d30fc6207c41d8f6f19ae3dc415e834b06a633a404681ec9ee30bbc178819b04a234827b7c16703660bcc22d800b057d3db60ce801d03d53dae29983209ed315647b3c5990a3d3d8e0b48f611a4e3d8c00a802f009232cc16882df1a0234d468b816701be1c3c28680f110061f8c41d82c106960d4c1a68ce91a423d9612581e69ec73d84693816903020b7416882df0b82177c3008cb31a0234d468b8d3101be14340b3870f0f2a1c8c46987e310760b041a58353069a33a4690824b03d13d860b4804d0c0e06027afc8b71ebb237440b4f5b8bda00d40bd4f598cbe025c0f64f57994e34cc0488d2d8cb607aa34dc58f0aae16ba34bc6970b821a6a063c16500a608e40c540c5818a007406348e791ce34b45eb84bf17b534b626b84cb17a52b3619a832b066e27ea54ac32f067228ca473c4dd09a213145f1486f80a218340c5485d87d600e41fd83f710ba10842868cb290bb34d42108d2c901f025c2bf47f38e2617dc39d47f1812219540f7464591c6239442e45298c8a2a545678625159910b647388e90fe21fcc437880f085a14a408e4f55919e21ba695ccd719ee088c6744a9f953e08ec69984211a552a7e674842119cd19163228a9f0c462a72322c6270c522b7a321c6450b7e190a7a9c70905653d4628185570a813d3e0d781a3198d3d362718461095d3d2e09081429e93110c21985409e8f196c3614f458cba07aa7a1c3731e831e3c3c685dc9e7f04ac016445b8c1a063222ac45b0a5e115279ec3ed0a32180c2054f3b8cb2195c2bf4f39824604940164f3791323cd647988809e6723cc44c447788be11da798c46909691eb62a087ad0afd21fe3f9887e9e5f104423084e1095d3cb63c28f2b83b20dc2794c41109653c9e3c287aa9e4b118424c4f23999e33bc0d98cf89e43196c0f7436d83ce07ac093865d0cbe15fa1b5c36d0afa0daa78fc64b0cdd3c76305864d0d4d3c6e083812902953c6635c86bb01853c5e13681a09e2b17dc31d4f13825a0512788c55506621d72787c6cd0d923b62786cf0d02be054c56d4f0d958a05545e44f0b82420512784ccb3022e342a783cd331a621b2c67b4f058b0a168426a854f0b51022e045808f0afd08fe0b2823f069e0742781c16102ed) (ReplayFast.packedGroup 6 0xc04695816f181a3f0c7e0801f00ce019403082cf194e170c2e887151a2e3eac2a08fb3102623ac4148aeb19d209747de8d210eee3e7c7dd4fc399ee08ac7d183011a5605bc0088cc502c2172430c86171f5634cc6978fbd0d9e179c67481751a2e3eec4098d2111d609a44148ca715d7020c5754fc184560c040b7819e9e2f345c0088cc503e60c040b78fb3102623ac4148aeb0106329c78b82691f7f34cc690823f8c9a08fa7decd2f19ee08ac1808d2b00223314130825d1a6634843678d1703fe3eee7d983cf1f7320547b782a29f470c04695816f003a009404082cf0b96345c0d08fb3102623ac4148aeb011a33a2575c011198a07fc0b081d31f4a19341a78aeb1a6534ae0b782211a563e0e00e80250342172c1674d2b844205bc69581a1003e01841678ca70ba2089c7d14d2b8442172430c81ef1a6608a4674422b99ee05bc66b8f83044208b4695822f0456329c6998d210122196c1ae81ee9f0733dc7c188eb1026345c7d9c011198a07fc7d882d51a6912462fe8011198a00bc01c80351a4e32cc1f6851909213ec60b085f102e93e0e66b8cf702de0044662816105a60b546598d171a6a07fc7d98f8319d23ec41a78d210f6e34cc307864d1f213e0e0088cc502c233dc68b81ff006a05cc40b88dd116e17c47dc865b0caa3e0c7db4fb99a2e0044662816119ee07fc01a8173102e237442788b70be202340f681ef042a34c43ca8fb704ca34841e783849f6f34c46998f071f6b19243374fb3802233140b08cf703fe32cc01a8173102e23744278cd706963ec47d78ce89f6320a440f81d1039e16dc004818a9f5f0d2c1ae8d21079e0dfa7d6c34b002233140b0887b19d20d746908d17079e1e541c04fab802233140f881f303da33a27d4c8171f4f2374427837e9f4b05840f981ce9f4707bc6744fa18d8a1a427cfc6c50c793e762ac85409f371dbc6854f999e9218fa3b1c61702d600446628161181a05ec2ef85ed0be217cc6988d351a4e1c4c1f685dd0cf618f431f87631e920c54032819e9f2f05842f3817a9f2b019c0cf4f9380963cf2456c8dd115904c63278692825f04c4097802c9f23059440f882903163e3e00481d29f1b053419d4f8b909234827c4cd3304de329a7c3c82d11aa031a7c2c64d1a653e0e3ca8d309f030d2c1bf8d169eff04bc1b748d384421fac0298d2111a6062a7bcc7131a693dde3008692981f23744274aed8b3e1eaa46dc163044206240c582fb00a634841318ca691a7183c1328d328fd708840b182f50312061c30780531a66099c65347e38cba15fa3f0c0cd194d19d6285850d1a4e17a61f68491892a102a241c3eb0bde14341fd40ef8922120c2bf401182d203bc0f88f7701de004467b86011a62080c68b40ef808a03ba20fc8eb107503be20f8d3501de342c2f4870f0ce917a60778d0b0bd219d61688d008bd31f8420f8d351a2e34c43ca85e915da32cc0088cf702ce0adc06f86750fc620ec160834d1a421fac2fd86071a5e349c36a83eb1ef221223f5cd1715da32cc06f8167056e19d43f1883b05820d4c674816904220602391c72301e21fac46d4675883e34d468b87e11a621e542f48aed196622cc46987230a16143469383ed0c0e102c23686748fc32bb465980ef1a16345c20f8d3502d218040c0821305a233a46078d0102ca0d4c38780df05821f8441f88dd10593de6324860b0cde16f445988eb11492bb607782dd1a152bae1358d2091af20a43f188b990960dfa403c617033e18f403280670ee21d942a047e987da102a33ac3ed083e34d468b8d310f2a17a40088cf702d2303433986750c8e1b1436a8f071a5e18442ee863d0e821f9e3c387188faf231446c40ef802233dc68b83d7083e34d402287d7042208746748c0f1a6205943ca80ef19660b5c68083530fc221841c040ef802233dc68b83d7008a1f5c10e841f1a6a34c43ca817d0bd20844674864b01de142c2868d2707da102c23686730e4b22e43f48851070903be0088cf71a2e0f5c02287d7043a107c69a8d310f2a05f42f4821119d2192c0b28c0f15d607140d58d2f19ae2bb433788b3116e1f8c3f38829100e235c0e987250006003419c80ee95db185c20f8d351a2e34c43ca85e90c96059400881690d8a3c1c31e87530e4a234c3f188290fc2074c1a780831a42329c1358f7495d7107c69a8d171a621e542f4864b002233dc44486c50daa3c1c69786110c7a1d4c39288d70fce213c1c248898cde0a8c7b788b48faf004467b8d1707ae107c69a8169030217ec3008d2f1a621b540e2879515d62b9c3eb8aec883f107c10888889eeb01840ce4f6f91da20e27b6cd33194e02447904f638332066c00e85c903dd3d5e30b8d2e883f18140b48f77181e33a40b2801119ee345c20f87e110520b7c3f18d0b10960f5c1bf441f99d20d4c20f4c0f99d2004467b8d2b044e303c0308ca6981f33a40088cf702d208846958229033a186469947ed8fda22ea5a4c8eb103d2a7e308876b0c7923563f3882290f7192c0e8480b8d221f9632886530afd1f860f887e0832f177401681970bba00b43a8810f06411f860e8864b043a34c219fc821057f23b44154011842e0afc19f8d2104a205a40088f76867f0afc43d8b49067d00467b78cb30c0a34d410b82bf1ec217ec22a880b1ec6342c69787570bbe16fc6058ce910f6)) (q (ReplayFast.packedGroup 6 0x5d42f6821b1a611d8e1138d0b0022331468b88d719ae1fd41068ce903e205bc0b081bf1a5e185c7e58d21079a0d3c0e7882d10522374475881710961d8c1c080390436349c69883ed0bf21e547bc85dc91af083467481f1044e342c0088cc5034a3f0c46b8ca707c3014c11c81611f9e062c2d885b702ea0f847c84fcf82c2207c41088eb11da204c41581750b663e427e1c011198a06940f881611a420bd468b8fc311d6204c7d7c1751f6205cc2f68d35092234c246bc25707ca21241138d0b002233140d2820d19d207c4326823b1e3223ac40988d7144a0f6468b48d7844e004466281611e1205d416d8fae90a3017c2a0484f918a21423fac1f1044e342c0088cc5043634c468b88d719ae06943fa82ef109d3e46041823903a5213e0088cc502c217b41138d0b02ea205c46e884f102a23b442283d906763c2416d8d350f2a0e123fac1f1041a33a446b8cd704361fd46984f1984763e423fac011198a05841138d0b0bda06940ba8819118a202432385d102de3c641a582cf01ba038c3fa4f918c1e3e427e6c60f0d491fd60088cc5196600d43fa4f19802233140b08d0b1a2e17b40d28175102623ac40f8829046e34840e88fbb047634cc37983e5056508de17a823691af089c6858011198a345c10d8d310bda191c2e4820d19d207c40b08f1902f6000c7e58d21079a0d3c46b81d49f9705bc128830f03353c6668b864703e200446628161102623ac4148f1903aa0d2c7e44f19902623ac4148d170b9207c40b780810106329c030825303420c3c690823f1e3234ca7e4c647002233140b081d503a60d3c1108d21061e3e7a3b1c1f1044e342c0088cc502c205ec0b985e7034a34bc3b18cd69f8f163c28f422b80223314124824b19ae34840d287ea844f08ac16182269f7b02447de4fc591d6204c0bc4fc3903e20a411b4fb5802233140fc8161047e073c699808304b6329a7d6c5b7031d217609d839c844f004466282271a622174433c2051a2d21761138d310022331416a8d350be208ac1a581611a2e1e547d680111f6a33121f0cf731025089e1158227024e0f82113c22b044e004466281610ca20da43c283611a2e33a469082d305aa07e46598d35006a17c40bd8813103623ac44a882910ce08fc69986e9043600446628d350be21a4c34b85ff0bea11b4693885d1a5d0f866068fab07c13f0644a88669f7b09340f543e1844e086c1f04faf8be234d21f0c16f07c219547d7808d03d53ebe32a8227002233140b082210492093c1268cd71a66329c30780530dfe1a542ef85ff0bea349c6978039035205e40c58f979692204a1f0c011198a33a41f08f1783f2345a1f0cfaf005e004c674822b0696089c0b7837107c23c5c7cb881311d620a41568fbb802233140b0822104b23e140e84f97802233140b08f971a5e17d434a85c90c7a1dbc69a85f102f53c5e0088cc502c21bec3748d2f1a663e5c326881311d620a40e8822104763c5a7d7c0a3010233a4115834b044e004466281611a2e07e47d786970df61ba46978d330c9a075441688dd102e3e5c7dac03505a632ca7cbc0111f2e33127d9c16102f53ebe0518c0d0b3e022a7d6c17b102e237442783829f57121c24b857e9f1706a466b4f178332335a205c4850afd0bfe0088cc5040a0bfa115c22702de00446628d1704560c060fc820519d20bfe698808d0caa1c82115c011198a0b5469a85f105a632cc01a8d17044e05bc0b0817b102623ac40f88290456102c16782ef05fe0c046908cd7046e33a4106808d0e42079c121865b049a34cc653860f0ceb014c0c74237846e0d3c0e881cf0b6e00240c7440b802233140b085f1006a05ec40c88c5101205bc06e80e701e200ac00b8025181a142c2868d27081619d4674440b841a1c847ac85c10cba102c575c4930afd19d62868d27002233140b085f1006a05ec40b88dd109e22dc33a85f90bfe34bc698879507061c341a78f8a8ceb1434693850b0056005c0088cc50be2102c33a846d1a621e54339c64b0ce5236630985dc8e4308340f6470d8d8e3ed2115c22705a632cc68b82d51a6a08ac3a982c707ce0d22115c70d0ba2170c0088cc502c217c401a817b1032231446c871f0e421e443ca850d1a62349c37f84950d21089e0b78011198a05846068cf7044e068c0dd8cd71a5e0c0430b819f003a007c033806504560b3c16982d50b86174438a8cb31a6a3eac2a080350be205ec3bb881b0c82225420e8f4910ce349c403c3eb0a1a0fe2115ccf70022331411381a319ae0c040b781bb1a5e185c0cf8061194e008c0cd822102c20d2c16582d305aa32cc68b8d35006a17c411581ff19d205ec0f28813102e177447588dd0bea20a44278fad1a6108ae0b081f30106073c41688dd102e05ea113ccf704562bac1a58fb30442201c67482271e2e004466286190c2e34cc69785e71f5d201e67b822b15d63ecc110830102de00446628c0d04c209746998d211a2e07fc7dd86c51e0e1b3c69785f5100d3ece180816f044e06627d7c011198a05840f982290c9a3e8c0e84227869600446628061194e345c7d98813102e23ac46e8829109e3ebc674822701063e927d7c011198a07fc7d74fa3905a237440b817495d708ac180816f15d63e8c2e5819a9f4705bc18082cf003e06627cfc16f0b9217440d0801f059d2bae67b822b1f46) (ReplayFast.packedGroup 6 0x89c685802f19ee06dc3748301102623ac40f823119ae08cc11b8d21073e33a413188d3194d0e7e11b8d21046608c466b86e90602204c47582271a160044662802f19ee06dc7e183e11f1108de11982210462335c3748301102623ac414881f044e342c0088cc5005e33dc0db816105ea1fac0c4818719d216dc7c742338022089c1188cd70dd20c0440988eb1052207c6858cc502c208cc674839f1a4208dc68b439f8462335c3748301102623ac1138d0b002233140178cf7036e08cc6748fc31091090e021802c846708cc653823119ae090c3748301102623ac45e802f19ee05bc04887f103de3c8478386471a6608bc7e642338462335c12186e90602204c475881f044e342c0088cc5005e33dc0db816f02c208b41f0805319d2062c3078d33011a3c82118c2430dd20c0440988eb105205bc0088cc502c208c4690830f073e3e7c17b823303de329c67488d71a6618640cd439f846234843748301102623ac4148011198a058412e826b04d23efc674423380c20662118c6e9073e345c1188ce904660bbc3748301102623ac41487f48dd300bc67b8011198a0f4e0ff8d16873f00bc67b824304660bbc69582271a160f4c0088cc5036e0c04409881511d623b4414883905460e7c6748763194e09b43744763805e033467b439f848600bc0b7826115ca3c1a119c2271a1600bc67b83d30486004466281b702de05841cf82210ec633a41308ae51a623c1c2f68201054608cc0ba4ae58caa023410a81ec8ec70e7c0178cf7002233140f98301102623ac41486e904da1f82374ccf7002233140f98d33047e345a1cfc02f19ee08c46748225044e342c1e98011198a07cc0db8301102a23b4422833b102623ac429814d073d08c61138d0b005e33dc1e98231011a090c1138d0b002233140178cf7036e05bc0f38f2103de07c432a8f071f720c02119cf6f102908c6121802f19ee05bc11982311ed9090e1138d0b002233140178cf70696090c69083d31a2e07fc7d48301844e342c0088cc5005e33dc0db8f7884870d2c1138d0b002233140178cf7036e05841ae8ce903e63de440988eb10521edc69982290c9a0742040c0950afd00be0b78243005e0c0468b402f805e05bc3b1824305fe33a40408d1685ff02347b2408195ca3de440988eb105200bc04082f984b23e1417c4081810234c45728f79102623ac17f86e91a66193478c8faf19ad1ba601787630dd22cba17fc0811a622b941218f79102623ac414802f0ec605bc0088cc502c2329c04183e119ae0c3c7e488d71a66186437481a10d86007c03382cf095e170c243869485ef05bc7c1408195ca3de440988eb105200bc0b78011198a058432582f905ee0074040808905fe074a17cc011198a0584110825703a6020c65342f7844e1d8c17b8ae50146010c78489f885ef192c0088cc50bda2b947bc881711ba22dc40988eb105200bc3b1816108da19c436283e505f2329c04181d304420ac2121cae5005e1d8c1138011198a05841a5835d19d2345c0fc8f791026205c47588dd105222dc7dd82431a6217b432581d50102020c65382f708da19c43628b2f87ca0ac2121c02f06ba33a40088cc51a2e07e41a5822715ca3de440988eb10523eec1af83610ec605846068fab0486073c040808305ee329a572c02f044e342c0088cc5034a06fc66b8fcb1a5d090e606802f06c20d7c7d5835d19d21d8c113816f0442090c00e808905ff329c12082391a66335c30c830f0341090e1108011198a345c0fc82f70486329a17bcd0b0146004c02180bf074a3c2417b424384822122017c24305fe00446628c0d024e345c10281f91a6233a41b48fab05fe1d8c1138d0b02de00446628161011a345c0518205005e011c6988d270caa17cc0f582490456335c40f81a51f8921761e5885c95c708841248fb519d10bfe12182c305fd2156607881685ff0bfc1e582430696215468b8fa91ef121561a582271a1605bc0088cc5034a06fc66b8d2f0c2e066c1248ce910aa20a4475884b07963e0217fcd210ec6089c68582ff1a2e0f345978ae7065a284242ac2271a1605bc0088cc502c206940df8cd71a5e185c7ab819b194e088404181ce85ff0b0c121cd210ec6089c685816f002233140b08243034a06fc7e78cd71a5e33a47ab8ca7047a020c68b83cd06020d3c50781cf065a20ac476885510b9090e690876302de090c6748d1706020d3c572424382de348412182ff1a2d090e3b182271a1605bc121822b103e23ac4098f7884872b8c0f381e9048600742e4819d19ad3f3e3b182271a1605bc0088cc5034a06fc66b8d2f0c2e3f3a180c011060233127e9c6fb0bea185c31e4fd18e861de27e7c24903ce00740ce4fcb82de0c3c30b825103353f0e3268f188feb05bc0088cc502c21fd40cd801f00c2172c30c82cf194e34cc1a580830c9a09040eb4fbf9a66329c46bc64d0482020c0e9476391ae335c3b18253041a33a40f88d171f5f01843fac7f51ef2204c475882902de06740cc8619061e3efa7abc2530c2e3dd23fac2271a1605bc0088cc5037e3d5c0ce476391ae335c1068ce9194e1d8c11e82411f5e34823b1c20d19d2020c46b8cd703e2004466281611a2e1d8c3fa8f79102623ac41481d30c9a3ebe69986191f953de60088cc502c23eba3fac1f1002233140b08d21069e073c41688dd102e))) (q (q (ReplayFast.packedGroup 6 0x512217c65503d50f863b683e887a7104422c43b791e623c21cfc42f110223cc435430191ca220a17cc3b7021a3c4a11bc88111e62032119cf3311e1075e44f88a111d105de01c8176830f15642cc851c82f716541fe851c805f02341308d2c801f187430d8540800f05ac30e8f94800b0044662800f19ee0f4c0eb800f19ee08840178d01002233140b0818719ae001469781bb1ef2204c47588291076001c160800d1f4a08da003c00f19ee004466280051a5e06ec7bc881311d622f4414818719ae075c11081610b7616e40e88ce904c234cc36786a4800b0044662816105f200142ef85f902f600e4693400585f208cc68581d7060232cc003802f1a020044662816107c20b04002817b0be20e7a1f0c02f1a021c3c1cfc2e11a69001e0078cf7000e348468b83cf03ae3e9c41f4301801e33dc17c8f79053e061c66b82331a16185c0eb8221005e34040088cc502c200d406f8f5b02f634c42d885b30b6a17c41608d3510821dbc462863d11861b8c3528d3285f3001c690800f19ee345c1e781d71f5108de674825f0fc108ce0038d21001e33dc68b83cf03ae08840178d010022331417881b71ef2204c40a88eb11da214c4228f8d0739061e0078cf7002233140d1802f1a02001c69082fb03ae08840b08f79102623ac40f883b030e002c15d4231883e204a115c5f50c79089e2fc8f490c81075e0038d21005e0be4680400f800e34840178d0105f200bc680822b1a6a1c3c0088cc50be2001c690822102c230341188ce9044e335c0b5825504a608cc6998ca70106075c41688dd102e20fc45382bd05820bbc1788005001e342c0bd85bd03f618243058d31033e34bc7e9806700ca1da43bb8540844f08c4674802f1a0208ac69a870f002233140038d210442058417d82bd10822314412882f046e329c12d8d330c9a183c11342378106014c7d681d6846300bc680822b1a6a1c3c0088cc5000e34841108161049a09241278ca719ae34cc17d80530c1e0af47b8818e8457004466282370456177c2f985ed0bce349c6988d2f0df608c41078655092a1a52118c2370456001c690802f1a0200446628ce906b60e7c653825319ae0c0417d882d11ba08c2180c0071a4200bc680835b04420c02118c5b502c208c21cfc007073e004466282370456179c69785ed1a62029413d876b1fa50e7e11b822b0b62001c6908221005e34040088cc502c2093c12a825b19d2335c653835b05f6014c041818f067e075a11bc0071a4208840178d01002233140b085b70466335c17d82371a66093c12d8ce9194e0d6c029818f104223b441583019f6a345a11bc02f1a02001c69082f90442004466281610466335c2db802f1a02001c69082fb0c9a33a41268ca700a6063c41088ed107a16ec15e4233849209547c28ce88457001c6908221005e34040088cc502c208ac11982fb05e2335c685824904aa094c6748d33194e0d6c30580831a5e075c3b7882d1fa62374698881703f60c02119c609000e3484110802f1a0200446628161046634cc127825504b633a466b8ca706b6183402980831a5e075c2fb86ef105a23744118187034a3e6c31e42338b72001c6908221005e34040088cc502c2183c66b824904a633a4653835b0106075c41688dd046320fc15e422b846634c40038d21044200bc6808011198a08ac4768815105620f41188ce9046e0be61a68d16846f00446628867005e34040038d210492335c17d8011198a058415d800502f508c60b0835b03f621ea115c821045634bc3b587050bee08cc69880071a4208840178d01002233140b0863d0c2e335c17d818f0002014c653824d19d207ec1188d16845720841198d31002233141158d0b1a2e08dc01a82e1196508ae0038d21044200bc6808011198a058411581bf19d20d6c0fd8fa310f508ce24882331a5e08dc68b417982c205e211bc0071a4200bc6808011198a058411881f919d209341248ca719ae014c17d81a908b63e5c0bc42338922001c6908221005e34040088cc502c21bec68b834d046207e4674824d0492329c66b805305f6063c41188dd10ae07c442e82b4846300bc6808011198a001c690834d044205840bd881311d6207c41481d115c633a466b824d05f619d46534227831e00240eb4007802233141138ce91e2e001a113c22700223314125825d19ee068c66b4007844e00446628161000e237441682f919ee068c66b826b04d23efa003c227005e34040088cc502c2205c45382310466094412c8cd71a660694326860f1a16001c69a8301046e34c2003c1610e1e001c0bd4301802233140b0839e846708c441f8817044e0044662816119ee06dc0d18d0b19ae09ac1348d33194e235c4188859117608cc6988fb7060234d41cfc2e11eb632ca180c7951a2d08ce0178d01002233140b083011a6a1c3c0bd800504650c060088cc502c208de248817a846320fc0178d01002233140b085b5046232cc06f823385820d4c68b4231802233142f88d350bda34c42f98d270096125479e4227802233140b0822719ae094412e826b04d233dc6748d33194e07cc46b882d11ba205c7bc42279a2e089c6748011198a07e41138ce9002233147bc83e11026329c475826f1f8634ca003c0070b79089e0178d0100223314125826519ee34cc30788db103e23ac40983d31ef100be0088cc502c2) (ReplayFast.packedGroup 6 0x1e142484fe98c9e17727f3c12705863f963c5836e9fc70ce431287609fc307941b84fdf8b3a15fa7eec013033d3f6e7d9886990d2207235ec6bd0d7217727ecc5ff080d04ae09580b302853f5e47787969fab143c7ad847c88ef162423b8f5b0a1d3f3e3be888e9f9b011c28e4fcb8f161eea7e4c411095921b644a886d08553f1e22f888e9f8b011c2024fc3808e3efe30184089f7b160c2a184cd07ea3d627ddc14b016302c405b802c99af167c66b88449f733ce409b4f2589ca3c927dbc6070fd13ed62b581369f5f0b943f982ec9f5b3ce47d4c59d026d2106420889c9f4f011c3f44fa5882213e27c0c69d0f7510362068f80873f0fd42c4839f0a213e8e40b85129f3703f428e4f95808e101a42fc85f0f2d3e4605c8f4a9f1f02240514f8d821a3d2a7c4c0571e95159e23d85670f2d3e1617081369f071d3c1e287ba9f0301ac22b407f80ae01e202fc05f00fd2ba638d8ae89ef31d2c16387189eeb022c0514f7186d215fa7b7c78b0afd0b162e5873a8213042416244ab9e7612ac2354f6d8bfa1a4a7b4c4630afd3d8e29e84ae8aa7043c2a94f379e6e143a7adc87311093d662888f351132168243fc87f11a13d5e07e873a9e9f041c0164f458cca1b72790c5331e953c463108778858b0b140744ae78c06101a54ac461095923ee2af88f38b2616ba476c5e71e0523ae2c1871d0b423cdc28948e5820e03a2471c521084a0bb2467c5f9080d10ae21587588db7199436d45278e3a3312215c5270855231e1618318918b012c20348bd80ba15022a9c109005910b62a9842c86db05b41b648b589d22b9a0bbc5f302ed22c60b68f628e1b178438642ff841a0bfa390c16d0e4122860b18f9090f70cd454a486f835a3d3a2d4c1b510dd0fde0b2887a857b05847ad416782ce0af2160c16705810aee0b382ba8317058c0c5418f82c6063a0c4c1630311074e0b281d2839f05940e741d582ca07520e8c16503a10fae1f583f687f30fac1fc43fb87d60fea0bac16102e9127e2d1849e8a271404289450f8a02143a2d0c5a10b5104f62d2813c8947168c25144a18b4612820b9c16102e51ffe45087fe90c723b4431484d91da213240ac8ed1029229647688b490e7233c43947fd919e1ff244ac8e511c5222e479888a90e323cc438483391e620ca447c8fb111d216642c88c691272164458486990b221a23fbc8950fed211e46288469013231440445bd91d616f2448c8eb117916f645285bc8ad3224c2b4488f911e15a2445c8910ad114ae445852a8b2b18340c6c1630319152e2d0854a8a3715642ca851a998b1cfc78841878a06061a241c0370905235e0b288d6981705b47de4b4382d63dd2017c16d005d2d060b68f44967f05b4790440387da100a204c3ed08111c66283871881d31424074419f82d6067a0d0c16b0341079e0b681e6833b05ac0ce419b82d6066a0ccc16b0331148628185208a3b140c28e446b87e211aa202c3ed0809101e1f6840688370fbc20d41ef82da07ba0f4c16d03d107b60b681ec83d705b40f547e780223312167c16f059d16462ae85908e931d243f34ae582da2b9259ec16b1ead2cee0b68f588417082c6054a11967a1f2c5084b398b26157427985ae94231f1c5a0883f167e18945088339056a01b414f8b3900fa190c67c4b398aaa164c2ae8b3b11c6239446585910b5e2ce425b86e10cca2d0a59dc76116762d0e3e08b429ecf015c03b801501813d962b086390ef13d26090810d0782052a28fc55b0b32140c07e851e9e7b15bc09b4f33820e3d2a28fc7330a3d3c2609683bb028d2cee38e8b3b0a063c22791c03b00ed3c662fb873b1e2f172c31e4f098b321c6c07e851e967b28440ad8b3c914f166428180fd114d3c1e20885409a6b10ec2a04d3391f221d6450887490bf217c47c4d2d8bf618fa2c8c59109da16ba695c32f0e7e1d72693c59109c61262322c64507bd1e063c187810bb934062b88cd78afa1eaa436c8e510d932ce2848540994f0cbc39f875e8a2314042884c0f8dc2238c47288ca981b05a4173418185ce06041744ae98a0203ac289418180920602573c4110d65221e26e8e8a90bf2284443480190be200243bc8fb10ed10be0b6842e8a37140c28d417b8a0605ea466c8cf11992b8e0d38cee93f333cc6f881a71b6523c66fb81c91e450c6e18d88f090b70edc42d481791061d72121c0f5048503fe07f881691bb04b40a548db8b2e1eaa469c6b50fbd0c6e47988e086330c6429f831a918715bc2b8836e9177140438e8512914f1cdc28f489f89520312441cf3511c12206090887d821a0f140a2486b8a063da2433c03b0145210e47d8842907f20fc43387cf15d1219e0ad89f890bb049c42248538e921d342ee48498a063d9a422c59f026d2106467887c907f2b9c0ac89f8907b188c3328ed890770efc78948398aa2188c3af445b8242116a2a5c54b09b216a2415c5070afd20a630b863e904b02c401648238a7e207e1d28f128e8b140c7e347418e8a1d042ee481781ee00b2359c6b3095920361d98f0a8feb1e243c385dc8fcf141c3f347f18bea18fa3f5c78b077e1eea3f0c5030a3d146e1fe851a8eef17d4349476f8a06146a3b1c8a1113d01fe20a854080fb01f4009807e8dd31aec35f85dc8ceb1ca439885dc8c130b0c1b545b58efa0de43cd449185860dba22dc3ab021a)) (q (ReplayFast.packedGroup 6 0x2f4c5ed44c3898e130a54fc5f7153d42860df90a0a0f3179c83c502183e64082540d01b15013d162c18f44a0e71844839513780b2407a843c65b210d3f9e1dc8fe682ef05840bb42ff82da0bfa28ec5570a39152e165874888d312cc258841908d113662a584d9113a3e7646686e0902f140c7ce44ab8e3a205c28740938afe024c255513585da0b94389873aa2670fb47cdc5991f3540d61bc9034a263394c74681f51da9402680488f8a25f156c8304fe5824e0e9c7f2512d8c76333c7804d2787da0fc4693512b8aba139c479458f8aae163c3b7512987da449e2ab858f1f35253e314894ea24b1a4c891c0a10d21448638e885ea23f3bdc74586cb1df1445e0aa814d123941c649286231221333e83889ce90df333c88b886f1b3206e466c436386c615fa88ec59f07e214144d2c1270f0a15fa260c4c1097613344d244c1936213044d1511b8efe0fc4282859f024215fa88cc3f107de1aca88bcccf19f236e40d38df6a22b04341905113841e1a52888c3ad059d1c8604687209e8b150c2d0485f8b16217c289479f89ae3d1228ec58f0a391e6614c91108acb1e642b2879ea223199c36e48eb8a9a23aa84cc0910cb64262887c4090931400e046900307462b92886c013003a028a2f4c0470bfe17a2356c6b10d5a1772885cb13161a1c7458a510986f64032883c2d706dd44160a889fca2070234801510182de05b41b945a98cc217720b1c1630b510b067cb8178846308c416050ff80b601da823c045208d43f62e08804a1f702340f350f98c2e066a87bc5fb21eb00fc40250518c5a41440bc50f38fee206a878c5c90d29438e1a7900ca18307740ed90e32182067a877c61721db1bdc11550eb889a01ea874c339065e439e845900ea1cb0ea41f450e38b9a065401650e18c2e067a86fc05b00ae09d286ec0990059436e30b90d980b6067a86bc64b03a5435640e87ed0cdd434e5e58155158d218643083828e4b18640cd470d8e4a1c32868c0610331433e32486709e3b127478e50cd80b60672865c05b0331432602d90c78c2e0672862c76b0e75430e7cb82468e3f17c4387871ea183008c2ee50b580a242d285fc619033908f611e808303a542f6214862ea177123c81d50b98bce1b3c305905302e9091e0298247216942de02d802ca16b183c0c546818d021772859ca9302aa2c3a858c089018142be029860d031542b616f831e95fb0bcc57e50ab80ae0302854d0a71536056c4ee50a782aa053450250a58c322d0a851d0a3037e06f469150a39baa072466050a183760704677509f8122097c0f5509d80623c0a84dc4410849426613381ea89431a8c26384a097b72f6c5eb84c117c52f4e2698bd2898712f42618bd497a7131c26c8bd297b712ec2668bdaa12f193c34846af89fa12b220bc6af082e12b284ac4470bf201042044fd58a8a3f52849c5870b41424608683ab029121b62a8862310d9423e04681eea11b01042fc8447080d2c6631286231631422e0aa89e2a113273c4e98969129a257c312832f030a380a843c24f03d5421616782eaa10742046e38d990362331a840d081034a06f466c50819a1a069c701506d929a24060ad89008b37233444e45978b2e166c3f44ccf999e06ec0d781c7196d333e83681c10352333a836d06d197541fe83f8e3f1b9e07cc738507fa0fe07d40ff8da6a0ff36e40fc8e26a0fb196c7f8507b85da038c1675079835205d283bce0b1b3207e46f45075835206bc6d850738dc608aa838c9d30c4626a24a8c6210046006c1f6894f12a201dc22b8623128d411e30088049d8b06a40d78db29c8f391c1ad834d1c7d391e76283531c8d4036806815b208d41be0eb875ea0db06d46c7506b89aa137c53950698b0a1682833c58509a61682832c0b9016600b2831c5c10d8541862cc876ea0bf166481748258252415c7858121028e03ec0858824a0bb15bc2b8837088d311a4016417b8ab205ea82dc65308d541662ac84589f9b010c7e64d7599c204546ba4f3f825205240a3810b1e7d415e2cc8f0b02520484299810b028e147404480470059415604480c29fe7135c7f950538c5e4146449881c9f5304847d4504f8af21262826c3a5025a0dba825c12d028d4126299853d08ad411e0aa89e4825304a40838144a08b21a41f548e582522392821c107103d41063ae831b0f3d40fe2cf903d824204da81dc4a909f140e622f84a0a06f07641b54f4f82163d3a81ac77d0cca1e72819c0bd028d40c62e88694a05f049c09b4fd58b120fd47ea502d82b627da815c73f200140a60f381ed04ce409e3c487baa04b19ac3ce502383e608040ff8e40a04307e40fd8e72a03f0384088501b8a9a406a80ec04b0fd1406e2a3855514f940662c48512a02f112421b8540a02b18543098540a027404c2574a819502153c5f8501384de12b2808ca85029a2b6256fc15115bd05960b281f302ed21560ba838590aa0e12807ca3b029a2ac2806cab7029a2932805c3f50a2140263b185a0a00f1d740ebc1d70b41401680289f502aa2a1a802c15b029a2b6a801c215085d40062a38fff8e3a162c7d14f3d8afa3cf27fec1271fc9100620080fb030d3fb67f684509ff71c743ae4ff9802a01e27fbc09100593fd605e84b49fe7199423d4f778caa3dda7f8c08d03d53fbe02d8f229fdb01043f44feb87e215fa248c3a1024e) (ReplayFast.packedGroup 6 0x40ba08fc2d507c63ff4871410588da047c082902f074e41741f4808d041a028c02282ec820b11b48c0831307962ccc332811f0b4a053453e871d1dc204148c4821705d916963c88697043a0bb208fc7530f2246041e58b330cca0c4c23684190d5e047c81783a71ffa15b482e83e905b21fcc106808d22be421c89a803b1f961704298853b181607ac7d284b5049213f40a688e7140a2c648408ddc823f1d4c236879108321c6c33285a5020a09f40a68a7d149a135c08f877d1e6e23243708625140904f6106915e820b199480d858d0b4a04e41f4838707620eb43db902516d23e9c807811f0efa29f451481051e6e02a4408813ca04b399475e900d201e1b3c3be873f22c93e9e09c8331201d1abe3018fa688331abc81243138f9e1062188c3130622150282fc59905be44f25b4ca4d06622da27ebc77d1f9e3f5a723c21b0d2d10661e58b330cca16648c0858d08da1d4c20c83e320be04dc09183431c8e438c43584fd0c862c6426b8ef6a1c70c9438d8e9d82724034853877d0c4a0c6c3cb4e478f221d4c34b86af11c61a4410a82cf0b9208ac09c900d214e403c31283971c8e3a727eac78903d92fbe8c78fd51475238e2fe85ff0a411abe2e185d10d2110661e58b330cca16648c0858d0f2211b482f81370af6238c38d87390e5a462c04e8bef123a246c5268f390efa135c3cb88f910ea11ec23e845f07e629e40c386bd08321aba5f7c123222204e48c683ad07d208345f78eab1d5e438c71b518d82460b3c1728211231a463e198833915f146368b0900ca223086c10e83e922220b928c5c59911c61cb439c8137024a048c2be905f02721a5c05180130032006c0228fcd08020b94298853309fa0b3c1d683e90f760c8476486bd017e239c6b3813b1dd136166c281151a1d462650c837b149946061e586c50fba2cca7e7c5a51f9d406638d9018a2f319540f4515f811a028a8a4c1df06e144f64359178a04b17f439d4fd5865e28127dec41909693dae2cc857e9e0b1c747ea4bef8672429a05dc0bb00592e1e2cc8520970315b42bd81368a4b149424f48e98efa23a2599c7cd020d19ee33d85dc94d314c47b54109824604224b5d15f1cad23a61bd90248eb31c748bd451382aa056c4f144ab8cd611ea083d171020e2f1c0ad8a5e820f116c08384ab150a2e0c5ee85550662144c22d8b830e7e1d62289c45b17061cfc090903f17ee45245f78599026d12ae28984ab12d5144e2558121026e166447444ab8a2603ac7de84aa8a2715342c2903f0956133438e85128957056c5344107820e2a142558bef01fa27344e783b320ad12ae22d8b830e7e0cc42558759a3021f0c5fb44ab88b62e0c39f83310b1215544e689cf024211b481f813717ee15bc25583f302420ecc4068129028e14cc29e853f021602243dd802d20761d62083cb3312d62ccc083871b10d623a2599c1070e3a1f0c289496d82422ccc785451382b62a32083c45b020e144c4b64b33828e022489e496d824204dc4b5c0fd11d3056c53f45138b3229fc4748b80820f15342c28107207e03ac2898f35113245da083c45b020e2a345c388e9998a23a43b18f04820f153408391768eb300ec22941078a9a161422d88991136203479a88950216041c28783f30a9a11b44b5873f198a1d6448f892120d618848bd9049143600ec86e496b92d625b426a917b1666027486e4fa588ae3e9422a517d80b601ea79bc3b71e6a16342a3871d0a1e45f43b044cd899a0fd479b85a0a2e70ec41f45171a2e245ca8c3c4b1096a104427e51858bfa460e84b90270d21460607580fd20022fba8bfc78b101e0dc22b2c66b0ac9238e47187e0a2fb11bc3cb48e38ab2238a8bdc3b710e216343358566a2f31094290517789aa41a28bac16905c945ce4f9815b15b1229e2ac88a6a2e305548084fb9813a3ee218dc31b0a45282e1468297141545be1ef885b0ac9232e35188cb10fe1b728b6c4d70d46232c43f879e91971a8c81c477b8cca163446588f50f3e1dec3cb516b8aba139c1e94c0f85360a5441f475f981e1d7a8b4c3b5118d459e43a88d0a2cb1d6418d8796a2c736ec8108e28a2c33aac71b83531d313cae1de878b1a953a7e6308c970d9e327274dcac7029a298a6a5c1271e55350e6b08d4303f2352a718ce311c923a7c1a98ec69c633a6c720834d1c613a6e1ad834f1d35457e71b87571cb1457633486dca2b708ac2fa90f09d93095412887ba9d8717042e486409cf305bc0b5831e9afb35f41ea83d11b0f39b473b850d1af535f66c383db1d0235f42868e789b0f361c761850d1d91456622c845322af17e43f4515580ae454e01d807a91a70ef44698fcaa2a3048c0b782cf0bae3ce2890c15302be2b5a3b0c5010b12222a3add03910fe1b7a291c75b0a461d821cfc4cf0c460e7a7e7c11f1f9d3c4e2a39120925b0bb41728713059d24ae495892d005921161dd8f128487090c422514f8b324536093914781fa04da42ec85d0086451a8a5c55d09ce16ba8a4c58d07ea12aa8a3c7851e5a0dc40f180a29f031c6c8a1477b8ef63e028a1c593228545160a989f6a287155c07e87e0a28304341e08f0aa27f054c4ef500b8b12402a89ec10b01c200b24ffc6250c4627fa89dc15302be27c289cc3f30b1d42e60dd90b8a05302448144fe38aaa3f8a1cfc545073d444e32a911297b7)))) (q (q (q (ReplayFast.packedGroup 6 0xfaa8d5c083039d46a60ac8a10a34f197c0f55151821e0c723bdc7f50ef5402e0108027017d3c962c38f249f3f049c8a845458a8a402a54fc6eb153d361632f8d8485ef0c3c12e835d05ee3e7c0f750c182d64302844d189211125461f78950a06b163481a4eeb80fa0012774ceeb1dd21b1c77351a5877a3f2a797c62709b12c2e797825b22fd02be57880af1615468e2fc870a8f3301143cc51a187322d9a8cfc78b024e0dc4407907d0a6e3f2a7f5c5051fd51e762c3879ca33b3b8472281f71ced466e0c89168a2eb05bc8ba5199866e28c2432c80910c93d562848507059d3c963be86671ea9139623084e5082e3c943418679105502ee7d587aa816b02d405d51978aa60c828aec29922b9042607a8108a2ff11842708fc8905717747a0882a8d67118427286b2a2f7139454a4d2f9a5e376c0d38e14a2bf188c26c514b8efe465289cc8410b41329e3128ca6a03305bc0b482e505ce03ac80c51018bfe1fa2505c12722010e4e407809503d509fe5058a2b04fe286a1c8c391072544ae0828b1ea1fb096c8ca5041835a42d2439c10f10e5401e0b7816d06d5236e39b88da9ff717e431e476f8bfe17f43b748778d4621da28dc17b05c2146a7ebc15114ad3f3e2e486929f8b14f48ac4f818baa1a4a7aac37b0f39214603188509e0b1c143ef4ed180ae00b2695c5471ff510ae38e842a96a3151c38e8d2a962f122c7e24af3808a023410890fd03d516d638e85b487270e4c5a84803900603b2513c5f31f6523de12a82ac91df164c8174885811611aa3bdc6e9232919162c5877a8a47191429148838b1616d243fc87f17ae18a4590487f8c4a188c58b48178802205c07f48798a9a401a43bc6df10fe128a439c74f110510ae267842a90bb049c42e442b8b120fd4311842a893f127c2bf485b85362c9a3ccc21122bd1d660f88f748aa3189408345258e9e0ee47e544038bfe100a215c55108550f7e42d83de8a1f1cfc820440d87ea3b42082c105081a2bca054c0a90156289a206c7c1081910ae28788851e6a3d54470842a881b054c206449f8f1645fc1b884778cbe11aa206c14d0b26298c2c687cb14be1994782852514b6140438e840d142223dc52c845f01563f5c4658a431e562892206c71d0a8e157426b82990eb244e443c87fb119218843cc869d22f6452c52c80ab08ee127c06d83f308191496782814d14c61f2c52f866509ae16344398a1111ee296422f80ab119628942928f2b148514967c088ef10ee14947e748f7a2563c12439c4d70b1a05343ac88c90f321a748bd919110e623dc4749196a2f7117422f8a5909ce3f22782c14d14c61f2c52f866509ae3c1452a51398cca135c14c875911921b82782d1391e0a296a89cc46d0e891d66438866b22f61d6423c871b2272296a8cbd14f14853e063be8f810f2d11ee47c887508f545ae2ae841109ce114a2b2c37d0ac9159e43883b70acd232e26b828f11951d1607e85930aae3f343a24fed89ce10442ae8fed22d546563a783c30f75464e04c8552a323135c334847a901f203c1b6475d8e7e0cac3ae4af3820a053409c913b14b923a62c688e8853b46445b1829d15e54646142828d164d1ce607e87388f371c743cd518f8e9a1eea39cc7391091405e80b8640a31b0e645ad518b9e72205e2a98816801f003c0cf51898b8a173431e4e1b9bc23adc0d28e1aa10316fc84051658b8a173431d51618b8e173c31e4fa38a8e3e8a89ac08900ae02fa7dbc04d1f6d429e32a81eea0f717042e4863ca06311343214fe382460b3a7cec08d03d93b0683d82e69d7f022405f486b8b32148443588e31f2904163e781049d7706640cd8065001d2b9e7708e9703fe37923a2c5570e8a2b9c28e4eb5826615fa734c6cb1d69361604b81ee902f105440b45638b8640c223ec65503d9041608287c31cd111e623c856308f90c4e1898d849cd3053454441058f9e0412605c14d14052e567ce88f696670e9c1f44105820a44d460548cfa14e17fc2bf878f0d2122ee21f88ce9107064419141058f9e04123bdc547117504162c6810501d62ccc89a86651cd21df4441877b16070e9c1698ffc9107406c5ca8a4d160622ec4418fe29cd33c4c3cb8a7d164623d444a8fe28ef7458489a901b020a2ccc33280eb0b1a1dec75f8bef22ca3f9c45d8f131e6a1df44708a4d1fc62c0a3bdd16116661b143c8846d0ea61dec1d68bef0f6e0f947608e690d9e3aec8c0c5f5210243b23bdc10516661b1423687910d2e44d407583e904fa083c3bd8e9d824e1e2c1b8477ba03619942c68e9d17de1d3c8b288bb06021dea8b2ca7d06722c8a8b0d135020a2ccc33286c50f2211b43a984191e3232d416d82e123020eb41d383b117de45948479160a303041459986650ea611b43c891350d8a106478c82e105b632d41f48ffd22ca1c847185165949a2c0c31283391d6d3af67328ebd0da23aca89ac0fd02094446253857ea1c7105422b50a78bfe194c34850878bea18ec840c5c90d21409615290e496670f2c3e78b329f4f015c03b4f37843a1a5a65ac5c10ba21cea082c7cf0209204675b8dc90382343a189c117023232d208fce651d6e1b3c75e410587962ccc33283132302163423681051816047c1f388111d2e0a7c853481187c6302c3c88697042a16944084c0b8e3a2da60a68a7c90230c9474e45a5a0ba) (ReplayFast.packedGroup 6 0x41c438e8d6a928b1f2c4a24b8782be24ca4a2c93302be25124dfc0fd170d25164998159123924ce49989bf132d24ce4a2890d00da25e44ce83390046006c03b89330b9a17143e58881133618f41a486251a1924ce499814d12192e0e2ac9132938b1c744c9497992f227143e489be938b1f1c4bc87c9132d270e13680c29383056c0aa88fc937f056c48649bb88b62e0a266c543099926460aa899692f3057c0ac87c71239259e88d89289293043401480232282030c7a5493787da0fc42ce8498922f26fc48b87c71385245e4df8917129226441f68337138224dc69289792236271444089670e7e449c4dd4d25937e340e3c58593024e3faa4e0c9171292053c4c849bf922e25244c8815d137d26ee4dd89b19a561c7447083b7110525760968fea929325243e189c4929325248a787cd1292049c3e789bf0f92270c4ae80eb026e16744d889bb0e3a1e442eb85c50e76174c4e0869109a6199427c8efc92bb1f244e189bb0f9e26fc47587cd09be27024a4c95d126e46e44a4495d922e1f3c0a889be92931f0c4e287c9138626ec38e85d70b8a1cec929896700560b3c48b801b0b9a008c4a4819f00ee01b46818cdf05f606140a68d2512ba0ebc49b52538f9e26fc22d8155126d49463d28690a49f15d42a0467b8d0a19ea926c2531685492e3f28776a4930124402524799e249160668ca4830330340c0522b997e06b46c94d83834e06e49154cb1a48a360c08c8cb0a48b045c08a8d04a4871f0450f524186520cac50e523f82b22872919c1a51cc52d3e2bd8498943f287c919923f169d48f63e78a10a27f156c4244a13a27e48fc5094f09817a3c2289fc7cf247a48fc89f450f8656151c38e850ea27f164450a855d1422164c2d784b70f82287c3e38a1d227e2204506832b0e7e159c8dc8a16a47f1f3c8d4523d8f9e2ce45088159143548ee3a38540a4730ea48665237a46e398470081a31b8948de91b8db70356365a91bc1a5036e37d291accef19a2068c65e49df82aa056c4ef523382b6287a450c033114148c670181bb1bd948be8a48cd2a45b06ec6ca522b9bce37bc1a98deaa45309ac3924825875e2092913c19b21a206642e680131e7d08de1a18a10823b08dc08e52258bea1b8c34948bb891622ea911c77f0afd42fe12a90bea4431504186800e8817011c2058f7490cb0d2c1674807806e201a241c483006e1434432521f80b201da90ec44100f1486e0208fd890cb21940794723883a01e206fc50d006e037c3878722a2df199c8b7521990fa15f47c152179e9e1502255c45f0955326636586d51931319662b879518c9485602b8f229ee30d9c7b84b7781fa212232cc65908d528f651e8b8302b22dda5c1ca3d0f9e056c5c14f078ac23c1a909c3e51c3d46b60b7816b063122862f291ac8b7304b43c583bf06e116de2dc818c8013183c326823b0011031e5a48f73018e16dc4504e4b9c96365c0da8d2e9c9705c40e08d2e99d3392c2138ce8a31f066c392918ea42317d4348520f878e02f43dd85790afa12d429e814aa41b02c41318128a4172cec32a808103d911e61fa8478a413008401380c286eb05bc0b683749f4716247d145678b121994695871d0ace238243bc0ad10ed481e3db8274a40b303c508829105322c42556c0c919f52a9e2e882ce954b1cec175439187222a9c556838b15492a9e1c4838f154d47d63d7808b23ea15fa901ce7b1cfe1b1c73e52019d8a37c28ffc121126624c479c4391871a0e42442c8850afd47f627380c09f9f16fc7e751fb996a3db220dc43900ba106a8fcc16b02da09d28fbcb5515520e5c5a951f59e76129423551f38e120ac28f8c13f222140860938365101d3c3e8108f0f1da61b1c76a50219dae3b6c3698ede9b47368c81190211c3d368e6d88dd103ee368a8f7c017059d45260de81b11b25382670481a51b993f6e01c8fdb07d504be016812f22913e5601e8fa68417082c1f44f87854a0fa24b6c0f912d93cb60968f2c9ed33da42ee4f2d87763cb2471c83b077e1e2c29c853f2362024c3dd4897821a3c2a2d9c6830bb9168e25d90690b46225a0f5c1eb074607b202fc25b207612a42d6905509ee1ecc02f42319f0e22820e7c1cf03a2000c00685b30b7608c47d947e191c614843f084950ab23e528f6c25f0c2e2d0a2d4c5050a0e15cc2ba85a8a3d717e4204423d8c9608f28f4c47108460faa1fbcf7307ed1a560f88694a3cf14cc18591e0857b081415e51e58c9607528f1c61723c3001c0cf80650a813d7e7af8fb2a187430c0bc4ff9803a3fe28efc01d002a01da3b4c3090ed20ec41a450cf8d96433a8eec6c9219d476e227807ca3b317c401a8178a3af179c0bc51d5834a05e28e9c827106200260c5800903a5474650391d1165205643e78b12a0670ebc81951d182b6281a8e7c05720a919ce0fd86728df71bec32151cd82b244fa8e5c0df01d947168e28fa59f4a13f289dd13b13ce055452e51c98052006c05151c7804e006405151c58ac2157c27e51c388ce12d28e0c01f004a030a837c54d20dd46fe04881ee85130a246f851bd8122079a0b1c5e502c60fac4318820893f1e2c24f51bb825a1e2c3f5909906e146e609091b78b32451a8dac1211fd508b6029822d031546ce6d78dc7035e36428d8c121028d3f1e32e81e88b47168c2c28fc6a35f1d3c3dd51ad884e)) (q (ReplayFast.packedGroup 6 0x3134023860d0da618bc316841d0eae3efc6284175834a140c0ba85030b61002e281800b0b6317cc2f68c470bd23132005c00b104220540d2850302eb47540ba8039188e17a40c6ccc51885002e62282f5034a140c005841f102634942ca818d189616c48ea80390062311c84a8bfc9a4b0694281800100a247548eb8bfd0be6312c84a8c468017002c62145b799b22ff2005cc4505ea14dc192853903060c840d285770aea141c2848371059e30fc1a682bb02ce002c2db4cd98076141428480891da1331610281f918993246296857e97af182c01881c1085224aa5eac70909f92e1e648842719252e0e26d84df17ad270e2818f6a92bf008c01480be92b7054c568436589ae137c5ea433f8e9e0f220e9c64d047642d419f81d286c70d941b148d98e962362481c95f0f9e256c0ac8902937f109c698495f92be056c481496192c2266c147895a92c30a841458960870b0e147d94381867a0e041778864934f022425480611385261629f91e692fb0e448fb41638066058a49ec28f1279245601c891483a307d40e844ab8b1a12aa06fc5ef01bd17ae2f591e88ce717b433944cd8b0a13324b1c2131eed25763279224900f17bc4034873878621ca23bc21d208d025e04b847692af025c8d3494fa23200aa4a4cd270055251e14582811421250612f8b430b92427a0cbd1ad032d24f6056916c8eb712f43ad493989ae4572465c0ad119524d607e905e8b371b7c2cd8f449267185c91c90da925f064c190492ba0a605ca48bc59d0b321fa248ac5f3208a05da486c05b217d242602385e9092a41647ec426d84da4292480c8b3116e3dcc7ae90d700063eca47ecdc7036a3642478c1ad035648d2473c8e711e236dc0d78dda91e306a40d18e8a91cf38546fa81bb1b2d237e74c82fb1d5d210e42188df11e207140e18cd891bf210c6688ded038e380a421c84311be06b40d78d0c91bf210c67781b51cc5210e0d581b3036233e23f5c8430fd646cc0d581b31b71210e4219231036e06fc6fb48439b22363c0e28d988fd7068c0d492328b1f14e40a145818afe14e40a24565a0d62a1426b8a708a4717b484e450f822a35fa255c4bf095512ee08b833a871f2b5c56e871d15b50bf65638abf0e3a2b1217cc5c31e2d0746114864d06a6074215bc6c1241d040e49a89d4805700ac0819116854b04144d941039a0600ac287814d121100ae291850f020624242aa82a512fa00ac0908593236a0adc4b883370efe21f44c2912912c625ec39f8fff01d604da15bc50f054a040c3e7897c820700ac08183a5025a051c41185d30b9a46ec7e587cd1e561b0a081cd03054a00ac88e89d50a4624744cb833705f225a439f81030976271c38e8d2b11be238442183b7077e3ff44a282b713660bf42b2838f12ae3cac4af44bb8b321e2c4ae42f985f200aa251c51d05c2163a152c02b0946143c4a383a520960be425d80290046030c00d80790b4e148c3a989170b9a17142c082a904a60a943208901126613ec26488051a5d160600d802300f21d4c2e685c507d2067c320890110de0b4481b88048977056c25d89490a46160448c871d223a24a225dcb8312920e9429189170036116c88e815b1252246448285870e7e1fac48a84bb11d621e40758325205e0fa409e905c8fd744744948fa901d6132447545818e360fb449e44a38056143c251894e8983239c4d344a3825a169c291875307da0fbc1df878b12ba160488d883b028e14cc29f80a50fd61f7c34e86f10dd611444a285230a9a128c26091388a4f149c3f544a3922e130481c84a3081e268a293c53f107500ae291890d0a1e24bc48b802b0036008c014893b11fa44744a085271fce24aa293c5870a9a13242d0889b112a0fb42938cc512721c6c4df490d8a1e340c4974523921a148c48e8159170d148e3e38522970f148c5c387db0a1e340c4b84b87921a265c3e4852292cf07140df8cba921b243429149658ac21142486c15b02be1f2448649518ac2115a4a7c15f12e12526287894782b624224a2c78b07e214140938fde927f14346c445238a1e2604681893e8a1f148c4bc850f127f274c0ad8924926b1c744e345238a1e445c291450f8f9e143a499c9330c46253a499c935135524864e4871d13b1239e38e89ae8a47148c3e6850e90ff390c71581ff1b55154671e8e2503fe3692291c50f0f9e148c49d815b11f9148e4bc85c50b9a18f4287911b12420ecc4068523069600ac2eb845b059e0f2c1f6801b004601dc82484fb126e239c2a88ee71d420d34769455190fe15444a849218ba61714892488390de41b2291c50f0a662032287c933170e056448e85230b2224cc0ac8883128a054c47e893f122a2484894894906f2163433289190a1e241249fc96711f924f62ac9060910725e449281591265148e4998523110624f448e814f223624ea49ec15d02ae446c47e49358c4a251a441c5230ebb25e44a287de8a4724cc4bc852312221d7488d814f12691d7648889ad0aaa44a44d789a7029e1c74441893511ea220444a875d12c9148e4a2893312f224f44a4911b225205644948925124224644828379054241c438e832b0712148a49ec01b004601e44bc9165122e175c01485c501821f04894873b1a4a053c49f8941127a24e403786230e3a34e2692c5d70b8a1cec8b28929124a23f449089190156) (ReplayFast.packedGroup 6 0x2bc027c00b184601246288bfd0a6a14dc2968f6105ba20146238c410bf6312c3bc84570eae072402740af8016308c0578f7b189502be60f800b18463d84623850d0a6a14b402a862108ae2ff462384270a0604545324055815e31040058c230aee15d429b856b0a5a037c1718c5100aa43d487b85bf0c020b5c625877918861eac6268c3f06e61d5c3ca8b2b173a287c0d98377069a30bc5e88c4500b643341d4819e81bf002c6118217183e02bc620800b1846140c29b852d21ea43dc7b086051896311c62887790a1a1d5c59281b31fde30ba057c00b18460b7c62882dd183e015487a8f610c020b446238c4d188630fc3ca80de80ab002c10b8c228017002c620805503e202bc19d8c4b055a307c1698c3f1f2a3fbc60c8c2f0352014c83c88131692091c2ca8c4f05f61edc62243818dfa1a421a0c04122010cee19d82ad183d0cee0578503212a311c2f9803900aa07c42bb85390ad614b401e807d00ee3e9c20e844d00b63ecc6248c2f10363f041f58471189a086c61e85af0286068c85442ad81d608de2bb8fb48227032c60c40af815e044a0c6c22f208102be5fe800b188206341f380ae831b00c436286ff189a17b43828c4b038208dc40e88930de61c246278c490c1642f2057cbfd0aea14dc15980af006208dc4098b49031a0fe211bc05503e205ca0c6c22104b6094c62790b5185d05863088340815f069c1c04055846e015415a80af00aa15ac29687090b5d046e281811a815f058411b80af0e3601542ba856b0f561bfc15a4161831a002c6208055046e0cec62581610dfe1f7c34b8753055a11b41e78c4700aa08dc1e680af0be212ec7e088af0c621074213807d17f912ee45083eb17fa0f4e20e807c879f015437f82ad0d2e058411b83cd015e17c42ff84890d2631243278c4f0d9a41420c6c0af189a06343ca8c42879b18343058c2f189e1bcc47b42ad846e01542ba853703520ab41c0cec9185d06360c68a1e86771dcc7824163884e058a11bc05500160f9c62040af98a2002c62085770ad63e1202acc3d00aa312c0dd8c4303fe20fa02acc4303fe015461781a3107d015662181ff0016310441f81b917fa436c1828c45079e08da005c00b185e02bc19d80548683141c28285f51fd10cee61e816b0572306406985b68573032c0688bfd189205d601d805b21d501560578c3d036e310c0ff817100aa087c41f4055815e30f40058c2f02d601540ba8bfc82c3140c01c816080ab312c0578c3d188607fc2818055084e05862f48c46815f002c617816b0a0e14140578c4f0c3224345fe8031037a0cec1e581610c9e17742ef85f50bfa05e46258c5110321d5c42381190681058619d83cb001630bc0578c4f121a2ff40de803109fe310c66281731032211c0b082b921f105860058c2f015e313c4868bfd006206f419d8c43198a05cc40c87d7109e211c62683cb02c2141c2848c4b079a311c1e98c510eae1e5438f8381187d0f4e281852d0d5e011c24583d31f7d0f360058c2f015e313c4868bfd006206f46218cc502e6206c7e08c4d0bd631244d383f8867713fc0578c4f0de60aca0b0c00b185e02bc627890d17fa06f4018861909fe310c2bb85750a0e142437986c30f6e193c6228371198a0f340b98819108e058425d82cf05730bbc19d41618aee15d42b9856b0f9e160485440af89fe15cc29a869d02c204e415c80af1ea612b406240af8572058434e84ff1886002c61785730a6a306425a852b1896185c8668bfd037a02ba295c5350ae61a7425a8c190572058427f8c43037e02be1ec80ae85731a742ba85370b61058629a85730d3a058425684ff0aea14dc2d88f5282c316f45fe81bd0d3a13fc0058c2f0aea14dc3dd83e502c2312c38290f91f062a3c54b86a3153905862de8bfd037a00c427f8c4302c2179c305852b23ae204c1ec82b88b7b1a7427f8c43001630bc2ba8537219a432c30b8c4b037e1eec7c183e507b22a4a2d8c3e50f750ae6305869d0aea141c28485370f7616c45ab895915521a7c2de83c50b722d4c16782b916a916c634e85370aea1eec28385090d421a8c4c78abd0b7a0f142dc8b71059e2e2415cc2b9187d0cee08c833a8a57179c2818bfd0062475c40e88930c5a18bc3ab841d084e31447e18c4689ff002c61785750a6e3b2225dcc45079a0c9429b8539187e0c741a682f116cd0fe60648c18867b314419285370a5a312c3bc875723a105d666c80cd1831046e20e84270852311c58b8c4880ab002c61790b90196313c1368c18809f109c58d400b8a0616c40ba881b0fee2064427800b034a141c2848d25188e00e402782ef05e630fc0b782cf0696310c02a8cd917fa014408d825707b2046406a80751892109c625870706fe07c4597411b809e0bcc61f816f00aa3364089cbfd01a630f202ac1a502ea349462380391832430c62787b70015013e62181751a4a311c01c8819108e06941ec84bb067a0cec60f81190236044c0218bfd0aee14e42b5852d009e312c7d3807d028611342d790a8809f206c7e0881316920c945fc84ff0b2a1d54027805500a601e42958c19083a3cd466c83eb20320fe225dc3d90975349640e889310361fdc0d28503008e349c6248d25189642548f58bfd083a00c4028811900e9349e02385031176122c62586af080a1834628841d0eae18c2692c5030bd2))) (q (q (ReplayFast.packedGroup 6 0x13da701c0d91da937de0668d609b5b16741b64407883a101a06bc0d71da922ae0648d4c915300ec90f4863849e196c1068ff087d7113403e418b83e22012000c8a911562d24431818b00020faa6d5c21d21ed36a610890989b4700fc7d34d9f807e43fa696c44d1a59109621f84249a5b1bb46964439a3be028a186c30d0a8101ee90f807b0872112c9104d99807643aa5c1c4d51705224e0f88f7a8447088c306862f1126474a6c7c1a9018f031c40981769a5b18446964d8596ea2d6c0c28b0e89eb107427a44bb89762f1c14f8b0e853b0a745e3828f16b535de0f880a2856b07c415a4bd9821200b2261c4c317b2133c5f04d6ba256474269cca57020a29825cecb9d020a4012698c27d0dc218944a54b9d829a29c218dc71d06352d2e0ac89ea968b2aec3328ac68fc736143f1492f925e2fdc5ce8be8925f24bc5a586651689349e2e185d10d2534965c58b8f0e3a2e421b7c1f11e4e1eac7ea8a9883d7118c59d81eb06dd24be333866b17cd1d463a8892e998b3314546866b14e53316333866914ed2ebe5d786670cd22eca5d7cbcf0cd62eba524c8cb149101d6018807521e617aa314c62917b931463ab8e70931f0cac8cc440f8996188c20741798be605e22d9c5b3093124060fd890088d32a742344985878a263a350c3cb0d4116d62c585b491771b34628478d8a7226121fcc3f920511ab61f786ac8bd700c42f547198f1a1c62156c6e505590f3e2fb83ce913f011c45d46f584b6227a02fc6f500bd32b6803896c993705ac9134c5184823c72627c06b1c9531360b6920c86eb3d3c1ba46ad8b8a175c3564c4b886a01ea624c9e507162782623c00710dd152e2a5885b8dd2469225dc2a110b50dd609683bb06ea12ea3a4c7490dd131167a08f6898871d1c1a287788edf140c3b7880a91bf237c7024c4182d605b41384c3f8fca1a4a61ec56f0b5d2a5654a82e68d5b1ab41f88ff5005530be2bb814a95d306146ff4a9595d20b92271c4e3152930ae78886e08d1b072c1b546818d1a1a02611c74f078a445260fc3c718330adc094802b14c90ade1e382b7017a14fc0a44c118f1246fa5d5cbab0f75302e1e3827897fb1204246857e97f3172c5fc46e98d8200ac3744bfb8d7a0312250c0ad09412fe62e886c297cb1b048d2412b825602e40164bab8efe1f7a43bc93922ce4642207c40f10ed119e2338660973b19a450f4b958c4a2b325c4c5cf0baa1b0a5b5d18709f10dbe2bc857b06dd2d563668e7090ef0a3c43b45b38cf216ca5a9c5fb0c0a1de259ac7430f7529be59a8be502b629ba59ac7cf175605645374b2f84d22d0a595c1a919a12c9604b8362963706a46fe4af78ae20dca566c73f20dd15462a88af703f22b3257bcaf71b992c5e0fc8e22962733c40fc8ce095fb35ec0f98d7895f703940884af78aa207d46db4acd9c7a07cc7374a9d87de0fc4256802a9533368c54c8a9d03ea080c6d44a9d9b7607f46cf4a999b46408c1029162952f0b247bf4a8f811a07aa42bc8d510ad1ab635b802b0d592a066cf835b1b5929960588f3e88f3133c23c411794ca045408b8ce294cb32b408c8d76941b15342d0441788c2105a18ec5390a6e0c72162c5bf05891d364a583e88d7f1afc3a691a4907f231c29282c30c3220fa4c7c74f021a0c8490c826d029125f626f86e092b33d3c406494b91ee02743e783e51e1604a4836810b0fae4372499c2e5125a04dc00f8f9e91ef1f3c85448af98162a62450c0b31e61211e26f84d5164120fe0cd819d0e9e45423fbc4df20111f5e47f815b12951d5637e92508e330b2c38c471f8e3e06f40e18db88e3f398c0dc8dc68db7134c36d4707a2761c1c0ad814d15811c1e0ac913a87230e444be8707072a0e6c5594707a3422aba350c62d159a1a821e6c3cd24822cd2350c333064e28fa121c1211e9e3e44121469f84ce015c25486318122030a316c62d13fa2b34503462d8c5a2bdc1988b128c5b0ca45668afa8bd7179c0e08f028bbf16fc87845bd8ab61022183c3070a8116de2fd863c8b63193c90845958ac2114a2c0ca812036150c2a48a868a5714ac669423384661e5a295ce0b0382364a27fc665172a40d225dc3bb1f75100e2f68f5f0ce10fe613191bc81e7045407943cf8a0e140c8624055845e01521e6c3372482283219ec33d037606e4608433d97f6071c615433b8f2a326a156c64f0bfa1e9434941898a0614d429691010806010422c40af861e02ba08dc5f11f65044e182826921a102be30c826b034101563078188809f1e54604400b80aa30f40058c2302d215d42b58c43046e0b8c16b82dd18a2013c10e817d189a1eac3ca83cd02362ff40578c4b0c2e16a413681128237013c0058c23046e0b746208c4300aa30f41eb856b0aea0b8c10e87ab18a231343ca811b05ae0f342bb8373067624cc62581c50679013e0058c23046e0b7462082e31886015461e8477009e313410182ac85731b1479b411b80aa30f40058c2302d22c540e281ab0386312c6178bfd19b20ae460c40af97fa015461e800b184618840e3811b015e2c721e6cc3f1882015461e85370a7230bc18f81ab15f90cee61f8c410a6e14e4622831d05e20d345b542ad80aa30f40058c2321ee20fc0e28c4a81bf06ac1798af6815f140c29a852d08ae11642458fb680ab002c61182170016308c3f7805518a2) (ReplayFast.packedGroup 6 0x46c478584b71fbe3e9c2998fc492b302644ac49f58c4a25a614f806d07c60f9c09491b11f4e056c4b484d71725253605083cb14e60f2c144845b014204bc8dc85810aca253404e8625053e1e1e8dc83e307ce04a48d88f0b1f4e14cc29e89690f0e3a2c8ac86428f0f0f8c785853f236204a41f3812108b613e481d82b70f76326c2b78787182204dc16782dd1b062a044fc496999f233dc8c4916120ca13e24a6ca3103ae2932144c343051121e60838bea8a272b740828be887370e6c0ad8fe48737416454442898f9e40143e782890736144c558439b87360a263e7828910f2253456e8ad90aaa1cfc1928a9b0c4a0a7c0508b6115a125360a6828890f3056c144c32510f227c44f989dd13ee137c312828890f302840aa85468acf135c2b3485f82aa40b240fc5870e7e169c38e887901421592392c287030a37c4458872521a2388473f82411a9d0a262c38acc825f1f0c3e7812e8333199442f412f85120e948039043209604bc04e80b0825f0d1c144845b074a066440f812f2372208c04e85c50bae25344b4891d13a6240c081873b030a487c0368cde851327d41d3834706860a222a3ca8713e204145384289960616740978d6b160616742cc856f025e463c19287cd15b60a245558add15622b4456b8ad9050e1cfc2a3862516c3199426b875e851304145be8b6105122f9a5becb85020a2df27f2c14d15b92c0e581902e9ad735ac54d412f825e27d61d181d920ba220e1b582d3205d04be4fa83a508b606640974823813a207c29e85390a66208c1d290070132485a097c81f074a412c803878b0f923f943e683e7025e0b4404e8f4f242a462444149f5868627d2590c107164127d60ad89f520b305544fb49f5868e056c4fa41d78b0e075c82c49f5a152028484585870796453c2c087cd0aca168444d889520b205544fa5059994e29ce0838a72825f00a400e8015004a04ba56dcb2917ea2b6c5c28b6505130f9c144439b82aa403a144c39b030a0a22097d007025d414e8818498a0a3493c3dd403d807e00f41765023853e0a3c5784fe18ee621ba606c16f18192ba61ca8ae894cb0ebc5324f478d8e3a3a71dc16f0b8e05a42ec873b05cd0ba61a482e8928f0efc232479b947e0e5451644658a4e408c2dc41eb88ca07aa261c04124390cce199879a8973130c25c426784ce3d1a499c5091c7524060f88946830709f40c148f18bda2402318c25f0c611ab62ed86ac91bb40bc4994183830623c2058c0bd005602c23c7c78f1fc106668688199021623726ffc14f15a1216e0ad815f14c514366c08e870a1a3a5a41fcdff1b2a06f466a47298cce13622a5c74310b61ca42a5459ba1961faa1dcc3b9107d131e26386a30b353de63948f78a093057c508488b82b22a22280c5010b16222a823c1591499411639f833120011fde2c387f71e493c460ac89e89cf339e485b8f10a083199c3358ad29ff3028c7ba80890a723d2a5bcc05900ba3d4243dc87b0046454a43dd1531ff2004c01080571e2d1e6e43d832d16f10c6e18d879a9aa73d3c7854aad955a354a81cc25d04be46c2814ca93029a27f241cc3b70f3510b626e862300de10b441c5023a132412a532c12914c9406e38e8a6ea0331c6c6214d33813e307a3a2cd330e8940260a9815913e50c1e184830691c704844714d33a24e122c34d4a9d82a62792278c4f1129223a63728a9c895723a469984aa9fff05644f74ff582b227b2790c87b0c5934e669c89e69d9b05648a24bd38b263c2c29985ae8f37162c3cd456d8b263c842d742cd859a03a2297c15902a62772258c4b3096214bc2b685ae8c8310743204243a236090a186cecd17a50c2e185830c9fe3123c27e4f5f8a0617a25edc21510cd12e65ed8bdd17ce12e45f64e3b8b3e048c2bf4d799c7635e42868e4497a73b4c68b84271d95130e5e984c2934b050c38343a98b3e26920f4c3a1075207a2433c08d10cd3c7606980049dfb3c746f790751ce1392e7af8e4b1bdd3b4677e8e711cba07246784e999d3236c467881c11ce122ae9238ed111553fae20e84fc9fd3035476a4f478c2212a47a348bd80b222f25a7c571169d3d7e7258f5f1b610d6e178835b16cd2bae2428aea8b6f185c2db4ea79ba238340d28eaa9c13382475341fb9c663aac0fd8dc09fbf13741b24f919f2248bc6fe4f919f22069c8a48dc09f2332fc0d28d048c6301843184f6b9ed63e4475481a51b9d3f6660f87069f8716fc0ce4ecd9f863b342148d149f8710842118d189eff3dfc76c4fbf997e346c0fd8ce49f233e447b54e3d9c7a3b527dacfb51b9e32fc0e48dc09f6b3ed40de81bf1a313ed675481c11a093e7e06480cf00093e460d981a91b813dee0cd81990b7e004c402452b9ef614aa7bfcdcf03f638fa7bdcf7b035206d465f4f7b9b9e34640d38e0a9eef04d41754f6b9c16364c0df8dfc9ed3245c8a34e3d9c7a07ec6e64f5f834e33c279bc0d519e13cc66f781b519e13c7678e81a3035e373a78ecd930376382a607c1f103d1251e607894705222bc278bcf4f1e95052e7a7814a9e23154c18f4bd981423dea004cf73001106460c88bd89dfb3bf468c81c31d513bf60e381c51a093b4606992449a9b033c6a64ec984023b625c0cb81096901ee02d803b00f53a6674c8cbf038e373a74cc1bb03723462725d22b0372068c6694e43883a)) (q (ReplayFast.packedGroup 6 0x25e401583f1051613368c48fec87e31f3c014428b92f226744c989870856266a081c7cb005314144bc802b07e200a4081828b0d5a26844ce899313161c742668987116a144a3fbc979203626da356c15f02050a2e01588e10a25040e4bc850500521f7c47589790a0a00a44e389d30206265c2eb85c50e7600ac1f683f1054a26cc28986ad12060a2c45a894f13522f541fa8e888a2725e428287df00531414014823312f2274c08180730bae171439d802b0ba6173448888eb0d2624dc270912c8467275403983cd00560fbc333866b139e1acc4d940a38a0a25e449089d6805301cc2e985c50a0a00a434980a3079a25e40158911126e251425b84e10466199c4eb89c912fe3d143be837b10722262119c5870a0a25e428989d7139225fc4908f450efa08ca289c9790a26272c3fb89808a27161c2a685a111320edc792851312e9162e3ab8e968147141401489d900e6174c2e2869312f2276c1e6802b0532244449b84e1135e188c2c5402980e6006c01488eb0145176e1a182ce8a0b1dfc28283f10b3e15fc88d87c10f86006c011885f132247fa152c97913a60a9449d43ad8056175c2ed83ef0b8a138c7a686e90759244600d802900e6028a482ccfb084e3a1a475c02b11c30fbc35947298842348a2c5c15b12322444494858b0e511fde2a187f690bf054c0af893a903f240c4b0807305020f3222dc4630fca12621e6c925079a056c482885f024246dc40f83cd143a1f0c1d98a1f08ca1f3438e8a0f14361df426f88e111d6116c50a4925879a1f2482449238f16049c7fe8373077a4082412c121206600ac41249059422057c1e648e18a86160c4b4485f93be0f3222dc0eb1f510f3622d88e114221f1c8e68593128e04844408137079a03ac91f924310be19148158301165a16d647a85b491c31f3c22dc45b2352286222dca190f922d340a68aa3120a116c8dc87c3166e2cc440f87cd143e0cc439f871d0b161df48158d2b01d623847d483b7125e1e5a482d1a911bb0e942324319834a382a161c60905860d14130831890f31c6c3ca8c2a86eb078c1ba485f903e284c20e874490471a6c245851c903f207c5a3923d02b2285a40fc15b142d1aee13e86bb0e99205e10181f71c7e39143ab8e32901b2e348c68ac08f37132c2628ba48f0f1e1c7458e910d923a4a3c3c7870da61b3474a47879e8e3a323a6d11f0da21b5c77f46bb8d9e1b6477d4567989e34bc7c587e6862707f469e4117822e0c4c0fe8cb08aab43ec54c45479532023487d81ed1faa1aec8ca45138532457a27eca73151513462a7909289730c3c17340738f8601ca144cb8305110eb6805895f17f501ce3e78072825f46b409741d780da3baa039c7c900e6075c22d900486cb049c1b842899fbe2f742688be6833346b404e8099030e06441904187813a464a097c191232d01ce03981d708b61f348b8407383ae116c050807310be144a039c6c50142061c27e875303ae04bc1d684b90c4a190c03e854706723ac4686807306c9061e05081d7025e409422d874f075a46b42a3818701d606642ac80992266205a0ccc5550ea6056c0cc83b9051106663a9877d173a0e3c56b819915a1061e09781d7075a0fa42a384b9235a1d3c050845b013a026410b821b0ace16640c3813707da462a2b3c3390c4a1d4c0ad8b9d15a23ebc3328eb68a8f075c1d6812f07d20284362875308b6151c2b2854d212622744668d310cca131e0aa89ea83af1f3c0eb44b9825e1d320ebc7c9097246e480284b92372075c80781d709721e1c2638add0ace1f3456c456781fa0cc42cc812f0f3602740508aab11ba2b441478217043a248a263c1d7029a1e1a0ebc15b2116056c0aa89f70a9a0f2c3e680a120d6075c4ee44b9898e04bc25c89d3170a2a1c80283b3101a208c3cd83e90a6614e45cc8b6512963aec4a944b9898e04bc71d856701420ecc3e6880d013a1e6c8d883e9025214cc29c853d0216252c75d80772112419427c91590c8612e44a68e011d6206d46854567898e403c40f84c71fca1f3440f84c70e7e0cc4808814d15ae02842b38ad0903f131c3c3c0a10a8d131e0978e3b0b020f2c40f80a102420ecc3e6880d0252051c04e879b07d214cc29c827d12963aec263815b025e0fa44a58121028e027409480a1147e24942b28a2d030a208c8328879072a13e470744c78f0e131c0ad8a41151a15941978b94898f056c2b28a7303ae18944828a211472131c8328a36903f401442f815b02aa278c4f787cd103e0cbc85449698cca08cc83347e38fc607ba4acc6d31ce1255617680e305cd254e1968ae8929b0ce41978a3a92471994732479b825e0ec47c347878b0a160c5374725814a036a097c7c30f9a04ba144cb99156e04145c9412f868e1f3c3c391d10f0e04bc545815b17e904be144809d0f0e116c09783e307ce46c47d388790e4a0a7c036815b19e6274c4e88b85072a29945b24725947e24944918a650f361c9451648799732056c52847878f9e25341448787013a254c4aa89588f0f253405083cb10f20a24050894d013a04bc31289f50f0e25a24fac78714a525363e78289237202844a6845b064a0f2c59089f502b62be458f8b230e7e159a4fac9fb140a207c501494d8f9e253405083cb13ea041c0ad8be693eb253414480a1025e027431289f50f0f0a7c8dc83e30f0e) (q (ReplayFast.packedGroup 6 0x7ae0f881ea925f07c449749bb83e2349a4dcc1f11b591a0634083cc936f07c461f442f83e210ba2efc1f10bbd0e4e0f88392936b07c4905477783e21dda4d9c1f121f50ab60f882ac928307c44a049af83e2481223ec1f108f926b60f8924a8cf719ec1e6495d83e225724d5c1f121e9102e0f8840a935307c48fd49a383e247ca4d0cf2d079926760f88fd4933707c47e3499783e246f24abc1f112ad264e0f891c6932307c47b6498b83e2467a13fc1f104fd203e0f8880e930307c48bc456383e2158a4bdc1f122b5248649083cc92f307c487b48dda1820f32422c1f120f91a660f8909887f307c41fc402f83e200ba34bc1f11ec11a4e0f88b3a8d1f07c45a0467f8cfe0f3210ec21d0799086610c83cc842308441e64217842e0f3210dc21b0799085610a83cc813b02741e6421384260f32107c20f0799083610683cc83bb07741e641db83b60f320f0c1e107990aae0f882aa855f07c415741e783e2079a158c1f105610a9e15383cc8d131a241e6468583e21a5a1d8c1f10d3107b60f881ec87471a141e6417d82fa0f321cac1f10d250db60f8836c83b307641e641df83be0f32140c68f0799075e4bd81d7137640420ebc28112f627341ca83a320223c244228c1909d62a14299853d0076011c27c840d164e114c0eb439592f60a041d88b97202226045fb897b00e60f3414089cd024240cc2758bed09562f9a140c98117ee25ec03983cd16c60a044c58ad911ba2e5c87d837b072a25e246ec07311b9262e0a68a84930f249481f49818f8625ea4bfc073055d25ee5e38159150925e60e692131c7125de3a0877892eb002c4ba81f503e6309a4bacc5703f230924b8c36f011a087a49fcd871af207dc49f8ece8bb7049c09185da92db010c0998fab1ee925ae3ea90ee8eaf3aac3ab8ed8918f07f47104609918e182474848c783ea080c72b458b8b16231c0fe919d18a23972463ce2d1c3a1d5c713410789fa231c0838adf17e9231e569815117cd18260fe8e268743041c5f943438b3e04dc23b85e30c0a3402105c3a10686182410588c680132d240044969811a36b48864961826a3ad24afced51b9a080473743758cb61772190c7470aa60c8200dc01b06e9061e00d8186825f006c09741998036066205ac01b0169254e00d8a648ef7006c3bd494f803639e20c8c01b0321253600d92169297006c78b414b8036052a4a4c01b188916ce00d85b28d03006c340412b803604aa3a0c01b0e81251600d8fba91b3006c46c467b803619ea49dc01b1e9d24de00d8c4c9253006c65644e580361392415c01b1055249600d896c81ff006c07f492180363ee22a9c01b0aa5247600d90569233006c79f491180363eb235ec01b0d791e0600d87808ceb006c33a48538036214a3fac01b0fe9065e00d81969207006c79c48eb80363d02474c01b1e85177600d85dc805b006c016487190e211e2470c9ff14d6189c50348b585ae0daa42fc1f512d5162e748858b1cc920f62e38f80907332e46c681b11b41207e102881f1a1e069466d481f837a069c702480596a649223fbc7f71bc207e472b47f7840a07f46d347dd8fba06fc58d47dd9b2606cc6e043199d520c646e746298c52189c3128bde8ebb3bdc70b81b31d6518a63148bf48e771cec6e78ec91ce11cee39d81ff040a3a4239dcde1040636e2356c1f51971188e73286231d211a1e0398a8e8c7707f47114623836637e22ebcad7020a2fc22e9cdd31bca080c6df455580e615541e645cd86ba0fa22e2ca3d16f619945b74513883a18fa282d105152513c629b8faa89d7026c04f84e38036354a266c1bd19d912fe82084be898330a42bf44bf95c219a456a440d8982103425f84c917cd130626584d709be2f82206cbed09aa2f8a1f8c8e501610fbe34383cc814302841e643ed8f16282a1d6cc910b5d0e062ea85c70b5e123c1c0421f843e2a641e642a58cce38c20d0c01b034200740308f16813302641e6428b9a960f32119c593207906062c9859111c5040e2df906281473cac1e640798ade413a015c01b02da3fda014ccdd1c0e06f46ce40239d8206048f788048037141400d802922521d7200dc0a300e600a44bc801b0ba617342e28023226644a40158233123a156415289a911d601e4349863b199e01bc69b40a3938200ae8dc8029805200ac051810309d623a2081c0a3075a171428285d32245028e01489791292040c05183f122c9028e145850512f2040c01489490bae171439d802b1fda133405189ab135a26bc33284c11a063b841bc8974814700a44a48103051614142668d0307de0a2c4bc83ed09c60de40518665107a3b3c1fa89ca8147175c4bc85c50a0a1cec1f689c901461032271c97912fe2604215897a899b1714014802b1fda0a2c2eb89790a0a1cec4dc87f7136e26d44d186231dba0de4681897687df056449443ad87de4722145c5050516268403983ad07df00a428285d30b8a25242788692875b0a2c282891113410a2e14583ad00e6174c2e285050d2600a44a48910875b0a2c3ee802885170a2c4bc89c513390a2e014828b075a13c401487dd13150eb601485d712f21714282873b0056174c1f784cd075a25242718f4d017a1f3c34991030f6e207c10d85b91cee3a04716834f12e1133614580290f9e262a1f8c5c5005225e4266802a8517171423681030052) (ReplayFast.packedGroup 6 0xf948d8811921510cbe4ce857e827b049c7b74119827a1f3c0fd824d049e1654154822107ca0f9c08c832f0fba0c648188e08865f0f9c1f28221055216540fd824f049a1f3c09e811900e60cbc1ce82051d66381481881a91c350e766e28dcb1b9240c43eb86c713090cbe1f383e504420aa42ca81fb049e09343e7813d0232027c039832f139a41ec4c291b100e60c4c70d86670f860e6a197d1b1200a01dc19c832f2336439a08cc0731f22284440f907b0e42261408c8cbd019234fa08cc34b236201cc1e582f5107e365c6108cb71b3634ec09d84810232199c1d489f685eb06c46608ccb194204ec17a860f00a6063c42b839c827b07ec2ca82a907ca0f9c03987f7027a219c0218a110c8641ec200872110ba3eba3fbc7cf03f60f9412688f68faf386c18c82051b8d0c4e0d981bf1b361b1c6ce41fb8f9e01cc2ef859507ca0f9c18987d711ee07ec41c807d089a1fdc3ee81b313011f5e03992150fae20e641c81fa8faf42a43eb84ea86270f9c03981fb0b2a0aa427c8313242a02f485488399f22207c4b58839036207f46cd431380e627141f381fb0b2a0f948d890a91e460c4c7c881fd040a20e22efce3d0bbe07f41028da48bbf394c0fc8ddc899b082c8064313947e0c4c0fc84cc8b2b1f3c2ca825304920aa41f283e700e61f0c2ef81fb1fde26148d890a9073628e43338a3f9f7e06f46e84985a36245c22efc7c907ca1f0c3e7859504920aa41f380730b6e05ac6cf85df008a307a2efd0a922e20e6c51c86670bbd0c4e18980c912d732e40fe8cc886270c4c6a148f7a36242a22efced91a3607247554595930a094c15483e507ce01cc23b85950d0a177c3ec896b147e3fbc7da90a88b2b0aa4039859510531f0c4e345958b2a094c23b898507ca0f9c51f8fef1f6a23da2cac2a91fa617d4414896b1fde1254247849702d601cc2ca8535082a26b404f8902949b04d43d287a311b60b9c7aa81f094831804024818a947f42440a4810b033d261612482a907ca0f9c03987cf0f86271c51c816b183e26147ee4a3987363a748844a379c6a3aa40fc84771b8d28c625f814d1989266e49282328fef1fdc7bf43b18caa18041d8408192ae266c04081e6945b009400b8d76930306fc6cd81fd1b19155603989810aa928ae2a98cb30059151604b905b043d11e62a28f5b08f1289e4e28f22864346b41904977981a25da402c2dd1009006e0b6801a876b423c10f42c3876a0b0a373c6e7217507ae0f58072944300e45134a0382d6280a1bac16d06e907a60f4807284cf1bb41334a1f82de1c4c2ee4223835e088a0c8c16b032115be2b78af6825724ec4a580f5025518b65898cba86673c8435083330c5928760058a1d03ea07f46304a1d98ae07dc6424a1b83523352199c33314c1107e20f8cf49433273434985c1221d285e5808b1d06f22c1a0fdc1fb142e36841028e36942f07e40fe8dc8942b28546128c2d0406309a50aca1503fe08146304a15990a080462b49ff9ab608146ab4869987230ec3ca8c34867715d42b989ff0676320a403c869100d282e5058e8c942703e407a802c9423420c3ee8a11103e06d40e48d909423207c8418cbd036632da507ccbd03fe33ba503ca0f1422281c65d4a118402080c65f4a0f99f633240ff8d1a941708146db4a07840a33c22ddc1ff1bb1107e0ff8cc2857707fc6eb402b81ea03e401541d59ee6107c15d8167001a16ec0ea4a038112018401649ff992e15fa32ccc5f0afd0dd6308837481771e1405d44a5894a19624fdce630d8e399a0ddc1bb038a06fc6d941bb9b8606ec72f49f9835e48b24fac7f50f7506de0db8cf893e701cc38349df8e3e277c0e08dae8baf002440942778bae09da4efc1c70e3d02c6058894a93bb214c8d249dba2422afc0aa8bbe93b3093412591b093af29540af8a6693a7199c1cd49cf82aa075a4b6cfd71759175e182827481ff175c53740fb81f6140c07f894b00c6253248fc3bb1831236e3c28364918f196c0f6486b8c020e523c3c78710d639f40fa8e4890d7080c46347879d8e38e40fb8e6a8e9b180409846bb9276050a27ec7870d761b543a644658c3e177213fc27f09fa075a13fc465151a09fc0398a5f139e27cc11987c7110203ac5458a3d065640ac07e8a7e89fb09fc039896c88cb09fc03989d714bd09fe13f87c104fe1f0c435427f91b6273c4f984fd14be11941e383bf145609fc52781cd13660ac470f486b90d6297a232c4fd14be236c4e789f3123e220423284eb147a293c3428cc507123b1a27ec9cf13e6247c1e587cf076613ac27e48db939e27cc4e988db151a0dec1be8a4f14be0e9423248db93a6273c4f987c314be0ddc1e68a4e90d7057c0eb473781fa1cdc050886b11b5274e0398a5f13a62a344ebc15f13ab1f040eb49d380e6297c4e789f3123e0de452785b9077e077e0ef809d09c513f63e484fc939f05540eb87cf139d27460d88dee939f054c52f496d82be297a0f8c1f112d927360f88f9c887307c421c434383e20d0a4b4c1f112d1008e0f88022928f07c47fc413183e204c241ec1f1107920160f88804924707c4491454783e2151a1e6c1f1128d061e0c383cc833306641e649cba06e0f32039c073079927260f88f8e88cb07c423249c783e23f3a4e2c1f1221907a60f881e890cf07c443345e383e2178a4e0c1f11ef5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe841f2879914390f9611b8049022e14d42968f7d0872115a1d0ca41046d0e761eb81c515fd0bd604c802c822f08dc05088930a5a0e7427780a105ba0e840b4809b05ae0b8c1f28117009213b428485350a6e14e422b8cd9129e0bd47a58b330e0d0f96050839d09de287408bc11705690e86247839d8ae614d42b5852d0932114c6d5845086c318b40ff839c86bf1bdc437432186c20d7c1908115073b1ab465d436186c20e7408a8afc873b2c4c0f9c1f319c90d866b98115197d0d7e0ff81f91ae90c866b881f51add0c6603987cd0f861a1207fca6f01fe134c1d042ad801607d462e422b88ee05ea104c1c912cd05ee3e6802300e6082411587a50d0a123c2a88495132219444e3820b055a25d40f88321135214740bd8f1506310c86104822b00461e940398685091e154415687db0ed60c6683f917105e31b6436682f08457008c039822b04121f34105897507d20bb43d881f085e321fc1788e748627082c3f289b70d2a1e8c7d542f183f236f2163d00522e21894854422b8f9a008c0398209068e1f3c80291712152189483f882904550a961b0835f1f55082e3d484970d090826011821e832f065c29441fb897e33140a8892e832f273c4708151163218a45944171a2e20e6c152900c804701cc01187cd055d04f6884839a827715ec2538146826346c427589c8825f34dc68c81fd19d5045e011897e817712dc2068f290511008e3e783e5004612dc05d81170552103409784cb09be26f4275412f855204660eb815b04fd045e05e9033029215ec7b140bb8f9e02ec85440ef908e075c26b8b1e8177045c05d80ef0f8601cc34b8023096e165415483e507ce0e6c10485e30cce17042e185fb0c0a0464097840d051210444b2412f808a01cc03c859d090627348178127220d04665348c42822f02ec07787c307ce01cc1cd90050412178c33386250bf63b6475b837b099a43a2077c2a922e102ee3e187c90176165415483e700e603bc8b8839b201a199c1bd8ea681df0f9c15480bb004616541f280730f1645a48b8839b200a43a41b286671b92093406789fe81770aa403980bb03f602ec09d85f5004612dc2ca82a907ca0f9c039859d1616045c3ea87a50f4619f4115907305f2401430a8119025e0bb407a8ec101f229a43a8819708a614e409280ee825f16740938487092a3244229411980e6477c22790ab04f611f48178491226e405487480cf1835045e4ae87770caa194413d83651ece05c205dc2a9004616541f283e700e61f247b59171096e4014312908323be01f408b80bb07360dec51c900d049e049c7e5878b09e102ee2ce87a50d1619f408c812701761254296853508a104663d2847d12aa0b9c176803d149a0b1c0cb41178d0a159442e833908fa28da011c59505520f941f38073022e04bc10480230b8e17f408c87d50fb21a2c4c39005215245c4312908323be00f46bb4119822e008c2ff85c700e60824097859505520f941f3868509d616743e7839b21523dac1bd900d205e121c247809b1426159c02e807d08a214b409e402387ca046408b80730552082c1ca865106ca1654098827b0d0a16744dd820907ce123c90a81710fb61a6c2d789a914d2008a105c119041601cc08b8209025e165415483e507ce1f543ec87a511b6303460c9005215245c48068625146e41dc18c81a51baa0d3c6d3411980e6045c09782a907ca09344ec865522260e542ce87d50fb21e8c802898521522b942478625023240ba105c073022e082415483e70086027c34287a505d9082630085e2825f045c03985f50bc604ba0fdc6850faa25ea0b8c83d0d0a13ac854839b201a0dec7c8412f82e2045c09d859505520f94039812f107a271c342895d21da13ac8bf809b091e125404f827b0ee203047d3806308a504be0b882a9022e0f941f380730faa1e94115897b0c26026c04f812f149a0bb20b8c117055201cc32a87c30eed04ee15480730df61fc43ea89c68233324c0f84117823207ec2ca83e507ce045c3e78169008a3064154827d027605c2103c8bd00ed05c63e1807322e20e6c10386e1119220cc0b84207a2e21a5c31086250eba40148e2803f087105c60b88073040e08240e5837b201a4174200413b8f8601cc0b482a904fa13ac04d8bd922e20e6c02285e30b8604ec1788ed91d6e1b841bd832d11a240343b1820b09a2403a178c59d02d213ac0b880730c4a1a34802837b06424034241902f03960b5c10388350ec61344189900e827701cc34b85e30b8617043f780450f8605a4275839b055245c45ec809b0b3a11b413e839d0c4a40141908483049a273481782d705e23abc6ad88df02750bc60d98e131bf6351c178813b8276278a346ceab03663832241c59d02d213ac200900d1c620b5c167801f1221100645a902e873b05c476c8ef50dc23c041bd88c9090640344198d8b040e0b5c346411787ca04643e18169055201cc08b84eb0f9e274c8b841178f860aa41f38073198a28c40b4807312a62764024803f022d0c4e19688de85eb07b42e085d1004507ee08c87cf02d242a4022895282331fdc08c87d50f9e07ec126824f0b2a0aa411083e507ce01cc8d889850736199c17a807d062600ec03b839d1c350c4e1898dc9035238121cec561089a1d9464a88bc85eb01cc1e58f91103e0dec6e482f51b3504660fd824d0f9e) (ReplayFast.packedGroup 6 0x1f3c1e587cd020d1d463e7802301fe087c022807305a20f8c82e859f063e1b1409881708bb707d467645c38486170c2ed473d8e42182410181fd0da63892390c7210dae2562390ced30daa39ba387ce731db21b3c76f458b8b161bec40b885f0ead19b68ce866d1d2d1bee8ce820303ea3962336c1fd1c5903fe07f87cd0f860c64039883d076613aa115c15516d103fe1158ae5200603fc7fe45cd80e60f8c12185c1139a40bc16888c28b03026c50943a58b3a414a1b3c0611d7d07ee7e185e283d33edc2c8866c82f7008c8b940ff88ee039e07f82db004603fc389817b011a01cc0f48a1501ce04dc3d3859903f60b541f441fb81fe1a1c3e48cb481cf01cc2b880e706ce176c1b690e5059d07a6389802300e61e9418c85fd092e0b1c801813707c23d5a0bdc0ff0046087c0bd831905b63ea207fc16f004601cc07f831903d205ec4ba81211f5613ac38b83e3074907a607f8655063216740118ae5059607ec0f443ab95ca0da47d543a5874a0eac76041e987d20d740f48ec0858f15f42bb857106ce26d2100c20115cd03fe2e68023043e03fc0fdc2d300e640bc09b89cd0ba2176a07fc0730046087c2e683e3011a1b343e787cd0b3a03fc3dd88450d821034011807309f20fda07fc0230b9a0f8c1a387cd0b3a01cc3e7821f07f20b4c66b81fb15ce1664192873d0796041c03981fb0b020e6c80282c721521c7414980ff0ebd0fe678591b1079a14fc1fc46cd8f1626722e9c59f12e108062e98205040239da2e6c023043e1734011821f00e615544e685d121ca3b02314d2030c521b543658eee8c5318a4776447f8a824184218847f118907be0f78b3f204d068e70881a31cf51ab662489e68d1b056c0af89fc81ef03dc89f44658a6a141c23241c9a10606fc0e4465b9a1a428465e46298d9e3bc230ac6150da61b346f146159bba1b1c6ef45df834e34422ebc1270b3a25222dbc5f91f3116a63a483d68b2b214c3dd45658e0a1dcc3214523850a093c59a87de803704b41dd8a9700360dc2278c7f901b5134649d8944899b1db43ef4279926e3cca138c05700b609c44638278897f154c191449192da2aea155c2ab050a0ad2241c06700ca48ec75d44698bae148a21ccc8b191e1b1c646431f82d205b410f42f3863e0bca200c48f0d090fde4af8a0b040607fc6ee43e78f362ee426e8b9e816b02d47de802c855304dc7e68902850b1f2c1428045050a05a41548fd887cb02d423443dd877a3a72153c04513910a161428709054e1bfc1f2824d07b90f9606a85de87bb0aa43e58707078e46c2142c2a9054e1f2c37f82851e4600ec0108fd8850b0a147df896b040a07e467643d782da07944ee43a1877a049c3c789dc873b06d46c6437382de1764552435b86ee0df44c1433b867637a40d38cea867707040d48ccc863f0c7c70881a71a450c7e0e08a1a863b249438342f39baa36540da8cc0850b2764383426b955e05545ba41c98366072465b41639db2058c76742438bc601ca11bcdaf15c637b211accf113a239720efc3b503ab196c327821e838716e41df83cd03bd06ae440870682cf026404e824282c3015c01641178aee22f448140498092013e34b804e81bf140c2f48a1c809f140c0508fb6809315dc2ba823705ba0b8c16b83a100e60f9406f804902ce013c62b8c5318ca0844005837306a62e445828383064e0754425404f846e0b7417182d707420f9406f804902ce198c0be81690aee141c2b58161022e07140e181ab067621a430b85dd009e433411a81dd0b51013e0278c16846b185c86d90cd04d60c7208bc16101be01241d08073046e0b5c17182dd022e15dc2ba85030a6e08d45848665162208447b2800b06e6442c57f8c8906a631ca11ac23705ba0b8c16b83a107ca037c02483dd02cd058608b823705ba0b8c16b83a107ca037c024816700e60844005816107ba2c520b0c073038a070c1ee8bb3046a05846348c6d180211c42268c6a846b31fc1798c0908e21134640416798ea315463e8c670f2a0584108800a82c301cc2bb857503960d4c1b98b91160a0e0c14283f71095037e1d0823705c615d42b5821d0f5501261f283a100e608dc16b82e305ba140c29b853900920c7418f80df0016084c12e8c85193e318463c83d702c23d9488581c50386325c8648c1282c30f941d080df0016084c630823705ba31e464283d705c6327c29b853905ae012418f831d00e6140c3db8c9d02c2442c0e285b7192d05861f283a101be002c1098c61046e0b7463c8c8507ae0b5c024831d0a6e14e418f825d00e60b8c29687790c6a47b48668c1d182608d40e18af081bf08dc16e82d700920bbc1f283a100e60b8c0b485770aea072c1b9835b01be31d463e8c7918ce1c3c1a983e702ce05844468c7b105e07421adc21d18c1037e11b82d700920e8406f821d19090bce64485030a6e14b43bc82f31905037e17780df043a31ba179c1c52215037e1eb835303aa22e2024c3e5074205f4039823705ae0b8c16e81690aee15d4281804900160dcc10e8c85193e318463c8c6f07ae0d4c1ad839d1a4a2e445b38c8d192e18d417985a9245221a2024c3e5074205f4039823705ae0b740248213190a318463c8c6f07ae100406f8c388803141c28485350a5a237487c90cb08ad0f9e63e85030a6e14b43bc83db1a490f9610b83a1822e)) (q (ReplayFast.packedGroup 6 0x1ee01182ab042d01566e8817501ae01540488d1b00ae32146cc8ed9035206fc03d8e0c812307040dc81a702e501560bc821f01ae05d4642849d00aa06347068091013a280a048c631094e0d9c09482f7012204d4472418d80aa12740ba818d1a3608bc89a418d82f239cc06b8dd1031a3e5c120422f82f2127402a8175063e39cc1cb8ec7045e183c10f80d71ba2321402b8161239e126c2538091098604d476788e502ee0d7440991bf1122191c3544397870e034c68d8161025244d202ac49d02f2087c739831f01ae05d46e8869d0442097c13181d91c1a3b1c1ea80d31a360584094805510422d2440a883702ee0a8c767889f0e1d015673983d500e60154549814d072e290a24ec17502f2087c739831f01ae1274131836309c3015c0b08867007604a485884c189c201fa24ec17501ae022410f8e73190a265c34789691d7e04b45fe886706c7034c68d4091812204fc1b187e282f305e406b83eb87d601cc7a943eb8046268a0bccdd107d6346c01880d702ea08841298e0d216a208440a824102f2122c02389c887d7008c06b81751ba23e541558d89006a127436282b304a609347068e4100120fac40988ed1db112766e881751f2a362401a80230556035c8aa841d089a3b642f3860b1255091e76a80d91ce505ce7398ed9167a383206bc17501ae485468d40d79ba2091c06b8ed50d3a3b6478785e717ad035e12380d71ce605d46e88b3d1c1a05cc1068e4082e7069c0188009102605ca123c0d708ca39ca065c0cb1a3505e60bc8ece848317ac0bb8ed9113e3b3a03dc07b1d5503460688ed482eb05d46fb8e7282eb35846e88c85075a346c01d8465041a390446b882d1eba23541208ed5048e38340ba917d00f63b642208eab0bce3b3c0df80391e05091e12381a907d63b62120c4651ac2083472088d710622164120864d075a346c24e88bb1db2130436282850d4e43243078e0c89830eb468d8465041a39046b088d71062216445d8ed9105a23547ae80230076374415984c122fa111c5108ece8983358434e8c851c1a09ec12381a51d5622a48ed85650ed234d2232c02305550eb60358d610192346a190c5f7143d0c764ee81ec83e325d40f843198a0e25d40b686550bb90c4e29b8464856b19dc33f81978cfa0c6415a83130cfa048418c83ad0caa167c18985770ca219fc33e8759007601140998321008e04840cb86770f823fc427c841106390eb63e98706863b0c6432a907b20fe1c1c13f88e10aba115a189c59f026e010c32981970cfa19fc327867713921f045b541978f82065a144c1330759065e0cb86530cfa0c643278fc90cfe195433b85c10bc6103415a8550832f11dc0cb867d0cee194432985c1063219fc32a82890b3e080418984c103f2002a100c1210e0d065e33e86770ca2194c2e08933051217442e4859f19021e943f283a912c20bac09082ed059e18fc1a281971da5000630680010c5d079e07382ab0f96039c3e2821f040228542e9808d0a8e155418e85c30b3216741e68d77008e079a2e1c0e70f96151c10f8a150aaa40bc18ec31f06391556093808d0d9a0d741de8f77101d151e10f808d0d9a285418f86930a8e258417580170aa9079e78689db0e3a35f4869402583ce303c0128aa68b17216c4458bca802f007c00b8911145902062b88577024e02022aac2cf0ba207b228dc78115d9119e35c846687c7056c0eb41838372060c6c841c983920f8a1f4c9df0cb50f8e84183e3165632f21f1c1c111f9058601d808902c10f8609490aa8797120425243a79cde2d5473a43958b8e1754348831e840b36046bd82051ae10d1e32a8394865f1c642ee41a383463752138c96f06f6267a0f5c1eb1a423b8c2138ee683d707ac68f84291dc907ae211872881ff00ec433859d01fe04dc09380e703d615dc0b6891115ca3ea43838591104628642d687b5117907ae01d808d10ce167409b81270aee26e40b68911055609c20bdc693065d05c629891a481ff03fc099886702e2164403e417190ce05b407381710a7233644d241718b3a02344dc8131077a1a4a098c363065d041e50a89b881ff023401d816d09c6219c073807d0b221c1a073c073004603fc18f81070262023401d88670b3a05ec0738a1503d626e44a983a707d201dc03e82710b22049c1d483470a363e140b88200874f008c07f813100e6041c0bd8a1510ce039c0f583e30d0e19741d343b39d3e326462f86c718c504c608380ff004605ec04680e7063e04c41d9895300860bac0118131020e05ec07380ff011a0ecc18f895300863cf40118131020e05ec07380ff011a0ecc1d783e1063e01cc82689cd075e20944c38cb4876701cc2aa868f209904c6083808d00e61b343e790a901fe05ec0118073140e1f243e781310f9a0ecc8b84131820e05ec039813107c60234073824503d90ece14981d520f61cec0e08dbb0d8e36f21d3c96105c905ee09882dd0b9a041a098c02307d2041c039817b02610e3e2e085e282630e9c4d941078046041c1f483b30261090e71281fd1cdd04c601181070f9e03fc03987c902624012115c6fb0cd905c61cd90050e3a08ac4f7815b071d04c610f85e3112618142c541078f9e008c07f821f00e60f8c1218605020e340409081270b861f340b84107804603fc10f83e305ba01cc022831f026e04c43a883470b3a) (ReplayFast.packedGroup 6 0x2ec237dc0e716dd1b360738bac8d73039c4c446ab81ce2eea354c0e717691a860738b568d3f039c52c468f81ce2af2343c0e716e119fe0738bb68cfb039c5c5467781ce296a336c0e716e519ae0738bbe8cbb039c5e1465b81ce2ef2326c0e7179d191e0738bca8c7f039c5e2463181ce2f42317c0e7176518b60738a928c1b039c586460581ce2c522fbc0e714ad17ae0738a608bcf039c53145e581ce29722f1c0e71465176e07389fc8ba7039c5c745cd81ce2d9a2e1c0e7148516f60738b8c8b17039c4b7457d81ce2d7a2b7c0e715e115960738b588aab039c5ad454781ce2892294c0e716b913ee0738ac489c3039c56044d181ce2b0a261c0e7155d12860738abe893b039c55943fd81ce2aa21efc0e7158d0f5607389e68793039c1e443ab81ce2f321b0c0e717910d6e0738bc08557039c5c841f381ce2dd20f3c62d06c207cc65f409581ce0aac3df83ab063a1a5c24a821f0916025435587c50e163b0c1fe8cb503cd02562be85770ae20e4c04a86b523450c7624a831e812b15f42bb85710726025435a831c84e3039c1ad8270875b15842de43ab8d2e0eac24a8465043e023436643ab81ce1254575804f055628521b9c28522050d8e073858a8693150c7ac433786fa0002130c2610657115406b431b8b8e05a41b9427981ca038413c42dd88c20ac67e480d781ce035c3e584c313ad035e06b84c304fd055e342837d06c5053e04c84e281af130c06b814f02ae0efc4cd80e713ad055e27d89e881af035c2618a44829f035c1f6897281af039c0ab86c507be0d2c294849d075a1f1c119804301ae0c6c1958c1f05ba138415889b306ee053c72e432b87be056448742dd82ae12741d687c706361f041ef82dd06f2134218dc3df06560f5216ec0e701ae14a424e83ad0466010c60f84e10132164c090834b0d8a0acc0d0cc571cba1f8c0a7c2dd043d035e07380d70a5212741d687c110f608cc02187c70696053c36283df210e1a14840821b043a0e5460f84e1034221bc1a486a1142e397206bc529093a0eb43e086c50142035c18d883d0f62266a18dc49d075a02841ef83770f820c6a06bc3df0a5212741d680a106ee1f042c980d70637000433384d082af053c1ef81591469053e1ef815302ae0f7c0a787530d8a22044f4833709420eb41d58fe7156a1df43a2831b15911006332800087570f7c1bc8fe71569053e0a7840111020eac1ef44018f8e2204567414f88021f1c0a744e185420f7a0abc4e10f82055a294c3df1e2213ee0a983de89c3130c53641579102055c1ef40b7816e252a268c15914d9053e0a78a6a898705641ef44a182ba0f7a0a7c14f07bd12760af83df81ce0f7c1d6815b14a910060aa83ac87bf039c1ef8ab9029a29521efc7c707bd0f861bd800087bf039c3a28ba1174e08cc0758a5511022db4198902b0f822ea2164c3bb200e0eec09389cb0592027404c84d082af0eac0ab83ac87ab0ca453543af86f240d414683de875b039c5d1815914cd0bd604e82f48757057c565439781ce1f7a0e1c3ed03850c6e294831a86c719ac000435d9cde33c42118e6c85ef039c1a4427985d61db417242638dfa1002130c55120fe10a41b0830c848f049c7f14241939a087a118c279016108be0739028845b098410f422581ce2bbc57a837915e1088e09388e88403141c2e591e110dd0346073816902da03420e3c043129506e60738706835b117c250418d8ade40ba0bccf23242a00844a5417582ea176c67d417583fa080c6704173871e27320b1cce91ca1042607380d18f8203443d180a1055625d41008faa81af08cc24784870511034605082ab043d01ce37480728197026c04f80b08123123c10f407f825205ac501891880f7308c496407390a62eaa02acf3304ae04a2011c2c7075500060118e731bee000476f805500f61bc401184a9207613ec236841d00fe374410f89a704ce1a7c34c848b0a5601ca03fc0011dbe36a402a80011dbe01ec378903b0046122c4d38e0d011239cc3db8ec71c820894254846d063e01fc0b18d1b07c2058203fc05500023b7c0118e731a5a0d8a03dc0231ce637dc02a80231ce60c7c0008edf095201ec119892501a609bc8e78d1a80f701540008edf0952008c739808921560d8a02ac2470047008c02a4073922a3b3a02fc1230059015615580011dbe1bcc02a8e0d00023b7c02f8d1b00e63b540678d6104b60aca039c2171ba2000476f88631c8201cc6b0807d089a110476c8d8f1d9d01ce02b825b0952415202fc0011dbe321406a80c91daa3584050805e80ab000476f890d1a3601544d383ac80ab000476f890d1fd2346a000c07b1ce6380c0008d1b00f6034c739400180f639cc6fb869d00aa0004039803f02d2058404482a722aa45fc85591c1075e138a000c0d71c1a034402b807b1ce6032c72082290c9a015401f80910d3a01fc6cc841d08823b643878ecf0bca0004111846d054d035e6cf805481a301ec065805501a2367c70640d19ac239cc72082290c9a024402a869d0c1e08b4118882712f2216438786a481970154108805500f639cc0b480cd1202358413184e08123024403dc07b00a902460488d611ce6032c02a8e73012235846cf807d1c1a06bc76c844d01a1024602a80911a36035c03d8e7281af01140e381ad1db2383403090e10212280a048cda300a9))) (q (q (ReplayFast.packedGroup 6 0xa1438282171f6a14ac0d08d17019e3294501836721a20c1409441a181aa37340e08ed282ef1f2c05b411382261bfc417411391560c7c381817701a634643e581b9016e24ec7858ed1035e044c6694177863e1f2c7388cf1115606e449d8f0b016e3b440da81131bdd03be2328a27115627241538043140e087c0698941040a392c08a87cb0d1a2812060c01d0f9606e4050809f0136119404a817901820a4414a868d0ea503066788e6d01aa39bc27787030342035a00ec0c1003a03bc05084650faa33c462b80d51cde122c73681770b22035c32181a1884e39c20bbc1b9072e04843bf8bfc81df030400e835d0066000407783970b2605dc3cc809d013206ac0a68235046604843fb887d183e0b4c19982f70342034c68241ab84fe06062fb86650bcd05de00e80ef072e164c060835d006600040ac817704fe331432182a1013a02640d582330242060443e8c1f05a60e3a0d5c15302b2075a077c7c101de056413f82a102be167c060801d06ba00cc00081b9150e29c45028121130e238c19a8669026e0f1c04c82b3034103be00e859f01820d740198001045e09fc2ed80ef053e027404c87c103720484169893b035620ec3ee8137071f0ccc0d0422f82b6275400e80c106ba056c117806d053e33c4232809d01320b4c3e081b8845f1f043a94177818200741ae80330002057c0ac827f02ee0a840798a05140208cc4cd866900860264169822e86bb05ac0b491610a5623fc0ac8744803b03040198001003a171c00c831f0a3e119405087e906061f4c3978c0d0ee61dd47d2830c86070c0c0ac827f1226199449343038eba1ae4332875e803b1f1c00e42d38566015405842358f5213420ebc9f70cca2d2a00ec01d016f1a343a98159140900760dc80c10066000405b815b04fe0a7c00e40b783720304019800103ae12ec00ec1770ee608d430b82d321c2066c009801d016d0b4e0dc881516860d720e2cdff0d9905762d3815d092103be13f86690bed0306077803b242a3c8c8ef807d0182016c0bc81b90b22157451382d30606085c024844d040e07143b3838e86073dac3b38207190630d40d48c2685a701f401d91df02f206e4791805b018203bc2278efd1ed60acc17b82d305aa21ca169c55d0b260084181813705a621ca181c03b02660c0c08b444f80fa00ec8ef817903721644513855d1e46016c060921501de085c0248207089a07141c7874f05ed113673880cd1abd07160e281b31bdd0e3e7548e5d035e37f2077c0ef00f908d611a8f7d1f210c0e18182ea86bb22ac7a482b2845f39c43db86c71ce905de14f822f115639c4363817704da39d2117c4650566085c295825304aa08bc3638d1d0192358a117cd190192357a0bbc6d51e6100ce019882902ee22aa105c4271cd905de41484771e4601f402d80c11dfa03be226844f23be00ec0bc88f3037103068ef803b02f203ca019c033105202241c78477242a3a64725806121c243bc30b90c7102a1fc48a091fd11f500ce90a80330bd246e40794033905202241c7847701de123c105809d042a00cc0698c09197e34546728177102603042cf87a301e6048488881428183034c1ca90810182138c079c52f045d030659787b719a6002468e403381de123c1058215013a0e3c414808908ee36c46788e6d1c3e05dc4098819101203cc1ca90810066030449d8f0b165e1edc6f780091ce900ce1c7908118ae17d431e92110ed619443298961006503067368cf11ce2109c06b835d22d616b487180c086bb47141cb40f398ae123c044859f0f4a1e8c019813312c2129c0a140339cda00cc6bd8d8701e5082e414838f1392082c34287d500861e9409b87e11b0e048445740ef90520e3c1ae80d708aa17d407780a10faa20be79b8e6e81df0d7406b8455105e114c209863d11f603ba417c55d01df03bc34684bb1cdd20a6232821a86bb0d7437fc0d901a6345a1c7c38f0dfe20a406c80d5242a33c2414c38f0dfe1bf473780d3242a345a1c7c6ff0dfa0e3c06c80cd1ab90e3e6a68e6e83db39bc73884211cd904960928127071e07b231dce6d0c763a1a413c3c907221e1a186c455061a035a412c2d92159208e2f3837b0b8507a634d81e8904335640648d068287087c2a281428ab7053424e41438f4615fa07dc121028604842cc855b026e022407d481f8776266a208c41101ad07864cb81ef03c246fa40bc1271316028424f41998786066240ad1410371203e78380d6866f199c19b480d8aba035a3fcc2330b26140c2ab87b10f6a022c07d47f7877e266a184c3090ece0bda11cc23921ad1fbe75881a51c29039e1a583b480e7039c03946ad81ce1ab2282c0e70a09148e07385228d1b039c34647df81ce408a3eec0e71fb11f6e07390b287cf039c1f3449181ce12420d5c0e7035509ae073826a899b039c266433381ce0cca3ecc0e71d351f5e07389da8fab039c4d745c581ce17123e7c0e710190ba607382e88f9b039c42d47c981ce34e23e1c0e712011ea60738b44853b039c14e44bb81ce12ea3cdc0e71b090bf607382fc8f33039c5d7478f81ce2eaa1c8c0e707210cfe073833e8f03039c782476981ce234a3afc0e7133d1d7607389988eaf039c4c6475381ce2c3a3a8c0e712611d1607389428e77039c4ca42b381ce0aca394c0e712151c660738b088e1f039c55d470781ce) (ReplayFast.packedGroup 6 0x13a406b4431887e035a214c44101ad108e22180d6883f10d406b44158866035a209c43101ad102e31c80d687ff18cc06b43f987fe035a1f4c63501ad0f9e21d80d6879f18dc06b43cb8892035a1dcc43701ad0e9622380d6872710f406b438f8896035a1b7c44501ad0db62ac80d68687105406b43298826035a163c56101ad06c654e85c282e305c44d641a58d8a0e5a014c029034a332c0d88dca834b06942ef419d8906067215dc4f301ad0aa627680d684c71c8400041f782a605343e441d78dae1b24733411f9ea20194154407d823e27ec36586d51d71010603e859f03ee010445387e90e6a075a130c6150352385c3638e1883ef0d04453921a825311940b88129002507c630480011ce207dc71f41a1947a09fc19483310755065e14c888682e305c40cb8ae517b6121c3458655220605b4093859f0d7e20aa0cbc19708ee0422024c9790a6a01240058cd9095e035c0d0829503ea0f9c64041a18aee15d462d8c5d084219620cbc19706861f2c13181b8832f264c0b8803b138a240c2cf813708ca1e8c0f841718f8204a43df84650b3e09840b887a5032e068406881090d16121c88186bf0b520b1c41541a1834217d42ff836d22060aec27c8fa50a622f921b6c5b90371065e3df819682e309840948465142a087c0b8865f075105c60948465043e023450a82610b3e3c9c3c287bf07260db41d4812708160aec24083cb02e23e921b6ca15043e0e4c35f83bd06423ff2130c12908ca09843c187a30481098609487bf08ca004c5728261021217d40d0426182521efc232859f0f4a2b94084897503e21d645168563008e09840dc812123ea3e0c84243438c020682094c47702520b8c1a143698ae6013c24c436799d210842148ce686c73944726842319d50b0622a80d706c60d9c1608cf686cf10842148cf486c711541b380d68577115406b803305760d8c1b4842319f207fc66343698b763a1215dc45501ae00cc1b4836d08520aec160436d883e00ca1b4c421084e00121b3ce8b19f2108c74243639bb607fc74541ed8aa241fc21081ed162e36d2197c27f20120534268431989124402172c285012a255c1d242c3889a00ca15ac48b0fd10a267288ef703fa3b4a13ac539185d06f60de8d9703621dcc6e241bd837a069c3b98e00825f00cc1b3812f071e108c0fe8e4c84d30ddc01942638242167c09b80430efe251a121c243226108262928397068a0b0c1dc420589ce035a0eec1dd002d04762a4811d0a21079e33f86a30aa9074e0e980d3019235520e9ccab019a33f20bdc15b0d3d02ee0bd80ba836f1f3432341a38ba60dec31841918e76056c394417b86ee0df45cd4145834627e490040bb8c8e0dec2de40318cea1d04197401783aa00c400b90df013a01da018c0170baa17242e8821f0d0219ec15a85c1028a04cc09a81b702f602ec2ea85c90ba2087c00b8681013a026433d865303aa02d4501840d09f200c20bdc21f0ca619440a281350baa17242e880170d0204cc64883dd02f6027404c867b056a07541448961138614d428485e9016a13dc22b83cf0f8e05e205dc5d107ba05ec0a285d50b92087c00b86810cf60ad4328865303aa17044b080bb0f8e3d5c0bc40bb96d602ec78e8c5c828b005c2ea85c90ba2087c340867b0ca607540c88593028a2dac05d80051f3e034c6a841458322074c2e485d50ba2087c00b867b0b2615c404e80990d0224ec05e8145081a13e4134803083a706442c9801713e506de284880a832317440bd81370242091c0dc817b0f8e035617b82e4802f17240bd81d50baa005c06a816121b209d206ac21f056a079c06a82630aa1005e10f86510ca617042e4831912c2175400b4183843e194432985c90b820c642bf417b8ba217242e085d50ef500c610f86510ca6075400280d318ba3a3c7128db71bea258401881a703a600242878d7f001a200a098c09d0132064208ac3e904121c7c0db8cc681ff1dac1cb40e9830608da009ca15043e023400980e90b3e04c407f40e981d2281c0198013142a087c0468131133a1a4c1b180d312c20dec1be8205022a170a098c0130372087c09888450a4d04c610f801303720eec1fc401b824202344dc809f003503a60098a15043e023418f803b10ce26e409881270372006e49d83bb00362514492836901d104c610f88670b3a004c50a808d01ff05ec09081b88027087c07f87c106de27142c880d7063e087c0468a150b260db400f8013016200cc50380d500de0fdc2488481024e04c47b88ffc86df087c046831f142608cc2c985a7026e40bc481809f007600cc50380d3040a0454248836f0e5e1f241bb8a9c8923208c1be9144889f066c18284b8889b33a40fe89bf1de50e3e69b84231de90d9e21484211a5207f467341eb83d60caa1aec95101ad0cd6550837915210b4e4828e9085833a0c2138e8a854f481c1e44235811e0f2a117c80723b1082e2f982c080e70be483d807283af1dfc3d541c588ae035a0d0c695056a1a120aec1a102ba131a092c08d024a05ea0dac4ef01ad06be678820b1ce106860e28a7082f30bdc7604177872e04a63bf8aec8227050c40540ef8a66154c8f140cf819e1b5c3648e74819f39bc3658ed6818303646a640338182007401980ef013a0264067807d02f22ce40dc40cf803a05dc01980c101de026404e81130e12)) (q (ReplayFast.packedGroup 6 0x744671410b9a1e33bc0858d04828f343409d814719de343c36a81190bc2341410181690de2344432481eb0446338c114809d215222242b782a30f2a20dc6898f7305c60b641f88066844733bc6828203042107ae67783db1a0904ee6868115027602dc0a3ccef1a1a343c36a81b0827733bc37e811908aa0a8436787451a22051c13786e7133603ca097c22302ad024e6828cbd19c607e430880d103d60c84049812f0276328c11082591a0e0d3c8d5882d1eba288444f8d0884cf34140fc881d0fda086c68787950ce507ae67180d11a0a33fc1a9815706d6096409d41d590c6034209dc0d10dde0aca097c0d10dde341437a8b3d04b612a41338c230b722fe4671815720aa0d4c00f82cf19fd03463088cef01a21bb409d812f03aa033465184a904ce1b0c2ac821f0f8216c2097ccef01a21bb408c812f1a1e17ec0b4813b0c220a7c1508a9f0e32199428d8604828f0334651413b81a233bc682848f1a1e042e10180a081a333bc68586eb02321b5c687841d025e32f4068846d092a0a7c26e89151a1103466778d0b0dd6046436b8d0f0bea425c3d284b70127342c0498cef02160344097c41d0439042e6778d131a0a32f424485f1021617d4371821502320a7c15084dd09ae245442a8d090f2213cc84b410b99de034668786d70dd60462049cd0b1efa1bbc08c84d71a26024c6878d050f2a32f44318ce30ce623c411084b28127107410d40679946338c46b8d10809f013c0b5847707c6186408582110126019c91480d10cae1c5c0be85dc80cf0cac015830d061e019a049c04f08ee0f8c08582110f6e024a085c32b005e04ba033c4fd03d5013e0b5804d009e181c48b869708ee02841f18fb7080e186407e913d0e5a0db42ee80d71e76019c48140d1865600ac18681eb06ca13ba049c36b0ac6055a015c36706c5009e01580271e1614e4090892902ae024c3e58bd31336051c25385c70baa02f44b080d10f464492068c99b02de055c18f8e310f82042a049c0271e1614f409080fd124a051c05e8093063e0acc38280d082170abc050830281a3171c0b787090de645ec80e810a8127249407c807f0242051c1a580930baa05a42e39215006602dc13880a104360d7c348409381fa17a4492816f0242051c09a80271e1614fc29c80d107de1e8c3d2809312c230343c7813b0ee6042e90a8562804f009c01584eb1e16042c086853d0a7214cc0908043124a04d40a3816f02d217542ec90071326415407e888502ae086c1428e31242a0c0c13f87d30f4205e213fc4f90ab202dc038827e804f00ac2758f0b021614e40908043124a04d40a3807f004e030c13986b50baa009c2359223072900ae785810b005646c20f1c1e302ad13ae05084eb200e09c4019456b874e3b4c3678ed68ac70cac0f5830d069e0d341b38e2e8ac330343b581c88abb2cd41cb455b8ee61dd41608feb0389156620684f90009152e26e843482c7058c1864409901a155c20441d79d7a075c7348e608a930f241c88b3f0c5114c662e8c610d92318a297c32b01ae3edc62340cf819e000223dc47b0f2d0f060ec815684eb1d3c1e0810d0a82493c87e82748a4f152c0ab4447888e055a292c6011355148e34f86a30a8d0b0e7f584f9058e10444a64163865607ac26e84fd02c50a261ef81050c5d04be09782c30511144619480d6842718041a382128a1f14cc29e843689fb0e1c1a784f79d3a055a279c495043d13be1a78156823717b43ca90d5023513a62c9880d0b5d139e45e8722893b0de40ab43e389fa1c2c08c415789d21f1c273849d02ad0aae20886b282af13bc2e683e302ae174c2ad815706621cfc2c587c10466068415580eb200219f2277c15b02ad13b621b804101ad13a60ab815b07c5127624e84e782b2055a271c80d055216ba268c74f14551276440849d029a055a257c461095d12ce38282b2875722f46258540852f046420583aa82af170c259815703631f2c08c4157920e170c36281b1148e13443e08a530cca055c14b89e50466027407a809905ea02c44a58a230172292214bc4d10b4e06c452381050f8e29420d8c1b1120e170c27183e30f821f1c4cd81a114a629441c383c50142292c38e898f06fa0a5a271c15f0b85134625985c2898f1efc08c44bb8142101a259c15f07c7411c2de43ab8866104421b435b882212ca13fc0d722ae10d208cc27f02b20462197c81f0776401a0d0c7f91335046613f83e30f820cbc090864d023208cc8db80eb06b60cbc43e87c7147a068481583aa895f104425741bd837a313a1d7c38b075d12e61258522820f10bc0834297852e45ba104c7bd04110cd619a862c82cf04a40b3413d825204f2011c02304291246331873c80eb070403a4489941e00ca0d1c1290345120e094882282af11b40ab43498b060d220bac17500650ab61568c8087430fb41d0446782521cda1b4c56b06d102ee09480ba88b30fb43fb42b5808e0ad222bc78908cd0ec61d8821282e705cc108434782520d1a22ac2a10fbd114e094874c88a304a4435444d82521e62225c1290eed112609480a084e304a4138444782522682222c1290d09110e0948098888304a441e443f8252271a21ec12913751076094895c850304a414043ef82520fba204c41d0811101620e84048877107432140d788b2035a21bc45101ad10d622980d68867) (ReplayFast.packedGroup 6 0x45474c806301fa0c62031c285043e097c81c81d300c61f4409882f681a31c2408a8093019b0cf4063cc5f184a07045ff40af8ece02ba05ac0a1010a10c401a842910de1c2415981c9043603f402582e101ea05dc3b380af02020c9407584b707e6407404c85c7127605743eb83490b1202d405fc9f102a6179205ac06d023902be025808508260e4c2a085730132028427c901d0d82171c05a409386163aea042c0870b32453405f8085014213d405780350132024c2e085c707460ed402386b7236e15ec09180b4817f1c24057c08501423faa049c0470975021e02380a1080902162458047080a101c30191428107015c06140678ad60e9c36c86d11db5018e1cd8063019a034c3ca8ca880c72ab43ca804d9d9a1f6201bc3bf02ad00d60508fb70c0e0134203836d02d2245c07e8935006a08cc01b84252136104c8db8f3d043a084410b857b00c6047c42180f280c7214c3d98660806f07a401ac0a11f6e181c02681b902423da200fca0906f2176a006c779082a1502004c01f0012085c001c01f0012000c10d8d0e800700dc6718009003e00d414286c51a0a00346898cbd0be21e543258f1f023622cc45b88f100063dcc7ae91e51f620d2c1a78d0700c633440e4823b0dde3442031c2e7061e113c2e58ec0806f007c06c4035803e002401b8119006a343c0318d110d92342c3638d0d001a344c6828795197a007c004827d1806301c44f8d091442204c40c82671ee6213c239846f11ae0e0c06d835906ae1ff42b440638012018c68382590565018e01a8d0f00120acc0068d131a0a1e5400f8009049e096c6718ca3069e218411e4035803e086c004401f88ca0022006c00908ca003406c8ce2801b03fc68780bf1a0a072c32581fd021232f42f680850c06003441688311eba1fb415e8caf0a323e4c15a846d1a1619c48ee86d31a2234343b58cb501250036043810901fe343c68281fd039600d440c800d014a020c11c823d00ce47946688d07015e0d2c187801f05b624b201ac0ff1a1e042465e8d05057a0342006c0ff0212328c044871302de02140238cbd1a1e34140fe8c05101200341a5834f05b6341c6578035018e142c28a80f101ba0b3c01680630621031e0238603014f02843f4400d81fe343c68281fd23ca000c006884f101203fc6878d0503fa0dfc0ac80ed01a1021e04280ff1a1e042465e85ed1a0a07f467f835323ca000c7d988191012213c1bf8159239632bc0508f92810b03fc0848cbd1a1e34140fe800904fa300c6038d09010e11c4239846f018e33fc1a98a21102620647b9884f039e47941c18085014e1e4c44784f0818f03fc6878d09010e11c468581090012042c38480c6821702fc004876b0216449c3c040879a1203fc0848d0f027632f401c85ed1a0a07f4325800904fa301c67f8353080628847ed88131032206c26e8f73109e3f040e791e507060fec04280a7010e1e4c28087fb01b504ee0848cbd1a1200e407f8d0f0bda34140fe864b017e100c51086c510363f041fd850b018e042e3b587f2818f343465e8d0503fa002408c82b30d8e344412a825b19a207240638ca2821303fc6878d0503fa085c00440ff817e002468280ff05c6042467182d919fe0d4c0c681568213086410983b10e020b9207fc5fd001203fc671820f06e60d1a07fccbd001234140fc821a817f0024094821b0252002410b8d0f017e343465e80ff19c6042408586c70da634446858235027630141d48156827734141a787b71a0d042e05f8d0d0bc204a43c880091a0a046478f8709116e04ec7ae8f93057a32ba07fc12901b3083400440bf825200243e087a50f421e9c07f810b1a16227c68480d910263dcc106810b1a1604a4004870501fe34146028ce30212022c7f584f90796115c0498d1100ce08fc2538d070afe1ed412b813f10a202fa085c0090e0a343c08c8d050d9234443db81d51a0e13f467140ff9efa002206cccbd02522882068c2db195d00de1068ce2801333bc08580d11a22036468580091a1e1b2c381811880130364685810b19de341460286f90bea046414f82a10532002401b85ab113e123c10e8d09197a17cc099880b0f22215201bc10b01b2342c37c80370f4a03fa01bccef0216036468586f902320a64150829f1a0a30346898037072e1e441408feb086234242f78855028d00de0048cef0216036468586f902320a6414f8c050ee21d9424780431fd60ee42a0845501c2026405890a880130364685848f001232bc677810b01b2342c37c811905320a8414f8feb0862342401b8147843a32f201bc0371a0a17cc1c2822f0f2203fc6894009a2ea33bc08580d11a22036468586f902320a6414f85ab019a227c10e82151946342465e8ce302ca204c0048cd100c2248206cc0d919dd042e0858cef01b2342a09dcd0b1a1a3424210832a805700ac195410b99de04ec08586fd02320a6410e410b827634346778d0f0daa04640a388430f9633bc14d82871a1e1b5408c8d0504061bc4688810b08661c346878d050f2a1e4c68986490c16178436a8d050406300c16c8cff0d4a230445f88ad109a229415f862b06fe433c0e8834d06aa338c683825d0aaa1a842a685a28217343c67786d502321bc468886490c160a1c2f08d050406042c27a849b0d4e22fc452866f1a1e34143ca8d1304060afc16c821119fe)))) (q (q (q (ReplayFast.packedGroup 6 0x17a410a89090c3a001c2ee82770e4e03dc501404b800600341f1803503ba012c03f861d121200d4006804b03ba01fc0ca80930e460dba049c003001a007402585cb006a077403f8193010a186c0ca861d0b9e150417a80e101ca0352042c0350a12140c46e809280ff000c03f85cf003a214a03fc00307c6007430f8329092a101a025c00d00fa00d402587eb05ee00d4006807d009621bc001801d03ba01fc2838035001a01f43f5886f00060f8c00e84950bd20854203827306da107c183407f8bba48548fc404b800600341f1801d006a07740b585dd009614ec3a590d91211012e01a800300fa003403f801d03ba05ac2ee8507010a10248f0804b04ba0c5c18284f30a820454203841e810b141c1f1801d0f1e09741cb80930e56165c8a587e10a2e478203fc003003a00d40ee816b0bba00341f186890fd2101c1b6807f0a761d2c86c80d680ff000c00683e30d1200a400e87e9080e0db401a81dd02d61774283807d0a82478420f8115060a012a014c003003a1fa4203836d001a14f40328f2301ad003603e8003003a00d40ee8047001a028484687e9080e140c014807f02d6177404280a701de076c877821e814f140c113408591b21c5438882f705cd01fe20a8423006a0774876831f043e076c03f88530a8101fe2a9833305ee03a40044029808e000c00e80a1080e4234006807f00fa00d42e7861707fe046403987b1232a0bdc199923700521b4411b400d8142011c001801d075a00d40ee87e9080e140c1f4840b010a05ac3a085dd0e4e00343c685b6801b05ac006809901dd02160238003003a101c20587e90a0642341d6807f00fa00d47f087650ed6158491b800d227e03841f2840c80ff1f1c03f85cf21da0c7a03fc003006a1f0402387c700fe1f2c08c8085043e13cc8c040858786085417b833303ad01fe001801d081200d40ee8c3d0b2901f607991b90006007402380a680d3185c288406383b613ca025c85313e900762ff85f907c5000e01a807d01da000c04c801d063e087c023823101e5007603e80630006026404282a9006a00740798233228201540258f930162171c2ec82b50a3e05e200ec07d00c6000c19780f2800703b403e8085086210a401a8003003a055c03f886f04b201a203fc255045901a6437852b05e6093c1a780b4803b000c04280630b5603b403e8431085200d40ec821f04aa096444181c8800700d404284310852000c03f82f30392018c209839300d20c1c00e4069806a02142148431000621bc03e807f05e6095c20985390a12140c03482b50b8e0bd203fc085085210c4031803500060e1c0e485ab00fa01fc0ec888280ff14ac4378157069e083405a400380c603b404282bb023210c42098429072600d400183b3022a0c2c00ec7c705ed000e03180ed00fa021415d81190862094412480030aea15dc21c800b06e2055c1a7801c800701f41288035008e01fc12980850862104c21483930006428c410830b05ee1db43b3854100ca03c4057400380c61f0403e8251008e01fc026803501da011c0b58063010a0aec08c82a90862104c21483930f8e000c085809909a1000e17b83331f6a2044001866500da0f442fb40ed810a018c15485930bfe01f410282bb072600d42f482150436026400b80ed0eaa04cc42440f180ca0c5457d40cd824e127a03ec0630f8201f40428063040a0e4c2c98233004e0aa47c9804b0242026420980350f8e036447188810a0e05e203ec0ff00fa02141c980630132081415d82a90b4e104c01a80f10152040c3e382b50a0603340fb870e81530314054811881e3031408c854501e202a60268101029a02a40d585231ad903fe03e80850726018c2c980990576046410282a90b4e00d482d80ff214e086c04980ed026621243d281210211042e087874f0a81042602681010a3e07da080c3fd0e1e24f434740ed8a06050c3b7407d810a0e4c03185930132081415d82a9085200d403e905b01fe086c07640ff824e17a428183a90edd03b62ff8157214e024c2818113024204cc062884911561e941bc804c80fb02141c980630b26026415d8119040a0aa42188413006a03b42a2821f006603c41d983d907a201f43148307164a152409087e281e3077c08181270f5e270c15a40ed810a018c15d82b281bb0de420040cd8b26026408c8b8917f212943db88630f82205c3d987af02ae15042bf8187048e033471840d98f621ed444285d5129903460ae80cd8cca0132031c063016d031e32791c2815f407c17540938bd2087a031c085086210a401a809310de1c24159806309161b0427c4063810a10c42148035012621bc38482b30a56018c057824d04ae0bcc05a834f0b4a055a05ac33b19720e746d340af810a10c421480350126018c209886f0e1202ba049c093010a104c1f5825504a60a1403180af81422e0427c4093810a10c42148035019a00d404283930852104c2188063022a0c2c04982f70eda1d9c175854104020394167806505920442031c0850862104c2148393006a02d40318119053e02bc1598115018e024a057c063016a021420980af04a6095412880a11f2613e425a857904362bb42ae40af80c602d40428431085200d4245811501323e4c0b5808507262ddc07a813114260bdc03280ae80c702d402580850862104c2148393006a06d47c980d1050a) (ReplayFast.packedGroup 6 0xd2c15341a38696068a05dc34b017507861a581e083df11640ab41eb8bae055a0f4cf7102ad006e00d815682f30d2c0bc41778d8a05da0f2c34b0481025604a811883bf0a940ab407b869601ea0edc34b0fc505ce1a58172804b0d2c01241d986961ab20ebc34b03dd0756362834683a71b141ca41d187ae055a0e1c1c302ad073e122815683970f740ab41c98742055a0e0c6c5099906fe3628452837b1b1422841b586ca055a0d9c34b136506ae1a588c683531b1422241a7a05e055a0cac3ed02ad064e36285c4831f1b14220418d9246055a0c4c34b0f9d05d61a58f5482e30f340ab416f8d8a10fa0b2c6c505650576362843c82971b1414e41478d8a11320a1c5b3023104fe1a58390827b1b148c2413b8d8a112a098c34b067d04b636282f8824f0d2c23e411f8d8a258a08ec6c502e1046e36292108227046427281568223262c0ab410f9056055a085c8ef02ad04263629080820f1b148c1410382ae1b1446740ff8d8a106207bc6c51c8d03ce3628f1881e30a2c0ab40a38146055a077cfe702ad03b61a58ae481d30d2c45840e586960bfa070c8eb02ad035e3c5815681ab1b1415740d18cf20462065c7c5023102f63828118816b1b9408c40af8d6a0462055c6b10231029e341811881271bdc08c409186e2055a042c12702ad01ce165815680e30ef40ab406386960f2200fc06f00e2007a02cc06308ca123c18f80591a6606e2031c06308ca123c18f805900e608cc07a80ca81030f1c4cd40638102018c1e982a880c702140938465091e0c7c240848d00b21e2c648809103ca018c09381290d7e0ef47fe876910560b445a94091824e1e2c2478465143a2ff2042c465091e004a040c48f08ca004c04f8465091e0c7c02c891f024e1194247831f091a016409b82e3010217ec16b8749074102060dc848f091611943e582a902320a6409482d300ff199c026407d86f60132039c0330252055c134837b07be053424140698cce0f82031c53717f90166232805901220234031405995e6123c02c803302ea01cc034826902ae049c50e878b17f901ce245829903ea080c08c80731c9d01a6245805902ea2874019863b00e601a403e82a917fa01bc093848280fb28740198bfd024e048409e4073836a109c38181f080d300cc08c87af0f621e1c27e8e2b1c521b1c44981f080b3026c247806300b22bcc50e4059891e0c7c04f859d025201640da82a9071e0e5c3a18117117a160409b4059813e123c18f872300b20174039809b1296018c034848b0b3a04a403e8137024e02040ab88270e9e209402681170a4208ac1bd85ad127e1f5a03ec133090216740dc85ad0f5901ce04f84c1239d01a602d81fa80c7041c048405387320e342a3404b80660b040fa802a80830eec0968c41029500a62c38f2f0a09003e0ab822507320cd2003c0a1000d0036001869a800f001c0238003001a1a6c202400d8096001e003800d050a046400784dd09ae137c01483f9081a1b3405e895a8053000c00382850232003c26e84d709be003412b80470052028420687e90d9a10441b684ad09da086c2bc8be91e1e0a2c24e40298052001c142800d04ae2cd40204029800e0a1408c800f09ba10540018579095a00a2020d16100e5003e003800d049a095c14281190006028c0ab80410bfe17e40074041808203f4050901c8083028c0ab8007001a093412b82850232000c79e821b166a1eec00786131ff50036029807d215201a4001807d000e014c03183d3074a00341428119006a086c05082611dee0104068407d808e018c90f8f4a80c70034001803500c601a4002807d019235146a08d691ace35240d3846880fb0834003406980a6001c14281190006137426b84cb09be0d6c0508be080c7086c0034053800612c4001856d001a001c029820d04f5014e0798063001a011c001803500d2014c0038063050a0464001803500fe35040428ddb0c4a13ec05586aa80a7001c1258063001a0884001803501e601f403f8ddf1a82365c6d2860f00a6235c41688d5031e0bbc19382f71b89021621d83a51f3d01fe031800d000e0a14001807f08760e9400281a71f3e351203fc0350006001c006806304960a1408c856700fe189c0df81a9101a107c61b8e01060e0bda03fc00d0006018c1108ef91c2a35943f78e510c1e014c46b882d11aa063c17782f680fb00d40018047001a018c034c55f037a0014034807700fa02143f78c9300fd02160df81a9186e380403fc767117901f66ed8c291b2e06cc45e83091b8901a61d290950eca2de43914063800e0a14031400d800e094c00182850232003426e835b0052018e08c84dd0097000c274402981421032006cfef000e086c1248251050a046400180a302ae003c2fc86170a26000c003828502320944124821b0146055c007816b008e003431e87f51669003e7878ee9069e394c72886c71ca9003630d806908120b1c3c74007808e000c00683e3003a00d40ee800f000e062418e8312800f00d4006804b00fa003c3f587670052000c003801d00960eb41d54029a43e001a007c003000e007402583ad006a05ac02d80290b96064c042800f04f20bd2014c003003a012c1d68007006a07740b5874100fe016c2ee819f0a0e150401480630aa501fe29e85350755001e001801d009600341f1807d006a077408a886f02d6)) (q (ReplayFast.packedGroup 6 0x2be25e80088157133c00440a789a60022050c4d70011027e36e8008813706940044095802218ba049c0110bed02460088a7680fb00444f540738d460022030c6df0011014e1468008807b0a3c00440378dc20022011c011001206a419b4009806e056c01e806103620024029866a801301840d8800900fa00e2004c011007a142c357807300120f4c011407380c206c401b805d00c206c4039809d0e76307c0d880610e760024039809d0132020c4a5407d80e6027403e800880a71ccc029407f8efa11ea039c011144e00260658061036200243358053a37200e2004c50b00c206c41b0803d006e131c162805317de1d4c17b806d0011014e03081b100720d8408683c51f1a1d4c3a7803d006e01b419c800905aa0b7c191924d1686014c12f85fd043d00f601e8881006e01cc03081b100b900f6065807300c206c43a9803703e60cb4036803905ee002401e807da43e3e2403b4079813a307a039c15b006d01860ac803680b304842c78960806f032c02c8121236e004401b80730bee161426a85eb0a9a168444d8895098e179c33b80610bc62d442ed407382be00de065803680d31a748284037806e01864408058806f06c401b84c7151100de02c8061006e06c45438a3b0e7e2fbc2f28059024226c48db8a7c80c306c45438a3b0e7e2fbc2f2891b00b2009c03089b1123a29f2030c1c300b1017e86f82f480b306c405f815f02aa0f52029c16b00c2067c1368b2f0fea46ba025c01106f60a240d14041820a0f7a01cc02109c100be34781050d55008600880210d99008e1638296804304141b0401b87a601dc1a184368033014c0ec40118142119402c8023012a004400d801907a60b0200cc0230136008401780a7085e049c0e880210046026c0178127010a10bc06880a7003216740558487021d00be0108059004600441f180af1089008602c8023012a004400d82c1003200e4017802107c6090c3db80af239e13dc1bd80c08043008c04a801100b2006c1608525005e25d4019837b010a035c7d5401980b2008c04a801100360b04010801900ed006e01181b100b20a5400d816902da0c7c39d8551016a136c26482dd0ead006e14a859d005e008c04a81b100220164020832b061a012c0ff837b010a044c02f801b09b6131433f401b80b2004419587e7170e006a02fc023052206c4854405d829a1382020c09f1f4e1f0c1488023013606c404f805d008242a202ec02f00b70dec019404982aa056c1ea402f8892008c0d8802f1116191a01cc0590b3a008c04a8461013e04640a180110a1e12bc02b8161120603d4166402f804600bc26d81f9005e1324224815f0cb500be02c8023036200bc27580491cde00dc2248377007202ea024c449052a06da01cc15b0bcd00be224804c80470a6401784dd00b2008c1fb804504860234224801107c606ac4228699008201fc746402f80b2004401183e3089200e40238049011a211434c81ab008201fc02480590022008c1f1808d035600e402380850d3212bc4228265005e1214249831f04c60a642248e8d18c237e473e81e90afe132c72d87b905f612fc5bf837d0d0d012602c801100460f8c01c84930092072c3db81108093016414c80230486132c00884911c5200e42428263089201a41bb81cd069e196c2be8e7d0822404a01cc0590022008c1f182630532112403c8b4f0072090c26580730822012403483770cb501263db80908073008c02c829900220b0401d807907c60c7c0468845035609940e78039005a038c488403980b20044160805d00e5008e14c801100b21254160802300ba01cc02c829900221254160802300b6015c02491030442112408f84dd032e36dc7418d5111ce37d401c820b215d008e02c829900221254160803b009202340c7802d0a120124076849700460632024c0590532004424a82c10076125c0c7804903da25d42a8907f05e201cc1a187af0116017c7d540738022112402c820d086e0b1c0d2404980b20a6400884950582121c24b815d031e05bc22481bd037e1804024845b00ce07ac090807c8023028423280df012602f4050859d00e6004426e84e28023075414c8059002101ce05e80930142075406f829900b201cc008c5511aa225e4064801080e7024c050807309be02ec01940df812602f405081d5031e038402c852d0a6a037c1568cd90a95038605e809301421674039811d0242112403e8032817b028404982990b3a01cc02c809b025e06ac29881250025024e03980590b3a02f404980a1012a1264231889303c901ce05080e100e6024c449801281c302f4039c0a1041e038423281d500b204ec00985fb06d20dd42ce8073031904ee04681d50532016429880130bf607244dc40e181c21194097c893043d038623285f5031e05bc070813b090e125c24a84dd00b2021409781b5030632440ef89790a6a10d2107c05901420a642328c5d041e154412181690bf605740b781ea841f028410781d58bea0752107c16d01420a6402c846518ba1124746866700360132106c80d086d016602c80a082af0d0c0e240418082055a007c34b001d0336066815681531b1405442098d8a0b0a101c6c51fd508063628e4283fb1b142ad40498d8a01220fdc6c509f1046620b811883f30aac08c4125869604920fbc6c50ab100c6018815683eb055c362820883e3) (ReplayFast.packedGroup 6 0x2c27d83d50b2603bc26183310e7e06f407581a6801701f400884fb07aa002c2ab880d012a063c3e083de8023001c11987c1110203ac04980fd00fa004431880bb0cb9004603e80110bce063c33b401180fa01bc0ae866d06621cfc0de400b8f8201f427d83d50ea2001c1ef81b10efa002c04a818f0125002e03e858d1f361ce48a1872d07e61c6c35e80a10f2e23e447a8875024a033423a400780fa00842d385930106002c01780710076012c023875107be06c403484a10a06004408084ab1f361ce48a1872d0dd2001a034c07d0b1a117c05785930e3a040403f807d01ae03c400881a50a7214dc29a806880e3002c038402f801600bc025807189f601960a685ea809701f4010880d0aae002c041804b07be063c250404b80fa0084020c5a7020900ee03e81050d1d00be03e800b0042169c017807d00160084020804b00ca00ec062807104de12ac003912680cb140c025c07d0016020c02080e30b1a011c34782fd015e117c080807f00e1011e00580210b4e05340da404180fa002c04180210b4e0104318403b8042169c00580830b2616bc3d887b50116019409b808502460804023851d0636023c2a0804b0076045a025c0210b4e020c00585930b5e04dc04281230402147418d808f009607140c380830042164c09b80f305d204b4123408f8686012c17a40658042164c3d8808b0f6a16bc041813312c207942e085c90baa17447ab80650a82405c23f841b056a0804044c157142501960e880970086008400587b70106154c80f80650112072c05440898b4e012c0f8821702f1002e0108593024208cc021802700561ec40058f4b00b214e429e808f01b1002e0108233004e00ac3db87b5078e07bc4409209239e02240d080c310a205d40688c71182a321c069835318c6039400540d18042020c1198027078e07bc44080eb03fe03443be80df00e61a1c35590450d51037e03e80e30a523c4c2b240d18cb601cc2be402b80fa08cc01383c703de220402180a10242164c29685330aae20347a5820103f2473c04480f503b61ec43db81e50b8217242e887e50c8221940c1802b06a63a8c752810d1d41020e3e0802180fa086401086470b3e04a401c81210cfe0d8439d81fb130e110c09b83c7013a15540f3894b007a06ac0b580ad0106050c331862102ee047c1954021843205ec010815b0bce01f4050815b024216142cf8137004e0f1c2f58547141a21040d6402180fa1614050802104d6055427d8a0d0a9a226c44a816d0c590086010888100921382010c1550041033622e821281973acc63b81070a8217fc2fa850e8193080c06640c180fa029c7a28761113102fe101880f03f5001603e80a1023a0f4c00240bb81c6075204ac14d0941024e10284e88123056c02e407d80fa024404a87c101760246048815f02b2037a048c07d02b21f04048407d80fa0564049407d817e037c3e380bf01be0304064807d0196068406840cb846603ac0498645060216d40f740bf82be024a03ec09302a601f205ec0d70972072a05ac1570185024e05d809301961f1c05f8093110202d419880bc816b1f1c05f80b50466068444080eb01a240ac05e40bb8176056c049422382aa128210cc791013507a619281e904310876270814d0bc908660af80230432028c0a981c3155508661bc803281970534065420d8076139a00dc20700363d7c64a40358d2e00d20e0c411040a083207fc1a9002500363b682e105be0b540e085a70466164c17b80ef0096003465a80ff06362484439816501cd012e01983770095003600684a284270814158421184060842070c5fd01c1011e001804704150016002816519ed08460fd800308220d72066c41103f500a651482b7078e07ec17b8eac801300a4004401180220332054c009002202a2080c0090022040206ec0dd0011036600880d8841f3fcc00442098012004410442038022080c004420180120044100420b802235da0fec01103fa0022033c067001107ee004801103f506b60d6800883ff148c00441f9802210120fbc0110a5d033e067800883eb098c004416382c600220f6c009002207da0f5c1f50011079e0f3800882ef05dc00441818022060400441e9875e00220f2c0111109077e1d3800883a7002400881d283b3115400441d588f200220e0c1c100110746008905a835300440d48008832700240088192839f21c400441cd90f200220e4c97d001106fe7978008837b10b400441b580221f220b2c165001106c600887a90011052e0a58008828f002400881468357103c00441a590ee00220d1c0110681067e36d8008827b0024008813c832f13fc004412d825a00220c7c42b001106360088fb68237004408d800883073c3c00440978022025a0b7c939001105b6653800882130024008810882d7232c00441078012004408341038022040c00440ff802203fc00441698012004415c40f7802203dc0044161927a00220aec39f0011050e3ad800881e703cc004413b89b20022097c79f0011049e81a8008824b21b4004411f80223e4a08ec29f00110466150800882270a4c00441118506002206ac0d50011043e3348008821b1b1c00440e38cca0022070c0111f42002206fc01114e103460088a6e8197004438740c9802229d2060c011122502fe0088706817b004437d40bb80221b3205ac0110d71))) (q (q (ReplayFast.packedGroup 6 0xedc093400f800a002c0ac815313c10036002800b02be054c0ac89f08017001403e800b0432028408c80230f22070c1bc80dd024e07a40cb88f90c421ffc00680c9040607ec10882c700d63f440708725018d003603e80050142046410d8e6e8017001403e800b0142046409080230f22164c1198099004e02740f7837901ba065c07b862103a6077c62b86bb0f621f948f881e48017001403e81190d3a04bc46483b7024e070a004c15f0009001e0108232800b00240b280070f7a003400580050e52179403c8048800b01f400780e3001200340508007002207ec0ad87530e8601b4002814d03da0b1c27083c700260f9c3b9827501960cb40f9401380fa00340ad800f0022001c0fd800b0ea601b400282c703da1d0c07180a1013a006a008c00d056e0242007c00d036d002e005812900b606da006c7c7000d002600387c7001a179402e807d000e1f1c006875300121ef432385e500da047400780a101c6147c15b83c703f607b40a48e8d000a068c28785f5005d003e00387c7001a00243a985e500da053427082b7242a07b2006c07d000e1f1c006800900920adc0f681fb0022029c3de800b001e004c1e785f907ea007c7654013801e001c3e3800900920adc0fd83c7001a002c009869d07c600740768162802701f4003804900120f1c05380111e8a227446687bd03a605bc01e400f800e1f1c006800900920adc0f681fb078e1ef4005802f001e1a74009862103ea007c0048049078e001c3e382b703f600340f6800f0d3a004c31087bd0f5e074c3748f790a3e0b1c0fb80b6802701f405380111e8a227446680070f7a067c030811d0c09003e003802f0f7a074c0058b3507c6033c3c487f50ee21dcc3b5801f001d003600380090f7a074c3a1800d007e0f4c163801302fa081c03b90ff0a0e015c3748c0b0091004e003851f001a063400887bd0e86002c0a3805b135618140898038801b0f4c07f8099000e1ef40e980130a120274016805700fa03fc05380111e8a226479a85430b0a001c3a180090016003454a819902e900362ba8573000e1ef4005800d068a05d417580590091004e00382c7000e1d0c04e82068023001c28f815b0ced003e2df83e912ed00260ec80070f7a004c007800902aa0f7a004c013000e002c00780110e8e1df4012800900320052004c07d01c6001c00482c6804b0d140034015800e147c00a401980fa038c0538585113222741db88cd0f2e07343ce401580fa029c7a282228027001c00787c70439003e00783c50021003e00387bd000e1f1c0ec807d002a029c2c28013000e00c40078621027600dc1e788d10ec645dc2a78019005e39f200cc0190015003e0198035002a00c4009800b004a003a01ac0150062004c73580250fb500c600981b102a20602012c07d002a161400380110e8e06fc163802518b239f40848031033a0512012c0150026004403e800b06a2029c2c280190a9e41a41cd8899076e001c80c8796802b01f4009800700221d1c00581890c8e1d4c0a580e31cfa00c401783450bea06ec73d4013912e004603e8007002a1f1c3cd80a70016004c3a18011004a00bc2ff87bd027a44bc01d8f45113a23340d4803503a6076401b803d027e3b143ed403d813a053a012c21f011a075a008c07d002a001c3e3879b014e1d0c009800b00c6076400881d3006a009410f8e8d18c206cc046809d0411009603e81d30352198c005806303b2005400387c70f36029c3a180130132027449d894b01f6029401d815b1e8a2264451889d039e200446680db039201ac02880750c4208446db401580fa004c0058007002a018c3a187c7014207640128df51862080c06481fb017e1ef43db82c7114205040e9894d238602740d480e6804b004c005800701d2066c10f87bd02110056009800b000e0054074819b043e16fc017401583b201f400387430f8e004c0058def1be204fc1a7834d004e379c6f580a103c2075c0128df502923c6c00a80030192487c0fe807a80631804083402f8e861ef40834013800e00bc3de87c7006a01f4017879b014e00c401d8f45113a23340ec8477001605cc00980011c52027c01b83530476188472d856f05a2188a01dc5650c1a0614336403580fa038c0c9857d030a1812018c51f000d00be0ec8477001605cc0098035000e1ef43e3851f00fa002c6f98de71bf230cc6f7835906ae038c237863f0182191a009c00721f22704865804f0f8e0842005c07d000e1f1c00980a30016052c3a981eb0f3600bc2aa80110c8e038c28f866b0e86027401d82c7007a04240b4819b006230c41038fe0807b318475d8df8806301f4003851f0f8e002c335801301461554017803b02961d4c0f5879b0022191c0718195010a00f43b583cf07d243e417680311bf230c409a87e4807b166c08a403b80fa0fd403e80ab010e00f41018e82805f004c0518164802700bc06a807d0016001c3e3802f0aaa04440d480110c8e038c28f866b0e86004c0c68045031600e603e81a91d0e0fd416380130e622014286402f8352004400387c7032a02f40e585270026078c0bf820a804301f407581d5012500463de80068017070c02440078016001c0aa800702721f0401c400b80fa002c0038041000e04e410c839a80170194003c00b000e0f540ad8038800f026c0c88167000d002e00380930022) (ReplayFast.packedGroup 4 0x43c000837702e2003a008c011040a004e002800b02be222a008c00d0f820014005800d001e08cc2b6815901f203d405c80b3124e00b2007c00b00990036002800b02be05640dc891b02ce2a22005c00500fa1e440718023001a003c02980130142164c00880850016000c7468c5d0205002e03e8005001e058400580150035005e0a98004802b01f400880190019004603e8005001a003c0b080a10026014c110800b06f2054c1c5819718ae39bc73581590c4216b4008813113da070410681ae802701f4002800d0b26003c0b080e30046086c06e80110016054c0ac81a713da008489389ee80230014006802300061a6c04384e8801f003c03e80050022008c06e80a280230014011800f00220de40514011801e004c008800500461e440b480f700ce077408d40118022003a009c00f002600140068593101a004401180030f22026400e83c1034e05a407b8381002e046c044800d0b26069c07a8014803b01f4002800d040a002c2c6812711f221d4107845f0037054c7fa4015800a00342c980230f2203dc10a838100bd004e100800500fa008c0018119002600541fa801b06f2086c736401b800a01f4006802300060066009801501c60084085800c802b002c00281531ffd004e893800c802301f4002869d0046046409780a31192)) (q (ReplayFast.packedGroup 3 0xa2001c7bd0003003c00080130b26000c10085af11f600aa001c00f002a002c0098233008646e400f8007004602640954001801e006c00180130002004401982330132473c0e340038036000c00a80188007005400d8013000a20340008011003a002c00b80ad00e608cc01384e90132071c31080030169006e0188035001d005e00b801a806b000402a8099013a02c4019c015001500c60e980130102003a017cfa300f900b60b5807c804f050c03e400b8016249a002c119000900961c480048047043c03e4021814201f200fc00b150500760058a7a8037002c4fb4019801628ba00ac1590009000603e80050352) (q (ReplayFast.packedGroup 1 0x4dc0758a3b000a28a43bf800708ce29f2003c0010e7e0024017871b001a2bb453c8663005900160048001088e08844408021147600940018a8717de) (ReplayFast.packedGroup 0 0x1500021f040dc80010f82000c000888100122a1c5f781210b3e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29299 : (runProg 6 (evenMask 217) (s29299,get4 s29299 0) p29299).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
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
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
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
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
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
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6355 := (m.poolC false [18, 23] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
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
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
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
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 39, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h8 h16 h70 h72 h76 h78 h84 h90 h94 h127 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have u64 := (R u128 Z3264 128)
  have good : Claims4 f s29299 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3399,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1108,(R (R Z4944 u76 76) u84 84),Z1108,Z1108⟩,⟨Z1772,Z5986,Z1772,Z1772⟩,⟨(R u113 Z2555 113),Z7525,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z194,Z3708,Z194,Z194⟩,⟨(R u8 Z1204 8),(R Z5044 u76 76),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u70 Z1973 70),(R Z6578 u94 94),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨Z2770,Z7665,Z2770,Z2770⟩⟩,⟨⟨Z512,(R (R Z4060 u76 76) u84 84),Z512,Z512⟩,⟨Z1388,(R Z5364 u84 84),Z1388,Z1388⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6833,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2882,Z7844,Z2882,Z2882⟩⟩,⟨⟨(R Z932 u84 84),Z4544,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1541 u26 26),Z5694,(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨Z2329,Z7234,Z2329,Z2329⟩,(R u109 Z3137 109)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3500,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1148,(R Z4967 u76 76),Z1148,Z1148⟩,⟨Z1849,Z6294,Z1849,Z1849⟩,⟨Z2628,Z7570,Z2628,Z2628⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z3763,(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨(R u8 Z1221 8),(R Z5206 u84 84),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2020,Z6733,Z2020,Z2020⟩,⟨Z2791,Z7718,Z2791,Z2791⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4108 u76 76),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1411,(R Z5393 u84 84),Z1411,Z1411⟩,⟨Z2206,Z6857,Z2206,Z2206⟩,(R Z2970 u26 26)⟩,⟨⟨Z988,Z4584,Z988,Z988⟩,⟨Z1599,Z5755,Z1599,Z1599⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7413,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R u128 Z3185 128)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3559,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1164,(R Z5000 u76 76),Z1164,Z1164⟩,⟨Z1876,Z6410,Z1876,Z1876⟩,⟨(R Z2678 u84 84),(R Z7601 u94 94),(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R Z348 u72 72),Z3821,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R Z1279 u26 26),Z5272,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2054,Z6785,Z2054,Z2054⟩,⟨(R u127 Z2833 127),Z7766,(R u127 Z2833 127),(R u127 Z2833 127)⟩⟩,⟨⟨Z767,Z4248,Z767,Z767⟩,⟨(R Z1439 u26 26),Z5470,(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨(R (R u107 Z2241 107) u111 111),Z7076,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,(R u107 Z3028 107)⟩,⟨⟨Z1005,Z4660,Z1005,Z1005⟩,⟨Z1615,Z5775,Z1615,Z1615⟩,⟨(R u113 Z2507 113),(R Z7444 u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R u128 (R u127 Z3293 127) 128)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3632,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1187,(R Z5018 u76 76),Z1187,Z1187⟩,⟨(R u109 Z1918 109),Z6478,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2731,Z7646,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z434 65),Z3859,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1349 90),Z5308,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2076,Z6806,Z2076,Z2076⟩,⟨(R Z2866 u64 64),(R Z7792 u94 94),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4408,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1505,Z5561,Z1505,Z1505⟩,⟨(R u107 Z2276 107),(R Z7141 u94 94),(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R Z3078 u64 64)⟩,⟨⟨Z1078,(R Z4923 u76 76),Z1078,Z1078⟩,⟨Z1656,Z5818,Z1656,Z1656⟩,⟨(R u49 Z2523 49),Z7479,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3417,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1121 u6 6),(R (R Z4950 u76 76) u84 84),(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨Z1781,(R Z5994 u94 94),Z1781,Z1781⟩,⟨Z2575,(R Z7533 u94 94),Z2575,Z2575⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3716,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1208,(R Z5049 u76 76),Z1208,Z1208⟩,⟨Z1981,(R Z6594 u94 94),Z1981,Z1981⟩,⟨Z2776,Z7671,Z2776,Z2776⟩⟩,⟨⟨(R u107 Z554 107),(R Z4080 u76 76),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1393,(R Z5374 u84 84),Z1393,Z1393⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6841,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u128 Z2886 128)⟩,⟨⟨Z958,Z4558,Z958,Z958⟩,⟨Z1573,Z5710,Z1573,Z1573⟩,⟨(R u45 Z2334 45),(R Z7261 u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u127 (R u109 Z3145 109) 127)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3517,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1152,(R Z4974 u76 76),Z1152,Z1152⟩,⟨Z1856,Z6326,Z1856,Z1856⟩,⟨Z2648,Z7574,Z2648,Z2648⟩⟩,⟨⟨(R u8 Z308 8),Z3793,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1236,Z5225,Z1236,Z1236⟩,⟨Z2032,Z6744,Z2032,Z2032⟩,⟨(R Z2813 u63 63),(R Z7736 u94 94),(R Z2813 u63 63),(R Z2813 u63 63)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4116 u76 76),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1419,(R Z5409 u84 84),Z1419,Z1419⟩,⟨(R u43 Z2223 43),Z6865,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u90 Z2976 90)⟩,⟨⟨Z993,Z4604,Z993,Z993⟩,⟨Z1603,Z5759,Z1603,Z1603⟩,⟨(R Z2456 u64 64),Z7419,(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R u128 Z3198 128)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3586,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1175,(R Z5005 u76 76),Z1175,Z1175⟩,⟨Z1880,Z6426,Z1880,Z1880⟩,⟨(R u49 Z2682 49),Z7608,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z3827,(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨(R u90 Z1286 90),Z5279,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u8 Z2058 8),Z6789,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2843,(R Z7774 u94 94),Z2843,Z2843⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R Z4288 u84 84),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨(R (R Z1464 u76 76) u84 84),Z5497,(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u43 Z2246 43),Z7101,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u127 (R u107 Z3037 107) 127)⟩,⟨⟨Z1009,Z4680,Z1009,Z1009⟩,⟨Z1619,Z5780,Z1619,Z1619⟩,⟨(R u113 Z2511 113),Z7449,(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R u128 (R u127 Z3297 127) 128)⟩⟩,⟨⟨⟨Z139,Z3641,Z139,Z139⟩,⟨Z1191,(R Z5025 u76 76),Z1191,Z1191⟩,⟨(R u109 Z1931 109),Z6506,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2750,Z7650,Z2750,Z2750⟩⟩,⟨⟨Z455,Z3863,Z455,Z455⟩,⟨(R (R u90 Z1356 90) u94 94),(R Z5322 u84 84),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨Z2081,Z6812,Z2081,Z2081⟩,⟨Z2870,Z7804,Z2870,Z2870⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4496,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1510,Z5658,Z1510,Z1510⟩,⟨(R u45 Z2312 45),Z7160,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3087⟩,⟨⟨Z1090,(R Z4928 u76 76),Z1090,Z1090⟩,⟨(R (R Z1672 u80 80) u94 94),Z5830,(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨(R u49 Z2527 49),Z7496,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3324⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3462,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u70 Z1127 70),(R Z4956 u76 76),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨(R u107 Z1815 107),Z6010,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2602 113),Z7541,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3735,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u8 Z1213 8),(R Z5197 u84 84),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z1986,Z6630,Z1986,Z1986⟩,⟨Z2781,Z7678,Z2781,Z2781⟩⟩,⟨⟨(R Z559 u76 76),(R Z4088 u76 76),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1398,(R Z5378 u84 84),Z1398,Z1398⟩,⟨Z2177,Z6845,Z2177,Z2177⟩,(R u113 Z2921 113)⟩,⟨⟨Z979,Z4564,Z979,Z979⟩,⟨Z1578,Z5715,Z1578,Z1578⟩,⟨(R u109 Z2357 109),Z7401,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3158⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3525,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1156,(R Z4991 u76 76),Z1156,Z1156⟩,⟨Z1864,Z6354,Z1864,Z1864⟩,⟨Z2652,Z7584,Z2652,Z2652⟩⟩,⟨⟨Z340,Z3800,Z340,Z340⟩,⟨(R Z1251 u72 72),Z5253,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R Z2046 u111 111),(R Z6755 u94 94),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2820,Z7754,Z2820,Z2820⟩⟩,⟨⟨(R u109 Z664 109),Z4214,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1423,Z5449,Z1423,Z1423⟩,⟨(R u107 Z2229 107),Z6870,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u90 Z2987 90)⟩,⟨⟨Z997,Z4624,Z997,Z997⟩,⟨(R u127 Z1607 127),Z5765,(R u127 Z1607 127),(R u127 Z1607 127)⟩,⟨(R u49 Z2490 49),(R Z7425 u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R u128 (R u127 Z3241 127) 128)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3602,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1179,(R Z5009 u76 76),Z1179,Z1179⟩,⟨Z1884,Z6442,Z1884,Z1884⟩,⟨(R u113 Z2712 113),Z7618,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u8 Z363 8),Z3831,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u90 Z1335 90),Z5287,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u8 Z2062 8),Z6796,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2850,(R Z7780 u94 94),Z2850,Z2850⟩⟩,⟨⟨(R u16 Z784 16),(R Z4304 u84 84),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1470,Z5521,Z1470,Z1470⟩,⟨(R u43 Z2250 43),Z7112,(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u107 Z3045 107)⟩,⟨⟨Z1064,Z4698,Z1064,Z1064⟩,⟨(R u16 Z1628 16),Z5786,(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u113 Z2515 113),(R Z7457 u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R u128 Z3301 128)⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3672,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1195,(R Z5031 u76 76),Z1195,Z1195⟩,⟨Z1955,Z6522,Z1955,Z1955⟩,⟨Z2757,(R Z7655 u94 94),Z2757,Z2757⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3874,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1361,(R Z5330 u84 84),Z1361,Z1361⟩,⟨Z2089,(R Z6820 u94 94),Z2089,Z2089⟩,⟨(R u128 Z2874 128),Z7812,(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨Z883,Z4516,Z883,Z883⟩,⟨(R Z1516 u94 94),Z5665,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2317 109),Z7190,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u128 Z3095 128)⟩,⟨⟨Z1095,(R Z4932 u76 76),Z1095,Z1095⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5854,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2531 49),Z7504,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3335⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3493,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1134,(R Z4961 u76 76),Z1134,Z1134⟩,⟨(R u107 Z1828 107),Z6118,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2614 113),Z7554,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3759,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨(R u8 Z1217 8),(R Z5202 u84 84),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z1990,Z6678,Z1990,Z1990⟩,⟨Z2785,Z7693,Z2785,Z2785⟩⟩,⟨⟨(R u16 Z582 16),(R Z4100 u76 76),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1407,(R Z5385 u84 84),Z1407,Z1407⟩,⟨Z2201,(R Z6851 u94 94),Z2201,Z2201⟩,Z2942⟩,⟨⟨(R Z983 u84 84),Z4574,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1586,Z5744,Z1586,Z1586⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7406,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,(R Z3180 u64 64)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3546,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1160,(R Z4996 u76 76),Z1160,Z1160⟩,⟨Z1870,Z6386,Z1870,Z1870⟩,⟨Z2671,(R Z7597 u94 94),Z2671,Z2671⟩⟩,⟨⟨Z344,Z3814,Z344,Z344⟩,⟨Z1267,Z5268,Z1267,Z1267⟩,⟨Z2050,Z6780,Z2050,Z2050⟩,⟨(R u127 Z2827 127),Z7760,(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨Z724,Z4232,Z724,Z724⟩,⟨Z1433,Z5465,Z1433,Z1433⟩,⟨(R u107 Z2234 107),Z6876,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u90 Z2992 90)⟩,⟨⟨Z1001,Z4644,Z1001,Z1001⟩,⟨(R u127 Z1611 127),Z5770,(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u49 Z2496 49),Z7429,(R u49 Z2496 49),(R u49 Z2496 49)⟩,(R u127 Z3248 127)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3613,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1183,(R Z5014 u76 76),Z1183,Z1183⟩,⟨Z1888,Z6462,Z1888,Z1888⟩,⟨(R u113 Z2719 113),Z7628,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z3847,(R u16 (R u8 Z373 8) 16),(R u16 (R u8 Z373 8) 16)⟩,⟨(R u90 Z1342 90),Z5303,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2066,Z6801,Z2066,Z2066⟩,⟨Z2859,(R Z7787 u94 94),Z2859,Z2859⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),Z4383,(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨Z1475,Z5545,Z1475,Z1475⟩,⟨(R u107 Z2270 107),Z7129,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R Z3073 u64 64)⟩,⟨⟨Z1070,Z4716,Z1070,Z1070⟩,⟨(R u16 Z1637 16),Z5797,(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u113 Z2519 113),Z7469,(R u113 Z2519 113),(R u113 Z2519 113)⟩,(R u128 Z3306 128)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3682,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1199,(R Z5037 u76 76),Z1199,Z1199⟩,⟨(R Z1966 u6 6),Z6554,(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2763,Z7660,Z2763,Z2763⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z3878,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1369,(R Z5358 u84 84),Z1369,Z1369⟩,⟨(R Z2099 u72 72),Z6824,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2878,Z7834,Z2878,Z2878⟩⟩,⟨⟨(R Z907 u26 26),Z4528,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1523,Z5669,Z1523,Z1523⟩,⟨(R u109 Z2325 109),(R Z7218 u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3102⟩,⟨⟨Z1100,(R (R Z4937 u76 76) u84 84),Z1100,Z1100⟩,⟨Z1755,Z5903,Z1755,Z1755⟩,⟨(R u113 Z2551 113),Z7508,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3412,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1110,(R (R Z4946 u76 76) u84 84),Z1110,Z1110⟩,⟨Z1778,Z5989,Z1778,Z1778⟩,⟨(R u113 Z2556 113),Z7526,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3710,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1205,(R Z5045 u76 76),Z1205,Z1205⟩,⟨Z1975,(R Z6582 u94 94),Z1975,Z1975⟩,⟨Z2772,Z7667,Z2772,Z2772⟩⟩,⟨⟨(R u43 Z522 43),(R Z4068 u76 76),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1390,(R Z5368 u84 84),Z1390,Z1390⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6837,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u128 Z2883 128)⟩,⟨⟨Z936,Z4546,Z936,Z936⟩,⟨(R (R Z1544 u14 14) u26 26),Z5698,(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R u45 Z2330 45),(R Z7248 u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u109 Z3139 109)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3501,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1149,(R Z4968 u76 76),Z1149,Z1149⟩,⟨Z1850,Z6298,Z1850,Z1850⟩,⟨Z2645,Z7571,Z2645,Z2645⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),Z3764,(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨Z1223,Z5217,Z1223,Z1223⟩,⟨Z2021,Z6738,Z2021,Z2021⟩,⟨Z2797,Z7719,Z2797,Z2797⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4110 u76 76),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1412,(R Z5403 u84 84),Z1412,Z1412⟩,⟨(R u43 Z2213 43),Z6858,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R Z2971 u26 26)⟩,⟨⟨Z990,Z4592,Z990,Z990⟩,⟨Z1600,Z5756,Z1600,Z1600⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7414 u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R u128 Z3186 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3572,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1165,(R Z5002 u76 76),Z1165,Z1165⟩,⟨Z1877,(R Z6414 u94 94),Z1877,Z1877⟩,⟨(R Z2679 u84 84),(R Z7602 u94 94),(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨(R Z349 u72 72),Z3822,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u90 Z1281 90),Z5273,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2055,Z6786,Z2055,Z2055⟩,⟨Z2836,(R Z7769 u94 94),Z2836,Z2836⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R Z4274 u84 84),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u90 Z1440 90),Z5471,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u43 Z2243 43),Z7078,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u127 (R u107 Z3031 107) 127)⟩,⟨⟨Z1006,Z4664,Z1006,Z1006⟩,⟨(R u127 Z1616 127),Z5776,(R u127 Z1616 127),(R u127 Z1616 127)⟩,⟨(R u113 Z2508 113),Z7445,(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R u128 (R u127 Z3294 127) 128)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3633,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1188,(R Z5019 u76 76),Z1188,Z1188⟩,⟨(R u109 Z1924 109),Z6482,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2734,Z7647,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z440 65),Z3860,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1353 90),(R Z5313 u84 84),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2077,Z6808,Z2077,Z2077⟩,⟨Z2867,Z7797,Z2867,Z2867⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4472,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1506,Z5577,Z1506,Z1506⟩,⟨(R u45 Z2299 45),(R Z7142 u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3080⟩,⟨⟨Z1082,(R Z4925 u76 76),Z1082,Z1082⟩,⟨(R u128 Z1658 128),Z5819,(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨(R u49 Z2524 49),Z7483,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3418,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1122,(R Z4952 u76 76),Z1122,Z1122⟩,⟨Z1782,Z6005,Z1782,Z1782⟩,⟨(R u49 Z2576 49),(R Z7534 u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3718,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u8 Z1209 8),(R Z5051 u76 76),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u70 Z1982 70),Z6610,(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2777,Z7673,Z2777,Z2777⟩⟩,⟨⟨(R u107 Z556 107),(R Z4082 u76 76),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1394,(R Z5375 u84 84),Z1394,Z1394⟩,⟨Z2155,Z6842,Z2155,Z2155⟩,Z2889⟩,⟨⟨Z959,Z4560,Z959,Z959⟩,⟨Z1574,Z5711,Z1574,Z1574⟩,⟨(R u45 Z2335 45),Z7283,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u127 (R u109 Z3147 109) 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3519,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1153,(R Z4975 u76 76),Z1153,Z1153⟩,⟨Z1858,Z6330,Z1858,Z1858⟩,⟨Z2649,Z7575,Z2649,Z2649⟩⟩,⟨⟨(R u8 Z309 8),Z3794,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R (R Z1248 u72 72) u84 84),Z5230,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z2038,Z6746,Z2038,Z2038⟩,⟨(R u127 Z2815 127),(R Z7737 u94 94),(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨(R u109 Z659 109),Z4206,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1420,(R Z5415 u84 84),Z1420,Z1420⟩,⟨(R u43 Z2225 43),Z6866,(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z2978⟩,⟨⟨Z994,Z4608,Z994,Z994⟩,⟨Z1604,Z5762,Z1604,Z1604⟩,⟨(R u128 Z2475 128),Z7420,(R u128 Z2475 128),(R u128 Z2475 128)⟩,(R Z3209 u94 94)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3598,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1176,(R Z5006 u76 76),Z1176,Z1176⟩,⟨Z1881,Z6430,Z1881,Z1881⟩,⟨(R u49 Z2688 49),Z7612,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u8 Z359 8),Z3828,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u90 Z1287 90),Z5280,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u8 Z2059 8),Z6790,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2844,(R Z7776 u94 94),Z2844,Z2844⟩⟩,⟨⟨(R Z776 u111 111),(R Z4294 u84 84),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1466,Z5499,Z1466,Z1466⟩,⟨(R u43 Z2247 43),Z7103,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u107 Z3041 107)⟩,⟨⟨Z1042,Z4684,Z1042,Z1042⟩,⟨Z1625,Z5781,Z1625,Z1625⟩,⟨(R u113 Z2512 113),Z7450,(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R u128 (R u127 Z3298 127) 128)⟩⟩,⟨⟨⟨Z141,Z3653,Z141,Z141⟩,⟨Z1192,(R Z5026 u76 76),Z1192,Z1192⟩,⟨Z1939,Z6510,Z1939,Z1939⟩,⟨Z2754,(R Z7652 u94 94),Z2754,Z2754⟩⟩,⟨⟨Z459,Z3866,Z459,Z459⟩,⟨(R (R u90 Z1358 90) u94 94),(R Z5323 u84 84),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2083,Z6813,Z2083,Z2083⟩,⟨(R u128 Z2871 128),Z7805,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4498,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1513 u94 94),Z5661,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2314 109),Z7165,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u128 Z3089 128)⟩,⟨⟨Z1091,(R Z4929 u76 76),Z1091,Z1091⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5833,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2528 49),Z7501,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3326⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3488,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1128,(R Z4957 u76 76),Z1128,Z1128⟩,⟨(R u107 Z1818 107),Z6014,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2603 113),Z7542,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3738,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1214,(R Z5198 u84 84),Z1214,Z1214⟩,⟨(R u70 Z1987 70),Z6654,(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨Z2782,Z7679,Z2782,Z2782⟩⟩,⟨⟨(R u16 Z571 16),(R Z4090 u76 76),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1399,(R Z5379 u84 84),Z1399,Z1399⟩,⟨Z2178,Z6846,Z2178,Z2178⟩,(R u113 Z2928 113)⟩,⟨⟨Z980,Z4568,Z980,Z980⟩,⟨Z1580,Z5727,Z1580,Z1580⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z7402 u94 94),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3167⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3528,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1157,(R Z4992 u76 76),Z1157,Z1157⟩,⟨Z1866,Z6355,Z1866,Z1866⟩,⟨Z2660,(R Z7588 u94 94),Z2660,Z2660⟩⟩,⟨⟨Z341,Z3810,Z341,Z341⟩,⟨(R (R Z1252 u72 72) u84 84),Z5258,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R Z2047 u111 111),Z6758,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u127 Z2821 127),Z7755,(R u127 Z2821 127),(R u127 Z2821 127)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z4216,(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1430,Z5450,Z1430,Z1430⟩,⟨(R u107 Z2230 107),Z6871,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u90 Z2988 90)⟩,⟨⟨Z998,Z4632,Z998,Z998⟩,⟨(R u127 Z1608 127),Z5766,(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨(R u49 Z2491 49),Z7426,(R u49 Z2491 49),(R u49 Z2491 49)⟩,(R u128 (R u127 Z3242 127) 128)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3606,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1180,(R Z5010 u76 76),Z1180,Z1180⟩,⟨Z1885,Z6450,Z1885,Z1885⟩,⟨(R u113 Z2713 113),Z7619,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z3842,(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨(R u90 Z1336 90),Z5288,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2063,(R Z6797 u94 94),Z2063,Z2063⟩,⟨Z2852,(R Z7782 u94 94),Z2852,Z2852⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),(R Z4306 u84 84),(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨Z1471,Z5522,Z1471,Z1471⟩,⟨(R u43 Z2251 43),Z7114,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3052⟩,⟨⟨Z1065,Z4700,Z1065,Z1065⟩,⟨Z1630,Z5789,Z1630,Z1630⟩,⟨(R u113 Z2516 113),(R Z7459 u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩,(R u128 Z3302 128)⟩⟩,⟨⟨⟨Z161,Z3675,Z161,Z161⟩,⟨Z1196,(R Z5032 u76 76),Z1196,Z1196⟩,⟨Z1960,Z6526,Z1960,Z1960⟩,⟨Z2759,(R Z7656 u94 94),Z2759,Z2759⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3875,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1362,(R Z5335 u84 84),Z1362,Z1362⟩,⟨Z2092,Z6821,Z2092,Z2092⟩,⟨(R u128 Z2875 128),Z7819,(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨(R Z904 u26 26),Z4518,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R Z1517 u94 94),Z5666,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2322 109),(R Z7193 u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u128 Z3096 128)⟩,⟨⟨Z1096,(R Z4933 u76 76),Z1096,Z1096⟩,⟨Z1731,Z5857,Z1731,Z1731⟩,⟨(R u49 Z2532 49),Z7505,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3495,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u70 Z1137 70),(R Z4962 u76 76),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1833,Z6130,Z1833,Z1833⟩,⟨(R u113 Z2616 113),Z7557,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3760,(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨(R u8 Z1218 8),(R Z5203 u84 84),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z1996,Z6682,Z1996,Z1996⟩,⟨Z2786,(R Z7701 u94 94),Z2786,Z2786⟩⟩,⟨⟨(R u16 Z584 16),(R Z4102 u76 76),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨Z1408,(R Z5387 u84 84),Z1408,Z1408⟩,⟨Z2202,(R Z6852 u94 94),Z2202,Z2202⟩,Z2946⟩,⟨⟨(R Z984 u84 84),Z4576,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1589,Z5745,Z1589,Z1589⟩,⟨(R u109 Z2363 109),Z7407,(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R Z3181 u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3553,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1161,(R Z4997 u76 76),Z1161,Z1161⟩,⟨Z1873,Z6394,Z1873,Z1873⟩,⟨Z2675,(R Z7598 u94 94),Z2675,Z2675⟩⟩,⟨⟨Z345,Z3817,Z345,Z345⟩,⟨(R Z1275 u26 26),Z5269,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2051,Z6781,Z2051,Z2051⟩,⟨(R u127 Z2828 127),Z7761,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R u16 Z732 16),Z4236,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R Z1434 u26 26),Z5467,(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u107 Z2238 107),Z7068,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z2993⟩,⟨⟨Z1002,Z4652,Z1002,Z1002⟩,⟨Z1612,Z5771,Z1612,Z1612⟩,⟨(R u49 Z2499 49),Z7430,(R u49 Z2499 49),(R u49 Z2499 49)⟩,(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3615,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1184,(R Z5015 u76 76),Z1184,Z1184⟩,⟨Z1889,Z6466,Z1889,Z1889⟩,⟨(R u113 Z2720 113),Z7639,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u8 (R Z376 u6 6) 8),Z3848,(R u8 (R Z376 u6 6) 8),(R u8 (R Z376 u6 6) 8)⟩,⟨(R u90 Z1343 90),Z5304,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u8 Z2067 8),Z6802,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R Z2861 u64 64),(R Z7788 u94 94),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),Z4384,(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨Z1477,Z5546,Z1477,Z1477⟩,⟨(R u107 Z2271 107),Z7133,(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R Z3074 u64 64)⟩,⟨⟨Z1071,Z4724,Z1071,Z1071⟩,⟨(R u16 Z1639 16),Z5798,(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u113 Z2520 113),Z7474,(R u113 Z2520 113),(R u113 Z2520 113)⟩,(R u128 Z3309 128)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z3683,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1200,(R Z5040 u76 76),Z1200,Z1200⟩,⟨(R Z1967 u6 6),Z6558,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2764,Z7662,Z2764,Z2764⟩⟩,⟨⟨(R u78 Z503 78),Z3881,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1371,(R Z5360 u84 84),Z1371,Z1371⟩,⟨(R Z2100 u72 72),Z6825,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2879,Z7837,Z2879,Z2879⟩⟩,⟨⟨(R Z908 u26 26),Z4532,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1528,Z5670,Z1528,Z1528⟩,⟨(R u109 Z2326 109),(R Z7229 u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3105⟩,⟨⟨Z1102,(R (R Z4940 u76 76) u84 84),Z1102,Z1102⟩,⟨Z1756,Z5970,Z1756,Z1756⟩,⟨(R u113 Z2552 113),Z7518,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3413,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1113,(R (R Z4947 u76 76) u84 84),Z1113,Z1113⟩,⟨Z1779,Z5990,Z1779,Z1779⟩,⟨(R u113 Z2557 113),Z7527,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3712,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1206,(R Z5047 u76 76),Z1206,Z1206⟩,⟨(R u70 Z1976 70),(R Z6586 u94 94),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨Z2773,Z7668,Z2773,Z2773⟩⟩,⟨⟨(R u43 Z531 43),(R Z4076 u76 76),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1391,(R Z5371 u84 84),Z1391,Z1391⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6839 u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u128 Z2884 128)⟩,⟨⟨Z941,Z4548,Z941,Z941⟩,⟨(R (R Z1545 u14 14) u26 26),Z5699,(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨(R u45 Z2331 45),Z7253,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u109 Z3141 109)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3503,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1150,(R Z4969 u76 76),Z1150,Z1150⟩,⟨Z1851,Z6302,Z1851,Z1851⟩,⟨Z2646,Z7572,Z2646,Z2646⟩⟩,⟨⟨Z300,Z3765,Z300,Z300⟩,⟨Z1229,Z5223,Z1229,Z1229⟩,⟨Z2025,(R Z6739 u94 94),Z2025,Z2025⟩,⟨(R Z2809 u63 63),Z7720,(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4112 u76 76),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1413,(R Z5405 u84 84),Z1413,Z1413⟩,⟨(R u43 Z2216 43),Z6861,(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R Z2972 u26 26)⟩,⟨⟨Z991,Z4596,Z991,Z991⟩,⟨Z1601,Z5757,Z1601,Z1601⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7417,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R u128 Z3195 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3582,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1166,(R Z5003 u76 76),Z1166,Z1166⟩,⟨Z1878,Z6418,Z1878,Z1878⟩,⟨(R Z2680 u84 84),(R Z7603 u94 94),(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨(R Z350 u72 72),Z3823,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u90 Z1283 90),Z5274,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u8 Z2056 8),Z6787,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2840,(R Z7771 u94 94),Z2840,Z2840⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R Z4276 u84 84),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u90 Z1443 90),Z5483,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u43 Z2244 43),Z7089,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u107 Z3033 107)⟩,⟨⟨Z1007,Z4668,Z1007,Z1007⟩,⟨(R u127 Z1617 127),Z5777,(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u113 Z2509 113),Z7447,(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R u128 (R u127 Z3295 127) 128)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3637,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1189,(R Z5023 u76 76),Z1189,Z1189⟩,⟨(R u109 Z1925 109),Z6486,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2748,Z7648,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z446 65),Z3861,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R u90 Z1354 90) u94 94),(R Z5316 u84 84),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨Z2078,(R Z6809 u94 94),Z2078,Z2078⟩,⟨(R u128 Z2868 128),Z7798,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4480,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1507,Z5578,Z1507,Z1507⟩,⟨(R u45 Z2300 45),Z7158,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u128 Z3083 128)⟩,⟨⟨Z1083,(R Z4926 u76 76),Z1083,Z1083⟩,⟨(R u128 Z1660 128),Z5823,(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u49 Z2525 49),Z7484,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3433,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u70 Z1124 70),(R Z4954 u76 76),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1784,Z6006,Z1784,Z1784⟩,⟨(R u49 Z2579 49),(R Z7535 u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3719,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1210,(R Z5052 u76 76),Z1210,Z1210⟩,⟨(R u70 Z1984 70),Z6614,(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨Z2779,Z7674,Z2779,Z2779⟩⟩,⟨⟨(R u107 Z557 107),(R Z4084 u76 76),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1395,(R Z5376 u84 84),Z1395,Z1395⟩,⟨Z2175,Z6843,Z2175,Z2175⟩,Z2893⟩,⟨⟨Z960,Z4562,Z960,Z960⟩,⟨Z1575,Z5712,Z1575,Z1575⟩,⟨(R u45 Z2337 45),Z7398,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u109 Z3150 109)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3521,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1154,(R Z4976 u76 76),Z1154,Z1154⟩,⟨Z1862,Z6334,Z1862,Z1862⟩,⟨Z2650,Z7576,Z2650,Z2650⟩⟩,⟨⟨(R u8 Z310 8),Z3795,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R Z1249 u84 84),Z5247,(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R Z2043 u111 111),Z6751,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2817,Z7742,Z2817,Z2817⟩⟩,⟨⟨(R u109 Z660 109),Z4208,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1421,Z5443,Z1421,Z1421⟩,⟨(R u107 Z2226 107),Z6867,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u90 Z2982 90)⟩,⟨⟨Z995,Z4612,Z995,Z995⟩,⟨(R u127 Z1605 127),Z5763,(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u128 Z2478 128),Z7423,(R u128 Z2478 128),(R u128 Z2478 128)⟩,(R u128 (R u127 Z3238 127) 128)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3599,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1177,(R Z5007 u76 76),Z1177,Z1177⟩,⟨Z1882,Z6434,Z1882,Z1882⟩,⟨(R u49 Z2694 49),Z7613,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z3829,(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨(R u90 Z1290 90),Z5281,(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨Z2060,Z6793,Z2060,Z2060⟩,⟨Z2846,(R Z7777 u94 94),Z2846,Z2846⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),(R Z4296 u84 84),(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨Z1467,Z5500,Z1467,Z1467⟩,⟨(R u43 Z2248 43),(R Z7109 u94 94),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u127 (R u107 Z3042 107) 127)⟩,⟨⟨Z1044,Z4694,Z1044,Z1044⟩,⟨Z1626,Z5783,Z1626,Z1626⟩,⟨(R u113 Z2513 113),(R Z7455 u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R u128 (R u127 Z3299 127) 128)⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3654,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1193,(R Z5027 u76 76),Z1193,Z1193⟩,⟨Z1943,Z6514,Z1943,Z1943⟩,⟨Z2755,(R Z7653 u94 94),Z2755,Z2755⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3868,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R (R u90 Z1359 90) u94 94),(R Z5325 u84 84),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2086,Z6814,Z2086,Z2086⟩,⟨Z2872,Z7808,Z2872,Z2872⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4500,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1514 u94 94),Z5663,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2315 109),Z7167,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u128 Z3091 128)⟩,⟨⟨Z1093,(R Z4930 u76 76),Z1093,Z1093⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5843,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2529 49),Z7502,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3489,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u70 Z1131 70),(R Z4958 u76 76),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R u107 Z1819 107),Z6018,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2604 113),Z7552,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3756,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u8 Z1215 8),(R Z5199 u84 84),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u70 Z1988 70),Z6658,(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2783,Z7682,Z2783,Z2783⟩⟩,⟨⟨(R u16 Z576 16),(R Z4092 u76 76),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1400,(R Z5380 u84 84),Z1400,Z1400⟩,⟨Z2195,(R Z6849 u94 94),Z2195,Z2195⟩,(R u113 Z2934 113)⟩,⟨⟨Z981,Z4570,Z981,Z981⟩,⟨Z1583,Z5738,Z1583,Z1583⟩,⟨(R u109 Z2360 109),Z7403,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3176⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3533,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1158,(R Z4993 u76 76),Z1158,Z1158⟩,⟨Z1867,(R Z6366 u94 94),Z1867,Z1867⟩,⟨Z2662,Z7592,Z2662,Z2662⟩⟩,⟨⟨Z342,Z3811,Z342,Z342⟩,⟨(R (R Z1253 u72 72) u84 84),Z5259,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R Z2048 u111 111),Z6760,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u127 Z2822 127),Z7756,(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),Z4220,(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1431,Z5451,Z1431,Z1431⟩,⟨(R u107 Z2232 107),Z6872,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u90 Z2990 90)⟩,⟨⟨Z999,Z4636,Z999,Z999⟩,⟨Z1609,Z5768,Z1609,Z1609⟩,⟨(R u49 Z2492 49),Z7427,(R u49 Z2492 49),(R u49 Z2492 49)⟩,(R u128 (R u127 Z3244 127) 128)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3608,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1181,(R Z5012 u76 76),Z1181,Z1181⟩,⟨Z1886,Z6454,Z1886,Z1886⟩,⟨(R u113 Z2714 113),Z7620,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z3843,(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨(R u90 Z1337 90),Z5290,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u8 Z2064 8),Z6798,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2853,(R Z7783 u94 94),Z2853,Z2853⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),(R Z4308 u84 84),(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨Z1472,Z5532,Z1472,Z1472⟩,⟨(R u43 Z2252 43),Z7116,(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3061⟩,⟨⟨Z1067,Z4704,Z1067,Z1067⟩,⟨(R u16 Z1633 16),Z5791,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u113 Z2517 113),Z7463,(R u113 Z2517 113),(R u113 Z2517 113)⟩,(R u128 Z3303 128)⟩⟩,⟨⟨⟨Z165,Z3677,Z165,Z165⟩,⟨Z1197,(R Z5033 u76 76),Z1197,Z1197⟩,⟨Z1964,(R Z6534 u94 94),Z1964,Z1964⟩,⟨Z2760,(R Z7657 u94 94),Z2760,Z2760⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3876,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1365,(R Z5338 u84 84),Z1365,Z1365⟩,⟨(R Z2097 u72 72),Z6822,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2876,Z7823,Z2876,Z2876⟩⟩,⟨⟨(R Z905 u26 26),Z4520,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1518,Z5667,Z1518,Z1518⟩,⟨(R u109 Z2323 109),Z7215,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u128 Z3097 128)⟩,⟨⟨Z1097,(R Z4934 u76 76),Z1097,Z1097⟩,⟨Z1742,Z5863,Z1742,Z1742⟩,⟨(R u113 Z2549 113),Z7506,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3496,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u70 Z1140 70),(R Z4963 u76 76),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1837,Z6154,Z1837,Z1837⟩,⟨(R u113 Z2617 113),Z7568,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3761,(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1219,(R Z5204 u84 84),Z1219,Z1219⟩,⟨Z2006,Z6690,Z2006,Z2006⟩,⟨Z2787,Z7707,Z2787,Z2787⟩⟩,⟨⟨Z589,(R Z4104 u76 76),Z589,Z589⟩,⟨Z1409,(R Z5388 u84 84),Z1409,Z1409⟩,⟨Z2203,(R Z6853 u94 94),Z2203,Z2203⟩,Z2958⟩,⟨⟨(R Z985 u84 84),Z4580,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1593,Z5750,Z1593,Z1593⟩,⟨(R u109 (R u78 Z2364 78) 109),Z7408,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,(R Z3182 u64 64)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3555,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1162,(R Z4998 u76 76),Z1162,Z1162⟩,⟨Z1874,Z6402,Z1874,Z1874⟩,⟨(R Z2676 u84 84),(R Z7599 u94 94),(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨Z346,Z3818,Z346,Z346⟩,⟨(R Z1276 u26 26),Z5270,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2052,Z6783,Z2052,Z2052⟩,⟨(R u127 Z2830 127),Z7763,(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨Z750,Z4240,Z750,Z750⟩,⟨(R Z1435 u26 26),Z5468,(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u107 Z2239 107),Z7069,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z2999⟩,⟨⟨Z1003,Z4654,Z1003,Z1003⟩,⟨(R u127 Z1613 127),Z5772,(R u127 Z1613 127),(R u127 Z1613 127)⟩,⟨(R u49 Z2505 49),Z7431,(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R u128 (R u127 Z3291 127) 128)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3616,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1185,(R Z5016 u76 76),Z1185,Z1185⟩,⟨Z1890,Z6470,Z1890,Z1890⟩,⟨(R u113 Z2725 113),(R Z7643 u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z406,Z3854,Z406,Z406⟩,⟨(R u90 Z1347 90),Z5305,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u8 Z2068 8),Z6803,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R Z2864 u64 64),(R Z7789 u94 94),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u16 Z796 16),Z4396,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1503,Z5548,Z1503,Z1503⟩,⟨(R u107 Z2273 107),(R Z7139 u94 94),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R Z3075 u64 64)⟩,⟨⟨Z1072,(R (R Z4921 u76 76) u84 84),Z1072,Z1072⟩,⟨(R u16 Z1642 16),Z5807,(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u113 Z2521 113),Z7475,(R u113 Z2521 113),(R u113 Z2521 113)⟩,(R u128 Z3310 128)⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3684,(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1201,(R Z5042 u76 76),Z1201,Z1201⟩,⟨(R Z1969 u6 6),Z6562,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2768,Z7663,Z2768,Z2768⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R Z4056 u76 76),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1383,(R Z5361 u84 84),Z1383,Z1383⟩,⟨(R Z2101 u72 72),Z6827,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨(R u128 Z2880 128),Z7838,(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨(R u90 Z927 90),Z4536,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1534,Z5682,Z1534,Z1534⟩,⟨(R u109 Z2327 109),Z7230,(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u45 Z3115 45)⟩,⟨⟨Z1104,(R (R Z4942 u76 76) u84 84),Z1104,Z1104⟩,⟨Z1768,Z5978,Z1768,Z1768⟩,⟨(R u113 Z2553 113),(R Z7522 u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3415,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1118 u6 6),(R (R Z4949 u76 76) u84 84),(R Z1118 u6 6),(R Z1118 u6 6)⟩,⟨Z1780,Z5991,Z1780,Z1780⟩,⟨(R u113 Z2558 113),Z7528,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3713,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u8 Z1207 8),(R Z5048 u76 76),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u70 Z1979 70),(R Z6590 u94 94),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2775,Z7669,Z2775,Z2775⟩⟩,⟨⟨(R u107 Z551 107),(R Z4078 u76 76),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1392,(R Z5373 u84 84),Z1392,Z1392⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6840,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2885⟩,⟨⟨Z957,Z4556,Z957,Z957⟩,⟨Z1572,Z5703,Z1572,Z1572⟩,⟨(R u45 Z2332 45),(R Z7257 u94 94),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u127 (R u109 Z3143 109) 127)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3506,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1151,(R Z4972 u76 76),Z1151,Z1151⟩,⟨Z1853,(R Z6314 u94 94),Z1853,Z1853⟩,⟨Z2647,Z7573,Z2647,Z2647⟩⟩,⟨⟨(R u8 Z303 8),Z3769,(R u8 Z303 8),(R u8 Z303 8)⟩,⟨Z1231,Z5224,Z1231,Z1231⟩,⟨Z2026,Z6742,Z2026,Z2026⟩,⟨Z2810,(R Z7735 u94 94),Z2810,Z2810⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4114 u76 76),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1418,(R Z5408 u84 84),Z1418,Z1418⟩,⟨(R u43 Z2222 43),Z6863,(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2975⟩,⟨⟨Z992,Z4600,Z992,Z992⟩,⟨(R u127 Z1602 127),Z5758,(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨Z2435,Z7418,Z2435,Z2435⟩,(R u128 Z3196 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3585,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1167,(R Z5004 u76 76),Z1167,Z1167⟩,⟨Z1879,Z6422,Z1879,Z1879⟩,⟨Z2681,Z7607,Z2681,Z2681⟩⟩,⟨⟨(R Z351 u72 72),Z3825,(R Z351 u72 72),(R Z351 u72 72)⟩,⟨(R u90 Z1284 90),Z5275,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2057,Z6788,Z2057,Z2057⟩,⟨Z2841,(R Z7772 u94 94),Z2841,Z2841⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R Z4280 u84 84),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u90 Z1452 90),Z5494,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u43 Z2245 43),Z7091,(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u107 Z3035 107)⟩,⟨⟨Z1008,Z4676,Z1008,Z1008⟩,⟨(R u127 Z1618 127),Z5779,(R u127 Z1618 127),(R u127 Z1618 127)⟩,⟨(R u113 Z2510 113),Z7448,(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R u128 (R u127 Z3296 127) 128)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3639,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1190,(R Z5024 u76 76),Z1190,Z1190⟩,⟨(R u109 Z1930 109),Z6494,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2749,Z7649,Z2749,Z2749⟩⟩,⟨⟨(R u65 Z449 65),Z3862,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R u90 Z1355 90) u94 94),(R Z5317 u84 84),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2080,Z6811,Z2080,Z2080⟩,⟨Z2869,Z7803,Z2869,Z2869⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4488,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1509,Z5653,Z1509,Z1509⟩,⟨(R u45 Z2309 45),Z7159,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u128 Z3085 128)⟩,⟨⟨Z1089,(R Z4927 u76 76),Z1089,Z1089⟩,⟨(R u128 Z1669 128),Z5828,(R u128 Z1669 128),(R u128 Z1669 128)⟩,⟨(R u49 Z2526 49),Z7489,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3322⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3437,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1125,(R Z4955 u76 76),Z1125,Z1125⟩,⟨(R u43 Z1789 43),Z6007,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2588 49),Z7540,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3733,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u8 Z1211 8),(R Z5194 u84 84),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u70 Z1985 70),Z6618,(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2780,Z7675,Z2780,Z2780⟩⟩,⟨⟨(R u107 Z558 107),(R Z4086 u76 76),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1397,(R Z5377 u84 84),Z1397,Z1397⟩,⟨Z2176,Z6844,Z2176,Z2176⟩,(R u49 Z2902 49)⟩,⟨⟨Z962,Z4563,Z962,Z962⟩,⟨Z1577,Z5714,Z1577,Z1577⟩,⟨(R u109 Z2356 109),Z7399,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u109 Z3151 109)⟩⟩,⟨⟨⟨Z35,Z3522,Z35,Z35⟩,⟨Z1155,(R Z4977 u76 76),Z1155,Z1155⟩,⟨Z1863,Z6350,Z1863,Z1863⟩,⟨Z2651,Z7583,Z2651,Z2651⟩⟩,⟨⟨Z320,Z3799,Z320,Z320⟩,⟨(R (R Z1250 u72 72) u84 84),Z5248,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R Z2044 u111 111),Z6754,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2819,Z7744,Z2819,Z2819⟩⟩,⟨⟨(R u109 Z663 109),Z4212,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1422,Z5444,Z1422,Z1422⟩,⟨(R u107 Z2228 107),Z6869,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u90 Z2985 90)⟩,⟨⟨Z996,Z4616,Z996,Z996⟩,⟨Z1606,Z5764,Z1606,Z1606⟩,⟨(R (R Z2483 u80 80) u111 111),Z7424,(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩,(R u128 (R u127 Z3239 127) 128)⟩⟩,⟨⟨⟨Z88,Z3601,Z88,Z88⟩,⟨Z1178,(R Z5008 u76 76),Z1178,Z1178⟩,⟨Z1883,Z6438,Z1883,Z1883⟩,⟨(R u113 Z2708 113),Z7614,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z3830,(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨Z1306,Z5282,Z1306,Z1306⟩,⟨Z2061,Z6794,Z2061,Z2061⟩,⟨Z2847,(R Z7778 u94 94),Z2847,Z2847⟩⟩,⟨⟨(R u16 Z783 16),(R Z4300 u84 84),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1468,Z5501,Z1468,Z1468⟩,⟨(R u43 Z2249 43),Z7110,(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u127 (R u107 Z3044 107) 127)⟩,⟨⟨Z1063,Z4696,Z1063,Z1063⟩,⟨Z1627,Z5784,Z1627,Z1627⟩,⟨(R u113 Z2514 113),(R Z7456 u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R u128 (R u127 Z3300 127) 128)⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3656,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1194,(R Z5030 u76 76),Z1194,Z1194⟩,⟨Z1949,Z6518,Z1949,Z1949⟩,⟨Z2756,(R Z7654 u94 94),Z2756,Z2756⟩⟩,⟨⟨(R Z483 u26 26),Z3873,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1360,(R Z5329 u84 84),Z1360,Z1360⟩,⟨Z2087,Z6819,Z2087,Z2087⟩,⟨Z2873,Z7809,Z2873,Z2873⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4514,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1515 u94 94),Z5664,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2316 109),Z7189,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3093⟩,⟨⟨Z1094,(R Z4931 u76 76),Z1094,Z1094⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5853,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2530 49),(R Z7503 u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3491,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u70 Z1133 70),(R Z4960 u76 76),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R u107 Z1827 107),Z6022,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2605 113),Z7553,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3758,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1216,(R Z5201 u84 84),Z1216,Z1216⟩,⟨(R u70 Z1989 70),Z6674,(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨Z2784,Z7683,Z2784,Z2784⟩⟩,⟨⟨(R u16 Z577 16),(R Z4096 u76 76),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1403,(R Z5382 u84 84),Z1403,Z1403⟩,⟨Z2196,(R Z6850 u94 94),Z2196,Z2196⟩,(R u113 Z2937 113)⟩,⟨⟨Z982,Z4572,Z982,Z982⟩,⟨Z1584,Z5743,Z1584,Z1584⟩,⟨(R u109 Z2361 109),Z7405,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3545,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1159,(R Z4995 u76 76),Z1159,Z1159⟩,⟨Z1869,Z6378,Z1869,Z1869⟩,⟨Z2668,Z7593,Z2668,Z2668⟩⟩,⟨⟨Z343,Z3813,Z343,Z343⟩,⟨Z1254,Z5263,Z1254,Z1254⟩,⟨Z2049,Z6779,Z2049,Z2049⟩,⟨Z2823,Z7759,Z2823,Z2823⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),Z4228,(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1432,Z5459,Z1432,Z1432⟩,⟨(R u107 Z2233 107),Z6874,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u90 Z2991 90)⟩,⟨⟨Z1000,Z4640,Z1000,Z1000⟩,⟨Z1610,Z5769,Z1610,Z1610⟩,⟨(R u49 Z2495 49),Z7428,(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R u128 (R u127 Z3246 127) 128)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3609,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1182,(R Z5013 u76 76),Z1182,Z1182⟩,⟨Z1887,(R Z6458 u94 94),Z1887,Z1887⟩,⟨(R u113 Z2718 113),Z7623,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u8 Z372 8),Z3845,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u90 Z1341 90),Z5298,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u8 Z2065 8),Z6800,(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2856,(R Z7784 u94 94),Z2856,Z2856⟩⟩,⟨⟨(R u16 Z787 16),Z4352,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1474,Z5544,Z1474,Z1474⟩,⟨(R u107 Z2269 107),(R Z7128 u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3067⟩,⟨⟨Z1068,Z4712,Z1068,Z1068⟩,⟨Z1636,Z5792,Z1636,Z1636⟩,⟨(R u113 Z2518 113),Z7468,(R u113 Z2518 113),(R u113 Z2518 113)⟩,(R u128 Z3305 128)⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3680,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1198,(R Z5034 u76 76),Z1198,Z1198⟩,⟨(R Z1965 u6 6),Z6546,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2762,(R Z7658 u94 94),Z2762,Z2762⟩⟩,⟨⟨(R u78 Z492 78),Z3877,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1368,(R Z5353 u84 84),Z1368,Z1368⟩,⟨(R Z2098 u72 72),Z6823,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨(R u128 Z2877 128),Z7833,(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨Z906,Z4524,Z906,Z906⟩,⟨Z1521,Z5668,Z1521,Z1521⟩,⟨(R u109 Z2324 109),Z7217,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3098⟩,⟨⟨Z1099,(R Z4935 u76 76),Z1099,Z1099⟩,⟨Z1754,Z5864,Z1754,Z1754⟩,⟨(R u113 Z2550 113),Z7507,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3498,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1143 u94 94),(R Z4964 u76 76),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1840,Z6182,Z1840,Z1840⟩,⟨Z2626,(R Z7569 u94 94),Z2626,Z2626⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z3762,(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨(R u8 Z1220 8),(R Z5205 u84 84),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2018,Z6694,Z2018,Z2018⟩,⟨Z2790,Z7708,Z2790,Z2790⟩⟩,⟨⟨(R u45 Z634 45),(R Z4106 u76 76),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1410,(R Z5392 u84 84),Z1410,Z1410⟩,⟨Z2204,Z6856,Z2204,Z2204⟩,(R Z2968 u26 26)⟩,⟨⟨(R Z986 u84 84),Z4582,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1597 u63 63),Z5754,(R Z1597 u63 63),(R Z1597 u63 63)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z7411,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,(R Z3184 u64 64)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3557,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1163,(R Z4999 u76 76),Z1163,Z1163⟩,⟨Z1875,Z6406,Z1875,Z1875⟩,⟨(R Z2677 u84 84),(R Z7600 u94 94),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R Z347 u72 72),Z3820,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R Z1278 u26 26),Z5271,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u8 Z2053 8),(R Z6784 u94 94),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R u127 Z2831 127),Z7764,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z764,Z4244,Z764,Z764⟩,⟨(R Z1436 u26 26),Z5469,(R Z1436 u26 26),(R Z1436 u26 26)⟩,⟨(R u107 Z2240 107),Z7072,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u43 Z3009 43)⟩,⟨⟨Z1004,Z4656,Z1004,Z1004⟩,⟨(R u127 Z1614 127),Z5774,(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R u113 Z2506 113),Z7432,(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R u128 (R u127 Z3292 127) 128)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3620,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1186,(R Z5017 u76 76),Z1186,Z1186⟩,⟨(R u45 Z1892 45),Z6474,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2726 113),Z7644,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3858,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1348 90),Z5307,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u8 Z2069 8),Z6804,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R Z2865 u64 64),(R Z7791 u94 94),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),Z4404,(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨Z1504,Z5549,Z1504,Z1504⟩,⟨(R u107 Z2274 107),(R Z7140 u94 94),(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R Z3077 u64 64)⟩,⟨⟨Z1076,(R Z4922 u76 76),Z1076,Z1076⟩,⟨(R Z1647 u64 64),Z5808,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨Z2522,Z7476,Z2522,Z2522⟩,(R u128 Z3316 128)⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3686,(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1203,(R Z5043 u76 76),Z1203,Z1203⟩,⟨Z1970,(R Z6574 u94 94),Z1970,Z1970⟩,⟨Z2769,Z7664,Z2769,Z2769⟩⟩,⟨⟨(R u90 Z505 90),(R (R Z4058 u76 76) u84 84),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1387,(R Z5363 u84 84),Z1387,Z1387⟩,⟨Z2102,Z6829,Z2102,Z2102⟩,⟨(R u128 Z2881 128),Z7843,(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨(R u90 Z929 90),Z4540,(R u90 Z929 90),(R u90 Z929 90)⟩,⟨(R (R Z1540 u14 14) u26 26),Z5691,(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R (R u109 Z2328 109) u111 111),Z7232,(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,(R u127 (R u109 Z3134 109) 127)⟩,⟨⟨Z1106,(R (R Z4943 u76 76) u84 84),Z1106,Z1106⟩,⟨Z1769,Z5982,Z1769,Z1769⟩,⟨(R u113 Z2554 113),Z7523,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3397⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29299 ok29299)
