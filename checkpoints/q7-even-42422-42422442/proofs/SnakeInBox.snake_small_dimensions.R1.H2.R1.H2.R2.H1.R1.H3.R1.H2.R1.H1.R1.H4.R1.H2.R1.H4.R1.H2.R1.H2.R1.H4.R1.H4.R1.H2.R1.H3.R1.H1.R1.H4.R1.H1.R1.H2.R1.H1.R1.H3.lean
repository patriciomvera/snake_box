import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s29948 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3375485) (lf 155655) (lf 155655)) (node (lf 1450033) (lf 1143997876691894296) (lf 1450033) (lf 1450033)) (node (lf 62128917192777) (lf 9371873840927309676616) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192107241) (lf 134154378182736) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10035389090457605750792) (lf 1080971124227833896) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 101717040758936) (lf 116558836432926) (lf 101717040758936) (lf 101717040758936)) (node (lf 8120901717) (lf 1004417078730031164) (lf 8120901717) (lf 8120901717)) (node (lf 2056315) (lf 7674638259462424887334) (lf 2056315) (lf 2056315))) (node (node (lf 12684845205) (lf 107215269625920) (lf 12684845205) (lf 12684845205)) (node (lf 17114325179) (lf 16107044908) (lf 17114325179) (lf 17114325179)) (node (lf 1876131) (lf 1153035862943596552) (lf 1876131) (lf 1876131)) (node (lf 3162383) (lf 8560226095687728234544) (lf 3162383) (lf 3162383))) (node (node (lf 57728185999369) (lf 12885426192) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535120453641) (lf 14228062292) (lf 44535120453641) (lf 44535120453641)) (node (lf 128108474212521) (lf 134151559610406) (lf 128108474212521) (lf 128108474212521)) (lf 3342661))) (node (node (node (lf 2617319431) (lf 13086588944) (lf 2617319431) (lf 2617319431)) (node (lf 1466419) (lf 8264961083723387158552) (lf 1466419) (lf 1466419)) (node (lf 696403) (lf 139646433460344) (lf 696403) (lf 696403)) (node (lf 9445818464107209818288) (lf 8560036937906308562980) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1243039678253408260) (lf 12885426211) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 105015911276715) (lf 7822347315643144585246) (lf 105015911276715) (lf 105015911276715)) (node (lf 761931) (lf 91268592222216) (lf 761931) (lf 761931)) (node (lf 14020088513050675347516) (lf 6936768498711723900970) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 303139) (lf 123158389522528) (lf 303139) (lf 303139)) (node (lf 1441187618913452080) (lf 1144027563506122796) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7852630117) (lf 134149948997646) (lf 7852630117) (lf 7852630117)) (node (lf 3473689) (lf 8781496956978144444472) (lf 3473689) (lf 3473689))) (node (node (lf 101716705222793) (lf 900822184887795728) (lf 101716705222793) (lf 101716705222793)) (node (lf 128107668906181) (lf 864791192335286326) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040943819) (lf 103365904662576) (lf 16040943819) (lf 16040943819)) (lf 3490133))) (node (node (node (lf 13745036271621) (lf 10939990040) (lf 13745036271621) (lf 13745036271621)) (node (lf 34638307680295) (lf 900803496679899160) (lf 34638307680295) (lf 34638307680295)) (node (lf 972894631594852500) (lf 13959323728) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 66528306045013) (lf 7231916400593078714404) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10671546503) (lf 16107724912) (lf 10671546503) (lf 10671546503)) (node (lf 68723570860077) (lf 116559507521576) (lf 68723570860077) (lf 68723570860077)) (node (lf 2056347) (lf 6789140484234552836104) (lf 2056347) (lf 2056347)) (node (lf 140204578889967) (lf 8707709972986590625834) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 15302172834) (lf 83571205406736) (lf 15302172834) (lf 15302172834)) (node (lf 1153027620096901296) (lf 105565599039546) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 9003074085041038983332) (lf 96766955749396) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3211559) (lf 8560226102284798001212) (lf 3211559) (lf 3211559))) (node (node (lf 128655344099490) (lf 113258019799056) (lf 128655344099490) (lf 128655344099490)) (node (lf 15772278987) (lf 7600959380553625829434) (lf 15772278987) (lf 15772278987)) (node (lf 69826572574823) (lf 17181327410) (lf 69826572574823) (lf 69826572574823)) (lf 3195235))) (node (node (node (lf 109962438312073) (lf 13087522846) (lf 109962438312073) (lf 109962438312073)) (node (lf 35737953558569) (lf 8855193846986918133790) (lf 35737953558569) (lf 35737953558569)) (node (lf 1777863) (lf 950373881590972452) (lf 1777863) (lf 1777863)) (node (lf 8523800679) (lf 1153024869706203172) (lf 8523800679) (lf 8523800679))) (node (node (lf 119309428007049) (lf 107214598504502) (lf 119309428007049) (lf 119309428007049)) (node (lf 69823216672799) (lf 9371846801737359360040) (lf 69823216672799) (lf 69823216672799)) (node (lf 1585320401457348696) (lf 7674638242969750470664) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 141303352131776) (lf 8707664940288851722288) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 31338833174565) (lf 1008898681950502928) (lf 31338833174565) (lf 31338833174565)) (node (lf 1026937276696404162) (lf 139650862661696) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 66528037642343) (lf 107763145932836) (lf 66528037642343) (lf 66528037642343)) (node (lf 3391803) (lf 8781713142954398154832) (lf 3391803) (lf 3391803))) (node (node (lf 11879637135) (lf 7822131139562495524888) (lf 11879637135) (lf 11879637135)) (node (lf 100949364644899552838074382) (lf 900825486644019264) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9372026984762366017742) (lf 17181409340) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3482023)))) (node (node (node (node (lf 1597575) (lf 3473789) (lf 1597575) (lf 1597575)) (node (lf 62126769446957) (lf 109961363914776) (lf 62126769446957) (lf 62126769446957)) (node (lf 101553901350691461298454544) (lf 1080973869785677896) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 141303419363505) (lf 134155988795496) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1204243) (lf 1597484) (lf 1204243) (lf 1204243)) (node (lf 34638710399027) (lf 10604216350) (lf 34638710399027) (lf 34638710399027)) (node (lf 6510288921) (lf 140750642372676) (lf 6510288921) (lf 6510288921)) (node (lf 8523833451) (lf 8707691956389057855526) (lf 8523833451) (lf 8523833451))) (node (node (lf 1302559) (lf 109964249989192) (lf 1302559) (lf 1302559)) (node (lf 140200551833759) (lf 837769590141796396) (lf 140200551833759) (lf 140200551833759)) (node (lf 1892515) (lf 1153055654153191432) (lf 1892515) (lf 1892515)) (node (lf 3375377) (lf 8707908134668730171440) (lf 3375377) (lf 3375377))) (node (node (lf 101716705222823) (lf 15033171984) (lf 101716705222823) (lf 101716705222823)) (node (lf 57729259970569) (lf 15033368672) (lf 57729259970569) (lf 57729259970569)) (node (lf 1049465172316979368) (lf 101166478721066) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3490121))) (node (node (node (lf 9597689991) (lf 107214866432016) (lf 9597689991) (lf 9597689991)) (node (lf 11289920815357025861650) (lf 7379535382582227583000) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1728707) (lf 14966489108) (lf 1728707) (lf 1728707)) (node (lf 7852679219) (lf 6789167521225479897124) (lf 7852679219) (lf 7852679219))) (node (node (lf 116558434312338) (lf 13423108168) (lf 116558434312338) (lf 116558434312338)) (node (lf 138001528610987) (lf 954849990474891294) (lf 138001528610987) (lf 138001528610987)) (node (lf 1007699) (lf 103363220307976) (lf 1007699) (lf 1007699)) (node (lf 2089087) (lf 8560081977201117233194) (lf 2089087) (lf 2089087))) (node (node (lf 1351843) (lf 131954482577520) (lf 1351843) (lf 1351843)) (node (lf 106115691389105) (lf 1144046255204073516) (lf 106115691389105) (lf 106115691389105)) (node (lf 7852564517) (lf 8781388847497343172622) (lf 7852564517) (lf 7852564517)) (node (lf 3408159) (lf 8560145035292481929272) (lf 3408159) (lf 3408159))) (node (node (lf 6789194545579406164104) (lf 102262903357456) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 128107668906121) (lf 900819989354315830) (lf 128107668906121) (lf 128107668906121)) (node (lf 9224444023324234301610) (lf 127555160834096) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3490135))) (node (node (node (lf 40134926082057) (lf 900827138058944536) (lf 40134926082057) (lf 40134926082057)) (node (lf 101717107957927) (lf 927825094444171288) (lf 101717107957927) (lf 101717107957927)) (node (lf 778329) (lf 15838576723) (lf 778329) (lf 778329)) (node (lf 13724936103172250566740) (lf 8781442902787499622436) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 31337759301641) (lf 1597560) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953559227) (lf 11275305000) (lf 12953559227) (lf 12953559227)) (node (lf 8389369941) (lf 8781388844198808289288) (lf 8389369941) (lf 8389369941)) (node (lf 9445881521099197104318) (lf 8707718980185845383210) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 10847144904496058220550) (lf 837756396002066448) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1614019) (lf 123157785346106) (lf 1614019) (lf 1614019)) (node (lf 7449927751) (lf 114359142055956) (lf 7449927751) (lf 7449927751)) (node (lf 3244331) (lf 1153035866433257532) (lf 3244331) (lf 3244331))) (node (node (lf 33538124898341) (lf 131949717749776) (lf 33538124898341) (lf 33538124898341)) (node (lf 1663173) (lf 927843786141843514) (lf 1663173) (lf 1663173)) (node (lf 13503584177088541573222) (lf 114361557975096) (lf 13503584177088541573222) (lf 13503584177088541573222)) (lf 3211625))) (node (node (node (lf 9961593089371192508422) (lf 954870333990141982) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 66524279136297) (lf 819741997224263710) (lf 66524279136297) (lf 66524279136297)) (node (lf 2023635) (lf 950362887279837232) (lf 2023635) (lf 2023635)) (node (lf 17114783975) (lf 8560172045895129923620) (lf 17114783975) (lf 17114783975))) (node (node (lf 972878684850667656) (lf 900827140340645946) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 106115691405471) (lf 9371873823335123632168) (lf 106115691405471) (lf 106115691405471)) (node (lf 1153045214564909264) (lf 6936804508817045258248) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3252619) (lf 7010609521500759752752) (lf 3252619) (lf 3252619))) (node (node (lf 57727649128487) (lf 1144006672784883728) (lf 57727649128487) (lf 57727649128487)) (node (lf 5302181895) (lf 131954818023496) (lf 5302181895) (lf 5302181895)) (node (lf 66527500509225) (lf 130852890460196) (lf 66527500509225) (lf 66527500509225)) (node (lf 3350935) (lf 9003074085033454960744) (lf 3350935) (lf 3350935))) (node (node (lf 11476983951) (lf 92369177608216) (lf 11476983951) (lf 11476983951)) (node (lf 8781650092566125297862) (lf 8265069192104676802624) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129856946225) (lf 129755123646526) (lf 62129856946225) (lf 62129856946225)) (lf 3277173)))) (node (node (node (node (lf 1409359877) (lf 3383707) (lf 1409359877) (lf 1409359877)) (node (lf 62125695639569) (lf 131951596797976) (lf 62125695639569) (lf 62125695639569)) (node (lf 123709085573321) (lf 1144024264971616328) (lf 123709085573321) (lf 123709085573321)) (node (lf 141303419347153) (lf 17181802604) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 12013723795) (lf 131954482479148) (lf 12013723795) (lf 12013723795)) (node (lf 67624059232307) (lf 837756400163045406) (lf 67624059232307) (lf 67624059232307)) (node (lf 15101272277) (lf 1099008065611399276) (lf 15101272277) (lf 15101272277)) (node (lf 17114816699) (lf 8707709970787567370278) (lf 17114816699) (lf 17114816699))) (node (node (lf 10551960982613777367054) (lf 1144024264971190307) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 35738356260921) (lf 927843783054671916) (lf 35738356260921) (lf 35738356260921)) (node (lf 1990851) (lf 96766553096206) (lf 1990851) (lf 1990851)) (node (lf 3522833) (lf 9003074054247129382960) (lf 3522833) (lf 3522833))) (node (node (lf 128105521160359) (lf 17046683664) (lf 128105521160359) (lf 128105521160359)) (node (lf 99135754527527676485877768) (lf 16107143280) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7315742795) (lf 114360618450986) (lf 7315742795) (lf 7315742795)) (lf 3457359))) (node (node (node (lf 11208351879) (lf 131954482479120) (lf 11208351879) (lf 11208351879)) (node (lf 1089973376620322978) (lf 7379562404179991855128) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 64327135043605) (lf 14966636582) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662515) (lf 8560054952304818077732) (lf 16443662515) (lf 16443662515))) (node (node (lf 2080563219) (lf 14227767331) (lf 2080563219) (lf 2080563219)) (node (lf 9224227824150620029098) (lf 1144001175227432990) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1007643) (lf 127552476479496) (lf 1007643) (lf 1007643)) (node (lf 14093884494345342271550) (lf 1153018273038991402) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1351717) (lf 139651063988348) (lf 1351717) (lf 1351717)) (node (lf 141300197728441) (lf 109963377180726) (lf 141300197728441) (lf 141300197728441)) (node (lf 15638241477) (lf 8781496933888400261134) (lf 15638241477) (lf 15638241477)) (node (lf 3522847) (lf 1153055657374416952) (lf 3522847) (lf 3522847))) (node (node (lf 8560118009301034123400) (lf 1080969471201902608) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8560262138234951729288) (lf 100063880609846) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 68727060930605) (lf 17181311024) (lf 68727060930605) (lf 68727060930605)) (lf 3375457))) (node (node (node (lf 79791760605869319544422404) (lf 107212585238552) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 101717107859607) (lf 1008889887468552216) (lf 101717107859607) (lf 101717107859607)) (node (lf 679959) (lf 16375513171) (lf 679959) (lf 679959)) (node (lf 134706416615636) (lf 7674674287159932289060) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 10330573028832560988180) (lf 1597564) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 35738356244511) (lf 8264961092519480180776) (lf 35738356244511) (lf 35738356244511)) (node (lf 778271) (lf 8707610875103090622472) (lf 778271) (lf 778271)) (node (lf 141304358904001) (lf 8560226092389193351210) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 11342766215) (lf 86869471903760) (lf 11342766215) (lf 11342766215)) (node (lf 11953868501719538221060) (lf 139650460008506) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16577798375) (lf 8560054943508725055508) (lf 16577798375) (lf 16577798375)) (node (lf 3162419) (lf 9003074060844199149628) (lf 3162419) (lf 3162419))) (node (node (lf 59926672416805) (lf 139646433460240) (lf 59926672416805) (lf 59926672416805)) (node (lf 1941713) (lf 1008908579166224442) (lf 1941713) (lf 1941713)) (node (lf 140203907735783) (lf 17181376568) (lf 140203907735783) (lf 140203907735783)) (lf 3162479))) (node (node (node (lf 13892837519) (lf 89620801880094) (lf 13892837519) (lf 13892837519)) (node (lf 66524816023577) (lf 1080950779504066590) (lf 66524816023577) (lf 66524816023577)) (node (lf 1826967) (lf 1004417077924724784) (lf 1826967) (lf 1826967)) (node (lf 66528440295481) (lf 1153035864822644772) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 2080595979) (lf 102265521143866) (lf 2080595979) (lf 2080595979)) (node (lf 140200686117047) (lf 1144006672785571880) (lf 140200686117047) (lf 140200686117047)) (node (lf 1153045214564909264) (lf 7231970428395444469768) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3326211) (lf 8707709976285125509168) (lf 3326211) (lf 3326211))) (node (node (lf 31339370061861) (lf 109955994976272) (lf 31339370061861) (lf 31339370061861)) (node (lf 13490512007) (lf 116562057658446) (lf 13490512007) (lf 13490512007)) (node (lf 108807751456828358694338600) (lf 96768163708966) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3473729) (lf 1153055660595642472) (lf 3473729) (lf 3473729))) (node (node (lf 16040419471) (lf 8855193843688383250456) (lf 16040419471) (lf 16040419471)) (node (lf 8781650092016033906830) (lf 954868682440998976) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129722695761) (lf 114362363281476) (lf 62129722695761) (lf 62129722695761)) (lf 3408249)))) (node (node (node (node (lf 4630683653) (lf 3506559) (lf 4630683653) (lf 4630683653)) (node (lf 16174686377) (lf 6863008534118911098904) (lf 16174686377) (lf 16174686377)) (node (lf 16174948553) (lf 1144027563506466894) (lf 16174948553) (lf 16174948553)) (node (lf 132506789224625) (lf 6494001601647080685604) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 46730922074117) (lf 12215148598) (lf 46730922074117) (lf 46730922074117)) (node (lf 138001528627387) (lf 7822320294045380313118) (lf 138001528627387) (lf 138001528627387)) (node (lf 15101272217) (lf 6936615357632695353352) (lf 15101272217) (lf 15101272217)) (node (lf 68727732084797) (lf 8707908129171172032550) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 999903581552459926) (lf 116561319755860) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 11806208975238779568176) (lf 1080973869248479276) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7315726437) (lf 114358739402766) (lf 7315726437) (lf 7315726437)) (node (lf 3326229) (lf 7231970454783723536440) (lf 3326229) (lf 3326229))) (node (node (lf 128104984289445) (lf 100063611633680) (lf 128104984289445) (lf 128104984289445)) (node (lf 128107132035271) (lf 17046683772) (lf 128107132035271) (lf 128107132035271)) (node (lf 16846266603) (lf 134151828045866) (lf 16846266603) (lf 16846266603)) (lf 3375445))) (node (node (node (lf 7305658333200028598407) (lf 878288798956634136) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1499191) (lf 9371810764144247308312) (lf 1499191) (lf 1499191)) (node (lf 102762974708232082422267924) (lf 14966718512) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 68727597867123) (lf 6567833613938326896676) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10268893319) (lf 15033172003) (lf 10268893319) (lf 10268893319)) (node (lf 9224227823600260169882) (lf 100066832859176) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2056403) (lf 17180983304) (lf 2056403) (lf 2056403)) (node (lf 141304358985919) (lf 8707691958588081111082) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 11275640994) (lf 864774695634010128) (lf 11275640994) (lf 11275640994)) (node (lf 9445602264933595545776) (lf 131953610063926) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15906676901) (lf 1153055654555844622) (lf 15906676901) (lf 15906676901)) (node (lf 3260709) (lf 7674728343549600366652) (lf 3260709) (lf 3260709))) (node (node (lf 10994736881380184383522) (lf 927851479636181008) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 7181295691) (lf 7822284280641524072506) (lf 7181295691) (lf 7181295691)) (node (lf 16175177957) (lf 114361155321906) (lf 16175177957) (lf 16175177957)) (lf 3490145))) (node (node (node (lf 110512261243017) (lf 107212987269150) (lf 110512261243017) (lf 110512261243017)) (node (lf 9076653869361651925142) (lf 1143997876692516888) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 974871) (lf 2097363) (lf 974871) (lf 974871)) (node (lf 8121147507) (lf 7674692301558441803812) (lf 8121147507) (lf 8121147507))) (node (node (lf 84122774184073) (lf 878304194132918326) (lf 84122774184073) (lf 84122774184073)) (node (lf 69823350956063) (lf 8265042157312772997160) (lf 69823350956063) (lf 69823350956063)) (node (lf 1826975) (lf 6789194527430081380360) (lf 1826975) (lf 1826975)) (node (lf 141304291786944) (lf 8781695107665167712298) (lf 141304291786944) (lf 141304291786944))) (node (node (lf 127005875298439) (lf 864783491727163408) (lf 127005875298439) (lf 127005875298439)) (node (lf 14295834821) (lf 123158187999296) (lf 14295834821) (lf 14295834821)) (node (lf 16040911047) (lf 97867541135396) (lf 16040911047) (lf 16040911047)) (node (lf 3359031) (lf 1153055657777070142) (lf 3359031) (lf 3359031))) (node (node (lf 12819243179) (lf 6862900447727854010392) (lf 12819243179) (lf 12819243179)) (node (lf 100949364644900102929465414) (lf 1144016568390221882) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175194319) (lf 127555966140476) (lf 16175194319) (lf 16175194319)) (lf 3375473))) (node (node (node (lf 44533509398543) (lf 878301994170105896) (lf 44533509398543) (lf 44533509398543)) (node (lf 101717107875993) (lf 102265185058846) (lf 101717107875993) (lf 101717107875993)) (node (lf 9076798002143725928598) (lf 1071972721602969648) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 13872496543863466033208) (lf 1153051257985663012) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1532059) (lf 954870336271843392) (lf 1532059) (lf 1532059)) (node (lf 12819325111) (lf 13422362668) (lf 12819325111) (lf 12819325111)) (node (lf 1892581) (lf 8781496930589865377800) (lf 1892581) (lf 1892581)) (node (lf 3547567) (lf 8707718983484380266544) (lf 3547567) (lf 3547567))) (node (node (lf 57728185999397) (lf 8053424144) (lf 57728185999397) (lf 57728185999397)) (node (lf 1646665) (lf 13825441870) (lf 1646665) (lf 1646665)) (node (lf 132506789404841) (lf 107763280150566) (lf 132506789404841) (lf 132506789404841)) (lf 3178821)) (node (node (lf 1071953479747289230) (lf 900803493190008856) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 44535523123217) (lf 1144019866925105216) (lf 44535523123217) (lf 44535523123217)) (node (lf 13577312605488510992464) (lf 17181474884) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3506553))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3391869) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 35737416605737) (lf 100065759117336) (lf 35737416605737) (lf 35737416605737)) (node (lf 53331750363153) (lf 8265096218100487585864) (lf 53331750363153) (lf 53331750363153)) (node (lf 141303419363565) (lf 17181573200) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1225023082331250702) (lf 107213659013160) (lf 1225023082331250702) (lf 1225023082331250702)) (node (lf 864792845495894168) (lf 123155906297886) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 5973385241) (lf 1062965523153518652) (lf 5973385241) (lf 5973385241)) (node (lf 8523849851) (lf 8560081975002093977638) (lf 8523849851) (lf 8523849851))) (node (node (lf 1548443) (lf 954873085252239432) (lf 1548443) (lf 1548443)) (node (lf 140200551866527) (lf 983084) (lf 140200551866527) (lf 140200551866527)) (node (lf 1925351) (lf 8707908112678497615880) (lf 1925351) (lf 1925351)) (node (lf 3211535) (lf 8707800048277673082928) (lf 3211535) (lf 3211535))) (node (node (lf 97318121824421) (lf 13422362640) (lf 97318121824421) (lf 97318121824421)) (node (lf 57729259986953) (lf 14228095060) (lf 57729259986953) (lf 57729259986953)) (node (lf 132506789159081) (lf 17181229094) (lf 132506789159081) (lf 132506789159081)) (lf 3293511))) (node (node (node (lf 4764803079) (lf 1335312) (lf 4764803079) (lf 4764803079)) (node (lf 11289668611578869858322) (lf 819738703118647320) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 942163) (lf 14161084424) (lf 942163) (lf 942163)) (node (lf 9445818464106941382832) (lf 8781397866791225835556) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10268876947) (lf 12886237248) (lf 10268876947) (lf 10268876947)) (node (lf 105015911276699) (lf 927828392710619166) (lf 105015911276699) (lf 105015911276699)) (node (lf 1007709) (lf 93467615510536) (lf 1007709) (lf 1007709)) (node (lf 14020088513050675216444) (lf 7010555475006696325162) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 319523) (lf 123158389555296) (lf 319523) (lf 319523)) (node (lf 106115691421881) (lf 116556286296108) (lf 106115691421881) (lf 106115691421881)) (node (lf 7315693637) (lf 17181032462) (lf 7315693637) (lf 7315693637)) (node (lf 3490073) (lf 9002857885863061717048) (lf 3490073) (lf 3490073))) (node (node (lf 128105521225897) (lf 927843783054671888) (lf 128105521225897) (lf 128105521225897)) (node (lf 128106595131529) (lf 9371810780636921724982) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943787) (lf 104465416306736) (lf 16040943787) (lf 16040943787)) (lf 3539285))) (node (node (node (lf 22541666230281) (lf 13087473688) (lf 22541666230281) (lf 22541666230281)) (node (lf 93696104730989123407855638) (lf 9371846792941266337816) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098997070630109332) (lf 14161674320) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 13724936103172250681444) (lf 7674638258362913259556) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 12282224791) (lf 983075) (lf 12282224791) (lf 12282224791)) (node (lf 68723839311917) (lf 123156577386536) (lf 68723839311917) (lf 68723839311917)) (node (lf 1126021966727823514) (lf 6936714436824497684488) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 140204578889919) (lf 8781496949281563050026) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 1368103) (lf 756691601501437968) (lf 1368103) (lf 1368103)) (node (lf 1597507) (lf 109963645616186) (lf 1597507) (lf 1597507)) (node (lf 7449944167) (lf 97866467393556) (lf 7449944167) (lf 7449944167)) (node (lf 3227943) (lf 8707800054874742849596) (lf 3227943) (lf 3227943))) (node (node (lf 26941055131685) (lf 123153624596496) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027415749) (lf 900822188109135930) (lf 14027415749) (lf 14027415749)) (node (lf 69826572574799) (lf 103366441533496) (lf 69826572574799) (lf 69826572574799)) (lf 3309923))) (node (node (node (lf 2885804043) (lf 819744752982736926) (lf 2885804043) (lf 2885804043)) (node (lf 35737953558553) (lf 756691606870229022) (lf 35737953558553) (lf 35737953558553)) (node (lf 2023641) (lf 1004417077119418404) (lf 2023641) (lf 2023641)) (node (lf 8523800631) (lf 8707718976887310499876) (lf 8523800631) (lf 8523800631))) (node (node (lf 828746454143238280) (lf 107214598537270) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 11732417495893935570974) (lf 8265069178910537269288) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 1585320401457348688) (lf 8560081958509419560968) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3162371) (lf 6936804530807277813808) (lf 3162371) (lf 3162371))) (node (node (lf 22542605918217) (lf 1080956277062172688) (lf 22542605918217) (lf 22542605918217)) (node (lf 1630279) (lf 113263120072776) (lf 1630279) (lf 1630279)) (node (lf 66528037642313) (lf 114360215797796) (lf 66528037642313) (lf 66528037642313)) (node (lf 3195197) (lf 1153051260938453072) (lf 3195197) (lf 3195197))) (node (node (lf 16040468647) (lf 711652312061558808) (lf 16040468647) (lf 16040468647)) (node (lf 114912858300559) (lf 900825486912454720) (lf 114912858300559) (lf 114912858300559)) (node (lf 1974385) (lf 107764890763326) (lf 1974385) (lf 1974385)) (lf 3506545)))) (node (node (node (node (lf 1335443) (lf 3506557) (lf 1335443) (lf 1335443)) (node (lf 62125695672337) (lf 113259898847256) (lf 62125695672337) (lf 62125695672337)) (node (lf 14027448521) (lf 1080973870054113352) (lf 14027448521) (lf 14027448521)) (node (lf 132507191877809) (lf 17181769832) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3422724115) (lf 107214597963820) (lf 3422724115) (lf 3422724115)) (node (lf 34638710399019) (lf 139648580960286) (lf 34638710399019) (lf 34638710399019)) (node (lf 8120901705) (lf 1062977069569114216) (lf 8120901705) (lf 8120901705)) (node (lf 8523833403) (lf 7231970444888118886438) (lf 8523833403) (lf 8523833403))) (node (node (lf 10551960965571011592206) (lf 109959484866595) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 17114325151) (lf 927841584031383596) (lf 17114325151) (lf 17114325151)) (node (lf 1990891) (lf 81373390077966) (lf 1990891) (lf 1990891)) (node (lf 3440913) (lf 8781695110963702595632) (lf 3440913) (lf 3440913))) (node (node (lf 97318121824393) (lf 16107044880) (lf 97318121824393) (lf 97318121824393)) (node (lf 57729796874249) (lf 15033401440) (lf 57729796874249) (lf 57729796874249)) (node (lf 1080992019110232232) (lf 103365502009386) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3539273))) (node (node (node (lf 10134560903) (lf 107215269134352) (lf 10134560903) (lf 10134560903)) (node (lf 102816619585683) (lf 837753101628162072) (lf 102816619585683) (lf 102816619585683)) (node (lf 1990867) (lf 14161313828) (lf 1990867) (lf 1990867)) (node (lf 111830139851395719213236274) (lf 6936741473815424745508) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1237015) (lf 13423370312) (lf 1237015) (lf 1237015)) (node (lf 102816351084699) (lf 9371900839435329765406) (lf 102816351084699) (lf 102816351084699)) (node (lf 679963) (lf 104462731952136) (lf 679963) (lf 679963)) (node (lf 14093884496544902529118) (lf 8707655929791062081578) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1368227) (lf 1144046259834699888) (lf 1368227) (lf 1368227)) (node (lf 141300197744825) (lf 139646433427500) (lf 141300197744825) (lf 141300197744825)) (node (lf 6778560549) (lf 8560036925811680657422) (lf 6778560549) (lf 6778560549)) (node (lf 3440927) (lf 9002866893062316474424) (lf 3440927) (lf 3440927))) (node (node (lf 8560118009301034123428) (lf 1144016568389681168) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8560262142083443769540) (lf 927841586850152502) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1941613) (lf 129754184122416) (lf 1941613) (lf 1941613)) (lf 3359067))) (node (node (node (lf 79790579942186610048679940) (lf 954870333587488792) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 101717107957911) (lf 9371873814539030609944) (lf 101717107957911) (lf 101717107957911)) (node (lf 729159) (lf 15839420524) (lf 729159) (lf 729159)) (node (lf 134706416615636) (lf 1153018272636338212) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 31337759285257) (lf 1015843) (lf 31337759285257) (lf 31337759285257)) (node (lf 12886450362) (lf 139649252048936) (lf 12886450362) (lf 12886450362)) (node (lf 794719) (lf 6494001586253917896712) (lf 794719) (lf 794719)) (node (lf 9445881518900173848766) (lf 1153025969620500522) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 88859811120682653817520134) (lf 864777994168942608) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1630403) (lf 131953878499386) (lf 1630403) (lf 1630403)) (node (lf 7449927719) (lf 127553281785876) (lf 7449927719) (lf 7449927719)) (node (lf 3309867) (lf 8707908141265799938108) (lf 3309867) (lf 3309867))) (node (node (lf 59926403964965) (lf 1144046255204073488) (lf 59926403964965) (lf 59926403964965)) (node (lf 1941707) (lf 8855392020763685584954) (lf 1941707) (lf 1941707)) (node (lf 13503521126143666995278) (lf 127555697705016) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 3309929))) (node (node (node (lf 9961593097067841052678) (lf 1008913529518686238) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 66524279136281) (lf 837756396002181150) (lf 66524279136281) (lf 66524279136281)) (node (lf 1728663) (lf 950363986791481392) (lf 1728663) (lf 1728663)) (node (lf 17114783927) (lf 8560226089090658467876) (lf 17114783927) (lf 17114783927))) (node (node (lf 972878684850651272) (lf 1080971125435793466) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 140200686117051) (lf 1080956277868068904) (lf 140200686117051) (lf 140200686117051)) (node (lf 123709958062288) (lf 8560117987306438590472) (lf 123709958062288) (lf 123709958062288)) (node (lf 3260675) (lf 7231970450385677025328) (lf 3260675) (lf 3260675))) (node (node (lf 31338833174537) (lf 360464) (lf 31338833174537) (lf 31338833174537)) (node (lf 98531217785703672605851654) (lf 13422755912) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108807751488355205487820872) (lf 134151425392676) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3375425) (lf 1153051262549065832) (lf 3375425) (lf 3375425))) (node (node (lf 16040419495) (lf 7084306412609045069848) (lf 16040419495) (lf 16040419495)) (node (lf 8191291231262545068174) (lf 8855365002464456196160) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129856913489) (lf 130854635290686) (lf 62129856913489) (lf 62129856913489)) (lf 3309941)))) (node (node (node (node (lf 2483101701) (lf 3408255) (lf 2483101701) (lf 2483101701)) (node (lf 62126769446929) (lf 10201530392) (lf 62126769446929) (lf 62126769446929)) (node (lf 132505178595529) (lf 954876378753957966) (lf 132505178595529) (lf 132505178595529)) (node (lf 141303419347121) (lf 134156391448686) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 7748434236364146507923) (lf 13087211564) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638576115755) (lf 837756400431480862) (lf 34638576115755) (lf 34638576115755)) (node (lf 14564368585) (lf 140753327775852) (lf 14564368585) (lf 14564368585)) (node (lf 16846315707) (lf 8781496947082539794470) (lf 16846315707) (lf 16846315707))) (node (node (lf 86441664369572064459407374) (lf 1144024269602144328) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 35738356260913) (lf 1080966172666970156) (lf 35738356260913) (lf 35738356260913)) (node (lf 1990819) (lf 97866064740366) (lf 1990819) (lf 1990819)) (node (lf 3178773) (lf 1153051258790969392) (lf 3178773) (lf 3178773))) (node (node (lf 128104447402121) (lf 864791188308672528) (lf 128104447402121) (lf 128104447402121)) (node (lf 99135754527527676485861384) (lf 139654083887216) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7315742763) (lf 127554758180906) (lf 7315742763) (lf 7315742763)) (lf 3490127))) (node (node (node (lf 13355835527) (lf 13087211536) (lf 13355835527) (lf 13355835527)) (node (lf 1089971177395601554) (lf 7822284261949826400280) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 102762974726248130400632900) (lf 14161362986) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16846315699) (lf 8707628904894762926116) (lf 16846315699) (lf 16846315699))) (node (node (lf 3691241495) (lf 14228414548) (lf 3691241495) (lf 3691241495)) (node (lf 9224227824150620029082) (lf 11274649640) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 104576584825608356753915930) (lf 129751499767816) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 115457101795695841518534718) (lf 8707664936990316838954) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 88255274378863047984037892) (lf 711652306021711888) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 141300197728433) (lf 113261912113206) (lf 141300197728433) (lf 141300197728433)) (node (lf 15638241445) (lf 9002947934765865107470) (lf 15638241445) (lf 15638241445)) (node (lf 3178789) (lf 8781505966376422457404) (lf 3178789) (lf 3178789))) (node (node (lf 8560118009301034107016) (lf 105561169854480) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8560262142083443769480) (lf 1144014369366966326) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 68726792429613) (lf 101167015591986) (lf 68726792429613) (lf 68726792429613)) (lf 3408225))) (node (node (node (lf 92919001325703) (lf 107212585271320) (lf 92919001325703) (lf 92919001325703)) (node (lf 135802102669479) (lf 1080947481506611224) (lf 135802102669479) (lf 135802102669479)) (node (lf 778263) (lf 16376291444) (lf 778263) (lf 778263)) (node (lf 134706416615636) (lf 8560118002699601379364) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 84628054252196339615170568) (lf 17046683683) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 69823350956091) (lf 7379562412976084877352) (lf 69823350956091) (lf 69823350956091)) (node (lf 1843423) (lf 8781397851398063046664) (lf 1843423) (lf 1843423)) (node (lf 141304358772929) (lf 8707800044979138199594) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 15503532199) (lf 86869740339216) (lf 15503532199) (lf 15503532199)) (node (lf 11953940559313576148996) (lf 109964048269376) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638257863) (lf 91270471270436) (lf 15638257863) (lf 15638257863)) (node (lf 3195187) (lf 1153051259596275772) (lf 3195187) (lf 3195187))) (node (node (lf 59927477755949) (lf 6198817661073102192664) (lf 59927477755949) (lf 59927477755949)) (node (lf 1941701) (lf 1080966173204283450) (lf 1941701) (lf 1941701)) (node (lf 132507192058063) (lf 104466221613116) (lf 132507192058063) (lf 132507192058063)) (lf 3211631))) (node (node (node (lf 113260302033030) (lf 107212987924510) (lf 113260302033030) (lf 113260302033030)) (node (lf 66524279021593) (lf 86869472018462) (lf 66524279021593) (lf 66524279021593)) (node (lf 2023623) (lf 1044951123838697520) (lf 2023623) (lf 2023623)) (node (lf 66528306077753) (lf 8707908128071660404772) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3959676955) (lf 107214866972730) (lf 3959676955) (lf 3959676955)) (node (lf 12953575583) (lf 12214255660) (lf 12953575583) (lf 12953575583)) (node (lf 843877) (lf 7674692286165279014920) (lf 843877) (lf 843877)) (node (lf 3350935) (lf 8781496952580097933360) (lf 3350935) (lf 3350935))) (node (node (lf 26940786647049) (lf 113254932512784) (lf 26940786647049) (lf 26940786647049)) (node (lf 15503843527) (lf 123159127523406) (lf 15503843527) (lf 15503843527)) (node (lf 108807751488355205487591464) (lf 97867675353126) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3506497) (lf 1153052362329145452) (lf 3506497) (lf 3506497))) (node (node (lf 16040386703) (lf 10200907800) (lf 16040386703) (lf 16040386703)) (node (lf 1712209) (lf 9371900858127027437632) (lf 1712209) (lf 1712209)) (node (lf 62129722695729) (lf 127556503011396) (lf 62129722695729) (lf 62129722695729)) (lf 3424633)))) (node (node (node (node (lf 4630814725) (lf 3539327) (lf 4630814725) (lf 4630814725)) (node (lf 16174817457) (lf 7084369463003828371480) (lf 16174817457) (lf 16174817457)) (node (lf 16175079633) (lf 1144027563506499662) (lf 16175079633) (lf 16175079633)) (node (lf 141303419117745) (lf 6789149506826970382372) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1243006692703223812) (lf 13087719478) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 103916399648939) (lf 8855337962174994251806) (lf 103916399648939) (lf 103916399648939)) (node (lf 14564270233) (lf 81372987424776) (lf 14564270233) (lf 14564270233)) (node (lf 68727329366109) (lf 8781695105466144456742) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 999903581552459918) (lf 116561319788628) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1441187619047702584) (lf 109959216431148) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852597349) (lf 127552879132686) (lf 7852597349) (lf 7852597349)) (node (lf 3375385) (lf 7674692312553558081592) (lf 3375385) (lf 3375385))) (node (node (lf 101716168319113) (lf 100063880069136) (lf 101716168319113) (lf 101716168319113)) (node (lf 128106595147913) (lf 7379535399074901999670) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726091) (lf 17181261866) (lf 15906726091) (lf 15906726091)) (lf 3391829))) (node (node (node (lf 1122313) (lf 878294296514854936) (lf 1122313) (lf 1122313)) (node (lf 34638441930803) (lf 7600959361861928157208) (lf 34638441930803) (lf 34638441930803)) (node (lf 134704738771141) (lf 14966816828) (lf 134704738771141) (lf 134704738771141)) (node (lf 66528306159701) (lf 6789194542823244169252) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 12282175639) (lf 15033720928) (lf 12282175639) (lf 12282175639)) (node (lf 1548349) (lf 102265856147496) (lf 1548349) (lf 1548349)) (node (lf 1728667) (lf 6125057697579801018376) (lf 1728667) (lf 1728667)) (node (lf 141304358953199) (lf 7231970447087142141994) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 125355601207458) (lf 900803493189845008) (lf 125355601207458) (lf 125355601207458)) (node (lf 1153027620231151800) (lf 12214796342) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443547845) (lf 90169885884436) (lf 16443547845) (lf 16443547845)) (node (lf 3309861) (lf 8560172059089269456956) (lf 3309861) (lf 3309861))) (node (node (lf 10994736873683535806474) (lf 109959216431120) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 5302214667) (lf 864793391090106426) (lf 5302214667) (lf 5302214667)) (node (lf 131957302051044) (lf 127555295051826) (lf 131957302051044) (lf 131957302051044)) (lf 3514795))) (node (node (node (lf 92369178402950) (lf 10603487262) (lf 92369178402950) (lf 92369178402950)) (node (lf 9076653869361651826838) (lf 1143997876692549656) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511432038938879508502) (lf 2097375) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8523817079) (lf 8560136017098110894116) (lf 8523817079) (lf 8523817079))) (node (node (lf 101715094462613) (lf 900819985864507427) (lf 101715094462613) (lf 101715094462613)) (node (lf 34638576148511) (lf 8855337967672552390696) (lf 34638576148511) (lf 34638576148511)) (node (lf 1843297) (lf 6936768480020026228744) (lf 1843297) (lf 1843297)) (node (lf 141304291655872) (lf 9003056036550084984874) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 8486322021408760414342) (lf 900812289282998288) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15369576645) (lf 131954281152576) (lf 15369576645) (lf 15369576645)) (node (lf 16577781927) (lf 101166076067876) (lf 16577781927) (lf 16577781927)) (node (lf 3424567) (lf 8707908152260916215888) (lf 3424567) (lf 3424567))) (node (node (lf 11879669903) (lf 7084261376612771282968) (lf 11879669903) (lf 11879669903)) (node (lf 100948774286038799349235726) (lf 7600959383852160712768) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 17114718443) (lf 129754989428796) (lf 17114718443) (lf 17114718443)) (lf 3408241))) (node (node (node (lf 44533509398537) (lf 900827139132686376) (lf 44533509398537) (lf 44533509398537)) (node (lf 106115288604825) (lf 105563719991326) (lf 106115288604825) (lf 106115288604825)) (node (lf 1777753) (lf 140751649767472) (lf 1777753) (lf 1777753)) (node (lf 113643491687329514818043960) (lf 1153052357497307172) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 12550660251) (lf 1008913531800387648) (lf 12550660251) (lf 12550660251)) (node (lf 105015911309471) (lf 13825065004) (lf 105015911309471) (lf 105015911309471)) (node (lf 1925349) (lf 9002857859474782650376) (lf 1925349) (lf 1925349)) (node (lf 3211529) (lf 1153025970023153712) (lf 3211529) (lf 3211529))) (node (node (lf 57727112224777) (lf 139646432804880) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259987013) (lf 139651802185806) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108608430249) (lf 114360350015526) (lf 128108608430249) (lf 128108608430249)) (lf 3195205)) (node (node (lf 1071961176731369614) (lf 927825091356885016) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 62128917192783) (lf 7822347338732888768584) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577312605488510795824) (lf 127557308317776) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3539321))))) (node (node (node (node (node (lf 1204359) (lf 3416479) (lf 1204359) (lf 1204359)) (node (lf 26941055115281) (lf 102264782405656) (lf 26941055115281) (lf 26941055115281)) (node (lf 62127843385361) (lf 954873080487510088) (lf 62127843385361) (lf 62127843385361)) (node (lf 141303419363561) (lf 129757942218856) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10035389090457605750792) (lf 1144021519011135528) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 105565532782744) (lf 131951999451166) (lf 105565532782744) (lf 105565532782744)) (node (lf 6510288969) (lf 140751649865788) (lf 6510288969) (lf 6510288969)) (node (lf 8389615723) (lf 6936804525309719674918) (lf 8389615723) (lf 8389615723))) (node (node (lf 1548437) (lf 1008916280780783688) (lf 1548437) (lf 1548437)) (node (lf 12819292319) (lf 1015852) (lf 12819292319) (lf 12819292319)) (node (lf 1990887) (lf 8781695088973470040072) (lf 1990887) (lf 1990887)) (node (lf 3293455) (lf 8781587024572645507120) (lf 3293455) (lf 3293455))) (node (node (lf 101716168335525) (lf 13825064976) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729796874309) (lf 139652204838996) (lf 57729796874309) (lf 57729796874309)) (node (lf 1080992019110461640) (lf 96768432144426) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3424585))) (node (node (node (lf 2617368583) (lf 1597456) (lf 2617368583) (lf 2617368583)) (node (lf 11289920815357227327522) (lf 9371765728147973521432) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 679955) (lf 14966439950) (lf 679955) (lf 679955)) (node (lf 9445818463007429755056) (lf 6494019616045590200356) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 14295408787) (lf 12885450816) (lf 14295408787) (lf 14295408787)) (node (lf 138001528610995) (lf 9371873817837565493278) (lf 138001528610995) (lf 138001528610995)) (node (lf 761883) (lf 96766150443016) (lf 761883) (lf 761883)) (node (lf 14020088513050138345532) (lf 7231916403891613597738) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 352291) (lf 1144037463741677664) (lf 352291) (lf 352291)) (node (lf 106115691421873) (lf 1144030862041055276) (lf 106115691421873) (lf 106115691421873)) (node (lf 7315693605) (lf 6789140487533087719438) (lf 7315693605) (lf 7315693605)) (node (lf 3522841) (lf 1153024871048380472) (lf 3522841) (lf 3522841))) (node (node (lf 128104984289417) (lf 1080966172666970128) (lf 128104984289417) (lf 128104984289417)) (node (lf 128107668971721) (lf 7822320307239519846454) (lf 128107668971721) (lf 128107668971721)) (node (lf 16846250155) (lf 107763951239216) (lf 16846250155) (lf 16846250155)) (lf 3359063))) (node (node (node (lf 40133852274697) (lf 878301993096364056) (lf 40133852274697) (lf 40133852274697)) (node (lf 93696104703966975552176150) (lf 7822347312344609701912) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9002984002601856041108) (lf 14966980688) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 13724918087124272316500) (lf 8560081973902582349860) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 12282159239) (lf 1335416) (lf 12282159239) (lf 12282159239)) (node (lf 1423205656265465914) (lf 131952670539816) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 6510321749) (lf 8560027915313891016712) (lf 6510321749) (lf 6510321749)) (node (lf 9445881521099734106334) (lf 9002857878166480322602) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10846928731713944436742) (lf 10603446288) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 565315) (lf 113262180548666) (lf 565315) (lf 565315)) (node (lf 7047274567) (lf 104463537258516) (lf 7047274567) (lf 7047274567)) (node (lf 3326247) (lf 8781587031169715273788) (lf 3326247) (lf 3326247))) (node (node (lf 33538393350187) (lf 1144037459110920208) (lf 33538393350187) (lf 33538393350187)) (node (lf 15906513099) (lf 900822188377571386) (lf 15906513099) (lf 15906513099)) (node (lf 69826438324303) (lf 104465953177656) (lf 69826438324303) (lf 69826438324303)) (lf 3342691))) (node (node (node (lf 1171471) (lf 878301993499017246) (lf 1171471) (lf 1171471)) (node (lf 66524816023607) (lf 9371702681051725103134) (lf 66524816023607) (lf 66524816023607)) (node (lf 1777815) (lf 1062965521542905892) (lf 1777815) (lf 1777815)) (node (lf 17114783987) (lf 1153025969217847332) (lf 17114783987) (lf 17114783987))) (node (node (lf 972861642219094152) (lf 1144021519950659638) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 106115691405495) (lf 927833890268758056) (lf 106115691405495) (lf 106115691405495)) (node (lf 1585320401457315920) (lf 8707655911099364409352) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3187075) (lf 8560118009296671146032) (lf 3187075) (lf 3187075))) (node (node (lf 57727112241189) (lf 92367030124560) (lf 57727112241189) (lf 57727112241189)) (node (lf 5302198343) (lf 116561655005256) (lf 5302198343) (lf 5302198343)) (node (lf 66528037642281) (lf 127554355527716) (lf 66528037642281) (lf 66528037642281)) (node (lf 3244349) (lf 1153052360450097232) (lf 3244349) (lf 3244349))) (node (node (lf 12819243151) (lf 711652312329994264) (lf 12819243151) (lf 12819243151)) (node (lf 131405666967695) (lf 9371846814931498893376) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129856946281) (lf 114361960628286) (lf 62129856946281) (lf 62129856946281)) (lf 3391859)))) (node (node (node (node (lf 1597587) (lf 3539325) (lf 1597587) (lf 1597587)) (node (lf 35737416572945) (lf 116558433779736) (lf 35737416572945) (lf 35737416572945)) (node (lf 15101206735) (lf 109959485259848) (lf 15101206735) (lf 15101206735)) (node (lf 141303419347177) (lf 130857722298476) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10134659219) (lf 102265520603180) (lf 10134659219) (lf 10134659219)) (node (lf 33539064487979) (lf 819742001653530654) (lf 33539064487979) (lf 33539064487979)) (node (lf 5973286937) (lf 1071984268823871592) (lf 5973286937) (lf 5973286937)) (node (lf 17114816755) (lf 7674692302657953431590) (lf 17114816755) (lf 17114816755))) (node (node (lf 10551960982613777399830) (lf 109959484866627) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 9371810785588751548574) (lf 100063611633708) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1925315) (lf 90169483231246) (lf 1925315) (lf 1925315)) (node (lf 3457297) (lf 1153049059767681072) (lf 3457297) (lf 3457297))) (node (node (lf 128104984289447) (lf 983056) (lf 128104984289447) (lf 128104984289447)) (node (lf 99135754527527676485877828) (lf 139653010145376) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1080992018976014504) (lf 104465013653546) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3359055))) (node (node (node (lf 11208302727) (lf 109964249595920) (lf 11208302727) (lf 11208302727)) (node (lf 133603213631667) (lf 837753101896597528) (lf 133603213631667) (lf 133603213631667)) (node (lf 1728659) (lf 14966620196) (lf 1728659) (lf 1728659)) (node (lf 16577896691) (lf 7010528450110397169700) (lf 16577896691) (lf 16577896691))) (node (node (lf 2080579607) (lf 13825761358) (lf 2080579607) (lf 2080579607)) (node (lf 138001260109995) (lf 1080950780041494558) (lf 138001260109995) (lf 138001260109995)) (node (lf 1007691) (lf 107761266884616) (lf 1007691) (lf 1007691)) (node (lf 14093884496544902398014) (lf 8781442906086034505770) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1400995) (lf 13087244408) (lf 1400995) (lf 1400995)) (node (lf 141300197744817) (lf 102266795671606) (lf 141300197744817) (lf 141300197744817)) (node (lf 15906709733) (lf 8560054940210190172174) (lf 15906709733) (lf 15906709733)) (node (lf 3473695) (lf 8707800052675719594040) (lf 3473695) (lf 3473695))) (node (node (lf 8560081976655523119240) (lf 900825483422728208) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 7969930299079227113608) (lf 1008906380142968886) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 68727060930667) (lf 130853695766576) (lf 68727060930667) (lf 68727060930667)) (lf 3391835))) (node (node (node (lf 79791760533807327459983364) (lf 1008913529116033048) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 105015777091751) (lf 8265096191712208519192) (lf 105015777091751) (lf 105015777091751)) (node (lf 974937) (lf 15838576735) (lf 974937) (lf 974937)) (node (lf 16443654372) (lf 8707664933691781955620) (lf 16443654372) (lf 16443654372))) (node (node (lf 10330428896601853558792) (lf 1335420) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1564735) (lf 7379517376979811090472) (lf 1564735) (lf 1564735)) (node (lf 778319) (lf 6936723444023752441864) (lf 778319) (lf 778319)) (node (lf 9408965512754617893054) (lf 7674728333653995716650) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10847144912192639614982) (lf 900806791724777488) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1663171) (lf 12483231802) (lf 1663171) (lf 1663171)) (node (lf 6912794663) (lf 129752305074196) (lf 6912794663) (lf 6912794663)) (node (lf 3326251) (lf 8781695117560772362300) (lf 3326251) (lf 3326251))) (node (node (lf 59927477723179) (lf 8322482192) (lf 59927477723179) (lf 59927477723179)) (node (lf 15906513093) (lf 954865383637680186) (lf 15906513093) (lf 15906513093)) (node (lf 140203907735787) (lf 129754720993336) (lf 140203907735787) (lf 140203907735787)) (lf 3342697))) (node (node (node (lf 10671480967) (lf 1080971123556745246) (lf 10671480967) (lf 10671480967)) (node (lf 35737953443865) (lf 900806791724892190) (lf 35737953443865) (lf 35737953443865)) (node (lf 1827015) (lf 950367285326413872) (lf 1827015) (lf 1827015)) (node (lf 16577781943) (lf 8707800041680603316260) (lf 16577781943) (lf 16577781943))) (node (node (lf 1269787) (lf 102265521111098) (lf 1269787) (lf 1269787)) (node (lf 12953575607) (lf 92367299215400) (lf 12953575607) (lf 12953575607)) (node (lf 140752589668568) (lf 8707691939896383438856) (lf 140752589668568) (lf 140752589668568)) (node (lf 3285391) (lf 7674692308155511570480) (lf 3285391) (lf 3285391))) (node (node (lf 57728185999399) (lf 100059182366736) (lf 57728185999399) (lf 57728185999399)) (node (lf 13893181639) (lf 13422788680) (lf 13893181639) (lf 13893181639)) (node (lf 108807751488355205487820840) (lf 17181212708) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3408193) (lf 9003083092232709718120) (lf 3408193) (lf 3408193))) (node (node (lf 12819193999) (lf 7379454317788934766616) (lf 12819193999) (lf 12819193999)) (node (lf 8781650092566125297806) (lf 927847084408291392) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129856913457) (lf 134153170223166) (lf 62129856913457) (lf 62129856913457)) (lf 3252619)))) (node (node (node (node (lf 4630585349) (lf 3441023) (lf 4630585349) (lf 4630585349)) (node (lf 11216124826914660876304) (lf 10201563160) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 132506252353743) (lf 1008919574550937678) (lf 132506252353743) (lf 132506252353743)) (node (lf 141303419314385) (lf 17181818990) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1220629) (lf 139648916504620) (lf 1220629) (lf 1220629)) (node (lf 94905178124558541550665754) (lf 864777998195752990) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14564368537) (lf 140753327874156) (lf 14564368537) (lf 14564368537)) (node (lf 16846250171) (lf 8560226090190170095654) (lf 16846250171) (lf 16846250171))) (node (node (lf 105014031999119) (lf 1008922877850550356) (lf 105014031999119) (lf 105014031999119)) (node (lf 35738356228145) (lf 102262634922028) (lf 35738356228145) (lf 35738356228145)) (node (lf 8929278100447367282850) (lf 103363622961166) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3277077) (lf 1153052358302613552) (lf 3277077) (lf 3277077))) (node (node (lf 101716705222821) (lf 900819985864507408) (lf 101716705222821) (lf 101716705222821)) (node (lf 128106595147973) (lf 1015928) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449960491) (lf 129753781469226) (lf 7449960491) (lf 7449960491)) (lf 3539279))) (node (node (node (lf 11208417415) (lf 13087244304) (lf 11208417415) (lf 11208417415)) (node (lf 1089973376418857106) (lf 864774699392434200) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 102762089264516544363790356) (lf 14966669354) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9224480056519836713138) (lf 8781415881189735350308) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10268893331) (lf 14227767363) (lf 10268893331) (lf 10268893331)) (node (lf 9224227824150619963546) (lf 864783491727196200) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1827019) (lf 130851011411976) (lf 1827019) (lf 1827019)) (node (lf 141304358985975) (lf 6936804527508742930474) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 10773348921001831055364) (lf 83565836697616) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 141300197695665) (lf 116560447045686) (lf 141300197695665) (lf 141300197695665)) (node (lf 16443613413) (lf 8707908115977032499214) (lf 16443613413) (lf 16443613413)) (node (lf 3195173) (lf 9002866895261339729980) (lf 3195173) (lf 3195173))) (node (node (lf 1400875) (lf 105561438289936) (lf 1400875) (lf 1400875)) (node (lf 8560262142083443753096) (lf 7379562422871689527354) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 13429734148749317144620) (lf 103366038880306) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3440993))) (node (node (node (lf 110511187370119) (lf 1144021517937393688) (lf 110511187370119) (lf 110511187370119)) (node (lf 7010591510958326464662) (lf 1080947481775046680) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 974919) (lf 16376389748) (lf 974919) (lf 974919)) (node (lf 16443539668) (lf 8707691955289546227748) (lf 16443539668) (lf 16443539668))) (node (node (lf 10330573028832560988168) (lf 17046986878) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 35738356211743) (lf 7600959370658021179432) (lf 35738356211743) (lf 35738356211743)) (node (lf 1827023) (lf 6936741458422261956616) (lf 1827023) (lf 1827023)) (node (lf 141303419248833) (lf 1153035865225297962) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 12282290311) (lf 1144001175226662928) (lf 12282290311) (lf 12282290311)) (node (lf 97926681115941660810297348) (lf 113262583201856) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257831) (lf 93469494558756) (lf 15638257831) (lf 15638257831)) (node (lf 3227955) (lf 1153052359107919932) (lf 3227955) (lf 3227955))) (node (node (lf 59927477723173) (lf 711652306961285144) (lf 59927477723173) (lf 59927477723173)) (node (lf 129756332376260) (lf 9372026955618059157562) (lf 129756332376260) (lf 129756332376260)) (node (lf 140203907735759) (lf 107764756545596) (lf 140203907735759) (lf 140203907735759)) (lf 3285391))) (node (node (node (lf 26939175854089) (lf 1144021518340046878) (lf 26939175854089) (lf 26939175854089)) (node (lf 106115288719529) (lf 1144001175226777630) (lf 106115288719529) (lf 106115288719529)) (node (lf 1630359) (lf 1044957720908464176) (lf 1630359) (lf 1630359)) (node (lf 13872496543863466164312) (lf 8781695104366632828964) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1302683) (lf 1144016570873266234) (lf 1302683) (lf 1302683)) (node (lf 17114341567) (lf 12482723884) (lf 17114341567) (lf 17114341567)) (node (lf 942183) (lf 8560136001704948105224) (lf 942183) (lf 942183)) (node (lf 3482023) (lf 9002857881465015205936) (lf 3482023) (lf 3482023))) (node (node (lf 57727649128485) (lf 116553870049296) (lf 57727649128485) (lf 57727649128485)) (node (lf 13893165191) (lf 131955220676686) (lf 13893165191) (lf 13893165191)) (node (lf 108807751488355205353373736) (lf 101166210285606) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3522881) (lf 1153055660864077932) (lf 3522881) (lf 3522881))) (node (node (lf 855780697633505422) (lf 819738698689380376) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 53331750412361) (lf 105561438748736) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129722499121) (lf 129755526299716) (lf 62129722499121) (lf 62129722499121)) (lf 3449251)))) (node (node (node (node (lf 1105927) (lf 107212584452112) (lf 1105927) (lf 1105927)) (node (lf 132504104607913) (lf 7379517368183718068248) (lf 132504104607913) (lf 132504104607913)) (node (lf 132506252353737) (lf 1144030862041350228) (lf 132506252353737) (lf 132506252353737)) (node (lf 9445818464107210014896) (lf 6936723459416915230756) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10182981044251920580612) (lf 12483584058) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 138001394393267) (lf 900806794946347038) (lf 138001394393267) (lf 138001394393267)) (node (lf 778333) (lf 6936642379230459625480) (lf 778333) (lf 778333)) (node (lf 68727329366077) (lf 6567833617236861780010) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 999903581552427150) (lf 1144030866671910996) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1441187619047702576) (lf 1144024264971190316) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7047258181) (lf 129751902421006) (lf 7047258181) (lf 7047258181)) (node (lf 3408153) (lf 8560136028093227171896) (lf 3408153) (lf 3408153))) (node (node (lf 128105521160357) (lf 1144014369366392848) (lf 128105521160357) (lf 128105521160357)) (node (lf 128107132035269) (lf 837769594302578742) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906726059) (lf 97868346441776) (lf 15906726059) (lf 15906726059)) (lf 3424597))) (node (node (node (lf 13745036271623) (lf 89620398571544) (lf 13745036271623) (lf 13745036271623)) (node (lf 31339772796967) (lf 7822320290746845429784) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311307415701) (lf 14161526846) (lf 119311307415701) (lf 119311307415701)) (node (lf 68727597867109) (lf 6936768495413189017636) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10671546515) (lf 15033983072) (lf 10671546515) (lf 10671546515)) (node (lf 35738222026797) (lf 105564391079976) (lf 35738222026797) (lf 35738222026797)) (node (lf 2056395) (lf 6272631650169745866760) (lf 2056395) (lf 2056395)) (node (lf 141304358953151) (lf 7674692304856976687146) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 125355601207458) (lf 927825091356721168) (lf 125355601207458) (lf 125355601207458)) (node (lf 1153027620231151792) (lf 12214829110) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16443547813) (lf 91269397528596) (lf 16443547813) (lf 16443547813)) (node (lf 3326245) (lf 8781532987974186729532) (lf 3326245) (lf 3326245))) (node (node (lf 10994736881380117200906) (lf 109959484866576) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1695947) (lf 864793391358541882) (lf 1695947) (lf 1695947)) (node (lf 1957999) (lf 129754318340146) (lf 1957999) (lf 1957999)) (lf 3539297))) (node (node (node (lf 109961364447366) (lf 10940039198) (lf 109961364447366) (lf 109961364447366)) (node (lf 9076653868811560468630) (lf 92369580261406) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777875) (lf 950356289404665892) (lf 1777875) (lf 1777875)) (node (lf 8121147495) (lf 8707709969688055742500) (lf 8121147495) (lf 8121147495))) (node (node (lf 101715094462601) (lf 954870335600754742) (lf 101715094462601) (lf 101715094462601)) (node (lf 69823216705591) (lf 900812292504485928) (lf 69823216705591) (lf 69823216705591)) (node (lf 12986944728738600517712) (lf 7010555456314998652936) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1157564758318907584) (lf 9003074050948594499626) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 1384489) (lf 927833887449874448) (lf 1384489) (lf 1384489)) (node (lf 125908377215173) (lf 12885884992) (lf 125908377215173) (lf 125908377215173)) (node (lf 15503777959) (lf 103365099356196) (lf 15503777959) (lf 15503777959)) (node (lf 3506487) (lf 8781695128555888640080) (lf 3506487) (lf 3506487))) (node (node (lf 16040468651) (lf 7379409281792660979736) (lf 16040468651) (lf 16040468651)) (node (lf 100949364644900102929465358) (lf 7822320312737077985344) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 17114718439) (lf 130854501072956) (lf 17114718439) (lf 17114718439)) (lf 3441009))) (node (node (node (lf 1225005488064806920) (lf 954870334661230632) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 105565532897448) (lf 109961766567966) (lf 105565532897448) (lf 105565532897448)) (node (lf 6510288981) (lf 140752455073840) (lf 6510288981) (lf 6510288981)) (node (lf 13872496543862660726840) (lf 6936741474914936373286) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 12550627475) (lf 1080971125838446656) (lf 12550627475) (lf 12550627475)) (node (lf 140200551866551) (lf 14227767340) (lf 140200551866551) (lf 140200551866551)) (node (lf 1990885) (lf 1153024867827154952) (lf 1990885) (lf 1990885)) (node (lf 3293449) (lf 7674728336952530599984) (lf 3293449) (lf 3293449))) (node (node (lf 57728186064937) (lf 12214255632) (lf 57728186064937) (lf 57728186064937)) (node (lf 40136939708425) (lf 123159530176596) (lf 40136939708425) (lf 40136939708425)) (node (lf 132506789388489) (lf 127554489745446) (lf 132506789388489) (lf 132506789388489)) (lf 3260741)) (node (node (lf 1071961176731336846) (lf 1080947480969183256) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 53331750412305) (lf 927851482454802504) (lf 53331750412305) (lf 53331750412305)) (node (lf 13577312605488242360368) (lf 129756331606096) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 3187075))))) (node (node (node (node (node (lf 1335431) (lf 3441021) (lf 1335431) (lf 1335431)) (node (lf 35737416605713) (lf 105563317338136) (lf 35737416605713) (lf 35737416605713)) (node (lf 62128917192721) (lf 9371900862525073948744) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507192074417) (lf 130857453863016) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1225023082331250696) (lf 1335340) (lf 1225023082331250696) (lf 1225023082331250696)) (node (lf 1531963) (lf 10604183582) (lf 1531963) (lf 1531963)) (node (lf 8120967257) (lf 140752455172156) (lf 8120967257) (lf 8120967257)) (node (lf 8389615675) (lf 8560118003799113007142) (lf 8389615675) (lf 8389615675))) (node (node (lf 12617728148) (lf 1080973874818842696) (lf 12617728148) (lf 12617728148)) (node (lf 17114325175) (lf 17046683692) (lf 17114325175) (lf 17114325175)) (node (lf 1892547) (lf 9003056017858387312648) (lf 1892547) (lf 1892547)) (node (lf 3326223) (lf 1153035865627951152) (lf 3326223) (lf 3326223))) (node (node (lf 92919941079177) (lf 14227767312) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535120437257) (lf 131956428636256) (lf 44535120437257) (lf 44535120437257)) (node (lf 1080992019110461608) (lf 97867943788586) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3457353))) (node (node (node (lf 4765048839) (lf 107214597963792) (lf 4765048839) (lf 4765048839)) (node (lf 11289920813158002606098) (lf 7084387477402337886232) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1745107) (lf 14161182740) (lf 1745107) (lf 1745107)) (node (lf 1990771) (lf 6567806592340562624548) (lf 1990771) (lf 1990771))) (node (node (lf 14295441557) (lf 13087801408) (lf 14295441557) (lf 14295441557)) (node (lf 105015911211163) (lf 8855392005370522796062) (lf 105015911211163) (lf 105015911211163)) (node (lf 680011) (lf 101164197019656) (lf 680011) (lf 680011)) (node (lf 14020088509751603462204) (lf 7674638261661448142890) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 417827) (lf 131954482544752) (lf 417827) (lf 417827)) (node (lf 141300197744829) (lf 131949449314348) (lf 141300197744829) (lf 141300197744829)) (node (lf 7852564549) (lf 8560027918612425900046) (lf 7852564549) (lf 7852564549)) (node (lf 3359007) (lf 7674701319752812838968) (lf 3359007) (lf 3359007))) (node (node (lf 128105521160329) (lf 102262634922000) (lf 128105521160329) (lf 128105521160329)) (node (lf 128107132035209) (lf 900819989085880374) (lf 128107132035209) (lf 128107132035209)) (node (lf 15772246187) (lf 114361021104176) (lf 15772246187) (lf 15772246187)) (lf 3424599))) (node (node (node (lf 40134926016521) (lf 878304192119652376) (lf 40134926016521) (lf 40134926016521)) (node (lf 93696104730989123407757334) (lf 927825094175735832) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1098995421161226388) (lf 15570985064) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 13724936101522781798484) (lf 8707655926492527198244) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1253401) (lf 983107) (lf 1253401) (lf 1253401)) (node (lf 1423205656064114732) (lf 11275272232) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 8389402717) (lf 8707601867903835865096) (lf 8389402717) (lf 8389402717)) (node (lf 9445881521099733975230) (lf 1153024870108856362) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10847144912192706764834) (lf 819741997224149008) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 581699) (lf 116560715481146) (lf 581699) (lf 581699)) (node (lf 7047274535) (lf 107762072190996) (lf 7047274535) (lf 7047274535)) (node (lf 3162411) (lf 9002947960054632546364) (lf 3162411) (lf 3162411))) (node (node (lf 59926672416811) (lf 131949449314320) (lf 59926672416811) (lf 59926672416811)) (node (lf 1712331) (lf 927843785873408058) (lf 1712331) (lf 1712331)) (node (lf 69826438291535) (lf 107764488110136) (lf 69826438291535) (lf 69826438291535)) (lf 3178857))) (node (node (node (lf 43432789811215) (lf 900827138461597726) (lf 43432789811215) (lf 43432789811215)) (node (lf 31339772715033) (lf 10603560990) (lf 31339772715033) (lf 31339772715033)) (node (lf 1728711) (lf 1071972720797663268) (lf 1728711) (lf 1728711)) (node (lf 16577880247) (lf 7674728330355460833316) (lf 16577880247) (lf 16577880247))) (node (node (lf 972878684850667668) (lf 864793393975787578) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12953575611) (lf 927833890537193512) (lf 12953575611) (lf 12953575611)) (node (lf 141302345441489) (lf 6936777487219280986120) (lf 141302345441489) (lf 141302345441489)) (node (lf 3195139) (lf 8707691961886615994416) (lf 3195139) (lf 3195139))) (node (node (lf 26940786663433) (lf 92367298560016) (lf 26940786663433) (lf 26940786663433)) (node (lf 6912860231) (lf 123158724870216) (lf 6912860231) (lf 6912860231)) (node (lf 62129453998121) (lf 129753378816036) (lf 62129453998121) (lf 62129453998121)) (node (lf 3326271) (lf 8781713156148537688168) (lf 3326271) (lf 3326271))) (node (node (lf 16040468623) (lf 9371657641756916432920) (lf 16040468623) (lf 16040468623)) (node (lf 131405532684431) (lf 7822347334334842257472) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129856946257) (lf 127556100358206) (lf 62129856946257) (lf 62129856946257)) (lf 3195253)))) (node (node (node (node (lf 106663500726406) (lf 3359103) (lf 106663500726406) (lf 106663500726406)) (node (lf 62126769446953) (lf 123155503644696) (lf 62126769446953) (lf 62126769446953)) (node (lf 16174948559) (lf 1144024264971583560) (lf 16174948559) (lf 16174948559)) (node (lf 132507057856689) (lf 134156257230956) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12013707411) (lf 113262784528428) (lf 12013707411) (lf 12013707411)) (node (lf 33539064487963) (lf 7084387480700872769566) (lf 33539064487963) (lf 33539064487963)) (node (lf 8120901657) (lf 1071986467847127148) (lf 8120901657) (lf 8120901657)) (node (lf 17114816747) (lf 8560136018197622521894) (lf 17114816747) (lf 17114816747))) (node (node (lf 10551960982613777399822) (lf 109964250021960) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1581121) (lf 1144014369366392876) (lf 1581121) (lf 1581121)) (node (lf 1925283) (lf 93468018163726) (lf 1925283) (lf 1925283)) (node (lf 3490065) (lf 8781713125362212110384) (lf 3490065) (lf 3490065))) (node (node (lf 101716168335497) (lf 1015824) (lf 101716168335497) (lf 101716168335497)) (node (lf 99135164195684672269221896) (lf 16107110512) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449976939) (lf 107763548586026) (lf 7449976939) (lf 7449976939)) (lf 3440975))) (node (node (node (lf 13355786375) (lf 123158389325840) (lf 13355786375) (lf 13355786375)) (node (lf 837769598262853778) (lf 9371783742546483036184) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1744981) (lf 14161330214) (lf 1744981) (lf 1744981)) (node (lf 16846332147) (lf 7674611236765148987428) (lf 16846332147) (lf 16846332147))) (node (node (lf 3691192343) (lf 13826023502) (lf 3691192343) (lf 3691192343)) (node (lf 7010609527555859234970) (lf 86869741076510) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 614427) (lf 114358336749576) (lf 614427) (lf 614427)) (node (lf 14093884496544365527102) (lf 9002803834970951778346) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1466531) (lf 139651063988344) (lf 1466531) (lf 1466531)) (node (lf 106115557171377) (lf 105565330604086) (lf 106115557171377) (lf 106115557171377)) (node (lf 16443580645) (lf 7674638246268285353998) (lf 16443580645) (lf 16443580645)) (node (lf 3490079) (lf 8707908139066776682552) (lf 3490079) (lf 3490079))) (node (node (lf 8560118005452542083208) (lf 927847081589604368) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8560226109437932765320) (lf 9372026953419035902006) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 68726792478765) (lf 134152230699056) (lf 68726792478765) (lf 68726792478765)) (lf 3318163))) (node (node (node (lf 79791760605864921497911300) (lf 1080971123154092056) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 135802505339063) (lf 9371900836136794882072) (lf 135802505339063) (lf 135802505339063)) (node (lf 729111) (lf 15839518828) (lf 729111) (lf 729111)) (node (lf 16443654356) (lf 6936804524210208047140) (lf 16443654356) (lf 16443654356))) (node (node (lf 10330573011789929414664) (lf 1015875) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 35738356244535) (lf 7822239234749645635624) (lf 35738356244535) (lf 35738356244535)) (node (lf 1040479) (lf 8560036922513145774088) (lf 1040479) (lf 1040479)) (node (lf 141304358904033) (lf 8560172049193664806954) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 12282306727) (lf 1080950779503951888) (lf 12282306727) (lf 12282306727)) (node (lf 1613893) (lf 12483264570) (lf 1613893) (lf 1613893)) (node (lf 16040927463) (lf 130851816718356) (lf 16040927463) (lf 16040927463)) (node (lf 3178801) (lf 8781713131959281877052) (lf 3178801) (lf 3178801))) (node (node (lf 33538393350181) (lf 139646433427472) (lf 33538393350181) (lf 33538393350181)) (node (lf 1712325) (lf 9371900854828492554298) (lf 1712325) (lf 1712325)) (node (lf 132507192090831) (lf 134152767569976) (lf 132507192090831) (lf 132507192090831)) (lf 3342701))) (node (node (node (lf 13892706439) (lf 107212987891742) (lf 13892706439) (lf 13892706439)) (node (lf 66524816023593) (lf 927828389891768350) (lf 66524816023593) (lf 66524816023593)) (node (lf 2023647) (lf 950373882396278832) (lf 2023647) (lf 2023647)) (node (lf 1144050111280365750) (lf 8781587017975575740452) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 2080595987) (lf 107214866939962) (lf 2080595987) (lf 2080595987)) (node (lf 106115691372703) (lf 1144006672785539112) (lf 106115691372703) (lf 106115691372703)) (node (lf 140752589668560) (lf 9002839845076273135624) (lf 140752589668560) (lf 140752589668560)) (node (lf 3318163) (lf 8560136023695180660784) (lf 3318163) (lf 3318163))) (node (node (lf 57727112241161) (lf 102258474057744) (lf 57727112241161) (lf 57727112241161)) (node (lf 15503794375) (lf 139651399532616) (lf 15503794375) (lf 15503794375)) (node (lf 108807456308923179341512744) (lf 93469628776486) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3440961) (lf 1153052362060709992) (lf 3440961) (lf 3440961))) (node (node (lf 16040583339) (lf 7822176175558769311768) (lf 16040583339) (lf 16040583339)) (node (lf 8781650092566125265038) (lf 927847084676726848) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129856716849) (lf 17181425726) (lf 62129856716849) (lf 62129856716849)) (lf 3375481)))) (node (node (node (node (lf 2483200005) (lf 3473791) (lf 2483200005) (lf 2483200005)) (node (lf 12953460905) (lf 139648178307096) (lf 12953460905) (lf 12953460905)) (node (lf 15101206729) (lf 113258020143182) (lf 15101206729) (lf 15101206729)) (node (lf 141303419314353) (lf 17181868148) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 46730922074131) (lf 139651063988268) (lf 46730922074131) (lf 46730922074131)) (node (lf 94905178124558541550600218) (lf 7600959365160463040542) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101272265) (lf 78074452492296) (lf 15101272265) (lf 15101272265)) (node (lf 1144052310303654074) (lf 8707800042780114944038) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 999886538786652302) (lf 1080980471888609364) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 35738222010417) (lf 1144016568389681196) (lf 35738222010417) (lf 35738222010417)) (node (lf 1876069) (lf 104463134605326) (lf 1876069) (lf 1876069)) (node (lf 3293461) (lf 1153055656837546032) (lf 3293461) (lf 3293461))) (node (node (lf 97318121808009) (lf 927841584031383568) (lf 97318121808009) (lf 97318121808009)) (node (lf 110514274869385) (lf 17046683768) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040960235) (lf 130853293113386) (lf 16040960235) (lf 16040960235)) (lf 3178833))) (node (node (node (lf 13356032135) (lf 139651063988240) (lf 13356032135) (lf 13356032135)) (node (lf 8929061901273685835922) (lf 864774699660869656) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 102762974726248130400632852) (lf 14161412144) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007157) (lf 1153014974101405732) (lf 2007157) (lf 2007157))) (node (node (lf 10671562903) (lf 14228676692) (lf 10671562903) (lf 10671562903)) (node (lf 9224218816401005428890) (lf 92367030157352) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 2056415) (lf 134149546344456) (lf 2056415) (lf 2056415)) (node (lf 141304358985967) (lf 8560118005998136262698) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 10773348923200854310916) (lf 10200743952) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 869299194305118384) (lf 123157516910646) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15906676933) (lf 9003056021156922195982) (lf 15906676933) (lf 15906676933)) (node (lf 3227941) (lf 1153025970828460092) (lf 3227941) (lf 3227941))) (node (node (lf 32438613270539) (lf 1144019866924613648) (lf 32438613270539) (lf 32438613270539)) (node (lf 1663051) (lf 7600923351756606799930) (lf 1663051) (lf 1663051)) (node (lf 16175177963) (lf 104465550524466) (lf 16175177963) (lf 16175177963)) (lf 3473761))) (node (node (node (lf 110512261111943) (lf 89620801224734) (lf 110512261111943) (lf 110512261111943)) (node (lf 9076653869361651925158) (lf 83571206193176) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 581655) (lf 2097235) (lf 581655) (lf 581655)) (node (lf 2023543) (lf 7231970443788607258660) (lf 2023543) (lf 2023543))) (node (node (lf 10330573028832560971784) (lf 17047249022) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 69823350956087) (lf 7822320299542938452008) (lf 69823350956087) (lf 69823350956087)) (node (lf 2089183) (lf 8707628889501600137224) (lf 2089183) (lf 2089183)) (node (lf 141304291786976) (lf 8707908131370195288106) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 15503646887) (lf 11274616848) (lf 15503646887) (lf 15503646887)) (node (lf 11953940565910645915652) (lf 116561118134336) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577847527) (lf 96768029491236) (lf 16577847527) (lf 16577847527)) (node (lf 3309875) (lf 1153051259730493502) (lf 3309875) (lf 3309875))) (node (node (lf 11879669927) (lf 86871619387416) (lf 11879669927) (lf 11879669927)) (node (lf 61028331806735) (lf 102262903865402) (lf 61028331806735) (lf 61028331806735)) (node (lf 17114734831) (lf 114361826410556) (lf 17114734831) (lf 17114734831)) (lf 3342703))) (node (node (node (lf 44531361898505) (lf 11275624488) (lf 44531361898505) (lf 44531361898505)) (node (lf 106115288719513) (lf 100066161770526) (lf 106115288719513) (lf 106115288719513)) (node (lf 2023575) (lf 1062965522348212272) (lf 2023575) (lf 2023575)) (node (lf 13872496543863466164280) (lf 8781713118765142343716) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1269907) (lf 900827140743299136) (lf 1269907) (lf 1269907)) (node (lf 140200686117023) (lf 12885426220) (lf 140200686117023) (lf 140200686117023)) (node (lf 106994141370981130044981282) (lf 8707709954294892953608) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3514795) (lf 1153024870511509552) (lf 3514795) (lf 3514795))) (node (node (lf 31338833158153) (lf 131948911886352) (lf 31338833158153) (lf 31338833158153)) (node (lf 8486430125394151096454) (lf 13825409102) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132506789404873) (lf 103365233573926) (lf 132506789404873) (lf 132506789404873)) (lf 3547567)) (node (node (lf 1071961176731369638) (lf 837753097467297816) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 62127843434569) (lf 1144019866925072448) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129454063665) (lf 134153572876356) (lf 62129454063665) (lf 62129454063665)) (lf 3473785)))) (node (node (node (node (lf 1006706695) (lf 107212987154448) (lf 1006706695) (lf 1006706695)) (node (lf 131954281685160) (lf 7822239225953552613400) (lf 131954281685160) (lf 131954281685160)) (node (lf 1080987069898670280) (lf 1144046255204139120) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 8892402629997261095088) (lf 7674593222366639472676) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1243039678052057092) (lf 13087752250) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 103916399583387) (lf 9371846796239801221150) (lf 103916399583387) (lf 103916399583387)) (node (lf 761939) (lf 90169080578056) (lf 761939) (lf 761939)) (node (lf 14020088513050675347548) (lf 6789194546121779052586) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 8191210140077751713934) (lf 1080987068958376032) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1441187619047669808) (lf 113257751363628) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7047258149) (lf 130851414065166) (lf 7047258149) (lf 7047258149)) (node (lf 3424537) (lf 8707709980683172020280) (lf 3424537) (lf 3424537))) (node (node (lf 128104447385737) (lf 864793387331960848) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912455598217) (lf 837769594571014198) (lf 114912455598217) (lf 114912455598217)) (node (lf 16846282987) (lf 101166881374256) (lf 16846282987) (lf 16846282987)) (lf 3473749))) (node (node (node (lf 40133315338247) (lf 107212584615960) (lf 40133315338247) (lf 40133315338247)) (node (lf 34638441930791) (lf 900803496411463704) (lf 34638441930791) (lf 34638441930791)) (node (lf 1098997070630109380) (lf 13154017348) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 68727597867093) (lf 7010555471708161441828) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12282159251) (lf 16107462768) (lf 12282159251) (lf 12282159251)) (node (lf 68723839311931) (lf 109962437656616) (lf 68723839311931) (lf 68723839311931)) (node (lf 1663131) (lf 6493992579054663139336) (lf 1663131) (lf 1663131)) (node (lf 141304358887615) (lf 8560136020396645777450) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 125355601207458) (lf 83570936971280) (lf 125355601207458) (lf 125355601207458)) (node (lf 1153027620231119024) (lf 139650191573046) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15369543845) (lf 93468420816916) (lf 15369543845) (lf 15369543845)) (node (lf 3162407) (lf 9002893916859104002108) (lf 3162407) (lf 3162407))) (node (node (lf 15772115115) (lf 1144024264971190288) (lf 15772115115) (lf 15772115115)) (node (lf 1925323) (lf 9371810782835944980538) (lf 1925323) (lf 1925323)) (node (lf 69826572574827) (lf 130853829984306) (lf 69826572574827) (lf 69826572574827)) (lf 3162467))) (node (node (node (lf 109962438189190) (lf 10603749406) (lf 109962438189190) (lf 109962438189190)) (node (lf 1515577) (lf 7379454321087469649950) (lf 1515577) (lf 1515577)) (node (lf 1827033) (lf 950362886474530852) (lf 1827033) (lf 1827033)) (node (lf 8121147447) (lf 8781496945983028166692) (lf 8121147447) (lf 8121147447))) (node (node (lf 101715094446217) (lf 1008913531129298998) (lf 101715094446217) (lf 101715094446217)) (node (lf 69823216705567) (lf 900812292772921384) (lf 69823216705567) (lf 69823216705567)) (node (lf 12986944728738600517712) (lf 7231916385199915925512) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1157564758318907584) (lf 1153051258388316202) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 26940786663461) (lf 954855485616750608) (lf 26940786663461) (lf 26940786663461)) (node (lf 15369674949) (lf 12885917760) (lf 15369674949) (lf 15369674949)) (node (lf 1908841) (lf 104464611000356) (lf 1908841) (lf 1908841)) (node (lf 3359035) (lf 1153049061915164752) (lf 3359035) (lf 3359035))) (node (node (lf 12819243175) (lf 7600770210677578252312) (lf 12819243175) (lf 12819243175)) (node (lf 100949364644900102929432590) (lf 8855337980866691924032) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 17114718415) (lf 134153036005436) (lf 17114718415) (lf 17114718415)) (lf 3457393))) (node (node (node (lf 1225023080250851336) (lf 1008913530189774888) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 105565532897432) (lf 113260301500446) (lf 105565532897432) (lf 105565532897432)) (node (lf 5973385289) (lf 950373883201585212) (lf 5973385289) (lf 5973385289)) (node (lf 13872496542763149099064) (lf 6936768496512700645414) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1269909) (lf 105564056027200) (lf 1269909) (lf 1269909)) (node (lf 12819325087) (lf 15033172012) (lf 12819325087) (lf 12819325087)) (node (lf 1876163) (lf 8560226073697495678984) (lf 1876163) (lf 1876163)) (node (lf 3326217) (lf 8560172052492199690288) (lf 3326217) (lf 3326217))) (node (node (lf 57727649128457) (lf 12482723856) (lf 57727649128457) (lf 57727649128457)) (node (lf 57729796874311) (lf 131955623329876) (lf 57729796874311) (lf 57729796874311)) (node (lf 132506789388457) (lf 129753513033766) (lf 132506789388457) (lf 132506789388457)) (lf 3293509)) (node (node (lf 1071961176328683662) (lf 83570937135128) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 62127843434513) (lf 927851482723237960) (lf 62127843434513) (lf 62127843434513)) (node (lf 13577312604388730732592) (lf 130855843250256) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 3219847))))))
set_option maxRecDepth 524288 in
private def p29948 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18dc33c50478e4e0afc82347758eee1dd282cc76b0e360c6c06882bb20b1418e3dc82bf20c5431e40b87918fc21e42862c04501a903ae26882e101d5430e265865f0d160b74860c6ad20be138285fc48b217b158c33e50bb89a642c2829c3b520a542e617290b785920cda177c0f505dd1376242840109b942d621584c2a0a70be415982b5045a414a859c045195d42c606183051f0542be0228ca4a15b11541c850ab8d064152274c41b09d142a602280ce9f1f13647c740eb8d0603ac7bf50a7890a100c26f4f8f85d23e3a83ac76b0ee620443dd87270f7241d408650a5a09a02b43de810d0e631ddc398475b8fea1d6a851c7b521431fd438f5035902240d2075c0eb20a9409e813810ca0c7418c18d509f900a200c352509d8ed61dcc40887bb0e4e1ee408684a509c1412616b904920b5408e811880ea137136417f8f8ea03b136417f901ca13317541f4509789ae0bdc08c84c10d8d424e05782db2125425626b82f71f0541ae8358726a127122426580f320fe0432848c68f0d1a1452397c72f20c60c72847c4d70d220c0c3664443884e110a21fc359087d4236059903ca11714b42dd50899b8a0c5c6d1508781863e0a842c09501a1420e213843ea1031eec3dc507f9f2a034283ec0ad207941ee26b830b20f3175c36550778d220b2a83ac44f09c141ce2ed85dd0a2941c634382bf0d4541be2e685d10a2941b60748029208941a62679068a0d720443d85035899e40d2177c4d905de030c08c506989c21ec440890358e4e203c81a50378906108481b50679f0a0c6c832c7b920c71eec3b95039a0721e6a830c6831f0a415482fc7b120bb2044407505b899e198c16b86aca0b302540835057814e041a82ac4cf0cc60b843565053837e1452828c2fb01863e3a827c15704b9413624484e0a0971ab4824c80f208f20443b5831aa08b028c007504386da0eca820cfad0d4540fe4028802a07b134416880f302191e763fa879ca077133c341901f0d5a200c81cc805102540de21b80d10e3b1e6c402871ca06b043422c86aca0670c043635031816e039a817c6a309c23eb67d68802a05b019c042502b8f761cba814c7b90f761fe2813c31b204b1c9c811c8110ed5408605d866b04b1407e34186a2a03b02dc7c74fcb89a63f2a099c01b0265406e1ac84408abb09c424780d48ab715742ad8478a0331a4480bc66b0d8d3fae095855d1fd540563fc87238f761c8a809c52d0b0d404629883950b11403e18782ca838304b40e041b982420a4c0e581b8a01b1414326500b8a16193209ac1210269402611c827ca00f16740e050058c1e14b42aa818d0b0d400e2ca8063037540063a387329fff04bc31882328eff1ebc3bf4ffd8e7e1cca7fdc3cb09853fe629a864c9fef0f242614ff596820b7c53d4ff386e2003a7f8c34508620d527f7c2d1059e29da7f6c49308f13fae01b815a9fd3165c2dd40fd81fa003a301c6030b753f9e29981408dc71b8c00146e78dce000a7f2c5390b751f9e3f387ff0f913f8e1a2852708620d5a3a8c7fd0ea13f8606a86f98df21c923f5c647013e1bbe37787ea8fd31d543f687488f9f14e409f47438efa1bb63ea87e88dcb022c31481270ef21df437286ed0ea21c543f482270c8a09ac04e413f825204fa379c6f30f9d1cfe3fe873e8dd31ba43a147c589ee1bcc3e243e7869600cc1f3855906ed06e62c981b89fbf16642cd84c28e9f1cfc3fe874e82b3145400781590a2a003c33680c504b53f76318864c9fb7022c1114fd981f20aca0a0c12902812ad6094853d02811c5e10c821b1569051e09181468ddf1bbc38b413b825214cc09d47478ffa1d1a7ebc7410ea71ffc3a94fd588ca096a7e9c49308853f4631882349f9f065409cc129027104f6094853f02791cde3f68736826f149400b81369f9b169c0e04fcb892213aa7e4c125004a05227e3c8110e4d3f1629885849f87116c39587f50f4d3f064c68a13008a2daa7dfc0210a8e052255bcab70ace2c6a7dec1b1035214cc2c24a9d8cb619f454dc31f0def1fcc3fa876e8c2b185452f8a9d0aca2a6a37ac7f70ff21bd437b87870e460e4422b80d29f771f843c34a6194fa2a1c2b18a848c2b1854531856314c118562b385691559163630a858b8b1a13e42c54fb989a6109c24884789f6f05a40af8cc49f6b134c20683bd07d53ece07a8116874313547d1439587420e5423c4693856e0ed634a86930a290ebe1da8461075d1686094853f0281167e2d0859f09853ec607b800e9f5f126c07445758f6615ce402879a89e715d427985729f5b20143d94fab9ac206546d24fa9825204ac0d74fa789ae11e435a84c28d87135c23c86c309851e4e37b879288a7116422986ac9f4b13541b683bd08160faa7d1c36d07dd3e8634886c89f3f134c20b84e89f3b0ef41ea4f9b89ae19ac34886cd03e20ad27ccc6910c6608d27cbc0d51f2b1c9c408871a85631ab4075c72f0f762062071c0eb08ca038a14fc29f03810abe15884c1055d3e4e2a185950b953e4629785849f1f03ec08c4f8d80b20ec27c5c8c9118a14527c4c48f04d619e27c3c2d51efd12762f585e71e9511262108449093a10da7c2c4cb08fa13142704f8381ea04627c0ca1316ba098c59d4f7f816604327bec4cb080e12242724f7b891213727bcc50f09f605027bbc08f046539de291852b1ced) (ReplayFast.packedGroup 6 0x131c8a1470b87f21c2a3f9c4cb21391f9626590748deb123437a47e181e6442a3ebc0f3225d1f5624390c28fa30be47cd47cd882642623e1c4cb214d04ce29581328f83059c7db47bf824e3f6a3ddc16f1f7d04de0908136821f1344087414582460512272c4cb09c9089e0938226844b049c1124229824e08a2111c127044505260918148829b048c0a641bb824a06ea0dec12503790d4e1a2835286ab0d141aa4351868a0d421abc34506ad10e6210843887b713341ed4437884210da219c4210865138e26584e28d5b133c356411389a2044a085c4d10215044626881108d5f133c35746ab899e1aaa359c4cf0d650f8626683e087bf13341ef43d9899a0f621eec4cd07b91bc63dd86f08e1f1eec38747898f761e223d3c7ff0f4d1b9e3ff86e68ef71ffc3bd47638ffe1d8a39ac7ff0e691c363f0870c88b71fd422d47af8fea1fca315c8050c551e0e402878289672044259475f90221d7a3b4c7690fad1eb63b487cc8f031da43c0436b8f5e0daa382c7af0e091bf63d786fc8e2b1f5438a44f78ffa13da371c7fd0dc51eae3fe87d08e031ff4380462b8fca18aa27bc7bf09ed1ea63e184f68f4f1f0427b44b38f5612ca3c1c7ad0965116e3d3845a8de31ea422d436b8f060daa001c6f100051bae3758002a2d3196c882c68b01e644120a5c5470246052a26ec4cb09b9459e297864ca2cb02cc086c4d10219458e24484df8996137a8b0c6310122092c119443f892610fa8afc0f5016e0462358c4cf0d613e2632f8f889f0f13447c34fa388263e8a7f1c0191fc5400e09290029f6713647d94fd1825e3f427d0c4d71f413e660978f9886c30d241b04635885618d214fc12d053d024e216809282b704ac0ad44ef89a613ba276c4d309d913ae26984ea888f109c2234441884e1102222c42708890fae26a83ea89e3134c278437786960dda1f6c4d507d90fa626a83e887df13541f743f189aa0fc2366c4d70d991b1626b86c48d93135c3644235825e08d211bc12f046d08ce0978232845f04bc1174231825e08c27bbc12f1eed047626c811c822f136408b411989b20462363c4d70d8d1b2e26b86caa09b125c826510185f64402803c12d200d3f360968fcc9f3f125c7cf515d801e411405a80e4a2b7196c879515981ea455e0618305023f136408f507989ae0b3483c50b189b242c27c1c4d91f050dbe1b78478a2ab042c25783daa2a700140544f7b8912132c06a90a31ef545462448f851fc33f843de514f81f60bfc08dc4d9023545368678678a10f135c1849086a29702bc123504d89a6105c27550338f42202a274c4d309d11ee626b869120651c7e265904d0f721ed43dd87f50ff21c7c89347878fc211543c38390a24f123c13980490ad2449a270c4cb09c1450e2439142a293200c351510b815a442a8a3c0d5202a19f28a2c40d07a9450e87886a2a2831fc433a513f89a202b4086513d8dee0c62811d023063d44ee04a8442a2731dac18e47858fea1e1289bd0a3019944d688c80d48f171c7c3fa876f06351dde2de81f68e4b1c941c787770f1544ce0248970a24f449c06a4fa38bb23e8a86fc4cf0d16437a895c67d0fde203e40884cf101e1ab23f6c4d70bae44aa3aac7ed0ea944c634584cf05ba198c3565069a0d2113c22682b08e17011c385512f890e1a2c16f9068a25b197c33e512989b244a280bc4d90612405a895c30b0d9144a618581189f4713640388fa2886b108421a511ba2360c8286ec4d121b9449e22c867c8e17445c04287850fea1c2a58cc5650ad22c62887c36507211c9e39388110fde19f287bc2d90cb609bc26880ad091e443c87b50a589a24292892c0ad01a1448e02180d49eff13441708f7ea1c7135c871512181c6039405d827ca1330db484c511f88ea0392669c4051e011e863dd87a08e231ddc3884cc99a0a33240b28cd28f1b20443c649f98a9e178249ac043008e27e206bc971009224d2066c0d7089e033288ed05d0fb1446e0689119a1421dba21fc427087d406e213901aa22f15a4245804706ca0fe41c851158f7a444e3ba83208fbf1f843ef51118ed60c7a887c8110ed61fbc38d831f0cfa05fc06a510d815e09140b780d4a2171a1c32d9104a04f134481350f18cf2200e8788802a04b0b44056831b204a40f2884d03f0ed9441e17e80fb1f364402882c2df0563133c15850f5891e43d2881d0d70cf1412e267904aa203136406180fb023d43fe2b18390a03319ac26b9018a1fb0ef4261501985fa406434890f90d9943ee032807ea1f3175c37050c18996131c34190c0a1ef1c9c407810d09621ab23cdc4c90f3543d606890f3a02a19e2878c8050fe1095e0eb825584aa11dc12b479b8d06196c21084810c7e1e6a877c0ad206d43b6856867485630ac408650eb814e43a605d849501cd439e210863f086d414626c9050a1cb0afc18d50e385fa4062870c2f91b45437e32d82d3209543760869025063d436e811831c8f3710dc3cd87a1100a1eec3f88813101619d435590d98bca1a7a86bc5730fe1435632d903aa05f132c24384c7205d3f4e2138fd28ec320143b0475990221d62869c7f10cf141b607a84d9016e12647c18fb309da0c9c195906d020d176e2ed908ca1a30bd46f750cfa0ba1fba3d2c8110f4a116a846c6650cd21452823c2d5208e4232866d065063d432e2589054a193)) (q (ReplayFast.packedGroup 6 0xb741708a78874b0e9459647a3838607440e78ec08f3307240e58ef08cf702cc8b74449898a43ba21cca0d166a2a048498b46874b0b7c53b437d890e0e921bdc42106f61e643d185730f4a1be43f880d3070619ea1bdc421089210e41be80d30e361be43d287fb06f50df61be838925814b0e33e856316614b063d287ef0cf5475602291d4a57f128c2704a4da0be137a2a9c0b3015e278a1d2c481091e29321ccc3a5073211e22a8c5530aa211e2956c4c5086d4a860e481cf1d614a5e331927fa4fe137a4cec65b0cbe267282ac2e720a946c605780d0a0ab46c4956827b059203e404a80a9011a023c7c782b30d0209ec13a825f2542285459e8b991512123c057929720a94a869508a81170a283459a90ab091e02bc94b52b195122cf41708b98a543120481b84c925624aca8d8c25f04ea09ec04a92ad236209ec07c82e925414af66e9832b1bc146c65098b3b172e2e0454380b3090646c406852bb8cb64a72819d033203d4536341914d0d594ae684084dea56f19e495ad02909bd4ace9578a14a563196c32f8a24a55f18fc88152ad84f60b2417592812557023c05452a9891e1ebc850867d08b20342953c2c9042e0cf2546c0ad15194a9625284a305614a8e5098b4d16762e5c5c080af2262120c94b52a182324a7e05e80a8a53b120494dc63f0992440a94cc0af22624a5e40a90a101a14a5605790f4a5272e14240863f0992440c948c65f167d4a3e20d84eea51b13b4191846502314a2e59d863f16794a2635182bb020d4a1e20384e2a50b0b5405987f306354a0e02c827901763eba940c0f9245d48ce91984e0a4ff203c3d8527da0d6494a93dc27300860332899cab3008644ca93cc63f0cf1487e13a921e8e5346347ca91ee8b8340fc394436b899e41743d286ab0b8617041b5512f842e44ba93bc043010949d62ce8fe4a4e719ac9315271a3820f7a891c273224549be7c2926da35e1ec2935c40f07d949a6016805aa4cf0d3426152658d0618fc8d052638bae1b2a1bdc37b0cf549861de87cca4bf0bac92ec5d71f41496e8859259a0523e1292bc66324ab0b848605253898a137a928c5d507d1493e2ea86caa49b41ac7c2524b85ea177c365524988ee047a923c0450ac6467a362d0910d89491616d80f324871ec47e39164a4831d743ad902b247f2054865523d81e60b7c3459068a47714e40a052398cb619e291bc217246b053c0d55233a0523e22918c5df03f91ea63d4877f06a548be34882b2a45b1c8c06a522b83e6096a914c6830cb61a7c33a85e50d55489e10b8ab2a44b3e143da87af0cf211648a851e980ce47a41ee5223837e0ad2910c0670215487e10b8338a3b703cc8ed521d8f021cf290dc37708f1472e05991caa1af435c33a520b8f5e1e1422d867d072202ac12f920a8de31bc43fc5219816642ac331845b102947c68f8810aa42f0dd40378fb4a42b1cc43fd5213a1021382908c62f0c99483e05c805ea41b1a44366520b807603a2904c0bb01d1481e1b683e8a40b014c05c80e4a407118c23b80e4a40311dc07351ff80ce043a3f1c7e3086d47f6036800ea2fb103c1de917ca3f73ec408347fd86ca1ff27cec40f1f3947e61ef80750bf918d61168634a3ef198c8b951858f0a1ebc8c251f59bf635ec0b28d62a3e709f407451f188ae0f6a8f7c2db01e645928aec0b922b947b62ef83e8a3d7170c1ef83dd08ae47a6257810aa3cf00b40d551e5869e18dc84151e388e60fc28f0c3090231477e1ac8fb6a3bb109c26183c90881440e8818436a3b70b7c89f51d9899e02bc33186f110321aaa8ebc3d9218e1aaa8eac0ad00ce033c8e9d0a1232d474620e91cf892e13aa8e6c36500ce46548cb471d8e3a10da8acc06522b146563c28390871f123431b8447069e0e4c8ca838ea193432422151cb81e645ba8e4c02900b9471e34191bb8cb646ea8e2c0ad0ffb019c3fe51c38d221b1a8e0c7910e5946fe34186aaa37b116433c51bb8b861aaa8dcc3bf0a2946de1ec91b5895a1aaa8d9c4b10d5946c638d91af9f8e4174865d0cb1efd46b624884f0a35714548d4c3c10b9e0fa28d3c683234b196c35551a3855a130a8d0d055219e3e228cfd18d202a44b28cec0fb023d466e1de85df07d946663c683dea32f1cac3c787fca2ff0b848bf9054a32b115c33980d4a3271a2c8c8c65b0d59463e31b913aa25b09ac896518d815e09ac06a518b8cb643028c4c56d230f1e9c3e451858c7e43b62b190eca30714d42dd5181877e130a402c0c5100945fe40c902b022145f62ec83ec8aeb131431f8f850aea10ca8bdd05f09c11f8e2b987b309c11e4e3c987e2a2f314bc8068f90a1ff0d9487f5177817a003a8bac65b22e71a0c356517189121392869c4651f6519561de83e88c9f195427e864ea06f120c31f84c9086e40dc2b9845921a545be34582db056145b625783daa2d7131431f84df0aea10da2dfc29109650dae2df836b0f511c7638e80cea2ab053c12d509da13a19d28a1c637088d44be0a781b0a21b1b8c389510b8c7e3e22861c0d5214241d2853d02909c9427622a838ca133158c33f50758f6a13927edcfc71f7f1ec427246fb8f0a1ebc2b1838d08aa19f204bc14f04a9013e0088097009e1b9c37d4fb786da0eaa7cdc0c5102300bc23c44458c6e02542224805817e003a3ffc26722191ff626691548feb) (ReplayFast.packedGroup 6 0x8c2c0857b212203b636385db0d91008e17a80231f421b2c5a6847723de425454340238b7a008c2ef8b76804747a454390951c060f3c95740038046263c1be800304ea008c59e929f015e097c2448f850f6a428406884310c4a197c3d7912d0abe1ec482e87591f8e454401d843501da0d44544916f06622c14105832f1b610d461be8275167a02bc12f91ef21962d3c5cc82eb05924a0410b8221048a050c2d081ac81db085c582820b1b49008e00184c50c4a0df4244827504be18fc94f8f850aea48943d887b30f6a0d3c01d8fc70f1a417481f87af213219e4914867f1662115459f855f075e4abc1f9909514ee25f48e2840b1665000e1be84891706131c270837d04ea2cd4057865f170622d445886250912132c12f87b10f6a1d643d790a1217a3e248968b650c7218f42b080d501a203b425683b7094e1e941b1802306d62e140018b71081647b2001c023002202bc45a88b107720eec3d387c500061d041a840ed86fa122431288b1116a2e0c13a8b350cbe02bc3d887b304be1ed43d790bd1f1218e431e912d0ac2428406a80d100221d6407684f70f4e1c4c3a0809f06a3022c3dd824481db10d45c1903f098e132c34285ad0d4a03b42128011013e1c643c083510f06101c4c3478398820f3c61f40ed85761e0c07681068c4b0df4244827524b22cd496587b50f5e3e24312912ca5972e0c263837d258f122427046258abe49645bf821d1706131c1be8275166a02bc32f848904be057431c863d258e2d9420c84e125961ed45c290a10da20354312803b07a60eba965c4c709c21ec482e8b6516fe22d445890ab0d061aac54085430ade3e8c3e38b710b8a13da963d2591706131c1be8275166a02bc244825f09c21ed485080d5008a261a92cc37d0912097c0ae84c51f0a1ecc3da85730f5e496431f8679086610dc33f84590cba0264963838507123dea963c51d258b15bc961c7c90ef60d4a92ccf850f6a1ebc3d8905d1f8e10841be8489099609d412f8b3d1722197c057912d0f4a4b1c961846308ca496454491ef21962d3c5cc869105d61b4436352c386c6157c26292c316da0dfc96252c79722131496392c988322db2963c3f3258b0e0c7bd52c3876600ec8a852599f1e42545a7913117310df6075827b04ea097c5098a0f141a280c50a837d0cbe18fc92c8678a5831a2c93f52b381f6046a957c46508ea0ec2926d24d22c91c0e3bd87029c5b074471652a388ca0eb294fd2591f114a360f8811ea517198c86047e3898a1f8a938d21d06a54996174811a817b02f47c75177817a3e0a8b7c0f5020d43be31b90f4a12f12f43645093815e02b453b4a8d815e2a327e1c0c122ed28f6240848b14792f3e173833c94c31b4c276846308ca425a378c6f10cf91f5617b86c68e53175c30e467b9726158c5b745538f5e19f2224c071023503ae13d84350892154c07587290902197c3ea825f0c9e298419886d30daa041c076867b099218fc34386790fde1fc482e903f22621a7c5c985b1160d19ee544867b1731298624084210cbe1f5412f84ef1f3e298426880b31c2e18fc5b6840d16f247bc1b28fc294c33e7c27784810842197c54489d714fa18fc057928f081a298453f867f099a0d9437847298faa10e43278b4f0c7e1ca43698e168e5329e45a78a0524ca2d42075c4350faa2a042a98449086a10e413d872906621b4c5c1810701da03ac50687e1170903ae0758bce8e533e7c5b284ed08f6154c2248435087209ec4c38b47141a01143944553970210d421c827b08922d343ea8a8701e6154c84986d3172e198c8b7509384f610d42248a13090610e45a687d504be3e7c7cbca871426154c7e08f9723dd41569388112889309d459d84350faa09d42248b348fab03d408383312519112621a827b04ea097c53b8a0308722cb42248f9f0da62cfc3f08b3c8893120422486d30daa2cfc59e8b390d06196c16f86ad219e4b0a224d28b253510e607c82c9020d10d621a90ef04ea10e453b827504f610e459a809504be2cdc501928b089110e613d87d521de09d482a809504be4a7c849843916f9424e32f827b04be4a745c58b4f2126285294fca8125322a2294dc64f1c2d41fe059907f22c910d621a82f5253547561b291d4a53710d43698217020a0cf2877c27b21de10d294cc65f25394a4e0e081f10d1e1b323eac275167641545a6843504f6025412f87d521df4a7c84a47d58aa6284c5c08a8701e60b6c8498b890da63e7c3ea872b02191f56509848321423f040694435a0aa025413d827504be4a8c21a827520aa09ec04a825f0faa2e0c5a790ef090210845cc8b3d142a133c89880af102a1ebc850845b0cfa034c1c1904d16d943be32f865b17651f5604a827b04ea097c949865b253a1f54877848f141943be12f80952526196c94e8b35253228323eac25f012a196c94e87d4886b09d482a827b012a097c1be8435165a197c5a7929b0fab41545a3443584ea09ec04a825f06fa1f545c18b8b0842132c2628b3d0cbe4acc0578b990d160b74898927f102620541f985730f5e428422d84350cfa034c1c1834f0abe00ec1d78b6c8fab09d413d809506fa097c949865b21de131c9578b3504be025413a827b06fa4a4c87784c70fa943be32d8b37226220543d786791de318fc5be43a59de20e9459f4ef19d822d4416d8a8a9d83))) (q (q (ReplayFast.packedGroup 6 0x4aa484c834f012a450a3fec275021209ec3128a0321260e4c05e80410006097c3aac4931132226c243901b012a13dc85087b5189a0fcc2724625858a0cd4198832b072602f4020800304be231c3128a8d0cbe1ff48f78f7f0166121c5b68b43098e1d5427046258bc6368c16d86250dad1a663d790a10d31189632f8f7f1f2e2a345a186910c493e5e32f8f7f151a2db27bfc4870802429c85e4a8d892610fc80d8637012a176a312cc391b42109c54686251b553dee091812704892a3624384c70d3a48ca463c0410cbe0b141c980bd090e000c13d825f142a131c461c4e10f6a1ebc33c90bf0c6e10fc50447fd890e1cac7e387af0f6219f42fb84e4858b0e4c05e8041090e042413d827504be0b145018b3921261b4459e8b3f098e1f842708b2d0eab1ed485086eb09ed0b16243865f058a28443688a1524aa285a162c0b3090e097c1628b91098e13843d887b51f8e42848f784f70dd62d2a162c0b30cbe0cc4243825f061e1b443fe8b9905c249048e592bd04862d3c21c82c5012a1d942ed907f0eaa18a407782288ffb02cc24384c709c21ec43da8fc720ba42848f790ab09ee1bac5a84041872602f413d827514262cec24480410ffa2e3c3688b9524ae2e5a3fec393017a09ec509848904ea04245468b3b04be26347be87b10f6a3f1c85091ef01a22d34375c095087116b626384de80830e4c05e827b1426122413a8109151a230c4638b3b000610bc12f898d18921ff47bf85ad094a03c407784df1ef61ed4020803d21421bac0688715013d3dfe24984890e5642840688095203516b68f78f7f22ca042c5a68b97059a019c2d647fd942612240848fc11ef60354252871b0ffa3f1c1669164989b124c1ac901b014a003c02b8371075931261f9840708060ff45c78b6b16ee31062c1849323bd1ff64c68a8714262dac7e0848d01aa3e5c38d8b4d1f8e1e347bf87fd172e16b62d68b76987f1cb43c8872b09a2019c1b2845b094e0f6a2d6c5df1f4113de24780d08727000c248827b04ea097c27686d30daa0e4c2d68a11171e2e445c988c1117e02bc2478683187e2a1485584f7234116b612f827504f6000c24884ed0da61b541c985ad172e285c4c8848f248e41345b745ad84be09d413d8003092213b436986d507260cd419585ad119223144c68c3f150e0b846d1820b160530fe24884ed065603aa2d6c0031f96097c13d849109da0cac36986d504ea0e4c20685ac8e33123c92345ad9f960fcc38c904d0b591a6624786991f111c6633190bf0fde1e3482e871916f2170c1b291b6916b12b41ec4719a38e42ac45688af01d629fa2d6c66309222db45048b63015e123c2e191c70b5a13de40a8637214213da1c9ca0316762cf459c8b3f0cb60e4c38c8b328deb41345984393891e12447e583f3082225f459880450ac642fc37a87f7012a3eec220834f07251c6632d91c7102a1ebc82690bf16611c4e08e84bf08ea0fc234cd18f01a1176e32f92948af318c47fc40bd800609ec13a8b89042e15e44c480bd0662283c59b88bd1176097c5c58713091e22f445d85db170e0b245a487e101e60b6c5c6907f012a15ea2edc8b51b6102f605e8b8a89ef44ec06840bd931215e410b8275166e0cf427b8da10d321c6405e85da8e3309d459b82170af2262427b8da1067a1c642edca830bb62e343688b87116b082c57f471989ee1a6445e88bb084a3e3a34cc5791ba6085c6d0833d04ea2cdc5a482dd05b62e3454186d122ee2e1c1178db504820a4c6bb8d8b032207ac6ec85ed1bb913de4c48579042e09d459b88bd1176000c13d869909ee2d2416d871289ef283c59b80af1712197c247825f0e3210e404a80d121ea1c6c37c86370d3a1fec841912d079e10fc1e98dfd16ce313462484f68f07193429d84408e330cf4247846509263e3c5b38a83248e176c5c386d117191a662bc8217067a09ec5078275166e2e2412f8719169202bc32f848f0872025406890f50e361a643ac905d04861ab4110928117191c664c48579171209d459b865f04f6283c24780030d0e1c645b38045248e46345c3871b0da241743568b8c8e3322f445d825f09261b14389c0eb150510d68fe84348d8b197c24791ef01e61cac83f87af012a4322312c0f91ff5176e1708da31ba62bfc0e781d31abe48ec6f445ad8d06160633c90cf0d5515ee2eb86cb0d92118c3348441088614ec848457984ea2cdc5c4865f05e60bd41738a83171a472c5a445618926406a27bc37f0f4910d68bb842502390df684686ca81d713dc7c1400381d6000c1be8b7d04ea2cdc5c48b8b0c7e158454184351f121fbc7e391ef08722d222b0c0eb000610d41be8b8916fa09d459b8b8b099218fc7c487f1207e45bc21c82bb16920dae34386a280470aec8b7400386fa09d4244800316762e540118b970cc60dac860827516760b3416e92a716990dae0018b8104ea2cec5ca8023172e41845438435066245ba011c37d04ea000c59d8b81086a008c19586d1171e0dac203898c86d7131446288c90912137c3d88fc706d62a1c84a84f7a2ee1096060800e86d747bc21c8b4c8047000c011898c86a317541de862307d215e42bf84730d89008e26b80030046101c20183fd171e2dac9308b7680470df40018b81098a09d459d80af118a2324244827b04be3dec929803b1f821ec47e3878d05ea) (ReplayFast.packedGroup 6 0x128c25890a4a3db0b8416f8b08a3bf0b9c8034c819902318a61dcc3b189e075461651cb825e04b415b51c5987230ec0e78c2c8f77048c3dd4ffd9ffa04d2640cc71039e32028dbc12d03821434007518f985a30e40e18c34a30f30b462781d1187145963148228a27703cc89f419f8a66067c09f4193832644ea8a8c4d709a6186c36e51478aaa183480951438aaa056a612c02d005207e23a4c06718491cde80187490e6e04da89dc555221b00b40ad50cf815a451a2dac58f0b69432e1eb8f92a193198c8e550bd9ffa424a0a9c153035516fe14785bea157131c91e50a7804241fa84cc5430add424e012907ea10b00940a446e98dd2052283fc54b029141e60128547029141d623e9252a0c305242b78f7f8f5a1d123a7c49909d908560128547042a1d3c0a44f5786ca0fd41ed4ee18932039a765c0712201174e2e9837307d13ace1de840f0b720d7c1ea4e9d86c616f41f84e878746399629883608b5b12142d64e53890a13922c0c65b0b0139360538440998b39347298e2102d63312726ce4d02c205dc6674e4d99d6058c7434e398fbe1eda665c3790b0932fe5628563157d0e0e1c1817502d205fc65d4383870605ec0b28cca87070e0c65f4b1996323afc72d81c31ddd2c6658c81c5039e38c258cce4503923aa255bcab316322adc5934dbb9ab235cc0b28dba9c4f24842b189049c331c443de4c4988fa49f2463c565167113c620684f09187000c14047fd80820a023eacb4d05b62a1a394c2931b35176e7658efb0386071c732923b1ead174695a867c887b014c0074425842e0cfa1c9c1cb1a990e0e0b78e1886a3065c09c432b86560d4477081c31c990d460e381cb1c710cae7598e9d03a2389a05ec49109d901061c1827b017a0cac02089d71086210407540bd808209ec1c189d70ba2285c17b8393017a28542638a1304ea280c32f848710862104001825f0bb6284410e84250afe0d4426f87b50f5e19e431b87290a6e10f22edc4c7090e230a2e8c27b0706284c1c980bd142a09d4501865f090e097c34185d10f621ed482e87af0d5619f410b85db1422471c85f85eb0bda282c504840b1e0d176e1c1827b04ea280c509865f072602f450a86830ba21ec482e86ad042e097c24387b50f5e19f42af82cd0d5616f43d9903f098e18742d586a505760cf22e8c38304f628541c980bd098e284c2e6c48709c110f6841846320f5109621286c90d9619a484844258b9a174484690910fa90e0e1c980bd09120104001827504be0e0c1a484251676226453b80f512fa231c27287b10f6a417485085db015610f2212c393017a0104001827504be10943fe8944884b02bc001838306920e4c05e848904be03d421288c5131a312427287b5214210f60688095020e0c8c075442580060e0c21e80af072602f4244825f0d321ed42708425098e263a21ec0f508ca10f47c18323020d10961c980bd0c4a122427084c716da000c12f8a8c87070e4c05e8041000609d412f8383084a1ff654387fd14ed10960018393017a0e0c12f8f7f084a406e2328f9785e63e0a7bfc003072602f41c1848904ea097c59d88c709ca1ec43da905d2142176c23280ab210a11022edcf83212a3e3c1668b3f23262cb2212c0af0912110484180950c6e03442ed90a1189241d21c1c041000609d41c184412106029431b897d131a251441188251f121fbc82e8425212a3e3c4c8913112fd322628085130c99313627f85110c991fd634387f48707263413a8003008211944be8493072602f424484cb04be25144c18f8301ea42547c783230656041c4c8897f012a44c41c188149883041422343838cbe02bc3d790a1225a034c1c483831912116a463c3f3080e100c1fe8b391662310459947fd8c4a2a3453e46258912100c02284e5214646322bdd1870add06b6095812903590b16543865f14ed01061c980bd04be01042438625016615ec26382c50ffa13843d887b51f8e428427b80950eaa47bc21c8b508ffb0b141c980bd0082189413d8755142d0b163fe827b058a28441c980bd0af6131c02086250cbe121c001825f11850b161628003085e0e4c05e84cb0082121c312865f0166097c2bd84c709c21ed485080d50f623f1c3ac8f7b09ee03c416687fd23de1a6423184930d8e1a445a58f7f16851ff61c980bd0af6131c0208625058a121c001825f043a231c26f87fd04be01041c980bd0af6121c31284c704f60b1410e88c709be1ec47e391ef24be2812463c3f30cbe121c27087b50f5e19f42af85d70c450d46420884306a2282c1fe89368ffb197c05987b10eb23dec3da90a11f8e121c265842f0d3213dc06a846320f203c21a8c40f06a115ee1c980bd0082189413d8a150eaa2e6416284870006097c7cb8b910ffa2db42bd84e50806263a2bdc8cd11a202cc2bd47fd84be000c020862504f62a3450a457b8f621ed47e390a123de13dc5a7809505d615ea3aac0b30cbe121c17092a5068f49b427040f1802244fc08884ab01e203bc00f845b013e0d1c8864625808204241c980bd000609ec13a825f1406424c3128755166118961c980bd04f609d450181092126010424386250f6a13842638b3c8c4b09ec13a8a03072602f4243825f21420354022897c858b0e4c05e8041090e000c13d827504be0b143128a030ffa2cc437dc4010ac613943da87af0df6)) (q (ReplayFast.packedGroup 6 0x19ac18386caa74f070c73053a584ca4a729d1c65f04ca19e29d0c52d0b094e7e13280b3204d495613887af21421d6c8968f8924aa157412182470c52022c1148fd70f754e7631f86a2a13f1db4258909ea1f31b1c87c86cc81e309c4056848f09a2196c16c86830d5a4c5c40a88190fde1c6c81586790aba034431f80f0a62f3f1c82e9316a7371dfc1aa40bf8cd6175c0a786cd0d1a02fa806c4f920194e66402937aa72f09c49914f2f8ab6056a74cce731e5e058474c466f8a0e144433792fe9f171444286834d1f15142628085090b094e5627f85070b094e4e2a88584a72309dc99d538f8c7e2e120d5c5010a1204ac09485850355440e2409102a71b3bc470b5155a2aa028c0a7938b84b609543338234a2ab02ec9009154a70b15949c2538980c232e29c3c26b16794e1632d868b05be44aa9c1c4fb0a06161a9c0c6790fde3f1c82e91b3227d0e9e1d3858aa6ff13ec27e8696a1e7023c11a40d3891e43cc069537d815a2d3c8b48b9881a7123c05680d2a6f70dc47f653799f9a130a9bbc1cf1cf14dd67c49373a42a47ba567c05d005207f24f7c9ef04e609ac5675371a5a220229b0c5e326c1439e24090e6a6df000c9b3536d81f21a4415a43b186e20ec29b5c0ff09854da650b826b167d4d9e10b8336943f09cc4f949ef93de09a450f536586e2015c1d850f5815a43d2805c4fb20150f6e03383daa6c700a402d53618aca32fa5d7c65f175d4d469a88a0ea6bf053c05fc25504b602fc11a535d82aa096a9adc0ad24414d66343868317a94d5e33586caa6ab117c26153538d1e0702601c4810916300a1d9c37107654aa636892a8a6a309cc561534f8a6a192a91fc72b247d4d367638eb1039e38da9a5c37507e14d2632d9326a68f13541b68fec8f071e0c22153458c9e373a8f3d1e7036543ee0a790fb03f94d0e31f8b46a25f157c897506fa0de498a9a0c63f16690ce617883389fab118c7ea51e7a3ce017275cceb91dad4cf6166933ca67f0b7c8c9533d84360cda99dc2ed066d49ce17886d124e54bae20992ea975f196c5d7408d811a3e0a97ec2ef16713e660518f9925f94ce633582f1017609dc07180e709360cdc12d818b005a017a56dc6b703f9258e4b1804515b54cde31f8b7ea66b02b4891422da422193411682b2a463053c10b9230a66718dc974c49525d144be13a912ea663123c06a867d0076157c0d8532f942209ac59c532da24a428c963532b88c611949234803900619da994c27114114c9e0569104a64b158c2b2895aa6470afc8125109a2121a82821c4970822410a990c2d9101e113c54e53199f8e417498c531f85b2409c258904aa63b03cc16890dca6370294007480f8cb60b6418f90dd0ed612c4407531985b24c5e8c884b1227d4c56169902325b54c4e15f82bd16093e5616880ad22763e542ae53119f8e417408784b123214c3e24782710cf9433e24790cea61b19d4985c8030d3d4c26096800ea60f175c18381fca60b02a40834eab9c8e1e6475553038cbe196c5d14c8f96be18fc5ab4c8b98ee322c2f68c8e9d733ae43398edca6033de40e052ff869610a423c41ad8a0214242c281aca5fb078c0ef86cca2bb11948ae52fb83b2075c12d52f9816a024a900c46324014bde25d8fb108f214241bb511f88c2447a97ac37100714bce014805ea5e30c043dc90f924194bbe24d80e501ce016413e52ed9fda126c72680a7072e039233bc677089a19fa975c5d9240d2196183866b017609e48aa486390c62194007487190e221cc00740558172015407252e9814e110a973c66b0cca08ca972c497082213aa971c11d25c31194275519f88c213aa060c207057a0c62046c0c1011a003a4f6c5650ac627b210ac1690429448e2479122a31b123c8cf517f816645fa3ccc1c30f3115d623e8574a25b123c896462b891e4632211c4230c5549a6341905aa3c3062c9344a3d891e28f23e6c0c323c104ce26b87cc82430484099479b899e1e6a96fc0b71f1d4b762488440a5b71a2c16991909dc309dc05d8ee0a5b3170c45a86aea0d31a0c16c9068a5af1cbc08752d587de0dd400752d389ba10043db92d18fbe17fa19cc6d1067141be3348665212241bc3644fed884e3fb2228cfc709a21a1c81e80f308a212ca878c65b21e2407a952c3490a2213fc9525089a1120c441898d9ea59f3b4c78181c51e854b361738336a59722dc31f88d0a5734ae440552b5859203e4175922e9ed316143e08f68a28b0d241a691449c4712448414ccf8c7e3dc2447c88f112e170c4484cc9999e33240b7817b1c454aa617a833ea54f0d2428884ff092a4a9632690829f171a5c2614f5d88fe122c48c4e9b9eb63c042f48f5c9c8b13fc288850d0a0e3e2a713c65b258138860cb813e9a0b21442b18848999f341474d81631ce91f06713891e87070e0c72287c11c4205cc667529f85be4a56356927d88b20432153c2a7098549b69308eb903a23a7a930c1c303963b9a7c6c49b06920d2c2c18f8ca4b3135c214834b23ff19ac92c4e8385be47fa726c4951c9939161c18ce31c8a058c741525f833204ea92cc0bb08f13126624810ca4af030c12d525584e213da7dbc4131f6d494e2de855f0c39491e0a782f904b51a9e10592408d431a8425186a6a48316c42fd516b890e45aa362c2db04d61b12919d05f226148a67ed8110a44b) (ReplayFast.packedGroup 6 0x1bc23e8d04d1f9602f41f986cf081a1f4431ac0f3057e156459c897d0c6a2cca3e8cb43168a2cb4a05897e8ab3099482343cd86ee153c1e6904d0fa218fc5a38b65272e283424c874f09d60fcc20686cf0ab20c1c432858b1bcd1f461bb854f079a193c385c3071bd916a6206919f0ca90f361bb854f1f9616a431b8e23079a0c3c1838de90d3a1bd61658dd28b5302f43678fcb07e60ddc2a7904d081a16a231ac21300ce4b5a2d4c377060e37b48068f911bce15645a18b6916c6260c07982bf26c2505c43293288a9f0b3416893eb0cd641349d78b431696153c7e5864f168e16a431f8e008b5310144bf454f87e610344bf8b4504264ed40338a050e160f9e4328aba86ef0f9c1bb86a9061e0c049788def0cd6199435d86e11bd617746f6863f0b524e349a093f7090e153a2d4c3011bda37bc35d866b08c61a44841834906be18d413286731132379c846860d0b5118d63358301061e3714974827e8bbb178c327864d085e145c2dc835f0a7a14bc6f48de31abe379c2c7801b0a8617241ab877b0fa5153e9f6875d05764f8a1bbd04d0a9e18fc1bb83e70d22135c9e683010bba4cdc9a08b6527ee197c85f87fb0eea25d418f45dd987a18dc8cc45b7881a13aa2a7c37707ce4f341808ded189a193c806900b1f960fcc826840d1f22379c2db88a916d2153c9068deb211a179429a8de88b6f158c59c8b752816262a1bbc5b705fa0dda2dbc3e705fa37b43278fcb07e64034335920d2782177c8268f911bce153c2acc5630ad244242ac454f96d22d8c4c1821300ce368c0f38d1687cf1a4418782cd05aa0f9c2a7863720324d0444d889925e2118c332866921060d7c07690730a2a16dc370454f87ce0b54187854f166e121c263941125e21ecc3da86570ae61ebc33c825f04e2280c900809521ce029c59a454f9f360f9e16a869109ae153c31b83e727624d021f3c2cd0a9e0dde34886370cd618d490693c10c7e135c2ee85df209a1f4437a856327ce126405d886524b2162c623847906ee0f9c0038d1b20e619fc5b88067130d4f9e82687d10bbe4f9c5068b71130e0fdc9da53e78d22135c9d8c42723333f2c71183c301f2130a37ac637118222fc37a93ca8fa322a44558b650deb41cc33fc35f1c45153e16a82cd0dea0de4245854f279a2ce42b1867f04be09c418a8a03093213ac4be83f3081a2ccc1b280670f2616f490684770cae03a433a803b27621fda33fd3cd16720c3c33f87f70fbe1f4413f849909d625f41f982130bfe16c457947d19b9e45e46e5454f8dea0b342a7825f04de09c418a866b241a16f49e083790bbe15642b187d1093202ec432916781d2096c0aa805e8fa3282c1fb83650bfa24dc3ec80672331156656288651421153e07c82cd0cd6483434885df0a9e0aec16183130fa20ad457d896b03ba4f9a2a7c2cd0d2219ac90685df0bba03e437a93c106f2135c18794050c9e314c6ef84c30ab2158c704858b0b0a219427e854f078e459a2acd3c106f22dd42ac8a1113160fe48844559893204142ac510993164ed45ba46f585aa1bd4884826f209a4ca44328abea2134f048268b6915f20b0c2d882092211505e109806706421dac3b78fc70f5e46f40855399a7324c6a3aec65f01661d722dbc5b70b530efc0df85a88ebb090c3ae90812056505aa0cd3a30fde1fe47e39081282f3e1ca0ac4a509c1504e32784bd24220d7c29a83d4a2cf459c7005411898e1382a07c4c7256f121c95b53b78bae4edaa06c21306ca019c3c9c5fd0f260f7a2a7c5e31b9e3824142854f03464e846d785f51c1d502e033848b0cbe0b540598c3f02214ed605693b4a813444c3fd54078d9e4a3a49dc93b07fe101451d493b92760fdc49e540589ae109c34880f909860f1c7e551bd889e46f2a01c20924814f4e9e99026a8032d245a884870cb60b64860512585760c3c16693eb062219ac87c84c120ae041c502809522494ffe3f481ba8aa711642a953fb861e4fea10ac65f04ca0b5405982470cfa0c7c10a8110a7fb1f7c40453d38ede113c9e9438d8ac6122c3d7838d08aa42fa9fdc2cd21f13e6e18790188ab3315462980bb05fa19ac072920d08f23e6c2ac85df06ed4fe632d82d90d06412a9fbc26516694fd6132827114054fce16890e4a7e309bc9f7c20d063d4fb6243826525094fae16882d5165925d6109820912e94fa61378ac0a7cf019c68853e5857e25fa9f1c22125014f864328ac2a7bf0be40a7821903f94f76106856926410dbe336836e95a309bc1328ad0a7b719ac17e920c8f3f122c3cf538d96fa18fc5c5509d8c9e4e323cfc4330f3e15cc7dd87f121392a6e54d8678a7b3084c19053d7876a130a9eac2d922e94f4e3d791bca7a3158c89653cf8c7e261a9e6c6cf24bb0c0492e44438922110a9e5d3371721442688483209fe70d2c7f953c9840e0c841618b9892bf257c31f8966a78f09ac59753c58e1202129e1c70901054f0636790e2a77f196c98f51e583460a121c6c7af0f0a19fc8f2838ca77b09c405693bc981726f41098c0aa77b197c16a93bba4aa4ee63b7831ea76f19ac18386cca76b0114033836523a615729d9c66b060e498a9d8c70d01094e06138848f0cb60b649c053af8d9e498a9d6c271264625fa9d5c06501051e1e86787870e414dee402866b26f5405624780450ac6035480a8676a753)))) (q (q (q (ReplayFast.packedGroup 6 0x47c61fe80670f1a3f1c25884ad23e1505e1de92eaa187100c02290c2a3d7019c8f54fbd8a0a00ec7de50ef8ac210fc04a90ee8df7121c37d54058c6e111c1e983cf1e921a747b151e9a80a47a2a0ac77b0f9147a61fe91e88ec71d8c3a0540d80ce502a918c2f1246143b602290eca81747a4a02c45707bd50062d8820b0bfd436686c8674a7af18fc33a52938bbe487e1de840b240d46a694981f6a16b0bb490f4f9d808a0212759ceb327ad16e620783bd0ba613541b691a9216a16e41ad8f9ca16b14541da90b4a7ff19ac17886caa4a3019c8f8524f8cd60bc4927422b877a103c9284133877a04ca049c22b012533fe67f8e6b02c63a52969c56325a54fee14b8812a1af435c21b53f98172003a1b9c37308f1413e17c904ea47f09ac34c923e8ec3053c0d442978ec20a5a7d4c5091f51472e07c91caa7ef281c1398abca7e7072c6c553e99ada057c6c153e78026149409a53c9a7923742510c26504e228829f1cf8516fd4f76104831ca7ab1f9418e53d3836206a42bf8140a79336c418b8de0a78314fc1b052138ed21d122a9c5530635409e90987728aa7409c2a9876ea257196c89553b584de09c44f44f91890e3e429d8c0b305aa04427c8c76b0ee641748408f909c7338e42fe53af84fe37429b8c6370885059e0b390a6a66f0c4418a8da0a65b4c6c7e95319a112374a157c12f025a0aba018c03102b54c3629b853521054c1e36d8dd08f2b1e54398810aa5db4e842969198a5131a0c32d930c8de3123c135865f0de149e616d909ca333140c2dd50f9a1f21fe2892c8150f5e19d2884d175207340e445850f9a102311a873c50f0b75437616086a4a14b0b3415d8336a13b131c8525091898e4cb282cc029001d411e2409278a0774dc4350500d8b7a16a27cdc01302693e4695f91909d070b5405990dc8fcf191c3f3856e9bd7053c9834de789921d7e31f90708b234f4c18d40b18162121ca0887bd0eea1ed43d787b10eb23f1c32f826505aa02cc3ae94191f0e091c33e831f022218e407780250a8e05a42acc2291fae0522058c5590161114631f8dce86bf0d7c22340b1890e50443de87750f6640fc3d8875f1f8e131c07982d1057e02c214ac691276d02c6343907108a240f414b810f063a0a5435286390b2202c40318227038e4ffa6f1c41b09d537260798e8298a30b0c103831c8e5f446419044f78426019c16892d6821b1cbc0864377829e19ac183825a81e30ddc18780f117320b6427b86db171637bc3aa8b3d18a22e0c26287d705f22d3a628c0f106ee2e6427b8b8b0eaa2cf445c8a1518a2097c8754c5181e20ddc5cc84f717161d5459e88b9142a02ec16c830f0db637bc62d8dd104f2093c56492ed131e4f745b648b9890e0b6432d80ad263248943e8c7b1282a0ac227bc0f106ee0c3c27b8975142913de078904d16da122c1bb8b9905b209c4056931922d22d3c07c905881e30ddc18784f727aa206484087d10db6311c84e93d51032420462388b901e2283c628825f04ca43ac59b4c51a7aa20648408c47117203c4507881b0eea4fe49f982bb280203e482b4c47890e50423e8c4f706ee0c3c4ba87d09163132487347d185b2196c1bb830f0fa222c4264863f20764e0416189f2916322c40788a0c89ef0ddc187899118a21b6c5c68c47090e50443da90a109ee285c6e4825f04ca43ac59f4dc986ee26446288b8d090e50443de877527922c1a27bc271015a157427b8045012a15845b74c5186ee2644187904d0fa22dbc327938f188e1b6420d8e0107f21f4c5bd4c478c9e4e3c70b4c3d86b239324bac4990e9e1c2e38584ea8fa717642d447d19f9602f4385c41b0db11bd623384c28c6b122c2b1836508421bc21e6d13d0ced0e06264907086ef0ddc1e68b3d04ca0e045c582d5090e1d7411093ed26262d3c15d85dd86024a021c0c377079a2cf405982650cbe0c3c268904d16da122c2ee8fcb09de13ac5c186cf093210845c88a1504fe158c8c68dc907021bc22eec3f3081a263ca058b78879b0ddc1e68f9b169e4c4c18783cd06ee3e6c5a782d10bb90f9e1389024879b0ddc1e68b4f05a241345b6866b060e4ebc5c885631bce162c4328a1504e24c4c81243cd86ee41345b6866b05fa4f049068b910b7a158c1e684eb093228541f385df16f10f9e5b68b9107ee4ed44c743cd87e610344c7940d16f10dde1bb83cd07ce18d437a82bf0d0e156459b9341205d1bd65a48b47165a121c31f94188c6b18d415f8687272e15645018b37266640ba31acb49165a4fb41618af487cf0f341f3864f0c6a4e5c16880f30e1618fc7788a0d098e1f9443293e927e518d61f3864f06ee0f343358b49168e121c26394110c7e1ecc2b9903f086e025431a93fb0e1518d634084c125110f9e1f382bf05a20ddc18785dd860e1bd21f3c377079a18d45a4848728221f443da8785113a227c33586a9061e0c1c87c85d7097a1a346f585dd087e0f9c5a147d1861e1b841838dee8c6b0ddc1e68b49090e50443da90a10f0a227444f866b061e4fec34084bd224a40bc31b843f168618d41f3c3e7168a3acc20785d321210f9e1fa897f276a445c1f38a048c6b1b842a7c2cb1bc10f361bb854f079a1f4432786350c7e4d045a393f7208d18d68268e171bda314436786bf0b5218d42688b4b16862d14596856309160d9432f82650166) (ReplayFast.packedGroup 6 0x347431481df03ae078c6f48d951c1a16540dec063052606f43f482288a0b155480285870c2e38421b7cd7f0a5a183c8cc9472851b064404e828d1aee0cbc6c18617043d0a3609d8d53002e51dc2c58379051a145c298852f0a5a35e46c08d7f08620dbc90e835486df075409b428d985e30c41468d83066a185c142858b0b0e02ec24d836e851b51d413e422785120a346c6415b8a0a08ca04ec1910276027201acfeb02b600d423c409d9a82355c00b8d710aaa30e461b946f0322027411c8251049240446ce8da5011614ac3ab8daf0a5e16241bc83530ef21d4411386270c991d5e045869ba0061d5c2e8c77f1fc502766a080170aaa30e461b825f0abe3fac0c9815b050232940028035018e015423c90110b12126424a8da509fa145c297852d046636bc6d58d9d086202745be8b81166a2d9434d865f070e1742a37c19108c611dca3c825328de0394140539b8e7610c49cd547b83aa35dc197821ea8f306446b89475043e35c4a3bc6171b0551d619a8d82a8e7183c8094191834606446b850bda17a04d2a38c1cb026d0ca612781a7065209f22dac5e70b6951be1298192a6c74d8c014915f00e551b607083a900c1400e31482268e9714a400b81348e0b018c80180690e0a1d2aa35c51f026951a60b08134a8cf37846f783251b615196260811ea8c7098c87251b184c646c2862c48d21894e26022938888930bcc22452ad812a4ab2a30c0c300e204729e1c067281a4f0a907c0e7241e038a394c0a708711bbe6f787291b81191e307858a813b022c2188629013a1bbc323545f8bda17cc7b9528d8d221b5a560cac9158e2b14565879b158149462e194448ba3121c2e84e199c32020a0bed25102f9470e18180fb23863e8423b928ca8bb12042438b7ca523196c9484db39b8a36241498db2a8b7121c2b184dd205219d2a2cc89b113247f265fd361197e15a45b45457a8ae3c342f58f06a8af17bc2f68f5ea8ab431c1ef411381e602cc16d8112a8a714642a3838b0be215baa28c51d0f76513e1a9877b0e81513629587350269115e227845707210326246845701920e42a25c5a50381512626c80f50ab1417ea23905f25b5511e24384e4a88b1e3482e83dca70318fc9c05443891e09c433c5371812a4dc2a19c6d3017943ae13b90eaa063457c8b78323206105f66ab8d5b02fa359208dc0f502354946928817502e2372a928cda902f2367a90dcd6b1a7610c46b0455b8ab6486a8dac30f27ea3e027cec663048d1ff63c68fc724a11e562018f9c8d671ff413f44b185d203aa1eec3df07ba11548da44af8f62417496d87b50cb602bc16b925487c30ff4a0687b128661e52087c111021e115c22c84af09620f8486386b2a88337446cf83331b8550fe16b90db24d1439616790e4a87b170c706543b84264454943513f85a203cc2438f95227e15147e3807b1f7d41ae8f7906b188d50e604a80cb071d50de07982d1021d0f6e16883daa81b1e347e3940c8f2b138c27284a10f2950d626384e2a817019c7e3878d1dea0b3436585bd281550be1fe83db9dea1ec41ed5425898e43727edcfdb2275230e461827ea55b11f4956529f88fa5092601c4871805015624d8054a417122c905469984d61a621bdc48d06f547e61ff91f8a30b11fc8c25069898e41a2546c26b151930fe1fc8c3ea433133c90c471d89061c728e0d1e30d95407e252901e889703cc82e8fc70d164a7a1edc06707fa50bc27284a50942112c08791c107b51e562278794a8671294271479580ce1e541ee51e98bbe50b237ac06707fa50bc27182cd0f621b347e3878d0b7a47a22eac5d50de940d616c9034a8630ff477a4e538806394aa17c3fd09c63bd43d8542d8602483293ecfc720ba1abc35884b124f950ae16c876b0ee61fcc82e9081257e114a1afcab506be0502a0cc6830d494f76216842b04654f1e16193dc84c3098418f52d98d62115496c5241a102504238dc71b21423f1c3da9240a6973e940f3921ea4cf0ef49a54f8780863e1a920d2c7094a44fa912c489015a0b843318347244a1294158516d891242423b2cb9514261d9459d4f8784ce03527a8c06722fd3bd63c68fc700ce0444087845722d91f9e05681108fa31224a084765898e12241a346f589aa0ef420786f50ca91d7604a8fd28eb74f1c5034577a44a02b4243865b262e1f42077c57d0aed02c605880ee8e5718dc9748c8e8aef15dc28a47278b7a4902374c26505aa0c7a2acc42924cd151605682712639127e103808287db101c272437f9ea23b140e38ef4842b13fc2888650841f131c80f4203877a0fb2058c265090e02cc16a87f3063e4fb4058865f041e082410184e109ca12942fb87271f0d080e32f80b30f621ed47e387590f5e47bc08882470cfa0b1c01285470dd21d92077c4872832099416a875d0c5202cc3f9831f0162197c26880ef09c23e1427284a5093e3e1c39587af0eb6116c33e824706fe146c2a281690fcd03be13282d5063e197c05987b10f6a3f1c3ac87af23de3e1c0888215048e19f407780250406151c2ac54298d0e131ca0894279f5a1a929a0d341167950962628432a1bb1a1c2d890dca8470c4477b542189b64bc2a0fc207041a2acaa0ec20705860c82a0dc58307554df69528493115549ae1de926a9d671aa49be45d3884e13541de840f0ba63aca87ec4d521f9)) (q (ReplayFast.packedGroup 6 0x1ae42614053893218dc97487e9058a069c01982010e9e1b4c3678399082e10342828a8700a603e461886bc86c70afc5ca40538d7e014c1e3821f262621945a680d989ae1a4456d84c280a718dc97487e911921fac10083f309ae1af4348821f0a120c0443280db15b6130c1db83bf07860f1482280d900a603a412f8195064215043b58771211a1e343ef920d08f216f41b183d90bf6305c2d88b1e8d7b2ddc5a6806705a203cc96b45098a12162a1f1cc4f0c9d0b1616280f50d7a00cc3a786d30d9e126407f8d4507c50b1624c874f07321b3c36980330d7e069c35e82c48a1314240d181a51853457407442c5843e1414053809510ca0b1256dc3010d2211a49ee920d03ba0ae206dc12f025a0ae206cc0db01b23ea48ae46bf87c6041c2358de88d7b03c40d343e387c6087a35dc0b326390f8e07281a101cd07e62158234835702dc7d941a7a09a1d3c3698b5d0e9e1b3c36983990066069c5ad83f30356219410f41ad8176459a0d5c72b16be2cbc100865f16a6158c33a87f70fbe17fc2d88af6834f12042458c4f17b900ce0d380330e9e1b4c367850516b635341058af6834f141401981a70e9e1b4c1098d4c834f14143a786cf031f2e3c0788a848173081c4184037912603c442c40338732069c0198e5d078e00cc0c780ff09ae313c6a7874f1b7a35cc35b81f9208900ce0c780ff0932135c3a7839901720f1c0198c371f4e130c6df803715b500ce0198c8e834f063c07f84990e9e1b4c35d8399034e02e4029837501d209e461b8fa707c630a401c41a7989e353c1cc8411031e35cc3a786cf0d76069c0d69044834f037c0d59044831f12646278d4f1ae61d3c36787eb0d760e649028e2b01ca039c02c81a7031e09e4750840d0da6135c1e386bd0d7e03e407b92f7236e367235fc1071bd20b2c83b842d27ba4c2415c46bd89ae1afc35e86b925ee130c2338e3c9d430e642068e5d8a0a01ca71ecfa707a231cc63c85e518ed38ae35d8c4f1a9e35cc3a786cf016a41340d580dd035937a626b83c720ee130a6dfc4d70d7235226decc370985367635e81f49af3309c5444d73a59623226a7c64f1b5d0b1653b82c515122a1c9d28a809a9b260469e89449a930f1c261404d8f021bfc02646bb8e9e1b3c826858b09321aec3699121014e193c6d787eb1b52162c65f8ac716d6159c6d446bba09a1aea6a2c85d10c202d26a1c4d723fd34f6078898c9a2f159c4dd4d138172204235dc74f09324bcc02f80b9005e00b426b8c370d7611e2685c56716d5323e61b8fa698ab13e48cc46bb8d7a1aec0fe47e9931a1fa44c34c53991e2d72627c399079e3932294c5291f3507e6095812d03f130c65ca8c2f857e2d32614c151005a47ca613c63f15011fae9e58b8e816b02d49fc47e98c7e263a24ec7e9093a3d042f28f428fd33d147a685f11e9d1e663f487a30f323a823f4ce3d1cba071c71547a98cb6449499f475782ee05ac70e474d9d1a058472c4747a07247da2e7c5cf240d1d0e1b283f900ce41521aac0110a360e242188355282a15c239bc5c328aa471a12bc33504ad1c1624490c08e0709dc85c46f3a482202a34dc6d5251d194617983368c8b086455a92348c63121c8c5460fa04e0c722dac683049515468c08514840710341014527898e1224813946283e707cc88045058616457a1ccc49909d50e56a2287b086df121c8bd92da85271daca1587e520ba11348d9428d81863e0a13ec30528c10936179915e81a302bc13580d08497098c82442298cb609c482541bd9ea639840e58ec683734924366419185b249f489c415b868a1ea209bd31921124cdc6e1412785ce070204ec527037901561c38352806b0644a37809d027600d409381b9026e056c8a1827d0d66086c02a858a82b707841248d591a26075c0f18d871b7e072c39b41378372049c6b994770276354c6178c310b160de41148d8128f604dc6bc8531072a161c125809102b508a62c5852f22c218c42c385510926194209bc525002e4e6c09b41b9824e04ec0dc836e837b10c47f887430c9106ee2188ff10e8619120dcc1e10aaa40146b38dbd1896313c68e8017049214140c99143037a404465981d703c6001400e8dfd1bea36547068fff070e01dc295806307ae383c03487031fe1049e09d8d3b1a8634f41248127037500d60c8946f013a04ec01a8d3b1a7a06e40ddd0051a9906e6093824d1a8a14946138c290aaa14140eb81e31a7e353c0e581b90e9a1bcc6138c29037a16d46a4412783c2342c6138c290aaa14140c991431936075c0f1801d1a7e353c0de81cb1a9201dc1eb8704806b0644a37809d02760a342aa8229006a14bc2c38589024e450c10d80550505049e2aa852f0b0e185c0f0824d03ae366c0dd8d6c806b08a40f085550116049c01a8c531ad6348462a85052022005c2928df7068a06f47008293196e007c1c383530ef21b8c03181d71b310a4e0c9824d03ae0a4a0dec6190732162a01ac2290c5207842aa808b03be075c0de81bb186a30cc28290111b1e00d411c869a806b30cc61a8555006a366c19a86170dc2126414145958c52022c3f5450588ca094401a41bba8e2164c0e587330e8e06e40dd80631a2d06f66868d5f1aaa164c0de42939ad637b46cc9471200206e2114c2290a090a261138dd305120a4c6c5422983c2022c297852d1c1e) (ReplayFast.packedGroup 6 0x4c482a81d1039636140258ca30a4a16ac625900303120e4c00b80a1013e41b40a5873b0efe0d5c217864e829704d4a34815d02f235bc6c98193005a478405d805f0752039a04fc017013e04d4a3481791ade364c0c991e121d23a1a04fc7390e2a14ec00b8c3502060f24261862f0ca610bc04f80890116361c14e8fd08143072c2d5852503a236140258ca3026241540c4814b1b220e4c00b9039014208d480881790ce617c409a873d0f5a06bc2b640a1839616ac80190390a4a07446c281890726005c098906d088e10c41ab877d0efe366c38a873b066602843a5826d16ad08d674381a507464ba4030414b8726052c81c80171896400c0988103186a0f3c1e3906d098610c47f1877d0dca1c546c3809f053a18cc044823482970e4c61a8c4b2006040c1e384c30c5e19342979011002e05e409a87330ea2052c37e82cb1b0e0a1c14c87bf047636320c4c5ab020a400a0a5c3331b35012e0e585ab2006052c0258ffe829707440e58d850b56400c197814b0346087c30b8d9a829716ac098814b20da40440c49039071205ec009852506a61dfc39d8528831316ac0e881cb1b0a400c197814b0312178c6cd864f0dc210ee08292dc835f151c2a18d6f03c6365a0c4c5ab2022052c0e581d11b0a1494098906d071205ec009803b200604140d781891ade151c800856e835f0cbc142912109362afa0a5c1cb03a236142d59003087606bc06381050726032c6c4832f23ca404413f8285047206246b7802102961d143d69453212d399604591648877041421d41af839616ac8018fff039614942d581ae8dfb0a7416541af802606bc09a443b82f605dc0b18d93006a36220d7c7390e761c5437e805106f202842178e6520220f3c7f5404b826241540bb93e70e761bf439c8715012a00ec07180cb002e06bc025805180a2000404d404b839616ac0e88d85002e032c0bb93e70e721c5439d9039087640c44f486fd012a0de41e78d910716364c0c68e651ade110c0108a0f0806012a21dc431014106be82a80cb02ee025401d80e313d24f9c39d86fd0efe005c0e581d11b0a14942d581af1b2614bc0c68d6f00420144025843b20da01546c88619142216c450a443b86f20d841e7843b09d636442018a0e835f025401d80e313d2005c2af81af21120e241c59031212f0f3c6c8508980a2007c0f08d0ea0db40c46b050559ab6072c6c450499aaa359c0e68d5ca07336640e58e0e989730cc0e58c4aa06337d40e58d8e87270e4c69f50119b26072c7025003a00607549f950039b2a07246ed5001a89a1f221f1c54707c53ffe0828d3e9fd70e2c6c847bb8e7e1eea7d4ce171c1619cc6e84fa786f20172130c20d04c11e1e056848f04e2158c20280450f0e43127cdc65f24a9156e0aa855a88af115c8624f4f890218fc87286f727453d3636c84ec8d3302bc34c4ea19bfa37ec2f28dfe87bb1cc440d872d0f22019c2e183dc9cbb010c22c8de9889a03526dec2712629368e6d183331ba51d1e13b866b04b50b1616c82c481470b6422582bf2271008e05b8fb30e8e008c05188b3117a22ec8fe4d4586ca0fe41ef48b38a0a22cc01180a3016e3ecc46b88d523f90e561ca9074916736f445983fd104620946a280229167008c05380a3016e3ecc4598023014602dc7d9915f20ea1ec482e82cd21620bfca2c8de92262227a6f4c4c508fa1aa46f491fd0d162272715c7110eea0c7c72e80849b7b008c0518dbd016e38ac7d94e5d84be00ec7d74e2b915e22b48fe48b3916e22cc8fe4de9a16247f4a2c929711a9008e1268022818313142638b82804736f43a380b71f6601948af82cd00462d545ac8b5d1146229c0608e2b1bd22d4a715c48707ea39747ab878d0f221ec440b84df09464642060c0230a0a2d82011cdbd0e8e02dc7d9806522be0b3428290b105fe4bbc0608b8d172e2cfc4c88b6f04ca394c3de877500460c6a060c0c11c562dac4c68b3b169a48cc7294e2b9d422d8c4c28e2b16893a86750898316860ff482f4ea187ea39747ab878d0f221ec440b8e5325b625fa72ec4870cb612b4250927e81832e244c48b3716920994898881b0eea030457f4e3d814e12548184e2b8806417a6f5c4c506dd367613290e48e8f1d1c24c8de31b3937a605b8fb3216201b482292ee8e8f12646f187469b7f120431f865b229932362f485f319191d1e019849922be0b3405b84d915b60bbc818866f012a029c83688d5118a22cc3a388989b7b02dc0388fb29b3b2334468906d15b5353e31f87e29a9b0aac8d14725a12e47021c7c04507f20d9439280cc81930e3c04a80cd019e19cc0644d45816e3ecc05191fc901f02b4138880e991f1ebc8234c31a1424ee260bc0bd0c9e3cc256dc74f00661b6235fc70f0ee51af623c839b01d11ae6097812b04a9142607d869106060ad223ac4751c3e05bc67f4475826205ec67f43e382923dfc2b643c58cb61ac21e1c30b00e21b3425e84c107e211d408f4363899218fc86a42c58d060b0c86d919083db4f747bb86330985016602c8fae834f47f40f6917681b3053c6f585d72351014e89b84e080670b140d380330e9e1b4c36784990732014c5c78b95082e10341f18c4f16d62e0423f836301f2087c58188650b62383c1e280d886c72e54264898d04022d341b190710d7a202c54387a101ea10dc04a86be876f))) (q (q (ReplayFast.packedGroup 6 0x284a00cc001003a07342d08dd4802b000400e81c7039a005c2d58015209237546d081950279005600a8141027214fc7d54015802a355c6b08019079e358a00ccc2d1856006464f81a101ba012c6a9802d23c2017c070839708f2094c797404b83420cbc0258d0d043e17c40128547009a05343a28769219601446b4404d83420cbc80440198be214641c580191a1a01340f08d5300aa079c6b440558a8615bc3dd87c6809b05bc0c5401980760194031801f00ee00646b483d71f2601340344019993e34341c5801903c6354a028c6091ad900662a3816f0ade3dfc7e44015802a0062026c7690e0d00567e785a11b49000600e81c7002e0144000801500323f3c7f38da88033355c6b2832f0346006410f4015813600ec0008051003a071c00b81471aae41546b2814b1a76038c065808b1aa606340f08d0d002a358c30c809e802b007c00a8523070e015403b804c811700541a783451a76032c0458d59024a486c09841258a5e3f72045c16b01160494010823d028a1d043a986e7036e088a0a5c10500a1051e04d800100a23f9c0828ab51c12372c01d834f1a96038c06584310263111c506409b800200740e3809b0262329492f8cb08263067c1a88da88137005c64f80170002359400e8051038e355c0d2809b013f022410f409b8002005c6b2801d038e355c00cc6171ad90006028801d038e005c000837907120e140828019013604e40ca819b1949026e6158c2d1aae327c6b1832f0342087c030805f25e6037430580e1005a00bc7d981ff1a260f1c08186c3049e026c2614035892a420a00cc001071200740e38017003234ec64d83511a81006600b801920aa0d3c01a8001070a005c6b1801d038e355c028834f0c9e35b496e83330c361b8201acd6b243600d200cc0010712148c1a7801d038e2ad400c8431013e32946cf81390ce605740c38d710a8e3f8c3be877f0dda1f2c32485b10ad9027e00c8351194e00d63398447170100666d78351196d000600e81c7002e000400c81391aad0066000813900a2007400b80351aa600640f08d0d03c635a429183530a8617942c987790f5617247c98d6d0d520f5c19986d90c36358a044c3331ad900d600b8035013a327a01ac0350a8e005c00e80010abe01440258d0d0a46164c08280891a75026e14c830c811300940318143068a04940ad83530c4e1de439f86e31f920534044808b1b7608e4119404ba5e6079c90f8188806b005c02880198032064a000c051003a005c00080150032064c01a81c7032e027a01ac1c700963292000c01d038e005c00084f50a8e026c6ab8d71030a061c55a8d9f194a00d46d7409b8002151c27a80170262026c0ca81831aea2ad401a8d808137005c00085470a86052a000c15d00a200740e380170002026c6ab804b1ae2027c0c28ab51b3e36bc3398355020a350204dc00102ba148c04d8147258615c204dc01701360004686818b83c2354a04dc15d0136148c00e81c7002e3f24961818a8327041469d418b82ba148c2b8856f0bca062c6ab8d71030a2ad46cf86731b5d062e0a3814b9aa6078c6b44147832a060c6ba8673156a3602098c1311942060c64f41318316065c6a9409b8a46513a000c15d013a0144291801d038e005c04f804b032e068482a8353020a1de43be877f1a761cfc38a87cb0292051c2b8800104d6026a025cd5703362ad46cf81051b5e012c6a0409f993e32940ca8ca7156a041465b8c9b009719cc0254051803a071c0e680170b5641246d08051032e06640c18ca91bb235dc04ec389002a5142028c5ab002e04e4824404b8032148c028809d03761dfc2d884f50f9615aa01ac6730a4600540c083530efa1dfc37687cb0c8616c4279401d802e355400e8d89006a362c0e98fcf1b0900d600e8d890096363c00b8d550272066c0ca8ca3006a3ffa00ec0171aaa04e400b8d55156a005c6aa801d1b16074c6c281991b26366434e8673172900760ae804b1b1e005c6aa801d156a497c1a881831b32364c6518d6f0ce6151c1aa8ffe803b005c6aa804b1b1e148c00e837902ba361455a8d99028214cc6c985f30ce613cc3e4877b1ffe014600c8ff08097005c2d08d54803b005c6aa801d0b42363a00ec0171aaa00740258051032a06646c98ca30712362455a8d990ce62daa028c01702723552025c0171aaa04e46c281d31b16041400b8d55003a328c69f80351b1e0d7c9e040358022057400b8d551b0a2ad46cc852100961df43bf87810e2a1f2c37f809f1b12032c01a8050813f05740c2819d1ade364c2a383890be615ba025c011002e355455a8d990a423fc401ac3891fce364a00ec0171aaa067c6c98519003a36142f981d31b162ad46cc813902ba061c0cd8d6f1b12151c339856d0f8e1f2439f877b210a343c014805d25d204149e08d3f1fc6363a00ec01706a2355200bc5ab2006312c0e88525039630d46c2804b1946027c19781a1043e037401a805f00c24bcc00e802f005a037c07084791ade0e4c00b8131202205942a38ffd029104c63038130806b36140d080dd20060cbc10f85e3186a312c1bc8103020a4d2c0a581891ade343c0508d9328da00d206ec02b01ba016a0c4c1e526c5052e0d0812b005a478406e80e11e5e092412992f925fe003a01ac607073600d423c814302630ca40ff40a182ca151c0129060813f) (ReplayFast.packedGroup 6 0x1a1c15f902f0c6e18fc2b88986883b22bc45381fb1c8a0a3c14880c301ea1364243834b07fa13943d9903f083a19ac7f688d1098e1d7c45b441d850e0ee62148f8a806f229c72280f10522229c7228271115e121c40f83fd09ca1ef43ba8037283a21ca148c1fb05220a3c72281fb114e10a41a5849b23a23e346a1887f105e2494137820d26290a3e72281fb114e0a3c148849b23a23e3446f8ad110fe20bc10680b70d7621aa05bc4d9016e457c185866e85230e0445e428f9c8a07ec45388af083a226c2f183790a7e057400883fd103a149c41a4011859e099432f8487099a0d0c27287b10f6a1ef43ac87af21421dd49d1867d1b3a0c6c28d8853015e18ac8d88f7b048e090c008854705220a3c2ca818b084213141dc84b28ae3124c841453f8c1614fa20ece4503f6229c45783491c9a3e3420e853f8a7e1dcc8408f85288e153e1fe89868a7f0994167831f1b3a20d4271c20d110510761a48e4d001a002446e8879104e13141fe820d09c61ef43ba824927e20b44431439b8c7e15ea1c9c85509ae19ac97f839b015640f441c438186920d2c00484970ae2107430c424981ea02dc8af8117059a019471541fb9192144427f8249114e07ec37083930c964e541c087c11246333c48a43818a2213fc12488af114e07ec37083930702192c9ca853f121e158c6b98f708a7f22bc45381fb04920e4c1c083fb1806131c26f87b3207e35cc8384381920e249c48f8929122e0fd483a863f07021eca1c9c8c1115e0e4c4908909125a0fec2d684c70f6640fc86e889287270e4c9538842872709c445e86fb115509262698287085209241c983cd81ea3e2a1c9c24903f6229c457839310da249c49592db103240ac6e488308727092445388af07262424497886f06ca0fdc29f85c3102e1e441ef806710650e4e12488a7115e0f34433887525b6170c40a88170f0a1e443ef8393103d0f36453850d03f6141c12485e1272a22bc1e688af001201cc2b18e071a36170c0338836879b244c96d881710321e4481591db10920e6441683f323d5092645581fb114e22bc1b28033272a1334004805d0a9e42c42c9830b1f0602ac124881d10a62144427884b108a0afc1098d050c7e099416783cc849318444198831130e209c2b182488c2301146588cab059e2ce42b188e08a9f00cc004805d272a22bc28884ff00e6164c7ae864b0a9e18444378873103e21b443480450ac618fc68346118c2220cc9cb88348c2341f4396870d015a03cc16883f9008a019c3a18f95239a02142f689268a9f144427f864b272a207442988511072213c42580671a0a18fc69b41fb914e07eca038511050e143434b94490b26106c1cc80370a9e214407888388a9f0af42a78833125e24b443782070145153e1f3887310ea21a4169836283f707ec45544ad818604720fdc8af114e22f41fa8485050e153c27281fb0f6a1ef44498821160a1e143ba8d9d222e222c55980d9860e19ac10c80d883f70af4143850d038207ea1dbc61b0c2614920fdc8af07ea121427287bd0e221ecc81f87b10f1a0024000862703f601940398f570a0a12b425086a5106a214c103879483f7175c26b834d08520edc2928ddb0c3607ea1dbc5d709ae0d3421486110c26375c0fdc1fb02060eda313c0011c060f44708454f850e1b6c31382bd0a9d18be7638ef7038e3d4a313c89320be225a30cc05b0759182e24992a48c032ad471145c984be0dda2c9c491254915ee351903f22810e4e1ff848b0ac60d941c9457186920d2c24b841d283515ae184901701865192113cdd3044e36da2adc0f326b514fe16985298d16170c357452586920d341ea4521a8762ce227ac4d309e703e42ac44aba08e18fc3f88381a07e0e02218c2d725150f7626c80fb0ab10ea62438d4e8747400c824439b89b2030c97f40dd815a03721cbcfdf21150e5623f856327ad0e4e8fc910e86bf0fec2e18394853b02bc14e435784c609944ff43558cc6197c59543299f361dba186d11921890a76022848d04c630c406a429984d602bc32f82d7262a4eea12cc65f04ca084c85f86f70dd1094e1b283f70b8622d48d2425180e245f2127c0450ac6101485f87f70ff23eec391845684931084378423584361c0a119c2772411088e24c86d509d907fe056923e83770b5c8d782632221043e1ff810e836f41743c685c307fe4b62087c2d90b860f74033810e835f0afc86f41a180ca0b3408d419584e22c0a0c9d0db0d5d062e320863b0af506268268af8829b010c66c414b987e116c2559220828f1234854413180ce0fe41b280ad23a64312070c3f92399037624680452399035e5388a730ac629b204fcd7d02f2354a04dc21b2551022e178825a81131d5c66640698912018e0578f8680ab0bcc075405184362f3a026c25104a6156a025c067281a4f1200ec93501ad00669898af4802f428c8d840158a5a18042dd40018b56005c0008019185630b48248d6102060074165801505323fda00ac5ab002e0064824801d059600046b08103185a30ac00a829d1fed005600b80191abe16ac824801d0596005482a80011ac2040c6ac82b9047641dc1e78d6d0db60e64275846308ca09648da8b2e803b005c00c85ab209200740e380891aad006600a8001003a071c00c85a11b4a371c55a8df7020a351c92f8df30ce60d4465680e30196)) (q (ReplayFast.packedGroup 6 0x17947b2401184c208dc00881091c8a22bc00480b7049201cc45e8215087202541c08843188e1ed48508439012a121c10a82c92122034412f889b21720b9419d83b70dad0e062438853106a019c1fe82911a32348c48784190dad09262888e4509fe08dc394864b00220424457800900e64b2c12440b7846e0b24722850d0a22141c27f84f50b261a4432580b70732088c96585e11bbe384c1e88141111e383c0ea8d6a816f164c11b82c901f202da148c3f923a9098611b801102123914457851109fe00241488261120223ec27a85930d22192c47c863f00e620ac0338d390db2106c1cc8d3307020fe447b4393840e0b12148c2610022136c11b8109115e0024039882b00ce348c10a86da84c300440788e448023004444f8291117a2184828886101f60e4c72288af07ba119421284ed09ea4a9427586810d220fcc36c92650872019404a826110a6238c49889291236123c2e1842123b20d94826890e84c31114259826110aa1e6c42544b391ca1e6c46e4261891e197c135929d123a170c39b858106ca41341304445975e2ce41478917109e09ac2649102884b0f742328de287bb426c43043438f1e2054129429190c20f741268e4500221094148884711d20bbc46c862510510a467c78465254a0ba49599051084a002402e84db1c8a22bc28384ff088a085c10d81e10b1212cc1a1841f052204fc67f44b390fa21e441d925b1105111646190b6884b1094722860b2595109630582371c8a22bc16484251096214c8b7881d012a0ff48b5442585de3914457842511ba246c32f826b098e153c95b4425846e391424386eb0fc50f764308237114e0f742128e45115e0d2472692a509261114412865b0692393424383fd09ca1ed43d790a110864a94249834904e2510c31b8447012a033402288aa888b121c4988855122620dca08827107ea430c02287b508b21e1485080c9281d0f7622288a711a2391432d88af07ba0bfc8af898710960ff413892cb281d0f761ee86811c8a18fc263865b090e1384318902f0f6a0c446474445884a235a130c2611205109634883dc883b3e2422280d087b74ff4a0c43cd800236aa1ddd0a12361014616480508727218480e823686d3170c33186aa846f004444f42158d22135c27940b7801a4c12008c0111c89013e31f89148023004410a869b117a013c10a80b701e60e4c11b8369098e1f5c42a927911c908de143800d0a2208dc008850d0da20eec16681c10ddd0eee86880108727013c10a80b7002222bc9398369098e311c3eb87b110aa3f1c2ad883686d3214c49882df0aed085646088af06d20fec0278487042a02dc079810906960024a2387b10f661ed47e3844b207e1ebc03983930776207442a80670e920f848f892210ffa19ac68c80ab08b21284429841f1fda436431f884a87770feca2387b11f8e156c4124393a3de21142ad882686d3085445e43438686158c2b488808687241c2b2887a851f245c31f892884c318fc48742158022164c457850d0a0e08546b98e170da6178470988c10b86235a124c82500ce348205bc8250012013c0848073115e019c1a48e4d042a35cc690404f90c202dc008804f043603d426c828708523e2c177909505ee1b44232833f254a230a0fdcec31d5a073c71a41e79d7a3a9c0e78e2e816f00441438429016e134c0f38a610799079e00880b70b2622bc28685110a0e13fc436886910e6192c31f904d10ce4e542b18f710da6178443a85c31ed902de430801105de013c05b81e705ee4a940fd800326ce0aec6b9889b117a210c468865f04d61fd20fdc4ff0a0e161c00881e703f642541a4800900b64abc20f852483f7143427f85ba83cf004417781e70502141c0f384ff0b0e02dc28886d7254a192c7d441e783ce02dc95241e780221b5c00182f3084902de80d8010809f0934008c01103f6413445e403784260c7a008c0371c8a07ec45388af001a002424381e70522004424d80b709ca1ec43de8775009e09244368863103e084c132831e809f3f1c16891ef2862209a008c291090e13943de877506f2013c14782710686238c1678261063e084c0084343857e131c2938520851f21146ce8852809f0de4027860b051d013e3d9903f068613143af885311c609c426284210f7a1dd43da90a10f5e1ec43ac8487099a197c167912d015e18ac8d887a520ce0c7c7bd824302fe0da42df83bb009d0a3e46e884b0a4e246a124c00d00120b34167915f10c5079e01b8e4503f6229c45781e709364964243829109ca417c3de892b106e084c12483db10e9079e14788531c8a121c45388af006e0a4427287b11f8e417c138907d03cd0a461fe83fb1061079e1478037125221840618e45090e229c45783fb09ca1ef43888775051e136c01b8305023a019414886e1106a4d5c10981e703e20c7c190828b1d610a4641b821301050a3e72288a703f603c426382bf0d0e0d24817836f0c6e18fc2b88869210e247201bce4503f6229c457834908520d2c1478291006e126c7268d4307261a1c15f84c7205e0dbc31f891c87270d247268393130e37ac41b43939f1a121c1fe84e520be1ef444284e30eea4fc412482d110e900de45788a703f639141478291090e00dc40e83fd09ca417c3d887b31f8e40fc1c98493109613143af8852806f229c0fd8e4505220d2401b841d106a) (q (ReplayFast.packedGroup 6 0xede2b1848b080a196c1db834306ca094c3c280750721129e32d85c3113e0d94253489f8cb6133c2b1834306ca482a449c63f0ad215ea389c2f3089201c438946a5a7fa1a92447caf512d62bcc9ed80670bbe2bea445c1c324763572442c6731ddd0e36202838c8feb170c3fa444f84ca113a440c3f704a7158c129487f84ca44f49d1479f8c7e158c202879f069e0f542d5903a90fb197c132887890f7160c5784879a81219e22fec9491bce254a129c5c30bfa1f643c6905d04a51be632d848f05320b5c34c91b1102a1be435887fb0bda4c3a194c0af065121d6032914e8def0c6c37b944284b70b4412d48739af22a1a437c3e925a91f2e18785808ddb0cbc37646bd85e21f2a15cc69105710f0620983c08193122c064441d891e107224dc49b0d79147e1bc9388888b101422240a18a3e028223ac03b08e9069e09681a681bb0fe406e486d81e224ca435c27113ad21a6187827f27ea370a431c48f0f5e428491c937124f521561fc8cae90a311cc33391aa8b0f0f5c2c3453184ca29da26ac53127250fc62d0860086fb0c2c076437389aa19b41b9434d86960d341f840ed86fa03b2427c2d1021905a613182d502d11eee16b87ba909710148594551876a1542424c48d0f15211e095812d03e921167ef85ba9077176432a483985f2374a380cb8d22622cda035c70100d51f8e13187e285130ffc2e181b705111956206865489d348cc7c24437a06610da23bc6cf09d110d6335830924ad08de185823722ee004421a4237861608dc0388477023920de41b908e8d971b843654837860611dc8ce42b9860603ec15c482da0825042413cee31dd208fc73f478b84c61e2c8d84821808a0fe4042481f815a4c7a35fc2d7053901f6136804306421afc03e481d880a0d0c3c2848f008a43fa3fec45523291f2e13b90208bf3158c2fc44bf897a12fc15943b78b860eda227c4870f95113622587b107da113c22691048c3303cc16f909c811702ec13b866b01160bc4368861926ad1fe681493a287e30fc400847f7877a177c8f1942c8feb0feca2247f18cbe09ac99847e385ae122418d87e304951f96244905b04c61eec05788151032428484080d500f613923f1c4a3204d1f2e1f69065006d12a610981e51b61129e25484a68f93084c88a47bba0b6098c81145fb8bf62bb2253c4a723ad1eb68eb84a723b11eae16f8528896312c416482e9055d180e28785010c051e660b28e8480a71224029478f87863e022c0c3c3142616045ae4559802213542ac41e783ce1e640e4878e8f331e6472c47a383923a923ccc1e7038a390a3c7cebd03863bb23c0c7810f1e07240e78d848f1f355c0e28d548f0335746c581c31b411df69a6877d274e3bda3bed2a1038a392a1f4c34b069a0fa4008477b8f321dec3be81c503a638ca3bece47039a38923bdc7990f46075475547798ef2393c75a81c31dc51de63bc8e9f039e38a23bcc1c9038a38ea3a5d3e91b611d0e3a587431c751d1e05d91548e8b1d143a34769800236523afd22515951d4e55a90828e8f1d1c71f474ba4da38a40e38e548e93512c26147479df2072c75147458e8a398c0e18ec88e8b071c71642978d1603cc16f933f0bb6204c0da82968e87498474f473d960a082c4c747399c220ccc6d5473781f20ad2271c2f109c5027e39b809f1ae91cde39b8dcb02c2359239bc16502da356a399c40d09dd1cbe0228a5e8d77101c70c8f7c8bf72bac2b18ade851702f43a780a885131f642fd4227844e0a2435d828b1b0d1cb620392b88e53258c4f84725808a32aa391c6d909dd10f69218c4684f709ec21e80e28e2b1ed43d787b30ae6121494f83890ce917e68df911d0bf11c1e34882b88dff132434182710cb618fc8a490468b97436c8ba43139e3a3b941898f28853f0a7c9bc43578b960d5c58646fd8dc23e82378c0f305a21f9418d46ef8e5e0352376c3311b6114fe181853e8dcf1b9c03c807b192d1b9e65280771a211b962038e028dc70fec701437d8d1a1a3c839837c8d871004a1c86fa8d770a246da46af825604b40fb462785e2189c9ff466f84ea48da329c27526bd19367ac8f2b06623cd2324c0f324f1190e13a83768c833eb434f463ba61a1874298c5310a5e420a313c27709c618660f1833e8c2348c4564460b84e228522e8cfef27d629e22e7c4910f0507e621681f88b9709c41ab89f4833b11ac22e80e88277067409d45bf8ba21cea2d6c37900c11656581863f15f910a6214842d20b1162622e93548b0f152c84992130b9516061368ac68ae3109c261454f8f5e428489342258e821d4c11242a785520a9a29fc0fb245d14862638487149a469a27ad05d234d0a4e16c829284af0cb412b44f3891a430a05fc295017d048600d812081a3123c0684291891a0a42271c0bb0e8d00562cb801487830f042e744b3a28a0042222c48b21d9056635c8158884b120486b40bf860e02fa1eec66d209d0f0e9da93f6876f1aac8638d44870309dc19b425b81e6131c15f93d482d3084c741831f094a1dcc840928682af055c12d41218a5649c4090415f8702057c72181691cd5057e0b2815f1e010e0674a8e8102ea387a130c4d904c10b961798fcd2896136407a82619f0611ac26142499c2a380c2f38e10846f177c1e140b78616177c038872507861ad40dc404f809e248a039cf5f1ec6) (ReplayFast.packedGroup 6 0x19dc10390e1174d21fe0338bc690f715ec5ca486d930e26ac25590bb133915ee2bd86d50836185c17f82ca90c738046d7807b196d1e5e65390bb04fd1cbe85d8b9e8d0b42ec4cd443784fe10da33bc207215d19764a083e7135115ee2bd86cf0cb303c4545457b8af616ce20d83988af71b3c00e857b01e2106c7e5864f184e36bc65b8e0100f625122bdcb0523a20aec2bd85b3040e36a4652841b1f96193c6d78da71af20e2c4078a408b6701f44a044378c9e367c6e782070fd1056e240863f099210da04cc271283a1dbc85087af0eda40fc2b9848f0c7e132481b90470c1246f435084330132197432c8685218a16cc0ad458784e240dc04c84c90c7e123c190835910f21db43b7865d0cb215cc81f87af0866182433b851d07121a140ad457b8576157c2bd827100fa081c190876f0f5e428498784590cb64314891887b182115ee4a08a5b13ca081c305932080fb09c44a989d1015a4efa00ec07d0daa00745ae42c5a2ea1a0c409903f0c122d5a0efca39146e0d8c519401d80fa007430986d503b6086457b82c523a2229c0ef4409952a4c9c5de42c58432186c1cc807d0d9e1b5415d8a39146e27ac32d86831f9647441628a33116a28f4264857a80fb007430d86cf081201f40f2861688a70bec8da407d8732019410082bb0432114c4e78aef00fa2962229c2bb0b0e1a0c3e582bb08a60c843b5876f1f8e428439782d914c601f44a8472f8fce412c5318e5d12a1114e4f182d9063a1dac7e3905d08a604422c3caed139a2abc52b80430b0d1bbe1668a4f0c7e379c43f8a2f05f62892204c6cf0402186c00e821903ca185c204806507321bbc39782bb01e2299403e89e68e5f0e6434182bb0b960b643e583210eda1dbc81f860913ae29744318a808ddf0aec3778af11562296c02183588ddf0aec3e583210ed62a2416c93108c2f4b847c1440987320aec7e58408803b086400e460989924e721ebd0d309d50d662478271015a1bba00ec61b0c2e184c30486cf003a0f5c1ac458784da11d605682d9063a1dbc8508de9263d0f5e1cc85e323a20fbc27584651f660f5c23a8caf156632d46598c970b1e00042c381d719410f5e6578cb51966325c1eb8b1f18322a8c00082d903b232aa23accaf196a32c464b83d70ad2300451d90f7152d1026436898701e2255437f895287df467c1f743598daa2af430d86d50d9e182430b801d23a20aec7e58893195e32c49358de309320b145f083f917d90b162b4890904e628c20efc001196501ae37f8a98803b04e400e40498092010c0238a3e809326ec024893e803b0d6430d86170c26182410086cf00d6007455991d109d60b142328fb303be01dc68d401d87324744275846107de007423a896300ee244c1eb8cc91ece39d40eb893c80d70d6430d860904021b3c03591d115660aec20482c5873213ac230846507de3ecc0ef872f1a32019c5728ae7058a2ba2204c38b12b62b8456f8add073250fc1628acd21761cba0efc96712ca25a4162894280d70d6430d86170c120804367817b08120e2c0358cc91a52077c03b91d1137a25c44dd89bf058a4b8c4a644098daa05ec0c0861b08123942035c6d502f606041ac861b04021b3c2f184db071647440358d2508130e64142406b803e01dc1eb89bd12e226ec4df8409058a01ac3cb435982720d62484cbdd17ca2f845f18811899218fc24090f086b30d6436a861b0c2e184c367895912122bdc4b1881108eb3d6c73584750396075c76849639a4e34d40b181cb1a56075c696481180ee0f5c40849598daa1b3c30b861b06b22564484c97523a224224acc17b1a1a05ec6b1807707ae0e2c4d7904313590d6609c8358912725644d989b5136e261c4d6865b0d0611fc264889286b3182468f86d50d9e182430986170c362bdc1ac80771bfd0d664ac89b3136a26dc66491a70cb6075c40a87af06b23d9c73a893d83963b621acc1810ad2411c4d6898706b20eba49cc629231118ee4948938845f118c31d4091812208ba49ccf4119e624d61c48f38926732a46bb8dd5013a3762497c00b015124b682291fa902345f44d746c1808a32a22cfc02b1021155e2cf85570d8217823abd267083d1d363a68f1a81131d5c0448e848eaf24b40b187571c9d24b6661816119d124a64948f3b071633c2494c385070e33d248ec91d1e9524966618cf70396335248dc91b1e85245648a8e90923b396c0e58ebe92373af40e58e58922b38740e58e7c91fb3f0c7d9411f9f86047a32ac65508c213c205cc0b911f9244e4ae893d009226e2484c8a713d5240e6ae81d11bb5152e2a1854b1d1d2406295801b02c600841c3944f20fd23ee00d90bc8e6b1cd49f348f98bca4262472c5391c4123864358a868a9b4ca45b540278a9a009c0a448df944229441318bac91bb24e4518804713d51cbe39789dd008e274a397c0430e5d0c360578263061a0c6a46cc9b317c204c45f6484f81e6213a401c63f1005235e16f8a2687c714641f148c184160b7c6d148bd89fa142c2dd48b78b4a1a5a1cdc65b0d060e6a45aca330c7e28d2457c0011bb512fe1df8fcd024e12fa336c2df05da37ba01ac5a1156a00d20abc66d02ad22ae95e8dc2914f229c4ac80491359229e022804315a5227e1278459202919fe33f91b890a30cd46f047ad891a198c2e183650f59104e2098851268d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12642db904d09922c0c2d880e32832269c5488bc71002019c92840e3a1ba2004404905d0fbe06b40718950835b44c416f87ab22e62eac32b87470359092e213806100ba479c01584d48327132434184810c120e6c400856320ba46ec54b933f1781038e0c98aa281c32d841dc86830b621cf435387d90fb61e3482e903f0d56506422a84a109920f645f3401da09a0f6c071824b003a0fdc56d86d9029a2d6c8438a07091e29ec4c08b5310f602b42028563195e03842068b5487ef0f6c1258b5c87b71b4c164832701c6097c00e904d127a0f6c3d6828d0eb61c9431a83b713222dbc5458b7b0cf603721dbc3b716f22db440e898e876f196c1db896b130a260c2d885c307ee17e21dbc683116a1f8453e83b714fd22d65a183b716891c9619387ad051a007407182c90da60f6c82688b5138e30241198724916b0aec19382c90da61eb41468b97102f26345a68b0311822a1a3d6c01d01c60c9c16483330da60f6c12f893d209a1eb4997826b270e2bcc4be8b31041616c4022856319ca4bb467147ad803a038c19382c906661b4c12f893d209a2e5c5c7898d169a2c0c59d8fc105ba082c66e43db84be24f482682bb01d212442db83db051a11443d68a551282296c5208a2d0f371e6c52447ad88a218d4425845194a624fc52c89ff14ae291c22888170f590f6e1ed932f142a212e5048a17126e282c3eec683076d0f6e529893f14b228ac4ff8a571446291c40b82dd0f5903a682683db051a284c50a863501d228323adc5b70b521184231846524563ed21edca13265e283450a80e981d22824202893681d3282450b893713e6158c074414d8eb63e02071c3db01c6053413082ca87b7038c125801d16b6092c0718981003a092c071814d00661f7407c83db0d22134c082884b09224772425caf7041616c415d8c530c9e22d457b85b109a6413446b884b16a5235e1e88c911a911f7607182ca87b72a5451b904d07b61f7446b48b5946a22d482686a114622024202856325a1200e40186088f5b16c4144479b8d160eda39ec5c316a919366528da902f6355a2aac9db05c2286a21dc68b27f50f6e826840d17c62fbc09889b487730ffc5aa414d803a038c36c40e98b6213241ed940081c70074269832705920ccc19886d301d2038c07a83b908760534082844281c70074193833306621b4c07480e30592155431acb931722284454287e11695155600e832706660cc436980e9059208cc6e2443b8c9e1fac6e74233983e2f4c16f8aac83672e3c5c98b9110222dfa0a6cc8901d503a607484910b26038c16481b3029a04143c1851301d5053615d8233029a15520d9c3f11f9606cc21d4555932218d450b414d85761554247814d0c6a25fc9c28956829b25145338a5d041605322aaca050aaa275a228c7ad13c503a607182bb0c9e03a41198451130e18d45064233931a18d450940e98e7a5102071c2c9057612648af823301c6029c32780e916721fac3268a8505b60b845ea40e9a09a126411982c922be256494880e90156038c053809507320fcc3cd85b712e11e6e5b78b650f362db24b8c963253a0e745bc4963970a129c5b8495996761f546e24955a07e182243dca07209a21ea3e6cc53268918d6a2087cd194d155616f8dc4873b133431a41b3836606a41ce85551f89205e49f820b13fd1f3610587cc8fef01943fb47ad94b20b7c515479f8d321dbc6ce479189921e7a352c65f229514a616a939e821b16c410493c7021a129484f43df8d061a942948813102e40fc3c890dd031225cc1b285c30f5a0f7c8ac896c8a530b4c341905b0a5242ec4cb46a58d06268c4b785c30b621a94a0147cd808a06222bdca8708262d32125c30f05960c3c00e86d904c215ec187801d0db21a4407c824b15b6134c4a9904d0f9a308c2618c2309a63fec1e38cb31f9616c43278595196d254e4eb80f114251f367e080f1128a011453e424b861e007436c830f15b628445c78271091e0aec0788a8501ea1f341308b3916960b3c32f878b0dee0254125489b81f21f761de840d0b6e16a439186b70b11092e31b84430fd5080e3ee802320a2092c44d889905fe03aa0c9c5c307fe1a9a088c68313162a1458082d9040e0c740c9876b0b7a3f1c82e917308b20444032806704062dd2125c683049650fc10989368fbb1f74508494387fe3bd2383c3010e0d24f608280e28af715ec187801d15b5244e1318b3c90eb1c8c1f992e510ea1dc4386876b24a2020c4e0468593a226a4345824b0d091f7612590bb167115ee2bd8b948f0f41345ff45ff8fba17fa22bc2710ac6011420284568cbb19744a9457b8af60074807878704c31a4407c83030c2e0f1c1304787a09a28544c78b9115121e1c5b6490994aa28b44f28941149213de07984f68af70c3c00e86d8882702b4427435d86ba104a00ec41b0af6007436a8fcb18a6193c6d78cb71c0201ec4c048d7946e26d45f18bef008a21520efc8d703bd0ac605686830cb64c5c1588801203d21ee0228b528cef3f1c03287e68af71b3c2bd8b970b6619da431cca51b4a0e246d4467790c615ec50991d110f61a0c2bd801d05762424125867721762c3233bc67721762e9a484c87b0d0615ec15d824b21762662431c87b0af6007436a88631127106c7e54863883647444c68a13150e0aec16c86830496193c16588630b2a) (ReplayFast.packedGroup 6 0x1c7cf81b70406279c12989e28407043c50b41b79486043c4ee4191822e038400382bb09de13b407a840d08ca11ec2488119059a06445238a4914960d8c522419185760b34109831d059a084c3b5876d036e40fc52d86ef14b1045e0708233142104460698b5481c30444003810101c20ac43278c53022e438c1654117918605347984101800e1cca070c007020204440c8811704060aec57b82b101c1080e20280451f3e2fd40988a9517f2158c20684f10cb646348678d0108c611942048ba104be491c0304117800e045a0c8c00709da12440c88111040601143278c531a11080e0038111022f3e7c5a941118406045c0808007057600740888a87003a084c056841304523e048718b4c8563001c05e4111857600742f18a87015a2e541148b9702220652114c045091a44d49ec401d808a1234138801c8407001c7cf854d04060b2c87193ae8407045c0038f9f16da0aec05e82030451045e080800709da119407a81190952045a025c0070095093e13f91b51e61077e03383f92816077a125c219050908ce003928e84532c7454f8c07181e2444103858684071a0c2a68b6b102208a416c8a9883bf1c244104147956230840698c1a82632fd45f780d31529040600384ef083613b424880e98fd64a6a071ca5b145a29543cd8a4081bb02b40a340d386ca0fe4266848f015a019c09880dd232e19c40a5404b8bbe195200ec40527b2093c2b187fd0edd001e00380e3009600740198a06803b080c003804b01c6007415d86cf08360e6451a8a37147206440698893058a077c51982cd04661552069c19113b501e68988b38800f0ac4063804b01c6007401d84d30db20c6403c8491254a413402e91c9000e00bc1258fb50cae1ad433586690cca05343c188d9012a040406985710c6e19fa03cc04b01c6260407182b10632012c6298b5b059601e402580e3003a00ec15d889b15ee16c410586a110161c3c0748b548633007406381910096038c53d42b1803a031c18c86cf00f2012c07182bb11262d845ae82c51fea29ec3418c53018e0aec8d082b1165e0b345ab82338d060aec408860904be0f0c4008219029e025c82e829b0eee469a03cc0e316be012e1198033009624dc03c804b13190a261f3897e80f30aec00e803b05120e7c025894506b208244b5404b851208cc0198953073e084c144823300f2038c00e803b05760f641ed857b150e226c0568b0316ee04341ff804b05aa16f49ed8b3a87b7084c138835927b21dbc3d787852142115c2ae80cd14fa46f404a8561184d0f665ca835915110ee6125805c873f01e41cf898a876f03c45c7439f80f20a241198033003a00ec15d8a85171e28441ac820716010a2600e823300660642119c20300f316cc449839f04661b3c03c801d00760aec1db8a4f1556261c592828918390ede15d88d3142e26445838099172d0e7e00e8319a3a206ca144c20706b108ce03c86cf1731080e07186d880f3038c35480790db107d605d827901cd01e62d9807903e9064682681b280f3038c35480790db1044616c8111126e02b4086898a82230b643418c510ed641743568459021a044203cc20300f2038c00e803b172a0aec4c68b03040e284c54382d9032211d462885bd1f021f2c3b5867727bd080e00e82bb036647441198683040508ce00e81b323a2414407182bb172208cc4898a1484670de40c482090d5208cc43a831884670b5c59e407980f2126435480e30e1501e603c81f581c60b2a03cc6a901c61b64449801d01c61aa436c91d100ba00a4119865b0576193c51e841b03ea03c443588731022380443c8d2100f2261a0fac0e30d521b648e8801d1bc6118c02e802b005200b40308b0504320a2417c825d053607d2144c60b086d092e015802f1f7108ce01186a901c600740d991d10db106ce0d9800900b906ce02e8007005223f20c9c48f04e2379c255880b08b248b2074c3ff2059038e36a80e3172203a407186d30daa0b241988333003a0aec0c9824b0c6a0bbc99781b283271b545c740e981c61b4c36a8b93189e193c36a80e30fd60c9c8af86d305924d6415d80e903262f2c55382df1bd9064e0ad8609012a2004770905d16723b048c840e9989e193c36a80e30fd60c9c8af82c90da608cc6f640e38da6038c5cc82890daa0cc4199801d04960a2407480e305921b4c00e803b0576064c9c785b10d42201c3d7880b0f12413450b8991088a2dba0c9c18912f610140c94289989e0e641f980e901c60b24369801d00760aec9c781930b621a8482688090fbe0a244c38c070ac65002144c807230a2dba0c9c189162e2c948c28687100e1822074c0e30da62e5a071c2c9064e007407180e903262e520d6d3871429064e826819315123acc50a40e981d20e641f980e3093241342db8b79094e2db2074cb9501c70b2436a86d306620ccc193801d0576038c14480e9209a134c0c981ad168e2a043f08a0c8737158c3d440e98d0610bc4088609100241748d3904d01d216f40c985a9076d0a2619383310da6038c164801d05760a22125c4d309223f2c1f8824b073e04142204289a09a064c40b41ad89220fc412541939f0600ac02e40e385920aec071839907e6457c24c904d0b6e313c0c9896316c9038e16482bb07320fcc8af84990b6e038c6278bcd130e304c5918aa9041616c416f828881c7)) (q (ReplayFast.packedGroup 6 0x134a1989f315ee124458282710032158c202801d0426227c1c6869d0bfd00662488af7008a01341bc8047003211dc5384019800e06cc1308019195101360238a67009a27cc58084d115ee09c4022837903661e5a026c0470922178c02689d51e9a0fc641f883d00a9013624885b70022178c05e86d9008e2bec40e889500aa29d2023c491160a03c457b94330312011c62785b7009a158c1f8804501a6463458543f194021f744fd404d81e22bdc627804709a250cc24889fd165207fc59c404781e22bdc0c4837907e23f2c268849109da134c21390eb0b6e18d455980610b1a2adc305804719d60cd4026463581e22bdc248818906f20fc47e584d1079e18d484146af9f960f3c96e46ab9566507c93b4677840219dc33d46a783a6071c75f8ec50ce63ad2352c62f038a074c76f41bd837a1a9473c81cd1c6d1a960e481d51dbd1a86053916e8d2b0ffc1fc8bde8d0b17942f38f5e8cff515c78a8f6f0bee3d92204c4091e023c242f38f0a881310242f885eb1e1d10262048f028cf73a6c2f785f51ecd19de2f685f71ec119c65cb8259150d19868038e108cbb121c1fd87f51f7d0f361e681c50ed119566b694670386366a297c3350a5e194e32981cf03aa36aa329cd5703a6359a326c27526cd14be48183f6845b14bc1164635a2f219ba307c5a10ea5182e50f8b028bfb082c96945f98d06093a2e5ca13142e442450645b3972e1d94543458790ba2184007457b880a3c1a2b3c5671819157687582ef267221cc956445b8cc2116c8df45559fa6032453e455384d22b022a4cb99167a4894544451f84e609a450145198daa42d227bc5f11ddd0ece02b83b288b7152422d426784e6099c4cc41f3886a07cc9ed449b8936162a27ac4811b7e13c413488c681fb1a4407e82b489e3196c31f912522e913565a88b4d0eaa2cb2268c6d501791336263923d142d12c624480431fc23df2026c04d070512b66eb85f71bb112ae4f48277157112a616d88aa82e719340b98c9f02fe359203ec06700f901fe021807e82eb196c341863f2616411a0b9c64d02ea05cc65842b18562382a252cf8f0962119495244a3a1f248e2250ccbf158e342c5c74475891202b47f092c688af192459f410191a204045cc40cb8802158c37d8487019511562cb85e088a72c341a38b2a800b001402f443395e60d1c5834391880e0844023856708663a741c8445196f204cc5b6444584d2411a220c2cd012a442221bcfa316a910ce26e84010ace38e21fbc6ed07ed08f66e88dc1047a360a209d3251a2d10262f28f0487bf43bc5b4439f88c619943c1414387be050c1cf43f790a236821efc0af0fe104c6263813087b70b5c3f243d9800e370a080c21b02010e7e13586a4829b46d40a6436b8a3223e206cc29501b10d661768652863b01c400891fc86331a5491142c589261a62158c3351b51096616c825885271764389428984360cfa137c4f5100109663b582931f8e417425284a32529094e1fe8084849f131c4164233898e1bcc1b5422f84de08ba064c045019108be2b485528453081c3074203988e4194a0e41df988e1ed43d783a9208e025412f9200836f131c000813083230c2425640ed843603b20a5c4c70e5a50920a3c04508060322098d427188d045e0008e108203175c17a86af01db1b442eb82f524c608bc07640cb8d86032c856945a81d32f8c4da8131146d038e16c894481c341445d8404b88ca426a003c0070e9e012a03ec36509161344059865f0296465a025c0071f3e012c34d807d000e263c4c680bd0fd2193c4c5898312d6158c2d88f7125da3dd203ec007009613bc206869b1f3e01f40708a11142a284c00380bd0c9e28244f98a0d0ac6082c31f8f711e2e085c2c540e194c2001c05e84ed08c603840718101150e2dac58180e916ed04063278e1710e618fc2ca8b7116ca03a610581de81c729845ca8a8916da034c5bc40e194c22e3c5428b7501a62da203ec007009613bc20684ed08ca0b2434d8f9f00fa28447cb84511096038a03ec007009613bc206869b1f3e001c2768465017a0b240748f97000e02f432782bb1c2e21cc03e8595041616c4a3386ed1b621ce462a93a11f522d3416f8c0f042e147a03ecb050416519c03e82df028e304203ecbc517ae034c5e4404b80fa012c4c0407d809624dc080807d0096001c7cf82bb01c2045c1588987131a120c144863f04e213244a689490bfa1a1c0c9880b10061e841c48432822f19744e640e18096001c87182b101c104060c8807c81c3193c3f4824e80fb012c07082bb00fa0aec1588987131a1bfc4c8407d80fa2732070c007009613bc20d80e109da124420683f30576040408b898709920f7c4e7827110d9045e15d86848203001c276846501ea0464248905108a61fa413f8c1681c3001c2768491130e0aec4e589c70dfe2722025c0e1140e038450980071f3e038408b81010322012c504893b0bc60aec2b181b71212080c50582590ac6084c1b280670f2616f427b93a91431080e0c889d904060ac44f042038d0e0aec4708802836f001c87182b10c9e46d413f8f3110e609649a04191800e13b407a84652251040608b821301c2001c7cf82bb032206dc11482330202291c5248203149508ce4f189e513be10341de91ad0f222782114ca431482277451f820385b2172a0dbc21307fe) (ReplayFast.packedGroup 6 0x2c14a0887b521420bc4891864d1565035e57a80d7003212245828195026f418ca0840d781ae0b4457a40d7859a01d41468a6680eb062457b8af301ae04dc03a82d5059e29aa03ac18915e6035c09b8af7003201d45358527160901d613180af0032122438d87f301aa0c7c4b5807500f648a209bc1f501f21a440c480d715e6135c57b83012502088409b84630cae2c1413180af00321224a0887b10f6a1d64850824323620b5404a8a7323ba496c57e413783ea1a4407c8301056a06240638af7241a077413f813681af07d4130850923860c2c15780f506320a1c05b801103122bdc5798263015e006424480c709b62c14a0887b50f7a42843ba871101aa00ec37092f10bae423441b81e904da035c899826912f109b62bf821904fe06c2130c18915ee0984579426980321224a0887b524b60b12130c019160a149c57a4259825e04b44468691056d06260238b0715e609640c48019160a192457a425996062bcc111ca670032122484a8465160a504492d87b50d322bf20fac047160d06265828b0300321224a0887b5214210e404a80d115e5011e0c4804715fa00644b58b030eaa2bcc1118af704b20b6445c93f113e62acc24a80a703e9088e00c818916061d54579865b12d6011c57e90eb13e602b49a48af50872025411190f509e618dc21f8af88447062458180190eaa2bcc0238afd21d627cc9a48af5059215dc166825f0c16088a126c2d9063508d610e90b88313299c11a8189008e2bf412689f305961a82126c18905fe457c4f942358312011c57e8e3d07e106260c48887035f03d4224801100a906265828af7160609c432d80190912011c57e8631282206bc16b87b512d622244438af315ea1ebc3c290a1220209f4a21806d15f618dc1fe932d01922be2043c48907b612bc95f404d890e389a023c0870312414411a804715ee006423e84c509c21ec482e804d13ea49a4582404d810e0624828804c846b008c0c4ca67008e2bdc0788b0282af0be40ab9052809b00640238af715e611f426284e10f7a1dd43da90a10f6241743ac82d70cc6013435840d7956609b400c941f00d2010c18f8b0901aa0b34055919d00ca01c435583fd1615021e00c847d098a13843d8905d008e2bdc57a92db1605011e0238af9010e035c12681890032131491e823515e9021e12680d704ee02ec7d7803b25062acc00c847d098a2c044b58407042213843de8711010d09360c48019098a10bc581865b13e648f496385770f6a0b3457a87af05924dbc5828ab304e6411a0c4c0d702370bbc53340d795e6006423e84c5068e299c582811b25be06243d8905d15e6198c8df85bd049a1c4c4fd85c313fa086c06b89fe849b2bcc0c4811b05d21ed485087af059210bc885801926de2acc034897883133e1400c411b823600645798189162625bc9378a6b049a0a4c588424d80320ff400c84c508fa137c10d8b0501ae2c520c4caf309d2006208dc01903122c244b6844d14d203d4179811a83130624582896f0d06062400c847d098a101c93784df14d61ec407a905d08920da458841898cc6006423e84c505ba4b04203896a8237046c224806506be2c2a023cb030032131402384dd0f6a1ebc32d83951609035e32d87b10f661ed482e903f0f5e062412f9046808f011c4b58b0316020c3c00c84c5085e100c8b187b10f661c7c82e903f15661c5c00181891609011e4f98b01008e006423e84c50d5225ac91e87c30f621ecc82e903f01ae086c582818908a642e458a41898d0645d4852860881af006423e84c50d5209dc2194047849a299a00ccaff000e2c140238af703122c0c00c863f0992035c04a84770cb6442495d8425059a097c2b48223a44e0cda06bcaff16060d0c0c48261000e041c07b80f501ae225c44a8a75001e088c50080d3242e2c82111c26101ae011c57b8aff1606001c08380f514ea1a6c5948895112e03dc00c818909323b8413d85b7161e2acc5908355016609a41ce40d795fe011c57b8007020e03d421c8b03003212340c48379160a0e6c53584f504463b8406b8a6905ba13c227acaff000e041c07a839b10b2215c07b8b03068606244ea84f514e220745379217001d13d657f80470d362bda1cdcaff008e2bdc21c84f50b1a1a6c1cd458d9606196c9938af489eb2bfc003848d1606011c57b8b05110e041c07b8439003206241118ee123da13d42788ab30ac6224413d439b95fe2c1458180190c7e12340c489fd073627da246caff031211fc245848d15fa313c4ff434395fe011c57b818904c22c1434d897b12f225dc32d868300320e543f787af20ba0d0c8d2900d12e5011e0238b0289a345dc18e811a88ef0984583404784c22c1c23b827115fe2c1400c9381008e4aec6df8095059a0b5c2688a6b051a2c22268c00701f2041a23bc9f301e2008c5334047960a0b4c15f804686c73f1c3f3426195fe0d8c57b826106af2c0c0788a6684c300cc582800704c203d48438189020e0d5c04a8477162a2c3461782cf109227fa23bcb05003222c494c879d1612201c6f3436395fe2c14a1986d306c50b161628afc887707946d0438d82c23a3a1b1c64f0b2a385a163c2df0876464a0b3c4c7057e1bc2026c489251602bc13187e31f3a44c418f80d5058e1d8c0b34047960a0d8c00c401d87fa1224a228fbe80332bf44b58c4f0312))) (q (q (ReplayFast.packedGroup 6 0x2e4c0678a8501722d6c0758a11091222fc13880871672030c13e8305023a2dd403683fd09ca1ed43d78785214248e431b87eb265a03245b4403d81d6284405c8b5b171e262c01e8a8500ba44fc5a5403d931602e45ad80eb14222e3c1388489099603d405b8b7507fa13943d887b50eb21ebc8508101167202bc0688f890c56197c312912d00d2025431b803d16d2146c7e98b7f08421e941b3856f0f8e1cfc3a88149048a091c1678e6482032e4405c84db0cd60c1c36585df16ea16f45c78b5b01d6284424484c701e250443709019150a1ec43d9856b16961e3481f806520e2262c6a286370fd610fc5b440eb81722d6c011818e817302e45c880eb150a4bf44c58a11171e02bc135925b0cbe18941ef8b7e81d72844075805d16962ce43248b9081d7284402e8b4b01e602b44c58489019e2e4c5c884c728221ec47e3810b0ab601945ba8fa524622da4562871f171d02e600c898b00462a1402e8b4b01722ce48758b7f0fd62e4423e82108173008c542805d169603cc16d91ef249a3f1c5bf87b11ca602e2067c05d16961a2c07980cf16b640d491e87b1098a2dfc0758a1111722e3a075cc3d1316394c5b440cf819e2ce402e8b4b05be2e3c8c985771032284484090eb27c501764c5805d172603745c882c909b62e3c36b87550c622ce416684390676025412f827722da284202ecb91098e037434892b50872023c973805c81bb0edc5ad40cf8eaa2e3a05ccc3d16d1017637a91e916e9013e5998b3b167e129c598403583623f9c0d4401185922d3c0118a89000e2e2c00c8011084e43ac97484951c9a029c01a8b3d0a760b6c5ca900b0f0648443aa862d1732040426b82f50d8e460c14f83330e8900465ca82c9169e001c5c580c100462a24a2e8287247a13845cc87b109ae3f1c8f78b3d10ca189c04580bb04ee19ac35e8ac9066604e40be81f90935003634592e900320b048ba8813207e182459a90c91501002627f8507009e4a9424980eb0b0a00441a492a700120174232800d119202e47d98e0b1bf232e41c488f701e2219a05cc0eb0022003428684ff003216ec05c8db103b6045a008c04f0b260034008834b0dc208ac36d400d801a013c1a4850d0a0e13fc0048e4d254a164c107884d09262414075882f00ba16ec2c287c1008a340a006c04f0692393442180cf009e0d240068009042a1ed48508243189a111c04a882501ba161a121d37d009d085610a8c471191085602792a50926243c10a8e531069085602792a50926243c1a48e4d10a61194464800d00121ec43da821511c60bbc438854f110609d412186431261090e225932b11e5085602792a50926243c1a48e4d10a62324312883484230b0411940cf809e4a94232850d0a22129484a8697289102061618018809f013c00880cf009e143427f85bb0965013e040820f1242013c28884ff0c960044286850701d616ec292840b1ed1083e49180190b6203ac48f408181d6234400c82150dae143427f85bb0a22192c008852507e6102c10885b1125620c44938917120e196c290828f20ea1c542de87b30f7a0d3481f871100ca083c0e98080842b143427f80eb0b76234400c80110a4a08541f9840b048616c4493891711d641d434382c112aa1eca121c4c70486249c48b88eb051e41d434386408487090c48c8833031223ba121c4c7090e137c3d9903f284a23a42fe8828844719cc78842119ae63dd2067c415019d07d60ea8e4a832b0f34457418988fa052a0b3c2c3287d02e605c820b041220aa08dc6a50c5e3ac40e68f1281d7004420780cf8bb20fa2065c0011bb6362c4458da080eb0efc7ef83d4808f135c9bd4019960601d40658af3008e008c53382bb00324fb457b82c9160a41ac57a40cb960a01d40238023057600641ab8b0315ee121c16490eb15ea1654119404781d601d415d804700322c1c4f98af51606122408d8af7160a131ca0882330f6a18dc2ca87af0f0a42840b38af30cd60bbc53380ad24e62c0421f8af9224e1bec0658ab304be033c10b8359029e3ef20b3cb05008e2c1c00c86490445046e03a900f01d701d4164811b03ea036e07c86910ab20c0c06d80ea80eb01d44b540d7890e1fe4623407580ea035c01189f281af01d400c81f501ae059c33593db0b7a08441218b05188e1ecc2b9825907c206240ca801884b300644ea855d21d62bf2121c0d703ea059c33594210031084606b81f502ce4f6c2de866b003229cc1f091e9163d059e5818a6701ae03e40fa8075003203c457b82eb160a311c3da87af15e6059c82b89f282cf197c57e936f088a2aca06bca670032035c57a8b051606311c9228af281af035c0b38af4832b4ce4875809507522bf20b3cb050032059c0fa866b10ca0c1c559821104b62bdc99c86bd09c63e641c04167817607d45828b0101162bdc00c816704b6097c1bb941e831347a44fd40d793e601d60238b0701ae01d417e936d27b608e414381f101f209648838189032a0774348855900322c14263866b09ae10e419b80952732097c13a913300a50656582864f0b2a34844478a668313035c03a910702370d5c57b40d795ea25ac03a80d715ee07d400c8489160a50443da87850f623f1c08d80ad0ab603cc0c4810b00ca49cc00c8b05098e2c7c593923125260ef45598391163506260568019091201d406b8af703ea) (ReplayFast.packedGroup 6 0x2e345078b891716204432d848f16fa207c541910104fa26240328b73040e507443c87710c6e10fc386882116cd093600382c920321b6c13c825f00320aec858834b069a2e5c543867104990d3615d80f11516275c341865b0fa204c43d887b50b5616c482e87af007a46fc987821924a50d2e5448b99142a22e45ca4021800e0b2480c86db047242c4164800716b22d7c2638a07050e29ec8b68dc11b061efc23a80211fae05121a4c99101c626021a3c5a303810d0e29c8fe8867f01041a0432b881219dc2f9867a864b16841ea431d8a3a0e142a192c485fb001c46f8b5885e3152450a42eb80d20bfc04640e7816a039a174c019058212a2172c217027107de0e081f685c34e8c90a93b085bb081c15e884e858f0be49ae42c598660b140e281c318bd0b1663481c918b90ae60238da11aae401c0e48d84856f3c7c3398f4a856b0adc15a8f08856f07140e98ed682ef05dc15b81cd06fe221477142b79d5e3a7c3398ea8856b0734754429f940a0b0450a42939e8639640e88eec85230064023c6531bb635740e88da08013002402341578012055a076c00901d90a3e004835c851b0024496411f8012047a145c0090aa109ee004837c84ef0024837426d801230a20d3c009034d09a6004932c816b002405a40ef801203ba130c0090b71096e00485d2811b0024046425980124572123c009263509160048804848700248fd423d8012411211dc0092119088e0048fb0842b00241da420f80121a4a0fcc0090a29003e004800e836b1a0c32d863f26160e520d8c92919e506a62fd85650acd063e1608aba82fb071475c41779e12088c77341718a02439a0b1c1d502c633b40b08cd082c705dc0b18e8882b3056473981c91dad05660ea81cd1c6104d609a81790f3104d670e816d1c9d04be78e838d1cb503f600480fc8257002483784fb038104169bf858882070e8c00c40eb8592001c5a48b8d05be0b7454182ef166d021e04382c9200d021e91d83d307a2021c0759183211616ec28b8105020636946ab8da71b3e04ac6d44103803204bc0ac81c31b2204d40818eb6826b070c0b881350256354209ac01b025604d42df8eda82b3358c02a81378bee3592097c12f1cd2040c733412f83863b3c76681038bee0152075c3d307a2021c0758103187230dc03a40eb8b32165c91d83d307960f4404380190206463c00c80751866070c02a80eb0bde319a095c52b003605e41c2927128d5021e45e812b269e0ccc70b83d10256021c1998019000e0b243f4812f0dca4e32097c00717022e245ca8189169904ae1e988bd1ff23102087cd6d0392366a080c2c905c903ae6308c630985033e7e681030e9101760008dfc8017017400588a2814b03e4075400b8016033c44e810111aa029442e80f320d22332052c0cf113a040446a82d30016008c4208489014a04dc46640a580460292080c0cf113a002c087885d0172008c44c88410a4e2332067c101019d043e07888c482032334005812d025e0ae401188d510821a0c24494110f621ef482e877520b6226417d88230d72006412f941c81d704b4097870681bb1f241f6400b801622ea05cc66b025604bc18480c304b9002e005800701ba00cc05c8841119a227446282bf272e2174843886881bb1a448e5400b80ba002c45140b980ba228a005c0b911762354005820100ba2174462880f1046210424c83990b6e106c456810f0079002e02e800b00462104034892f012a0a2c2488fcb0c3600f485d88990df2231205cc8bb025a04a4003807900ba02e424c8491125e01a445180cf918a03c442e40b987a213aa052c8c504e2210203cc77b0031017602e8079064e0ccc096812b014a180c0fb40a58012143c005805d00f20cc42808513064e05641998019025a04a4097874306561d1411d889880f30024287800b00ba029419785010a260c940ac807911310296094812b014a1d2c43b40a58082017419f82cd02520aec00c812d0ca901e6095812f0479017602e80190a1e04b409485010b760e8a02ec823003204b4094821b0ef60f4434d81e711760ff420188ad282e22a202ac009117e01e45428055007b002403c8a85117e00f45c3806900ba029418e88fc80bb02e45088b7f09062d6c0048079150a22fc01e8b8700d2023404a80b9142242ec02e8b3907762052043cb7f007a2e1c03c8a85017228440438b93172201a497e8b8f012a09ac95d40b980f2008c542407981ba02e403c8a108173021c5c9803d170e2e3c24c8b91209a16dc6278b6916ea2dfc23f83650842486459c8ee105da025405c910880f3262c01e8b8700f23e7c5b484ef171e034c2068b74810f00f45c380cf16b61b4c0438a8513162e3c01984ed1f3e28442318b6901a6492c5ba40cf831e021e45f823680f3037401e8b87000e2e4403c8b4b01f2041c04a86d31726021c16680b8810f00f45c38b8f22ea442440a8b7f0f5e42842488fcb189e021c1e78a11083a2ce205cc03d170e2e3c826865b1722001c1708b39010e2dfc3f5936f099212842124087807a2e1c8268b691316124487585b714220a445ba4079807a2e1c0038079076e2d6c00c86d305822e4c16f8dd280f303cc01e8b87000e0edc5ad80190da60cb41608b8f1726032c0da82c680d3001c8b7405d807a2e1c18582ff21762e4c03c8b4a807b262c5c78009007a)) (q (ReplayFast.packedGroup 6 0x1b4459b82db05ea086c09585da801b004401e8b5d007a00440068b6116be008412781888043004401e8b5f057600345b08683205e04243958020801b003401380db0311009e01e801116ba0424006869109ae004401e800716be009c97880f908c6195c0ef8b57014e4772008c2c9001b00445a6834d169e003462387b52142021c0c48023212a28140558090810f0d340088b4f169a311c3da90a1001a021c50280ad012325fc5a7912300622aec020809a810f0d340088b4d169e0034005897f00621b440458b2d0cbe0bd493180ed03be2d1a018c0190576021a008c00d069a006415d8011172a2634048813101e6042c018808780aa082c2d883f7010e1ce2018c2f500161b44045821b04ee175c076809b167613e427d8b8100821f5405981f7189200c488686e682170064509848902960154080c6d12766033e359809a812300441a68019172a0aec0118a13020212240854011801a0d34008818905de008c17b90950d66040404880cf035a36ca085c0012851004608580cf00220d32085c34d001a033c50a898f021608a2119c3fd08061142114ce53288e3df45b683fd00aa04cc5bc410b815a03cc3d887b51f8e42848f7935b0216448c59e8b7900ca1842067c34d090e003426b8019057650a42d585b100aa1b44067400d869a0aec1ab8131001a0d641148b971732121c4c88c4704661ed431b938f0f0a428421f90eb16de051c266422986b20d341ab813104520d64006834d06ae04c499f8021103243ac84080c10b990d66006834d06ae0aec5a68b4f16a2008434190eb268640ba006c34d06ae04c426a834d06ae04c41ae800d045342ac5ca400d869a0d64008834d06ae04c41ac835d267e204c81f82bb0d1608a426386a30c6e00321aec22901e62e5c5cc843d167d0d661a6835702620bc42d9802116a2115c50b4357869a002c0d7434d807a0d340c48b41007a2d7c1ab824f16c10d5e01e8b5d16be121c15d8c4704661ed4629878521420d5c5a98359080626021acc023140e03244c043578046281c2498699210e2cba1a6c03d16822d740848487007a0aec5af80270e5608ca16fc4891fb508a616d82df167d033e62c80cf022d080e0118a070f86458c5a983fd086d00f61018189007a0c3c003900f04520b5416c8b3b20322e5a114c019007a2e5426382bb069a2e0423e8228869b00f45ca80190576131c1a68229845226321a6c48509122dac61e8a1285a7081c00c420384060b2e00582368407403c01e8b97004600f415d8a130fc6414459d403d861e080c063803d004d09867e98b42807b03d48078203061e0aec16984870596037401e800b0032081c190877321021f44729944716da0ff41308b7884070b2c169834d004600641018a1485970b4c15d8359059606244bf82d1204a03cc83389370b224ccc4c342cb86b20d5c24382bb12fe263c11982cb0fd10d661ab82d3061e0aec00c80f10312008c49b898f13221f443da87bd0f5e1dd41908209007a0a54165897d2216261a1abc0f10312008c15d89370fc60d56858897c85a70d34011827106aa285c1ab8a0505a618c450a4357869a008c187905102990d561a6830f0046053406185c90f950d3607881888597002c0d78023057642c4268814d059a0c2c5cb8a1713222cfc24392910dee0c343c586370eba2dba14dc0c916a5093e00581af0046281c24490b1165e4a2c16684d0849b11f42448a0c831304c4003824d05960aec5418a89150e06240db81c320322a2a0e1c4870bf106260988007049e2a0a098c0071506062454581c302610626126800715060b2453c801915120a6c875808b150201540c489448537001c54189d709120b2453c80191512002c15d9429042216c443980ed00a9093e0138a86849b2a2412689d714ee001c5418a87128a189492d8a7d151a2a02126c01914ee001c54182bb038629ec12692e9187a18dc4a28a7d040e121443e8a86849b070c53d8019000e2a0c5408f850f7a1dd45448945283a14c454341c380322a240038a8303862a0423e82c914f221cc10841c383860b2453c41c39512001c54182bb0d0e4ba45438637205d06de31b92e910e504c60108a86804f009c0108487000e0aec5af8a8917322854138928507ce2cf480c8b4e804f009c4a98a06804f00840138c470f6a04c4165800720324bc413f8b2f029a118c34c87cc826303c462387bd0eea09c400c941d1289009e32c8b608043121c00382bb0d52196c01386db00420d2c34194110c6204c43d887b50f7a0b642d5905d0f5e1dd44eb88e1237e4c3c19085bd0abe17b4100861d0079009e1648019090e009c4eb8a8914f2311c10887b50c6e21cc3c290a1128a10fc0a38a7c804f0b2432d8027169e4c9c50a40278592121c15d84c70d06311c3eb824f0f6a281431b93430f0a428421f897f028e2d0a010c65b0d52121c265800705762d7c45288a114f6281c36d84c70d0602b42bb92c7244a315c127813106921ec43da8b2f004218e431e905d0f4a42846e891bf08b6448c1e1858f0f4e053c3a080271b0500863598021057606dc00c827506620fdc09c8d6d038607443308d9a836f2d7c53d8a070c322d02010c6b305920a1413c825f02ba00641648007057640640a7824d16be2d745ac8b6100421a0c14d81b6849b001c164901904f2097c00c82bb049a) (q (ReplayFast.packedGroup 6 0x13942eb8319006215f43d887b5037207a40ed83130eb21ebc85087ff26622b22086c4db061e0034077853f021a07cc97886651eee0e7a086c4c709b60c3c12684e125e21ef43ba864f001a0c3c335814d0032507416187e91e4503be26d80ee821709d411a410585aa02cc3f986e881df041407880ef021604340788b4d167634f405982dd003104361878b7725e211cc115410b81e22634a1782d5167503be077810501e2042c15f82951699042e335830f25e20414078800d169a0c1c1688dd2820b2a1c07784c7188e1ecc3da87bd207e1e148508775020a042c53c8de720e2367454081b714ee275c9db84bd25d629f40a38944820b03bc082810b801a175c1808295285a4a0453b84630cca3ddc06b8783184d041653f80ef188e1ed485087850f6640fc2638a791bce41c45408637036e275c21f894514fa0ff406440ef951203c45ca40ed8782109c249934706e6199c14780ef1f6d03ae2f5831c81cf0574209407d87f201f2062c0c5058d03862648174819b18cc075406b85860432025c69b00d6012c4c0406b80962634066806b00960064138865b01c2039c40f894481cf0b0c4c740e1819a01aca03804b0032106c003806907ae185c8e88fcb1bc6025408a82cd130e442407082bd213626a2070c2cd012a261c8848115018e06cc07a848f04e2426c4de89a9020a1a2c895855f036224a449a40cd8096501c4c8406b88360e6449b804b8032106c7e5940700d61a6c4ba80cd01c228cc51b8a351472012c51382c102b60254034404b80d6012c6f140e1819a378c232841b280e01ac34d80e1209a039c7e580690032185c16680ed17f22fd4267865b021642ec5d0410b97e22fd404a826b015e314c1bd40ed80d2025416080ed17ee2efc5f99051099218fc5d1930304d6440a076c06901da426c5dd40ed812a442484d8bb881cf3f2c5f18be117ca2f7403484410c2d0386066904d08363f2ca03806b0d3625d400380690c2e06cc04a82cd0d822f945f18be122122f72066cde308f6413420d8fcb280e01ac34d89750bc6001c076801901ce185c103815d059a042c21d820705860af40668bd91822414414e8bb2819b01a404a80cd181a2f5c35f80e0819b09c432d831f153a2a6c3b5876f20ba42841e286ad019a150c3448045121624340c58c04821701a450a80950b9504161e4810506c103b620d83d700d5028e61980a3038a073463b40a398d2071c641406b8fa6501c20d800701da0e64073821901460444095814b23a2006410382c31dda042c0b783f900d62a7a0b7caa50dfe2a82085c10b13bd052e20d839901ce12440b7800b029505be20d81110732275c0958111280e03b40518271091e05bc0c48045153e060491c418981da028c088841b025609c40b7848f280e0e640c086792472195c54f83b910aa2a920c0c7fb0eea507400c416f891e18dc711844314fe29f41a78095071d052e2c183b3022504ae088869b14f504468e880ed01461a6c095814b0262044407680a30d3604ac0988b528297106c0768399014604ac098869b140d04c61c980188257028c07894070d362d82089c2470ac1028e5439407172e106c1cc869b01ce03b40038b5d0432028c341812b0226019c5d582d30f7504ae5238f511445044e341917f1675028e00c82d9040e0b0c0518ee905f221fc16c820718a2028c3b583631455042e1fc89dc81db2a2434d940716be2e6420d8399172a0064103880f142901ee34382710c12064c406807b222503a601c800e81cf04e434d828508361a6c00c810b01d2378c24b849101da160407382c307b103b62c0864f00c2314c0768cee821742ec1eb8617034e079408540e99bc6118441d849708c61a6c00386cf279a4ecc83d82830b023c9407480188217001c141878f0ef103b645388dc81d70ab445b40e981d603a415e8a9313522f5c5168bc901a62f12075c2c305822edc5dd8a8f133e2ed40698a2681cf2d7c5448ac9142a2e5487b8b9881cb039462e8c6503a6317a072c0e5039e075463b40e59906074463440db87420014437409181223c0a04dccc5026a026c0b1816f0302386a04dc163198a33040b68cba81230754721408b98e631d42614087833604e201ec45f08e20392018c23b2859008614a8b488023314400c400d801a001c5c4800d000e00445ac8021004f03c45414021804e036c0138011000e00345ac802300420bf459b8b49059e0c2c13f8dc4804f00340038021166e2e34006800700222d644c480191716081c0b34021801a001c0088b590046283c15d80c3171209c48438b8d21be2d2417d8f828023009c0108327001a001c0088a0f1716002c3688b89171a0b245a487e109a20622010c021004f00340038b8b00622622010c2bb00420fdc0068007004201045618019040a2622010c021001a026c07540219bde003400382f315060b340088a0f05922d2489d873105ea0bb440d87008023001c0068989002200c45c54011801a001c1648b4917161a1c00582bb002203ac5c6802106622e248c98813207e18245be80a7092a039a010c007001a00445c680210512001c0068011171a03ac0118a8305922d244c48b892326206481582ed166e044c032806722fa2dca010c00d000e008c54182c91692006415d832f06460a5c5c44011801a001c0118a8305922d2400c800b0116) (ReplayFast.packedGroup 6 0x10fc14d402780122d040258b5916be131c006923d16c22d7462387b11f8e47bc59793b7060e1304346868f020e43cc0e0822680430024010804b16b100860048b5f004229ec008800d004e2d541fe8067286a1ef438880191bc2380c1e8808303a63842013c0110012009c201941716a5009e2078e02804300245af8085008a004426382030f6640fc01085ab00da1a7a010c04507e600440048b5f098e080c3da90a10f0a1ebc3d8905d01ea008c0108a07091200245af8b5d00c6009c30e408580121a0434187ed16c101b60048b5d07e600445af84c704061ed485087850046281c62980c908322d4a031c00916ba281c008855f225a2cbc9d98b610cb619f433a83c318a6160c14d4045802200245af84c704061ed485087850f5e1ecc81f87b120ba03d40118021140e002c5ae80270c42188c2d5852d0abe09ec8968b61165e1a0c13e91570d3e2d54036863718a60ff4064826916a5009e00485bd0bae469c5b040218f7a1c443da90a10012281c24480110402086455e804300c62cbc13e915716aa01941294011802225140048981003b0bbc011800d04361acc3284011931e00244c0821b001a1a6c4c484c700221b444c68991090e196c00e8937247a18c43aa941112fe0b344be87b5066e042c3d7825f12ae11d433e813902f605fc6ab401d801a00749c8897c803b1d544c640118012260410d8019001a01441a0833d12fe097c16682c111550026006830f0012008401380111322263c00e8045069200641618838808b00840138011001226444c7801d09b60c3c006800b0046440449b87d10f6a1ebc36d898d0cb6510c31b87e904fa01b421f8985048e260c1fa9404803b131c4bf836f1319004600e8021001201145438b970ce22e5416c8010808b02140228021001200740788a8b151206dc318831103850216022801d0042002404280b7090e03c45458a89036e128a05bca87172e19c456382d927dd0216022802109b60024187802704f24c1a022c02109b6002418786db003a00341a580811bc10076013830f0042136c004800d0046007402287cb0db60c1410c94231df5011600e8027061e008426d8009001a0c5418b83050db63cda00ec02704fa008c0108009022200745bd83fd004213943de8711004e03d48ab8065093e006200ec01900460084088802701ea455c03680450f7a1dd400e40458016394c7c284e507fa2dc40898b62803b50745ca8021283a081c01380f522ae019401181110bc6196c5bc8a15119e232c1fe801d09ca17142e387b50f7a1ebc388867d0cf202143ca863700862db40c5843f1705009e18780210012006401380b7167e2cec24380c305b229dc011814d01ae011459940d7816e002459f80c305b229dc0118a03061e0534166802700423e8c0388b31023a02ac27940c3816e2cec0048b3f004218c459e40b78032009c1038009004202dc06182d701ae3e4433840d7840e059c16b831f04ca2e52061cb971516121c08240b78032009c103830f00120084011814d022201fc5cb8a170c4a2dbc7d18b7b008b0ff427287bd0eea011203fc2d7063e1dac3b9905d21024afc82d4027801200844c68487004d01f60118936802f122400b87d080f72a240118a14808b081ca0e831f167a0b5c5cc40319bc238440ea8d6c804f26444be8431131d0086004804b171a2e2c5c48989004204c454140218012012c5c5830f0db62e244c4800d0046283c1388019040e0b0c792824b1ded002602580311712009c018804b13120024006910700120c0c0068509009600c45c580210d662cdc2eb8019106e07a4161820703b6209a004c03100962e240108a0f04e22e2c03f8b49057e00344c4800916ce011403e8b3701860c2403d811d239233f430d82d319b501f6167830c80f7283c4c48b67008a030c184811d239203d40068cf307f202dc5b940098062012c0108a0f16922e24005841900f62a340898009166d01ee5c582bf171200343278b7d271a01ec7a34021809600c40118a83171226245c5807d16ce30f40998b7d271a51745b9806705c22cdc0108de70b8250da03ec04b0062008c5c58b891506122c03e8b49057e03cc1688529166e08bc9f0407d8062012c4c48a83171203e434885d516e601f414a8b3680ff283c5419323169100c60778023006201fc35940bf85860af45a7407f81de00c4187802301b20a12018c0ef004600c403f811128221ef43ba80d7022a28144bf8b4d04e204ac190820d017e2aea08ac115059a03bc06b80c3023a10d403f80230222003415f94290b5602fc0f081e9027201e206bc07f061e03bc011811128221ed4850800d0062053406b82bf1b85035e502897f169a035c596412b810201fa06bc0d701a2189431b9343012a098208ac07f01de008c08894110f7a1dd43da90a10f5e1ec43ac8031022a0afc502897f169a09c49f8831f1576080405f81431659045603f80ef00460444a0887bd0eea0c6c18780ef0046053405f8580822312242438a1280ff03bc0888309018604740328023142a12244c7823309ca1ef4388807f017e2b22088c0ef004628544c7823300622d3c59e8263059e04447938b950c4a4b22088c30b01dd043613190cc806303bc011830f001a002c07c86910a1214fc18181f3021a08845ca814d131e285459e84870cbe189411980af16da))))) (q (q (q (ReplayFast.packedGroup 6 0x11842328038811b076c096801d042e086c199858b2706070421c808d01120f2425f83c7011e003c7f992a325e90236235842d25ea003a044c0f9251a130a036c01d042e086c19a833300da022409a812f074e1d32044c333066a086c10b801d00da00640448d5b03aa3cb474483a702ca3a62044c333066a086c10b801d00da0064044809f074e358a044c1d502f2058474c83a71d2d01b600c808902c6356c6a9816b193d001602c81dd042e086c199806d011a139c10d86d300aa077410b8201003241342db80930b620014577943d15c9024e56f8ae715da2204578408d80aa00648e7858b093a37f40ea85b1035239aa042d1cf0b1501b600e821704360cd404f904d0b15018e48d8063039a075471740639da6072473640598666040a027ccbd039a331a00ec333003a075c00c82e50745007610b87cf003a078c19a83331b8637746ae83d107a6375c6ea804f228e3762027c01b02f203aa00ec2170f9e078c0eb821b00320f4402a804f200a0072027c04f039235a42f58d62809f365c2f58d90803b364c0e487cf1ac9001619a904d00961b4c02a8005200e4bb41e8821703ae10e47e58399012a018456093611989001610b806303ba16a40ed81d700da001421386af01fe0162002c04b03ae41342c5812d065a0cd400384d3009e007424c8399016a0f3c136864f241e0f1c002854101fe07b40ab938a803b07742d4806300da006402581d703b641342c5812d066a001c030809b003a091497d846908e6016401c8222803b1b4c826804b00aa006400e89ee809f07742d4806300321b4c02581d7209a162c19a8055000e095c027806113de026c00ec1ad26d22afc2d8801c809f413402586d300aa12641cc920f07e60254027406d80321b4c02581d7065a001c09684d1066a413402a84c1019a041c12b809500da021424c839907e6013e2a9804e810b162c030809b158101b63698491189e147c9b48ab913d207fc52e4063842e018a033c6150ac627b456691a115c1018e19a904d009601542c593611b950166096904d000e134c08384c31a9212fc1cc84eb011e0184230846501d1013604680688043056448e401d899206d2004c0210d360074026800900320034029c19500a6073c0e2923b1aa9014e6c281c92476355a026c0210436003400480cb0031007610d80208013008410d8021009a010409c801900120046006804680130044010804d0082097c063801d0012003402c84ab14ba014c3688ac905d2497455d40598042013402087cf0b3a004402c86130c1a018c0e0838301be10e2031c04d00220034005817301be00b412140598b3a07040288020809b008410d804c80a72b0c52e8ab915961d54563404d80420034022800d052200842ce81270042003419b4011809a0084008804104360064006804723be0cda026c0210022010410d800d008b4b3498040118022008400c8009003a018c02282050436003409c82b900420b9c0048021043600341408336808b2b0c55c8a5d0ebe27a200ec01d0041010e0878de08013008417780210d3600240108011001a002c0218b8b1712011450780ad24e60bb45c691690cb62d2407c804d04b62dcc0698b6721de10fc12f9351045a1912026ca0f015a00849398b8d22d22d2407c865b091e00440058b7d1de213240268095048a024c007815500a62b0c9a8915b2669014e010821b141e004402093d300ae47245b3917d01a62dca026c71d2206109401d912f26a10116010800d0089010e010800d0086011610d939080870084006821b05da0cdc01092730012097c020804313d22b2c5648ac7269245b43758aba80870084020821b0022006400682051b6204e40238d570c1a0ac40b9816500b605546b840098012012c54140098042086c01080110012297400682ed0702275c5438111008609cc54484c72822014c3da809521420114891400980420044006821d00820ce45458067150600244eb83810e0643ac05d8059059a29e453e80c1150e100c0264067801a14640104009818e0084020821d001a002454082ed216a053c03385a10cde1d843028583159d019e176814f012e3f543079083024a19ba004c00d0042010410e833915162a1c32d848910b6217c11c8019001210bc2628f850f621ecc3da905d207e1ebc1768097151221cc110857522ea1a0c8df82110cea108c171869f0a8614743b385af0f89011605680ab00420bbc0058a8700ce2a040368a7f008a03b453e406d804202b4177801107fa2a240568459188e503c3da86370f0a1552033c0ad00420bbc5438459002210bc03383fd151221cca074067898a10bc01082ef150e122453f8067151617343da87af10e648e2033c6d1249d018e0678020808b0044010800d008a018c056821b05da0cdc12f84f280c700841778011150e29fc72987b50a9e2974010821d0022394c3de871108060bb42ec90fa808b0114008802100ce01b400e806280db008400e8a7680cf031c3598021001a019c59f8b3b267a15da033c1090022018e06386250b65011606381010041009e0c78ac880430034010804b004e03e436d85d7052a50b434883010cca0acc7bb8106804f00240258b5916be009c53d8023140e12245a0804504220062022c00916ba012c5ac8b5f098e004410187b521421e141288b5507fa008c503863718a6) (ReplayFast.packedGroup 6 0x46e2fb80e8822b003408d4031801a00c2089c00d0379044673d81d51ee5043e00683a2807b109c901911f007a125412c8478820f041c7b78f6b0bd23c32083d45f1e2617942f98f1481bf3d140ea8e6e8177000c06940078a6a0282001c0190006050402080bb000e00c2001c041000e000c09c8217067d000e00180bb808202ea001c04101be02f432785410012000a06fc3cf09dd000e02080bd1f3e0064003858b0006027c06f83a2820b2d041608b5e81ff239c16088fe81df3f343a440e180821b8206fc4fb024d023e6458c8d18e6179463c40879d4e0734776404580f22ad47f3804480b7011c15a81d3039a17c47534047808e17d427b40479e8217cc776404582ee0114353817d056d01161bf81d3038a3b72020c00d0002016c19b8041000a011425e8fcd1fb2023c070813b0b42021c6b88da91b4a02746524045803200040208c39000a30dc02280ff001a016c19b84c30b4a017c0238d5707a60f446d28da70a56006c00480e9211636a41c285eb06a636b43bf81eb0e7635c40b2946a80b701140008041186e30e400281270b4a169c9b54045800a000400c800d008a0004006833700be00140838018808300040068019000a0104082804708724c02020c0ff008200140008019001a016c06f80ef200e48ec1e882b3238a12e400480e9072e044206fc05b066e006402385a102723f9c0c2806103a624ca030ce051bea32cc04e8d7e80b70064022d1df024e3de40234041800a000400c800d008a023c023900723be0f4419b810f01be3f64a09804100c2016c21f9152822312b40e781371ac5043e0068001000a00640228107808e041621c9006808b0014000800d010e0112077d23b011f00040068019011e15e4023408f800a04140778103001a023c083410581de040c0878105001a4c12087c0ef084e001408183d32106117c085d007055a3fea082c0ef020a000400c800d000a477c80382ad021647147fd410b800200341c093dc820b0014081c2ab200d03be00680190a5e03ba080c691289503be000800d00f203bc150833681df000400680790382142c99d823081db03e414540e980120152073c0090dc1038e30f832b00a903860c2813881b7091412e40d98012087a06bc129025a01e2069c00915b50246149809103a6073c73640cf8d2a2fac2028bda8197003408340c99bf2382c65c809d1b05013e492804f03aa072466b40c3857a0b0c47840c189fa1e0a05dc3d109dd02de15f8b42816b3bac66d8eef013a39fa055c937015a02bc4a340a9801a378204fc33b00020cda04dc09b01c618c44c6409b916624da04bc3511f9e109c216819d0152003404b40898b420222042c0851925025e25d8106811304a4216845d027205042999365001d02160e98c7a80cf00046f0405f808204e202cd0072476010a029c00d0f01012691d8324807317dc2f581fb1de607247244005800200340028018803b0a941518ffa800b014c065400184360154024800507e6085c00c801d0bce16c4000803900ce04b40ee81db00ee0ffc2038cb501b6305200ec049000a085c02f83ff080e101400e8ad926962b8a00ec335003a012402c808526962dca042c01d042e0cd4044405f866a085c00e80050092017c04280590113022405d4085812e256a02fc217000a01249a5805f12ba0fec4b0405f866a085c00e800507e6016402f809f027a23941d7405f8436315410b901280b337346bf805900be05840cf8d6680cf270c1fd840113824d2c4de4049800a0fcc00e821704360cb419a80190da60154033809b0092259c04280c080930fcc7e58987009213244b2896912be120434192890d3e17ac137409b8bce17c400081dd209a162c70340678436015400283f30032019c2d88001015607740ed83ee80cf02dc10d80550da6001400e8217065a0cd405a840507e63f2c2c5809b01822b8456b8add0b6e12647ea8adf09021a0c264863f00ce4a22060c05901771f3c04f409b880a0ffc1f98fcb01562fec5fe8ad51802132404d40b7800a0fcc1968616816b00141f991ce81570ffc202878681371594240863f251101267e58987013601240708990809313ac24b84990b160124073806119d5026e04d84eb09323f54133893e81373f2c4c384c90aca120431f92891321025e200840512c102365c58407131d01be1ba806f07d5001610b80050f9e0234002801d066a0ccc00c809f0136025c29b851703ba076c1e88dff1a32358c6bd88fb1be1026e002821b013602862ce85ba81370014199809700310236002821706660064296808d027e025e1e8806c811b001410d859d2115022610b864680db36446eb81c91ac50016172800480b301646e6405f9b9a35fc0b58cb280b335fc0b68e04807307740ed8d1e800b016400281db03ba007410b821b0666006403680390112017c3ab809281130de404983cf074e02246b38d1d1c1a37d46bf8e050a3a23ea044c0891ad234346a98d6521263dfc1b5408983aa37646bb8ddd1a2a1794050403980b2076c00281dd003a086c199801918760234044803901260f3c1d887568127358c6fe81d51bad022600e8059025a076c04b800500320ccc19a821700da30ec04681dd0436088c121809301121d2204bc46b08ce10b40744093825a0f2425f83c7011e32bc1d7800f007209b475087288073)) (q (ReplayFast.packedGroup 6 0x26c4c84119931e00240f981491395030607a84d90d2207542b885a7037a118c060823a81d718dc7e9803281630db401940ab809a263c08c898d06160c1c0b182cd017624dc18093ad017624dc05580b1130e124409d40b184e203ac0584163817624dc004894f13924e5c18089a48237125c01941198236002408c80bb126e263418583070602058c0bd816503ee00cc9b993d083ef02ec49b849726ea1b149e7409b8fc6026a073c3fb0fea1ec48b840018002039a082c0010209033e00080ce829b00040a641f380021c8a0f2c00118a506f600092f0835700048a840d9800203620bdc00113250596000899e82c700044a5411b800226d208cc001136104360008b5481ff00045f440f380022d02077c0011301034e00086de8187168403c40bd8002030c07f40b7a7ca263a059c3af006502c64a38f4f129102b6826803281330ef4903803280e300040258722806700cc07440518d760194028403380e20b2c0194037821a45c2019ca7d017a00dc4ca8037023600cc0588b6a806701c45b38033023600dc49b826301322dac08d80370bc626849cb8164813300dc5b38071006624dc08d828705aa02cc00c820900d60c7c1948c0c806f01c408d8213006e026405982d5015a2d9c0198a3f0dd209943b5931d1f8e250c51493b10fee2d8a056c11b01320b542278b6a813302f459840378002046c1098071017a178c01b8b67080e3df405b87b70fbe05a45cd830100322ea439386fc806f046c10980bd006e02645e18ba701e6098c74140998236084c05e8545277a2e6a01bc0ad023602f414380d304e2026401b832901d62ea204cc11b0426034c2478271015a02f42f182d51752236c00c82c30b62026488d8131174a025445e85ce81a7303408d80bd174e0b5405680ea817b02f4038c07116dd02f608d8b6b01e2421c53e40b785a20b7a038c001016e03e403880cb012a034c0048b6d0d52046c36c80bd0a9a2d9495d8b6a80e301c408d40b780021aa400480b709a61c8c36c84ed08ba11940b180f51f66046407a801907a203bc0f2811482c7000435480090db2058c53e4165981615120b1c11b01e20594054414980320f440a440b796da046c05b816282cb046c60682bf1785058e00080090d521b74054411b80022d4a038cb6b02c6046c074800103561aa42f186df00e2178c5b38b63083e1b8a08dc11b02c703c453e411b82362d9c07a80e902ca28a44d082131efa0a643d88b9b22ae09f4032816282cb059488080651d9619745b14165890e059449b8a1d0426099403f41658bc6121c1388b3105ae01fc9458c0a823728245b392db20be20543d7865b1b7a046c98741638fea2d8a0a3c2130d75049e00086e1015103ae035801881330b0c04c405181ea047a020c0f90379000602080008007002436b4001800600040288163003200c40a381630b3a028484581270a6e0f440ee81d701d5051e0b180430031017e0b2814700be05ea0a3c14726ed059600281471e2503ae7018e0b1b0637e470a8d6d02ca006c075416383e604e2042c08502c505b663e816d03a632520f9c041042e07ca006c00d0c75016e006805a808f003402340df801a037a043c00d010d07d600693c881af003406b4039801a00e2072c00d01c902d600680b48127003404940a3801a028a027c00d009d0086006802080c7003403141f3801a0cfa0f6c00d05890246006809081fb003407e41e9801a17720f3c00d0a95078600688ae83bf00340f341d5801a14220e8c00d0939073e00682ae839b003464041c9801a4b3a0e3c00d1631070e0069280837b003410741b9801a3a3a0dbc00d1e7d06d60068f188367003467841b1801a3aea0d7c00d1dd506b60068dd48353003474541a7801a3cf20cec00d1e8906560068ef28327003467c418f801a3d520c5c00d1a6106260068f3283030034790417f801a37720bec00d1d2505ee0068e6082f3003472f4177801a395a0bac00d1ab905ce0068cc280f3003403c416f801a31fa0b6c00d190d05ae0068c9c82cf00346734163801a32120b0c00d19e9056e0068eee82b3003478e4157801a33ea0aac00d1dd9052e0068e8c821300346bb40c7801a3a12053c00d1999027e0068da0811b0034654407b801a362a033c00d193101660068d14808b00346744005801a3bda000c00d0032001401e8059008a0004730877d1dee401c02fc1d1026101160068059000a006402f923b028213ec0e080451711016600680050032019c01ecb49004f0b045c540058082009a000c001003200148038010804f009c006801901d216c402c8e10804f2d3c013807b131e003407980270082002c00c815501d2023414f844d1732135c3138b3d05b602cc6248b83084e029c1cf8495007a167c14640278082052c08480c7169e009c5cc866d05e1009e006814b015203a4056801905ea0cf404f821704be009c258898e82ab00340208de08297002c0d78a88829316c4098414783a607d2021c00d0085050e0068736827f00346eb406d801a01b209ec00d07a201e2085c00d0519040e081810a827725243cf8946826f003448a4135847a4be2099c0410db104c60068dda804b151c0128241044a0522093c00d024e0cf2097c00d0ef904b6006842b058a04b42ce81f8825700347388f4903923b52092c00d1bb104760068fe71bb1) (ReplayFast.packedGroup 6 0x38402a809d26a61b3433481c109f6332c03e807e814b00c40048132812b00c40d581dd001204cc07c8101285a11a46a4403187a200c2049c0d3022902362378d4880e3046c038408385fe03ec423811e8103167c7d340138c46004a03fc125026217940bf40418082008a038c05501c219fa036c3ff008501ae05b813080d30c0401140658602031a02ec4eb004a101408d40578162010e5bc82c3021900f61438050806f00dc005801909de316c62c80a9004a03640ae800900aa1014203803d01f2015c1cb83d31c16010c2f581dd1c29015e12481dd022d00de01b8db0808737e405981971ada010c090403b80e2034a012c007004a01b400c4025800e00ec00c805d11ca497c1e98dfb195e015c6f840078076076c68c803b03ae07746ff8019188631146bd804d0b3a401c00481d9050e3f9484580071bca040c6fd91f51c0236e43148024809b37f4049925f1bf61794074403b9b4e00de00c81050015008e01180f300ca013401b84db0012015401d800a80cb0024032804d809a2cb2032c055004603cc032800b0e3200dc109811b14f209c403484eb012a0fcc068872121421c343b7808303420c7a032c07f11da019411b8a9080cb03cc0268b9d00120154005803709b600ec011404d81e601ac004807f01720c240268b490322019401180f30016051c02a407f81e601fc0408b49011a012c02a800b0426008c5eb880f05321cbc549408d80fe2f62040c4db006e008c03f8b9f17ae2f6445c8a9301ea09f48ab8bc900ca039c074407f81d203cc2f18133010202a203bc3bd01ed008e50280f3004601ae5a680f114f1014603e800c806f002c01b8b49047203a401185d1089e2d3201bca051692002401b403b8426098c16a831f06522f4416a821304c60c7c3b58fc70fce01944a180af053a06ec00c806b17922f64046919a806f002c2448263015e08e402a8407042605a47be80dd00fe00dc3da87bd059a0b3c850871101aa00ec028801900ee029454980f52756047a028c2cd00aa084c1d288f500a1041e17582ff039d03f608d84ec81ef02c41f540ef8276011a06fc0f70269033e088818e80b716ac02d4053837e014a063c1cf01f902fe1bc841e80670eac01940bd875a00ca05ac40b006502ae1ad8032814f0dc401940a58586003204fc5e301c1027620b8032808f011c098408b8416334a044c19f08ce0224619842907d600cc0458207038a033c0b7408b897612e46368c6f070a022a00fc3af0066027404f801f19c1027e1c2838b19bd02761d780331e02338c1c38efe8137077c0e3838501561e8c7204057875e015a043c08703910236208803280f703840a681f5017d01de05280bc80cf1b24070904d2741017e612822280b301e42cc859b0a0613ec096918f0985014e0298018809f000c02f404581a6017a01fc0df1ec1008608380e8803f3bf41c48f00802719fc02a400d8012049c009809f00ee497c00680670a7a180420b8033003e008402c80bb2555007e03b809f0026497c7e780d90306013c098801f00ce047429e804502ba002c04d803f07120f8c33981b680cf05040094045813e004c03b925f001a03640c180b48043013c0988021013e004c03b925f01b2060c0ae8fcf0366064c022816102ae05ac29181e70bca19cc7f194150ad9016602781310042027c009807724be03640c1815d1f9e06cc0c98045014e05840ab8167068a148c0f3858f0bca048c3398938809f027c03b801324be056a010c077013e004c92f800d07a2008200fc01f02b10086077809e803f06d404e80c68027027c00981e3013e004c0ee801f0c0e07842968fe8803f01dc00683d100ee027c00981dd0262013c0108137013a05dc0e581b08027027c03d801f03b6004a00fc09f03ae01ea009c013003e01dc09f401f814e019c0b980770366006c2958193013e03640ae90bc802701ec03b809f01b205740c68013036605cc0c980a7003614ac0ed81488027027c06c818d0346057403d807703b2076c02c83d1011a05e40d3818b1cee06040be81890026007c11f8ffd028902360ba80d902ba06340ed805907a204c408490a70e6a1d0202cc059001501ee0bf807b0119052685e806680f701dc03d800d02ea027c0d6852b01b205740c68149120204220a4c0130292052a03dc3d102ea04c40e5807a82b70f4400641558a563ff20a4cffd214d04fe0d68125013a042203bc09f079e002c0a481db011a016609f807700b105261e981e0827704c40e881dd00c617c40104119897212dc2608844813f002c082809e809312d40244105841603a2060c419006502d605a801907a20304077c1dd03c103ae35b80d281830f44098811d0b4217940c9817d013a069a05ac0190016082c1e780b4817f193c0f28f30816f02dc2fa85e7032902de0aa85e9033902ae0aa815b070a06ba04dc0a703520e240dc400d875e0034019407d817e041202bc3890065002e0778d3d0015005e02b803280172514077807d002e002c0554017931201f405b80a5131e0d5404d8937002e025426d80eb0182261a075c98f013624dc1aa925b131902de04d893706aa263c3e887b50f5e005c04a8527001226944c6925b1f124f4407589868137141403ec07d013626444c7835505ae198c382800b13120bac05b409b86aa263c2da809b0232271204dc355131e))) (q (q (ReplayFast.packedGroup 5 0xc00a81f1003b01dc021401580060264021400d8022002c20283ff000603640ee81a50132010c0064011802200547f38078802b03640cc810e8023002c20283ff080e000c00a8099002203640d280ad001a305416180fe802314b403080530062013c1e583d3001610140018011008201f402c8589009200740cf8467017900ae001800b0032082c0158c7118de00fc0ef8087025214cc0288053011900fe01f804d8a5a021201fc019000600ac7f380908057000c06c81990056019c095402b800603640cc802b03ba013c026803e80cf03640cc800300c614b40298015011e00ec0348066812b046c019400380060062041c5e308a901c62f180708047020c01140938bc603aa044c5e3011100ee2f1803a80cb0194011408f8bc60462046c0ed0045019e2f18066803b007401140858bc60282040c5e3068501fe2f18fe480fb050c011407b850e0d1a030c5e302e101560f4802280a7178c62a40518bc622f2027c5e32115012e2f19274808b1ee40114035850e401a018c215004500ae0df80228043178c2f0401181f2008a004c5e301a5000e001803107a20024980801080130f44001807d03c1000e01883d1001603e401a802b033e000c269804b013a103405d85ad1f4e061c0cd8021018a0024180869103864f746a4400980aa041c05d84d3008a0022010c029006211a40108557184a0aa40fe400984163e9c06280090101011602a820b09ce36c2004c0a3011e31dc0f785b1256231aa001c0f9001200840de80f900120f4401880451a92000c0b6404587a200c40018084804311a4046400980620f4434880210012024a010c691096e12e401a802b033e03e401883d101ae002c06682a9008a030405a805501a6082c0108efb1e2607c40f585570b62020c06d92b0808b002c01883d1006a00ac09c82a90d2203340cf818703360954004805501a602fc105802107ca3bec78980830b624ac2015c03501f200c41e883c7027a461c0728d491a9a0a9c3488045009e1a4401880530096103405d85ad1f4e00b4014802b03fa17844fc83dd0d66054a01ac3d1006200d400840458062030404e8044806b3f9c03d803107a2035c09c8035030a014201ac0f9019604e401a814f02a2091c085806080f70f3c018800b0096027403f805480c3002403d405180620f3c005806100aa01fc04e805080ff082c4314061801a0f441e780310182218c0e9806080a30384064403180120364018809703060d440cc83cf00a203e403f80c90356034c3488d4880ff134c00483cf01b200c40cc83510306025c07c8d490d2204cc064403187a2043c04a83d1006207640ee8009014a) (ReplayFast.packedGroup 4 0x2c00180e9080a0092003c0e90016082c00884050006003400380868023000c00680110026168404840138016000c002800d01c6004c0f8807700da011a009c00d018600460018005001a011c005820b0026021c02d83ff1e26015c0084013801a000c005820b000a038c2de804703e201ec03b802300860ffc78193c30b622a22006c00b04160014001805307a60f2c00f800d006a004c017806f002a00cc008846300e2011404140158006002c105800507a6007c009802d0052003402584050116390c77e8d2f02be3a0400d815520f1004e001800b041600141e9801f001a012c030800f085a004c2028fa7039a040c06f4013801a167401a83d300a600140018013006600442318071008a07c403b802080270014001842d001a00d42ce805308da02c40818055004200ec009400d8006002c105800507a60184029800d025e026c8c781ed03be071c01c8011014e02c404186b704463fea008c0050006025404f400d8006002c105800507a6007c1e5806100fe0204024808900be01d2002c019000a03640d2803d0019001600880e9001a0064001800b041600142bd80fc800b002c1058003000a3c1c2038026802303a4000800b00060172006c0e90032002c015840507fe000c008804d001a0054098806b0b6207c403b8b78802b)) (q (ReplayFast.packedGroup 2 0x1ca004c00d000e02b4001800b01b2004c0cb80e9000a03bc00b83ff080e009c00a811300ca002200ac007001a000c0ed801c8027003400380e9000a000c05980ab002600540ee8085015a027c03980cf0d0a17ac7b5401580260034001800501660f4c08740138006003400285a1016500460018024801b) (q (ReplayFast.packedGroup 1 0x101c1ff800d015a000403080d90026005c0018223001e10b45b990fd0132024c01b4001800e03640098197001a03a40028003015a002403181dd0002) (ReplayFast.packedGroup 0 0x32002c00380e90022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29948 : (runProg 6 (evenMask 217) (s29948,get4 s29948 0) p29948).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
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
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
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
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6265 := (m.poolC false [15, 33] [40] 0 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6277 := (m.poolC false [15, 53] [40] 0 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6279 := (m.poolC false [15, 53] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6285 := (m.poolC false [15, 57] [40] 0 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h64 h70 h78 h80 h87 h90 h102 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u69 := (R u102 (R u78 (R u70 Z282 70) 78) 102)
  have u72 := (R u102 (R u78 (R u70 Z288 70) 78) 102)
  have u66 := (R u102 (R u78 (R u70 Z291 70) 78) 102)
  have u86 := (R u102 (R u78 (R u70 Z293 70) 78) 102)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u102 (R u78 Z2364 78) 102) 109)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s29948 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3873,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1201,(R Z4965 u86 86),Z1201,Z1201⟩,⟨Z2066,Z5801,Z2066,Z2066⟩,⟨Z2867,(R (R Z7386 u16 16) u80 80),Z2867,Z2867⟩⟩,⟨⟨(R Z376 u6 6),Z4300,(R Z376 u6 6),(R Z376 u6 6)⟩,⟨(R (R Z1463 u90 90) u124 124),(R (R Z5241 u26 26) u90 90),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u43 Z2245 43),Z6580,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3105,Z7506,Z3105,Z3105⟩⟩,⟨⟨(R u78 Z703 78),(R Z4584 u126 126),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u87 Z1613 87),(R (R (R Z5439 u26 26) u86 86) u90 90),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u113 Z2510 113),(R Z6873 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3382,Z7673,Z3382,Z3382⟩⟩,⟨⟨Z1009,(R (R (R Z4828 u26 26) u72 72) u90 90),Z1009,Z1009⟩,⟨Z1844,(R (R (R Z5640 u26 26) u90 90) u124 124),Z1844,Z1844⟩,⟨Z2670,(R (R Z7318 u16 16) u80 80),Z2670,Z2670⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z3992 u72 72) u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1254,Z4997,Z1254,Z1254⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5872 u124 124) u126 126),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2890,Z7406,Z2890,Z2890⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R (R Z4429 u26 26) u90 90),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1503,Z5292,Z1503,Z1503⟩,⟨(R u45 Z2299 45),(R (R Z6765 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3180 u64 64),Z7569,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4700 u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1651 u16 16) u64 64),(R Z5493 u86 86),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u49 Z2527 49),(R (R Z7066 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3436,Z7738,Z3436,Z3436⟩⟩,⟨⟨Z1032,(R Z4850 u72 72),Z1032,Z1032⟩,⟨Z1877,(R Z5670 u126 126),Z1877,Z1877⟩,⟨(R u113 Z2719 113),(R (R Z7334 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3713⟩⟩,⟨⟨⟨Z152,(R (R Z4070 u26 26) u90 90),Z152,Z152⟩,⟨Z1371,(R Z5027 u126 126),Z1371,Z1371⟩,⟨(R Z2203 u110 110),(R (R Z6269 u16 16) u80 80),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z2960,Z7427,Z2960,Z2960⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4456 u26 26) u90 90),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1528,(R (R Z5346 u26 26) u90 90),Z1528,Z1528⟩,⟨(R u109 Z2327 109),Z6783,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3248,Z7601,Z3248,Z3248⟩⟩,⟨⟨(R (R (R Z934 u66 66) u86 86) u90 90),(R (R Z4749 u72 72) u126 126),(R (R (R Z934 u66 66) u86 86) u90 90),(R (R (R Z934 u66 66) u86 86) u90 90)⟩,⟨(R Z1677 u80 80),(R (R Z5598 u26 26) u90 90),(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨Z2574,(R (R Z7176 u16 16) u80 80),Z2574,Z2574⟩,⟨Z3500,Z7782,Z3500,Z3500⟩⟩,⟨⟨(R (R Z1093 u69 69) u86 86),(R (R Z4887 u72 72) u126 126),(R (R Z1093 u69 69) u86 86),(R (R Z1093 u69 69) u86 86)⟩,⟨(R u109 Z1930 109),Z5718,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2792,(R (R (R Z7352 u16 16) u64 64) u80 80),Z2792,Z2792⟩,Z3767⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u72 72),(R (R Z4204 u26 26) u90 90),(R (R Z193 u66 66) u72 72),(R (R Z193 u66 66) u72 72)⟩,⟨Z1418,Z5204,Z1418,Z1418⟩,⟨(R u107 Z2228 107),Z6326,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u43 Z3016 43),(R Z7460 u64 64),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z611,(R Z4504 u124 124),Z611,Z611⟩,⟨Z1591,Z5389,Z1591,Z1591⟩,⟨(R (R Z2458 u16 16) u64 64),Z6823,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R (R Z3316 u124 124) u126 126),Z7639,(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨Z991,(R Z4794 u72 72),Z991,Z991⟩,⟨(R Z1781 u66 66),(R (R Z5616 u26 26) u90 90),(R Z1781 u66 66),(R Z1781 u66 66)⟩,⟨Z2633,(R (R Z7300 u16 16) u80 80),Z2633,Z2633⟩,⟨Z3591,Z7837,Z3591,Z3591⟩⟩,⟨⟨(R u87 Z1180 87),Z4931,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2022,(R Z5758 u124 124),Z2022,Z2022⟩,⟨Z2834,(R (R (R Z7369 u16 16) u64 64) u80 80),Z2834,Z2834⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3877,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1216,(R (R Z4982 u26 26) u90 90),Z1216,Z1216⟩,⟨Z2074,(R Z5811 u124 124),Z2074,Z2074⟩,⟨Z2875,(R (R Z7390 u16 16) u80 80),Z2875,Z2875⟩⟩,⟨⟨Z406,(R (R (R Z4320 u26 26) u86 86) u90 90),Z406,Z406⟩,⟨Z1467,(R (R (R Z5245 u26 26) u90 90) u126 126),Z1467,Z1467⟩,⟨(R u43 Z2249 43),(R Z6649 u64 64),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u45 Z3119 45),Z7527,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z724,(R Z4612 u124 124),Z724,Z724⟩,⟨Z1617,(R Z5443 u86 86),Z1617,Z1617⟩,⟨(R u113 Z2514 113),(R Z6883 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3392,Z7678,Z3392,Z3392⟩⟩,⟨⟨Z1020,(R (R (R Z4833 u26 26) u72 72) u90 90),Z1020,Z1020⟩,⟨Z1853,(R (R (R Z5644 u26 26) u90 90) u124 124),Z1853,Z1853⟩,⟨(R Z2678 u124 124),(R (R Z7322 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4008 u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1279 u26 26),Z5003,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6172 u16 16) u80 80),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u49 Z2902 49),Z7413,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R Z509 u66 66) u90 90),(R (R Z4434 u26 26) u90 90),(R (R Z509 u66 66) u90 90),(R (R Z509 u66 66) u90 90)⟩,⟨Z1507,(R Z5300 u124 124),Z1507,Z1507⟩,⟨(R u45 Z2307 45),(R (R Z6770 u16 16) u80 80),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3211,Z7573,Z3211,Z3211⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4716 u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1656,(R Z5505 u86 86),Z1656,Z1656⟩,⟨(R u49 Z2531 49),Z7079,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3462,Z7743,Z3462,Z3462⟩⟩,⟨⟨Z1036,(R (R Z4857 u72 72) u126 126),Z1036,Z1036⟩,⟨Z1883,(R Z5678 u126 126),Z1883,Z1883⟩,⟨Z2731,(R (R Z7338 u16 16) u80 80),Z2731,Z2731⟩,Z3722⟩⟩,⟨⟨⟨Z161,Z4088,Z161,Z161⟩,⟨Z1388,(R Z5040 u126 126),Z1388,Z1388⟩,⟨(R u43 Z2211 43),(R (R Z6277 u16 16) u80 80),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R Z2972 u26 26),Z7431,(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨Z573,(R (R (R Z4460 u26 26) u90 90) u124 124),Z573,Z573⟩,⟨(R u78 Z1548 78),(R (R (R Z5350 u26 26) u90 90) u126 126),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u45 Z2335 45),Z6790,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3261,Z7608,Z3261,Z3261⟩⟩,⟨⟨(R Z959 u23 23),(R Z4773 u72 72),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5603 u26 26) u90 90),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2587 49),(R (R Z7182 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3521,(R Z7786 u64 64),Z3521,Z3521⟩⟩,⟨⟨Z1100,(R (R Z4899 u72 72) u126 126),Z1100,Z1100⟩,⟨(R u102 (R u70 Z1976 70) 102),(R Z5736 u126 126),(R u102 (R u70 Z1976 70) 102),(R u102 (R u70 Z1976 70) 102)⟩,⟨(R Z2809 u23 23),(R (R Z7356 u16 16) u80 80),(R Z2809 u23 23),(R Z2809 u23 23)⟩,Z3794⟩⟩,⟨⟨⟨(R Z323 u23 23),Z4232,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1422,(R Z5210 u86 86),Z1422,Z1422⟩,⟨(R u107 Z2233 107),Z6458,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u107 Z3042 107),Z7469,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z616 u80 80),Z4520,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1601,Z5402,Z1601,Z1601⟩,⟨(R Z2482 u110 110),Z6839,(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨Z3322,Z7652,Z3322,Z3322⟩⟩,⟨⟨Z996,(R Z4798 u72 72),Z996,Z996⟩,⟨(R u43 Z1802 43),(R (R Z5621 u26 26) u90 90),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2648,(R (R Z7304 u16 16) u80 80),Z2648,Z2648⟩,⟨Z3613,Z7844,Z3613,Z3613⟩⟩,⟨⟨(R u87 Z1186 87),(R (R Z4939 u26 26) u90 90),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2043,Z5769,Z2043,Z2043⟩,⟨Z2844,(R (R Z7373 u16 16) u80 80),Z2844,Z2844⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3881,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1220,(R (R Z4987 u26 26) u90 90),Z1220,Z1220⟩,⟨Z2080,(R Z5816 u126 126),Z2080,Z2080⟩,⟨Z2880,(R (R (R Z7394 u16 16) u64 64) u80 80),Z2880,Z2880⟩⟩,⟨⟨(R u65 Z446 65),(R Z4356 u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1473,(R Z5265 u124 124),Z1473,Z1473⟩,⟨(R u107 Z2269 107),Z6694,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u109 Z3147 109),Z7535,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R Z749 u16 16),Z4617,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1626,(R Z5457 u86 86),Z1626,Z1626⟩,⟨(R u113 Z2518 113),(R (R Z7056 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3399,Z7683,Z3399,Z3399⟩⟩,⟨⟨Z1024,(R (R (R Z4837 u26 26) u72 72) u90 90),Z1024,Z1024⟩,⟨Z1862,(R (R (R Z5648 u26 26) u90 90) u126 126),Z1862,Z1862⟩,⟨(R u49 Z2687 49),(R (R Z7326 u16 16) u80 80),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4036 u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1302 u90 90),Z5012,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2175,(R (R Z6240 u16 16) u80 80),Z2175,Z2175⟩,⟨(R u113 Z2928 113),Z7418,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4445 u26 26) u90 90),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1514,(R Z5312 u126 126),Z1514,Z1514⟩,⟨(R u45 Z2311 45),(R (R Z6774 u16 16) u80 80),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3236 u64 64),(R Z7577 u64 64),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z883,(R Z4732 u126 126),Z883,Z883⟩,⟨Z1664,(R (R Z5589 u26 26) u90 90),Z1664,Z1664⟩,⟨(R u113 Z2551 113),Z7142,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3467,(R Z7768 u64 64),Z3467,Z3467⟩⟩,⟨⟨Z1040,(R Z4864 u72 72),Z1040,Z1040⟩,⟨Z1887,(R (R Z5705 u124 124) u126 126),Z1887,Z1887⟩,⟨Z2749,(R (R (R Z7342 u16 16) u64 64) u80 80),Z2749,Z2749⟩,Z3758⟩⟩,⟨⟨⟨Z165,(R Z4112 u124 124),Z165,Z165⟩,⟨Z1394,(R Z5048 u124 124),Z1394,Z1394⟩,⟨(R u43 Z2218 43),(R (R Z6285 u16 16) u80 80),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R (R Z2996 u90 90) u124 124),Z7447,(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R Z588 u16 16),(R (R (R Z4464 u26 26) u90 90) u126 126),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1575,Z5358,Z1575,Z1575⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6802,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3299,Z7618,Z3299,Z3299⟩⟩,⟨⟨(R u87 Z968 87),(R (R Z4781 u72 72) u124 124),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R Z1753 u38 38),(R (R Z5607 u26 26) u90 90),(R Z1753 u38 38),(R Z1753 u38 38)⟩,⟨(R u113 Z2603 113),Z7222,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3553,Z7792,Z3553,Z3553⟩⟩,⟨⟨Z1108,(R (R Z4903 u72 72) u126 126),Z1108,Z1108⟩,⟨(R u102 (R u70 Z1985 70) 102),(R Z5744 u124 124),(R u102 (R u70 Z1985 70) 102),(R u102 (R u70 Z1985 70) 102)⟩,⟨Z2818,(R (R (R Z7361 u16 16) u64 64) u80 80),Z2818,Z2818⟩,Z3818⟩⟩,⟨⟨⟨(R u87 Z346 87),(R Z4246 u126 126),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1432,(R Z5218 u86 86),Z1432,Z1432⟩,⟨(R u107 Z2237 107),Z6472,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3061,(R Z7478 u64 64),Z3061,Z3061⟩⟩,⟨⟨(R u45 Z633 45),(R Z4546 u126 126),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1605,(R Z5417 u126 126),Z1605,Z1605⟩,⟨(R Z2486 u80 80),Z6849,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3327,Z7656,Z3327,Z3327⟩⟩,⟨⟨Z1000,(R (R Z4804 u72 72) u86 86),Z1000,Z1000⟩,⟨(R u107 Z1819 107),(R (R Z5632 u26 26) u90 90),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2652,(R (R Z7308 u16 16) u80 80),Z2652,Z2652⟩,⟨Z3617,(R Z7848 u64 64),Z3617,Z3617⟩⟩,⟨⟨(R u87 Z1190 87),Z4948,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2048,(R Z5777 u126 126),Z2048,Z2048⟩,⟨Z2852,(R (R Z7377 u16 16) u80 80),Z2852,Z2852⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3885,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u87 Z1234 87),Z4991,(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u102 Z2087 102),(R Z5851 u124 124),(R u102 Z2087 102),(R u102 Z2087 102)⟩,⟨Z2885,Z7399,Z2885,Z2885⟩⟩,⟨⟨Z474,(R (R Z4422 u26 26) u90 90),Z474,Z474⟩,⟨Z1496,Z5279,Z1496,Z1496⟩,⟨(R u107 Z2275 107),Z6739,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3165,Z7557,Z3165,Z3165⟩⟩,⟨⟨(R Z773 u80 80),(R Z4684 u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1647 u64 64),(R Z5477 u86 86),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u49 Z2523 49),(R (R Z7062 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3420,Z7734,Z3420,Z3420⟩⟩,⟨⟨Z1028,(R (R Z4846 u72 72) u124 124),Z1028,Z1028⟩,⟨Z1869,(R (R (R Z5652 u26 26) u90 90) u126 126),Z1869,Z1869⟩,⟨(R u113 Z2712 113),(R (R Z7330 u16 16) u80 80),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3707⟩⟩,⟨⟨⟨Z139,Z4056,Z139,Z139⟩,⟨Z1360,Z5020,Z1360,Z1360⟩,⟨Z2179,(R (R Z6248 u16 16) u80 80),Z2179,Z2179⟩,⟨Z2947,Z7423,Z2947,Z2947⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4449 u26 26) u90 90),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1518,(R (R Z5340 u26 26) u90 90),Z1518,Z1518⟩,⟨(R u109 Z2323 109),(R (R (R Z6778 u16 16) u64 64) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3241,Z7593,Z3241,Z3241⟩⟩,⟨⟨(R (R (R Z930 u66 66) u86 86) u90 90),(R Z4741 u72 72),(R (R (R Z930 u66 66) u86 86) u90 90),(R (R (R Z930 u66 66) u86 86) u90 90)⟩,⟨Z1673,(R (R Z5594 u26 26) u90 90),Z1673,Z1673⟩,⟨(R u113 Z2555 113),(R Z7172 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3493,Z7776,Z3493,Z3493⟩⟩,⟨⟨(R Z1064 u23 23),(R Z4869 u72 72),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R u45 Z1904 45),Z5711,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u102 Z2772 102),(R (R Z7347 u16 16) u80 80),(R u102 Z2772 102),(R u102 Z2772 102)⟩,Z3762⟩⟩,⟨⟨⟨Z187,(R Z4196 u86 86),Z187,Z187⟩,⟨Z1409,(R Z5055 u124 124),Z1409,Z1409⟩,⟨(R u43 Z2224 43),(R (R (R Z6290 u16 16) u64 64) u80 80),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u43 Z3002 43),Z7455,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z593,Z4472,Z593,Z593⟩,⟨Z1582,Z5385,Z1582,Z1582⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6819,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R (R Z3312 u124 124) u126 126),Z7624,(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩,⟨⟨Z982,(R Z4789 u72 72),Z982,Z982⟩,⟨(R u102 Z1768 102),(R (R Z5612 u26 26) u90 90),(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R u113 Z2613 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3572,(R Z7817 u64 64),Z3572,Z3572⟩⟩,⟨⟨(R u87 Z1176 87),Z4926,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2017,(R Z5752 u126 126),Z2017,Z2017⟩,⟨(R u87 Z2823 87),(R (R Z7365 u16 16) u80 80),(R u87 Z2823 87),(R u87 Z2823 87)⟩,Z3826⟩⟩,⟨⟨⟨Z363,Z4268,Z363,Z363⟩,⟨Z1447,(R (R Z5236 u26 26) u90 90),Z1447,Z1447⟩,⟨(R u107 Z2241 107),Z6482,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z3075 u64 64),(R Z7485 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4568,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u87 Z1609 87),(R (R (R Z5434 u26 26) u86 86) u90 90),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u113 Z2506 113),Z6853,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3339,Z7663,Z3339,Z3339⟩⟩,⟨⟨Z1004,(R (R (R Z4810 u72 72) u86 86) u124 124),Z1004,Z1004⟩,⟨Z1837,(R (R (R Z5636 u26 26) u90 90) u126 126),Z1837,Z1837⟩,⟨Z2661,(R (R Z7313 u16 16) u80 80),Z2661,Z2661⟩,Z3632⟩,⟨⟨(R u87 Z1197 87),(R Z4957 u86 86),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2056,(R Z5788 u126 126),Z2056,Z2056⟩,⟨(R Z2861 u64 64),(R (R (R Z7382 u16 16) u64 64) u80 80),(R Z2861 u64 64),(R Z2861 u64 64)⟩,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3874,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1212,(R (R Z4979 u26 26) u90 90),Z1212,Z1212⟩,⟨Z2067,Z5802,Z2067,Z2067⟩,⟨Z2868,(R (R (R Z7387 u16 16) u64 64) u80 80),Z2868,Z2868⟩⟩,⟨⟨(R (R Z377 u6 6) u16 16),(R Z4308 u126 126),(R (R Z377 u6 6) u16 16),(R (R Z377 u6 6) u16 16)⟩,⟨(R Z1464 u124 124),(R (R Z5242 u26 26) u90 90),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u43 Z2246 43),Z6586,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u45 Z3108 45),Z7507,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u78 (R u70 Z705 70) 78),Z4600,(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨Z1614,(R (R (R (R Z5440 u26 26) u86 86) u90 90) u124 124),Z1614,Z1614⟩,⟨(R u113 Z2511 113),Z6874,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3384,Z7674,Z3384,Z3384⟩⟩,⟨⟨Z1016,(R (R (R Z4829 u26 26) u72 72) u90 90),Z1016,Z1016⟩,⟨Z1847,(R (R (R Z5641 u26 26) u90 90) u126 126),Z1847,Z1847⟩,⟨Z2673,(R (R (R Z7319 u16 16) u64 64) u80 80),Z2673,Z2673⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z3998 u26 26) u72 72) u90 90),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1275 u26 26),(R Z4999 u124 124),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z5966 u16 16) u80 80),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2891,Z7408,Z2891,Z2891⟩⟩,⟨⟨(R u78 Z486 78),(R (R Z4430 u26 26) u90 90),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1504,(R Z5295 u124 124),Z1504,Z1504⟩,⟨(R u45 Z2300 45),(R (R Z6766 u16 16) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3181 u64 64),Z7570,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4704 u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1652,(R (R Z5496 u86 86) u124 124),Z1652,Z1652⟩,⟨(R u49 Z2528 49),(R (R (R Z7067 u16 16) u64 64) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3437,Z7739,Z3437,Z3437⟩⟩,⟨⟨Z1033,(R Z4852 u72 72),Z1033,Z1033⟩,⟨Z1879,Z5671,Z1879,Z1879⟩,⟨(R u113 Z2720 113),(R (R Z7335 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3715⟩⟩,⟨⟨⟨Z158,(R (R Z4072 u26 26) u90 90),Z158,Z158⟩,⟨Z1383,Z5028,Z1383,Z1383⟩,⟨(R Z2204 u110 110),(R (R Z6270 u16 16) u80 80),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R Z2968 u26 26),Z7428,(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u107 Z557 107),(R (R (R Z4457 u26 26) u90 90) u124 124),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1534,(R (R Z5347 u26 26) u90 90),Z1534,Z1534⟩,⟨(R (R u109 Z2328 109) u110 110),Z6784,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3250,Z7602,Z3250,Z3250⟩⟩,⟨⟨Z936,(R Z4768 u72 72),Z936,Z936⟩,⟨Z1678,(R (R Z5599 u26 26) u90 90),Z1678,Z1678⟩,⟨(R u49 Z2576 49),(R (R Z7177 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3501,Z7783,Z3501,Z3501⟩⟩,⟨⟨Z1096,(R (R Z4896 u72 72) u126 126),Z1096,Z1096⟩,⟨(R u102 Z1970 102),(R Z5722 u124 124),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2795,(R (R Z7353 u16 16) u80 80),Z2795,Z2795⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4206,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1419,(R Z5205 u124 124),Z1419,Z1419⟩,⟨(R u107 Z2229 107),Z6328,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u43 Z3018 43),Z7464,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4508 u126 126),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1593 u23 23),Z5398,(R Z1593 u23 23),(R Z1593 u23 23)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6824,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3317,Z7643,Z3317,Z3317⟩⟩,⟨⟨Z992,(R Z4795 u72 72),Z992,Z992⟩,⟨Z1784,(R (R Z5618 u26 26) u90 90),Z1784,Z1784⟩,⟨Z2645,(R (R Z7301 u16 16) u80 80),Z2645,Z2645⟩,⟨Z3599,(R Z7839 u64 64),Z3599,Z3599⟩⟩,⟨⟨(R u87 Z1181 87),(R Z4934 u124 124),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2026,(R Z5759 u126 126),Z2026,Z2026⟩,⟨Z2840,(R (R Z7370 u16 16) u80 80),Z2840,Z2840⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3878,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1217,(R (R Z4984 u26 26) u90 90),Z1217,Z1217⟩,⟨(R u102 Z2076 102),(R Z5812 u126 126),(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨Z2876,(R (R (R Z7391 u16 16) u64 64) u80 80),Z2876,Z2876⟩⟩,⟨⟨(R u1 Z414 1),(R Z4324 u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1468,(R (R Z5246 u26 26) u90 90),Z1468,Z1468⟩,⟨(R u43 Z2250 43),Z6674,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u45 Z3121 45),Z7532,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4613 u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u87 Z1618 87),(R Z5447 u86 86),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2515 113),(R (R Z7037 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3394,Z7679,Z3394,Z3394⟩⟩,⟨⟨Z1021,(R (R (R Z4834 u26 26) u72 72) u90 90),Z1021,Z1021⟩,⟨Z1856,(R (R (R Z5645 u26 26) u90 90) u126 126),Z1856,Z1856⟩,⟨(R Z2679 u124 124),(R (R Z7323 u16 16) u80 80),(R Z2679 u124 124),(R Z2679 u124 124)⟩,Z3660⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4012 u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1292,(R Z5009 u124 124),Z1292,Z1292⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6234 u16 16) u80 80),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2916,Z7414,Z2916,Z2916⟩⟩,⟨⟨Z512,(R (R Z4436 u26 26) u90 90),Z512,Z512⟩,⟨Z1509,Z5302,Z1509,Z1509⟩,⟨(R u45 Z2308 45),(R (R Z6771 u16 16) u80 80),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z3232 u64 64),Z7574,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4720,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1658,(R (R Z5507 u86 86) u124 124),Z1658,Z1658⟩,⟨(R u49 Z2532 49),Z7090,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3463,Z7746,Z3463,Z3463⟩⟩,⟨⟨Z1037,(R Z4858 u72 72),Z1037,Z1037⟩,⟨Z1884,(R Z5690 u124 124),Z1884,Z1884⟩,⟨Z2734,(R (R Z7339 u16 16) u80 80),Z2734,Z2734⟩,Z3733⟩⟩,⟨⟨⟨Z162,Z4100,Z162,Z162⟩,⟨Z1389,Z5041,Z1389,Z1389⟩,⟨(R u43 Z2212 43),(R (R Z6278 u16 16) u80 80),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z7433 u64 64),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z579,(R (R (R Z4461 u26 26) u90 90) u126 126),Z579,Z579⟩,⟨(R (R (R Z1567 u86 86) u90 90) u126 126),(R (R Z5351 u26 26) u90 90),(R (R (R Z1567 u86 86) u90 90) u126 126),(R (R (R Z1567 u86 86) u90 90) u126 126)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6794,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3262,(R Z7611 u64 64),Z3262,Z3262⟩⟩,⟨⟨Z960,(R Z4774 u72 72),Z960,Z960⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5604 u26 26) u90 90),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2588 49),(R (R Z7183 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3524,Z7787,Z3524,Z3524⟩⟩,⟨⟨Z1102,(R Z4900 u72 72),Z1102,Z1102⟩,⟨(R u102 (R u70 Z1979 70) 102),Z5739,(R u102 (R u70 Z1979 70) 102),(R u102 (R u70 Z1979 70) 102)⟩,⟨(R Z2810 u23 23),(R (R Z7357 u16 16) u80 80),(R Z2810 u23 23),(R Z2810 u23 23)⟩,Z3799⟩⟩,⟨⟨⟨(R Z325 u23 23),Z4236,(R Z325 u23 23),(R Z325 u23 23)⟩,⟨Z1423,(R Z5211 u86 86),Z1423,Z1423⟩,⟨(R u107 Z2234 107),Z6462,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u107 Z3044 107),Z7474,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R Z617 u80 80),Z4540,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1602,(R Z5413 u126 126),Z1602,Z1602⟩,⟨(R (R Z2483 u80 80) u110 110),Z6843,(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,⟨Z3323,Z7653,Z3323,Z3323⟩⟩,⟨⟨Z997,(R (R (R (R Z4800 u26 26) u72 72) u86 86) u90 90),Z997,Z997⟩,⟨Z1807,(R (R (R Z5622 u26 26) u90 90) u124 124),Z1807,Z1807⟩,⟨Z2649,(R (R Z7305 u16 16) u80 80),Z2649,Z2649⟩,⟨Z3614,(R Z7845 u64 64),Z3614,Z3614⟩⟩,⟨⟨(R u87 Z1187 87),Z4942,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2044,Z5770,Z2044,Z2044⟩,⟨Z2846,(R (R Z7374 u16 16) u80 80),Z2846,Z2846⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3882,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1221,(R (R (R Z4988 u26 26) u90 90) u124 124),Z1221,Z1221⟩,⟨Z2081,(R Z5840 u124 124),Z2081,Z2081⟩,⟨Z2881,(R (R Z7395 u16 16) u80 80),Z2881,Z2881⟩⟩,⟨⟨Z455,(R (R Z4360 u86 86) u124 124),Z455,Z455⟩,⟨Z1477,(R Z5266 u126 126),Z1477,Z1477⟩,⟨(R u107 Z2270 107),(R Z6698 u64 64),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u109 Z3150 109),Z7536,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z750,Z4620,Z750,Z750⟩,⟨Z1627,(R Z5460 u86 86),Z1627,Z1627⟩,⟨(R u113 Z2519 113),(R (R Z7057 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3412,(R Z7684 u64 64),Z3412,Z3412⟩⟩,⟨⟨Z1025,(R Z4839 u72 72),Z1025,Z1025⟩,⟨Z1863,(R (R Z5649 u26 26) u90 90),Z1863,Z1863⟩,⟨(R u49 Z2688 49),(R (R Z7327 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4040 u72 72) u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1304 u90 90),Z5015,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2176,(R (R Z6242 u16 16) u80 80),Z2176,Z2176⟩,⟨(R u113 Z2937 113),Z7419,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4446 u26 26) u90 90),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1515,(R (R (R Z5314 u26 26) u86 86) u90 90),Z1515,Z1515⟩,⟨(R u45 Z2312 45),(R (R Z6775 u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3237,Z7584,Z3237,Z3237⟩⟩,⟨⟨Z906,(R Z4734 u72 72),Z906,Z906⟩,⟨Z1666,(R (R Z5591 u26 26) u90 90),Z1666,Z1666⟩,⟨(R u113 Z2552 113),Z7161,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3488,Z7773,Z3488,Z3488⟩⟩,⟨⟨Z1041,(R (R Z4865 u72 72) u124 124),Z1041,Z1041⟩,⟨Z1888,(R Z5707 u126 126),Z1888,Z1888⟩,⟨Z2752,(R (R Z7343 u16 16) u80 80),Z2752,Z2752⟩,Z3759⟩⟩,⟨⟨⟨Z175,(R Z4116 u126 126),Z175,Z175⟩,⟨Z1395,(R Z5051 u124 124),Z1395,Z1395⟩,⟨(R u43 Z2221 43),(R (R Z6286 u16 16) u80 80),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R (R Z2997 u90 90) u126 126),Z7448,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z589,(R (R Z4465 u26 26) u90 90),Z589,Z589⟩,⟨Z1576,Z5373,Z1576,Z1576⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6803,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3300,Z7619,Z3300,Z3300⟩⟩,⟨⟨(R u87 Z969 87),(R (R Z4782 u72 72) u126 126),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R Z1754 u38 38),(R (R Z5608 u26 26) u90 90),(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u113 Z2604 113),(R (R Z7293 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3555,(R Z7793 u64 64),Z3555,Z3555⟩⟩,⟨⟨Z1110,Z4921,Z1110,Z1110⟩,⟨(R u102 (R u70 Z1988 70) 102),(R Z5747 u124 124),(R u102 (R u70 Z1988 70) 102),(R u102 (R u70 Z1988 70) 102)⟩,⟨Z2819,(R (R Z7362 u16 16) u80 80),Z2819,Z2819⟩,Z3820⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),(R Z4248 u126 126),(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨Z1433,(R (R Z5219 u86 86) u124 124),Z1433,Z1433⟩,⟨(R u107 Z2238 107),Z6474,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3067,Z7479,Z3067,Z3067⟩⟩,⟨⟨(R u45 Z634 45),(R Z4548 u126 126),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u87 Z1606 87),(R (R (R Z5431 u26 26) u86 86) u90 90),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u49 Z2490 49),Z6850,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3328,Z7657,Z3328,Z3328⟩⟩,⟨⟨Z1001,(R (R Z4806 u72 72) u86 86),Z1001,Z1001⟩,⟨(R u107 Z1827 107),(R (R Z5633 u26 26) u90 90),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2653,(R (R Z7309 u16 16) u80 80),Z2653,Z2653⟩,⟨Z3618,(R Z7850 u64 64),Z3618,Z3618⟩⟩,⟨⟨(R u87 Z1193 87),(R (R (R Z4953 u26 26) u86 86) u90 90),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2049,Z5778,Z2049,Z2049⟩,⟨Z2853,(R (R Z7378 u16 16) u80 80),Z2853,Z2853⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3886,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 Z1236 87),Z4992,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u102 Z2089 102),(R Z5852 u126 126),(R u102 Z2089 102),(R u102 Z2089 102)⟩,⟨Z2886,Z7401,Z2886,Z2886⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R (R Z4424 u26 26) u90 90),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1497,Z5281,Z1497,Z1497⟩,⟨(R u107 Z2277 107),(R (R Z6748 u16 16) u80 80),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3175,Z7558,Z3175,Z3175⟩⟩,⟨⟨(R Z774 u80 80),(R Z4688 u126 126),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R Z5478 u86 86) u124 124),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u49 Z2524 49),(R (R Z7063 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3432,Z7735,Z3432,Z3432⟩⟩,⟨⟨Z1029,(R (R Z4847 u72 72) u126 126),Z1029,Z1029⟩,⟨Z1873,Z5654,Z1873,Z1873⟩,⟨(R u113 Z2713 113),(R (R (R Z7331 u16 16) u64 64) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3708⟩⟩,⟨⟨⟨Z141,Z4060,Z141,Z141⟩,⟨Z1361,Z5022,Z1361,Z1361⟩,⟨Z2195,(R (R Z6260 u16 16) u80 80),Z2195,Z2195⟩,⟨Z2949,Z7424,Z2949,Z2949⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4450 u26 26) u90 90),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1519,(R (R Z5341 u26 26) u90 90),Z1519,Z1519⟩,⟨(R u109 Z2324 109),Z6779,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3242,Z7598,Z3242,Z3242⟩⟩,⟨⟨(R (R Z931 u86 86) u90 90),(R Z4742 u72 72),(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,⟨(R Z1674 u80 80),(R (R (R Z5595 u26 26) u90 90) u124 124),(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R u113 Z2556 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3495,Z7777,Z3495,Z3495⟩⟩,⟨⟨(R Z1065 u23 23),(R (R Z4873 u72 72) u124 124),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u45 Z1905 45),(R Z5714 u124 124),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R (R Z2782 u86 86) u126 126),(R (R Z7348 u16 16) u80 80),(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩,Z3763⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u72 72),(R (R Z4201 u26 26) u90 90),(R (R Z188 u66 66) u72 72),(R (R Z188 u66 66) u72 72)⟩,⟨Z1411,(R Z5056 u126 126),Z1411,Z1411⟩,⟨(R u43 Z2225 43),(R (R (R Z6292 u16 16) u64 64) u80 80),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u43 Z3005 43),Z7456,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z594,Z4477,Z594,Z594⟩,⟨Z1584,Z5386,Z1584,Z1584⟩,⟨Z2435,Z6820,Z2435,Z2435⟩,⟨(R (R Z3313 u124 124) u126 126),Z7625,(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨Z986,(R Z4790 u72 72),Z986,Z986⟩,⟨(R u102 Z1769 102),(R (R Z5613 u26 26) u90 90),(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨(R u113 Z2616 113),(R (R Z7297 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3575,Z7833,Z3575,Z3575⟩⟩,⟨⟨(R u87 Z1177 87),Z4927,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2018,Z5754,Z2018,Z2018⟩,⟨(R u87 Z2828 87),(R (R Z7366 u16 16) u80 80),(R u87 Z2828 87),(R u87 Z2828 87)⟩,Z3827⟩⟩,⟨⟨⟨Z372,Z4280,Z372,Z372⟩,⟨Z1456,(R (R Z5237 u26 26) u90 90),Z1456,Z1456⟩,⟨Z2242,(R Z6490 u64 64),Z2242,Z2242⟩,⟨Z3076,(R Z7487 u64 64),Z3076,Z3076⟩⟩,⟨⟨(R u109 Z660 109),Z4572,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1610,(R (R (R Z5436 u26 26) u86 86) u90 90),Z1610,Z1610⟩,⟨(R u113 Z2507 113),Z6854,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3352,(R Z7666 u64 64),Z3352,Z3352⟩⟩,⟨⟨Z1005,(R (R Z4812 u72 72) u86 86),Z1005,Z1005⟩,⟨Z1840,(R (R Z5637 u26 26) u90 90),Z1840,Z1840⟩,⟨Z2664,(R (R Z7314 u16 16) u80 80),Z2664,Z2664⟩,Z3633⟩,⟨⟨(R u87 Z1198 87),(R Z4959 u86 86),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2057,Z5796,Z2057,Z2057⟩,⟨(R Z2864 u64 64),(R (R Z7383 u16 16) u80 80),(R Z2864 u64 64),(R Z2864 u64 64)⟩,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3875,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1213,(R (R Z4980 u26 26) u90 90),Z1213,Z1213⟩,⟨Z2068,(R Z5805 u126 126),Z2068,Z2068⟩,⟨Z2871,(R (R Z7388 u16 16) u80 80),Z2871,Z2871⟩⟩,⟨⟨(R Z378 u16 16),Z4312,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R (R Z1465 u90 90) u124 124),(R (R Z5243 u26 26) u90 90),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u43 Z2247 43),(R Z6598 u64 64),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u45 Z3113 45),Z7522,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u78 (R u70 Z714 70) 78),Z4604,(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨(R u87 Z1615 87),(R (R (R (R Z5441 u26 26) u86 86) u90 90) u126 126),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u113 Z2512 113),Z6875,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3388,Z7675,Z3388,Z3388⟩⟩,⟨⟨Z1017,(R (R (R Z4831 u26 26) u72 72) u90 90),Z1017,Z1017⟩,⟨Z1849,(R (R Z5642 u26 26) u90 90),Z1849,Z1849⟩,⟨(R Z2675 u124 124),(R (R Z7320 u16 16) u80 80),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3654⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z4000 u26 26) u72 72) u90 90),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1276 u26 26),Z5001,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z6108 u16 16) u80 80),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2892,Z7411,Z2892,Z2892⟩⟩,⟨⟨(R u78 Z492 78),(R (R Z4431 u26 26) u90 90),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1505,Z5297,Z1505,Z1505⟩,⟨(R u45 Z2301 45),(R (R Z6767 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3182 u64 64),Z7571,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4708,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1653,(R Z5498 u86 86),Z1653,Z1653⟩,⟨(R u49 Z2529 49),Z7072,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3439,(R Z7740 u64 64),Z3439,Z3439⟩⟩,⟨⟨Z1034,(R Z4855 u72 72),Z1034,Z1034⟩,⟨Z1880,Z5674,Z1880,Z1880⟩,⟨(R u113 Z2725 113),(R (R Z7336 u16 16) u80 80),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3716⟩⟩,⟨⟨⟨Z159,Z4076,Z159,Z159⟩,⟨Z1384,Z5036,Z1384,Z1384⟩,⟨Z2205,(R (R Z6272 u16 16) u80 80),Z2205,Z2205⟩,⟨(R Z2970 u26 26),Z7429,(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u107 Z558 107),(R (R (R Z4458 u26 26) u90 90) u124 124),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R Z1542 u14 14) u26 26),(R (R Z5348 u26 26) u90 90),(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R u45 Z2330 45),Z6788,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3258,Z7603,Z3258,Z3258⟩⟩,⟨⟨(R Z957 u23 23),(R (R (R Z4771 u26 26) u72 72) u90 90),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5601 u26 26) u90 90),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2578 49),(R (R Z7180 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3506,Z7784,Z3506,Z3506⟩⟩,⟨⟨Z1097,(R Z4897 u72 72),Z1097,Z1097⟩,⟨(R u102 Z1972 102),(R Z5723 u126 126),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z2801,(R (R Z7354 u16 16) u80 80),Z2801,Z2801⟩,Z3774⟩⟩,⟨⟨⟨Z300,Z4208,Z300,Z300⟩,⟨Z1420,Z5207,Z1420,Z1420⟩,⟨(R u107 Z2230 107),Z6334,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 Z3037 107),(R Z7467 u64 64),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z613 u80 80),Z4512,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1599,(R Z5400 u124 124),Z1599,Z1599⟩,⟨(R (R Z2460 u16 16) u64 64),Z6825,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3318,Z7647,Z3318,Z3318⟩⟩,⟨⟨Z993,(R (R Z4796 u72 72) u124 124),Z993,Z993⟩,⟨(R u43 Z1789 43),(R (R Z5619 u26 26) u90 90),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2646,(R (R Z7302 u16 16) u80 80),Z2646,Z2646⟩,⟨Z3601,(R Z7841 u64 64),Z3601,Z3601⟩⟩,⟨⟨(R u87 Z1182 87),(R Z4935 u126 126),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2032,Z5760,Z2032,Z2032⟩,⟨Z2841,(R (R Z7371 u16 16) u80 80),Z2841,Z2841⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3879,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1218,(R (R Z4985 u26 26) u90 90),Z1218,Z1218⟩,⟨(R u102 Z2077 102),(R (R Z5814 u124 124) u126 126),(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨Z2877,(R (R Z7392 u16 16) u80 80),Z2877,Z2877⟩⟩,⟨⟨(R u65 Z434 65),(R Z4326 u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1471,(R Z5255 u124 124),Z1471,Z1471⟩,⟨(R u43 Z2251 43),Z6678,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u109 Z3143 109),Z7533,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4615 u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1621,(R (R Z5451 u86 86) u124 124),Z1621,Z1621⟩,⟨(R u113 Z2516 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3395,(R Z7681 u64 64),Z3395,Z3395⟩⟩,⟨⟨Z1022,(R (R (R (R Z4835 u26 26) u72 72) u90 90) u124 124),Z1022,Z1022⟩,⟨Z1858,(R (R Z5646 u26 26) u90 90),Z1858,Z1858⟩,⟨(R Z2680 u124 124),(R (R Z7324 u16 16) u80 80),(R Z2680 u124 124),(R Z2680 u124 124)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4016 u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1293,(R Z5010 u126 126),Z1293,Z1293⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6236 u16 16) u80 80),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u113 Z2921 113),Z7415,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4442 u26 26) u90 90),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1510,(R Z5307 u124 124),Z1510,Z1510⟩,⟨(R u45 Z2309 45),(R (R Z6772 u16 16) u80 80),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3234 u64 64),Z7575,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4724 u124 124) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1660,(R (R Z5587 u26 26) u90 90),Z1660,Z1660⟩,⟨(R u113 Z2549 113),Z7102,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3464,Z7755,Z3464,Z3464⟩⟩,⟨⟨Z1038,(R Z4859 u72 72),Z1038,Z1038⟩,⟨Z1885,(R Z5699 u124 124),Z1885,Z1885⟩,⟨Z2736,(R (R Z7340 u16 16) u80 80),Z2736,Z2736⟩,Z3735⟩⟩,⟨⟨⟨Z163,Z4104,Z163,Z163⟩,⟨Z1391,Z5042,Z1391,Z1391⟩,⟨(R u43 Z2213 43),(R (R Z6279 u16 16) u80 80),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),Z7440,(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R Z586 u16 16),(R (R (R Z4462 u26 26) u90 90) u126 126),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1572,Z5354,Z1572,Z1572⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6797,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3263,Z7612,Z3263,Z3263⟩⟩,⟨⟨(R Z962 u23 23),(R Z4775 u72 72),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R (R Z5605 u26 26) u90 90) u124 124),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2591 49),(R (R Z7184 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3525,Z7788,Z3525,Z3525⟩⟩,⟨⟨Z1104,(R (R (R Z4901 u72 72) u124 124) u126 126),Z1104,Z1104⟩,⟨(R u102 Z1981 102),(R Z5740 u124 124),(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨Z2815,(R (R Z7358 u16 16) u80 80),Z2815,Z2815⟩,Z3800⟩⟩,⟨⟨⟨(R u87 Z343 87),Z4240,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1430,(R Z5213 u86 86),Z1430,Z1430⟩,⟨(R u107 Z2235 107),Z6466,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u107 Z3045 107),Z7475,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z618,(R Z4542 u124 124),Z618,Z618⟩,⟨(R u87 Z1603 87),(R (R Z5415 u124 124) u126 126),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R (R Z2484 u80 80) u110 110),Z6844,(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,⟨Z3324,Z7654,Z3324,Z3324⟩⟩,⟨⟨Z998,(R (R Z4801 u72 72) u86 86),Z998,Z998⟩,⟨(R u107 Z1815 107),(R (R (R Z5623 u26 26) u90 90) u126 126),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2650,(R (R (R Z7306 u16 16) u64 64) u80 80),Z2650,Z2650⟩,⟨Z3615,Z7846,Z3615,Z3615⟩⟩,⟨⟨(R u87 Z1188 87),Z4943,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2046,(R Z5771 u124 124),Z2046,Z2046⟩,⟨Z2847,(R (R Z7375 u16 16) u80 80),Z2847,Z2847⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3883,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1224 u23 23),(R (R (R Z4989 u26 26) u90 90) u126 126),(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨Z2083,(R Z5845 u126 126),Z2083,Z2083⟩,⟨Z2883,(R (R (R Z7396 u16 16) u64 64) u80 80),Z2883,Z2883⟩⟩,⟨⟨Z459,(R Z4366 u86 86),Z459,Z459⟩,⟨Z1489,(R Z5275 u126 126),Z1489,Z1489⟩,⟨(R u107 Z2272 107),(R Z6700 u64 64),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u109 Z3151 109),Z7552,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z767,Z4676,Z767,Z767⟩,⟨Z1630,(R (R Z5461 u86 86) u124 124),Z1630,Z1630⟩,⟨(R u113 Z2521 113),(R (R Z7059 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3417,(R Z7686 u64 64),Z3417,Z3417⟩⟩,⟨⟨Z1026,(R Z4840 u72 72),Z1026,Z1026⟩,⟨Z1866,(R (R (R (R Z5650 u26 26) u90 90) u124 124) u126 126),Z1866,Z1866⟩,⟨(R u49 Z2694 49),(R (R Z7328 u16 16) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4044 u72 72) u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1305 u90 90),(R Z5018 u124 124),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2177,(R (R Z6244 u16 16) u80 80),Z2177,Z2177⟩,⟨Z2942,Z7420,Z2942,Z2942⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4447 u26 26) u90 90),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1516,(R Z5317 u86 86),Z1516,Z1516⟩,⟨(R u109 Z2319 109),(R (R Z6776 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3238,Z7588,Z3238,Z3238⟩⟩,⟨⟨(R Z907 u26 26),(R (R Z4736 u72 72) u86 86),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1669,(R (R Z5592 u26 26) u90 90),Z1669,Z1669⟩,⟨(R u113 Z2553 113),Z7163,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3489,Z7774,Z3489,Z3489⟩⟩,⟨⟨Z1042,(R (R Z4866 u72 72) u126 126),Z1042,Z1042⟩,⟨Z1889,Z5708,Z1889,Z1889⟩,⟨(R Z2757 u38 38),(R (R Z7344 u16 16) u80 80),(R Z2757 u38 38),(R Z2757 u38 38)⟩,Z3760⟩⟩,⟨⟨⟨Z176,Z4120,Z176,Z176⟩,⟨Z1407,(R Z5052 u126 126),Z1407,Z1407⟩,⟨(R u43 Z2222 43),(R (R Z6288 u16 16) u80 80),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),Z7449,(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4466 u26 26) u90 90),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1578,Z5383,Z1578,Z1578⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6809,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3310,(R Z7622 u64 64),Z3310,Z3310⟩⟩,⟨⟨(R u87 Z979 87),(R Z4783 u72 72),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1755,(R (R Z5610 u26 26) u90 90),Z1755,Z1755⟩,⟨(R u113 Z2605 113),(R (R Z7294 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3557,(R Z7795 u64 64),Z3557,Z3557⟩⟩,⟨⟨Z1113,(R Z4922 u86 86),Z1113,Z1113⟩,⟨(R (R u102 Z1990 102) u110 110),Z5749,(R (R u102 Z1990 102) u110 110),(R (R u102 Z1990 102) u110 110)⟩,⟨Z2821,(R (R Z7363 u16 16) u80 80),Z2821,Z2821⟩,Z3823⟩⟩,⟨⟨⟨Z359,Z4252,Z359,Z359⟩,⟨Z1444,(R Z5221 u86 86),Z1444,Z1444⟩,⟨(R u107 Z2239 107),Z6476,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z3073 u64 64),Z7480,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4550,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u87 Z1607 87),(R (R (R Z5432 u26 26) u86 86) u90 90),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u49 Z2496 49),Z6851,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3335,Z7658,Z3335,Z3335⟩⟩,⟨⟨Z1002,(R (R Z4807 u72 72) u86 86),Z1002,Z1002⟩,⟨(R u107 Z1828 107),(R (R Z5634 u26 26) u90 90),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2654,(R (R Z7310 u16 16) u80 80),Z2654,Z2654⟩,⟨Z3619,(R Z7851 u64 64),Z3619,Z3619⟩⟩,⟨⟨(R u87 Z1195 87),(R Z4954 u86 86),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2054,(R (R Z5786 u124 124) u126 126),Z2054,Z2054⟩,⟨Z2856,(R (R Z7379 u16 16) u80 80),Z2856,Z2856⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z3976 u72 72),Z88,Z88⟩,⟨Z1245,Z4993,Z1245,Z1245⟩,⟨Z2092,(R Z5861 u124 124),Z2092,Z2092⟩,⟨Z2888,Z7402,Z2888,Z2888⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z4426 u26 26) u90 90),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1499,(R Z5282 u124 124),Z1499,Z1499⟩,⟨(R u45 Z2297 45),Z6755,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3176,Z7567,Z3176,Z3176⟩⟩,⟨⟨(R Z775 u80 80),Z4692,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z5480 u86 86),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u49 Z2525 49),(R (R Z7064 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3433,Z7736,Z3433,Z3433⟩⟩,⟨⟨Z1030,(R Z4848 u72 72),Z1030,Z1030⟩,⟨Z1875,(R Z5660 u124 124),Z1875,Z1875⟩,⟨(R u113 Z2714 113),(R (R Z7332 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3710⟩⟩,⟨⟨⟨Z146,(R Z4062 u86 86),Z146,Z146⟩,⟨Z1362,Z5023,Z1362,Z1362⟩,⟨Z2196,(R (R Z6262 u16 16) u80 80),Z2196,Z2196⟩,⟨Z2957,Z7425,Z2957,Z2957⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4452 u26 26) u90 90),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1521,(R (R Z5342 u26 26) u90 90),Z1521,Z1521⟩,⟨(R u109 Z2325 109),Z6780,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3244,Z7599,Z3244,Z3244⟩⟩,⟨⟨(R (R Z932 u66 66) u86 86),(R Z4744 u72 72),(R (R Z932 u66 66) u86 86),(R (R Z932 u66 66) u86 86)⟩,⟨(R Z1675 u80 80),(R (R (R Z5596 u26 26) u90 90) u126 126),(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨(R u113 Z2557 113),(R (R Z7174 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3496,Z7779,Z3496,Z3496⟩⟩,⟨⟨(R Z1068 u23 23),(R (R Z4874 u72 72) u126 126),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u109 (R u102 Z1918 102) 109),(R Z5715 u126 126),(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨Z2787,(R (R Z7349 u16 16) u80 80),Z2787,Z2787⟩,Z3764⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u72 72),(R (R Z4202 u26 26) u90 90),(R (R Z189 u66 66) u72 72),(R (R Z189 u66 66) u72 72)⟩,⟨Z1412,(R (R Z5195 u26 26) u90 90),Z1412,Z1412⟩,⟨(R u107 Z2226 107),Z6302,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u43 Z3007 43),Z7457,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨Z599,Z4492,Z599,Z599⟩,⟨Z1585,(R Z5387 u124 124),Z1585,Z1585⟩,⟨(R Z2456 u64 64),Z6821,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3314 u126 126),Z7628,(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩,⟨⟨Z989,(R Z4792 u72 72),Z989,Z989⟩,⟨Z1771,(R (R (R Z5614 u26 26) u90 90) u124 124),Z1771,Z1771⟩,⟨(R u113 Z2617 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3578,Z7834,Z3578,Z3578⟩⟩,⟨⟨(R u87 Z1178 87),Z4928,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2020,Z5755,Z2020,Z2020⟩,⟨(R u87 Z2831 87),(R (R Z7367 u16 16) u80 80),(R u87 Z2831 87),(R u87 Z2831 87)⟩,Z3828⟩⟩,⟨⟨⟨(R (R Z374 u6 6) u16 16),Z4292,(R (R Z374 u6 6) u16 16),(R (R Z374 u6 6) u16 16)⟩,⟨(R (R Z1461 u90 90) u124 124),(R (R Z5238 u26 26) u90 90),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u43 Z2243 43),(R Z6492 u64 64),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z3077 u64 64),Z7492,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u109 Z663 109),Z4576,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1611,(R (R (R Z5437 u26 26) u86 86) u90 90),Z1611,Z1611⟩,⟨(R u113 Z2508 113),(R Z6855 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3357,Z7667,Z3357,Z3357⟩⟩,⟨⟨Z1007,(R (R (R Z4826 u26 26) u72 72) u90 90),Z1007,Z1007⟩,⟨Z1841,(R (R Z5638 u26 26) u90 90),Z1841,Z1841⟩,⟨Z2666,(R (R Z7315 u16 16) u80 80),Z2666,Z2666⟩,Z3637⟩,⟨⟨(R u87 Z1199 87),(R Z4962 u86 86),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2058,(R Z5799 u124 124),Z2058,Z2058⟩,⟨(R Z2865 u64 64),(R (R Z7384 u16 16) u80 80),(R Z2865 u64 64),(R Z2865 u64 64)⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3876,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1215,(R (R Z4981 u26 26) u90 90),Z1215,Z1215⟩,⟨Z2069,Z5806,Z2069,Z2069⟩,⟨Z2873,(R (R Z7389 u16 16) u80 80),Z2873,Z2873⟩⟩,⟨⟨(R (R Z379 u6 6) u16 16),(R (R (R Z4318 u26 26) u86 86) u90 90),(R (R Z379 u6 6) u16 16),(R (R Z379 u6 6) u16 16)⟩,⟨Z1466,(R (R (R Z5244 u26 26) u90 90) u124 124),Z1466,Z1466⟩,⟨(R u43 Z2248 43),(R Z6600 u64 64),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u45 Z3115 45),Z7526,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u110 110),Z4608,(R (R (R u78 Z720 78) u80 80) u110 110),(R (R (R u78 Z720 78) u80 80) u110 110)⟩,⟨(R u87 Z1616 87),(R (R (R Z5442 u26 26) u86 86) u90 90),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u113 Z2513 113),Z6876,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3390,(R Z7677 u64 64),Z3390,Z3390⟩⟩,⟨⟨Z1018,(R (R (R Z4832 u26 26) u72 72) u90 90),Z1018,Z1018⟩,⟨Z1850,(R (R Z5643 u26 26) u90 90),Z1850,Z1850⟩,⟨(R Z2676 u124 124),(R (R Z7321 u16 16) u80 80),(R Z2676 u124 124),(R Z2676 u124 124)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4004 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1278 u26 26),Z5002,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6170 u16 16) u80 80),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2893,Z7412,Z2893,Z2893⟩⟩,⟨⟨(R u78 Z498 78),(R (R Z4432 u26 26) u90 90),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1506,Z5299,Z1506,Z1506⟩,⟨(R u45 Z2306 45),(R (R Z6769 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3184 u64 64),Z7572,(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4712 u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1655,(R (R Z5503 u86 86) u124 124),Z1655,Z1655⟩,⟨(R u49 Z2530 49),Z7077,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3460,Z7742,Z3460,Z3460⟩⟩,⟨⟨Z1035,(R (R Z4856 u72 72) u124 124),Z1035,Z1035⟩,⟨Z1882,(R Z5677 u124 124),Z1882,Z1882⟩,⟨(R u113 Z2726 113),(R (R Z7337 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3719⟩⟩,⟨⟨⟨Z160,Z4080,Z160,Z160⟩,⟨Z1385,(R Z5039 u124 124),Z1385,Z1385⟩,⟨(R Z2206 u110 110),(R (R Z6274 u16 16) u80 80),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R Z2971 u26 26),Z7430,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z565,(R (R (R Z4459 u26 26) u90 90) u124 124),Z565,Z565⟩,⟨(R (R Z1544 u14 14) u26 26),(R (R (R Z5349 u26 26) u90 90) u124 124),(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R u45 Z2332 45),Z6789,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3260,(R Z7604 u64 64),Z3260,Z3260⟩⟩,⟨⟨(R Z958 u23 23),(R Z4772 u72 72),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5602 u26 26) u90 90),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2579 49),(R (R Z7181 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3517,Z7785,Z3517,Z3517⟩⟩,⟨⟨Z1099,(R (R Z4898 u72 72) u124 124),Z1099,Z1099⟩,⟨(R u102 (R u70 Z1973 70) 102),(R Z5735 u124 124),(R u102 (R u70 Z1973 70) 102),(R u102 (R u70 Z1973 70) 102)⟩,⟨Z2804,(R (R Z7355 u16 16) u80 80),Z2804,Z2804⟩,Z3793⟩⟩,⟨⟨⟨Z309,Z4220,Z309,Z309⟩,⟨Z1421,(R (R (R Z5209 u26 26) u86 86) u90 90),Z1421,Z1421⟩,⟨(R u107 Z2232 107),Z6338,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u107 Z3041 107),Z7468,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z614 u80 80),Z4514,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u87 Z1600 87),(R Z5401 u126 126),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨Z2478,Z6830,Z2478,Z2478⟩,⟨Z3319,Z7648,Z3319,Z3319⟩⟩,⟨⟨Z995,(R (R Z4797 u72 72) u126 126),Z995,Z995⟩,⟨(R u43 Z1801 43),(R (R Z5620 u26 26) u90 90),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2647,(R (R Z7303 u16 16) u80 80),Z2647,Z2647⟩,⟨Z3612,Z7843,Z3612,Z3612⟩⟩,⟨⟨(R u87 Z1184 87),Z4936,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2041,Z5768,Z2041,Z2041⟩,⟨Z2843,(R (R Z7372 u16 16) u80 80),Z2843,Z2843⟩,Z3843⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3880,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z1219,(R (R Z4986 u26 26) u90 90),Z1219,Z1219⟩,⟨(R u102 Z2078 102),(R Z5815 u124 124),(R u102 Z2078 102),(R u102 Z2078 102)⟩,⟨Z2879,(R (R Z7393 u16 16) u80 80),Z2879,Z2879⟩⟩,⟨⟨(R u65 Z440 65),(R Z4344 u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1472,Z5258,Z1472,Z1472⟩,⟨(R u43 Z2252 43),Z6690,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u109 Z3145 109),Z7534,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4616 u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1625,(R Z5453 u86 86),Z1625,Z1625⟩,⟨(R u113 Z2517 113),(R (R Z7055 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3397,Z7682,Z3397,Z3397⟩⟩,⟨⟨Z1023,(R (R (R (R Z4836 u26 26) u72 72) u90 90) u126 126),Z1023,Z1023⟩,⟨Z1859,(R (R (R Z5647 u26 26) u90 90) u124 124),Z1859,Z1859⟩,⟨(R u49 Z2682 49),(R (R Z7325 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4032 u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1301 u90 90),Z5011,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2155,(R (R Z6238 u16 16) u80 80),Z2155,Z2155⟩,⟨(R u113 Z2924 113),Z7417,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4444 u26 26) u90 90),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1513,(R (R Z5310 u124 124) u126 126),Z1513,Z1513⟩,⟨(R u45 Z2310 45),(R (R Z6773 u16 16) u80 80),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3235 u64 64),Z7576,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4728 u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1662,(R (R Z5588 u26 26) u90 90),Z1662,Z1662⟩,⟨(R u113 Z2550 113),Z7112,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3465,Z7759,Z3465,Z3465⟩⟩,⟨⟨Z1039,(R Z4861 u72 72),Z1039,Z1039⟩,⟨Z1886,Z5704,Z1886,Z1886⟩,⟨Z2743,(R (R Z7341 u16 16) u80 80),Z2743,Z2743⟩,Z3756⟩⟩,⟨⟨⟨Z164,Z4108,Z164,Z164⟩,⟨Z1393,Z5046,Z1393,Z1393⟩,⟨(R u43 Z2214 43),(R (R Z6280 u16 16) u80 80),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),Z7444,(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R Z587 u16 16),(R (R (R Z4463 u26 26) u90 90) u126 126),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1573,Z5357,Z1573,Z1573⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6801,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3298,Z7613,Z3298,Z3298⟩⟩,⟨⟨(R u87 Z967 87),(R Z4780 u72 72),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1731,(R (R (R Z5606 u26 26) u90 90) u126 126),Z1731,Z1731⟩,⟨(R u113 Z2602 113),(R (R Z7185 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3545,Z7791,Z3545,Z3545⟩⟩,⟨⟨Z1106,(R (R Z4902 u72 72) u124 124),Z1106,Z1106⟩,⟨(R u102 (R u70 Z1982 70) 102),Z5742,(R u102 (R u70 Z1982 70) 102),(R u102 (R u70 Z1982 70) 102)⟩,⟨Z2816,(R (R Z7360 u16 16) u80 80),Z2816,Z2816⟩,Z3817⟩⟩,⟨⟨⟨(R u87 Z345 87),(R Z4244 u124 124),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1431,(R Z5215 u86 86),Z1431,Z1431⟩,⟨(R u107 Z2236 107),Z6470,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z3047 u124 124),Z7476,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u45 Z631 45),(R Z4544 u124 124),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1604,(R Z5416 u124 124),Z1604,Z1604⟩,⟨(R (R Z2485 u80 80) u110 110),Z6846,(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,⟨Z3326,Z7655,Z3326,Z3326⟩⟩,⟨⟨Z999,(R (R Z4802 u72 72) u86 86),Z999,Z999⟩,⟨(R u107 Z1818 107),(R (R Z5624 u26 26) u90 90),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2651,(R (R Z7307 u16 16) u80 80),Z2651,Z2651⟩,⟨Z3616,(R Z7847 u64 64),Z3616,Z3616⟩⟩,⟨⟨(R u87 Z1189 87),Z4946,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2047,(R Z5772 u126 126),Z2047,Z2047⟩,⟨Z2850,(R (R (R Z7376 u16 16) u64 64) u80 80),Z2850,Z2850⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3884,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u87 Z1232 87),(R (R Z4990 u26 26) u90 90),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u102 Z2086 102),(R (R Z5850 u124 124) u126 126),(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨Z2884,(R (R (R Z7397 u16 16) u64 64) u80 80),Z2884,Z2884⟩⟩,⟨⟨Z463,(R Z4368 u86 86),Z463,Z463⟩,⟨Z1490,Z5278,Z1490,Z1490⟩,⟨(R u107 Z2273 107),(R (R Z6732 u16 16) u80 80),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z3153 u126 126),Z7553,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨(R Z772 u80 80),Z4680,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1636,(R Z5463 u86 86),Z1636,Z1636⟩,⟨Z2522,(R (R Z7060 u16 16) u80 80),Z2522,Z2522⟩,⟨Z3418,(R Z7687 u64 64),Z3418,Z3418⟩⟩,⟨⟨Z1027,(R Z4842 u72 72),Z1027,Z1027⟩,⟨Z1867,(R (R (R Z5651 u26 26) u90 90) u124 124),Z1867,Z1867⟩,⟨(R u113 Z2708 113),(R (R Z7329 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4048 u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1306,(R Z5019 u126 126),Z1306,Z1306⟩,⟨Z2178,(R (R Z6246 u16 16) u80 80),Z2178,Z2178⟩,⟨Z2946,(R Z7422 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4448 u26 26) u90 90),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1517,(R (R Z5324 u86 86) u124 124),Z1517,Z1517⟩,⟨(R u109 Z2320 109),(R (R Z6777 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3239,Z7592,Z3239,Z3239⟩⟩,⟨⟨(R Z908 u26 26),(R (R (R Z4738 u26 26) u72 72) u90 90),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R Z1672 u80 80),(R (R Z5593 u26 26) u90 90),(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨(R u113 Z2554 113),Z7165,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3491,(R Z7775 u64 64),Z3491,Z3491⟩⟩,⟨⟨Z1050,(R Z4867 u72 72),Z1050,Z1050⟩,⟨Z1890,Z5710,Z1890,Z1890⟩,⟨(R u102 Z2763 102),(R (R Z7345 u16 16) u80 80),(R u102 Z2763 102),(R u102 Z2763 102)⟩,Z3761⟩⟩,⟨⟨⟨Z177,(R Z4194 u86 86),Z177,Z177⟩,⟨Z1408,(R (R Z5054 u124 124) u126 126),Z1408,Z1408⟩,⟨(R u43 Z2223 43),(R (R (R Z6289 u16 16) u64 64) u80 80),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2999,Z7454,Z2999,Z2999⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4468 u26 26) u90 90),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1579,Z5384,Z1579,Z1579⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6814,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R (R Z3311 u124 124) u126 126),Z7623,(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩,⟨⟨(R u87 Z980 87),(R (R (R Z4786 u26 26) u72 72) u90 90),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R Z1756 u38 38),(R (R Z5611 u26 26) u90 90),(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u113 Z2612 113),(R (R Z7295 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3560,(R Z7814 u64 64),Z3560,Z3560⟩⟩,⟨⟨(R u87 Z1175 87),(R (R Z4924 u26 26) u90 90),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2006,(R (R Z5750 u124 124) u126 126),Z2006,Z2006⟩,⟨(R u87 Z2822 87),(R (R Z7364 u16 16) u80 80),(R u87 Z2822 87),(R u87 Z2822 87)⟩,Z3825⟩⟩,⟨⟨⟨Z360,(R (R Z4262 u26 26) u90 90),Z360,Z360⟩,⟨Z1445,(R (R Z5235 u26 26) u90 90),Z1445,Z1445⟩,⟨(R u107 Z2240 107),Z6478,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z3074 u64 64),Z7483,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4556,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1608,(R (R (R Z5433 u26 26) u86 86) u90 90),Z1608,Z1608⟩,⟨(R u49 Z2505 49),Z6852,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3337,(R Z7659 u64 64),Z3337,Z3337⟩⟩,⟨⟨Z1003,(R (R Z4809 u72 72) u86 86),Z1003,Z1003⟩,⟨Z1833,(R (R (R Z5635 u26 26) u90 90) u124 124),Z1833,Z1833⟩,⟨Z2660,(R (R Z7311 u16 16) u80 80),Z2660,Z2660⟩,Z3620⟩,⟨⟨(R u87 Z1196 87),(R Z4955 u86 86),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2055,(R Z5787 u124 124),Z2055,Z2055⟩,⟨Z2859,(R (R Z7381 u16 16) u80 80),Z2859,Z2859⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z3984 u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1253 u72 72) u86 86),Z4996,(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,⟨(R Z2100 u72 72),(R Z5870 u124 124),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2889,Z7405,Z2889,Z2889⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R Z4428 u26 26) u90 90),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1500,Z5284,Z1500,Z1500⟩,⟨(R u45 Z2298 45),(R (R Z6764 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3179 u64 64),Z7568,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z776,Z4696,Z776,Z776⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5491 u86 86) u124 124),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2526 49),(R (R Z7065 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3434,Z7737,Z3434,Z3434⟩⟩,⟨⟨Z1031,(R Z4849 u72 72),Z1031,Z1031⟩,⟨Z1876,(R Z5661 u126 126),Z1876,Z1876⟩,⟨(R u113 Z2718 113),(R (R Z7333 u16 16) u80 80),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3712⟩⟩,⟨⟨⟨Z148,(R Z4064 u86 86),Z148,Z148⟩,⟨Z1365,(R Z5026 u124 124),Z1365,Z1365⟩,⟨(R Z2202 u110 110),(R (R Z6265 u16 16) u80 80),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z2958,Z7426,Z2958,Z2958⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4454 u26 26) u90 90),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1523,(R (R Z5343 u26 26) u90 90),Z1523,Z1523⟩,⟨(R u109 Z2326 109),Z6781,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3246,Z7600,Z3246,Z3246⟩⟩,⟨⟨(R (R Z933 u66 66) u90 90),(R (R Z4748 u72 72) u124 124),(R (R Z933 u66 66) u90 90),(R (R Z933 u66 66) u90 90)⟩,⟨(R Z1676 u80 80),(R (R Z5597 u26 26) u90 90),(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨(R u113 Z2558 113),(R (R Z7175 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3498,Z7780,Z3498,Z3498⟩⟩,⟨⟨(R u87 Z1083 87),(R Z4875 u72 72),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u109 (R u102 Z1924 102) 109),Z5716,(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨Z2789,(R (R Z7350 u16 16) u80 80),Z2789,Z2789⟩,Z3765⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u72 72),(R (R Z4203 u26 26) u90 90),(R (R Z190 u66 66) u72 72),(R (R Z190 u66 66) u72 72)⟩,⟨Z1413,Z5199,Z1413,Z1413⟩,⟨(R u107 Z2227 107),Z6314,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u43 Z3009 43),Z7458,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z605,Z4496,Z605,Z605⟩,⟨Z1588,(R Z5388 u126 126),Z1588,Z1588⟩,⟨(R Z2457 u16 16),Z6822,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3315 u124 124),(R Z7629 u64 64),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨Z990,(R Z4793 u72 72),Z990,Z990⟩,⟨(R u102 Z1774 102),(R (R (R Z5615 u26 26) u90 90) u126 126),(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨Z2628,(R (R Z7299 u16 16) u80 80),Z2628,Z2628⟩,⟨Z3589,(R Z7836 u64 64),Z3589,Z3589⟩⟩,⟨⟨(R u87 Z1179 87),Z4930,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2021,Z5757,Z2021,Z2021⟩,⟨(R u87 Z2833 87),(R (R Z7368 u16 16) u80 80),(R u87 Z2833 87),(R u87 Z2833 87)⟩,Z3829⟩⟩,⟨⟨⟨(R (R Z375 u6 6) u16 16),Z4296,(R (R Z375 u6 6) u16 16),(R (R Z375 u6 6) u16 16)⟩,⟨(R (R Z1462 u90 90) u124 124),(R (R Z5240 u26 26) u90 90),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u43 Z2244 43),Z6578,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z3078 u64 64),Z7503,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R Z4582 u126 126),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨(R u87 Z1612 87),(R (R (R Z5438 u26 26) u86 86) u90 90),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u113 Z2509 113),Z6869,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3359,Z7668,Z3359,Z3359⟩⟩,⟨⟨Z1008,(R (R (R Z4827 u26 26) u72 72) u90 90),Z1008,Z1008⟩,⟨Z1843,(R (R Z5639 u26 26) u90 90),Z1843,Z1843⟩,⟨Z2667,(R (R Z7316 u16 16) u80 80),Z2667,Z2667⟩,Z3639⟩,⟨⟨(R u87 Z1200 87),(R (R Z4963 u86 86) u124 124),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2059,(R Z5800 u126 126),Z2059,Z2059⟩,⟨(R Z2866 u64 64),(R (R Z7385 u16 16) u80 80),(R Z2866 u64 64),(R Z2866 u64 64)⟩,Z3868⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29948 ok29948)
