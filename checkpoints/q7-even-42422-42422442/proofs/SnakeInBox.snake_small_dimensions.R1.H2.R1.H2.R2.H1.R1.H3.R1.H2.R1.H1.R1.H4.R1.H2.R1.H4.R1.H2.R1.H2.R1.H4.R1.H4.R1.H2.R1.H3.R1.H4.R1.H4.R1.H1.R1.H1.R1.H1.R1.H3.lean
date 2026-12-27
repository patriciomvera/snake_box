import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s30245 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277117) (lf 57349) (lf 57349)) (node (lf 11879686309) (lf 13825835086) (lf 11879686309) (lf 11879686309)) (node (lf 99135754527527676485877828) (lf 9150449853951027707962) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638241481) (lf 1071946878650122276) (lf 15638241481) (lf 15638241481))) (node (node (lf 2885804043) (lf 3162479) (lf 2885804043) (lf 2885804043)) (node (lf 105564995961004) (lf 7379409281792660979736) (lf 105564995961004) (lf 105564995961004)) (node (lf 53331750412365) (lf 1062972117136277518) (lf 53331750412365) (lf 53331750412365)) (node (lf 15638077617) (lf 9445588750832151019576) (lf 15638077617) (lf 15638077617))) (node (node (lf 10671546515) (lf 15033172003) (lf 10671546515) (lf 10671546515)) (node (lf 106115288719513) (lf 1008900885134966814) (lf 106115288719513) (lf 106115288719513)) (node (lf 8120901657) (lf 1004407182856798264) (lf 8120901657) (lf 8120901657)) (lf 141303956299961)) (node (node (lf 10773348921001831055364) (lf 1008913531800387648) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 4362592313) (lf 1117002666804314152) (lf 4362592313) (lf 4362592313)) (node (lf 1892581) (lf 9445561702846107680776) (lf 1892581) (lf 1892581)) (lf 17249018049))) (node (node (node (lf 1597579) (lf 3457353) (lf 1597579) (lf 1597579)) (node (lf 34637770743847) (lf 105565330604086) (lf 34637770743847) (lf 34637770743847)) (node (lf 128107668906121) (lf 9150512907644345892928) (lf 128107668906121) (lf 128107668906121)) (node (lf 16846250155) (lf 855775192826740774) (lf 16846250155) (lf 16846250155))) (node (node (lf 43433863667727) (lf 3449251) (lf 43433863667727) (lf 43433863667727)) (node (lf 12013838485) (lf 900814493675225112) (lf 12013838485) (lf 12013838485)) (node (lf 680003) (lf 1004417077119418404) (lf 680003) (lf 680003)) (node (lf 9224480056519836713138) (lf 1098992666072973372) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 119309428007049) (lf 918841536568459288) (lf 119309428007049) (lf 119309428007049)) (node (lf 105015911276715) (lf 9150404802561591132190) (lf 105015911276715) (lf 105015911276715)) (node (lf 1007691) (lf 130856849883196) (lf 1007691) (lf 1007691)) (lf 8389615675)) (node (node (lf 819750800901554310) (lf 1135030259721961539) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 141300197695665) (lf 1117004869317623884) (lf 141300197695665) (lf 141300197695665)) (node (lf 7315726437) (lf 8781695088973470040072) (lf 7315726437) (lf 7315726437)) (lf 3293449))) (node (node (node (lf 13221666949) (lf 3359063) (lf 13221666949) (lf 13221666949)) (node (lf 105015240155303) (lf 109964048269376) (lf 105015240155303) (lf 105015240155303)) (node (lf 44535388921925) (lf 9298167931624653324364) (lf 44535388921925) (lf 44535388921925)) (node (lf 16980484301) (lf 936842186350624810) (lf 16980484301) (lf 16980484301))) (node (node (lf 1543675923) (lf 3506559) (lf 1543675923) (lf 1543675923)) (node (lf 34638307581975) (lf 7822239225953552613400) (lf 34638307581975) (lf 34638307581975)) (node (lf 9003002017000365523092) (lf 1062972118746890278) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104933028069) (lf 9445795942803289505896) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12550660251) (lf 112163272884264) (lf 12550660251) (lf 12550660251)) (node (lf 4362592311) (lf 9298059819944828796958) (lf 4362592311) (lf 4362592311)) (node (lf 9224371956932425629850) (lf 1153049062921994344) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 114852675792889672121417788)) (node (node (lf 26940786647049) (lf 138548666662936) (lf 26940786647049) (lf 26940786647049)) (node (lf 55531042054213) (lf 9297996778346138517550) (lf 55531042054213) (lf 55531042054213)) (node (lf 15906676901) (lf 1071934784022216718) (lf 15906676901) (lf 15906676901)) (lf 3293473))) (node (node (node (lf 7305658333200028598407) (lf 3162467) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8781505959783715651750) (lf 136353133035596) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 61028331806735) (lf 1004407179635572744) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040960209) (lf 1071953475719888944) (lf 16040960209) (lf 16040960209))) (node (node (lf 1253525) (lf 12214362166) (lf 1253525) (lf 1253525)) (node (lf 9076653868811560468630) (lf 9150539907251877609496) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2023647) (lf 1004407182319927344) (lf 2023647) (lf 2023647)) (lf 16712130743)) (node (node (lf 4362330137) (lf 954870335063883822) (lf 4362330137) (lf 4362330137)) (node (lf 106115691307167) (lf 837769590141796392) (lf 106115691307167) (lf 106115691307167)) (node (lf 2072797) (lf 8560036922513145774088) (lf 2072797) (lf 2072797)) (lf 8658067553)) (node (node (lf 129204361732267) (lf 12214255656) (lf 129204361732267) (lf 129204361732267)) (node (lf 6912860231) (lf 8265096203806836424750) (lf 6912860231) (lf 6912860231)) (node (lf 15638257863) (lf 747687702123823140) (lf 15638257863) (lf 15638257863)) (lf 3326251)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522881) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1062946280693907620) (lf 16912842876) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 128106595147973) (lf 8265096210403906191418) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449976939) (lf 9445831934216913190948) (lf 7449976939) (lf 7449976939))) (node (node (lf 1663115) (lf 3342703) (lf 1663115) (lf 1663115)) (node (lf 11289920815357227327522) (lf 9297870665461944008728) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 114912858317001) (lf 1004393986301149204) (lf 114912858317001) (lf 114912858317001)) (node (lf 1071986469257216176) (lf 1071961172301299772) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 12282159239) (lf 16644333688) (lf 12282159239) (lf 12282159239)) (node (lf 16711688377) (lf 6862972508620426952734) (lf 16711688377) (lf 16711688377)) (node (lf 14564368537) (lf 1071979319209607224) (lf 14564368537) (lf 14564368537)) (lf 136905641238745)) (node (node (lf 1026915284114751620) (lf 927851487487967304) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 4362575929) (lf 1008922871206674472) (lf 4362575929) (lf 4362575929)) (node (lf 1876131) (lf 1044909887320457224) (lf 1876131) (lf 1876131)) (lf 3187075))) (node (node (node (lf 4630585349) (lf 3457357) (lf 4630585349) (lf 4630585349)) (node (lf 61027123585067) (lf 116560447045686) (lf 61027123585067) (lf 61027123585067)) (node (lf 8560262138234951729288) (lf 9150593972437638709312) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 68726792478797) (lf 1062940778772791334) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 113811198697611) (lf 3187075) (lf 113811198697611) (lf 113811198697611)) (node (lf 16443187365) (lf 1008900884732313624) (lf 16443187365) (lf 16443187365)) (node (lf 1990867) (lf 1099000915631702052) (lf 1990867) (lf 1990867)) (node (lf 68727597867093) (lf 1099005860212703292) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 7969822186296669536392) (lf 1116999920173121560) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 855786745484361882) (lf 7527109338470707314718) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1810635) (lf 140752454680636) (lf 1810635) (lf 1810635)) (lf 16980598971)) (node (node (lf 8486322024707295297670) (lf 10200875032) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 140750441922736) (lf 1008922876307046484) (lf 140750441922736) (lf 140750441922736)) (node (lf 7852630117) (lf 738668408241160206) (lf 7852630117) (lf 7852630117)) (lf 3277077))) (node (node (node (lf 2617319431) (lf 3490135) (lf 2617319431) (lf 2617319431)) (node (lf 131404458762415) (lf 123158187999296) (lf 131404458762415) (lf 131404458762415)) (node (lf 59929625468997) (lf 9298167936022699835476) (lf 59929625468997) (lf 59929625468997)) (node (lf 1957999) (lf 1153014971685634090) (lf 1957999) (lf 1957999))) (node (node (lf 7748434236364146507923) (lf 123158389325859) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107957927) (lf 9297996766251510611992) (lf 101717107957927) (lf 101717107957927)) (node (lf 974919) (lf 1004399485335765034) (lf 974919) (lf 974919)) (lf 16712114389)) (node (node (lf 1810581) (lf 116561320181844) (lf 1810581) (lf 1810581)) (node (lf 4228341815) (lf 8265096195010743402526) (lf 4228341815) (lf 4228341815)) (node (lf 8389402717) (lf 1153055659991761012) (lf 8389402717) (lf 8389402717)) (lf 1153060609606910172)) (node (node (lf 57727112224777) (lf 100066161770526) (lf 57727112224777) (lf 57727112224777)) (node (lf 97926681115943859833552900) (lf 9150449847353957941294) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9003074085041038983332) (lf 9002866869972572291086) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3260709))) (node (node (node (lf 9740205152082650513412) (lf 3342691) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 8781505959233624260750) (lf 136353267253326) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12322785372643846045710) (lf 1071979315988381704) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 16040927409) (lf 9002866888664269963312) (lf 16040927409) (lf 16040927409))) (node (node (lf 1220741) (lf 12885426211) (lf 1220741) (lf 1220741)) (node (lf 66524816023607) (lf 783713199668396062) (lf 66524816023607) (lf 66524816023607)) (node (lf 2023575) (lf 1044957720908464176) (lf 2023575) (lf 2023575)) (lf 2039929)) (node (node (lf 158336117096472) (lf 878307492667850806) (lf 158336117096472) (lf 158336117096472)) (node (lf 105015642808479) (lf 1116992771199516712) (lf 105015642808479) (lf 105015642808479)) (node (lf 1843297) (lf 792708305234821128) (lf 1843297) (lf 1843297)) (lf 8657838145)) (node (node (lf 129205167055019) (lf 13690830888) (lf 129205167055019) (lf 129205167055019)) (node (lf 13490512007) (lf 9298276001523035996206) (lf 13490512007) (lf 13490512007)) (node (lf 16577781927) (lf 792723698397610020) (lf 16577781927) (lf 16577781927)) (lf 3244337)))) (node (node (node (node (lf 1335429) (lf 3227973) (lf 1335429) (lf 1335429)) (node (lf 26941189349391) (lf 109962840309806) (lf 26941189349391) (lf 26941189349391)) (node (lf 128106595147913) (lf 7527172407557188288576) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449960491) (lf 7231916401692590342182) (lf 7449960491) (lf 7449960491))) (node (node (lf 1417355) (lf 3228021) (lf 1417355) (lf 1417355)) (node (lf 16308953267) (lf 918817891967893528) (lf 16308953267) (lf 16308953267)) (node (lf 14027448521) (lf 1004396186398179364) (lf 14027448521) (lf 14027448521)) (node (lf 1990771) (lf 1044942872669356092) (lf 1990771) (lf 1990771))) (node (node (lf 31337759301653) (lf 16912449603) (lf 31337759301653) (lf 31337759301653)) (node (lf 1531963) (lf 7822203200455068467230) (lf 1531963) (lf 1531963)) (node (lf 16711885001) (lf 116011630624828) (lf 16711885001) (lf 16711885001)) (lf 9445854497302812360920)) (node (node (lf 88859811120685952419553314) (lf 954875284275494988) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8657575997) (lf 1135043453861691432) (lf 8657575997) (lf 8657575997)) (node (lf 1990891) (lf 1152996279987961864) (lf 1990891) (lf 1990891)) (lf 3318163))) (node (node (node (lf 1122437) (lf 3457359) (lf 1122437) (lf 1122437)) (node (lf 61026049777679) (lf 105565599039546) (lf 61026049777679) (lf 61026049777679)) (node (lf 5302231115) (lf 9298077857433082495048) (lf 5302231115) (lf 5302231115)) (node (lf 1639370194860933196) (lf 9002866883166711824422) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 113811198828687) (lf 3416479) (lf 113811198828687) (lf 113811198828687)) (node (lf 134152768077988) (lf 7084333434206809341976) (lf 134152768077988) (lf 134152768077988)) (node (lf 102762974726248130400632900) (lf 1004400584578973734) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13724918087124272316500) (lf 1153051255569743932) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 2080595987) (lf 918841536971112478) (lf 2080595987) (lf 2080595987)) (node (lf 1126002723126591642) (lf 7379562407478526738462) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 2056415) (lf 1071979319612260414) (lf 2056415) (lf 2056415)) (lf 2072701)) (node (node (lf 57727112241189) (lf 102264782405656) (lf 57727112241189) (lf 57727112241189)) (node (lf 565315) (lf 1135043457082949752) (lf 565315) (lf 565315)) (node (lf 7852564517) (lf 801718803024461838) (lf 7852564517) (lf 7852564517)) (lf 3424537))) (node (node (node (lf 10134560903) (lf 3490139) (lf 10134560903) (lf 10134560903)) (node (lf 131403384971431) (lf 113263120072776) (lf 131403384971431) (lf 131403384971431)) (node (lf 15906480331) (lf 1004380791356112904) (lf 15906480331) (lf 15906480331)) (node (lf 16040943823) (lf 7010591507102250238000) (lf 16040943823) (lf 16040943823))) (node (node (lf 1243006692703223812) (lf 10940039198) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 135802102669479) (lf 8265042148516679974936) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827033) (lf 1044957720505810986) (lf 1827033) (lf 1827033)) (lf 9298276040563618513108)) (node (node (lf 4228112399) (lf 138551552737404) (lf 4228112399) (lf 4228112399)) (node (lf 4228309039) (lf 9298275992726942973982) (lf 4228309039) (lf 4228309039)) (node (lf 15101305045) (lf 6493992579054663139336) (lf 15101305045) (lf 15101305045)) (lf 8657952831)) (node (node (lf 57728185999369) (lf 112160789856286) (lf 57728185999369) (lf 57728185999369)) (node (lf 7822338331541218279556) (lf 9150485876150976970798) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047274567) (lf 792714902304587796) (lf 7047274567) (lf 7047274567)) (lf 3211559))) (node (node (node (lf 110511187370117) (lf 3309929) (lf 110511187370117) (lf 110511187370117)) (node (lf 167129056133160) (lf 138552693194836) (lf 167129056133160) (lf 167129056133160)) (node (lf 131405532717199) (lf 1004393985898496014) (lf 131405532717199) (lf 131405532717199)) (node (lf 17248919785) (lf 1153019369732145202) (lf 17248919785) (lf 17248919785))) (node (node (lf 1237015) (lf 13423370312) (lf 1237015) (lf 1237015)) (node (lf 35737953443865) (lf 1008893184392364062) (lf 35737953443865) (lf 35737953443865)) (node (lf 5973385289) (lf 1153044111965552688) (lf 5973385289) (lf 5973385289)) (lf 70926621024313)) (node (node (lf 352291) (lf 1135014320695902262) (lf 352291) (lf 352291)) (node (lf 864796144030826654) (lf 900825483422728232) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1013431976714764496) (lf 8560081958509419560968) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 70926620958785)) (node (node (lf 8633913990596238000266) (lf 16643981352) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 57729259987013) (lf 9150449851752004452406) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282196222757368004680) (lf 8560081973902582349860) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3227955)))) (node (node (node (node (lf 1335431) (lf 3293511) (lf 1335431) (lf 1335431)) (node (lf 61026184060967) (lf 123156980039726) (lf 61026184060967) (lf 61026184060967)) (node (lf 128106595131529) (lf 8265060184905422045248) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726059) (lf 801731997163995174) (lf 15906726059) (lf 15906726059))) (node (node (lf 1679493) (lf 3252619) (lf 1679493) (lf 1679493)) (node (lf 8929061901273685835922) (lf 1116976278524985368) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 15101206733) (lf 116009483075620) (lf 15101206733) (lf 15101206733)) (node (lf 16846332147) (lf 1153029265336860732) (lf 16846332147) (lf 16846332147))) (node (node (lf 3825410057) (lf 878301993096364056) (lf 3825410057) (lf 3825410057)) (node (lf 33539064487979) (lf 7084369466302363254814) (lf 33539064487979) (lf 33539064487979)) (node (lf 761931) (lf 127557509644348) (lf 761931) (lf 761931)) (lf 9445854497302006923448)) (node (node (lf 100617059360903) (lf 1008922877850550356) (lf 100617059360903) (lf 100617059360903)) (node (lf 96718788228421268288241712) (lf 1008906383632629814) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1990819) (lf 8781532959386884407304) (lf 1990819) (lf 1990819)) (lf 3514795))) (node (node (node (lf 1220741) (lf 3424597) (lf 1220741) (lf 1220741)) (node (lf 97318524510375) (lf 116560715481146) (lf 97318524510375) (lf 97318524510375)) (node (lf 15772278987) (lf 9298276015816687157320) (lf 15772278987) (lf 15772278987)) (node (lf 15906726061) (lf 828755793951522858) (lf 15906726061) (lf 15906726061))) (node (node (lf 927837191354310794) (lf 3383707) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 1499191) (lf 7822203197156533583896) (lf 1499191) (lf 1499191)) (node (lf 134704470204565) (lf 1004407181648838694) (lf 134704470204565) (lf 134704470204565)) (node (lf 16712114419) (lf 9003056047545201262654) (lf 16712114419) (lf 16712114419))) (node (node (lf 1269899) (lf 100066497314856) (lf 1269899) (lf 1269899)) (node (lf 173731159212093) (lf 9150449838557864919070) (lf 173731159212093) (lf 173731159212093)) (node (lf 1728667) (lf 1099000917779185732) (lf 1728667) (lf 1728667)) (lf 70926889492541)) (node (node (lf 31338833174537) (lf 113259898847256) (lf 31338833174537) (lf 31338833174537)) (node (lf 1630403) (lf 8264961095818015064110) (lf 1630403) (lf 1630403)) (node (lf 15638241477) (lf 882783596854083598) (lf 15638241477) (lf 15638241477)) (lf 3359007))) (node (node (node (lf 11208351879) (lf 3440993) (lf 11208351879) (lf 11208351879)) (node (lf 105015105872015) (lf 138551887888456) (lf 105015105872015) (lf 105015105872015)) (node (lf 15906611405) (lf 1004399483054063624) (lf 15906611405) (lf 15906611405)) (node (lf 16040714415) (lf 882802288551755824) (lf 16040714415) (lf 16040714415))) (node (node (lf 10268876947) (lf 1409187) (lf 10268876947) (lf 10268876947)) (node (lf 9076653869361651925158) (lf 9298077831044803428376) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1728711) (lf 1004400585250062384) (lf 1728711) (lf 1728711)) (lf 974951)) (node (node (lf 999903581552459926) (lf 918829992434565166) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 106115691405487) (lf 927837185984806952) (lf 106115691405487) (lf 106115691405487)) (node (lf 16980353237) (lf 6494001586253917896712) (lf 16980353237) (lf 16980353237)) (lf 1720445434319454270)) (node (node (lf 10994736881380117200906) (lf 136350046027806) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1630279) (lf 9150503890549486485550) (lf 1630279) (lf 1630279)) (node (lf 7986798631) (lf 882786895388966932) (lf 7986798631) (lf 7986798631)) (lf 3195179))) (node (node (node (lf 900803497552822404) (lf 3244397) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 106114751783085) (lf 711652306692849688) (lf 106114751783085) (lf 106114751783085)) (node (lf 8781650092566125265038) (lf 122605076447246) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 17248919729) (lf 1044936275599523896) (lf 17248919729) (lf 17248919729))) (node (node (lf 10268893331) (lf 13825065027) (lf 10268893331) (lf 10268893331)) (node (lf 11511308769138242289688) (lf 837764099294576670) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 8120967257) (lf 1062972119552196658) (lf 8120967257) (lf 8120967257)) (lf 113643749955258445145505848)) (node (node (lf 1400995) (lf 1008913531397734458) (lf 1400995) (lf 1400995)) (node (lf 35738356260913) (lf 1008911876090232872) (lf 35738356260913) (lf 35738356260913)) (node (lf 843877) (lf 828737102253850632) (lf 843877) (lf 843877)) (lf 17249050849)) (node (node (lf 130304007577771) (lf 12483657786) (lf 130304007577771) (lf 130304007577771)) (node (lf 57729796874309) (lf 9150593966940080570422) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282196222757233557544) (lf 882795691481989156) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3227961))))) (node (node (node (node (node (lf 90117) (lf 3326269) (lf 90117) (lf 90117)) (node (lf 130304007577765) (lf 14228488276) (lf 130304007577765) (lf 130304007577765)) (node (lf 99135164195684672269221896) (lf 8265042167208377647162) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16712016073) (lf 1098968476816998436) (lf 16712016073) (lf 16712016073))) (node (node (lf 1171595) (lf 3211631) (lf 1171595) (lf 1171595)) (node (lf 1466419) (lf 7526983234382605828120) (lf 1466419) (lf 1466419)) (node (lf 53331750412361) (lf 1071979316391034894) (lf 53331750412361) (lf 53331750412361)) (node (lf 17248690353) (lf 882809985133166652) (lf 17248690353) (lf 17248690353))) (node (node (lf 12282159251) (lf 15033720928) (lf 12282159251) (lf 12282159251)) (node (lf 136902151184567) (lf 1116987276192055326) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101272277) (lf 1004410481391730744) (lf 15101272277) (lf 15101272277)) (lf 136905775456441)) (node (node (lf 1315106069256880132) (lf 1116999922857476160) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 4362592305) (lf 1008918473160097832) (lf 4362592305) (lf 4362592305)) (node (lf 1925349) (lf 855758700152324104) (lf 1925349) (lf 1925349)) (lf 141303956119745))) (node (node (node (lf 1597587) (lf 3375437) (lf 1597587) (lf 1597587)) (node (lf 25841409253391) (lf 109963377180726) (lf 25841409253391) (lf 25841409253391)) (node (lf 8560262142083443769540) (lf 9298086860234290741312) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15772246187) (lf 882796790993616934) (lf 15772246187) (lf 15772246187))) (node (node (lf 9961593105863866925062) (lf 3473785) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 16443138213) (lf 918828892184739864) (lf 16443138213) (lf 16443138213)) (node (lf 942163) (lf 1044957720103157796) (lf 942163) (lf 942163)) (node (lf 2007157) (lf 1153035862406725692) (lf 2007157) (lf 2007157))) (node (node (lf 828746454143238280) (lf 954870333587488792) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 105015911211163) (lf 9297978755151535980574) (lf 105015911211163) (lf 105015911211163)) (node (lf 1007643) (lf 134155384815676) (lf 1007643) (lf 1007643)) (lf 1007675)) (node (node (lf 1035927981531652258) (lf 1135030264486920288) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 106115624272048) (lf 1135019267827138636) (lf 106115624272048) (lf 106115624272048)) (node (lf 7852597349) (lf 9445777875628221857800) (lf 7852597349) (lf 7852597349)) (lf 3326217))) (node (node (node (lf 13221798021) (lf 3408215) (lf 13221798021) (lf 13221798021)) (node (lf 97318524477583) (lf 112163071557696) (lf 97318524477583) (lf 97318524477583)) (node (lf 59928820162635) (lf 9298276018015710412876) (lf 59928820162635) (lf 59928820162635)) (node (lf 16980484269) (lf 1044928579018129450) (lf 16980484269) (lf 16980484269))) (node (node (lf 1812111379) (lf 3539327) (lf 1812111379) (lf 1812111379)) (node (lf 93696104730989123407855638) (lf 8264961083723387158552) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 729159) (lf 1071979318001647654) (lf 729159) (lf 729159)) (node (lf 139104933028053) (lf 9445831973799331790956) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12550627475) (lf 116561319460904) (lf 12550627475) (lf 12550627475)) (node (lf 4362592303) (lf 9150503881753393463326) (lf 4362592303) (lf 4362592303)) (node (lf 1810525) (lf 1099008066416705644) (lf 1810525) (lf 1810525)) (lf 9445872513900345131228)) (node (node (lf 57727649128485) (lf 10603528222) (lf 57727649128485) (lf 57727649128485)) (node (lf 55531042086981) (lf 7527136368864564609070) (lf 55531042086981) (lf 55531042086981)) (node (lf 16443547845) (lf 1098956382189092878) (lf 16443547845) (lf 16443547845)) (lf 3178789))) (node (node (node (lf 1122313) (lf 3195235) (lf 1122313) (lf 1122313)) (node (lf 8781442908838841073806) (lf 138552156323916) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 61028197556239) (lf 882780299325898760) (lf 61028197556239) (lf 61028197556239)) (node (lf 16040960177) (lf 1098975073886765104) (lf 16040960177) (lf 16040960177))) (node (node (lf 14295441557) (lf 13087719478) (lf 14295441557) (lf 14295441557)) (node (lf 1515577) (lf 9150593950447406153752) (lf 1515577) (lf 1515577)) (node (lf 1826967) (lf 950367285326413872) (lf 1826967) (lf 1826967)) (lf 16577880247)) (node (node (lf 6509813785) (lf 1008901984982138926) (lf 6509813785) (lf 6509813785)) (node (lf 105015911309487) (lf 864791188308672552) (lf 105015911309487) (lf 105015911309487)) (node (lf 1843423) (lf 8781397851398063046664) (lf 1843423) (lf 1843423)) (lf 8658067521)) (node (node (lf 102815948431499) (lf 12482723880) (lf 102815948431499) (lf 102815948431499)) (node (lf 98531217785703672605851654) (lf 9150539919346505515054) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638257831) (lf 8560036937906308562980) (lf 15638257831) (lf 15638257831)) (lf 3457327)))) (node (node (node (node (lf 1106053) (lf 3547567) (lf 1106053) (lf 1106053)) (node (lf 1433647) (lf 100067235512366) (lf 1433647) (lf 1433647)) (node (lf 110514274869385) (lf 9150593969139103825978) (lf 110514274869385) (lf 110514274869385)) (node (lf 8255283307) (lf 765703200144965670) (lf 8255283307) (lf 8255283307))) (node (node (lf 11476787339) (lf 3482023) (lf 11476787339) (lf 11476787339)) (node (lf 11289920815357025861650) (lf 819738698689347608) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 123709085573325) (lf 1004399483859370004) (lf 123709085573325) (lf 123709085573325)) (node (lf 1153052362329948336) (lf 1098982770468175932) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 6715326495144419672198) (lf 16643981379) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16711622809) (lf 7084333437505344225310) (lf 16711622809) (lf 16711622809)) (node (lf 15101272265) (lf 1099000916973879352) (lf 15101272265) (lf 15101272265)) (lf 136905641238713)) (node (node (lf 1368103) (lf 1008916280780783688) (lf 1368103) (lf 1368103)) (node (lf 70922862567481) (lf 1117009263874179112) (lf 70922862567481) (lf 70922862567481)) (node (lf 1925351) (lf 1062924286098374664) (lf 1925351) (lf 1925351)) (lf 3252619))) (node (node (node (lf 2483200005) (lf 3359055) (lf 2483200005) (lf 2483200005)) (node (lf 61026049810447) (lf 123157516910646) (lf 61026049810447) (lf 61026049810447)) (node (lf 8560262142083443769480) (lf 9298167925027583557696) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 68726792429645) (lf 1071947978161750054) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 96217938911367) (lf 3219847) (lf 96217938911367) (lf 96217938911367)) (node (lf 16443187349) (lf 1116987275789402136) (lf 16443187349) (lf 16443187349)) (node (lf 1728659) (lf 1153044111160246308) (lf 1728659) (lf 1728659)) (node (lf 66528306045013) (lf 1153049056546455612) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 972878684850667656) (lf 1135014318682636312) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1126004372998078634) (lf 7822257243650597011486) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 2056413) (lf 1004417078864248894) (lf 2056413) (lf 2056413)) (lf 16846315707)) (node (node (lf 26940786663461) (lf 11543969816) (lf 26940786663461) (lf 26940786663461)) (node (lf 1153027620231119024) (lf 1117009267364134996) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7315693637) (lf 747675607495917582) (lf 7315693637) (lf 7315693637)) (lf 3293461))) (node (node (node (lf 2617368583) (lf 3359067) (lf 2617368583) (lf 2617368583)) (node (lf 131403519221903) (lf 136352327729216) (lf 131403519221903) (lf 131403519221903)) (node (lf 100344827939109294114947140) (lf 9298276022413756923988) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449960527) (lf 9445831937515448074282) (lf 7449960527) (lf 7449960527))) (node (node (lf 1220629) (lf 10939990040) (lf 1220629) (lf 1220629)) (node (lf 105015777091751) (lf 8265006119719660945432) (lf 105015777091751) (lf 105015777091751)) (node (lf 581655) (lf 1004403883382341674) (lf 581655) (lf 581655)) (lf 16980549861)) (node (node (lf 14765211796) (lf 123156846370912) (lf 14765211796) (lf 14765211796)) (node (lf 4228341807) (lf 9150539910550412492830) (lf 4228341807) (lf 4228341807)) (node (lf 6241820749) (lf 639585917903945736) (lf 6241820749) (lf 6241820749)) (lf 1139548161054703836)) (node (node (lf 31339370061833) (lf 102265185058846) (lf 31339370061833) (lf 31339370061833)) (node (lf 117111747322053) (lf 9298023799943902789678) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892455) (lf 9445831922122285285390) (lf 1892455) (lf 1892455)) (lf 3309861))) (node (node (node (lf 9740205152083657170950) (lf 3178857) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1450033) (lf 138552290541646) (lf 1450033) (lf 1450033)) (node (lf 12322920480632667160590) (lf 1099000913752653832) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 17248936145) (lf 9002893910262034235440) (lf 17248936145) (lf 17248936145))) (node (node (lf 14295408773) (lf 12886237248) (lf 14295408773) (lf 14295408773)) (node (lf 31339772715033) (lf 837756396002148382) (lf 31339772715033) (lf 31339772715033)) (node (lf 9076798002143725928598) (lf 1062972119417978928) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 66528440393833)) (node (node (lf 158336117375006) (lf 918841538581725238) (lf 158336117375006) (lf 158336117375006)) (node (lf 864796144299327662) (lf 954865381221548072) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 8657838161) (lf 7010555456314998652936) (lf 8657838161) (lf 8657838161)) (lf 70926889590881)) (node (node (lf 6862972516324592599178) (lf 13825065000) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15503843527) (lf 7084387493895012302902) (lf 15503843527) (lf 15503843527)) (node (lf 15503777959) (lf 7010555471708161441828) (lf 15503777959) (lf 15503777959)) (lf 3260721)))) (node (node (node (node (lf 1597573) (lf 3260741) (lf 1597573) (lf 1597573)) (node (lf 61026184060971) (lf 112161863598126) (lf 61026184060971) (lf 61026184060971)) (node (lf 128107132035269) (lf 7600959383852160712768) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040960235) (lf 7674638259462424887334) (lf 16040960235) (lf 16040960235))) (node (node (lf 1679499) (lf 3277173) (lf 1679499) (lf 1679499)) (node (lf 12550824083) (lf 927825091356852248) (lf 12550824083) (lf 12550824083)) (node (lf 15101206735) (lf 1004399484933111844) (lf 15101206735) (lf 15101206735)) (node (lf 7852679219) (lf 1062957271447273532) (lf 7852679219) (lf 7852679219))) (node (node (lf 1677893641) (lf 16913031292) (lf 1677893641) (lf 1677893641)) (node (lf 34638710399027) (lf 8264925058224903012382) (lf 34638710399027) (lf 34638710399027)) (node (lf 14564270233) (lf 122608700391484) (lf 14564270233) (lf 14564270233)) (lf 9445854497302812360888)) (node (node (lf 88859811084653856798556166) (lf 1008918479804039244) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4362543153) (lf 819750801236213806) (lf 4362543153) (lf 4362543153)) (node (lf 1925315) (lf 7231979435594699227144) (lf 1925315) (lf 1925315)) (lf 3326211))) (node (node (node (lf 10000343173) (lf 3211601) (lf 10000343173) (lf 10000343173)) (node (lf 61027123585039) (lf 109963645616186) (lf 61027123585039) (lf 61027123585039)) (node (lf 7181279307) (lf 8265096218100487585864) (lf 7181279307) (lf 7181279307)) (node (lf 1639378441399468108) (lf 9445588740936546369574) (lf 1639378441399468108) (lf 1639378441399468108))) (node (node (lf 783713206178758790) (lf 3441021) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134152768077972) (lf 7379481339386699038744) (lf 134152768077972) (lf 134152768077972)) (node (lf 102762089264516544363790356) (lf 1004403883113906214) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13724936101522781798484) (lf 1153052355081388092) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 3959676955) (lf 954870333990141982) (lf 3959676955) (lf 3959676955)) (node (lf 68723839311931) (lf 7527136360068471586846) (lf 68723839311931) (lf 68723839311931)) (node (lf 1826971) (lf 1099000917376532542) (lf 1826971) (lf 1826971)) (lf 68727732084845)) (node (node (lf 31339370061863) (lf 105563317338136) (lf 31339370061863) (lf 31339370061863)) (node (lf 581699) (lf 6863008546213539004462) (lf 581699) (lf 581699)) (node (lf 6778560549) (lf 828740400788733966) (lf 6778560549) (lf 6778560549)) (lf 3473689))) (node (node (node (lf 11208302727) (lf 3318163) (lf 11208302727) (lf 11208302727)) (node (lf 105015105904783) (lf 116561655005256) (lf 105015105904783) (lf 105015105904783)) (node (lf 14027432133) (lf 1004392885984198664) (lf 14027432133) (lf 14027432133)) (node (lf 16040943791) (lf 8560118009296671146032) (lf 16040943791) (lf 16040943791))) (node (node (lf 1243039678052057092) (lf 10603749406) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 105015642841255) (lf 9298059816646293913624) (lf 105015642841255) (lf 105015642841255)) (node (lf 1777863) (lf 1062972119015325738) (lf 1777863) (lf 1777863)) (lf 991351)) (node (node (lf 10551816850382935736334) (lf 864786796906020910) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4228309023) (lf 819750793317302312) (lf 4228309023) (lf 4228309023)) (node (lf 15101305037) (lf 738665109706276872) (lf 15101305037) (lf 15101305037)) (lf 1720445434587955310)) (node (node (lf 10994520702000933650442) (lf 113260301500446) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8412634141899923931268) (lf 9298059828740921819182) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047274535) (lf 7010555462912068419604) (lf 7047274535) (lf 7047274535)) (lf 3227943))) (node (node (node (lf 83572078723204) (lf 3342697) (lf 83572078723204) (lf 83572078723204)) (node (lf 167130062790702) (lf 136354475212896) (lf 167130062790702) (lf 167130062790702)) (node (lf 8781650092566125297862) (lf 1004396184921784334) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15906709713) (lf 855785088431390776) (lf 15906709713) (lf 15906709713))) (node (node (lf 2080579607) (lf 13691543628) (lf 2080579607) (lf 2080579607)) (node (lf 66524816023593) (lf 1116979577059868702) (lf 66524816023593) (lf 66524816023593)) (node (lf 8120901717) (lf 1004403883919212594) (lf 8120901717) (lf 8120901717)) (lf 113643749955258445950943320)) (node (node (lf 417827) (lf 878307492936286266) (lf 417827) (lf 417827)) (node (lf 860289795624386718) (lf 918839882200645672) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1153045214564942040) (lf 8707655911099364409352) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 17249050873)) (node (node (lf 8633913991695749628042) (lf 16912449576) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 40136939708425) (lf 8265060179407863906358) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282196222757368004648) (lf 8707655926492527198244) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3359031)))) (node (node (node (node (lf 1597575) (lf 3375433) (lf 1597575) (lf 1597575)) (node (lf 34637904994319) (lf 136351119769646) (lf 34637904994319) (lf 34637904994319)) (node (lf 128107668971721) (lf 9150503900445091135552) (lf 128107668971721) (lf 128107668971721)) (node (lf 16846282987) (lf 828753594928267302) (lf 16846282987) (lf 16846282987))) (node (node (lf 1679533) (lf 3375481) (lf 1679533) (lf 1679533)) (node (lf 12416606373) (lf 783720903363379224) (lf 12416606373) (lf 12416606373)) (node (lf 15101206729) (lf 122606552842276) (lf 15101206729) (lf 15101206729)) (node (lf 16443662515) (lf 1044949469739221052) (lf 16443662515) (lf 16443662515))) (node (node (lf 84628054252196339615170568) (lf 878304192119652376) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 33539064422427) (lf 7527091324072197799966) (lf 33539064422427) (lf 33539064422427)) (node (lf 1007709) (lf 127558314950716) (lf 1007709) (lf 1007709)) (lf 9445854496202495295672)) (node (node (lf 127005875364007) (lf 1135023667417153620) (lf 127005875364007) (lf 127005875364007)) (node (lf 106115691389105) (lf 1008908582655885370) (lf 106115691389105) (lf 106115691389105)) (node (lf 1597603) (lf 9002893888271801679880) (lf 1597603) (lf 1597603)) (lf 3547567))) (node (node (node (lf 1351813) (lf 3473749) (lf 1351813) (lf 1351813)) (node (lf 105015240155307) (lf 123157785346106) (lf 105015240155307) (lf 105015240155307)) (node (lf 13893197963) (lf 9298086866831360507980) (lf 13893197963) (lf 13893197963)) (node (lf 16980484325) (lf 9445561721537805353002) (lf 16980484325) (lf 16980484325))) (node (node (lf 927837191354310790) (lf 3408255) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 31339772796967) (lf 8264925054926368129048) (lf 31339772796967) (lf 31339772796967)) (node (lf 9003002018649834406084) (lf 1004410480183771174) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139104664576213) (lf 9445795919713545322558) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1532059) (lf 107214597963816) (lf 1532059) (lf 1532059)) (node (lf 1564735) (lf 9298023791147809767454) (lf 1564735) (lf 1564735)) (node (lf 2056395) (lf 1062977070374420584) (lf 2056395) (lf 2056395)) (lf 68727329366077)) (node (node (lf 57728185999399) (lf 116558433779736) (lf 57728185999399) (lf 57728185999399)) (node (lf 1663171) (lf 9297978763947629002798) (lf 1663171) (lf 1663171)) (node (lf 15638241445) (lf 936826793187835918) (lf 15638241445) (lf 15638241445)) (lf 3440927))) (node (node (node (lf 13355835527) (lf 3473761) (lf 13355835527) (lf 13355835527)) (node (lf 131404458746023) (lf 113263388508236) (lf 131404458746023) (lf 131404458746023)) (node (lf 8707854109071898132676) (lf 1004400582565707784) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1076488969238724782) (lf 936845484885508144) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1220755) (lf 1597612) (lf 1220755) (lf 1220755)) (node (lf 9076653869361651925142) (lf 8265069170114444247064) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2023635) (lf 1004403883784994864) (lf 2023635) (lf 2023635)) (lf 974903)) (node (node (lf 999903581552459918) (lf 918841538044854318) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 106115691405471) (lf 954858784151683112) (lf 106115691405471) (lf 106115691405471)) (node (lf 1810645) (lf 6789149491433807593480) (lf 1810645) (lf 1810645)) (lf 1720442135784570942)) (node (node (lf 90068884532267569981440010) (lf 138549069316126) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5302198343) (lf 9298077843139431333934) (lf 5302198343) (lf 5302198343)) (node (lf 6912794663) (lf 1044916484390223892) (lf 6912794663) (lf 6912794663)) (lf 3244331))) (node (node (node (lf 109961364447366) (lf 3260781) (lf 109961364447366) (lf 109961364447366)) (node (lf 11879702701) (lf 774706007527112728) (lf 11879702701) (lf 11879702701)) (node (lf 8781650092016033906830) (lf 1004407180038225934) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 15906513073) (lf 1062950674377441336) (lf 15906513073) (lf 15906513073))) (node (node (lf 10671562903) (lf 13826023502) (lf 10671562903) (lf 10671562903)) (node (lf 12953526455) (lf 900814494077878302) (lf 12953526455) (lf 12953526455)) (node (lf 6510288921) (lf 1071979318806954034) (lf 6510288921) (lf 6510288921)) (lf 136905775554793)) (node (node (lf 1466531) (lf 900827140743299136) (lf 1466531) (lf 1466531)) (node (lf 4362592317) (lf 1116998268757737512) (lf 4362592317) (lf 4362592317)) (node (lf 876645) (lf 7674674271766769500168) (lf 876645) (lf 876645)) (lf 17249050817)) (node (node (lf 11611234469) (lf 12886310976) (lf 11611234469) (lf 11611234469)) (node (lf 44535120437257) (lf 9298167919530025418806) (lf 44535120437257) (lf 44535120437257)) (node (lf 16712016103) (lf 936838887815741476) (lf 16712016103) (lf 16712016103)) (lf 3178813))))) (node (node (node (node (node (lf 90119) (lf 3350935) (lf 90119) (lf 90119)) (node (lf 15906250925) (lf 15033794656) (lf 15906250925) (lf 15906250925)) (node (lf 99135754527527676485877768) (lf 8265060181606887161914) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1117020816129425608) (lf 1153011673150750756) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1269899) (lf 3244399) (lf 1269899) (lf 1269899)) (node (lf 63225878470707) (lf 7822131139562495524888) (lf 63225878470707) (lf 63225878470707)) (node (lf 53331750395977) (lf 1099000914155307022) (lf 53331750395977) (lf 53331750395977)) (node (lf 1153052362330144976) (lf 1044939574134423612) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 10671546503) (lf 15033172035) (lf 10671546503) (lf 10671546503)) (node (lf 136901614297241) (lf 1135001674701570078) (lf 136901614297241) (lf 136901614297241)) (node (lf 14564368585) (lf 1044957721445335096) (lf 14564368585) (lf 14564368585)) (lf 141303956283625)) (node (node (lf 11611185285) (lf 1135014321366990912) (lf 11611185285) (lf 11611185285)) (node (lf 70922862583857) (lf 1117004865827602472) (lf 70922862583857) (lf 70922862583857)) (node (lf 1990885) (lf 882780298319200264) (lf 1990885) (lf 1990885)) (lf 17248821441))) (node (node (node (lf 7158066364012550996100) (lf 3391821) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 61026049810471) (lf 112162400469046) (lf 61026049810471) (lf 61026049810471)) (node (lf 7969930299079227113608) (lf 8265096213702441074752) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9224444023324234301610) (lf 936839987327369254) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 96217938911371) (lf 3506553) (lf 96217938911371) (lf 96217938911371)) (node (lf 16443138197) (lf 927836091439497240) (lf 16443138197) (lf 16443138197)) (node (lf 1745107) (lf 1062972118612672548) (lf 1745107) (lf 1745107)) (node (lf 66528306159701) (lf 1062977062656868412) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 972861642219094152) (lf 1008895936929988632) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 138001528610987) (lf 7084387480700872769566) (lf 138001528610987) (lf 138001528610987)) (node (lf 12765696388744587329562) (lf 140746078969916) (lf 12765696388744587329562) (lf 12765696388744587329562)) (lf 16980599027)) (node (node (lf 1035923583015338118) (lf 1135043458626453624) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1153027620231119024) (lf 1117005968829251662) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7047258181) (lf 9445831918823750402056) (lf 7047258181) (lf 7047258181)) (lf 3293455))) (node (node (node (lf 1105927) (lf 3424599) (lf 1105927) (lf 1105927)) (node (lf 131403519221927) (lf 113262583201856) (lf 131403519221927) (lf 131403519221927)) (node (lf 59928551710789) (lf 9150593980134220103758) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906480301) (lf 1062942977796046890) (lf 15906480301) (lf 15906480301))) (node (node (lf 3422724115) (lf 1335363) (lf 3422724115) (lf 3422724115)) (node (lf 93696104730989123407757334) (lf 9150404799263056248856) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 974937) (lf 1099000915765919782) (lf 974937) (lf 974937)) (node (lf 16980582645) (lf 9445831974898843418734) (lf 16980582645) (lf 16980582645))) (node (node (lf 12550627467) (lf 123156241842216) (lf 12550627467) (lf 12550627467)) (node (lf 4362592287) (lf 9298077834343338311710) (lf 4362592287) (lf 4362592287)) (node (lf 6510321749) (lf 1153051261945249900) (lf 6510321749) (lf 6510321749)) (lf 1153060609606975724)) (node (node (lf 31338833158153) (lf 11544018974) (lf 31338833158153) (lf 31338833158153)) (node (lf 97926681079912863791333380) (lf 7600923345159537033262) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547813) (lf 1152999578522845198) (lf 16443547813) (lf 16443547813)) (lf 3195173))) (node (node (node (lf 40134926082057) (lf 3228003) (lf 40134926082057) (lf 40134926082057)) (node (lf 8781505959783715651726) (lf 116562057658446) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 61028197523471) (lf 1044957718224109576) (lf 61028197523471) (lf 61028197523471)) (node (lf 17248936169) (lf 1153018270220517424) (lf 17248936169) (lf 17248936169))) (node (node (lf 10268876933) (lf 12482797626) (lf 10268876933) (lf 10268876933)) (node (lf 35737953558569) (lf 9298167903037351002136) (lf 35737953558569) (lf 35737953558569)) (node (lf 2023623) (lf 1004410480854859824) (lf 2023623) (lf 2023623)) (lf 16577781943)) (node (node (lf 6510092319) (lf 1008913530592428078) (lf 6510092319) (lf 6510092319)) (node (lf 105015911309471) (lf 954863182198259752) (lf 105015911309471) (lf 105015911309471)) (node (lf 1827023) (lf 765686707470549000) (lf 1827023) (lf 1827023)) (lf 8658034785)) (node (node (lf 129205167038635) (lf 12885426216) (lf 129205167038635) (lf 129205167038635)) (node (lf 13893181639) (lf 9150593962542034059310) (lf 13893181639) (lf 13893181639)) (node (lf 16040911047) (lf 8781397866791225835556) (lf 16040911047) (lf 16040911047)) (lf 3178801)))) (node (node (node (node (lf 1138821) (lf 3178821) (lf 1138821) (lf 1138821)) (node (lf 26941189349415) (lf 102266258800686) (lf 26941189349415) (lf 26941189349415)) (node (lf 128107132035271) (lf 9298167921729048674362) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315742795) (lf 6789194543922755797030) (lf 7315742795) (lf 7315742795))) (node (node (lf 13624270987) (lf 3359091) (lf 13624270987) (lf 13624270987)) (node (lf 12550856883) (lf 837753097467265048) (lf 12550856883) (lf 12550856883)) (node (lf 14027448525) (lf 1004407180440879124) (lf 14027448525) (lf 14027448525)) (node (lf 1153052362061512880) (lf 1153025966801928252) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 1253401) (lf 16644595832) (lf 1253401) (lf 1253401)) (node (lf 136902151184537) (lf 7379481342685233922078) (lf 136902151184537) (lf 136902151184537)) (node (lf 16711950553) (lf 1153044112502423608) (lf 16711950553) (lf 16711950553)) (lf 136905641107641)) (node (node (lf 30239724216359) (lf 1135017070347386952) (lf 30239724216359) (lf 30239724216359)) (node (lf 4362575921) (lf 1117015860944044072) (lf 4362575921) (lf 4362575921)) (node (lf 1990887) (lf 1071931485487333384) (lf 1990887) (lf 1990887)) (lf 3285391))) (node (node (node (lf 4630683653) (lf 3408207) (lf 4630683653) (lf 4630683653)) (node (lf 34637770711055) (lf 136351656640566) (lf 34637770711055) (lf 34637770711055)) (node (lf 8560262142083443753096) (lf 9298276011418640646208) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 13429788191944845590604) (lf 1098969576328626214) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 113810124955783) (lf 3375485) (lf 113810124955783) (lf 113810124955783)) (node (lf 16443023509) (lf 1135001674298916888) (lf 16443023509) (lf 16443023509)) (node (lf 1744981) (lf 1004396186532397094) (lf 1744981) (lf 1744981)) (node (lf 68727329300565) (lf 1071986461069115452) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 972878684850651272) (lf 107213927727134) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1126004372998078618) (lf 8264979101420431556638) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1810587) (lf 1044957721847988286) (lf 1810587) (lf 1810587)) (lf 16846250171)) (node (node (lf 31338833174565) (lf 95667712540696) (lf 31338833174565) (lf 31338833174565)) (node (lf 140750441873584) (lf 1117015864433901664) (lf 140750441873584) (lf 140750441873584)) (node (lf 7315693605) (lf 765690006005432334) (lf 7315693605) (lf 7315693605)) (lf 3375385))) (node (node (node (lf 4765048839) (lf 3391835) (lf 4765048839) (lf 4765048839)) (node (lf 105015105904807) (lf 138551351017536) (lf 105015105904807) (lf 105015105904807)) (node (lf 12249052440094493458500) (lf 9298276029010826690656) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 7449731119) (lf 801737494722134064) (lf 7449731119) (lf 7449731119))) (node (node (lf 46730922074131) (lf 10201096216) (lf 46730922074131) (lf 46730922074131)) (node (lf 135802505339063) (lf 9298023787849274884120) (lf 135802505339063) (lf 135802505339063)) (node (lf 12618104419557378146326) (lf 122606955495466) (lf 12618104419557378146326) (lf 12618104419557378146326)) (lf 16980549845)) (node (node (lf 1302559) (lf 123158389948512) (lf 1302559) (lf 1302559)) (node (lf 4228341791) (lf 9150593953745941037086) (lf 4228341791) (lf 4228341791)) (node (lf 8389369941) (lf 666607515668217864) (lf 8389369941) (lf 8389369941)) (lf 1153060609204256988)) (node (node (lf 57728186064937) (lf 105563719991326) (lf 57728186064937) (lf 57728186064937)) (node (lf 117111478853765) (lf 7822320302841473335342) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449944167) (lf 738671706776043540) (lf 7449944167) (lf 7449944167)) (lf 3326245))) (node (node (node (lf 9740205152083657170948) (lf 3211625) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 35737416622121) (lf 123159530176596) (lf 35737416622121) (lf 35737416622121)) (node (lf 131405666967755) (lf 1153044109281198088) (lf 131405666967755) (lf 131405666967755)) (node (lf 17248936113) (lf 9445831940813982957616) (lf 17248936113) (lf 17248936113))) (node (node (lf 1745045) (lf 12885450816) (lf 1745045) (lf 1745045)) (node (lf 66524279136297) (lf 900806791724859422) (lf 66524279136297) (lf 66524279136297)) (node (lf 1777753) (lf 1071979318672736304) (lf 1777753) (lf 1777753)) (lf 70926621122665)) (node (node (lf 303139) (lf 954870335600754742) (lf 303139) (lf 303139)) (node (lf 864796144299327646) (lf 1008908577555300392) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 12987084341976316444752) (lf 7231916385199915925512) (lf 12987084341976316444752) (lf 12987084341976316444752)) (lf 70926889590849)) (node (node (lf 8633913991695816810658) (lf 14227767336) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 13893165191) (lf 8264979114614571089974) (lf 13893165191) (lf 13893165191)) (node (lf 1908841) (lf 7231916400593078714404) (lf 1908841) (lf 1908841)) (lf 3162419)))) (node (node (node (node (lf 1138823) (lf 3293509) (lf 1138823) (lf 1138823)) (node (lf 34637904994343) (lf 113261375242286) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912455598217) (lf 8265042170506912530496) (lf 114912455598217) (lf 114912455598217)) (node (lf 16846266603) (lf 8560081975002093977638) (lf 16846266603) (lf 16846266603))) (node (node (lf 13758734475) (lf 3309941) (lf 13758734475) (lf 13758734475)) (node (lf 16308986035) (lf 954846689523728408) (lf 16308986035) (lf 16308986035)) (node (lf 123709085556937) (lf 1004400584444756004) (lf 123709085556937) (lf 123709085556937)) (node (lf 111830139851395719213236274) (lf 1071964470836232252) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 3825410069) (lf 107213927677976) (lf 3825410069) (lf 3825410069)) (node (lf 34638710399019) (lf 9297942726354516951070) (lf 34638710399019) (lf 34638710399019)) (node (lf 16711884953) (lf 116012436029500) (lf 16711884953) (lf 16711884953)) (lf 9445854497302812229816)) (node (node (lf 88859811120682653817520134) (lf 1117004870861127756) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 70922862534705) (lf 837765199745728558) (lf 70922862534705) (lf 70922862534705)) (node (lf 1925283) (lf 7674728314962298044424) (lf 1925283) (lf 1925283)) (lf 3350935))) (node (node (node (lf 11074084997) (lf 3375445) (lf 11074084997) (lf 11074084997)) (node (lf 91277957943850287122169870) (lf 112162668904506) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5167996939) (lf 9150593976835685220424) (lf 5167996939) (lf 5167996939)) (node (lf 16980484331) (lf 8781695105466144456742) (lf 16980484331) (lf 16980484331))) (node (node (lf 927828394254614662) (lf 3506557) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 134152365310100) (lf 7527055291976643887128) (lf 134152365310100) (lf 134152365310100)) (node (lf 102762974726248130400632852) (lf 116009617293350) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104933028083) (lf 1153055653616320572) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1302683) (lf 1134996726899245086) (lf 1302683) (lf 1302683)) (node (lf 173727132655674) (lf 7822284265248361283614) (lf 173727132655674) (lf 173727132655674)) (node (lf 1728715) (lf 1153037515835310142) (lf 1728715) (lf 1728715)) (lf 70926889558125)) (node (node (lf 26940786663433) (lf 109961363914776) (lf 26940786663433) (lf 26940786663433)) (node (lf 614467) (lf 7084369475098456277038) (lf 614467) (lf 614467)) (node (lf 15906709733) (lf 9445561706144642564110) (lf 15906709733) (lf 15906709733)) (lf 3490073))) (node (node (node (lf 13355786375) (lf 3375457) (lf 13355786375) (lf 13355786375)) (node (lf 131404458746027) (lf 123158724870216) (lf 131404458746027) (lf 131404458746027)) (node (lf 15906513101) (lf 1004393985495842824) (lf 15906513101) (lf 15906513101)) (node (lf 16040911055) (lf 9445561724836340236336) (lf 16040911055) (lf 16040911055))) (node (node (lf 1243039678253408260) (lf 13087522846) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 135802505322675) (lf 8265060162915189489688) (lf 135802505322675) (lf 135802505322675)) (node (lf 2023641) (lf 1071979318270083114) (lf 2023641) (lf 2023641)) (lf 8121147447)) (node (node (lf 105014031999119) (lf 878307492130979886) (lf 105014031999119) (lf 105014031999119)) (node (lf 4228243487) (lf 837765192095219752) (lf 4228243487) (lf 4228243487)) (node (lf 16980386013) (lf 8560027915313891016712) (lf 16980386013) (lf 16980386013)) (lf 1720445434587955262)) (node (node (lf 10994736881380318601250) (lf 116558836432926) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 8412670170696942895236) (lf 7822338317239982850094) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449927751) (lf 9445561709443177447444) (lf 7449927751) (lf 7449927751)) (lf 3326247))) (node (node (node (lf 900803497552822404) (lf 3178861) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1369129474381430824) (lf 138553498501216) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 8191291231262545068174) (lf 1004399483456716814) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 15906709681) (lf 882806686598266936) (lf 15906709681) (lf 15906709681))) (node (node (lf 3691192343) (lf 13690830915) (lf 3691192343) (lf 3691192343)) (node (lf 66524816023577) (lf 783720903766032414) (lf 66524816023577) (lf 66524816023577)) (node (lf 5973385241) (lf 1004407182454145074) (lf 5973385241) (lf 5973385241)) (lf 113643749955258445950812216)) (node (node (lf 1351843) (lf 900827140340645946) (lf 1351843) (lf 1351843)) (node (lf 1581121) (lf 927847081589604392) (lf 1581121) (lf 1581121)) (node (lf 1153045214564942032) (lf 8781442887394336833544) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 141304224751841)) (node (node (lf 97318390292645) (lf 11678351406) (lf 97318390292645) (lf 97318390292645)) (node (lf 57729796874311) (lf 9298077847537477845046) (lf 57729796874311) (lf 57729796874311)) (node (lf 13282128667113555558440) (lf 828752495416639524) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3424567)))) (node (node (node (node (lf 1204363) (lf 3408201) (lf 1204363) (lf 1204363)) (node (lf 61027123601455) (lf 138550143057966) (lf 61027123601455) (lf 61027123601455)) (node (lf 119311039013001) (lf 9298077853035035983936) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040943819) (lf 8560118003799113007142) (lf 16040943819) (lf 16040943819))) (node (node (lf 112161729888388) (lf 3408249) (lf 112161729888388) (lf 112161729888388)) (node (lf 12416606357) (lf 819749700382408728) (lf 12416606357) (lf 12416606357)) (node (lf 1008921229322191048) (lf 1004407181514620964) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16577880243) (lf 1062963868517138492) (lf 16577880243) (lf 16577880243))) (node (node (lf 101715094462601) (lf 878307490654584856) (lf 101715094462601) (lf 101715094462601)) (node (lf 34638576115755) (lf 7822239229252087496734) (lf 34638576115755) (lf 34638576115755)) (node (lf 680011) (lf 129756532932668) (lf 680011) (lf 680011)) (lf 2056315)) (node (node (lf 127005338427527) (lf 1117015865977405536) (lf 127005338427527) (lf 127005338427527)) (node (lf 141300197744825) (lf 954873083708735560) (lf 141300197744825) (lf 141300197744825)) (node (lf 8929278100447367282850) (lf 9445615746041636225032) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3178761))) (node (node (node (lf 1613957) (lf 3490133) (lf 1613957) (lf 1613957)) (node (lf 97318524510351) (lf 136351925076026) (lf 97318524510351) (lf 97318524510351)) (node (lf 8634004080183119200394) (lf 9150539935839179931724) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906676941) (lf 855777391849996330) (lf 15906676941) (lf 15906676941))) (node (node (lf 7600842271574514024582) (lf 3441023) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 34638441930791) (lf 9150368770466037219352) (lf 34638441930791) (lf 34638441930791)) (node (lf 8117540287063797563540) (lf 1004417077253636134) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16980549875) (lf 9445831951809099235396) (lf 16980549875) (lf 16980549875))) (node (node (lf 10671579283) (lf 107215269134376) (lf 10671579283) (lf 10671579283)) (node (lf 35738356244535) (lf 8265042151815214858270) (lf 35738356244535) (lf 35738356244535)) (node (lf 1663131) (lf 1071984269629177960) (lf 1663131) (lf 1663131)) (lf 114852675792889672658419804)) (node (node (lf 57727112241161) (lf 123155503644696) (lf 57727112241161) (lf 57727112241161)) (node (lf 1613893) (lf 7084387489496965791790) (lf 1613893) (lf 1613893)) (node (lf 16443613413) (lf 1044913185855340558) (lf 16443613413) (lf 16443613413)) (lf 3490079))) (node (node (node (lf 11208417415) (lf 3490145) (lf 11208417415) (lf 11208417415)) (node (lf 131403384938639) (lf 116561923440716) (lf 131403384938639) (lf 131403384938639)) (node (lf 1695823) (lf 1004403881100640264) (lf 1695823) (lf 1695823)) (node (lf 16040960233) (lf 1044931877553012784) (lf 16040960233) (lf 16040960233))) (node (node (lf 14295408787) (lf 11677491246) (lf 14295408787) (lf 14295408787)) (node (lf 9076626847213796245654) (lf 9298086838244058185752) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728663) (lf 116010288382000) (lf 1728663) (lf 1728663)) (lf 16712130803)) (node (node (lf 999903581552427150) (lf 927837191689322542) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 106115691372719) (lf 1008901980485435432) (lf 106115691372719) (lf 106115691372719)) (node (lf 16980353229) (lf 747672308961034248) (lf 16980353229) (lf 16980353229)) (lf 2105473)) (node (node (lf 102816082665643) (lf 1409064) (lf 102816082665643) (lf 102816082665643)) (node (lf 6912811079) (lf 7822347324439237607470) (lf 6912811079) (lf 6912811079)) (node (lf 16040927463) (lf 1153002877057728532) (lf 16040927463) (lf 16040927463)) (lf 3260715))) (node (node (node (lf 109961364447364) (lf 3309933) (lf 109961364447364) (lf 109961364447364)) (node (lf 12953460911) (lf 6420178589958019465240) (lf 12953460911) (lf 12953460911)) (node (lf 1712209) (lf 1004417075643023374) (lf 1712209) (lf 1712209)) (node (lf 17248886993) (lf 1071957873766400056) (lf 17248886993) (lf 17248886993))) (node (node (lf 10268893319) (lf 14228414548) (lf 10268893319) (lf 10268893319)) (node (lf 12416639129) (lf 927836091842150430) (lf 12416639129) (lf 12416639129)) (node (lf 8120901705) (lf 1153044112099770418) (lf 8120901705) (lf 8120901705)) (lf 136905775554745)) (node (node (lf 1351717) (lf 918841539252813888) (lf 1351717) (lf 1351717)) (node (lf 70922862583869) (lf 1135012667535654952) (lf 70922862583869) (lf 70922862583869)) (node (lf 876647) (lf 8560117987306438590472) (lf 876647) (lf 876647)) (lf 141304224555201)) (node (node (lf 130303739125925) (lf 13423181896) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729259970569) (lf 9298276005921082507318) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257865) (lf 1044925280483246116) (lf 15638257865) (lf 15638257865)) (lf 3195197))))) (node (node (node (node (node (lf 155659) (lf 3375425) (lf 155659) (lf 155659)) (node (lf 15906218149) (lf 16644407416) (lf 15906218149) (lf 15906218149)) (node (lf 99135754527527676485861384) (lf 9298086856935755857978) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1925227) (lf 8781695104366632828964) (lf 1925227) (lf 1925227))) (node (node (lf 1400971) (lf 3285391) (lf 1400971) (lf 1400971)) (node (lf 11289668611578869858322) (lf 8264852997332330070040) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 12396644407632502292552) (lf 1153044109683851278) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 1153052362330144944) (lf 1062953972912341052) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 12282224791) (lf 15033983072) (lf 12282224791) (lf 12282224791)) (node (lf 12953526425) (lf 6715398556030482104350) (lf 12953526425) (lf 12953526425)) (node (lf 16711885013) (lf 1062972119954849848) (lf 16711885013) (lf 16711885013)) (lf 141303956283577)) (node (node (lf 15369347237) (lf 918844288233209928) (lf 15369347237) (lf 15369347237)) (node (lf 8657575999) (lf 1135019264605519912) (lf 8657575999) (lf 8657575999)) (node (lf 1876163) (lf 936823494652952584) (lf 1876163) (lf 1876163)) (lf 1157563659344150720))) (node (node (node (lf 2483101701) (lf 3440973) (lf 2483101701) (lf 2483101701)) (node (lf 34637770743823) (lf 113261912113206) (lf 34637770743823) (lf 34637770743823)) (node (lf 8560226109437932765320) (lf 9298113881832055013440) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1941613) (lf 1044926379994873894) (lf 1941613) (lf 1941613))) (node (node (lf 113810124955787) (lf 3539321) (lf 113810124955787) (lf 113810124955787)) (node (lf 12416491669) (lf 954857689203769368) (lf 12416491669) (lf 12416491669)) (node (lf 1728707) (lf 1071979317867429924) (lf 1728707) (lf 1728707)) (node (lf 68727329415253) (lf 1071984262045827132) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 972878684850667668) (lf 1008913529116033048) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 138001260109995) (lf 7379535385880762466334) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827037) (lf 140751649374268) (lf 1827037) (lf 1827037)) (lf 16980599019)) (node (node (lf 1035927981061849222) (lf 86871619387416) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 140750441922744) (lf 1135020367338766414) (lf 140750441922744) (lf 140750441922744)) (node (lf 7047258149) (lf 666610814203101198) (lf 7047258149) (lf 7047258149)) (lf 3227925))) (node (node (node (lf 1006706695) (lf 3473751) (lf 1006706695) (lf 1006706695)) (node (lf 105015240155279) (lf 116561118134336) (lf 105015240155279) (lf 105015240155279)) (node (lf 59928820162629) (lf 9150593983432754987092) (lf 59928820162629) (lf 59928820162629)) (node (lf 9298226494919463764140) (lf 1071950177185005610) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10134659219) (lf 107212584542232) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091763) (lf 8264979098121896673304) (lf 105015777091763) (lf 105015777091763)) (node (lf 680007) (lf 1153044111294464038) (lf 680007) (lf 680007)) (lf 16712114405)) (node (node (lf 1269909) (lf 138551552344104) (lf 1269909) (lf 1269909)) (node (lf 34638576148511) (lf 9298086841542593069086) (lf 34638576148511) (lf 34638576148511)) (node (lf 6510321741) (lf 1153052361456877678) (lf 6510321741) (lf 6510321741)) (lf 1153060609606975708)) (node (node (lf 57728185999397) (lf 95668115193886) (lf 57728185999397) (lf 57728185999397)) (node (lf 97926681115941660810297348) (lf 8265006131814288850990) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15369543845) (lf 8781505941087655018510) (lf 15369543845) (lf 15369543845)) (lf 3227941))) (node (node (node (lf 9740061028098481635332) (lf 3309923) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 8781505959783715618958) (lf 123159127523406) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12322920481182758551622) (lf 1062972116733624328) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16040927441) (lf 7231979457584931782704) (lf 16040927441) (lf 16040927441))) (node (node (lf 14295441557) (lf 13087752250) (lf 14295441557) (lf 14295441557)) (node (lf 35737953558553) (lf 9298275989428408090648) (lf 35737953558553) (lf 35737953558553)) (node (lf 1630359) (lf 1004417077924724784) (lf 1630359) (lf 1630359)) (lf 1117028513516142774)) (node (node (lf 6510092313) (lf 1135014320159031342) (lf 6510092313) (lf 6510092313)) (node (lf 105015911243935) (lf 1008906378532012072) (lf 105015911243935) (lf 105015911243935)) (node (lf 1826975) (lf 6789194527430081380360) (lf 1826975) (lf 1826975)) (lf 8658034753)) (node (node (lf 102816082649227) (lf 13422362664) (lf 102816082649227) (lf 102816082649227)) (node (lf 15503794375) (lf 9298167915131978907694) (lf 15503794375) (lf 15503794375)) (node (lf 16040911015) (lf 765702100633337892) (lf 16040911015) (lf 16040911015)) (lf 3211569)))) (node (node (node (node (lf 1204357) (lf 3195205) (lf 1204357) (lf 1204357)) (node (lf 34637904994347) (lf 105564793733166) (lf 34637904994347) (lf 34637904994347)) (node (lf 114912455614601) (lf 9298276008120105762874) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315742763) (lf 792724797909237798) (lf 7315742763) (lf 7315742763))) (node (node (lf 13624500363) (lf 3178869) (lf 13624500363) (lf 13624500363)) (node (lf 12282388627) (lf 864774695634141208) (lf 12282388627) (lf 12282388627)) (node (lf 123709085573321) (lf 1004393987374891044) (lf 123709085573321) (lf 123709085573321)) (node (lf 1153051262549885104) (lf 936856480001851452) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 13745439023113) (lf 16912769148) (lf 13745439023113) (lf 13745439023113)) (node (lf 1116998273120780440) (lf 7527055295275178770462) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 15101272217) (lf 122608297689148) (lf 15101272217) (lf 15101272217)) (lf 136904835801273)) (node (node (lf 88858040197222780681601030) (lf 927853686511222860) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 70922862567473) (lf 1135030259721961512) (lf 70922862567473) (lf 70922862567473)) (node (lf 1892547) (lf 1098953083654209544) (lf 1892547) (lf 1892547)) (lf 3293443))) (node (node (node (lf 4630814725) (lf 3440975) (lf 4630814725) (lf 4630814725)) (node (lf 61027123585063) (lf 138550679928886) (lf 61027123585063) (lf 61027123585063)) (node (lf 1663051) (lf 8265060189303468556360) (lf 1663051) (lf 1663051)) (node (lf 1639378441399517284) (lf 1153012772662378534) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 113811198697607) (lf 3391869) (lf 113811198697607) (lf 113811198697607)) (node (lf 101167016476820) (lf 6862972505321892069400) (lf 101167016476820) (lf 101167016476820)) (node (lf 64327135043605) (lf 1004399485067329574) (lf 64327135043605) (lf 64327135043605)) (node (lf 13724936103172250681444) (lf 1099008059235991612) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1269787) (lf 878307491057238046) (lf 1269787) (lf 1269787)) (node (lf 1126004372998013082) (lf 9297996769550045495326) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1827019) (lf 1062972120357503038) (lf 1827019) (lf 1827019)) (lf 1135045111048913082)) (node (node (lf 22542605918217) (lf 100065759117336) (lf 22542605918217) (lf 22542605918217)) (node (lf 1597507) (lf 1135030262943416416) (lf 1597507) (lf 1597507)) (node (lf 7852564549) (lf 792711603769704462) (lf 7852564549) (lf 7852564549)) (lf 3408153))) (node (node (node (lf 9597689991) (lf 3440987) (lf 9597689991) (lf 9597689991)) (node (lf 96218744414351) (lf 112163608428616) (lf 96218744414351) (lf 96218744414351)) (node (lf 12249124504285802504260) (lf 122606687248422) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 13503516619794991923246) (lf 828759092486406192) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 46730922074117) (lf 13087473688) (lf 46730922074117) (lf 46730922074117)) (node (lf 101717107859607) (lf 7822320290746845429784) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777875) (lf 1004407181917274154) (lf 1777875) (lf 1777875)) (lf 16443547861)) (node (node (lf 2080563215) (lf 136352529481848) (lf 2080563215) (lf 2080563215)) (node (lf 34638307647519) (lf 9298167906335885885470) (lf 34638307647519) (lf 34638307647519)) (node (lf 8389369933) (lf 6125057697579801018376) (lf 8389369933) (lf 8389369933)) (lf 8658018415)) (node (node (lf 57727649128457) (lf 109961766567966) (lf 57727649128457) (lf 57727649128457)) (node (lf 8412670172896167502018) (lf 8265042160611307880494) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7986815079) (lf 747678906030800916) (lf 7986815079) (lf 7986815079)) (lf 3162407))) (node (node (node (lf 110511187370119) (lf 3228009) (lf 110511187370119) (lf 110511187370119)) (node (lf 1369129474381430824) (lf 136353669906516) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 131405666967695) (lf 1004392886386851854) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040730801) (lf 1044932977064640562) (lf 16040730801) (lf 16040730801))) (node (node (lf 14295408773) (lf 13087801408) (lf 14295408773) (lf 14295408773)) (node (lf 66524279136281) (lf 954849988058611742) (lf 66524279136281) (lf 66524279136281)) (node (lf 6510288981) (lf 1099000916437008432) (lf 6510288981) (lf 6510288981)) (lf 66528306077753)) (node (node (lf 319523) (lf 1008913531129298998) (lf 319523) (lf 319523)) (node (lf 864796144299262110) (lf 1116994970222805032) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 9445746397716005191888) (lf 7674638242969750470664) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 70926889394241)) (node (node (lf 8633859947400709554314) (lf 15033172008) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1646665) (lf 9297996782744185028662) (lf 1646665) (lf 1646665)) (node (lf 66527500509225) (lf 7674638258362913259556) (lf 66527500509225) (lf 66527500509225)) (lf 3195187)))) (node (node (node (node (lf 1204359) (lf 3342661) (lf 1204359) (lf 1204359)) (node (lf 26941189316623) (lf 116559910174766) (lf 26941189316623) (lf 26941189316623)) (node (lf 128107668906181) (lf 9298059838636526469184) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906726091) (lf 8707655927592038826022) (lf 15906726091) (lf 15906726091))) (node (node (lf 1417349) (lf 3342709) (lf 1417349) (lf 1417349)) (node (lf 133603213631667) (lf 1008889885857480728) (lf 133603213631667) (lf 133603213631667)) (node (lf 14027432137) (lf 1004403882979688484) (lf 14027432137) (lf 14027432137)) (node (lf 16577896691) (lf 1098986069003108412) (lf 16577896691) (lf 16577896691))) (node (node (lf 31337759285257) (lf 878297595049787416) (lf 31337759285257) (lf 31337759285257)) (node (lf 34638710399003) (lf 6863008537417445982238) (lf 34638710399003) (lf 34638710399003)) (node (lf 761939) (lf 122609505796156) (lf 761939) (lf 761939)) (lf 9187586568371679461560)) (node (node (lf 88859811120685952352403462) (lf 1135019269370642508) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8657575985) (lf 1135002775152721966) (lf 8657575985) (lf 8657575985)) (node (lf 1990851) (lf 8560172030501967134728) (lf 1990851) (lf 1990851)) (lf 3482023))) (node (node (node (lf 13221568645) (lf 3391829) (lf 13221568645) (lf 13221568645)) (node (lf 91277957943850287122137102) (lf 113262180548666) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 13893214411) (lf 9298167929425630068808) (lf 13893214411) (lf 13893214411)) (node (lf 15906726093) (lf 792726996932493354) (lf 15906726093) (lf 15906726093))) (node (node (lf 927837190347636870) (lf 3359103) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 134152767963284) (lf 7600842268271616311320) (lf 134152767963284) (lf 134152767963284)) (node (lf 102762974708232082422267924) (lf 122606687060006) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 136905641320661) (lf 9445615775728450175038) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1269907) (lf 1135014319085289502) (lf 1269907) (lf 1269907)) (node (lf 1423205656265465914) (lf 8265006123018195828766) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 2056403) (lf 1153044112905076798) (lf 2056403) (lf 2056403)) (lf 70926889558077)) (node (node (lf 57727649128487) (lf 112160387203096) (lf 57727649128487) (lf 57727649128487)) (node (lf 1614019) (lf 7822239238048180518958) (lf 1614019) (lf 1614019)) (node (lf 16443580645) (lf 855761998687207438) (lf 16443580645) (lf 16443580645)) (lf 3522841))) (node (node (node (lf 10134610055) (lf 3408225) (lf 10134610055) (lf 10134610055)) (node (lf 131403384971407) (lf 136352864600136) (lf 131403384971407) (lf 131403384971407)) (node (lf 15906480325) (lf 1004396184519131144) (lf 15906480325) (lf 15906480325)) (node (lf 16040911023) (lf 855780690384879664) (lf 16040911023) (lf 16040911023))) (node (node (lf 10268876947) (lf 1597480) (lf 10268876947) (lf 10268876947)) (node (lf 7010591510958326464662) (lf 9150503878454858579992) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777815) (lf 1153044111562899498) (lf 1777815) (lf 1777815)) (lf 974963)) (node (node (lf 999886538786652302) (lf 900815593925050414) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 106115691405495) (lf 864786790262095912) (lf 106115691405495) (lf 106115691405495)) (node (lf 1843421) (lf 8781388844198808289288) (lf 1843421) (lf 1843421)) (lf 1720445434587889726)) (node (node (lf 10994736874783047434250) (lf 123155906297886) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8412670172895966150788) (lf 8265060175009817395246) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449927719) (lf 855765297222090772) (lf 7449927719) (lf 7449927719)) (lf 3162411))) (node (node (node (lf 109960357789828) (lf 3195245) (lf 109960357789828) (lf 109960357789828)) (node (lf 167130062790696) (lf 138555109113976) (lf 167130062790696) (lf 167130062790696)) (node (lf 8781650092566125297806) (lf 1004403881503293454) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17248919761) (lf 936849882932019256) (lf 17248919761) (lf 17248919761))) (node (node (lf 3691241495) (lf 13691805772) (lf 3691241495) (lf 3691241495)) (node (lf 66524279021593) (lf 819749700785061918) (lf 66524279021593) (lf 66524279021593)) (node (lf 6510288969) (lf 1044957721042681906) (lf 6510288969) (lf 6510288969)) (lf 113643491687329514818043960)) (node (node (lf 1368227) (lf 1008908582051905594) (lf 1368227) (lf 1368227)) (node (lf 35738356260921) (lf 954868679756480552) (lf 35738356260921) (lf 35738356260921)) (node (lf 1153045214564909264) (lf 801715504489578504) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 141304224751809)) (node (node (lf 11879686315) (lf 12215222326) (lf 11879686315) (lf 11879686315)) (node (lf 57729259986953) (lf 8265096208204882935862) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282196222757367775272) (lf 855774093315112996) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3522871)))) (node (node (node (node (lf 1335435) (lf 3424585) (lf 1335435) (lf 1335435)) (node (lf 61026184060943) (lf 102266795671606) (lf 61026184060943) (lf 61026184060943)) (node (lf 128107132035209) (lf 8265069192104676802624) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040943787) (lf 9445561719338782097446) (lf 16040943787) (lf 16040943787))) (node (node (lf 1171471) (lf 3424633) (lf 1171471) (lf 1171471)) (node (lf 16443187379) (lf 837764098891923480) (lf 16443187379) (lf 16443187379)) (node (lf 696403) (lf 1004410480049553444) (lf 696403) (lf 696403)) (node (lf 16846315699) (lf 1071971067906097212) (lf 16846315699) (lf 16846315699))) (node (node (lf 101715094446217) (lf 900827138058944536) (lf 101715094446217) (lf 101715094446217)) (node (lf 32439015923739) (lf 8264961087021922041886) (lf 32439015923739) (lf 32439015923739)) (node (lf 1007699) (lf 129757338239036) (lf 1007699) (lf 1007699)) (lf 1024123)) (node (node (lf 127005875298439) (lf 1135030259721961507) (lf 127005875298439) (lf 127005875298439)) (node (lf 141300197744817) (lf 1117002670294368328) (lf 141300197744817) (lf 141300197744817)) (node (lf 1876069) (lf 9445669789237164769288) (lf 1876069) (lf 1876069)) (lf 3227913))) (node (node (node (lf 11074183301) (lf 3539285) (lf 11074183301) (lf 11074183301)) (node (lf 131403519221931) (lf 138550948364346) (lf 131403519221931) (lf 131403519221931)) (node (lf 1679437) (lf 9150593979034708475980) (lf 1679437) (lf 1679437)) (node (lf 15906676909) (lf 882798990016872490) (lf 15906676909) (lf 15906676909))) (node (node (lf 1204243) (lf 3473791) (lf 1204243) (lf 1204243)) (node (lf 30239992635415) (lf 9297942723055982067736) (lf 30239992635415) (lf 30239992635415)) (node (lf 9003002018649834406036) (lf 1044957720237375526) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16443662549) (lf 9445831958406169002064) (lf 16443662549) (lf 16443662549))) (node (node (lf 10671579275) (lf 109964249595944) (lf 10671579275) (lf 10671579275)) (node (lf 4362592315) (lf 9150485867354883948574) (lf 4362592315) (lf 4362592315)) (node (lf 2056347) (lf 1099005867393450088) (lf 2056347) (lf 2056347)) (lf 114852675792889672658288700)) (node (node (lf 31339370061861) (lf 136349643374616) (lf 31339370061861) (lf 31339370061861)) (node (lf 46734412161093) (lf 8264979110216524578862) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676933) (lf 1062927584633257998) (lf 15906676933) (lf 15906676933)) (lf 3277089))) (node (node (node (lf 13356032135) (lf 3514795) (lf 13356032135) (lf 13356032135)) (node (lf 131404458745999) (lf 123158993305676) (lf 131404458745999) (lf 131404458745999)) (node (lf 44535523106831) (lf 122604673794056) (lf 44535523106831) (lf 44535523106831)) (node (lf 17248936173) (lf 1062946276330930224) (lf 17248936173) (lf 17248936173))) (node (node (lf 10268876933) (lf 13087653934) (lf 10268876933) (lf 10268876933)) (node (lf 9076653869361651826838) (lf 8265096191712208519192) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827015) (lf 122607358148656) (lf 1827015) (lf 1827015)) (lf 16712130791)) (node (node (lf 8191210140077751713934) (lf 954858789453594670) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115691372703) (lf 1135002771930857512) (lf 106115691372703) (lf 106115691372703)) (node (lf 1810637) (lf 7231871349203642138632) (lf 1810637) (lf 1810637)) (lf 8658067577)) (node (node (lf 96218878664843) (lf 11677319208) (lf 96218878664843) (lf 96218878664843)) (node (lf 4899528711) (lf 9150512897748741242926) (lf 4899528711) (lf 4899528711)) (node (lf 16577798375) (lf 6494001601647080685604) (lf 16577798375) (lf 16577798375)) (lf 3309867))) (node (node (node (lf 1138699) (lf 3342701) (lf 1138699) (lf 1138699)) (node (lf 12953460909) (lf 6862900447727854010392) (lf 12953460909) (lf 12953460909)) (node (lf 44535523156041) (lf 1044957718626762766) (lf 44535523156041) (lf 44535523156041)) (node (lf 17248886961) (lf 1153022668267028536) (lf 17248886961) (lf 17248886961))) (node (node (lf 12282175639) (lf 14228676692) (lf 12282175639) (lf 12282175639)) (node (lf 16711622839) (lf 954857689606422558) (lf 16711622839) (lf 16711622839)) (node (lf 5973286937) (lf 122607895019576) (lf 5973286937) (lf 5973286937)) (lf 141303956300009)) (node (node (lf 1315106069458231330) (lf 954870336271843392) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 35738356228145) (lf 1008916274136809512) (lf 35738356228145) (lf 35738356228145)) (node (lf 106994141370981130044981282) (lf 9002839845076273135624) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 17249018081)) (node (node (lf 15906218155) (lf 13691617356) (lf 15906218155) (lf 15906218155)) (node (lf 57729796874249) (lf 8265006138411358617658) (lf 57729796874249) (lf 57729796874249)) (node (lf 16712016101) (lf 1062939679261163556) (lf 16712016101) (lf 16712016101)) (lf 3244349))))))
set_option maxRecDepth 524288 in
private def p30245 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb5e16b84e905b1409e07180ff204b142409350238a5614b41965021893e1aa425a501f8d9a12fa80ec3ed00ed3e2e2b38f8aa037143c80cc0ff05fa3f8280bc46f017140562fc889ca0271b4c7bd4f17894a3c5a808c49f077e12c2807c71f1f394036018809c8fe722e43f94fb98aae04d42b380fb0a1e3b2477f8573073a3ee40a54f9f8ab63e7a805c56102763f34804c2ab0295401e070900582763d4a801c6f505861a8c14180e1060e0aca800c0db00493ffe09a8fa09ffb3eac44d4ffb87b6210645c884109993c562528f149ff3142425f480b8ac6126c285856e9013202c4044ff78196052a7fac0e11ea53fce45f8831911620c27f8c28301ea0b0a7f7c30702453fb63be8feb8aaa15ca0f4cef703d13fa61ab83a29fcf04d47db4fe5895215020f4c363065a0cbc14b81e89fc702940124fe181c2049a3a1c5fb0e861c943a34f978ac614347cb4fdf8dc21c523a1c5ff0b3a18d439387429fb3159c7ec4fdd809e01da7edc4e109d23f661ad8ed09ec312947b04fd78a7e1d1a7eac2c30feb22843fa47b191421ec27e9c6df0dba16727e8c0dd00493f3e2b08fcd8e521d1a448c89911213f2e1158e609f93129425f44bb894a12ea42ec85f10b901f607184be80f701ec005807c9f8f15543a34fc58d721b1c2ce4fc3851a0ca27e0c72106661cfa7dfc5610e913ef6146832c9f7714540934fb98256020c0278f989f6f159c1af810702b13ed628a8f809f67155c0a547f790161fda7c3c5110c061c6241bcf87106d3ec607c80fd00491e0e2b1850d0f053ebe30c81ee9f5b21547d5c8b9116d3ea614682da9f4f157432087489f4b0a3417f82da9f471b6c1a087549f4303840a54f9f81c6052a7cec6db06a61d520f4c1e90b393e6e36d83411ef53e6606f80d700493dfe2b18f7e9f2f155c2b94f9587ca10aa7c9c8b1115d20e641c873f114222ca3c1c5570f0615ca203c4071f2320dc40ec8b110393e3e28a830d1f053e3645088389f170d940838ed09ef71c7c3b18f7b0eaa3e264578f87916222ea7c2c83711621eba7bfc50d1efd3e0e07d81269f0303fc09346b58d6a1b042ce47bd90be1ef27bfc5550eea15ca7bec85d10be22927bdc7631ef31c7c39f4f7781f63b426bdc5631af53dd628387149ee704fc0ac4181805e06027b8c5050ab612f23e7c0690f9e22a43ce4f6f8bd617a4275479582ee17ac3ca45958b2a162c02981a49edb00e40124f6b8c32021c0ff81f09e673ccc3e24f698bc63da211dc08704753d06005809c8f8f3d043e34f6980b206a237fc4e902510b562ef869d05aa1bfc3734f678c2208ac04081d69ecb090c2f18f349003221c4004f638102088c0eb4f618aa212fa7adc08b1eb53d7e2b087469ebb3c6c3e1481590a620527adc23d03dd3d663e987c2830705b40c14f5788a211642a04f559e36075a7a9c56102953d462ef859c9e9f07dc0f84f4d87d200927a5c3b1095e0f1a7a4c16d0102074c3ed88990f8e060a77ac6090c5d225e28284ea8f2b017c0d3404180823bd238dc795112d1c4e38984d50e353d1e3f4886f913221ba0a2c145028600927a2c7db0f162a2a7a1c21d04dd1e9e3d38f4191321ffa44ac15501651fb631085408faf226443c43d7876e115c1eb47b7876216bc25783c88f3722a43f647918f361eda069c6b301a61e4444a47458e8a14ac3a647898fae1e243fd83349e7f016c2754f3d876e0f5a79dc8131127221c449478d90f61e3440083389e7318bc1378f379e6621da79ac05903493cce45587e69e6306840d180150b1607ca43fc79510fd1f4e45487ce8f171e2c3e948698afe1e5443447bf8fd6221c3df4f2f8c1e075230bc6150c2e1502796c26f1e571f3c45487e49e531f9413847d991561f6278cc17504723c9c0c485810b063c62793c00b001a06942c581ee9e4b03141434f2382ea062278ec5c5040205d478e47ab876e010c2e383d28f231e443d54f2184023c7e0ba85bb1e3b00ec0c44f1b91521f5a3f7c8ab0fdd3c660d2801503dd3c5e2828f158ab612fa789c899102108ee11d81ea9e2305d402185c703113c3e43c8f0d91321f1a785c5ad0056060a432c78b10ca15fa784c6311b3f1f5c45488749af715442818570951705c4025822303251ee645c87b8817713343dd88a1108902e605c80150175228e17982e905ea2a2a1c5cd871b3e0e2c6bd48218092174c0c947b58caa16723ccc08b0c3207ca3cbc5e70c26196a265c8a3114a1e5c3cc88210f6a1014265811a9e0f228c782c88b104135560db81ab1aa93c0e2b1850d0efe15ca780c563091610dc23a4eff826a055a671cce519c613aa77ec62103dd3bee1b88c9c9df30cc477bc72d0e561672216c13f0049109e21684d3084d3bd61db84b90b860f5a779c61d0c361502778c13702720092777c51302553bb642b85f9916220da2fbc5f90af217da775c43108993ba621d847a9dcf15941f28437091211d2772c7291dc707741974ee18e521d2a76fc43708b53b766ac8d67037635c276dc61f03e53b661828515025520ce3de885f118104b60f581ef027618843118540824704b426b81228657203c455883286530cac29f83289daf183c3174ed58b9a18443274ed384ba06a2768c14102b13b3e28082ef0de93b365258a731d9705944ec4ec9826a0562042c08501121502763c16d0301) (ReplayFast.packedGroup 6 0x212870c1150de9437e07684bca1bb00f41e950dba0d61cf286cc0ad1dfd435e041809ca1ab027c857c491215d434e0838efea1a300dc03a50cf813e057a866c04f00e9432e45e80f51085113e313844ea19314ec22d803d07a9431e37182910d4143162908752810b021404e50c3899a3c1420250c18b3a42fe21c865108e542f623990bb8ca2167285cc72d1eb542de38f86d30ea542d67ce8ffd1d9d42562c686d09f233e44258410382064252859c031013a005403a50b18e461b4c3b2875488e33bcc238843ca08b0bbc82250af87ca11d2856d031215741643a350a987b611a2454c50d0efe15da084c1091151429e286877f0add1dd628687750add3bb677684b0a14b3fcc23350a3905220ea424c8491181428607686d0a13f0404012509d8da6426e38f8754a133135c77f5097908622f43ad5095851e0322849c5c307a5132e26586f8a12310dc239508f8aae15c2846c6d509ea127c354854d1d9e226c44e88410bf20fcc258508b9d8e3ccc13b508987b610c423450338a8a1dac354856d1dda12d27b1c10101913d3e26087ab056d1e3e3c7884c9e931c8c3aa4f3187c62132797c5b907a53c9e3b58f258d523b3a785c43108cd3bee14682d69deb0f942114ed3806600dc25e4d5580aa13aa45cc52b097522c62de85bf0e22139421148ab8c4e1cf2454c1030049228622584671056208a3dac6130f691d0e3b98742913f08447a444cb89fe132a096c1790259226636d9032911b159c77d41818b660602445c1791e6122262d08ef4847707dc11d488782f23d3a440c16f1ec521de0da8d5482e705cc7924821837a2082439c1711e5d219e0bc8f2690c705b4785418f82de063a42fc1771da50a260b98288851705cc145428782e60a1a0c9c16f0325065e0b78196832305bc0c841d782e2075a0e9c17103a507660b881d883ab05c40ea41db82e2076a1e2c3b107890f1e1d883c687930ec41e444b7893e12da0bfc16d02fd12d624f84b48963127c258484990be212240cc85f10311e7e44c879e8ff322643fc484b9156212a407c8ab101d1ff645587fc8f8b22ac3e24861915621da414c88b1051210e450884290a7228444f484591622112412c8b110491a5645c8694908f22e44234805900a2222428c80510e5205e402881687c7214c1f147c190a61f023d2c8530f491e8642987a08f53221c3d4457f915215fa427c8a911011a5644686948aff21842bf484d90ce15fa425c8630afd1496427852490932144292484790961492422c84d0a49133642384cc908721142664819909213323c9c84309990f8e40c83e280131e4c0044f558c1e05c439c8ed71eaa21d20cac16f0329421e09a908581f60562767c6d51d9d412628a90489ee7159c7b94fb5860a3ed27b8c4a51ee13fb62b18fec8f6f00b43db4f6982ee3da27b3c1711ecd3d6e0bc8f5a9e6b05dc79a4eff8ace3bfa3ccc1790f313bf60bc8efc9dd315947744edb82f23b6a1e7c3b7079d0f561db83d48d4312a435040c9895603220d3c177034d06a60bb81a883d705e40f545758ac615d22b8c5630ae115be2b1856e834b05dc0d241a382ee068a0d0c1770341130625284c0897b129425e443d877610f21e8c3b707a10f4e1db83d288eb159423a45778ac615da0f9c17903e507b60bc81ec83e305e40f841ef82f207ba23bc56508ed11ce2b2847288f3159423c447b8aca11ea14cc17b05313b6607f8ed882bb159c0ae41578ace055a0acc56702b112562858494a0570d948154f6b82f23daa7b2c1771ec93c660fa8f18a107155c40550818eba3e5a83fc5570ac6142c24d8570a0fb041c1b4815f8ace057a3a1c5610d8a1d0c3894ec98ace3b2225fc5070ab6129407684bea0f70f9c27544bf8d9212fa83cc5110ee6180c388507782820d9c0adc56702b541d63b985610d8a40c43a3874d20b141ce7fe86f4a0e300c403950618a921c7c3699060a03f156c25280ed203d1d3631d86cb0e9941be2748126a0db1d7438f873f0c061a8c38b4811882213aa24ac56309291f5e3eb8810a0d720f445a481d87b63bac201881d104941a60c68e2e892b154c24a8570a0c313e43b59060a0cf0bb436a86f4a0cb0b6439f50638aa6122c22d5061915e1cfa82fc2fd204d41760658126a0b717bc37c50598e4e1c942ce50578a5a415629f874a903f228440f50538c76413a817c6c5205d40d62aa9034a0a301944fe504f8c6a16722b9c5630aaa1de42b9504d8df2226c45bc8b9116e1d527f5c5631fd51fc644c87f0a0971c8c1a486db0ea9412637083050e31411e17690458daa1be203ec50900f9410e415881a8967127c2594d638ace15546b150418ac615ca81fc3db080940be185902ea07b05d4158502f8ee640ba01fc2b1007e0aca3c7c00910a61e3a03ec6cd00f906262da859c807f00fc0c4503b89ce04923d9cf050f6520f642f883ca073158c6b1c50f0ae5355e6d08d570362358a415c8b9105540de3948fbc9f5f05e47d750358ef2202a819c351205940c636f85fb0e2140be3a2902f0e293dde2b38f769da3159c768407d894a156403e4edd9c2a074476e502f8c7618d47e9502d831a0b1280ac8bf0fc7222c3f148af8dea0b6616c88ae9fa3405437a4f6d81b63db2077c0ef1fa140ae2b381070282057a814c27d07493fe6252855b01da3fe216cc8b11139)) (q (ReplayFast.packedGroup 6 0x3ca291bc38f0ce232aa917cc9b192215942b380b918de48bc115921f06de283418a8c9ca46b175c0c95233810247aa918d21f06dd48be29985310ace22341b8832f0def159c37b47fd8ffa1f9a40bc04b102d48b610f89dea457159430f85e70cb548a62b2861f0bba196a913c08b1db5489617f8786a43f14cc298921ea447138426892218e321c542fd8fc4a43f0a34198521d85460b6a90dc0690f3e1fa290cc1930bea485e42887d4a42b013c05a4fe1860e3f82909c1fb04023322908d20b0ac6159c070920f938648364f781631351482e29985270295482629985310ac6159c293814b01c20a8419891c499f333e4903c31923894816156814aa407179c79a51ff8aca159c8ff5201841615942b3820f0436335464191ff8116016405e51fba3f6341466d81c3192d47f628a8718a3f747ec67481c7192547ee0df81cd194547e66708cc9045233b28fbc34b06aa2be225cc2b109720aba8fac0271d8d47ce02f805908e947c630c81f91eb547be7878630a3db10543d551eb8c22084c138915b03ad479e02591e6a3d3095c0f751e78ba6205e10b82711e56064a2bcc5790afa18c23d1c069102e1e8a8f2c64d0ead478e1ed848308d1478628385590d8612ea8efc65507d611ca84ec75f2139477620c85b9006e0f528edc5b50b7a1c428ecc4f7090615b2261c8bf118220c442e8467098615b28ebc08703e5475601b85b908320f4a8e9c23f03dd377e07184bc9ab316fc2e187449a9f35640e181b7039e353a6accddf039206c46ac4ddf9bbe35428e8c61f226d473e0d881b71bd147360c689dca397170479151c9836206dc6f551c79c42089c6d551c59476470e4d8816313953df67be86f89bbf06f46ef485f8bce217a8e0c5510a0641028dfc5df0dcd42e60a0832d065242e40ad4f498da63d228dec5470ad946ee2a384850ad946e605680a7004946de24e91b58d1e11bc34351b38ab612ea8d5c55b0f593f8e0ae853d09ce11ea075d19d23563b2409a815b01d604147f151b18a5614b419751af8ebe1c7c37a8ffd0ea510ee21d8024a35b1414215510b8072442a852c64d07b610c4852875a899b11a441884cc885b46740ae815b020a10b28d5c55b1d92467409a84d7020a056c25e8083007a00928d4c083016d469e42887cca34b04d42af814aa3470d6c1d451a18e4622da8b1c56122c61d1a8cfc14102b545fe369917ea33b04f40808158a3371b6c1615199a23a0f127b1c13d1ec5465e0808fd8a32b15848c9c135029546462fa80690f4221c28c7c6430e91462e0ee8328964303d459051659fb2427e082909ea22713cc27e8acea187444c37c50978aa64592782c3db21852ece78284cc914f02c40ad483f826e10f42a047ad8276052a3c8c75f0eca303237bc6f70f220d541a58b168f232c1c1a68bb28def0d441a48353161112de27c918a87e3127c1f88835107e17e44208791113a046c1fb86f687e70f6c84b43f1893e12dc1f9811b0f5a1e4442088a707e10fce1f983fd1082226c37b518d8eb23eb67d6856ca31713cc2808adea313152c25a440d883610342755185a30a11d28c3c54509692b8657084fb188d461612f8472a28716dc8a1517f8eca45fa3e3c17103011efe0bf87c7067105ae0b587bf04ed44ae895811aa3071904321809c916f22dc2b651818ace0dca8bfc54521c935262a590e49a8b351439d8d48a2fb0efc259506ba0d63de261ec54d0a9e30f28bdc71f20e61d528bcc6f51efb3df42b65177937e27640b18a72a2eb1d9453a4efd865a3bf419451738e521d248b58330964303cc5905171877e428a8b7c0810422074a8b6c4930ae945ae0ff8faea2d30d6477147f78fee230a8b3c4f30d5215348725165893215d28b1c53f02954586767915f9ffa412a8aec6db1fab3f5445e515b8fb21f9a8acc3e5092210aa7b8c3cd01d63dc2893c6030612449c38984e50d8e10ac897d12f0845455e3658744a2ab21fc31850c9a06a155424c864121923e9a8a9c6411dbd1ed63a387450a761c943da4b9386a60d545c9515186061b8489348b7916e21528a7c5fb0e2545362ae864108b51ed63da8472a2971aa437a51498a22180c2115147801a01d27efc3031fbd002640b8008a28b022c01251438b6a1d128a0c0b108f544fe2bf880ca27b187c12881eea27714a42b751398e460d2c3aa5131a2621d1289bc08703dd44d632c848d08ed44ce0299070a26319d4389512f806e3cf2896c3bb0a8144ae0318426a253171436843f187e21bda893c7811f0d3a3e1df8e8ea24b0664012486590ca0cd2891c4d709aa0d5c7d4512186ae40de09d903685af0b5c1588f190651447e0c1911d902e1f3288dc50f222d44662df83d29e0f3c1c37b413f827e029c0ab51178aae4102851c54b1dd6428c25851158e42211a889c8191149444636d910f908622f2432c8650ffd443607e8076a21700f425e510987ca11ca883c431108d44162b086a30e8d440e01e83d0a2030f6c785415f82be43fe05280ab004943f62b0905490bf016442f5055a0aa3d4a87dc5ef208d43e62af90f79de2052a76fc48d1dbd43d614b86a0a1371b6c84d50f38d463f3a878c5c71e7943be07d8efe90b720c442d50ed807a3cf2875c0e10616048a874c641092e116c29d874aa1cf140c80f4407877e152c20384b2a1cb3f4425a50e38072) (ReplayFast.packedGroup 6 0x32e43cb866d248634ba92ac6090c612c2638b8173161209fc927c56706860d2c1aa8351164a2ef458c4b098e2e05cc2998531161248960fb832e991b2ed45858341160d2ed61a2835317692c26445827f24c9222e2b3833f068a2c2238bc173242214cc29884e109c61c5c197888b191a338437b838f1a1a487695882da991b05cc38b888b0a6614c41978c8d0dee0e3c92783a324c90e3e398856305f60bfc3c3838e991b05cc9088d0f191a32e40d981ab036e340464e8d2d055234cc39b873b1a6e19c46974c8d82e61c5c6678d0f1116484490e8d311ece1f6c3f087f1100a323469987370e7634dc69786710cee34b46958cf588c23b52646d2251a1a3274155829f038607046468cf5254e031418c82b9050d489627084e305520a8c16d8fbca43b343c908856509c2138c94487970bce34bc0d1873b1a660aa490e488b9116086c1088cce911733841138cc88e2f1c5c39885631116495417d9224a4ab4954908488ba422222c92ac1fb1a1948de0e681cf18b93ef66708d010366072c0e68d3a9117222c9054d3ba54e32e2445c71702e648442998531054e0a74155832d11164a1c95d8671255a1bdc67081ab19391c5e0b9809f24224a54686928924e60e3c7de8d3b06121d8c38b4fbda54633c269dc5630ec2334e3af8be48e2f158c3f7438f85f60bf45de838f0e2e33846788cdf06fa49925dec5330a623ef238bc5630ace1c5c557cb0b178e058c5584717866649541c28d28871f159c5de8b0902c22aba0b9c7312422158c2b38cd306e20dbc91882b906220a3438b82ff05961e1c94a8d3b24524ae495d8173195e331c661838f043e1fba0b9c56302e606ac10b8cab255248dc3f7c761178d05ce0258cd919da4a3c11885d70556065c64587d10fde05ca95dcc9b19be06ac65b52b999a64ade0fb92309a774a1c0fc928b255206c46a08d1b0e7234ea38bccd32416159c1b8836f051a138c27082dd246207949088717253d4ad695a81d1038a328a95acc65038e314a957c03300ed1c5e0bc87310a6213842b184d1030e4a541568787218e4aac38b529f83ee3432669ccd3073a0e7c94f8cff2422343490582ad040e342c39d8d06a53f334c1ce839f24224a7c0d992af253232da957d21119a60e7c1ce8d0d255e4ace156920aa55f484494f81cd039606cc669839f073a34340c392af25630a8490552af82ea14c427086a1040e34fc95692ab0b2a319c39d8c6aa55b330439d8cc4a557178c9344d3f9a761cec69f529fa422334c1cf839d1a1a337c90582ad19de1cec1038cea9a1b47ec68692ab19b606b40e292ac9a1b47ec9578c9299a74844669929f1a1a09ac8fd92ab255f325c0d981cb191e4a5c62952ab835606fc0e08cb3252e3172686d29f19a6484468692ab25624abc1028c92a563081466d52afa42206b40e28205255b47ec657929718b14aae908929325564aa69548caaa557348c39884e1035a071494582d3055e4a6c0298033034a01cc2c0858d0bc647f407386d0a5374a6c62f52a580a60692686d2ad040a4aac65592a51a194ab68fd8c9319b617b40d681c5254e32ba955d2a9254a4a4e9498cfea54b071c0d681c525554a7e29985670a4e0bec1b9929f20124a92955d2a725154aa664d873919494a9e0d181a10bc6014c63252a583fe348a951ccab035607046638c6d2543014c0d0529f8a6614c494ec331053a482a669c5330a62159c94a8cd305f60a6c903c33106e5334e9088cd319fe080466f929919fb06cc65b4cd3840e334a67cccf11a1a072c0e681b318da350494b8cc699a74a5429985310ac6138c2b384d11a460a8c1568331024e334c39c8cd7240e33f2669c5630ace33e46695295a42207f40fa92952516348c154929925224a4c0e581cd2536014c0d285e31a761ce46a0529b98ce1ce4636529999be33fc0e581cd18be346c94bc0531a8b178c0d24d239a8a348c69487351a3d4a5694a8cdf1a52347c0d9873519fe0aa46915295a52206cc6a282a92527341c39c8d0c9a8b351439c87371a854a46678873919d54a3e9428cdea51b346c69f87371a814a2e65b8cc70e723302944d289041248a49159286a513159432e8797250f4a1c9448c8f038632fa944c1b70356328a943cc9319d206c4657528599e21cdc67752838a62149c8c74b9197221d843af8b8c97232e443b28b8ea503323c10c8ca6a4ff011c034527d8452089c641527b8a4e134415082a31f9149e67ac9244a4ef0dec1c18cdea49f493c66f837719b549d62b3832106dd49ce939925fa4be0874930525fa4be3382939cc831a62086c676527199c20e3468746af8b621a4c357526f8ace2c5e1a28341067e2c5a936c1dd066149ae299853109c2138c2b3832d05ba0dc2934c1a500361672933c35306922c92932c567177a0d3458551ff849e47fa931c049246949861058233045e31d48ff8caea4bf082c10f821918f647fc65c525d8e2e1e1a92dc05324b3179c0d252578fce09c20cac04903294956687838f1a6d494e1ff85f4a4a333541088c82a42b15942b38083242902f62b28567009e02f2927c37906fe33fa926c5650ace02e2925c61103ad49262e685f4a48f016404180bca48b012c1189234a4871ce469b52318ace48c41b85241890222da91fc38919b52ba65aa834d15d148f6786817ea477046403352398fa6))) (q (q (ReplayFast.packedGroup 6 0x7d40fe8cd919da33ac69092692566481a690c2b90b1e178c0cf802519d202fc44482870fe221e235ccd210e0e3234918888b09c613841be927505ba48ac0bc856706de07940f18311057205cc9088d0d055e0ac464a8ca703f2329435c8d2b0b1e178c0cf92b5194600cc444802510ea02fc3cd82869a57069493480530b6e4ad235cc5630d7a1ae43c38b09195534861be8707191a48c4908817d253d3236445837d0e0e484427084e3177a323416f87dd1a0232740e381c5191734b494b8c6091170df438392110a6614c42b38371191632344458ccd9a0232740d681c7038a34ea646c20119170df4383921119be34340fd927286fb1c1c90885330a62159c1be8cdf19160dc467092730fba0cb414d928919da497c6464c8b8e0e0df40b992110a62158c29382ff199a1e1c321874b19d60aa415592891926322c67685ad10c618243e6887f0c5d333617f870706fa05cc29985310a4e33c45848797a0121d1a1bec173242214c42b3852706fa198c334866d0cde1d243cb837124620bfc16581f51612350466381b119552c262b18b090ece1da46264b098ac630ac3b28c2c8f2f158c3cb8bbd0fba2c223cbc7970ac62c266878d371a560e442b58c2a8f2f493c3c6437d8ace33341be8d310fba493c3cb437d999a0df433f8d3d2422159c1b89231059607d466181b1194d0df66668d47256e3484698837d249e2c22666c5670aca02e42998531199a08040fb8205245e48c419787dd1a1e34dc6978ccf18f616b4040822b1ea9367e2b28bcb0c9a308a666c5670aca02e40b986790cfe07dc299853124620cbc3ee8d2f199e34b463d85a117fb3b5c5e0cd9f1ecd2c961028748911748943eec88b164a0d2c584470784fe1f74383830905f605cc90885330a6233b4944829b177632bc5e0839d257a33825e0d28319e22ff40c68c069777179c0d147dd8e0e0c2417d81732422192413f87dd250633c45fe8c07177606346648bc1195d301e2b18be70eca2fa25fec56317fa1d945fd4bc1834606842f1805319d21a1c62c81fd0392324a5ddc22b044a314465747dd8c920e743bd8ce10f1a49848fc478d8ace2c541a98bba8e0f1c1c13f8cde8e0f49341ba817324221c1c13f8c751a1a336c5e08ced0fba33a40e88c5900a6068418a8cc903fa1e3467547dd84fe2f0467692111a1a493463a870706ea05cc2f181a324260c567b387dd10020cdc18a831919c20b4c66c4bc184fe336c9268c750e0e05cc90885650ace48ac2f38cc90346069490f805318b20744674866525060e941698cd90632301c5e080a1165d1e363c6888898d334240e381c51a7a4a5c634470784fe1c1a639cccd046208946394ccd98e208ac6564707a49a484463a8cdb195e06ec67487070462088c676922919911c1e66d9211195e06ec674870719da31be33283ac8e0f493463a8caf0096336c9088d0d06ea05cc2eb87071ece1c5e0fd8cc88e0f1f6c3ee878b1002065c19b82b9057a0c448c08ce082e71c5c0b9438f811602f20b9c70702e6484463c8cdf19fa47fc9328d0f199a31bc1c74cfd99be4a6467e8cfea3ff1c1c66f817318f2484417d8ccd252a4aec67cc0590341333690885330a62343c37b832d065e078c14d91ff017a3212637c215041e32dc8ff8ccc8e2f1c1c0b992110a6614c438b8c51248e33e463881b3035631dc63782fb05364a5463d92bd865a1bda67cd247242205cc383871718a214cc2988cf9250e485491b82fb05364a5419686f725794a5614d82fb0a6614c42b3839d06e64a5419852078a6213842b390c70d420a541b94cf9a42a491c90881730e0e1c5c6288c85258633e43389207258a4ab439d81b518cd481e9088c850e0e138427182a305ba07ec2998531066246041d14cf9a42205cc3838c510a6614c427084e30ace4a5467c83a50e6e4b1415182dd240d4b1668581b319894b0e90881730e0e1c5c6289247190a4b06153920aa48f48440b987070e2e314463a8caf248e4b0462c81af0372324c66d82a9251e33bc338873b19d54b063838173242a31d2923ccaf19d206f490a8c5898a315942b38c51248e31d2628d27d258231fc2f181a3034a0bec0298c7703963142960c1cd039e31dc62892bf85f64a8293ec5650ace491a91bd27d246e319295ecc61039e34b295cc379042a2c2293ec1cf03963412939cce10a6614c4664832f062a2c96592888b8686222a592c56716120d5459252658e0e1cc490884e10ac6138c2b3837106de48c493a81e323fe02f416e82ff0f0e4a54921cc85195e31640d78c92990b32140d581b518a5321662a81c1191d1c5e38381730aca159c05c8c750e2e0dc49189275071a48440b987070ace159405c8c75141e159c2b280b90e6213842b184e304da2924522864d0ec2320c643922b0f0e0bfc16e471798ea31ec1bc871716120854939922b18e12c262b392650f2f2ef4646471798f614cc2988c73065e083c932470782e61cc4908856509c2158c271856704fe02e463c871719021cec39c8c85190e1e1c33f870718fe31dc0e881c7037631446378c7100a607d415181a124620b6a38bc5670aca02e463c827f0a6614c40fc8663246231cc63d832f24fa0dec93241738e2e09fc3cb81731612343c38b85330a6207dc1978a0d0666283a3cbc1731612343c38b856503ee333c11582231a62) (ReplayFast.packedGroup 6 0xb4c18a80bd043a0dd429783a3075a067c66d8cef19d61cec2d487dd195e06e40dd8c5919d2477433e8ce508b6339c2238bf505da310a3eec24d04b2096c6648c7517fa33b20cfc20b0fba067c49787fd113e1cec12681a71a1622340e58c6a925f096c3328c88833f341c0e581b318ce067c66047dd84161f743fec2730ffa0ce244fd2c5255a1cec0d98d068e0f01640fd82648d73195c35c870708ca1f763ee873b1a0e07340d98d3f0bc633023eecd0b258a07342f18d3e88cb159c2328bef06a62cba383cd0118e206cc2f18cb888cb159c23246b98ace33846778ceb19da1cec2d486090c5e21ec400833708cb0d341a48b22862b337c67f81cd039606cc68d8c5f042a32da169c0bd043a0a3e1ae83a2851334cc39d8d2e850f194c312421d817a48441478c4f050e2ac410e8ce105122c2c959856706da337c2b191fb06f209341698cc9041233643388643063233c43c88c008513313c2b3828f043a33841b68cdf050e2ac405e92110ac6227c8fd8379049a096412d82d3199231d46768cd905620c6418a870517fe1d84678421d850e313c1479211043a0a2444f870685130a24908828f189e0a1c10e8ab1017a158c3ee91fb06f2093412c82d304120abc15886730c8a19c432180410d7211946558ca116121d7c2b58c288fbb48441478c4f050e087455880bd0ac624bc0cc920b055a1f743c382ad02ea036c55782071a462612144d211051e313c143821d09c2138c16d92b1051108762b3836d043a31c244fc28715621384271892f113e4872497c2872422322c905489f830e05d405e85310ac6159c0cd824d04b60b4c95982b3218e227c4c0892f02c6038448e489f8a6214bc2ce86390c491c1e1438ab1189e0a3c05e921123f60de410e81770512093412c82d304120ac42de87050d921c1c157803907ae119435c470799363254648831912e618e49114465837e16cc0178cff199631dc6798319113d0a2668081bf19390a1e627828f2422159c646920b054e0aac14482ff06da0a1c64e42898ac61f743c3846505122c243af876118510a262b38d3719560db4165828888cb158c3c384650e0d3236627828f0ace33841b682ff0fe22c2e3ee8b0a99171384271837905420b7210ec56706da338468081b303960872644cc89196606dc6824c898366073465f4c719a0207346964c4f817a14cc29881dd06624ac462785310a6602f40ee8331052a05ec90f921123f608241bc85b50bc6069c00d8c518c721672627c5310a6602f40ee929c833b163c0ce8024980f324c62c81c919d12fae0298072978b178c0d34b3189be13442f18673084a1812585c5630f0e33c49478b0895632ac41c6923e9563337c1c98cfe911b014c02782628e0f0e3469444658ec62c22147c0bd0a6614c419d8ee324ee119419d80bd09c2138c383888d05be0b6c0bb8199051e2abe90580e901220092446c0bd09c2138c905829d01d2036c04882e102ee44923f8c5330a4e40223eec5310a4e1e36321874a8e0f159c4b9834d125d1bde59a83bf16611ae626f84e109c6134464f8ce3037e340a232c56724de499c937856716320e3e1a68bea86fb3d9c7ae818286f30de466d8c93035a32ba1bcc379191e06fc6594379836606ac64b42898356331a143c1c303560704696821d9972318410ac5e3033f014c0d341738c1e075a05ec0bd258205cc0cf837d04d648441438fbd043a085410782891966330c65681cd245232fa144c21d17764802143c19f23020c4405e81fb241107960fd8330833f48441be826b033e0bec0f28c5124fa02f41d68173043e08440fd9251199619940e68cd082e702f40b985330a4e48142988527040e1d2c50e41e5833e0bec05e84e309c24ac416e41e38ac645d453b419fa4220df40cf826b03c60e3467e41e3833e0de405e837d04d614cc298829b05960cb43ee9270833f0e3c1bc82b9017a061c0c2817506fa09ac0b992110ace33f4232836f246249d418881e303ca48ac19b87ff0fe20a1c0cf92690d22481c14486bd1b3e33ea143c1a50b1e178c01280bf050e33cc0e68cf688cb13842718bbd05b61f741488d01039a072c6968c610b2a4aaa1c7d2c101790de605e92c109c2138c16f82dd24ea48c205ec37d04d6484468692890d724aec1bc82fb05fa02f40d59281071a158c2b38aae817b48441be826b1a1a0de417e82ff05f61ae494385ed190a4aec17192890aca158c2b38c4f19860e3c37b836f2462078c05e8c71071a2f1c5858ab1178a2f2427c86d30eca03cc23290c28def2ef43ee8cb886f348441be826b0d724aec68681730ace1e340d5870706e232e41bc86f68e0f0df490886b9190a1e340d5826b2512330c1c792bb1a1a05cc1ba83090e0e1bda1c7c21f042631c41c78cac8def14cc2988cb90dee0c441968337053e0a743ff8cc519123c342d8802b03051e36908837d0d7209ac95d92891a1a05cc29985310a4e4a04647888d06121c1c64e86f70f1a0cb4197829f03fe1d2a446c56706e24ae4446470784d634341ce92a32506301a35cc6b9034606842f180530e0e328c445c1cf18a51c1e0e181c1254d1ae61358d0d05f60b2c5de87dd193a070c0e08c8a86fb1c1c1be8c8d24621ae40fb8cda8d731c1c64692311116138c270837d24ea0b7491581790ace0dbc0f281e3062205cc35c8185030e)) (q (ReplayFast.packedGroup 6 0x2e52338c0950ace0d543388bbd23ed19c62b38af506a22bda18cc03f012a14cc2988527010e45ac0f5832d0ce219fc0a5829d054a0c62338c5a90a6614c42b185670a4e1d240a580e1054a348c6158b3b02c62b3201fc0950ce200fc1cf82808ce30254271c619226d00fe01f8f190a4e14c43a48671255205e42d4809509c61344043823b03de20042ca8357059604ac94d9293038a04645474671807e48ac78c81790b520254043823b10020d5c1658d9f16fa31a4653403f82f214cc293823b0642493401f839f24d6227c8048670807f025404381ef0b0605e411d832122d614bc270852709a2224c44f839b007e1c643648f1f055e00e444791dd013a1a0422d488f812a137c271888e913f159c1b882ff24d5224e04a889307360a02449c527010e45ac2988749012a07bc2c8858302f208ec19084d1007e1b448858f231125223e030888e912705e404a85310a4e021c11d916b03de0c843a485830b220abc85082b0911f05e4043803903de164c800488b865e21ee043916a904305ec0bc83308c4b18942ce467982de2082338c5310ac6149c33c8670862b0c54603480183461ff62c581ee8fd70a9c0a547dda34e17ca3c4ccc719e206ac0da81b7195631b419b8d408e3714cc29885270f2d1c5e38b871b194606b465f471b8376071c6474717996634140d88c968b53025429985630ace149c2d4814a8e0f00ec8e546b38b063c8a338c74b0f0d16c62cf85b30b6216b469c8d43007a0f5a31cc08703d516a607085a914f6059c58045a982c20594554446585960ce62f181a285171a4c14543378b760c4a18cc53109c2158c29384d10e964972189c0351e45087695a821d192d0b4e1a2833f1651087662e81c91a0902f63d087ca812b02f413d8094832f065c0f1cc5f0382326a0cbc5630ace078c0e08c9d032e32520f1c5630ace316c63081978626471204ac0950fe20254908821d0a6214cc05e916905f6078c1698197258231646778cdf06ea324c60385b1004e060c3e48801033e0e749478338833f337c0cf8ce10ce24a3c232419785a6078c10e809505f614c429980bd22d2484418c92c1190a082412683370382317c6308c6b032e319a19bcc9b0d66327218cc1e3043a025418482fb242214c4270852709a2081c6428177062a178c2da81a70016006c59886390c8a167479e86a1053a3f2218ac31518ca070465142d383c6087404a92110a62149c3a3874b073a081c3388c0705a60c560e1888a85a7078c90885a9038231920f1c21d012a0c2417d85310a6602f48b4852705a60c5418c81e30ef61d1a0f1c46519c20e740f18cf086330b4c18a8cef19be087404a80bd250a1cec1ce8ceb0cbe1c1a18ac2d3043a025417d9211066e0c5418c8d23040e1c6a18cc21d012a0bec38b80bd073a0c6218ac21d012a1c5c19b82d30a6202f42938315073a1e243a5865d0e0d1e2610e809505f614c429980bd22d211949608c9c862b0b4c29385310e8e087404a830905f64844299814b054e078c18a4717843a025417d85330a4e1c5c0bb8053034e163c0a580db155d1c6e6548c9b0e6e0c5238bc09524224b0494346b98bce069a359c5310a4e07ec0ff8ca90e96065c65245a9843a025417d85310a6602f48b48ca31a3634b410386b8866f0b4c10e809505f602f490885a902fa4a1c02981a70bce070c19b85310a6645a4359839d1a5a1ae4383d21503fe099235cc5310a4e34fc3a584648d670cdc1ba820b251a1ff22d4d211043a025417d817d03860cdc0d582d3061214c42938215198a16a41ce8747062a1cdc0f145a9843a025417d80bd06320ea219bd2bb042a346a18cc2150cca48541334315995606ac0e18cc7042a3502169c7f1012b087404a82878f020eb20f0c5650a5e158c293847d088e116c61d8c41090630c20cfcce119de33ac0cbc73b08c9025610e80bd242202548fd83790bc60614029828f034d06160c281971926071462c4197839606fc629418599b6325c0e08c5c812b081c04a412986760e8a04ad21105a60c5405e821d06ea082c0cb82a3012a33ac66c87170c1e0c643c481d4812b065c15184e30a660ab40649211030a05d405e819f03c20a1c09485e3033a179c91b8689012a47b2094c2ad0546484416983150a6214cc05e821d22d2158c271856709a2069c0298129238a45dc19b8cf30632332a19bc2f705da26ba143c1e1076e067c0cb82a309c614cc15680c9030a05d405e81df049a0944383802483c3484410e8187032e0ab40cf84df09c613441d68127226648dc2f186050cfa10920cfd211043a02f40cf8c8903f648546378262833f067c0d981b518b9067e65981cb18a9065e90882d3062a061c0ba821d06ea02f4105853109c2149c268819f095a49ec25d8fc90d420edc073819703c216a419b8d07036633020f0c5310a4e1d2c18a853322d20dd429786b90b3a078414345a98a6214bc126825b0c4a44cc2ce85e3246d0cde64492c5113e16a419b8cf319661a4c0da86b318ba224c8ea887b087e18ca19bc1b319621a4c35988930fd609ca0cbc4d10a4e12ec1db84e10a621a847e484ad0e96484418a8533017a08748b483750416336c6778ceb19b21cec2d4869308ca1acc670888f0e361f4c4018337063233240f081df049a16740778caf0b96011415d8196833f14c4293874b2422) (ReplayFast.packedGroup 6 0x3dea648c6a909e61b4c1a28c8b213a0e248394c8f8ab604ec646c0ed0295053e21883db0802206c4158841029e11a2642d00500723212645c6d30a961aa47bd4c898a16123c2b84c878a9e0efc2384c858e523b9419781e70139320e1b190369903155c28180ed1f9131fe08383691d9131f628f8c5898f7152c8be40c7820a031c0124c79934e31de0b289bc98eb05dc9344c7382ee4aaa638c1b723cd31be36991ae98db13e48bf4c6b8ef24322046c529011931a62ae90e8880f13c420348b18b6a22c20cec1770339319e1a09266976b0d545da41018202055a570c4b715c11a5628090448947128c34a43e387660f8a62dc76718b519c62a2867087971c7c1e54c658c3e474a630c5012225060617d912282db05b40c0423b82f208ea62fc0fb1fb1138e28184e298bb143c7f647758aaa1dd262dc723067e31663698754887711e423b83ed0875225e252889688e31aa47e884b088cf120c1ed8466811b023423848af8da622bc7bc48a18862228262bc2b7055e1a6c3684c558282159c394855d0a81314e0a08156989f0edc2ad90de934b26943b7876b130526964c28771134930ee3628744907313bc2a686a90ed620e425a4c31860e0e8a603c0e11f69300645d8f930e7920062ad880097ff23dc04d88da97fb0edc1dd9062977b142c247908e8aa3140c2a884ba975f0edc5d3c5030aa2437a43bc8771aae06f40e48de4972f0edc4004b958e5e15022d8c6a90b612e4e2b080ed0d9a4152581c77b16052cc607087ac9647159444f4b058a2601da581cb0501c22c0a585c0130b0e3c8a584c6d505de0fc257bcaf7120d2c1600980210b0e2bdc58180ed23061d1415583ad04fe02748648906960715840098021029614fc8c1874895ef058c4674af58a7e1d2243bcda11c6a06bc70347899a9e1e2443b8de303823582566c77706121b1489883ac86470c8c2a04ab186ba0ea2557c1850751263e8eb820893131ca43a4492f84fe0eb244fc5610776129c09d88938e521502443c48d110d223e23e8739110e223c24084851311223e4c78483130d221e1db83bb229920062848dde8fe31da43b289828f7f11fc74747978c861d123c4cd4f1ae237c40d78e148e730edc1dc91488e37145425383b90dc203fc2754717830a0cc2364c35907511ace4be83bf12fd19fe04388868ce313bc2b645b18a9a436c25a45a989223bd2293c2a30651138e2a884bc87971d8c7d143a1940202844fa437989f240ca18ac08b0c3e47a20cfc1631355065e280915f20890616043916b06b23daa0bed21102fa00fc0c2837924864a1c0cb839d242a067c338866504cd067e6708c9d035632e20cbc095007e06143c4817d06f20c1c18485330a62149c0cb87970b51065e2b187610ebe2eb20c2c17d007e0254298852709c60c540c28307032e0e8432e87490b6216a20cbc03f09c60c540be818505f60c1c29985310a4e0e741e587f102960a741968197033d0f2e3bd817c874300fc27183150bc605f40c282fb034e006c0bb85310a4e0e843a386bd0d96413c3a443a1807e138c18a85e302fa061417d81a7002a002c1838309012a0e842d485b10b6a2cc430283cb013916c62d881e2874300fc27181e302fa06141838095074216a42d8d2a92536070494845a98ac6159c5828aad02c62eba1d0c03f09c60c542f1817d030a0bec0d3800b061216d459886731e7a18dc1d041e383c6337a1d0c03f09c60c540be81850612025434583a10c8d138e0be803f012a014c27182fb060e08540d385810b16179c2d4839d0cfe16c4346467f82fa138c2d4839d0e3516c63438647092e01ea2d4c05302fa138c17d81a70bce163c2c581a102ee00fc04a85330a6200c490a8265010e00940f882930659138e0be803f1a1a47ec147821489c3002c1ebc01501390e862da845716610c6601e85bf07ad0a2632b86530b3908761a68353143d00fe01f827d02fb16a404a89fa807f00fc19d8670807f05f404a803f051208749268c87063231f42b583a10cc6320c33a8c8718ee1594270856309a231fc38c86f117ca193462243a1990e31e429885630a4e1d246408739175d0c669268c8718ee31e429884e10a4e134433d86810e92320463f87190e721bc45d8403f82fa00fc144d24d18f500fe01f839b2461087601f839f246107865e38765179105f601f85a9012a27ec0be839b073e27d404f856509c213440f0821d045631cc6658cd705121c6466886f10c9a2e92144c5e3051206944ee8c9100a6071462b421d99aa088c661821d0512329c63489dc8513178c2dd8f230016069210ecd091a8e1594270856709a234f438c86f1174a028458141e18cc619bc33489dd043a07841118ccb0376334210ec71724b608720f0c5270a621d2426f84d11e22108c1448cc1251632f40f08cba85131594144417d812a00fc2b28ccf02fa32744fa822b044634c465c82898bce069432d800b0d6505f604a817d13ea02542d489fb0aca08ac1118d311972179c334865b13ba16545dd82fb043900fe04a84e3007e19c4293853105121d2401f80951a1e34bc69b87390aca159c5cb8ba7160a19340508d3118f6187c7ad4289863200fc2d480950a6614c429383a1029603b404381eb177a0cb415082a50cfe343c6668c9d051216c43df467f807e19c604a85670ce22bd45c9834d177a)))) (q (q (q (ReplayFast.packedGroup 6 0x2cf43d691ab0a562d243548ecf11363eac84e833b06a22c046668b12967b2cf45a785610ef62cb482588bd10a633847674b3d965a412c45e88530d2a3b3c35186a915e22d242f78f17167929fe45286bf14fe34244de47a7866a00b43d34d099a120bbc07b86d5087e0d4c807871f117a42d43fa86a30d520b0c14182b514da156c3c7cf170f1d34268028a7494ff29fc4de8d09238934ee17786d510a61fd47678d3385861a8c14182b29a130bbc6844a7f937a34cc807871f216a22f435186a910a6302434a8f1714fd34ce390900f216a22f435186a910a61a54536920d1e2e17bc52a48a58d7e275c35f88a51379348e3bd83a69a131b4c280834d0e46316445e8a7510a61dec2b086f519c3052c3518fd694ff300c2f78b6c94f315941f28896914b1afc4528a7914560bec280843f1a124714369834d0e46316445d88bd14ea17e4429877b19c23d4c536853f220a34ca53cca2b05f629e453f87210266140421f86d3069a427445d88bd088a214c53686f50ab61a8c39e48a58d7e229451582fb1a4609fc5024d23875a1dec53a4a7f887e34248e248a58d7e29e453f8501114a4714369834d22f529fe35186a91e2e29b253cc2f72419229621f8d09145502a60548479015e009235fc6bf114a34ec27c86d51a822a042a384850ada21644298d2310aa3eac21f8a7915121dec6708a8519ca4414825872914fd29e636a8a8110b2214c691843f1a9e419c53c4d4f8d461aa4542855b1e9d348e1718d229a8313e46a091bd090a273a6a0c85910a61a544e785ef1385215e42b8521104a113269dc16309f2151c695856d10aa350c69d8d409a8f156c2604d2b890a26d2452c6bf1a5622944d34cf7877a12bc89548a5914a33dc69e8ecf0d46351c4ed4cf7a00a276a452ccf71d9e229469ecd43113533de35186a91e2e2752452c2ef09f23b3c452885d237a11f424089d30f5a14a467b4d2b82c634f46a08d2a9a8f1dec8b14d2b82c613e44e080cf1a8621548de8d2b1375350e7d5904b2385350680289c09a7b058c69e84f91a72226c833920c9a7f14a429e814a9a7b1a8c3548f17137534ee42a8d399f56403a691d05b14f1348608a88389a0f111466dc8bb21391afe66d89a719b634846838f170d7e1b3c3518505189e156c6914d31869622da691c4f911a2348c8de847d0902274c0a583e50a7a11cc8ef90ba9a471b4c42c88530dea0bdc4e14cdb89f210fc6918d051a12058c3698547136a336c4d84d239a0e156c27c8547087e3dc42828f17189e1b3c35f8d051a121b4c0b191c30296232c1a687230a6614f409c8ef1116e04241f4847d0902225c4dc86e5217904de09b81029a0f341c6918d21887e272417d8d09238613e42a389cf1a4212147d64d239a4634c269bc2fb1fd1348e691843f1a123412445c88b0e91348e6958d0e9a0f348c6834d338dea04548c44b2f98b242743918b2e9593316484e81630e462b22691cd2313aa34c60b189ba9a470bec21f8d0909f2151c691847d090234ac4d389cb13a61b4c69088bb117a17e44298d3113b61dec2b08f53075a14f429f91090cc61d22698c6a921c24082697c3a31a5b09fc4e24d218e461b4c6904d2b89f2151c0b191c3069a04cc3918c59117617e42228ca5138211043bd8f53096214fc8824d23887e342417d84f90a8e15b442a8fab1a1e1b4c8e187231a4344e462c833b074609f44e34d0f89f2151c2b688551f56470c686c34d1e91342e2408a649a130bec1ab8d0b05f60d5c6844d0b851a0ca40fd82ae9a130a3419482af010e00ec04e4d07939234160b189ae9a0709f41d44d018ef63f3a651c491194533fe07080fb1dfe0c1c6768f83009e00c45824cfd81da156c8c94cfba1ae3bfa063c1351d92056c04180c699ef44243248c6e99e73b2419d909c8f4f1e9c0684cf18e3e22da677c513203133b60708fee99d7144c674c03105be339e029807699c7038467144459f2617e42a784f30d5212c42228ca499cb12141df8eed0ad9338e2848c9d1f3e327c778473d99c63f22222c4450e79338e2828f4e8f1f1eac2604435890a22da1efc175055d0f763518ff8819f141480f40cd8966033c0668ca5108612c4219843507be0f7435586a50f1d33862b080ed0d9a3d3a66dc48519b30d348d04cd7812e43da560c6a30d5232045604cd58a16123c7ca4cd182761ca49364ccf85b21cf2666c13b1dc5332e1dc84a709d520fe00e84ab107d332614980c981f20322663c4cf09ba049a662c4d520dd06760ce81a6998705ec0bb82dc8707330c1c1837b1cb2398c2578dd0998733041c68e691ba612bc7334cc19bae3a0c2578e8a997f134c81d4cbd997a0e241c98e64997b39541c68e7e997732ec1c483810726395a65dccbb1ca20e347394cbb87060dec7274cb9885610942dc8f3c9967013c658c03100ed3276400855b0a123272657c907140a025c7784cad826e05ec14c85971de132ae53a816513b532a64ea816514d9329e24d8570994b127c2a58844880313f42a783bf0d5201b67c8840080d701ac000806c994719648844ca1826644522d8c4f30b611a6e15b82af0d360a62054c0a91dd124d649a89370049327e07e806f0249327664e85c322160f4a0f3c1e703ba027264ec0e31e29113e22790fc99170cfc1998c8a992f0d9c7684c959eda3d4a649c6d3068a) (ReplayFast.packedGroup 6 0x10c878479395261e4c4e0877d1fda142c2ab857509da45b433d87450e921a8c38e853f0e52052c06586d305560e9c19d8a8d18b222ec45e85f910a6462437985ef159d1e4e5498ac11fda1df428585570aea14048b6867b0e8a1d24351853f0e52052c06586d30f260bdc6a48b3c95832a4c2ab878520fe15d403d868113e62c0452c4a938aae2b444e08fed0efa2b241d484ed0a160b8c39d833b22da2a4c5464a95893e152c6004a9393622b044da4a8d952a2a34549849f0a963022568c557087e2b445978fed0efa1cec28583a900f62b6c19d82e322da1b4c2808793167a127c2a58b0914662944604c1330e463006218884918b12cf651c8ac114a51e4e07989ed093e279c4f589e308620f6c0998723194a1e4a597c78520fe01ec4f9843f14e2440c52c8b09877e01946ce4b018bde01946d1452590861492560c5ef15812b6e6ac83ce95a31e141d640cd8e460d3462c88bb117a17e40664ac98efa0eb2560c6d30e460d34826473b82761584802829d0e752a9e41b9188953b020c05944418ab6130478b844121b9249649284329447160437349a18342068c02e8f6e933f140c7b0909309c524963c291c09117170c86e473b8e520cc41968185073a1d222d8c08f03e5132e1908208862f104c797412f862e04ba1e3c4f320410e8601785b3078e20543e58ec6862f03b41d082e311160dd40a6831701961e1483f873b04fe249417d85570aea11f43548c610b621b4c52989ed0bde0194265492580f631840658da51cda0a9c17d8e09038227844f689e7135203dc584473b81da0e8417180cb0e7516c62d88ac08e771b4c8b38a0287430dd40a683170dde0e82147c279051d1bbe3c2892e85af0d5c7f4828d05ad0e864458375029a0c5c2ab878522da15d41d6827d0cf61a0449283a10dde3aac39d8ec08743053405c83a11b95222e374873101da0aac074859106ea053418b855701961e148b69041075a133c13e827f11160c440c08925133e27741768a9c933f0bbc17b85d516c924960a680b9074236d2445c43f0e62222c34c872e9117155c2b180849073013c03944d18e3e13422c8c5830b221b423ffc20913b91ed63548a6c8f1f46c43d6474d80621afe0fb87fa8d4b170c876443386ea053421945bd8ab60aa43c744d198024272221c4d10a8111062de85bf098104be1ba814d062e155c3c2907f2382052c097844105c6110c35285b18b621aa44dd45b18daa31842d846a58f0a470483f8d3911363b3c34a86a90d4a17bc52946a58d5227b22d8c6f51a72226a221c375029a0c5c3c28557029641fc8e0812f08820bec1718c610da6288c6438a28888310fc1d683a704fe0cec85984410e3e427445d8445154d110622082f713b911066ea81131b010c5e35f843313ae269c18b80cb08860bbc2d889db1a021a8c63684408c5710c4240864d09861d622d8c4f90daa151c4e589db11a223543bd85611a7a3b3c35187450e8e18ec38e853b20b20d2445b847d0902477c4e9444393b6272417d877b1a5a0eb218bc317134e1b5406582ef22ce110218bc31713920d5c17d8d2e862f272c38f873109f2151c0658317088303b44ea4317a04220e42218835062e3eac59744338d7e10fc2d8843302c618ac220813b0d4a2702220c6bf0b6210cc065816309f2151c07689bb093e350c41a8855096646f48e1844102661c8c424904a8d5712048de462b8196058c27c854701da1ed48074433937a1afc2d8862b087e10cc09d8a750d4b1dec2b08d010e52222c3a4835910f60a9419844338b620bbc28086bf0c5603dc36a80cb01da0d4c3ff849f0a96439449286a50d56471457b86a30ef615843a68901120a240c099872320963d7c45d88bd20b217e465287f51086172c8be843108660b140268f30924b1b54177854b0a02439435586a5093e0d4c07b89a1133e30340998723209622ec45e85f9194a214c3fa884322fa10c42198695058a01342e88f308fff0d4c177850101ee1b54604904b117a214c3d887f517121a5408d81bd058918ae065854f0c56403c45d85f901da12dc8108ade8c571b5406582ef22ce03b453645b18c5616c4682444389f2151c22145b18d7e18ac3ff85b0911704ec3bd8729190a222a459cccf0de91ffe1ab843f01d20a341948d3704fe1fee043809c8b63058c2d882fb019603b44e08d2306ba1b4c27c8547238626b44dd81330e4644e468788bb0bf2329422084b28b630bec398816309f2151c06580ed0b620cec56487b5917617e481089ba8b630e8c13f89aa8887127c1bc90210b62110c7c685248c571afc3158ac301961ed4563835701da0a3489084b715be0ca4572854b204220d47d5909d15520d540ee8aba8f6b249449380cb02660d343918c59117617e407684b715be152c2228ca5231245f457284310d462b443bd85610e9a2b6c24883e50f6918ae35f8b010c5628ac8908a748c571afc0768b010622032c53685d58e3e1b4c2a780f30a02127c354902122ce16c441a85f91f1a0bdc31586291f56210444e88b3213a1d4c2ea86f31ef20d5419a87ff0ff621bc42785f507b6193a580c0cb01da47141a6813301e614043918c5914da22ec460854b0bf232943de917d085e10c40a98a5521aa299a53fc1330e42341a452c34d06aa2efa35fc6bf114a29fc5438b3d160240145a74b01950e)) (q (ReplayFast.packedGroup 6 0x10dc24691df1dbe18f431b8cd49a0f10dc89a4d0588aa11442394d018336099a670c855237904de06d8136891310dc244910899b715948ef8cd58b3a3bdc7f244418d9a03b4220874487d70fac27548339066054a315c5470c55207e417881f080533261aa8bc6997f16fc79e4caf900a1f52653c07d1705053e1df814e994b1b4c8264c758bce31d20a1c0d90285324e369907318b52e561468b94992306d49314c8981de3c5a643c17b02f20ca2642c0ed0d9a11045c9440387b611fc2014c8180b2069a63bc0f7069e40b23d9c11b0f6640fa379c8bd10a61bca62bd09d15a320dc1e348b38da61c7c23880cd088e22ca24ac04f00490b66640816500fa125462b901b17520b6224ac16500fa320456888bd10a61b4c0b089b718ee12545678c6113761bd42a68389192523ce279914a879b13f464342d991ee289451a88f3079a2974279854d0d522b2c16c8fc0879b200464e83cd19c5320e27e90fa9903059403e8a5f0136281263bc6a30d5232044dd4c578a1e2c92611ca7114b20efc531414382863322072c0e5024530263548fc09807157c5984c0185fa3e025d4c55716612e6e2ab87ac972b0d8c8c54b6d80b202ca54ac3bf152a2cf623f9100965f04ec7cf4b258aa62c921e3c54d078d2c9624c8570959f12646bd454189b21502549c54d1f81212640287cc825f1524066c4f922f101f6066807d025e10fc567412f825e2a4c52380cd00fa10fc4248acfa0fe3272424c0cd00fa155c549901b1662212456782e914512b3e52984fd167a27b2549c12f152601f4066901b0aae2cc488d850f0ae21b4c2498779071e28c409987230eaa22ec5608ca50862308a1c7c353071d2a560988828952701f406685571662143c2b8911b068a152c24f84930ef232445494849a0fe01f241dc3bf105313cc2a584b0854720d441d8fab10520a8c3aa47a78dca41ea365c1fb0ff5113e2df83ce80fb0334365807d0a2603844818ff5193e32ba03ec6cb1092033403e8a6d14aa0efc03e8a6d0a9613cc24f80e10ac23fd4598853d0a7e04e451d8c5b0f4e22ec21888250bf2299c25886a321fa1d1c227847d2306197c0188cbf08e524961f884288d9704bc52486cb14ea324453646cb819a10fc2ad8b970d963dc44818ce28d9710fc64e46278d961af42ce4235a02a08d2217c42f108903360978925159e03345928a950c4e40d44da4627937211fc27e84310aae1de487389bb093e152c1df87a713621ca47e786a309621d2441d86271052112a3d3c1330f4d2c9654a8b098aae2c163bc916c959f04bc5678924952b033454a89c09603188c21e4a95a0fe2a52568c34521392a562a78acf019a2a5463089bb136a0efc3548345213a20dc2584acf819a26ca54ac43f133d17562648f0a87e30ee47a640cd82c20332198c779231d033683f83f105de033421f813b133e155c0a580cb0baa1ca409d855714421de4641828d0e9221ec19843f1819a2a541f880cb20090fc654a80cd087e267c5238a4101e61404369877921e60fc254ac0cd087e267c2ab813b0296032c2eaca4d06221754523499f81da155c281910b133d03360b080cc91d3123c1f2850b225e3352066c0cd14611b3e3249108819b1b3c2ab90e7019a04cc6448a470e460d3454a8a44819b290447688e9019a291a367c1610d9d02a61f280a88d9f1b3c52640cd877e152c24f813301e6140436980cc8d9f1b3c38f8a31159e291a367c43f174e320436785030aae329c86e4acf95820d3445d8c5895971b5417486f4924b24940978c77159529fe2188ca4924b0584424473f8d521cfa424c12f14911ed620686048f4f1c8c4248c5a826320c441d412f8dd204bc0988c5d0aae143c2b8901b01c20c1c6768b31024e3ecc01880fd00ee32b420a82b3055e20040ba85c51de2165c36847939ede069a265c58f0b2e1b9c66544b98b2e164c1dd8b94826304bc21f813101c20c1c3bd83ad0ac2048c0a58cc7006214cc29f8b25010904c621f812f01c204c418383ad19da00c435f803f198e09fc13e809d002a020c03b8513203226845cc89dd05da38ec6da8a190446387a222c4f321c910ce23d866b08e904c60988a74873f020c3a642a38a421132098c12f060e04c20f2c0f9160a049a098c12f01c2153c219810d06ea10fc3c9831109720cec1cf835703ca0acc1418ad109e61aa438f909d117617e47c98445078e12c47bc81310f4d079621f80e109722cc4295813b0dd2281426582a303c9132e62b82af0c7e132a3c9c4330f6a10fc09780e1198a33b4018879305660adc492833b050610cc5678ad109e629fc5608bed16da42747fe906695a31b4c5c48bf7213a0bb407b8fd4959f0cec097854f203213b42898a6d19b617e456084b1077e300a492c3a304fe09f404e8f23002a00742c08585034a0a6407f82de8f2704bc0708ced0062153c219843f0dd21a8c3c983a3124a024453684f314fe17e425883bf158225e44bb8c030a26327c09380f900492b060998721088929fe19d8cda924b0cec5cd8a7f17511e4e67680e1006209fc78e809d18ae0abc00a801d0b0a01dc67782988e9b013c05944b98746048c3a6878e886704bc07191ab0ab62e5c2848801087e10cc21f8c9d025d10ce7b88c9f1f3e0c1c82f8ce3195a05d425c412f825e24943c98432952728fc6048a6a951b) (ReplayFast.packedGroup 6 0x3ec63f8c9705b228e2226c8451062131c23543f7889a1d741fb901513a911361fb89d50ad211345388f7f14de407c03e8a5c889b11341fb89d505b2145c537850d02c240644dd451787ee177c4ea444d94720fdc4ea8161175226ea05dc3db014202ec40e43f78aae40ec5378fa514521b54174907f14a613f44178a710eda31f416c904f06821c7c84d8a391376329445d88bd118203d441287b10f5a032c08d83ff07ee0ff440c85170a3a11348144c7d905e29c47d28a29106222fc1e5482fa07629bc83f8a5309fa155c7d28a290daa407c2b98b0514ba135c2878a6508fe3b2477f89bb07b610c419d809f01ea11a441788310ece210c45f8c7c9f4b40ec53788ff11fa041c09a8c7f1d923bfc7c58a17067628e43698c5b0ece1c8c4618809203626ec17a904507320ccc5018a710136024452e8c95015a299440e907f14a51a563708fa4867b017c0d242d9945241345378237067a426c45f82d91062275434a89bb209f03ec8008eff08fa1264249809f20fe2974532908914a51a561998a29067a413453782e92136230c4048399117a1fd442980f50d2a37c40db89eca09b08dc81dc5571e0508de11b8a6d0a9228a419e872106220dd46548167137603ec84380e1024e3bfc276851314a640ec1b5504584da27b281dc0b114ca120c63b423794da059c4dd830b046d40de3c18a6ca06723fc47e8a031f631f8c04b80911f614006287908e9f7715a48008a71195208dc685c0fb0fc70384367c30b1f7508de5368ca902ce26ec07d8eff013e421c51483410ed2426c45f87e30a921c7c398837514de1e1c27c82e918ee329423e85ed2066285c1b58c03166229742948d0b046e1214529423793da09b40c686cf046d40ce123825f0d1940b66778a52a053280c04d8a5ca0430d94843500194da40040b28f4d13a93bbe0838ec880df03f40378eeea03f026c5015015a23605844dd500182ce26ea635c13502ce3fd44dd472d893219043bc85550e921d14635853b0e593ff62468edf217e477c31e859c9fe71b1c2da87129fdf041c0ac4ddf890246f46ef88549fc307bc1ac81f09e8b3d144404fd7849e178c79a4625894e12a429a85370c493f564dd89ed00ca294a7e8c5b907a93cee22383fb0789001e00380d08d6312bc7a58f3b0d613f2626b82cf1f79076630781d89f8310844084fbd8f2a069c02e84ea9f473c3c0c14185848e09240c249a5934a3e464c089a30eda26727c0cf811f222f943b68bc69f231dbc3b58bc89f032fa45f3877117953df693c8ec6942b118450a4f6d8bae06ac40b412f8ed604ba6ecc49f1e09177e3b682d885ab00540068076830b0b343ef87030bbe0b5433a8263030a0c3c08f8f6d03fa0cda0c2c7df05aa19d40c282629a1f1d943af8a748d3b0054006807285ab0b343ef87030bbe00c46ec82630d3a0c3c08f8d0f083e0b5234ec2cd0e06177c34e91bf083e1614302469d873a1a2a16ac69d05a9343e16687030bbe181434ec5850dcd0b5616687030d160b548df86970d3a07ec6874dd9859a1c0c2ef839b061e047c7be82011ed937366e6802b005e37626e6cdcd005a37e27bec5df066e3db6373869d8d2e1a7415a47df85a208523d2c839009e421c05a40bd805202f403440a381023d9c05187a50fbd1f563ea87e11ec3064c00281d69ebb1e148b648a786c2229a7adcc7b026211a2760cec108d13d5627384d31fc13d3e02791a89e9b04d47fa4ec1905a20947604f31824e44340914f2f93563bf60b089c498f331e44d94ef59b220ff474c4eed8042004c04e4011803e004404e4439887211ea774c017003a02da772c3591bc502f605e816c9dc713e47be4ec1877e1132733c13301ee0d1c0a94e558b42174c9294e5181f633b40708eff0062469486b4c8d8ab6323271dc5572325188631081f09c6b1b148984e1fa32a03ec06f8cfa8e2f04ec38b4e158ace04d46974db59b6a0dca704c301204d350e36f86dd0b3a1ad46a145d59f5620ac32685d50ea515de286857687db11cc23b83ed01651c5628a87149c0f012c10b819282b704d40ad4df18db60b126f2c5611311378e13c83a29bbf151c8834c778db61da445b451f8daa0bb463b40bb8a46147c05d81529baf1d647f9846a9bab0ff41e24dd386423b6a6e5c30d23f936d6186851501fe3b647da86e120923f7c152929705b9188e31181ee9b4b0b6c3728da29a5b34b41594da3a54a04aa6d0cffd0795367e09d809301363bf26abc7731f0d309e3b48761184d305e3b08c16985b355c3b78c2c995b006400f80b28a7b04ec656408d8a7a0232458c511116134262779186993f1b8c87a4c7b89e231ea09ec513193d040609e81008b63188c2d84cdb8a22449a410c0f52119207623f90a48e9711fc40e45c386ba40a22a0c4370e522084320848d0a8234243a585c319b5305e3b48c16985b1da461647418e3e1d026abc7611859353e1758898909b3e1c288906c8d4f1a9c356884c8e5b170c22d45418e5a19442a04d49803600841dc80b308e9350e2ff87129a6f1e0418483a48a83159421b848d0a8242422eac4810ba934061b18d0103d12a4617a82f3152118063008d369a8300ec3654d3d86aa427269ccccd13f534de2fe859c9a5f129c8964d2da2520aba691c641092e116a1efc17b07bd204e3d488129a1f3c8c15a4d098aca))) (q (q (ReplayFast.packedGroup 6 0x22da6f5c55b01c6464a6f1ceff0ace006c01084cb18fe02da6eac6a90da645ea6dac4311eb5368e39290c68883158436680ed0982110422b874488cf4764326885510563eac86284669ad720d44158b3c9a6b13f435491709a671da41a1862a8c3b03b478a443d8c3a10f2263c5470902131a681c34b0c9a1c8c3ad442b8a2210aa575c34b06aa2baa675c5a51ba933a62eb8611044a3d82654ce431c4e088c6de4c5d8326485c2f94ad18ece1b4c3ac4a719d6639241128e2e94df1534354901294db1d8453946cf8ec2292206cc0f901b21b3a532d0ff04a646724a8c059049e06824a7c0fd21b1007e00c801f016d11162a58444925b253c4a885df125929764e68a5380fa290a523c6b312f528a607e8d54942f01f44f44a03993a0f424f6c1a7023a3dba4eac17702f2098a4ddc77f223523fe07f8307203233b426a8cea91fb0a94802482f80fa2f5a3bbce25035a37ea39dd11f07891cb6568909a8a2f18ec8ab4195804e06541fbcf591d8d0b6e10c864e846f03ec62941e590563eac78584c90ea500fe18186e105b500ce39d82f714de00cc11b8a47105e26ec280803f06760d641ab835b142e28a436989d501ea145c53881e50eca29b481a872d0aaa294c52e80bb22da29920f2c51714e20bdc537882f137608dc5238033007e0d5c51482ef06b627541ac8a1706761cec1fb889b1d9e1a8c7e6855503c9145e0198237148e00fc17b8a6f105e26ec1ab8a2901ea0d6c4ea8359142e34f445e87f50eed00fe17b8a6f046e291c39d8033074e27b447f8a1705f628a41d4803f0a2e275428f87f5117a34f447e451793da28a450b818d0e760bdc5378033046e291c0a0815909ae0d4428b875f0eca29c47f68a6c91ff08dc523873b1a0523f68058a70905f08dc523873b060e0e9c4f68237148e00cc62f89d505ee29bc19d835906ae285c514851f0fea22f484e88fc8e7700cc417873b175229b239dc8ff05ee29bc27c873b145208dc5238033105e317c4ea80f70daa1d743bd8a7106a6403c45e88530fea400a47fc2f714de1cec51482ed13d923f68038a70905f08dc523882f006608dc52389bb11fe23f40b189d506b605040ad919702b2020c0828025012e280a39dc237148e00cc1ab82fb03020a3477d83290e7603fc16d86e5074608e46d1473b937608dc523873b105f1e14536452386ae0a3419482fb1df608e41d142f7846e291c184803305ee29b481989bb105e148c51cc35b074d1e3e074878e905f08dc3c08a468df31f8c27487811b950bde11b8783148d00ce11b8a47006629b450182f714de0c2437742f785ee1d7411b8a47140600cc536875f0da632a4538855518ba3fb481a916d0f2e1bbc2ba84ed14a63f5453286a305c611f4783903e85ef20bc5378ca9147222f442986d3140600cc5368237148e23fc47e855705ee1be428084fd1376294c18380e100de335a17bc9ed006629b417682f71452406c4dd4ca993da00cc5368237148e17bc5298c7d8f0a420a51cc82f14de1b4c51c8723046e291c501904b0eaa44e4514833b142e0bec6f14c6b86c2340a417c237148e00cc81b48258f0a425a21ac14b018f03a40634033846e291c47f88fd00661d843b28a7114de0c243a14033947210d4514904b117a1fd442986db069215a411b8a4700660b8c183830913da26ec5378ae1208e03d40b18d4f058a275450b81bd036206dc1b0827d1bd635ac0ad8035107100ce11b8a470066285c13e8a39086a28a482588bd0fea214c36d83490f72275407b8163137603841d6878114de13e44f682ed1a66419a3dcc361074500ce51c84351452412c45e87f5069200cc4dd80f50eef353c4f64435846e291c21a80ff046e291c17d8a391fce0384676901913aa3314289834d19d200cc1ae8a16886b10d44dd473b846e10d4523452382c6275221ac1631fce27520f2c16314d900ce11b8a47147200cc538872111fe23f418380e1206629bc0f289d51f723e0c8d2919314da13b42898a5d0a861b4c21a8a5283cb40cc5378237148e33b401880e1060e00cc5388a3911fe23f4501809b012229742a7852303ca0092291c07d09f208dc523830700de294c242856d10aa3eac6864033806629bc29186d3046e291c07d8c5d14da23fc47e901f1c3e465477f8a5d012218ac7cc80ad14c9148e2918237060e291a291c237148e1dec11b8a47074e08dc5238c5d14da407c52e8547147200cc53784f904161c8c3698373116e12148164033846e291c105830d0eee00cc6da83a6806708dc5238515061a03ec093812b006603ec47f88fd203e387c77f80d70122125228bcd35134238ca1fbcfab07ee1fcc11b8a470da6316489c87590a461c7451c873b1452145c4ea8c5f06b605044dd8ff106591cee11b8a4706ae1cec74045178fe61ee407b8df10462054a1fbc2370ef6291a11bc3f714da08dc6358ca8898f193421884c323c911ae28a902e85b3190c3b98c3a846f29c41fb846b147229b43b7833305b2285c1a1823714de316c4618809208a0e6417989ec846f29c41fb846b147208dc53685490ede05944ea81071dfe059c4dd833305b2285c1a1871f11fe23f437083051f6a3b6406f80d7009e00940538a6523ca22ec4608f9310ba21348ec8a5288d70fdc5368ca902ce3e2c7dd89ba85b30fdc65483f714da29c43b781671376) (ReplayFast.packedGroup 6 0x1cbc70a85571a5d3c162348107219d3bf67bf8ec182ce241a71ac0f52222412a6ecc3b70776157c22d4d2f82ce268a67bc0210036041c63f80b71dfd2f7e3948bde98a30efc6ce4be382760db25efc567028234ba5eec563113d22ce35485490ed613e44594bd99d923bfc1b091a897ab421c77f8361016d2f4e3708567020e332a5e8c30107492f3629b853109d52ede30485ad0c5e3c3c8fa4af58a5a2bd25adc63f18a12d661218f348adf15542b74805900a1f822d1c5a307fa3d2a55cc1f506252ace2298a028f6713c47c28c7a82ab0fd40aa85571eb91e5e104865d0f11055609a83f50f0a05540ab84d7222d101e154871082ab0fd43c2903315720d840aa809f07ea1e145d682e32382425c841835f06761e0c2ab91171742052c55984ed2012032c3cb8bd5080e3f5450e8c571435101e5e88407176e2f345ee8b5b01ea17bc3d94407880e315c5e944078806101c2f78b5894471a5c51186d097ab2f645ea8c5717b52f465e88be317be13c42014ab987ea1e1484b8557222e135c3778ba0956f020c7a091a888070f6c1df84310806410c2344ab395662ad455c8ab70a9610c41ed8ec097670f6c5d9840287eb0d6c1b08a0d19fe0fd23d8c30701cf039c81243f59c6a0d841fa87b1135a0d845f48a1d06c2286c1af83610676427436988bd1416214c17788f3142333f401947b186be0d8419d8bb917ca2aec6ec8be687eb38d41b08a19232a032c1af8361067633f450589ad0db61c8c27d80f50066286c24f85450eca0bbc62c8c6d116e329445d88bd08fa17b42fc87b1108612cc1fa8cf7142138d63c0836106120eb413f89f495ff2bfc1db91e09bb31404177875f1baa33f45f04aff8a0e2bfa5f4c7650ec22fa26d1c11518ad0f7e18383de99f71d7c6ea486982de175c4344ba39aa606d46f0481d86120eb2315c3510c551df645f883116791336504877914121df440e8d631efe26ac503911701ea1b5428084d71dfe027c2664b0581620daa266d1c10066127c2aa857508fa2a8c5829097140227fc1ed84310999207640e89f68efb28246758a091efe3cbc4fd877d17452076504881d18fe3dfc3bc8ba28e97152c3a546bd8d7a368a675c50f0ae5207640e901b135520765048ceb103a3bf2675ca09103a27ec3be8f7f174715a44e290971745207667589f5068615547c58aa31efe1de45829097140e27e450089ff0da61c8c40e4ceb9fce27ea5d6c50f17571e1488b4ba381760b5c4ff4ac9893635ea556c0fb192d2a8e83f89fc8e8702c483b45539eb247d216bc07d140d053e17d82d681771d743a180bb210627f205dc0bb0e861d742ab916d140102ee5d58743029e1d7488d85570176154c3af87670da62ab44fd8bad15920e9c13e867b067627d43a4871d103902ee3a18557175613f40a7875d2082135c67d89fb0da640bc564909719d62e841d3827d138a0cec4fa80f30175154e3a18ba31546154c24c8bac97471d0c2878bab0eba40e47f58553174533ee3b38baa97471d7c5d14ceb93fe1d0c3ae9096987b1c7c5d8c6db06a220725d5cbab140d2eb63a1875d0ae92eae840874280db13c41df847f07b601b25d2c9ff090a27f25cfc55d22a52bee51480768b8703fc15282dc825703fc09585c32549253636f85fb0e311d0e3a18a050ec228224a5c0f51a9d0eae13e836107551d0e5cf8afb13f625344a58bad029e1d0a5cfcafb0ed227ea57dca050eba053c1d68e3515f5067e0cf89c4973b00a4675410b8036008c0858cca87bf03841ef4afd9c1e36bc1118e3695530b2c5dd414f8eba2aa47cb814e95532bf44fd8769173a053c1858aa8973b281457e816713f52bfe8f086c30ab2356485640eb86c203aa57ec309029f053c5028afb8eca281a552d005232a0dca364c27d0d912a8624891088b1b16dc368858d0c09053e814875d029e0dd488d830e829f40a44fd8aa50eba155c2ba847d222e13b426b880b223647044128f5d174227dc4ee8aa117562e7457f86d5029d2a864ee849f173e1b5457d8aa1029e29ea57dc6d513ba03d48288afb13fa1b544ee814f8bde053a57dcafb15fa17bc7824ba1826a33ec01c814a973f2aac5d88c3d173e2e845d280650e970efc3a54aa5940e40a44fb875d0aae15d423e89fb222e13b426b880b223647044ee86d5104a2c1481f89fd0bde053c53d8aff15fa03d40328dd8829f277407b8033093e40dc551814f154940de24f8065206d40fe8ca80e919f540de7828a00a0530bec8144f859f0a046a819c47d205940be3af8a08a05b155c2ba4bad8ece1da45d65029940e1d9c4fd501f96be2d5c3b78b5ca02b114c18b501388ea196a805c5b921b931762e981bb0096088c62e5003848a49627f8c4eb05a21e4a7e6c5d31f9919e62e685f510d61f4c11286789f9b17d490b8a8a9f77213c327424b8062020c659824b04d2122404e4f4b805a3d2a0c2c66903093ee6028811d00e509a612387a4830b06141344fa58362174c02592189f0709140d2428b818a0a2a78bc03d07a63c5c79e4f618ba631727adc0372231204e40980d49e2b21bc3ed4f07895e00b4069c0c50d26034a4c4c64313113a0688e816c9c6700c403a4e1f94524aba6b5cd6b18f5148684f84ea8a371b6c23345198eca13e4241851923c620ac4188855117e15b428d8c588a3313e436985210a32)) (q (ReplayFast.packedGroup 6 0x23ec2a284f9022a12d42fc889d1d9e238a08ac545013e032c08a91a5098a19c4066885509921b54415888f08d1131624088f688cf23540be846712e613140be88d508ce08dc47d80fb210e3bfc19d809f0baa14644ba45d591aa144c11b86e917a5119e49f823711f6175448b86d3124226142a48c4f09ae14144bd8467192e2552490c55917bd245e2ea83b7100224b22eac2370ad21ba42ea8bdf0f0e23bc48982370b2e1ba42c38bdf0da200cc49f82370d5224840b389411662245a4a0caad119d17562b3889f046e23ec36989430baa2614699894112cd175649f88fb046e13e44a186ab10aa3eac2ea84d719e5250e2cb82370dd2161c2b3889f0da215a43c3855f127e265c4be89910d5224844ad894186ce421c496492191f6164c2c7820b0c9a196c76248b38c9a0d0c3ac45d58abe150c295893f046e13e42b388fb0da6227c459897d130a1204355871f10aa22dc2ea833b1a722552459c567113e08dc36985430a5624fc27c88fb1166266c4c8871f090234cc45b8961067633344a448b3846e159c44f8f8b0ace1ba426580fb02ce24ac48c892105d222ca49fc765046d224e03288f090b711fc47847538ac60eec2538555112508de11b89072076243234acc55132513160b3891a898712042a384c5099215b442d8f0a846f1a5411b890c83cb151c21884c303ca1d4c42a84c50ad924de288842885ef09fc69b4237846e05f447388f7126e1e0447d84810ad20edc46a8b0315ee244c40087610e3e1b2417b867111be175442a493791de08dc3164739913e244a34ac90d046e1ce434a8913046e2c0c46a4695846e1a5439cc62d11dd1a5611b88d5126215a447d873911c62bdc1ab80ff0d291ce63b08549201e230442e91d90e7223c211bc9310042006c11b8021003624b4477835b233e0eac05b493182fa239a39cc4970e711cbe3b48761130914767c584ca88b719341a88dc6846f08dc55680b682fb05f439743f58da613e439187651a6105f628e88fb07ea116c0be87850aae15d423e8baf084a209401988f1122634d447b48ab927e250c4a08d35128d05f60be83f515ed116e0be8b030a390fd628e8bad076e20040be88fb0da61c8c09983b70776241c01984f90a8a1d9424f8cd91bbe3434581847d11ee22ec489855f08b63e4c35488aa82fb235428e817d062223ec25380210036159c09a8fe7126224dc5ec83f504fa02dc77f815b09ae055462784b90abe26521facfe7026a159c18884a709721c8c2a1855b0abe12dc4ca83f507460ea4171875d0da625ac4b889a3132e0d24920496b92d625bc4cc83491ba925ae5ff834912da22cc4b54bff8da6375445b8481132126563918bff0da61d7c681834b117a2304429885d132a25bc263896a932b12dc4ca86ab124e3c944cc4995924226547674bff8e4625c44d1899706921d942634bd98b2614743bd8c6b062200840f98561232a0edc00983bb17b2056c0aa918317fe348c776827f075a0a9c1044bff8a3a1dec009802123061d14635801b0b1e3f9c0d485930cb646540be88fb00ea0ab45ff88d70c9a21da5ffc58f0b0e18125ecc021003602da49bc51d00361e1449b911697ab12e47f6893789ae2f6249ac545006524c62e1851d8a3a24c483f8906926323bc498892c926714148d949318a3a23bc0be851317a618b2212c3b700260ee400d850b09361092496c167119d1cbe0be890c8a3b23bc49b88f102fa14743ae8779175e24b448685570b2e0c442c9872f1c2a15a400980230042006c498899700fa24d2498c5570b2e0c442c9872f1c2a177c4988c8b126524b62ab85970622164c3978e15013624b228ed0970a3a446c467451d9a5e155c0be88fb19ee445c2ba84d708fa3bfc04f890d09fe0f6c5ea84690a3a10c44b587671c692f5641888bf18b52f4e07d8de2926f23c44838bff11f624dc477817d09ee1aac42a8fab18b624324cac6a3076e26543548991133b03b46a3493782fa1fc647787670fe22672212c0730849247e2828c4e918f1aa44bf455189c60ab42a84705820e057237cc25d016d0f062778ce482fb0f0447786f902fa235446f83ab8f020c241d546f982fa1be446a417d918e05f457b46f99fce05f446788fb11c603d436d8d03117a1fd46a788d68b8703ec48f417d8b8605f437c80e1061a0c44011859705720a6415782b31e3a1c141d646f98df2170a48fc02100362f522e1c3c111dd05f647180130b0e1c6c04a8f2302f904ae3c0830d0a2a1b847da812b0b863f7a463c3c10f0623ba1e0c9370782233a447c43112d50f064dd83c08db3153c24f83bf09e23284411883508961b5e39a84b08783241c1e0862d82ca23521e0c769126e0c4447d85930b2e0f0439887210a921cbc685833f026a38542ad855f1246248427784810862131c3558c77116e245c42a891909920da44158f0487831da42b38937078224ac38d89712096230442e888f076e19c4400899a87831da449b88fb076e0ebc8f08d0b118e248c391833f09de1514447867118ee22dc42a89190db21b5c7d58bd30eae4794288864b122e247c3b983691d6e0efc1e089210afe190443a862d1d75207e1df84f51ad62cf4089881e911f23ec241847d111e1ce44c64937926e34be0b088d4926f165c1888593126e1cc43978e150aae3b0249bc3110b26165c0b08efd126e) (ReplayFast.packedGroup 6 0x2b8609a909f21b23252568d0591ebd136e26d8ef31fa522a624988a8955331e4554816702c2275a554ca4902c62732237c257009e11bc54cc08b016d27564ea8a8f11462a624eac9d516c60bbc5bd49d585ce228c5b449a38b4e072476349998c2208940eb499798221da4617489580ae22524cac211098a456c13844b795c212dc27784f515c5264e10480ba9323174c7a2431d9d1a0c74738498d82ee05e4130431d863a39224bac9751ab9262e007807692eb25d4713485f90be38ba4c0c223045638aa4bac1c91bc125ce591810a895316b47d1863081ab044c06a419184320642253c21f04e106260bc84a9094e06224b8cc99038634620c4c6190311259e0db896692df0b2c12c8cf892db179c12d81a88323175c0c8496b8426492a4b4c4af006521f640a887d10e215e42fa49678ba6381a4b2c037197d25862d381b10ba617d24adc27702ce01aa4aac2191921252608f807a926324c448e8c2d1851251e13f80ba9287107c65844ab87fa2e0224ac031094e12ac04184948887133c2214941835e24fe2eb9245195e193a498c6e9126124ce00d8021016524c648e87650ebe30aa495c4f1202124862428a72923f0efc625491d8ed21d9c3b18c4c92371d8c53b41958bae065248bc16d09963a4a192c6e106e10c8e192832291f71b8c7a848e787f214aa464c54909f23eb442d483b8d5220ea455c155210d1be6041846f00b21be22aec4e91f91028e11580a28a8315742a044718a9a11c2295c02f0a55227e3b98afe8b5f16bc783406d8a9601b2447c5ab1e750f062a383c0879316cc1e4488784b62aa2432c5af1e95216e3af90b6906309546e946b187761ac2046c53501191c1e1038706811f023c5804623811e188a410cbfd02151d4e443810a8e732754680472d81ea34ea2a0c8870a8111c627984708d671e0466d44b9894e12e2268c75f09a106760ce81a08d63352408543318aaa0cc234ac345071d16f607685bc879300bc1e4464b8dbe178c8fe45d58e56327a2e1c3851e85163e2af855b1e7914ae2d9919902d9147602990028a1700f418c8457235a446212ec25d2405132e2d68ec6898b08440408172898316bc35844a38946130476e81cd03963582260c4a31ab638340e78e1c8947128c26081b5036e35f2260c4a31ace06f472944a3836606ec0dc8d7088d334ac4de44678b5a47d2038c51300e2049211bc9ef0ec227ca0a7c7c50fce09ca0a0c257244d045659d8b350d522ce2085c467022a042c57b814f12622cbc085813b0282045411b88fb00260084489890711ee00cc3b584f9098a1aac1bc885501963eac3d6852b013a45a469e88de829f300c498410b975a04540a682370dd224c42cb858f0282161c5d786d10aae053c37385630216142c3d688fb0026008400d807508d210fc42d809d0c0a069c455827f0dde0a9c3c44469904a23da233c8ef0282045411b85df12250ebe3218de482fb155439483308283050408a817d02ca241a0bec115160623ba0a0cbdd126104560be814111aa04544bc8557026a159c25384b9075e135c2b943af82fa050425388d50ace04d408a89790aae12e43bc88d5026a05f408a814112f2155c2538567097208dc233891b075e25cc17a87671c2a1c74764833b18b222f442985010da61bd4351801300420f868c18744875f23540be8115028225e42ab81350ace129c00d8bd48283119c08a88d50ace08dc0a08927113e268c2348fe71fb225bc26b86d505de313c4cc83af01960f0e3af9166875f04540a0823711aa159c44f84691fb2135c62789991fce25bc1ad83751346119c49388c902fa23ec1d787ad234a408c4c982830ebe1aa4177850118de192c38f854d093e1b544798471113622741e184bd1f260f847bc84a310c911a60a0811511aa159c44f89a3046e119c49385010dd226047c882f508d225bc36a84cb098226646d088f28983159c44f89a3076e156c26086a31b422b2a265c92712de1b544c082f50dd23e444d180cb22ce03b44cc44699f1623520a0c8d51f160502212c6a918dd0506234823711aa119c28e84d702821d4c59286e9076e165c2c3801b222e1094627875d0f0a25ec368897f123a26144b486b31c661aa44108d9a88d308dc23384690dd20dd41874469846e119c46a88fb0a3a135c23491170d06423a234cbaf164a05043a985570ae211f424d8c610026006c03a85970dd2161c36885c30ece159c3d680cb19760cec1b384cb1156175444984691afd175648c872d1245170e17a82e91231147646a80210036325c05b8c52899724ac4cd897112ce1b4c4c6849f01ea19341ed8843117a2b42233c8d50ace08dc37480fb08ce132c287851c899723542338c5f01f604542b382370dd223ec1dd84a713021b4c3b38f8b155a3ddc4b784cb12ca0cec17484ed0a12144c459864d1332262c45f8dd51062268c59e869488cf235408a817d12f2163c11b86e901f6159c2878ccb0b2e1b9c09a80fb0042006c0ac815706d202da08ac8d5022a119a264c2e320b904562e1817d022a239a25ec6d501ea210225dc4bb055a12f208ac35b233e3e2c08a8021003602dc11b827d0026006c03a86e90b1e161c1d181a70c0a235c3c4829b23163c8a08ac1150d460edc4998931022a08dc2b3846980661aa439c4115923e233c019893106b608dc8cf8fe7127e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a3451d88a5137a0e3c3918e8d04d627bc1788e7f07320b2c4038e2f1f5608943ab48a5826a349c6948f9f114a00cc5398a6f1fea29d2586c7991fce2922529c031107125b6869879994a62cac73283a902aa217c724896d0f3205043438eb31ed22c324b6cdc512da3bfa595ca5304fe2cac67c8e2f143247345cc4b2b9a4e34a46e28eff02b6135c0aa89a11c5e088c1c7496d820a087c10b8eb312da38ba593ca2b19f241a44f74b0d843238ba576cef51d552a0609b802494a70dac7468bb51afe2f1a1c7c23b1c9104ae095838e8143273450780a11489228e451830f1cfd1bde60c807d18510e3e1c7855720fe470478191031d322a0452986f6950347048818e9922362cfc706438f9ba60e3c52dcd271a522294554438f98920e3c59b48a58a2a1b848248fb51db2180c70f481f81c22aa2095c81f15da2a043c188a51d1a0dcc8a8812b14b52a065408aed84fa2072540c783114a3a341b9830322a204ac1d68bf5150d207e70e85572236420c88b916d0a06440c74c881f142609f473283ad00f636446f181131bba0a9c70281c1142e27c2509c0b91b8a00cc50983bf1bbd207e84191170a06440c74c84ed0aae15d48b6911b16562c9c391881f04fa39941d683a905c60cec03d8ca51b223bd40e78aec903f3a6454080b91b8a207c7328bf50d0201ec7468eab1dea0d2c5864e1d9696275a70acdd506020eb413f8e14994f329c4f84e1599da4064018851305aa0272588ca5500ca27ba52dd20d00f636444de806514a9284e50980a114b5207e01989cf13a62744588821f103d2fd61cd8bf496232c341df8b109697371c539438f86da0e3c7464b3f82c2378a529ca5314952cae5a18b3f16952c9e5938b2a9c1b274401983bf139d378e4df807d136d377e03e8a5697eb39fc08c8bf49baf0c0c1d3485f841a0844109885e9bab297c03e91769ba7275c6e38ecc8a7f15847fa8ced0a7e00c40424dc780fa297a540ca83150a0efc5404db5867e272a3f6c209131e16c43f646f78dee2cca6d2c351213536864f280651481366e45e87f51131360672481411d6535fe1a5835117d934f63bd892e94f3124469e8a789afb19346eb4d7186c2229c0588fe2850f09fc1434d6b87fe396a42fceb310be37126b3cd691cb60fec72c4d618c863b826adca1904da27ba57fc2f315fd079624081e4956700f455942db8bae0b6a260c02d098110ee608843a97bb1dcc5ee4d598b424952451c375114523263b588c8981315346044cfb89e633ea2aec4dd0ab9353e0de8e549a1b0ee468649a3804e268a447c029111d14be01e9014811b14bc04641858fbe06126a4c4371ff9351e64380c68cf306f433c47178e521c5a054cc11015112f628084bc98131db46044d438b4e3e9267ac22b19e934d623f8d3494cb05e45324d3d89ca1b8c86048b388c208c449f477d8c9a1df445946e585263d8a1f5c5650dca0faa658c431196134362c385971a19325e1dc83bb192d34ee73e8e39045636ca69cd1c1006532c623f90a88f1b1e346584c4986da2c5c7464c27984e1d8c6244d3384a2196a5fac07b1b212f6e326877d23c9130e32684c31a652e1e5ed8bf5031a2e1a69bd1d713252f5e5eb8bf3031a2e0a5b3c47502151e3617382f116cd100e278847f080514b6296853f0f1934c61ca8e728dbf3f4c91046dd8dbe1b745ad4d2f86860d145894b0786862c1a695c34306822ee2691c341067e2fb2686c289077645040854d0187b611fc6da45a98c0616a267bce9b1bf606c47124cf38a2216a25dac343067e2efa583c37506822ed45834b29867a0b72593cb27077e2ca219ec4eb1ede0cf2672d1e514fe22ea1b4c3691fdd336e83584b4999b1b841b180ff060a3ea259fc3bf167d0dfe746837f1cfd332e50d826d13e100360f7800d1e4532fe6d78fcb1c6d32c656182e5152d0af67278e57057a383a09fc13f015a0092650c73102fa13325eac1ab1bf522fe1f3865a889b10c432691e51176113445f462b8db618aa3a3c5290a761d1a3adc1330e460d343ad4523891a2e7c6ac8bd48303148c1838357030104ae3c0812a8e2b0c14370871482570c3428a894d0255327e1a590b0992f11ec0854c9180f63602645c2591e69023e047832289771eac25d469785a21a5a1e4ce81079131e66c88e0503923aaa63bc6b50e893186083815698ab27c43b38c4a984b309c6124c538ec22de2627c7690ece2f924a2c7691289312e5bd876516f11b9e36a8ee28d2f1a5c3734c2f8092174c8c84c2d9c8e087c6d64c2b8bc63202608c3b9077611cc0854621810e3dac310874897ff25942114bfd8e161812495c54b12552f7e0bc82891db52d5601785b31ef91aee34585dd0d1d15662ac87250d761d1a144c65902160a22452cb55114a0d2c5894bdd8d8a453a5ecc26703e52f5629d91df20b12f4e10b8e0a96c716ec2e091b496c314544a686b51a861c525aac8a516592d4e87f842c967717ec35a4b398b02425259ac27f07452cbe09380f90d3506060c080ff1df60a346d24aeb83ee46c229ec2af0d36052c00b853c95d32bac5744b2596462d4c1a48b5496470d2c1a88b6090670c341d6475b88e611d4324809f10661d6a581c34118ed2b160aa908493ab153438f876305ea1b4c354906511e5228e4ea88a305e20b945624b018ac23b8257fc26d0731) (ReplayFast.packedGroup 6 0x371475986f91c5d086e7588e051cca070423387c50fce1f0c78d803d0436392410484c521ae371210dc03d07a2156c0438e651a4e34a424e8687236a11b432c8edb1b8a0c8c746821b04e10b960038e051cca070475884670f961e843e287e704760b9472486671d66084c13842e59cca070423387c50fce1f0c3e986671d66255471784a71fae371211dce651d4604144ad40699d6238142d68d9100d23a8c172846704761f0c3e6852f007a213c43f88511d561afc724832507de49243378eb2864b3a8c2b49093093a3ad4337845d1dae3acc2a487330b9a492476a85f309ee08a437588b685cb1a0463c423b9d323a8c6c885ad02da1f3442886810cde3aac75983fd249101a67028d911a4e34a423e823b1d3200f40348c79035e07148058417081238bc73f8cb90bc6157444b82d113421e4c13d83d680d311f42d68d91004e119c3e587cd0f42214417285810b723aac1ff8d4f0bea01a471785cd008a3e0c75942e5807a364486e8f3d07de14140348045008e01246e28e2f1eca090c7ca91a8847738142d68d91004e447c44741d7a3d63acc11d82710fd21f944378f1b03ae15ec2be85f484770844106823b1b890b0e2e08203062507561fc83c483a700d47ee417d8b7e4372082c3ff07f63aac8058e98814b1c0c7de4007800e446c2ab80a5101601ec6c8810502fa074c73289dd0382073c7028f1f1d55074e0e9867b2059074e0be820b2236155c405807b1b220c4475889dd03a638bc1218241048a08e46e283291d663924040860903b61f8443f81d51e22149c74c85511d6a3f54257826b854237720eace0518f216b4340900b0c623a8c2238e9883a706bc0de8e051e423aaa0bec20b2236155c405807b1b220c4413d81dd1cca39240be81d303821c1c70241d39e521f4c78d916f03a607546e280050afa18440c98eb304770974717417d9c92399488d8557101601ec6c8813b06223ac4104887302ea1eac3ed8f1b1d323c4c3f2888f1d46124c0858271036a072c0e78e2f1cfe3aac2f185bb05363be2082c0072236155c405807b1b2204140be8e65047627720bed11b0aae202c03d82810f06445c7ae91c10aea440c26b86811d322e847558a131dea273a082c0072236155c052880b00f636440828e6502fa08ee6938d29038206d40e581cf1c0a38bc73f8eab0672178c2dd82cf05a21814286833c82fb02940be800683d3155c4058493236a2d8c2bb86bb0c0905f60be911b0aae202c03d8d9123823c0c8b689f11faa27a44f389f3031b34d44f54105840a446c2ab880b00f604140fb82011b22381463c81af038a38bc73f833908ca3f0a082c1f704023ac4724827f2236155c405807b1b220c4470284670f863c6c0ec80811b8a3c0c2ba916d020a02e47c588a2825738bc304893e800f04ac0528f8b025602940038c6b14920d9c74683411455001e09580a5000e0d6c51c91a318be056c13f84c121720a743d6852923622adc0418c651541001e524812b014a001c6ad8e6505020ebc6858d5b1a4e34a4260878d0a2226847178d2b0732201c7d58a19145606341e58b8e800f029418888a31ab63994140810d01c237740fb8201040a39247028eb110c600ac3e187c91e361ea400381d8825704ac05241698bb601340c9412b827634a409581691552275c11d83631d1a321c13583050a2a412438d894d0bfe07a211dc16913ae2d2c5548a2b149227bc172830b1cfd04ae6938d2902d22aa409589d706e203fc5a58325060a14541468b2882d305a44eb83ad06122d2a0b4c23b02d109ae1a286f6847709ec502416b8bf224aa0b4c16902560cec554813b1a4e34a47cf816b14b63b346e38b37169229bc5a785610e5240144c490e282d705a41b8812a82d3275c0b483571bae38520b4ca1913ae05a45938dc482d3349c69481511d1a27bc5a58a2b0736063473f8e2f05d6268428a89bc82573a340958d2f199104ae6978b36814b04ac0a68135014a445c8168557223641fc26b85030926052c7648eff2206020c01c90cd013a36440b4820b04be091c12c8eb31cca38bc4aa81b5247105a60a58039219a364474c8d271a5246a402280591c5e05a40b58e65197a06d41538e050fda02f43398aec82d7364474c86810cde08ec7558eb31c923bd42d2867882d336440828e65036a05aa082cd9104fe1a041008da118f22a3a052c12b04d631fc135812b026a34943cc8e6502d21f046918e8d020a029405880ab04a6042c724839314be28ec4818a2b137a299c391904b0db603d421888bb117a1fd464a82c314ea0c7c2a78844820b1f04691879918d6082c6e28a3b145626f482580f505ce22f43fa8eff1be2041426089bd14560b9c73f8e65071e36440da89ee871f228c0398097071d1f066358a4882d304ac1358135029a043484390ef1f3e096405280b10156097c1298e2f02163acc724816f0bae1844452890514be240c515803302d2152c7cc87c12326158453a86a71f352296095826b041622ac524479984fa1e641238e8d1a4629223ccc27b04fa082c6e290ef1492348c451878d1d1a39fc1208e2f071e13064de807b162236421c7c6e907de180c7558d431c0a3c4415482a705363a6475a8ddd1ce21a4c260426b82561e641358e6512da2c345da8e8d197a0b2c50c8e2f043208346c0426b82561e6450c8b0d176a)) (q (ReplayFast.packedGroup 6 0x1afc72480c10cc6169c7518dc5002a349c6948eb308c208ac76a888510de03bc0e381b100ee1a7473f8e2f0a26047408840ef8b9a17d41f782d4818319ec034c70700d101ae73292331c9101a6002806b1d4600c4034809d010602245d289ff090242bc5004069800a01ac7518e051cca00c40ff80911c9201a475581c30b4e04141f780c11d320edc18c85bf0b1e04840778e2e8243070c106812081df05dc0298ef101de052a090c5a70ba62584435886d0fa61f140c980011d8d0306732802f0182083442f820f211638bc74682cb197904162d381c300623d6c8c18e99005e0fe43e383a101821f34256820f10a2308c8458a6f0bed01a60ff8e4923aa3a64034865d1d6501a60188d271a52084c0348411084203040df81ab1cfe38bc3ef8fb909d503063e380bd8f8a495a034c03100f206ac03440798f8e1f0c78d8f6719663712035ce051cca00c42b480790ff601aa03cc56903fe01ae72480790ce63aac2d381c300d60fbc20a92491d3221b43e287c680d7084c3398eab038612747ad845d1d323b5442487c6800b1c1c0608eab18f201ac7518d91000a08146938d291dda004405e8427007a16fc285858f010a0f9c30a90590c8d030633a800480d719ec002c7071b22399470281c1004e349c694806b1d46001475583ff0b4e30bc71781770182109c1db803d063216fc285855b07ce0f941f48ef10c2e16742ac864701220fc46448699107d03067558e651b223a8c70281c1017b0ffc4f340059cca381405e83ef0382009c32e8eb313ba07fc724821323d609c4002921a817b39947518e052016041432e8e991d6616cc0e091f5017a27f43e1800503fe3c6c4b58e4880d736447328e050382009c3398eab0b4e01ac1f78ec70b4e07043e68851249201e63308eb280d738142d38d911cca07043308eb302fa3a6477a924910da1f140b64009801200c4035807904023c7404e8f111d6a0b5434e8e9907de04340708ddd095e2194016881280f300c47588d271a52381403c80c11d56071c0d88e7f1c5e3ee489980530242044617e8792818338140608ea30b5a475474c802f088e04441f7873a8223475474c844700621afc724860f196619a46e2863117823aca060c0311a4e34a43408eab038e06c408840799d6216b403c8ea306e23aac06083ef0d0a1474717896110da1f140bf40c19d563ac401886bf1c92183c3428cb30a3a0c946e2407980621afc72485ad0c1e1a04755807907de105474c866f02da3acc3e68851249101e63408eab00621afc724866f1d66173465980771b8a014c7a28e2e80d700240188eb1000e15a4732806b00f20304751812b1d5606dc0e68e2f1cfe014c1548eb500e63fe408f8a8d04763772095c03123aa0cdc74c81fb0b56111c724860f0c6221d443c8f1b1e2613146e28cb310720fbc07083c5005a3772060c0311a4e34a43658e4901823aac0db81cd022338bc73f8053018b3ee403b840f083a3fc2060c60f083e250c24e8cb300a6199c22e8dc51c5e3acc262880505b501e62b480790d1e3a8c1b88eb080f3399401886cb1c9201e41f7841f05ca3aac6e2808103ad01e601886cb1c923994758849d08ba074c6e28079098a3aac34387db0caa19643c580c480f30cdc4a1866703f6014c7598a71025501ae73280091a4e34a4702806b037e070c0d58e7f1d5638bc02982150fbe0b3c7e0803105fa01e2035ceb11c0a0024003806b01823ac4702806b07de3a8c0888e9923aa1a3a088c4470a5503061f785ad1a4a11f420a841f1d323aac017816d07421f243e684ef0ce21ea443f885110aa21642fa85f710a615f42e785d10c5e21041bc88f302220304068406b9d6201ac751868f06e3475474c844713d101ae2b4849d1d6200c47328e0508ba01ac34386550cb246dc1b88e99140601ea1b8cdc51d563994702816d0f861f4c062c967254a38ba035d1d50cce3a64759816d0c121f0c42782db00d3339c71740099b2201a401d806b04023c847558371037a074478e8f111e4638bc73f8eb51d32160478c829b054e0ec40148b591c9239c46ee8dc502e2020406285a3008e00221b8c20113b90c964c88e2e80d701a46c880071cca01ac0e781cb1d5639fc2dd82a7055216f46ee8eb51e2e08ee4b48e9880d715a4035868f1d623aac2d08e6504760fbc1728dc518e226547178e49010e07ec89e8eb324923d1c25342e59d623aac2d08e650076020c04e81fb1c92183c1728e2f0df21a1a172c20d0ba617d442887d48477399475891b705c901ae732803b1d6201ac192823b1b890c96041803b013a07ec7248ea31cca1a2c12e89e91c5e120410689eb0cb2277a10dc447149d01ae732803b1b2215a42978e99005201ac1f783251b8a49fc3ce8f1b098a086a192c5691b2201ac1f7852f1d3200a401d80830cce3acc1928e2f0bc63cd417b83bb1946042a192c0490f9e255217bc17500b22a04615406b80d60b966e2803b0477265410dc6cb1c9101ae2dd803b02ea020c24e8667013a1174759860900d638bc2f1805918561814645813705ee0bfc012837f127901ae4aa8caf05b501a66c88eb1000e38140348e650436009c0e084670f961e841f785ad00d6059c845421b9b223ac4702800700d239940e084670f8a1f9c3e688510f961e842d680270ad208ec1728eab04363bd493f924912c2) (ReplayFast.packedGroup 6 0x19c3e687c510fe1f9c034811c82570ce416885e3034a017402f80030256181438583030e8a04b64f2876313e504ae24d841b046e2f347df411d9cbe398473186090e6a18ba033cdbf023a1cd46e140458bc60694022852f000a05b43e587a1004e019a090c9931fae383c6f08e290223119c3e287e7072e09da033c11100cd04666f48df91c0237d46d48029094e011c3f4879f2475044608881191b6504766e08bb71b7d00160138e931cea39642d680048223041408c8e4e820b05b43e287e70b66009c253908b072a39f2034c4a71d120e148454005872a422a001c0690006198c002407f89d601ae0188fb8801347cc0d2400580d2000c0028eb100fe3aac2d0843f01de39240b8860f020a381410080091e3a3c4475a8e99076204446c8851d1c5e174c03541119e223a640de81d1173a38bc73f880d110e0a9c14d879b1bba39c418e828a801304147028201007603bc724860f0b4210fc0048d910a3a38bc78885d31d320444140866f1d460fe47e68dc5073e394441c411184023c4474c8f1d1d6a147471780ef1c92082c12582491b8a020454587d10fb2203c0ed87b704d60c72004c1051c0a080421f81111c5e19bc7518d4f10da203c5ce80088223018c12285e7034a3c440228e991dea2e7401487a2820b03bc724860f087e04146c8851d1c5e06c40778e490c1e1684318923d10f104162d0843f23de268a077c23f0c3e01d203fc0690cd2000a034c0690e0e01a40028e0501de3aac03f8e2f08aa115c0828ea31d3220541fc887112c104162d3843f08aa115c7518e99005e075203fceb301de3aac2e68e050b4e01a40018005087e01fc724845508ae3a8c74c802f07f20f144068815109e21c467a85f51b8a041463c407f80fe01a2077c0690cea000a03fc003047221ea035c1bb1cfe0a9c14d806b1bb901a67598eb10c12000c002843f00d23aac2e68d5910ea21e478d884f1e2603bc0888d91006a047471781211c9229c47b389990c9e371403f845d009e09a48d44121957207d42e285c713ba3ad474c81bb0f6e39fc1538ddc823b00d46938d291e32014c7248f671b8a2d64121883900ee4a8407f85131edd04460778eb3000a10fc6ac88791e262e7474c800304023c42077ceb3000a10fc6ac88791e1a21d478d87d3000638144d18d9101de39247b38dc5020a38bc0d88ce8820b090c02791a9091232ca077c005087e356443c8f0d1c0a268c6c8886f10ea1f4c0bc80ef1c5e06c44b084cb248a05b41f7802b1b8a3a640438ddd009e0edc7cc90d081df38144d18d91000608e42ca807583ee44da034c0031e4201a2035ce710f6e1a4c89f40699d623acc001800500d2364470285ad0c1210fc0358e4900ea37147848f6680eb16b465983ef08323a6492a802f0fae0f12035ce050b5a182421f8d271a5207dc043855f025a082c11e82391b8a38bc2eb86811d4649542308fbb10e901a670285ad1d66000c0348e4900d638bc5388049035e175c2a9819280d7009c2d68f6506fa3712034c00303ee01a471781af13b901a6043800303ee001411c89dd03d60ce40e28e7f05960b246cf400380d21c1c00140699c0a39940348eab038601d47518003000a10fc035406980061974034407988b211447b583230c3205e443d80870062115c2da807904ce013c0a28f5719aa1cac2f08d490f4901e62da817910f6014c10a8fd701dd01a6001870700ea3a8c0018e65000a10fc70280691d56070c035c45711ce3a62034ce051cca3acc03c8dc500d23db471740699cca381403c8dc5000616d475980690bc60854952810500d609940df82cb1cfd0416034805302ee01d4608800301df00c47b581450e7101e67328eb3000601a4002843f01de38bc0d58457020a3a64724852b07de01e2082c1ff13b903be03a8c11000601a40028d271a5208540bb8031010632cc0848411084213ac31b86e30c0101d6077800280133c4474c40038006002434740038012000c03480051d6201d475540c38b8a0a2203ac5a11cca10fc0618e2f036e174c03a8e4903f62772061c03500a6125c03b400980d2000c004833680eb183c10691550fa9000e00180750d1d000e7588e65000a38142d6843f018638bc0d581051d6604446e2811d1c92183c106863110ea21e478d8f0d02e6000c265411d80120c52088c217102e09c479b8578820b06ac2d69255043221d443c87d31e1a48d400084ca81873ac47328e050b5a01a4002843f0bc64a94061825d04a23714724860f1e121312061c68b00eb3ac47328e050b5a01a4002843f1a4a00c42298e99005e041475581c3099614ac1e487c30f921f341f787d30f5221fc4288d590af218cc3188eb30be61534307860b0c1a392439f846f115a22d46e28847107a259c1e38e2f01860344029810d00e90416702802f1d6239942d685ed018238bc0d584cb0a560f243e187cd09e21f4c43f92551d661ffc23e80631a4a021c2378dc5042e012c7038169031e1764202881b10820b0415f8e8d106239c2060c053128501a6060870700d103be22a800481830304004868f1e3e01a2060ceb100d236447328005087e114c74c85ab00123c7c75581cf1dea21f45ce4069801238147328d9103822772004c09b0009001e20987aa800b001c004800500d203041618e04818301a410280050062027433a8eab0106))) (q (q (ReplayFast.packedGroup 6 0xaa43a281490d9605d42f185bb1e3e18941538f17012a16f40528ced06120bec30283390d16126c13283611a1e45da052c74502d20e140198cc105960294187911b123905a63a28169059602940c7ca4d03171d7c52541839b7e36e46d38dc31b6205ce39a85ae828b00ec3658149018205440b98375028a3c6c3f28272828b05140e58e7d1c723d9c6d94173872e05240ba8c970bc616ec022868b00761b2c06085bb0bc614bc0b9803b0d96180c25f8273148600cc52087e5077e3c6c7498db9098a38fa0bfcd8b0e6a363a0b9c605093624c20b7c7ef179505a60608265141d052601d8083013a05a43438059178a0bec0a44169875a05240a8c1511b12072c73c4151839e07346bc41498bc60bdc08583bb0b7607a4550860505b204ae3978906823f000400186870d163c7c01d80950b761b2c0ba85e30c4a047c1548745025630ac19c80c104ca05240a880a58bc61c3c052415186ea0c3c88d814f93e21db43b88b8e8293279467681550612181424d920e8257178c2ae82d105fe1ed208fcf1f0122178c01d86cb02560464645811f070a39ca095cf1f012200ec2dd86cb072a047c060839504de1fa43fc852f0bc60eb409541459aca362c2628d4a82572dcc09586e90c0a420c625412b96f60be430184bf16e236845bb83bf1b09047e2f18c8b05ee0e9449e41199b6639ec4ca8e38818330b410982111b81019e7218ea5132a36f2000c003020a019c08f8e5b0232397c73086091bd200040608e0f239e39748ea8e59019300bc22384a88183000c08c80311326021c08f8c1100ce337466f8de9000205e402980c100e601dc0128ef11cba144c7cc80c901f2071c3c982c91c9d047e08c80671bd200040958e0f239e06b472e8e4f1286013c08f412b80ce046466e8cdf1bd2000406080c51cba071c727411980ce35a40018067132637a400081af1c1e072472e81c51c9e04647eb8cdf0bc615746d7815d023b395c1d48151070e2732088cf9921f1019e00180bb013600040338111023a37848e781b31bfa37d4095804f12861a2a08ec00300ce04447008dff0c12326464d8001132603046fe85cd039a37d40628dfb023a36a410f84610c9e213c3f2839704e504760298031010e093c4a8807301a2165481081f28223000c0008993038606fc0d58111023a389c70d812b8d16047e4a1841f00aa01ec88d811f0243127469f847a823b030434340c580a600c406240c181821a2a088c1ab037e070c0188087009e32cc03981111c4e107c34541119fae25440688e790596421a033c00100ce38040e08d8c80cf019c34540bd817a354c0e78dfc817b070c0e08d8880cf000c000800513261a1c0338d53039637d408c811080cf000c343852f00ce00040028993038206fc6c58d851af200bc05e8119849a119205ecd4b0b5a360c1c28183043e053a033c001000a000c4c98087049e03444a88059034a041c2c581f306ca3b42002cba3038206ac6ae40018d1600140008d691cc237a40338daf0d0e14bc0608e5916aa383a033c001000a019c6b440018d16000c0828005000238046c681191b821a1c29780c11d2a38ac0b6821701790466002800100ce3632034cde51261000600180bb000a00046ff8d530c1201a46d48687043e030420f8de1127e117424e911b00f504463a88df680d3001400080671aa50006001800513260004034868681ab17342eb8e2680d314bc06a811100d236fc5aa8e9280d308642eb852f0b5a01a40b688171b7104467118dab02da087c3e287e70221035629780c11b0a352c0b6821f0f8a1f9c2e1826f1b060e5412684651af1000600080d4822f1d4474340d5800a362c033c04f12861a1a000c5ad000600144c986870a5e045c08c80d50416094c033806902da132c74180010b863cac91a40698c121f343e2887f0fce01a2033ce2300ce388208cc52f0b5a18242a181491b9a046448b40d58a5e025c4c9808702f204840b6811d0f9a21fc06a41219b0a388c3a6841f009e086486688df1f32464a08ec5ad0c1205b422481198f861f343e287d310fe1f9c3178735023208640c88f9b04dd04666ae841f1965045e7eb8686820b026c05d40d58b5a4952068c24f16d900160028686817f255410c9238804f111c72c40058d16000c00281051cc2175c72f86090a5e39641d88de90b5a009c0c5816f1326035448b8bb7032a393c3e187c90e6a0ae415d82bd0afe1ea47318e4d0d220a941908dd10532045c05f80d0820b00142978105000504461cb827481ab14bc0828de91cb2397c7308027122e16b41d886090f921f344348bb70f5221fc3488731023a16dc38586d1055612b406a8dd0820b04147568dff12aa009c7ac8916820b04446fc8e010b5618244aa82190fa21f4c43087e500d318bc3b1826e808b41647df4005800604840028e0f1bc238a47158dab08ce3ccc25340058a5e000c4c985e3008a082c12680051bd237fc6fc8e011b5204646fb82710c1216ac01483850fd23ce43cf873524fe380c1f785b717f900161058027000a245c3e687c510fe1f9c1388e5900d216cc2db811c80d3178c66f8e5f19ba39842ae8bb70e6a398c38586050d2e1032002c069000a041473087511cad01a66dc8daf1b8236dc033c16d1e66170a022c0451bd238049168da8808b000c013804508ca04ac2cf85b723ea) (ReplayFast.packedGroup 6 0x39740348cdd19be08443f8893115ea1d142b081491de6171401d8e4f0c4e3c8c2e585e70caa026c70781bb0051084e03482110bba16ec022406980d2030a014ce5f0b423794061849d07de17d443688610ac237943988e5f1dae00a471b421182ea05e44c940c39326187c69b406d8d6e3dd2030c001000601842b087490e4a1d1403680c3042106ae10981ab036e37f2109cde10386389a061c1750185084603686590216195c2b087490c361d144c981790c4d01b63a285610e92186c6f28d3715ea01b20f0cc4f03c1083678f8f2306121b1c38941f59c4a111c71141eb880e1c62021c5c7008507a650e87611431074e4e087611379064628881908317074c1df8c2480c3018440e818a839f05d47e2403f86ae042414b803e839b347468a84471a2106fe37082ff1f0d06e601d81751dd23d3c4924191832225320ccc5670a41062e030903b031506461549030831702fc0014183a13e3bfa0a7c1fb23a102fe1cb80678d9e2932030c0610006019c41281b280cf425c498406180ce02fc0008003029e19640c18061014a06ca030c10b02ea000401d818b0aae445c26984d7075a01841d4418b8366000a0c1c003000202fc0338183029f053c347818b1a820644052814524b604620c8c03b02ea06cc2ab91170926134c26b83ad0752042c030c88700c1062e80b8135075a06cc2ab87ea829f053c84181b2823304646d6820d1b55060e12f83a8823308445e94067817e000400189310aae446c405807b029e1a3c249810b0232060c0018931223601ec3d58175007647046a08067061e0aa4153818b025a06440df418b8216155c0cc90f6830705d412e825f0076020c04e8183061e04240c3829b05c21b8c144418382a206540c54119800624c400080bf0aae202c0a7868f092600040a780031262446c03d87ab1a8204640dc8067061e0aa4153829b0306434c1b780a1070a332c74286ed1d1506e601d810b0aae05d412e8083202e04d488b909f0296135476482a705420b741b541199262155c09d81b901721fac033c1510232019c1ca86f116f506e6498911b1f160c3c0a8839703172df43af8b7a829f17742dd860480c30a9c03090f68283050430f85b1202502fe00080031326021c05f81b3023f187c2b18557222e133c7ae83a9087a09547f08323131d034e183920e817f24c488d80d3061e155c40591c100f6264c05f858d017a04b205fc1370aae202c8e09103223601ec2b1808702f240b433384930b92042c05f811f056a03a408480252082133c26984d500c20b840478140823f0a341488bde81a724c42ab880b2382446c03d8993010e187c32480490d1e02f4249843d017e034c3518b390cb609540ca8b7316ee2dc45bd8a9516e9034e2ab8087056e0ac40a380db1062410426a84d708860b7c193869f053102fe30f85e71a650126333902c805b07440dd8d691c1e00d45f5402983f61882003c2a7005a0aa478b8e588003000434381db0d0e0124000868b0052397c00180bf1c9e40ec1d6800680ab073c0e640078d0e1a2c01d8f1f187602440fd8e370c06127422e81750b7601546b481cb000e39642fd8e6101a606e40a78e0e81a7047c06987691705053e66f814f1b5e320417b871b11261cbc493414f808e028a069c11f184e0efc60b8b7e817f14bc05f404980021a1c0ed80010d0e1a2c0148e5f000601240698413017d034e00187ab017f3964016c2a7005a3742024c3ad0d0e00040ed80010d1600a40018049054e37440a481d70936446c3d5807b1cb2138c1548d691faa12bc731402d8b5600b4154829b1cc6034c72640498d0e16ec3458e5f1c9e02fc24d911b0c0a01ec2f18d691c1e06e47308e0f0bae01243d58e590b5600ec3658e37044a064c3e888611dae1d8c0c540bf8d0e16ec3458e5f1cc218240ba89310e6215843a48f1f0a5e1c9439381fb1cb202fc24e8e370b56181422e8ed70b96178c43a8e0f109e089432740b5829e2de40a78b7d0ed62dea022c9310fe2011202bc0b500ae3cfa021c043097e0f52014c02900021a1c0edc09b1e3d075e498800281a3022c06841d59f720eb20e9cc17182901567ee8c9700ee01ec02a911b0a2a0c2c24e84390dbd073e3b487631881073660e87611831072e283855b097507064f8876513dd06fe6c2817f184506d64f589b900ca29420d9cd0f14da29da0cac3851a6100a60148686814b446c841807a805300a4052868a824301dc03d8515145102964a1841f00aa013c03d911b01c20482036c2ad1ea500a60528001000601b401481911b1206dc6ae4191839e06d4713402980060004052806d007600a418b868a80af015c05a4029805235746c281b31af20aa4153829b02d305fc6c78d4d0b5e35da014c1b5039638a47118e1b005216ac15482a7053638b46e78e1901a712bc39a80d282930aa43a2414597d2334c5f3406d8d0e01b42dd82a9054e3c5c0a283090e8a27c43af89f2828b1d143458397023f2dcc08f8b7c80db1a1c1d6806c817f1244085860080db02fc2f68175127a2dcc345852f023e2df43a28c3b1f7e1c9436686a30e4e312c3008b7709262dc40368b74823f047c5bd8603097e2dc45bb8761077e2de46c2911b1b422a3a08fc76b16f2124c24d8ba716ea2dc469a8b76817f0e546bc8e7d017e386a052c687000200ec08f8003028a)) (q (ReplayFast.packedGroup 6 0x38a40d8901e816b169c0e487dd1345028e05a8f81039208ac6c580611b7d00ae000827f0086000c0038685014600ac06a802f008103766b28f671a950356048809704fe03549509049226503560208047046e035428880dd2092068c08fc30b129903760bb8c9703062aa206ac49d0aca01a4824851514061e544d08535007901a60e9806500b7305c52a4049971e1da45be40479aca36341158d4a808305bc3b1876917cd00ae003868500c21ba4048809704fe04ac06e804900560fbc24885112352016c214823710ee03540df836b022e16842f8886d10c2011c034804123561a9208bcdfd1b1206bc71340698e6a05fc70181c91d5100ae44a812b00d208dc08e8055022e00ac25f802c823b3a446c281bd1c45045e3b180668093012c80f80490ea221da025c117009638ac1108e46822f38f474482251c4103760bb80c399f2016454040a3800209fc0eb4069a1ba12741e88ab30b12156c554813f026a03740a54061996612447a7405f9c4e37840e38e1a809708bc1148e0a80933a1471081bd1b05011e304862f111216b46fe40438006012c000403d88f624dc24e402d83160efc61340078d02001c7568e9d1bfe00f47228611005a09fc13e84e11a8a38a411280431b7e11844598941035a362c73d8031060e01ca021c27f09c209f47568a9d02aa045a016ce450c221a0474e8d1f1a3a00b4105827b09c2010c71480471b7e11844598941035a362c73d803100ee1044210806b030a13aa023c247022d010e1208116805b0a043408e9d1a3e347404b80431c5208947c0901f0c0606bc0d68d8b005a39ea021cf650bc64a946df8d8b008e1184051403d800e37fc3408e9d1d5a021c0fb86bf09c200c401e8d8b1d260fec021827d10ce01d431c86231c52181c03081af116636fa021cd8b1bfe012411c8e29035e24c430189e6800f251c00340298ad62862003c03f0502012c04b80910d0224c402a85fb0c06402c0e6800703ea00a42238df91d2a344c71f8225203e06bc0d68d851cea00b603d80770e061c3c51440299a2e00b4381870f0e1600a457d807a800f24c4608817716b20ce495281a50dc2042400b805f0876001c2238e951c7e36e41158a14800f24c468b804309d605bc3878709000d018654c80b308e6139c7ec404b83ee02ea024c1f7050100be0178e2b1c1608ac6d540439d3e390411582251b763d94712402f805e26041128dc0805b3a7c7208e771c4a1ddc016403f84f602ea017ce47046236b2016c225203d00a674f8e411b0e37ec7508225035e1cd45af40079d3e0e2c7208dbb1bf63a8473b822b0e6a07145af40018052001c0308003000201243478499042215543a480490d1e124c0858e5d206a1ca43a2802d0b8a41642f386c50f56396472e911b029201ec7278d6909461bc4255402d805e030a014c0070aae3c0c003911b00521a3c24c849b00c2397472f8001000600fc01787ab1cb247040218e630552393c378802d17162e141df8b8080871bb439a811d123e310a017c20b1cbe16844c98de904a2095c8e091031c1e36bc72c91cf0ba6012c01783f7032500fe88d85570932124c24d8e5f007e1eac72c807b1ad20ff40348043023b1bb439a8c3880d3140c25d40439cc6164459c865a807f264c043811f004d00a60008049000d009e0c787671235001e01f80030002018401480271cbe084432b86590ca6001c347810b039e000c73187350e2600ec72e85a102161ba466e8cdf00860fbc28884970e221b2c2728fd31c6e171c0b8860f1cb210a41d880c51c1e174c2f8886b10da15fc407869310ca393414e8dd08087010c72c82a7053637442d78e4c807f00a440e80030002018401480071876009c3478e5f020a053c71b860f007639742d086e9007e0fbc28881910922196c2c18f23012206fc25f8bbb151a383c0dc85d31b5e17c478a8880807f01540958043093a072c72c86550ca2062c0e78c271cc60efc39a802b982e30da003c00300020184014802700560184003402b80c200043338e5b1cbe00a400180270c06010c72c84471876076c02a4027932600ac1288e0f04ae36bc02582550416397c6f485ad0c3e1ba410886570cb2042c63b803f1cba0ea4013403fa39e3d82013c6590216195c12a80870c3e17fc33386030b3a396c013803f013607c201fc13b1dee0a54196402780aa402c013402b9326474404d809701863794043861f1cbe084401591a3007e39741d68303061a2eec70791cf241d00fe2ee85ff0cce01a4358859d007e2eec7078b870ec22f5a015c99323a2026c04b80c31bca397c6f485ad0dd201540348e5d0d1e04b408e8e0f239e174c2f9886d0f8a3b1c0b689a3005639646b48dd1082a252208ec25d1776221c6d7902b023904b672e8e4f038e04b2034c5ff0cce180c72d83d3004d01160d78d688053000c10880010052195c3298659021606cc3138744800f397c00380028053000c00080610052084c72f8e5d0b42011466e8cdf042a38dc0348daf03662bd43a285610e921c940a485c51de6393c3788c5d18ea383a034ce5d236a01a41d689f105521bb47314215829e0112109c0610002000c01480451cbe001e1d681db0b76001a022c0c31bca06ca014c003042200040148657008a145c498402980c20004014800280d309747a78e0f037a35a2014c2130d1e) (ReplayFast.packedGroup 6 0x1ae043900c800b01ac0698005000600043398c11155e037630180010ce616d430c81790092190444f818b16e606142278b771d1e2dc2069c675000102267b586c910f501ae000867500d62abc001406b800219d40028c5480c31da4539404b8c0601da022c5610109000e001803d8e0e0002014cc1508fe307a001c00300520004017c643046d00a60018029005e00044ef80ef046e1904030402f805e000c01482610416055406983ac805300bc00180010cf600a413e89de805301ac01e401181260442001c00302fe001401780dd005e000400881b280070004001802e8023190431a86430c76000c95d800502fe004477684e1006215847788077230617f4300808920b23f92001c6750cf609f40018cf70736012c014402f805e01120c2cc550316180c5bc8b73090a2dc2022c18f009101062b08184805f00bc022818f0082064413680668323383c71b82251cc1063e0b98000831731542b0894503090116022816c830b17ec59d90aa808b00bc000817f0ce6011472d8bd51c4905fe0d58e0f239e3972022c02f0176098c000864502e611f40bf868c800b01140028e0e82ff24c43018cb302fa016c0028d6682e7190c05d402f800200bc0b8c205050105be35a90aa805f00bc0b6827b000219d41258042805f00bc0b7817080ff01fc6d5417180020104321828082df000433a816f1b5636a46de81b102d905be0a8816d93ca1da44f74151800219d433d8043006233dc0b6846104f615ac481815114cd05b67158ea7036238020a8c43b1a0e007404e40c1818232fa0a4c1511cba393c0e88d68817b02f46f48d690392397200fc14f0596007a06ac0d50e29001e0038d86825b24c4215805a8233412432581a8800f352c6b28d89000e36344028cf4822f01446aa4105842e3cb44b340ef82322bf206ec603106601ea06ac6fb0e1220440904045800a01146f440c394961d9452440b58a2210ac7ca88be81031c64288807a80bf00c4673403d9c4a39041128e9e8077016454c400380be045c73c81ad1bf9000600081050005007e05a8ea71b7a08cc742400781ba3632000c0010006251c003400980123a441ff8d8480130fe41fd8d88800f007c0018001000e002433482010076091401e8f1d12620bfc389403b8006007c000800700120004100803b1e223c74334800309c224c40248713054e0a6c185807301a9007e0018001128e000c000801f000d01fe6de81b11b5101ae2b589ee807f3a6c6fd81c91b0d007e00486691262012400f851d048a2eec17f814e803f002402489310dd203bc334866f007e0104021803100d61c4c00f839f1a1620e200fcca902da007c2d381b10186382c7148dab1c5a020439a8ed710ea21e478d889103b21abc1888e19058e0daa035c049008600c4498806b073e20e40b7813502590126024876318a501ae020893100aa32a40b6807f046e045c0d8870d0dfa01ac65b8e29196a07d4275840b111501fe021823680132bd43a28561240a002200fc01f1b5608846d6401f845a089c70540098ac21d2429885370e8a002413f827d09c2496413f86690d8a138400f80310a7e01ca00fc043038100262b087490c3614ec337801f04f6002400f809704f615843a2866900fe1b140a4416f996633cc7a7414998aa010c1cf8fff107101fe00f827b01de15846f28af50cd205bc0b8807f0292030c591870515d1030e6db8e21044638f203fc0ef0cd2010c03f8ca902da06c48e38e0a80ff1d1436087490c3614c429b8af511be030c26d8c770bca05cc386807e82e7355c5b0807a82e3379457a836b18c20dba0b7cc5503c2010c654811702da01ac0d88e0b1b56089c710815706dd05b66f38de1044636a208bc11700bd00262f380090cb5007e2b087490c361d141408eed0022195c31340078002001c3a28f1d0002000c4a3801e80c313840418a9d013a00e48ca401f800e0004001801f0d0a02ec13d85610e921c9c6f287450cfe025c04886c500c1053e0a78dfd1aa607446fa414f82da07140e38d8882932d5c3b48b5c8187258c3b4895280c31fc462a81e100c205dc0a780c3029105b673c81c91af105260f08149016a05a67538e43045636f20a7c5310a6e44cc95092a500a601dc07f841d0f4d05260bb87f103060dba030c04300c200ba00fc0010006001c05d827b0ac21d2439287270a7637943a28af5228631cc3408c1104f6158433f80970122053c3618b3b0c061bec3858fd10292007c656847309ce330c1b58158829311dc0178148829f0784017804b06d622540a582a5029e402416e414f9822139447d8473003d05264ab895d12be1efc4ac413f903e052a096cf9f0d4904763a28af52011045e0dd81b11be900f60d181a10b02002c7914007800e0004001820100761afc270809d010600f413e8f23041a16040d2802f028900f600380011e421a1400189310076080404e808901063c8478e8f110e260c2c34e803d09a613940f540d5823a05a406a81bd1d4a3aa46ed81731cdd03567148e2d1b9e05cc70c40b5816a07246c68d4b0466360a05ace011b5208cc6fb4043808625d2051c1a1034600543fe40078006000401f80068087045c0d881bd1aa5001e0018007017500ae186920e800f010c0018001000e1a1413f802b1d5a3a946ff8e450b9a028c37480b51b1601846df80d50456)))) (q (q (q (ReplayFast.packedGroup 6 0x1eec2318e66816f27040b38a4c816b28740588a6a81471c7c3b08d2100050226039807c80f30efc2a58078810f10c41ed847f1082208c225408589e21d2a040d039136501e61ed88a080e710c423f86d880db1d9c3b18ae680932c5c024406b81da00ca034c06915cd010e0b08ad680331d5c3ac871f0e461b6c5f7400b8016006c719400b9c66010c0058019009e060a034ca8900fa2b6202fd09f1d91017603287b280b7297452540559f121d0201bc0371399012634a8048809746745a9404998ce2c62023c6a900650116567899e80830d146da403f93fe0b5c4e2403d8cbe304201bc34d146100be36d90cb079500b627986a90a9a336a014c5571d92135c2b8401f8aae42642b8400d937e05844ec400988f211dc26985290ae1001e52b8065137d00166f189a68007153435484f3115d00060018005000e00041218171000e00040028003048601640c786630cf609fc5ac8cf90b02162c2f58647212202e405b810706be3dca002c0050006001c000801f0062020c0048a5302ee12540189215001a03fc06a9048801b294c0bb8495242a3204077864a800b000c0038059005200146a2818f007a02f40244005817600040038029000609643838005005a012449880bd0c06016c33986e10256066c0bb864516b605f46b3802f05920c14385870f001a22e4350402f832a019a016c003000a066c000802902ee00bc3f8802c805f000c002819b000205dc32086430c6a18ec7768078800b00043838003000e00a402c8bc5017a0012006c069001a3612016c6bd20a500a60018007003f0eb44b783a8801b00b402a4009a30624c2003c003000200240038053003e003495292a11a8a17ac014867b1262412403d802f00e500a6003800300120034950859500020b0c00f8053005205145c8827f006e034c433804b00e500de0298d450a3a04440b492bf038e34ea014d2a50bd2014c6a292a106060464040401f8006001c02980090002003495292a11a8a17ac32086430cf60a04899805f1c12144c5ff400d8006001c0048001001a4a942f3801f257e0eb200fc0dd03c10036001800700a600249508d4500d9001e0c781b30052063c0048003000200dc33a867b046e07a4006828103f2080c003816903920442006c67504fe0034023816903921c1c088400d801a007c05140378052063c00480030002325c0bb823703d2030430c800d03c602f42f185b51a8a0ce4639818911f6005402e833d03e61c242ea4029831e06cc0008663000600245dd818f000219740148303029208da014c0010cc21974309818f001202d402d80bf1ad235ac72e40098006010403580090052047c49840298006011412281770012325c0298001008219ec13d863b0c8244cc02f80310a263bc401484231f3e2592014c56102ee136426f85eb20b20212004c06b005224c400080450e0e19ec020806b0052012401f803708ae109c004805a806f01040148001008a1c1c33d806b00060904024803f0112053c102864709c2162c0d39049059e00da014c06b00c2000402286410ac218d431d800302ee1c1c33d806b048a325c020889f02de0c642f5842708f205b401f8009132e00a43b48a5480d709f4022404b86020e9a022c15d009624c402080010e0e000c0bb815d0096315405e805320e200c40c28151230618ec32180450042021c394872520b243bc144819b0185012e0ae80410006000402580530e0e00c48388ce703aa05fc289868d08aa01ac132835d02e62e440a88793030b25c466e417f84b62f4435c415d8082000c025811f80a641c402990490a2a047c0d341519a36337c0e18c9a80db4124838404b8082000438380bd031e08da016c02d00b501060a880610006010402980310095010605d80010cea19cc00181770cba325c0a8804100ce180c02d85e30c8a07fc5ad86dd00aa05f41328d6702ba0e541658e7500da00b20aec05b178a002c88c80bf1acd010600180010cba325c020415182a206cc00086751039054600080030cea190c32084e115622f12096ca5712422982020c5b502ee18d402041119c0236a41158de681df014c28a89ec801b18640fe85c1001900a601484850902304a044c0010b7e0224004812c81bb21ec06040c386da0992044c4d309ca476a022c641008901ae0ff806a806f0574554402f8a2200dc2114003800202ec103800300021974331817f005e02ea03fc13517c501d61dc83bb16cd00160b980488007000438380050002022400184550d19010e00a91468007000c00080890c82191431e80050c3205e4021807500fe09f406e8fae80ff000404486410c8a0014024807f050101d603a89308113022400280c302fe2e4440e8048818700040018619011207e4323867b000a030c7f988b10002000c0fc8005008601ec16a830d1f5e01fc0244043800600040028619008601d402440c381862e4206ec0210d3a3f4c6e54089800202240008003000a037203fc003000247c40a8807e81bb190c035804302d901d613e8074818701ac021400580021c1c002406181861d9c03040d386ae0d740f6400580020014044c089000501e635a8ad0800b034c0028001000619cc60880dd03fe03bc0008675257618642da86470bf6062433a8673182201e2077c0010c3205e42da867318220102069c005000224c432186410006) (ReplayFast.packedGroup 6 0x282c1a58cfa8237001c13f802b01360c1c04b8089014a046c390812b0eba0ea40aa812f036629842ab8f5d20fe29a45d88a56825f00ac13f8007060e025c04480a502361d7c095ccfd03860b8c095411b9fce33f408d412b80660d2467d411b85c60642052c27f023e0d84025815b02ee05d40bc898d10721e5a044cfe7060e33f409a82e30112155c3c2814b18d60ea4065833b02362dbc62b8b6a81130dd44f1808912f225dc025812e811305b451e8033014626c2015c0a50056022405289f28113029413f800705c60c1c90785690aae3d7463e8785104a47041d4833b01122bcc67d8aee8113278c4f889e913d6279c0448032814b0c240958a770256276c09586d3030a1d740d985571eba31f45d68825208202948e08a6b14b2270453184ed1846440c03280f318c62eca0c2c007147e061417d8a2e830b0d3439186d30eaa22f44298c8314b241fc18381aa825704ac3af89d9038e026c095875f039104ae13f809b05f60c1c0e38007030a2764390813314c204ac45d91770aae3d743c291c114d229fc019418585f60c1c17181851392269c8b08349032e33ec35185ef0066187428289ce830b0bec183872105c60874369818507520dcc0e5807d19f634e452f41cb8e42152427c8163136e329466c85ed08fa120434686591371061617d83070f0a0e746e386d305c613e40b189af0352061465280f7117a00cc3fa85bd23920b120e4c75d036629842ab8f5d18fa47045348a5700e600ca0bfc0e31ee205fa0e3c007060e072451e875d238a155c7ae8c7d104a47042ba847d146628dc51a81c7006507261838007238628f44e5807d238a209451a41c787b617bc20041c598162cb403e8c0480571e0c01541c3831e286a0e0cb4f00fa31020d5c9c1034a29d20d0ccfb006506260d289c082ff04f4778414580023aaa097cc0b158e2fb40c48bbe823726c450f8a3d0312283205eca1d145e147c53b4007800e04ec0bf80bd02360d5c1ce8aa51bca0a9438b411b800e1ca405e813b053e0cb205ec13b000e1ca45808fcf073a07fc19740078356001a02ec4f30849001e0a280071fb2135c5d54007828a026c02e800713e61e0c4e1856913e21d7c50b405d8aae04ec0a5839b03ee0a741944007817a05142ab8007060e026c09d814b01962704171878313b629dc2b480f314c601f43ae908300ba2962003c007017b323c019408f80fa2ad2003c2fb034213d4086854d028a155c09d814b0196026c3c1856305c60a9c0df8b210f0a41fc7ae9117014a40b41d48007099e046c04787af041217e433984b5017a1cdc0978a2c837f1b4c1e141a185f612b40a2878305c62ea40c8419586aa33ea0c8c9c1034226fa0c2c9c119f626fa0a2c145032a241c0d3414583560c240c88357067606142af855b032a0b8c0d881bb028a29d40d9818a83772d345a78cfb169106e65718ae519f62b7a0c5c18b0375064618482fb0321066e5718a8700fa2b520c8c1850abe06540d8818520460a740cd8191032a07040df4191832a06148118283236206440fb83a883230b8c3ae81c50abe156c0a28355037206440ddcbf919f62fda0c2c195030a0d5c04d87ad0612032c17181b10386323c0dd81bf96262d340df8b4e837729d40a281b3037506c65c881b08387070c0e2c307150d070e06582e3028a0c1c6478ae515c61d7c0ddc18b03762fe20e0c1950eba06f604d810d1ba905165f28145105d06160c287ad0612032c0ca82e3191e0a7419481f707521d740de8a74837f062458f41bd821a45dc0ddc6d322ce00ca0c2c19503760c041818ae5150e2b8c3af81848377065417183070612323c55d8ae5150e2b0c5718adf069e33ea0dccc4100fa31320d8cca715e106b6531848514b106560ca81ab86b207748d88329053a1eb20d4c9a71f3a26ba0cac1950352244c0d341a9861206a40ca8fe7034e237c46b88e3031224320d4c19506123f9c62f82e319fa069c46f892312320d4467d8928834f025c7ec84e709ba135c7ed835b190e02440cc41a1935e26b4019835119f5065617d81a1032a06960b189da834306540d0419b83360ea20d0c3071381065618481950342068e0b189c8834306540869177021a483c0b18189138d066e57587ac832b0b8c18389af13521d844d6818b134d04be50d818b13b1028e36984fb0a92028c354819308e20cd4637812f0c12111c2d591551005064e369871f0ebe1aa466788f2832303dc1a9915d201d063e4a583510fee426a0c5c0f71b36403a0c4c94b06a21fd445e909c830f272403e8a24830b01f404d8ad482ff1ca48b4417d802e262a0b9c33b02e3032c62b4035806a048a0b7c17b207905b62b487910ec2303a073c0e7024600d400b869b0626161414c8d2c80970d84025416994ae146c5344035824e144c03b800f006a1a6a0aec17b0b1205d42cc86d10561054650e8a77193e28fa0a7c583030e18fc4c74149943a27cc4a58a2e825728f48258a2c806f010401b4105836e0412077c0ef1f4d01e623f807880071d7c001402d8ebe00b201dc24f0075047e2cd8d0c82331eb429e411198022cba077c7530a450376058810b21fd00063ae800081ab121452040d38da61df2061c6591ae102e61a6871f0a9a03dc36d849f01720fca060c165138902fe326823523c902e607b849f026613c41ed88430a4a)) (q (ReplayFast.packedGroup 6 0x22436980ff030223fc4fc835d19b211f407c8ba481130fbc2b28ced060e03846638cc50062048446c803f029a00c40708cb300ee0b5427080fd1a0e022460180ef01cd03e621b81270246134c1cf8474807f39444e2403582c600ae01a833b01f2281401589fb0f06155c05d88d911b600fc09a843481f32814015882513f500d607c8a050aae271409a814b0196281401589fb0f0613345038c57006903e6502802b13f61e0c05d814d104a00fa015ca050aae00ac7818a0680df467406e815a805700ac17a8a05099a00d44ea837b19f500ae50284cd00562ea42ef8915027600d42ab84cd14f6052c0b98d468057281401580f90aae01bc7ff8af880df01bc26640f9940a133454f806f867e0ccc037402b8056281205ec35b1a8e4652054c135014b3fd450440958a9233c2037c4cd14de00d60198aa307de0112015c5df099900660b288d0800f00640038d3c8033001c3778007050e00d401580191fce276201ac095006a00ac0548a72806b00ac01a80191fce29dc0d2806e806b02a40b1802b00323f9c00389bf1c121c7c14780bd0066286c19d8357147a04cc13f83ad013629846728a6901c233b47aa839f1a7e10ca015c09500323f9c003828f013600ac0e0827f1fd20624704811b126a28745318a5901f228fa015c09b00323f9c015803501360064003828f1fce02f419d8357014a409c2a4810902c627444e789c701f2272a084c9b5136e26b44d880f9890a0fd2052c54909f200cc354871f0da6427405284d1116e22ec2fc84b107f2086a01ac09b00323f9c01580191fce026c05e8357000e0a3c13f83ad02920cec08d8035094a3dc42828091023a058c4e889c711a21c7c08484c701f2274a08ec505094a26dc46589ad1362042439084c7137203e60a783eb14f100d601980f9006a26b208dccef0033001c37780188223063c4f740b982fe3e7a00cc0190153001c143406f9382243c4898fb080a70bac0328c908033014c67e806f00a633f400c4095800e025200ccd0f003228ac00c8053000e02a405c8b4f02220cec05e4111a13a22f4076872c817302a400c81bc815302a400cc007012a00640d180b8817b001c59a401980a600640b1800701da323c4e5834921621cb445e40198032270427c80530ab6001c0768c8f01361cf4351920f1362419c390889b1f5606a205cc019135d014e0038053012b1d7449740538032014c04a8bf9189a2b8c037811117ca063c5c6409580a6006404a80bd022202e45f68bfb17ee2b0c09780f99b4633ea05cc111017a02e417780f5023a03e45f38c0d1e9222f43fa8899171d044600382790f7103e6177811d19f62f840c78b88817b001c1ad8b348173025c003815d124e069c025811d03720bb454b409580a628ac0298a7500a6006404a82ef13ae0d4c0d040a98032025604d819a80a7014c516805314ee0064003815d00a602544df8097121a012c0e189f0812b014c037c01922ed014e04a8a2f012a014c037800702ba025c01988e30096069c5058a1f02560d2c6d1409580a601bc04b800702ba006417780951226012c0d3811a812b09fc029806f00663c9c44d8fab000e0e8c19d909a80df00644e0809b0032001c13f83a306760d6c0aa8035926a00d41fa89b080a70dd402981a5034600cc17786a922c2028a029c01913821b4c25b800704fe04a42a4871f116e026c2a48035a13a22ec2fc8033136e1aa4414844709a1006604b83df013600642ad8b9719c5006613f8007075a1d74618833b0122026c67683df01c2025c05e8053006a0dcc0378f3100ee05f4276869b03f622343248659012a06c40e28019117622f442980a917f2311c6268b4d186a02e462240a9838202a45fb8b1f15822fca054c2ed190633ec619409586e6014c037807702fa1a6c0fd888d0cb219243ae809514ee1c7c53081e514d100d607090ef01f6013c01a409580a61d741b9806f012a01dc0be869b03f622343248659143e2894513872303c9014e029819d01f200d204ac6d506e613e449a875d067601bc03b817d0d3607ec4468649012a06b48c64095822200ca037ccc5198e0254289806f024e015c12f80f9092202a2088c6a919f60bb44f383c113d101be289806f0222049c0fd80f904c600940a8c659021502f600383ad0eba30c419d8ced01c23314663809101360f7c7aa8095012e317c0a18ee516620e7c0a480250a52150c0378a29086613b405e81b102a22fe46268c3f17ca30d461e8c4482a3061c0e0909d117a214c1768c830376062c5e740bd817a28b40b48a1a817b02f45178a251416289c38f84c6817b05440d6856d10aa1fcc4f980bd13b505460198cfb05da277c4f4862b13d505261dc83bb021624cc219412f86920d2c5dc411d86a20d245df40898e9a3b9c80e8088814b1b4c35486f32139022621b8432800f001c2b0877b0c860472015cdc713ad001e184808913e60224015800701360c1c04b80a5147e29dc7f38a2f1fce1b4c1838cfd05c604bc1a4872302a229d450e81490aae3d743fa8a6b117a340a0a8cabf03722b642ab8f5d20fe2b745d88ad2825f0b8c08dc19102a21fdc0a4408980563f9c003827f012e33f41718089023604bc49c893b16d22d940258b2519f504be1a481a113e1046e003827f00560c1c04b808919fa0b8c052811b1fce28b47f3812b8066) (ReplayFast.packedGroup 6 0x3fcc362809b1ebd02661a0919a8023026400840499c76012205cca530d3a0422003c0070171046600391b88023001c008410b800e0662084c007030503e60038ae081df001c7e940eb800e057a071c00720a5031e003909e8183001c53240bd800e11aa05dc007018d02ce0038c948153001c66b409d800e10b204dc00720b1024e00390748123001c7cc4089800e3bc2012c0070049017e5e48bf108b63082029c0930132001c02f40478dc20daa01ec64300550086104802a803702440154013800e05e48a240078026001c5d789068027004c00383b7100215a4029401399fa001e0858021092640b4010810b000e124c01e40078042208400385970036161c04486d102160edc2498c110cda199447480470182004c01988f111ee0efc1c68e6a808f042c01084931822199404480470026244a023c5870042208408588e90b2e006c04486d1076e3a847548e9707f2261c2238eae8027006c023890c800f001c04e8020800f001c04480e31309001e00980070036231c4c140078042001c04d809d90421914015409b81c625f2003c0070096006c3af8982800f008400d810b09263044324809b000e1e144c1897f12f6216c41b883a800f026c0858021092610fc2cb801b0b0e022436883b70b263af475f84471d86191c0038a46813741fc010c0890036042c1dd804b134a241c03a809b130a260c4bf897d0d520f044bd8ca31542237c3c386490041026e04d88df120e047c316409b8112244c03a88f7120e027427c809b0036022402589a50152304423e856d10aa3eac1a1909c815302740258089003619243c380470043241c46483b70036022402589a50b2e161c3688ebd0416241c04d84471d8621ec0108e4b041e134204ec01b1219026e04485450a92266a03ac09b0055008600d8089009626942cb85870da2008405e8e6c8043006c3c340138112001c0098021013a042c2b2848d0176157c03a8c111bb224cc059865f015103064898089809623bc07580c1011215a400d810b121a01f447b848b02c2400446740eb81d62352060c04b11de0304075c10b0ea6038c4778f4d119e059c584890681131d74085856122da022400d87f081c7004c01080070139008e27b91ba8037006c08588a9120d006e011801a81870b64015401b803623ba011c023125902f633d86631821006e00d80071dda157c059c10b076e0ee476f86631a09006e00380130042006c04e405395ee235200dc3b70216157c76f8089000e042c2b285930042161c00d86470abe02ec3c08053016602a609a91a3097102261db810b000e2e7c77640238216159438d8597004602242af80a916620a62054c089180602a205dc10b091a196460840a98616042c044809b017a004c2af85650e3612e40a38b0b02310226085801301523044044848f0a2a0c2c0708f3081130084009809d000e23bc04480bb018318b448340bd8616038436282b280030e4400040bb8026008c2cd80dd21dd02a60a880898a2a042c1db801307760ee4010801b0616038468580b30d6216a4219847b0cce47f403b86fe80a7042c24680748097001c015403f8ac20ef425984b101961a8c0a5831920ad00d609a88a7021603aa015c035006600ac01f816319fa271201fc9ab007e27ec01a803310020edc07185090ab623643d88ced029603f47698ef0807f00d4019855b00560594076814b026a271201ac04b00a600fc09d803513f6421419d8089200e2824052ca6f071233ea044cd0b140d00fe01f8a0700a6012c4fc803513f6316c45d8f93181202a2029c03513f60304015403f807e012c68589c4809700ac01a89fb02ce26aa01fc03513f605940154035807e27f401a8cef009500d602980351355014e0258fe71389012e04488551f5627dc025813b005602ec0298163201e02944d54053938a012c0298a09014725cc05e40538096317c04488551f5627dc05d8da501462a6c1d5827d00a62aaa051c9f70176022442a8fab1b4a2164429802b1e4e27d41d58a068113012c015808902c6028c04c809311b2236c8b289c4814700ac05d808902c619c423e804b09de236446d89c513fe3f648cb835b02b61aac2738a01217e030c05391b903de1e3a044c04b1356317c4e2803f13fa27dc1a989ab0096300c4d580bb005619c423e89f7009612b44ee80890d66281a044c13b05da33ec05240638e461b6c051404b93f227dc36d802b09de151424f80bb20960d2445e88c123421fd4044845d0902042c46c89ff01ce271403189f50132012a073c7bd01ee04cc0a9845f10310226015854509de1b6c05d8349234211f482588bb0e4600fc24f8a0113fa0f9404489c5014703dc099842f0eb5022605d904b117a1fd406189f500c739444d5894b13b9014e369885510b23eac429806305c623ca01fc02b007e0224077403f807e26ac02981351f6e0dd44fb80a30bde2772051c02b01760bbc1f785450dce065c2418ba513f2028c50085411411014e01f83ef0176281c3c080e7026a3edc07789dd13ee0c2402940ef807e26aa073c19f005502260b189c480c704a484e403f807e022450080bb005615148ec88551f560fbc0708ced060e331c662803100c602144ff855f1806052c4fc8533069a42c40908a06811300fc0a683ef005613bc2a280bb0aca03846768307198e33140188121140e))) (q (q (ReplayFast.packedGroup 6 0x23b2042c01b004901fe2b0813e80ef467408c809c80db02ec71d406980620392032c3470db6412c66c80e7118101663b484c2808b13fc042403b8ec20252016c54d0325004e36287730e8a2f740b7809a801b14347e3874520621c940714003800a1d9c001911b20760032002c0130006002c88d80750ad200b44e0800511961434049402d80060584009911b0aae202c03d800b00ea276c4e889cf1386019428b8441079e314401940138aae3c0c0094029868a0d0c4e3400d80160032009c0030016446c00687630006155c405800b223601d42b486d3000a0bd40b089d1139e0f3469c400380b2004c08f801300061dfc01d875d0ad2011403e8a690efe15a43ae803b008a01f450d85690eba00ec022807d068a00b438f8bdb0051011602c801f138e0d0c5d48044805b004c001877f0ef2016400f803b0eba01d483f813b0aae15a40a5803903ce00b45a88b15168e034c5a0402d80fa29da009c059175215a43ae803b00da01f43bc801f13b6007c022806d005a00ec2b4875d00fa01a402c801f0682004c0768b9a8027004c58e402d80da016409d85571fee00b2034c059003e2ea4034801f008901b602c8ba90efe007c006406986763f0c5834059803e01641ba8037008b1de42b4875d00761dfc006807d13b641fc034804505ea0e245378a8480d300ec3bc877f0eba15a4006907f00fa01140d089da80b31de43bf8075200241fc33584930cee1a0c00f8c9d2206143c1ba901b06da32ec0708fb30a7204e402b83830065015e2b18056807b0cec0bf403b80ea00f401987790efe0dd42b1803b0a1e400483f866b092619dc3419103003e038480d8ba91f660db429c813919760e0c02bc5911672288c1548fbd00ae2f6401040438a7201fc07f8125024e00c403b82cd145100ee00f8075007a00cc3bc877f00862d0c5a28a8305ea33ec1a1834105a600ec0998b1a808701d401e80330ef21dfc3ae8043068a15a402c816100d101665488cfa808701d43bf8042807b2b24022403b8ad201b40b08b0e805341fc00f85570052446c781800c80531dfc52b401f803e155c781907f14ae00a467e804b011e00cc71d80cb005b315c0168377037d00a600f800b0ef241fc52c401f99fa002c3bc875d1c7600e406585571e0641fc03a80290066243c6118a6314ee02ec2a58c7b0da60cec151847d08fe036c045801e8053006c50880751c76032c2ab8f030076400400f8029013e0cec01e80ad02fa315c484403d98ae29844df813114d100ee508800b1c7600e42ab8f0300ea19f424986770d06016401081790212030401d8f4f0f1200f202cce3b007205d4084814d007205d408480591e9e0a9c251803d93d206344f8400ba38200cc06481350aae410426b8159067638ec065907f001600f462b8a58807b01d483f800b0096023c71d85572082135c0648a4f026a056419d84ed01961d9c01e812f0e8a1c743518aa718b1002e06480750aae410427690390096023c00589b705ea0344531803d19421d1451a86a30ece324a068c557026a410426b8159067605c471d400b8192155c82084d71dfe027c83f9039001601d471d803923820f448b6804b011e032c63d83bf106a20ac7d58cb101a229ac3b681b51b390346064855722da012c0478ca118b628da064c07520fe155c781916d2382155c82084d71dfe027c0198e3b0196295c5308d0114d1023e2ab8f0320fe01d45218a4b148213f40478a4d0ef2358c58491c11366291408e8032811f38ec47580bb0676155c7818a4b019604d462b808d991a00ca045c11914d50166774805880bb36844d9401386c63f0a004cc1d18362ccc01981951785000e02e808b00260024249845d115201d4047853b011a04bc3a680d1025221ec6a08689177a402c6bd900106ea15a4006817b05e603241c6826d0066000c50e40c9828235d46b78d731aa235b430480c8828305040d78e171c2605ac70841419bde37cc0b58dec811f04a4249800900ba022c2ab807500260e7c6a080d107da45b424986650f1240040bb405d80ba134c249908e80bb124c23a85290ae2124c23c808f0eba143c28184750a52429c3248f010282004c2b4800d000a058417a805c811f124c0b9847480db29f455e806d011d0176019805d13b5050600484930ef215bc0b684d30caa32840a040138926007c71d80ad002505fe67d84c918ad02be0c98a4a8013124c32c80af001105f607480db004905ae0b5832b111d05ee4f28177935205844e140af815e155c0bb401381b603a4009417782f2025c05480db002505ce294916c82db11e423b84d3227505ae22383fb090d01660418059004905a60198a41077e290a0afca310696283a0aec0dd0211035606a8a4880f32cf403c882d0e6a05aa098c4f50a96100c1df8cb1022604c4259415b89023382031c6db01ee22ec03188bc82a70f74019404789d2011c76441518a921b4c7bd838120c1040e372810306d5053e36d8d7c813322f43fa8098829b036c06e405386b6014a031c84307b2018a015d18b00550526296802a828f35840154133972a00aa097c331005504ae668802a815302a40154097812e00aa094c1f7005504860ef802a823f0774015411d8da60212087c17b02ea038418582ae810b11fc1df854b093e02147758823104e3fec7c6810f18f5046e05d91948137) (ReplayFast.packedGroup 6 0x165108005141e01840618a4c80c3009c0058078803b23ac03780770039013e81d8aa900ca28844e683532076292436d849f018615142778a4d00c600ec518813b01c200b6524814b0a52157c521848101aa291409e8ca3153a42ba00bc0172076301c5544017811e003a002c017026a00140464017802e292a002ca4b0016001403d8014800b292c00b80271496002c0028a4d00162924035800f234a28840168a42807b01842b48a4314961b4c00588eb000e00cc2a58073149a01ac35483c11482144c01e89cd0102288407f812705c6013c057844708e102061a98cfb05da279201ec0fb007a421a039c8eb000e00cc039801480c329240478060800f3fe44008007111501ce525808119d6292427c8a430a8e01cc4e686d30016401c5188cd919de0352040ca4b001601ee00b8005001f3e2c0074073a042003a032c4bf0065005e374800b000a2aa200ac0650186158400588eb00e6273409a814b007201ec00a801701f20574002801c80f701cc4e6813511d6006c0594073804e002c0b18005149101960618a4b09e6288400584ad093e23ac803806514623d344e6801100b624d403140658186292c510800b200e28c482588bd10a6038409e8a4119062792031c72300160d2436d88b708fa412c0328063148900765078a4514422924005862b00e5003e0068a31026a29244758c7f020e002c0af8a0f02ae1c8c04b8119148a131c039400d826e007400b813511d602cc09a80db02962934510800f1492157c2ad8a43006613bc03d800d148901ee8ce8b05020101e60c789e4801b1b6c00588eb090218ac006803a805b1b6c17786a9005a11c4223804e80d701ac06586e91262293435483c70bf22274070802715523b3c5108f8b18fe057c62b407380ea290a002c01f00ea15a4002806080cf4004341911a80c3002c02d405d82ce0062029c9ef02ca270a027c6d30a8a1d940664041804e0bc417389e0807f0584013c0410016009c4e08019007d010602589b2804f012c4d980410ad2009c5544041801600fe00289bc804f009c00d81351ea603a4362877307c1009e09a808d137e00644e08561026a052c0658039119602ec1ba80db004e1a8c01f804106d6011606e801b021101062b08146807f00644e08561026a052c06580270d46151406d84ad09f2232c05d833b0072041c7c58c7f1dfe26c44d6809f0232316c4dc88bb00b214642fc89b7136a00fc63440279a1231b441a82e91f5626bc62d8f8b136100660b28019134e04d401389bf191a00cc05286a906f60542013c0750032009c4d783cb118221740058165134e04d464680330ce213bc4658569136e1aac23480971372144430180b922b1009e00c8165134e31fc4d681071dfe232c09b8075012e26dc08c80591371006600c8027210e43bc6f5833b00660294685890901c204dc012c2fd010601a4091804f0049009e00c8165180e2764013905f014a00ca00cc16506ea15a400580410032272436d83cb117a214c0228ecd00a31f8c06c830b21d601440348084808b13e41748acb11e6054a020c5490e3e04d484390ef1bd60cec01984ef1a1603847d091a50a52029407d83750ad228b44848a61160611f4240812d14d201c41f2918502060462014c1170111009e02081330051003619d806f141d002e025800b00c200343b48763018629d2006c04b11d6002c03380610eba02f43628517113e1d143a389e50c8218d452180ef20f2035403d805d02d22b6c6ca849d0ce619ec33087110e26365c6b68d9909a606dc3a8847b1abe25bc6c9400b8eba4704013875d0aee00cc001804b001a293403a8a43004e1d74249849b148a29040b480790e9e19345078053008a002c4e640458066293403980451461014e278849f0a9e3fec04388350dad011607b80f3144233344d9400d8006012c03a8a4311d6009c3ae8775206a003444f847d09262904351803302d2291427890a2804f012c3ae80270aaa000c040804b004e1d740018075206a292c5218a410da6110401980530926011452240538eba40b201ac035009623b201ac03502ca022a01ac08b006a23b4049809b11ca00d4476808b00a624443b7809511f2234c1d983b5210e43bc8108aad0676027c470814f11b9026e04d88cd006a23b446980c91a16242a04dc035013623b2029c03511da022c0498f4d11a500d646980351216014c566891080a7014c47288d301163f9c47084a107661d8467f88cd09f638d2029c8d301163f9c470809511f2231425083b318be028c0298fd9119a244447a80f10db613ec3b0884102b500d604e808b1fce238409a88c509420ecc46e8ac502aa00d4466811b006612f4488889b1e4d027604584f90eca027204ac08b012a242c27c88d3026a12841d987650182237405890ef20fa23344708e350e862392060c09512161b4c045876509f2234c09a88c507620274476809b119a421c877894f014e024406488e506ca4014470891105d211c406040c9826a316c45d8f931e9a244460480c19f3e00ca04ec08b09420ecc7f388e119fe233407a8e35013a23940518910812b234c09a88c5012a23b445388dd018223347c790ef01be035c08c40c181163f9c47084a1076613ec07a8acd1222027636d83510ec2443c84d409b82ce022a04ac8d30116342c049c1671199022e482804b0006)) (q (ReplayFast.packedGroup 5 0x31ec1df83d105b6044c7418e951b0a0074016402387b2000c30183e30be229fc68c8e851cf2051418f802d0e02390c090810a8013342c013800902222862010c76300190046022802c800300340118011000a0174002800d009200ec0078005147631fc50c871f0002041c02380251dde0cec77f8031115a3eac8f28a67015a0082018c005066601d452f854f18fe286408380251dde0cec77f82ff026e025c426811900062f6c533402585fe330a008c03d004a009c0b38010804b00f4006800700ba28aa011c00d1f1600f402e8f8b0023003c515400d8022008c7c5800d145d008e01889db007e32aa006c011121e00c40068a1d009e001c87780fb14ea0094531805914d6253c0538091004601c40a181188047013c0088031000e29d40128a6302763e7c01984ef0a8a002c0018c23090a008c42b8b02804b013c6018010801b2ab4025800c8023243c0188a3f0e460154013800714ea32ac6f5908721de00cc2a284ef004a28bc0168b03041602ac05a80110902298a012c055004e001c0188cab121e009202ac10d009f003c006404b86ce01b2024c00f14ea177c4eb81351f160da451d8bb5066629bc04640438d9a2e4c4ce8457190900fe003803e8077003c53980430076017453b403b808629cc01d8eca804304dc01040078096001a01bc04b006d011e02580468087012c525403d80962882018c04b149900b6025836a801b012c006402b809601fa001c02b000600b2015c04b148100261b38c8706ce04ec0158293012e006c004402d94aa00b4018803b82ce3d34013403194aa017452c402d939e059452a402987960b9c07a8098804b04dc87780e10049008604b8084803f01541e5401d809600c400d8aa90212097c037401780962aa200ac1651475003e001800580960012006c0b714e9002606380ea800f143c2b9911b2002019c33b8009000e038428785570ac6052c6638cc5024601a4014400982ea05e40104007800e41fc28785570ac603840218fa0800f001c0708ba920360122003c2e3137601d483f8c9d2002124c88d86770cfa19ac033801f0eba143c2ab85630ad203847d08ba9203614e409c8057000e04940628cb304ce003400180090142045403e805e801b3ae47348e8b1b9238c41c68104800f155c07080fd0151001600580050ad2001c03a85571e06016a003c01f000b001c0078004800f23ac554800d006601d4003400d9552003400b80750079003652484ef0a8a127c55489cd1442005436d835300c62934518803b027600340278a4a801b01ac0164005800a37ac68580331496005403591a5007900164758097003a00141b3800d0089) (q (ReplayFast.packedGroup 4 0x4ec0038561025645cc3ae80750d46052c0658c8f1fea00cc01380050da601040b3844514bd0026000800302763e2c0154007800623f40004003801200440198deb004e003401d800f000a001c17a850100161c8c19f8ca502ce00044f785ef019e000a008c009026a003401d800b001e00140008561029600e47a6802701b6059c51d890313de1c8c19f8f491186202403a801b14be04240ae80f90a96027c50c8d5b14ce2bfc226831b017d00260078005001200dc006803b0da6002c007800500023d2445e8853002200cc02984f305e61bd43518149005500460218000801b003c0068017021e0142006c00d001e001400081351e9a009c0b38f53120600e406d80110175003600082ff0025002600a89ca800f059c51d40018002001c086800f002d001e0138007001a240c004805100750036002801900190026000800713ae00142ef800c80030014006805d0042000409a800d001e32341a082b90066127c052803b1a16009c27a802f0012007426b85111dfe3b24001802d07b602c4533401d80660d04052803b1a16009c01484f5093e00bc17383cb117a1fd407a8df10bb601342a689011206230c40488bb1f2617e438f82b9006a025c03a8a5f001228ec1998a93050a007c1cc86ad0c5215fc353884b10d6220c01183ef07b6) (ReplayFast.packedGroup 0 0x3c00180010ac2051c00086c5001200ec000801b0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30245 : (runProg 6 (evenMask 217) (s30245,get4 s30245 0) p30245).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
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
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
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
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2070 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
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
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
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
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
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
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5898 := (m.poolC false [18] [40, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 33] [40] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 57] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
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
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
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
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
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
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h63 h70 h72 h78 h84 h90 h94 h120 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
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
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s30245 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3602,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u70 Z1133 70),(R (R (R Z4806 u8 8) u22 22) u72 72),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1858,Z5714,Z1858,Z1858⟩,⟨(R u120 Z2666 120),(R Z7458 u94 94),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u1 Z206 1),Z3818,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1248 u72 72) u84 84),Z4928,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z2051,Z6156,Z2051,Z2051⟩,⟨(R u120 Z2885 120),Z7747,(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4029 u8 8) u72 72),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1445,(R Z5217 u22 22),Z1445,Z1445⟩,⟨(R u43 Z2252 43),Z6540,(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3085⟩,⟨⟨(R Z906 u22 22),Z4572,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u16 Z1631 16),(R Z5387 u84 84),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u113 Z2506 113),Z6847,(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R u120 Z3308 120)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3656,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1159,(R (R Z4839 u8 8) u72 72),Z1159,Z1159⟩,⟨Z1883,Z5771,Z1883,Z1883⟩,⟨(R u113 Z2725 113),(R Z7531 u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z320,Z3861,Z320,Z320⟩,⟨(R u90 Z1341 90),(R Z4957 u22 22),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u45 (R u43 Z2113 43) 45),Z6328,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z2942,(R Z7785 u94 94),Z2942,Z2942⟩⟩,⟨⟨Z611,Z4092,Z611,Z611⟩,⟨Z1503,Z5255,Z1503,Z1503⟩,⟨(R u45 Z2309 45),(R Z6592 u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u45 Z3115 45)⟩,⟨⟨(R Z983 u84 84),Z4703,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1669,(R Z5485 u22 22),Z1669,Z1669⟩,⟨(R u49 Z2523 49),Z6875,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3716,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1179,(R (R Z4859 u8 8) u72 72),Z1179,Z1179⟩,⟨Z1944,Z5830,Z1944,Z1944⟩,⟨(R u120 Z2774 120),(R Z7599 u94 94),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u1 Z408 1),Z3885,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1377,Z4996,Z1377,Z1377⟩,⟨Z2206,Z6388,Z2206,Z2206⟩,⟨Z2983,Z7845,Z2983,Z2983⟩⟩,⟨⟨(R u109 Z660 109),(R Z4284 u84 84),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u63 Z1579 63),Z5283,(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R u109 Z2328 109),Z6688,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3182⟩,⟨⟨Z1001,(R (R Z4749 u8 8) u72 72),Z1001,Z1001⟩,⟨Z1745,Z5540,Z1745,Z1745⟩,⟨(R u113 Z2555 113),(R Z7142 u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3473⟩⟩,⟨⟨⟨Z139,Z3765,Z139,Z139⟩,⟨Z1196,(R (R Z4880 u8 8) u72 72),Z1196,Z1196⟩,⟨Z2006,Z6000,Z2006,Z2006⟩,⟨(R u120 Z2869 120),(R Z7657 u94 94),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R (R Z4003 u8 8) u72 72),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1412,Z5044,Z1412,Z1412⟩,⟨(R u107 Z2236 107),Z6464,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u107 Z3035 107)⟩,⟨⟨(R u16 Z783 16),Z4400,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1606,(R Z5352 u84 84),Z1606,Z1606⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6801,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,(R u63 Z3267 63)⟩,⟨⟨Z1072,(R (R (R Z4787 u8 8) u72 72) u84 84),Z1072,Z1072⟩,⟨(R u43 Z1801 43),Z5572,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2604 113),(R Z7402 u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3619,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1143 u94 94),(R (R (R Z4811 u8 8) u22 22) u72 72),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1866,Z5738,Z1866,Z1866⟩,⟨(R u49 Z2682 49),Z7488,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3825,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R Z1276 u26 26),Z4935,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2076,Z6180,Z2076,Z2076⟩,⟨(R u120 Z2889 120),(R Z7773 u94 94),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4038 u8 8) u72 72),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u90 Z1452 90),Z5224,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u107 Z2272 107),Z6560,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3092⟩,⟨⟨(R Z932 u84 84),Z4596,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u16 Z1637 16),(R Z5403 u84 84),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u113 Z2510 113),(R Z6851 u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3675,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1163,(R (R Z4843 u8 8) u72 72),Z1163,Z1163⟩,⟨Z1887,Z5780,Z1887,Z1887⟩,⟨Z2742,(R Z7535 u94 94),Z2742,Z2742⟩⟩,⟨⟨Z342,Z3866,Z342,Z342⟩,⟨(R u90 Z1348 90),(R Z4961 u22 22),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6344,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2958,(R Z7789 u94 94),Z2958,Z2958⟩⟩,⟨⟨Z615,Z4112,Z615,Z615⟩,⟨(R Z1513 u94 94),Z5260,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2315 109),(R Z6600 u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u109 Z3141 109)⟩,⟨⟨Z988,(R (R (R Z4735 u8 8) u72 72) u84 84),Z988,Z988⟩,⟨(R (R Z1675 u80 80) u94 94),(R Z5494 u22 22),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R u49 Z2527 49),(R Z7073 u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3722,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1183,(R (R Z4863 u8 8) u72 72),Z1183,Z1183⟩,⟨Z1960,Z5855,Z1960,Z1960⟩,⟨Z2787,(R Z7604 u94 94),Z2787,Z2787⟩⟩,⟨⟨Z455,Z3954,Z455,Z455⟩,⟨Z1388,Z5010,Z1388,Z1388⟩,⟨(R u43 Z2222 43),Z6404,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u90 Z2988 90)⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(R Z4348 u22 22),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨(R u63 Z1585 63),Z5298,(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨(R u45 Z2332 45),Z6712,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3208 u94 94)⟩,⟨⟨Z1005,(R (R Z4772 u8 8) u72 72),Z1005,Z1005⟩,⟨Z1756,Z5548,Z1756,Z1756⟩,⟨Z2574,Z7150,Z2574,Z2574⟩,Z3493⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3774,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1200,(R (R Z4886 u8 8) u72 72),Z1200,Z1200⟩,⟨(R Z2018 u47 47),Z6020,(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨(R u120 Z2873 120),Z7665,(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R (R Z4009 u8 8) u72 72),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1420,(R Z5194 u84 84),Z1420,Z1420⟩,⟨(R u107 Z2240 107),Z6476,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3052⟩,⟨⟨(R u16 (R (R Z799 u8 8) u14 14) 16),Z4476,(R u16 (R (R Z799 u8 8) u14 14) 16),(R u16 (R (R Z799 u8 8) u14 14) 16)⟩,⟨Z1615,(R Z5360 u84 84),Z1615,Z1615⟩,⟨Z2435,(R Z6820 u94 94),Z2435,Z2435⟩,(R u63 Z3274 63)⟩,⟨⟨Z1083,(R (R (R Z4791 u8 8) u72 72) u84 84),Z1083,Z1083⟩,⟨(R u107 Z1819 107),Z5584,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2616 113),(R Z7425 u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3635,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1151,(R (R Z4817 u8 8) u72 72),Z1151,Z1151⟩,⟨Z1873,Z5753,Z1873,Z1873⟩,⟨(R u49 Z2694 49),Z7505,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3845,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨(R u90 Z1284 90),(R Z4944 u84 84),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u120 Z2081 120),Z6300,(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨Z2893,(R Z7777 u94 94),Z2893,Z2893⟩⟩,⟨⟨Z568,(R (R Z4043 u8 8) u72 72),Z568,Z568⟩,⟨Z1466,Z5229,Z1466,Z1466⟩,⟨(R u107 Z2276 107),(R Z6574 u94 94),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3099⟩,⟨⟨Z958,Z4628,Z958,Z958⟩,⟨(R u16 Z1641 16),(R Z5415 u84 84),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u113 Z2515 113),(R Z6855 u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3326⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3684,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1167,(R (R Z4849 u8 8) u72 72),Z1167,Z1167⟩,⟨(R u45 Z1892 45),Z5794,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R (R Z2757 u22 22) u56 56),Z7544,(R (R Z2757 u22 22) u56 56),(R (R Z2757 u22 22) u56 56)⟩⟩,⟨⟨Z346,Z3875,Z346,Z346⟩,⟨(R (R u90 Z1355 90) u94 94),Z4969,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2176,Z6360,Z2176,Z2176⟩,⟨(R Z2970 u26 26),(R Z7793 u94 94),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u45 Z631 45),Z4224,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R Z1517 u94 94),Z5268,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2320 109),Z6620,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3158⟩,⟨⟨Z993,(R (R Z4740 u8 8) u72 72),Z993,Z993⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5506 u22 22),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2531 49),(R Z7119 u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3739,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1187,(R (R Z4869 u8 8) u72 72),Z1187,Z1187⟩,⟨(R u70 Z1979 70),Z5960,(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨(R u120 Z2816 120),Z7644,(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R (R Z3982 u8 8) u72 72),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1395,Z5024,Z1395,Z1395⟩,⟨(R u107 Z2227 107),Z6432,(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z2993⟩,⟨⟨(R u16 Z732 16),(R Z4364 u22 22),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u63 Z1590 63),Z5310,(R u63 Z1590 63),(R u63 Z1590 63)⟩,⟨(R u109 Z2356 109),Z6781,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u63 Z3220 63)⟩,⟨⟨Z1009,(R (R Z4776 u8 8) u72 72),Z1009,Z1009⟩,⟨Z1779,Z5556,Z1779,Z1779⟩,⟨(R u49 Z2578 49),(R Z7229 u94 94),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3500⟩⟩,⟨⟨⟨Z182,Z3799,Z182,Z182⟩,⟨(R (R (R Z1224 u8 8) u22 22) u56 56),(R (R Z4892 u8 8) u72 72),(R (R (R Z1224 u8 8) u22 22) u56 56),(R (R (R Z1224 u8 8) u22 22) u56 56)⟩,⟨Z2038,Z6116,Z2038,Z2038⟩,⟨(R u120 Z2877 120),(R Z7704 u94 94),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z512,(R (R Z4016 u8 8) u72 72),Z512,Z512⟩,⟨Z1430,(R Z5203 u84 84),Z1430,Z1430⟩,⟨(R u43 Z2244 43),Z6492,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3070⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4508,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1623 u127 127),(R Z5373 u84 84),(R Z1623 u127 127),(R Z1623 u127 127)⟩,⟨(R Z2483 u80 80),Z6824,(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3283⟩,⟨⟨Z1093,(R (R (R Z4796 u8 8) u72 72) u84 84),Z1093,Z1093⟩,⟨Z1840,Z5669,Z1840,Z1840⟩,⟨(R Z2649 u56 56),Z7429,(R Z2649 u56 56),(R Z2649 u56 56)⟩,Z3557⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3649,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1155,(R (R Z4821 u8 8) u72 72),Z1155,Z1155⟩,⟨Z1879,Z5763,Z1879,Z1879⟩,⟨(R u113 Z2714 113),(R Z7513 u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z3854,(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1306,(R Z4949 u84 84),Z1306,Z1306⟩,⟨(R u120 Z2089 120),(R Z6314 u94 94),(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨(R u113 Z2924 113),(R Z7781 u94 94),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u16 Z582 16),Z4076,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1471,Z5248,Z1471,Z1471⟩,⟨(R u45 Z2299 45),(R Z6582 u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3103⟩,⟨⟨Z979,Z4676,Z979,Z979⟩,⟨Z1647,(R Z5449 u22 22),Z1647,Z1647⟩,⟨(R u113 Z2519 113),Z6866,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3337⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3710,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1175,(R (R Z4853 u8 8) u72 72),Z1175,Z1175⟩,⟨(R u109 Z1930 109),Z5814,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u120 Z2764 120),(R Z7588 u94 94),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R Z350 u72 72),Z3881,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1360,Z4973,Z1360,Z1360⟩,⟨Z2201,Z6372,Z2201,Z2201⟩,⟨(R u90 Z2976 90),Z7810,(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4266 u84 84),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),Z5274,(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u109 Z2324 109),Z6648,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3173⟩,⟨⟨Z997,(R (R Z4744 u8 8) u72 72),Z997,Z997⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5527,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2551 113),(R Z7138 u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3760,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1191,(R (R Z4874 u8 8) u72 72),Z1191,Z1191⟩,⟨(R u70 Z1989 70),Z5984,(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨(R u120 Z2823 120),(R Z7653 u94 94),(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨(R u90 Z488 90),(R (R (R Z3990 u8 8) u22 22) u72 72),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1408,Z5034,Z1408,Z1408⟩,⟨(R u107 Z2232 107),Z6452,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u63 (R u43 Z3016 43) 63)⟩,⟨⟨(R Z773 u80 80),Z4390,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1600,(R Z5333 u84 84),Z1600,Z1600⟩,⟨(R u109 Z2361 109),Z6794,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u63 (R Z3236 u47 47) 63)⟩,⟨⟨(R Z1067 u22 22),(R (R Z4781 u8 8) u72 72),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1784,Z5563,Z1784,Z1784⟩,⟨(R u49 Z2590 49),(R Z7258 u94 94),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3519⟩⟩,⟨⟨⟨(R Z191 u84 84),Z3813,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1229,(R Z4921 u84 84),Z1229,Z1229⟩,⟨Z2047,(R Z6136 u94 94),Z2047,Z2047⟩,⟨(R u120 Z2881 120),(R Z7736 u94 94),(R u120 Z2881 120),(R u120 Z2881 120)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4023 u8 8) u72 72),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1439 u26 26),(R Z5211 u22 22),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨(R u43 Z2248 43),Z6520,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3077⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4536,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1627,(R Z5377 u84 84),Z1627,Z1627⟩,⟨(R u49 Z2490 49),(R Z6839 u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R u120 Z3304 120)⟩,⟨⟨Z1125,(R (R (R Z4802 u8 8) u22 22) u72 72),Z1125,Z1125⟩,⟨Z1849,Z5699,Z1849,Z1849⟩,⟨(R Z2654 u56 56),(R Z7454 u94 94),(R Z2654 u56 56),(R Z2654 u56 56)⟩,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3604,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1134,(R (R (R Z4807 u8 8) u22 22) u72 72),Z1134,Z1134⟩,⟨Z1859,Z5720,Z1859,Z1859⟩,⟨(R u120 Z2671 120),(R Z7459 u94 94),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3820,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1254,Z4929,Z1254,Z1254⟩,⟨Z2054,Z6160,Z2054,Z2054⟩,⟨(R u120 Z2886 120),(R Z7769 u94 94),(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4030 u8 8) u72 72),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1446,(R Z5219 u22 22),Z1446,Z1446⟩,⟨(R u107 Z2269 107),Z6544,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3087⟩,⟨⟨(R (R Z908 u22 22) u26 26),Z4580,(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨(R u16 Z1633 16),(R Z5392 u84 84),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u113 Z2507 113),(R Z6848 u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3309⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3671,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1160,(R (R Z4840 u8 8) u72 72),Z1160,Z1160⟩,⟨Z1884,Z5772,Z1884,Z1884⟩,⟨(R u113 Z2726 113),(R Z7532 u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z323 u8 8),Z3862,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u90 Z1342 90),(R Z4958 u22 22),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6332,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2946,(R Z7786 u94 94),Z2946,Z2946⟩⟩,⟨⟨(R Z612 u80 80),Z4100,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1506,Z5256,Z1506,Z1506⟩,⟨(R u45 Z2311 45),(R Z6596 u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u63 (R u45 Z3121 45) 63)⟩,⟨⟨(R Z984 u84 84),Z4704,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R (R Z1672 u80 80) u94 94),(R Z5486 u22 22),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨(R u49 Z2524 49),Z6877,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3718,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1180,(R (R Z4860 u8 8) u72 72),Z1180,Z1180⟩,⟨Z1946,Z5835,Z1946,Z1946⟩,⟨(R u120 Z2775 120),(R Z7600 u94 94),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u1 Z411 1),Z3886,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1383,Z4997,Z1383,Z1383⟩,⟨(R u43 Z2212 43),Z6392,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2984,Z7851,Z2984,Z2984⟩⟩,⟨⟨(R u109 Z663 109),(R Z4292 u84 84),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u63 Z1581 63),Z5289,(R u63 Z1581 63),(R u63 Z1581 63)⟩,⟨Z2329,Z6696,Z2329,Z2329⟩,Z3205⟩,⟨⟨Z1002,(R (R (R Z4768 u8 8) u72 72) u84 84),Z1002,Z1002⟩,⟨Z1748,Z5543,Z1748,Z1748⟩,⟨(R u113 Z2556 113),(R Z7143 u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3488⟩⟩,⟨⟨⟨Z141,Z3767,Z141,Z141⟩,⟨Z1197,(R (R Z4881 u8 8) u72 72),Z1197,Z1197⟩,⟨Z2012,Z6001,Z2012,Z2012⟩,⟨(R u120 Z2870 120),(R Z7658 u94 94),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R u78 Z498 78),(R (R Z4004 u8 8) u72 72),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1413,Z5048,Z1413,Z1413⟩,⟨(R u107 Z2237 107),Z6466,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u16 Z784 16),Z4402,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1609,(R Z5353 u84 84),Z1609,Z1609⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6803,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R u63 Z3268 63)⟩,⟨⟨Z1076,(R (R (R Z4788 u8 8) u72 72) u84 84),Z1076,Z1076⟩,⟨Z1807,Z5574,Z1807,Z1807⟩,⟨(R u113 Z2605 113),Z7406,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3620,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1148,(R (R Z4814 u8 8) u72 72),Z1148,Z1148⟩,⟨Z1867,Z5744,Z1867,Z1867⟩,⟨(R u49 Z2686 49),(R Z7492 u94 94),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3830,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1279 u26 26),(R Z4940 u84 84),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2077,Z6188,Z2077,Z2077⟩,⟨(R u120 Z2890 120),(R Z7774 u94 94),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z559,(R (R Z4039 u8 8) u72 72),Z559,Z559⟩,⟨(R u90 Z1455 90),Z5225,(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u107 Z2273 107),Z6564,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3093⟩,⟨⟨Z936,Z4604,Z936,Z936⟩,⟨Z1638,(R Z5405 u84 84),Z1638,Z1638⟩,⟨(R u113 Z2511 113),(R Z6852 u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3680,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1164,(R (R Z4844 u8 8) u72 72),Z1164,Z1164⟩,⟨Z1888,Z5781,Z1888,Z1888⟩,⟨Z2751,(R Z7536 u94 94),Z2751,Z2751⟩⟩,⟨⟨Z343,Z3868,Z343,Z343⟩,⟨(R u90 Z1349 90),(R Z4963 u22 22),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6348,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2960,(R Z7790 u94 94),Z2960,Z2960⟩⟩,⟨⟨(R Z616 u80 80),Z4116,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1514 u94 94),Z5262,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2316 109),Z6608,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u109 Z3150 109)⟩,⟨⟨Z990,(R (R (R Z4736 u8 8) u22 22) u72 72),Z990,Z990⟩,⟨(R Z1676 u80 80),(R Z5496 u22 22),(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨(R u49 Z2528 49),(R Z7086 u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3418⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3733,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1184,(R (R Z4865 u8 8) u72 72),Z1184,Z1184⟩,⟨Z1964,Z5860,Z1964,Z1964⟩,⟨(R u63 Z2801 63),Z7632,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨Z459,(R (R Z3974 u8 8) u72 72),Z459,Z459⟩,⟨Z1391,Z5016,Z1391,Z1391⟩,⟨(R u43 Z2223 43),Z6412,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u90 Z2990 90)⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),(R Z4350 u22 22),(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨(R u63 Z1587 63),Z5300,(R u63 Z1587 63),(R u63 Z1587 63)⟩,⟨(R u45 Z2334 45),(R Z6739 u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R Z3209 u94 94)⟩,⟨⟨Z1006,(R (R Z4773 u8 8) u72 72),Z1006,Z1006⟩,⟨Z1768,Z5549,Z1768,Z1768⟩,⟨Z2575,Z7172,Z2575,Z2575⟩,Z3495⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3793,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1201,(R (R Z4887 u8 8) u72 72),Z1201,Z1201⟩,⟨(R Z2022 u47 47),Z6024,(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨(R u120 Z2874 120),Z7671,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R u78 Z503 78),(R (R Z4010 u8 8) u72 72),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1421,(R Z5197 u84 84),Z1421,Z1421⟩,⟨(R u107 Z2241 107),Z6480,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3054⟩,⟨⟨(R u16 (R (R Z801 u8 8) u14 14) 16),Z4484,(R u16 (R (R Z801 u8 8) u14 14) 16),(R u16 (R (R Z801 u8 8) u14 14) 16)⟩,⟨(R Z1620 u127 127),(R Z5367 u84 84),(R Z1620 u127 127),(R Z1620 u127 127)⟩,⟨(R u16 Z2455 16),Z6821,(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3276⟩,⟨⟨Z1089,(R (R (R Z4792 u8 8) u72 72) u84 84),Z1089,Z1089⟩,⟨(R u107 Z1827 107),Z5653,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2617 113),Z7426,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3637,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1152,(R (R Z4818 u8 8) u72 72),Z1152,Z1152⟩,⟨Z1875,Z5754,Z1875,Z1875⟩,⟨(R u113 Z2708 113),Z7506,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3847,(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨(R u90 Z1286 90),(R Z4945 u84 84),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u120 Z2083 120),Z6304,(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R u49 Z2902 49),(R Z7778 u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u16 Z576 16),(R (R Z4044 u8 8) u72 72),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1467,Z5230,Z1467,Z1467⟩,⟨(R u107 Z2277 107),(R Z6576 u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3100⟩,⟨⟨Z959,Z4632,Z959,Z959⟩,⟨(R u16 Z1642 16),(R Z5419 u22 22),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u113 Z2516 113),Z6856,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3690,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1168,(R (R Z4850 u8 8) u72 72),Z1168,Z1168⟩,⟨(R u45 Z1898 45),Z5802,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R (R Z2760 u22 22) u56 56),Z7545,(R (R Z2760 u22 22) u56 56),(R (R Z2760 u22 22) u56 56)⟩⟩,⟨⟨(R Z347 u72 72),Z3876,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R (R u90 Z1356 90) u94 94),Z4970,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨Z2177,Z6364,Z2177,Z2177⟩,⟨(R Z2971 u26 26),(R Z7795 u94 94),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u45 Z634 45),Z4232,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1523,Z5269,Z1523,Z1523⟩,⟨(R u109 Z2321 109),Z6624,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3163⟩,⟨⟨Z994,(R (R Z4741 u8 8) u72 72),Z994,Z994⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5521,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2532 49),(R Z7128 u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3436⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3756,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1188,(R (R Z4870 u8 8) u72 72),Z1188,Z1188⟩,⟨(R u70 Z1982 70),Z5972,(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R u120 Z2817 120),Z7647,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R Z3983 u8 8) u72 72),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1397,Z5027,Z1397,Z1397⟩,⟨(R u107 Z2228 107),Z6436,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u63 (R u43 Z3005 43) 63)⟩,⟨⟨(R Z750 u47 47),Z4382,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u63 Z1591 63),(R Z5328 u84 84),(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨(R u109 Z2357 109),(R Z6784 u94 94),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u63 (R Z3232 u47 47) 63)⟩,⟨⟨(R Z1063 u22 22),(R (R Z4777 u8 8) u72 72),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1780,Z5557,Z1780,Z1780⟩,⟨(R u49 Z2579 49),Z7230,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3501⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z3800,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨(R (R (R Z1225 u8 8) u22 22) u56 56),(R (R Z4895 u8 8) u72 72),(R (R (R Z1225 u8 8) u22 22) u56 56),(R (R (R Z1225 u8 8) u22 22) u56 56)⟩,⟨Z2043,Z6120,Z2043,Z2043⟩,⟨(R u120 Z2878 120),(R Z7733 u94 94),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4018 u8 8) u72 72),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1431,(R Z5205 u84 84),Z1431,Z1431⟩,⟨(R u43 Z2245 43),Z6496,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3073⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4516,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1624 u127 127),(R Z5374 u84 84),(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨(R Z2484 u80 80),Z6825,(R Z2484 u80 80),(R Z2484 u80 80)⟩,(R u120 Z3301 120)⟩,⟨⟨Z1094,(R (R (R Z4797 u8 8) u72 72) u84 84),Z1094,Z1094⟩,⟨Z1841,Z5682,Z1841,Z1841⟩,⟨(R Z2650 u56 56),Z7430,(R Z2650 u56 56),(R Z2650 u56 56)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3652,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1156,(R (R Z4823 u8 8) u72 72),Z1156,Z1156⟩,⟨Z1880,Z5765,Z1880,Z1880⟩,⟨(R u113 Z2718 113),(R Z7522 u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z3858,(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨(R u90 Z1335 90),(R Z4952 u22 22),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u120 Z2092 120),(R Z6316 u94 94),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R u113 Z2928 113),(R Z7782 u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z589,Z4080,Z589,Z589⟩,⟨Z1474,Z5250,Z1474,Z1474⟩,⟨(R u45 Z2300 45),(R Z6584 u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3104⟩,⟨⟨Z980,Z4688,Z980,Z980⟩,⟨Z1656,(R Z5459 u22 22),Z1656,Z1656⟩,⟨(R u113 Z2520 113),Z6867,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3339⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3712,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1176,(R (R Z4854 u8 8) u72 72),Z1176,Z1176⟩,⟨(R u109 Z1931 109),Z5821,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u120 Z2771 120),Z7596,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R Z351 u72 72),Z3882,(R Z351 u72 72),(R Z351 u72 72)⟩,⟨Z1362,Z4974,Z1362,Z1362⟩,⟨Z2202,Z6376,Z2202,Z2202⟩,⟨Z2978,Z7814,Z2978,Z2978⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4268 u84 84),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1572,Z5275,Z1572,Z1572⟩,⟨(R u109 Z2325 109),Z6676,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3176⟩,⟨⟨Z998,(R (R Z4745 u8 8) u72 72),Z998,Z998⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5530,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2552 113),(R Z7139 u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3761,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1192,(R (R Z4876 u8 8) u72 72),Z1192,Z1192⟩,⟨Z1990,Z5988,Z1990,Z1990⟩,⟨(R Z2839 u127 127),(R Z7654 u94 94),(R Z2839 u127 127),(R Z2839 u127 127)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R (R (R Z3992 u8 8) u22 22) u72 72),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1409,Z5037,Z1409,Z1409⟩,⟨(R u107 Z2233 107),Z6456,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u63 (R u43 Z3018 43) 63)⟩,⟨⟨(R Z774 u80 80),Z4392,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1601,(R Z5334 u84 84),Z1601,Z1601⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6796,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,(R u63 (R Z3237 u47 47) 63)⟩,⟨⟨Z1068,(R (R Z4782 u8 8) u72 72),Z1068,Z1068⟩,⟨(R u43 Z1789 43),Z5564,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2591 49),(R Z7260 u94 94),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3521⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u84 84),Z3814,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨(R u120 Z1231 120),(R Z4922 u22 22),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z2048,Z6140,Z2048,Z2048⟩,⟨(R u120 Z2882 120),(R Z7737 u94 94),(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4024 u8 8) u72 72),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u90 Z1440 90),(R Z5213 u22 22),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u43 Z2249 43),Z6524,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3080⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4556,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u16 Z1628 16),(R Z5379 u84 84),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u49 Z2491 49),Z6842,(R u49 Z2491 49),(R u49 Z2491 49)⟩,(R u120 Z3305 120)⟩,⟨⟨(R u70 Z1127 70),(R (R (R Z4803 u8 8) u22 22) u72 72),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1850,Z5700,Z1850,Z1850⟩,⟨(R u120 Z2659 120),(R Z7455 u94 94),(R u120 Z2659 120),(R u120 Z2659 120)⟩,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3613,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u70 Z1137 70),(R (R (R Z4808 u8 8) u22 22) u72 72),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1862,Z5727,Z1862,Z1862⟩,⟨(R Z2678 u84 84),(R Z7460 u94 94),(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3821,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1267,Z4931,Z1267,Z1267⟩,⟨Z2060,Z6164,Z2060,Z2060⟩,⟨(R u120 Z2887 120),(R Z7771 u94 94),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4031 u8 8) u72 72),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1449,(R Z5220 u22 22),Z1449,Z1449⟩,⟨(R u107 Z2270 107),Z6552,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3089⟩,⟨⟨(R u90 Z926 90),Z4584,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1634,(R Z5394 u84 84),Z1634,Z1634⟩,⟨(R u113 Z2508 113),(R Z6849 u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R u120 Z3310 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3672,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1161,(R (R Z4841 u8 8) u72 72),Z1161,Z1161⟩,⟨Z1885,Z5774,Z1885,Z1885⟩,⟨Z2731,(R Z7533 u94 94),Z2731,Z2731⟩⟩,⟨⟨Z340,Z3863,Z340,Z340⟩,⟨(R u90 Z1343 90),(R Z4959 u22 22),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6336,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2949,(R Z7787 u94 94),Z2949,Z2949⟩⟩,⟨⟨(R Z613 u80 80),Z4102,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1507,Z5258,Z1507,Z1507⟩,⟨(R (R u45 Z2312 45) u47 47),(R Z6597 u94 94),(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,(R u109 Z3137 109)⟩,⟨⟨(R Z985 u84 84),Z4724,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1673 u94 94),(R Z5491 u22 22),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u49 Z2525 49),Z6883,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3388⟩⟩,⟨⟨⟨Z88,Z3719,Z88,Z88⟩,⟨Z1181,(R (R Z4861 u8 8) u72 72),Z1181,Z1181⟩,⟨Z1949,Z5844,Z1949,Z1949⟩,⟨(R u120 Z2776 120),(R Z7601 u94 94),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z3895 u8 8) u72 72),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1385,Z4999,Z1385,Z1385⟩,⟨(R u43 Z2213 43),Z6396,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u90 Z2985 90),Z7852,(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4294 u84 84),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u63 Z1582 63),Z5290,(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨(R u45 Z2330 45),Z6700,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3206 u94 94)⟩,⟨⟨Z1003,(R (R (R Z4769 u8 8) u22 22) u72 72),Z1003,Z1003⟩,⟨Z1754,Z5544,Z1754,Z1754⟩,⟨(R u113 Z2557 113),(R Z7144 u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3489⟩⟩,⟨⟨⟨Z161,Z3769,Z161,Z161⟩,⟨Z1198,(R (R Z4883 u8 8) u72 72),Z1198,Z1198⟩,⟨Z2015,Z6012,Z2015,Z2015⟩,⟨(R u120 Z2871 120),(R Z7659 u94 94),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R u90 Z499 90),(R (R Z4007 u8 8) u72 72),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1418,Z5049,Z1418,Z1418⟩,⟨(R u107 Z2238 107),Z6468,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u107 Z3045 107)⟩,⟨⟨(R u16 Z787 16),Z4404,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1610,(R Z5357 u84 84),Z1610,Z1610⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6809 u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R u63 Z3270 63)⟩,⟨⟨Z1077,(R (R (R Z4789 u8 8) u72 72) u84 84),Z1077,Z1077⟩,⟨(R u107 Z1815 107),Z5578,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2613 113),Z7408,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3632,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1149,(R (R Z4815 u8 8) u72 72),Z1149,Z1149⟩,⟨Z1869,Z5745,Z1869,Z1869⟩,⟨(R u49 Z2687 49),Z7502,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3833,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u90 Z1281 90),(R Z4941 u84 84),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u120 Z2078 120),Z6204,(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R u120 Z2891 120),(R Z7775 u94 94),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨Z565,(R (R Z4040 u8 8) u72 72),Z565,Z565⟩,⟨Z1458,Z5226,Z1458,Z1458⟩,⟨(R u107 Z2274 107),Z6568,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3094⟩,⟨⟨Z941,Z4616,Z941,Z941⟩,⟨(R u16 Z1639 16),(R Z5409 u84 84),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u113 Z2512 113),(R Z6853 u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3324⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3682,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1165,(R (R Z4846 u8 8) u72 72),Z1165,Z1165⟩,⟨Z1889,Z5786,Z1889,Z1889⟩,⟨(R Z2755 u56 56),(R Z7537 u94 94),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z344,Z3873,Z344,Z344⟩,⟨(R u90 Z1353 90),(R Z4964 u22 22),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2155,Z6352,Z2155,Z2155⟩,⟨Z2963,(R Z7791 u94 94),Z2963,Z2963⟩⟩,⟨⟨(R Z617 u80 80),(R Z4196 u22 22),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1515 u94 94),Z5263,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2317 109),Z6612,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u109 Z3151 109)⟩,⟨⟨Z991,(R (R Z4737 u8 8) u72 72),Z991,Z991⟩,⟨(R (R Z1677 u80 80) u94 94),(R Z5500 u22 22),(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨(R u49 Z2529 49),(R Z7098 u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3735,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1185,(R (R Z4866 u8 8) u72 72),Z1185,Z1185⟩,⟨(R Z1965 u6 6),Z5866,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u63 Z2807 63),(R Z7634 u94 94),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z463,(R (R Z3975 u8 8) u72 72),Z463,Z463⟩,⟨Z1393,Z5019,Z1393,Z1393⟩,⟨(R (R u43 Z2225 43) u47 47),(R Z6416 u94 94),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,(R u90 Z2991 90)⟩,⟨⟨Z724,(R Z4352 u22 22),Z724,Z724⟩,⟨(R u63 Z1588 63),Z5304,(R u63 Z1588 63),(R u63 Z1588 63)⟩,⟨(R u45 Z2335 45),(R Z6755 u94 94),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R Z3210 u94 94)⟩,⟨⟨Z1007,(R (R Z4774 u8 8) u72 72),Z1007,Z1007⟩,⟨Z1772,Z5553,Z1772,Z1772⟩,⟨(R u49 Z2576 49),(R Z7193 u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3496⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3794,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1206,(R (R Z4889 u8 8) u72 72),Z1206,Z1206⟩,⟨Z2025,Z6028,Z2025,Z2025⟩,⟨(R u120 Z2875 120),Z7687,(R u120 Z2875 120),(R u120 Z2875 120)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R (R Z4011 u8 8) u72 72),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1422,(R Z5199 u84 84),Z1422,Z1422⟩,⟨Z2242,Z6484,Z2242,Z2242⟩,Z3063⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4492,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1621 u127 127),(R Z5368 u84 84),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R Z2456 u47 47),Z6822,(R Z2456 u47 47),(R Z2456 u47 47)⟩,Z3277⟩,⟨⟨Z1090,(R (R (R Z4793 u8 8) u72 72) u84 84),Z1090,Z1090⟩,⟨(R u107 Z1828 107),Z5658,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2628,Z7427,Z2628,Z2628⟩,Z3553⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3639,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1153,(R (R Z4819 u8 8) u72 72),Z1153,Z1153⟩,⟨Z1876,Z5756,Z1876,Z1876⟩,⟨(R u113 Z2712 113),Z7507,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u70 Z283 70),Z3848,(R u70 Z283 70),(R u70 Z283 70)⟩,⟨(R u90 Z1287 90),(R Z4946 u84 84),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2086,Z6308,Z2086,Z2086⟩,⟨Z2916,(R Z7779 u94 94),Z2916,Z2916⟩⟩,⟨⟨(R u16 Z577 16),(R Z4064 u22 22),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1468,Z5233,Z1468,Z1468⟩,⟨(R u107 Z2278 107),(R Z6578 u94 94),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3101⟩,⟨⟨Z960,Z4640,Z960,Z960⟩,⟨Z1643,(R Z5420 u22 22),Z1643,Z1643⟩,⟨(R u113 Z2517 113),Z6863,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3707,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1172,(R (R Z4851 u8 8) u72 72),Z1172,Z1172⟩,⟨(R u45 Z1899 45),Z5808,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u120 Z2762 120),Z7558,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R Z348 u72 72),Z3878,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R (R u90 Z1358 90) u94 94),Z4971,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2178,(R Z6366 u94 94),Z2178,Z2178⟩,⟨Z2973,(R Z7796 u94 94),Z2973,Z2973⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4246,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),Z5271,(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨(R u109 Z2322 109),Z6626,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3169⟩,⟨⟨Z995,(R (R Z4742 u8 8) u72 72),Z995,Z995⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5522,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2549 113),Z7136,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3758,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1189,(R (R Z4871 u8 8) u72 72),Z1189,Z1189⟩,⟨(R u70 Z1985 70),Z5976,(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R u120 Z2819 120),Z7651,(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R (R Z3984 u8 8) u72 72),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1399,Z5031,Z1399,Z1399⟩,⟨(R u107 Z2229 107),Z6440,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u43 Z3009 43)⟩,⟨⟨Z767,Z4384,Z767,Z767⟩,⟨(R u63 Z1592 63),(R Z5329 u84 84),(R u63 Z1592 63),(R u63 Z1592 63)⟩,⟨(R u109 Z2358 109),Z6788,(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u63 (R Z3234 u47 47) 63)⟩,⟨⟨(R Z1064 u22 22),(R (R Z4778 u8 8) u72 72),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1781,Z5560,Z1781,Z1781⟩,⟨(R u49 Z2587 49),Z7256,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3506⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3810,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R (R Z1226 u8 8) u56 56),(R (R Z4896 u8 8) u72 72),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2044,Z6124,Z2044,Z2044⟩,⟨(R u120 Z2879 120),(R Z7734 u94 94),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4019 u8 8) u72 72),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1432,(R Z5208 u22 22),Z1432,Z1432⟩,⟨(R u43 Z2246 43),Z6504,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3075⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4520,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1625,(R Z5375 u84 84),Z1625,Z1625⟩,⟨(R Z2485 u80 80),Z6826,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3302⟩,⟨⟨Z1122,(R (R (R Z4799 u8 8) u22 22) u72 72),Z1122,Z1122⟩,⟨Z1843,Z5685,Z1843,Z1843⟩,⟨(R Z2651 u56 56),(R Z7444 u94 94),(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3653,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1157,(R (R Z4824 u8 8) u72 72),Z1157,Z1157⟩,⟨Z1881,Z5766,Z1881,Z1881⟩,⟨(R u113 Z2719 113),Z7526,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),Z3859,(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨(R u90 Z1336 90),(R Z4954 u22 22),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R Z2097 u72 72),Z6320,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R u113 Z2934 113),(R Z7783 u94 94),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z599,Z4084,Z599,Z599⟩,⟨Z1477,Z5252,Z1477,Z1477⟩,⟨(R u45 Z2306 45),(R Z6586 u94 94),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3105⟩,⟨⟨Z981,Z4700,Z981,Z981⟩,⟨Z1658,(R Z5475 u22 22),Z1658,Z1658⟩,⟨(R u113 Z2521 113),Z6868,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3351⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3713,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1177,(R (R Z4856 u8 8) u72 72),Z1177,Z1177⟩,⟨Z1939,Z5825,Z1939,Z1939⟩,⟨(R u120 Z2772 120),(R Z7597 u94 94),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z352,Z3883,Z352,Z352⟩,⟨Z1365,Z4976,Z1365,Z1365⟩,⟨Z2203,Z6380,Z2203,Z2203⟩,⟨(R u90 Z2979 90),Z7832,(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4276 u84 84),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1573,Z5280,Z1573,Z1573⟩,⟨(R u109 Z2326 109),Z6680,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3179⟩,⟨⟨Z999,(R (R Z4746 u8 8) u72 72),Z999,Z999⟩,⟨Z1731,Z5532,Z1731,Z1731⟩,⟨(R u113 Z2553 113),(R Z7140 u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3762,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1193,(R (R Z4877 u8 8) u72 72),Z1193,Z1193⟩,⟨Z1996,Z5992,Z1996,Z1996⟩,⟨(R u120 Z2867 120),(R Z7655 u94 94),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u78 Z492 78),(R (R Z3995 u8 8) u72 72),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1410,Z5040,Z1410,Z1410⟩,⟨(R u107 Z2234 107),(R Z6458 u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u107 Z3028 107)⟩,⟨⟨(R Z775 u80 80),Z4394,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1603,(R Z5335 u84 84),Z1603,Z1603⟩,⟨(R u109 Z2363 109),(R Z6797 u94 94),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3264⟩,⟨⟨Z1070,(R (R (R (R Z4784 u8 8) u22 22) u72 72) u84 84),Z1070,Z1070⟩,⟨(R u43 Z1792 43),Z5566,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2602 113),(R Z7264 u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3522⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u84 84),Z3816,(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨(R u120 Z1236 120),Z4923,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z2049,Z6148,Z2049,Z2049⟩,⟨(R u120 Z2883 120),(R Z7738 u94 94),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4026 u8 8) u72 72),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u90 Z1442 90),(R Z5215 u22 22),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u43 Z2250 43),Z6532,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3082⟩,⟨⟨Z883,Z4560,Z883,Z883⟩,⟨Z1629,(R Z5380 u84 84),Z1629,Z1629⟩,⟨(R u49 Z2495 49),Z6843,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3306⟩,⟨⟨Z1128,(R (R (R Z4804 u8 8) u22 22) u72 72),Z1128,Z1128⟩,⟨Z1853,Z5705,Z1853,Z1853⟩,⟨(R u120 Z2660 120),(R Z7456 u94 94),(R u120 Z2660 120),(R u120 Z2660 120)⟩,Z3599⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3614,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u70 Z1140 70),(R (R (R Z4810 u8 8) u22 22) u72 72),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1863,Z5736,Z1863,Z1863⟩,⟨Z2681,Z7480,Z2681,Z2681⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3823,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R Z1275 u26 26),Z4932,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R Z2070 u56 56),Z6168,(R Z2070 u56 56),(R Z2070 u56 56)⟩,⟨(R u120 Z2888 120),(R Z7772 u94 94),(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4032 u8 8) u72 72),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u90 Z1451 90),Z5223,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u107 Z2271 107),Z6556,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3091⟩,⟨⟨(R u90 Z927 90),Z4592,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R u16 Z1635 16),(R Z5395 u84 84),(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨(R u113 Z2509 113),(R Z6850 u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R Z3313 u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3674,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1162,(R (R Z4842 u8 8) u72 72),Z1162,Z1162⟩,⟨Z1886,Z5777,Z1886,Z1886⟩,⟨Z2734,(R Z7534 u94 94),Z2734,Z2734⟩⟩,⟨⟨Z341,Z3864,Z341,Z341⟩,⟨(R u90 Z1347 90),(R Z4960 u22 22),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6340,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2952,(R Z7788 u94 94),Z2952,Z2952⟩⟩,⟨⟨(R Z614 u80 80),Z4104,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1510,Z5259,Z1510,Z1510⟩,⟨(R u109 Z2313 109),(R Z6598 u94 94),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u109 Z3139 109)⟩,⟨⟨(R Z986 u84 84),(R (R Z4734 u8 8) u72 72),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R (R Z1674 u80 80) u94 94),(R Z5492 u22 22),(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨(R u49 Z2526 49),(R Z7044 u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3415⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3721,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1182,(R (R Z4862 u8 8) u72 72),Z1182,Z1182⟩,⟨Z1955,Z5854,Z1955,Z1955⟩,⟨Z2785,(R Z7602 u94 94),Z2785,Z2785⟩⟩,⟨⟨(R u65 Z434 65),Z3898,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1387,Z5007,Z1387,Z1387⟩,⟨(R u43 Z2216 43),Z6400,(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u90 Z2987 90)⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R Z4308 u84 84),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1584,Z5296,Z1584,Z1584⟩,⟨(R u45 Z2331 45),Z6708,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3207 u94 94)⟩,⟨⟨Z1004,(R (R Z4770 u8 8) u72 72),Z1004,Z1004⟩,⟨Z1755,Z5546,Z1755,Z1755⟩,⟨(R u113 Z2558 113),Z7149,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3491⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3773,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1199,(R (R Z4884 u8 8) u72 72),Z1199,Z1199⟩,⟨(R Z2017 u47 47),Z6016,(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨(R u120 Z2872 120),Z7660,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u90 Z501 90),(R (R Z4008 u8 8) u72 72),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1419,Z5054,Z1419,Z1419⟩,⟨(R u107 Z2239 107),Z6472,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R Z3047 u127 127)⟩,⟨⟨(R u16 Z796 16),Z4416,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1612,(R Z5358 u84 84),Z1612,Z1612⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6819,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R u63 Z3271 63)⟩,⟨⟨Z1082,(R (R (R Z4790 u8 8) u72 72) u84 84),Z1082,Z1082⟩,⟨(R u107 Z1818 107),Z5579,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2614 113),(R Z7414 u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3633,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1150,(R (R Z4816 u8 8) u72 72),Z1150,Z1150⟩,⟨Z1870,Z5750,Z1870,Z1870⟩,⟨(R u49 Z2688 49),(R Z7503 u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3842,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1283 90),(R Z4942 u84 84),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2080,Z6296,Z2080,Z2080⟩,⟨(R u120 Z2892 120),(R Z7776 u94 94),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z567,(R (R Z4042 u8 8) u72 72),Z567,Z567⟩,⟨(R Z1464 u84 84),Z5227,(R Z1464 u84 84),(R Z1464 u84 84)⟩,⟨(R u107 Z2275 107),(R Z6572 u94 94),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3098⟩,⟨⟨Z957,Z4624,Z957,Z957⟩,⟨Z1640,(R Z5410 u84 84),Z1640,Z1640⟩,⟨(R u113 Z2513 113),(R Z6854 u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3683,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1166,(R (R Z4847 u8 8) u72 72),Z1166,Z1166⟩,⟨Z1890,Z5791,Z1890,Z1890⟩,⟨(R (R Z2756 u22 22) u56 56),(R Z7538 u94 94),(R (R Z2756 u22 22) u56 56),(R (R Z2756 u22 22) u56 56)⟩⟩,⟨⟨Z345,Z3874,Z345,Z345⟩,⟨(R (R u90 Z1354 90) u94 94),Z4968,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨Z2175,Z6356,Z2175,Z2175⟩,⟨(R Z2968 u26 26),(R Z7792 u94 94),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨Z618,Z4216,Z618,Z618⟩,⟨(R Z1516 u94 94),Z5266,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2319 109),Z6616,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3153 u127 127)⟩,⟨⟨Z992,(R (R Z4739 u8 8) u72 72),Z992,Z992⟩,⟨Z1678,(R Z5501 u22 22),Z1678,Z1678⟩,⟨(R u49 Z2530 49),(R Z7109 u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3737,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1186,(R (R Z4868 u8 8) u72 72),Z1186,Z1186⟩,⟨(R Z1969 u6 6),Z5898,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R Z2810 u56 56),(R Z7643 u94 94),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z474,(R (R Z3976 u8 8) u72 72),Z474,Z474⟩,⟨Z1394,Z5023,Z1394,Z1394⟩,⟨(R u107 Z2226 107),Z6420,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u90 Z2992 90)⟩,⟨⟨(R u16 Z729 16),(R Z4360 u22 22),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1589,Z5305,Z1589,Z1589⟩,⟨(R u45 Z2337 45),Z6779,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u63 Z3216 63)⟩,⟨⟨Z1008,(R (R Z4775 u8 8) u72 72),Z1008,Z1008⟩,⟨Z1778,Z5554,Z1778,Z1778⟩,⟨(R u49 Z2577 49),(R Z7206 u94 94),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3498⟩⟩,⟨⟨⟨Z176,Z3795,Z176,Z176⟩,⟨(R (R Z1223 u22 22) u56 56),(R (R Z4891 u8 8) u72 72),(R (R Z1223 u22 22) u56 56),(R (R Z1223 u22 22) u56 56)⟩,⟨Z2032,Z6112,Z2032,Z2032⟩,⟨(R u120 Z2876 120),(R Z7700 u94 94),(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨(R u90 Z505 90),(R (R Z4012 u8 8) u72 72),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1423,(R Z5202 u84 84),Z1423,Z1423⟩,⟨(R u43 Z2243 43),Z6488,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3067⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4496,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1622 u127 127),(R Z5370 u84 84),(R Z1622 u127 127),(R Z1622 u127 127)⟩,⟨Z2482,Z6823,Z2482,Z2482⟩,Z3280⟩,⟨⟨Z1091,(R (R (R Z4794 u8 8) u72 72) u84 84),Z1091,Z1091⟩,⟨Z1837,Z5661,Z1837,Z1837⟩,⟨Z2648,Z7428,Z2648,Z2648⟩,Z3555⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3641,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1154,(R (R Z4820 u8 8) u72 72),Z1154,Z1154⟩,⟨Z1877,Z5759,Z1877,Z1877⟩,⟨(R u113 Z2713 113),Z7508,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3849,(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1293,(R Z4947 u84 84),Z1293,Z1293⟩,⟨(R u120 Z2087 120),Z6312,(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R u113 Z2921 113),(R Z7780 u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z579,Z4068,Z579,Z579⟩,⟨Z1469,Z5247,Z1469,Z1469⟩,⟨(R u45 Z2298 45),(R Z6580 u94 94),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3102⟩,⟨⟨Z962,Z4644,Z962,Z962⟩,⟨(R u16 Z1645 16),(R Z5429 u22 22),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨(R u113 Z2518 113),Z6864,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3708,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1173,(R (R Z4852 u8 8) u72 72),Z1173,Z1173⟩,⟨(R u109 Z1918 109),Z5809,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u120 Z2763 120),(R Z7569 u94 94),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R Z349 u72 72),Z3880,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R (R u90 Z1359 90) u94 94),Z4972,(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2179,(R Z6368 u94 94),Z2179,Z2179⟩,⟨Z2975,Z7802,Z2975,Z2975⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4248,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R (R Z1541 u22 22) u26 26),Z5272,(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,⟨(R u109 Z2323 109),Z6628,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3171⟩,⟨⟨Z996,(R (R Z4743 u8 8) u72 72),Z996,Z996⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5526,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2550 113),(R Z7137 u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3759,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1190,(R (R Z4873 u8 8) u72 72),Z1190,Z1190⟩,⟨(R u70 Z1988 70),Z5980,(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R u120 Z2820 120),(R Z7652 u94 94),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u78 Z486 78),(R (R (R Z3988 u8 8) u72 72) u84 84),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1407,Z5033,Z1407,Z1407⟩,⟨(R u107 Z2230 107),Z6448,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u63 (R u43 Z3011 43) 63)⟩,⟨⟨(R Z772 u80 80),Z4386,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1599,(R Z5330 u84 84),Z1599,Z1599⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6790,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,(R u63 (R Z3235 u47 47) 63)⟩,⟨⟨(R Z1065 u22 22),(R (R Z4779 u8 8) u72 72),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1782,Z5561,Z1782,Z1782⟩,⟨(R u49 Z2588 49),(R Z7257 u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3517⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z3811,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R (R (R Z1227 u8 8) u22 22) u56 56),(R (R Z4901 u8 8) u72 72),(R (R (R Z1227 u8 8) u22 22) u56 56),(R (R (R Z1227 u8 8) u22 22) u56 56)⟩,⟨Z2046,Z6132,Z2046,Z2046⟩,⟨(R u120 Z2880 120),(R Z7735 u94 94),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4020 u8 8) u72 72),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1433,(R Z5210 u22 22),Z1433,Z1433⟩,⟨(R u43 Z2247 43),Z6516,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3076⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4534,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1626,(R Z5376 u84 84),Z1626,Z1626⟩,⟨(R Z2486 u80 80),(R Z6830 u94 94),(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3303⟩,⟨⟨(R u70 Z1124 70),(R (R (R Z4801 u8 8) u22 22) u72 72),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1847,Z5693,Z1847,Z1847⟩,⟨(R Z2653 u56 56),(R Z7453 u94 94),(R Z2653 u56 56),(R Z2653 u56 56)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3654,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1158,(R (R Z4838 u8 8) u72 72),Z1158,Z1158⟩,⟨Z1882,Z5769,Z1882,Z1882⟩,⟨(R u113 Z2720 113),Z7530,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z300,Z3860,Z300,Z300⟩,⟨(R u90 Z1337 90),(R Z4955 u22 22),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6324,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u113 Z2937 113),(R Z7784 u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z605,Z4088,Z605,Z605⟩,⟨Z1483,Z5253,Z1483,Z1483⟩,⟨(R u45 Z2307 45),(R Z6588 u94 94),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u63 (R u45 Z3108 45) 63)⟩,⟨⟨Z982,Z4701,Z982,Z982⟩,⟨Z1660,(R Z5478 u22 22),Z1660,Z1660⟩,⟨Z2522,Z6873,Z2522,Z2522⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3715,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1178,(R (R Z4857 u8 8) u72 72),Z1178,Z1178⟩,⟨Z1943,Z5829,Z1943,Z1943⟩,⟨(R u120 Z2773 120),(R Z7598 u94 94),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z406,Z3884,Z406,Z406⟩,⟨Z1374,Z4977,Z1374,Z1374⟩,⟨Z2204,Z6384,Z2204,Z2204⟩,⟨(R u90 Z2982 90),Z7842,(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4280 u84 84),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u63 Z1576 63),Z5282,(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨(R u109 Z2327 109),Z6684,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3181⟩,⟨⟨Z1000,(R (R Z4748 u8 8) u72 72),Z1000,Z1000⟩,⟨Z1742,Z5537,Z1742,Z1742⟩,⟨(R u113 Z2554 113),(R Z7141 u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3763,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1194,(R (R Z4878 u8 8) u72 72),Z1194,Z1194⟩,⟨Z2003,(R Z5996 u94 94),Z2003,Z2003⟩,⟨(R u120 Z2868 120),(R Z7656 u94 94),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u78 Z496 78),(R (R Z3996 u8 8) u72 72),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1411,Z5042,Z1411,Z1411⟩,⟨(R u107 Z2235 107),(R Z6460 u94 94),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u107 Z3033 107)⟩,⟨⟨Z776,Z4398,Z776,Z776⟩,⟨Z1604,(R Z5338 u84 84),Z1604,Z1604⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6799,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,(R u63 Z3265 63)⟩,⟨⟨Z1071,(R (R (R Z4785 u8 8) u72 72) u84 84),Z1071,Z1071⟩,⟨(R u43 Z1793 43),Z5569,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2603 113),Z7399,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3524⟩⟩,⟨⟨⟨Z194,Z3817,Z194,Z194⟩,⟨(R u120 Z1242 120),Z4926,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z2050,Z6152,Z2050,Z2050⟩,⟨(R u120 Z2884 120),(R Z7740 u94 94),(R u120 Z2884 120),(R u120 Z2884 120)⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4028 u8 8) u72 72),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u90 Z1443 90),(R Z5216 u22 22),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u43 Z2251 43),(R Z6536 u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3083⟩,⟨⟨(R (R Z905 u22 22) u26 26),Z4568,(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨Z1630,(R Z5385 u84 84),Z1630,Z1630⟩,⟨(R u49 Z2505 49),Z6846,(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R u120 Z3307 120)⟩,⟨⟨(R u70 Z1131 70),(R (R (R Z4805 u8 8) u22 22) u72 72),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1856,Z5712,Z1856,Z1856⟩,⟨(R u120 Z2665 120),(R Z7457 u94 94),(R u120 Z2665 120),(R u120 Z2665 120)⟩,Z3601⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30245 ok30245)
