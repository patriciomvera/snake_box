import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s32546 : Store4 := (node (node (node (node (node (node (lf 5637) (lf 206101) (lf 16383181627452) (lf 5637)) (node (lf 14105727525) (lf 17343530989632) (lf 14105727525) (lf 14105727525)) (node (lf 60661447) (lf 8953894180286494) (lf 60661447) (lf 60661447)) (node (lf 27576901) (lf 5992768952880136) (lf 27576901) (lf 27576901))) (node (node (lf 27017945737) (lf 209221) (lf 27017945737) (lf 27017945737)) (node (lf 16241464267940) (lf 7189451003418640) (lf 16241464267940) (lf 16241464267940)) (node (lf 106063) (lf 17342305170478) (lf 106063) (lf 106063)) (node (lf 62772907) (lf 12254897001484) (lf 62772907) (lf 62772907))) (node (node (lf 21242377) (lf 221561) (lf 21242377) (lf 21242377)) (node (lf 64309909) (lf 7189452077160472) (lf 64309909) (lf 64309909)) (node (lf 7755433910044820) (lf 8739493974675520) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 66973427) (lf 11429460593700) (lf 66973427) (lf 66973427))) (node (node (lf 57750676) (lf 17068644167710) (lf 57750676) (lf 57750676)) (node (lf 17062723127) (lf 7892865451577374) (lf 17062723127) (lf 17062723127)) (node (lf 128723) (lf 8954181137791096) (lf 128723) (lf 128723)) (node (lf 34560931519) (lf 16240104994854) (lf 34560931519) (lf 34560931519)))) (node (node (node (lf 83595) (lf 202021) (lf 8389849811308612) (lf 83595)) (node (lf 44386953) (lf 54101582) (lf 44386953) (lf 44386953)) (node (lf 31325523653) (lf 7895065817026600) (lf 31325523653) (lf 31325523653)) (node (lf 64342693) (lf 9019312169836552) (lf 64342693) (lf 64342693))) (node (node (lf 44906123) (lf 217429) (lf 44906123) (lf 44906123)) (node (lf 14910510631) (lf 7190825392963600) (lf 14910510631) (lf 14910510631)) (node (lf 8389164252632262) (lf 55617582) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 34019318445) (lf 16791205077004) (lf 34019318445) (lf 34019318445))) (node (node (lf 76309) (lf 13420736819216) (lf 76309) (lf 76309)) (node (lf 93849) (lf 7893826718952472) (lf 93849) (lf 93849)) (node (lf 111255) (lf 34141699136) (lf 111255) (lf 111255)) (node (lf 34559355625) (lf 9018903611069476) (lf 34559355625) (lf 34559355625))) (node (node (lf 7824008685366414) (lf 13770112929836) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 34276212411) (lf 15414394379294) (lf 34276212411) (lf 34276212411)) (node (lf 115421) (lf 29973575716) (lf 115421) (lf 115421)) (node (lf 17347428929) (lf 12254899627050) (lf 17347428929) (lf 17347428929)))) (node (node (node (lf 51712645) (lf 216367) (lf 51712645) (lf 51712645)) (node (lf 31586604683) (lf 66123843) (lf 31586604683) (lf 31586604683)) (node (lf 8177645701663880) (lf 12804923350060) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 60657319) (lf 8177086256685064) (lf 60657319) (lf 60657319))) (node (node (lf 4866634042318787590) (lf 215393) (lf 4866634042318787590) (lf 4866634042318787590)) (node (lf 8737018385) (lf 8951006083193872) (lf 8737018385) (lf 8737018385)) (node (lf 11827525788405776) (lf 8949636793922614) (lf 11827525788405776) (lf 11827525788405776)) (node (lf 34154075342) (lf 16799258171404) (lf 34154075342) (lf 34154075342))) (node (node (lf 8139287) (lf 13421544225816) (lf 8139287) (lf 8139287)) (node (lf 17068247830680) (lf 8879676339552280) (lf 17068247830680) (lf 17068247830680)) (node (lf 31769177) (lf 28507678796) (lf 31769177) (lf 31769177)) (node (lf 66451131) (lf 16239836559396) (lf 66451131) (lf 66451131))) (node (node (lf 85667) (lf 28505319470) (lf 85667) (lf 85667)) (node (lf 17070641) (lf 7894102402167838) (lf 17070641) (lf 17070641)) (node (lf 33866321) (lf 31733897276) (lf 33866321) (lf 33866321)) (node (lf 17695063011520) (lf 9023439901874218) (lf 17695063011520) (lf 17695063011520)))) (node (node (node (lf 43855495) (lf 212283) (lf 43855495) (lf 43855495)) (node (lf 14641550861) (lf 20438855696) (lf 14641550861) (lf 14641550861)) (node (lf 5984586550283113540) (lf 8881878047178796) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 16042568028328) (lf 12254091692044) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 2285640201) (lf 207213) (lf 2285640201) (lf 2285640201)) (node (lf 10774259140674578) (lf 6766277536267288) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 43603) (lf 34139077686) (lf 43603) (lf 43603)) (node (lf 34022484693) (lf 13075775780878) (lf 34022484693) (lf 34022484693))) (node (node (lf 40185481) (lf 51195928) (lf 40185481) (lf 40185481)) (node (lf 17205014647962) (lf 8740313239693336) (lf 17205014647962) (lf 17205014647962)) (node (lf 48733) (lf 34145369166) (lf 48733) (lf 48733)) (node (lf 34560407277) (lf 9023439096567844) (lf 34560407277) (lf 34560407277))) (node (node (lf 5298136284355380230) (lf 14044994508858) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 5839625836689654788) (lf 27421874206) (lf 5839625836689654788) (lf 5839625836689654788)) (node (lf 124645) (lf 17610473216008) (lf 124645) (lf 124645)) (node (lf 222127) (lf 8319478650687538) (lf 222127) (lf 222127))))) (node (node (node (node (lf 9739) (lf 214297) (lf 17623358165052) (lf 9739)) (node (lf 44388005) (lf 14595423774792) (lf 44388005) (lf 44388005)) (node (lf 14112034373) (lf 13216704912424) (lf 14112034373) (lf 14112034373)) (node (lf 28625445) (lf 7329775102217224) (lf 28625445) (lf 28625445))) (node (node (lf 7047339141565572) (lf 216393) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 6589011495) (lf 8737563386861584) (lf 6589011495) (lf 6589011495)) (node (lf 14918913551) (lf 50364462) (lf 14918913551) (lf 14918913551)) (node (lf 16805844557) (lf 14316489167884) (lf 16805844557) (lf 16805844557))) (node (node (lf 28097979023) (lf 212349) (lf 28097979023) (lf 28097979023)) (node (lf 10915272581735462) (lf 23125317656) (lf 10915272581735462) (lf 10915272581735462)) (node (lf 48729) (lf 8950875086690368) (lf 48729) (lf 48729)) (node (lf 8953906156129462) (lf 8174203796737060) (lf 8953906156129462) (lf 8953906156129462))) (node (node (lf 112788) (lf 26216520744) (lf 112788) (lf 112788)) (node (lf 8471211567) (lf 6556134180149278) (lf 8471211567) (lf 8471211567)) (node (lf 128667) (lf 29973563404) (lf 128667) (lf 128667)) (node (lf 34290392767) (lf 9020278269049894) (lf 34290392767) (lf 34290392767)))) (node (node (node (lf 68101) (lf 197927) (lf 8389851421921360) (lf 68101)) (node (lf 61170345) (lf 55674452) (lf 61170345) (lf 61170345)) (node (lf 31327621829) (lf 27424495656) (lf 31327621829) (lf 31327621829)) (node (lf 29151847) (lf 13074970474504) (lf 29151847) (lf 29151847))) (node (node (lf 9432437527680004) (lf 213335) (lf 9432437527680004) (lf 9432437527680004)) (node (lf 8468057615) (lf 25807585296) (lf 8468057615) (lf 8468057615)) (node (lf 8389164117101710) (lf 17347405463598) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 17349179185324) (lf 26324531212) (lf 17349179185324) (lf 17349179185324))) (node (node (lf 40184467) (lf 13425300239376) (lf 40184467) (lf 40184467)) (node (lf 65367721) (lf 8949357889481752) (lf 65367721) (lf 65367721)) (node (lf 114375) (lf 27432884296) (lf 114375) (lf 114375)) (node (lf 65399513) (lf 8315628480913444) (lf 65399513) (lf 65399513))) (node (node (lf 17055249) (lf 45123116) (lf 17055249) (lf 17055249)) (node (lf 25684700831) (lf 6556821374921758) (lf 25684700831) (lf 25684700831)) (node (lf 66435789) (lf 15349988228134) (lf 66435789) (lf 66435789)) (node (lf 17345856065) (lf 14316489177130) (lf 17345856065) (lf 17345856065)))) (node (node (node (lf 69127) (lf 207153) (lf 69127) (lf 69127)) (node (lf 8245948021818506) (lf 17350645315704) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 28088907) (lf 7894104281216044) (lf 28088907) (lf 28088907)) (node (lf 16267907625) (lf 9021511193108488) (lf 16267907625) (lf 16267907625))) (node (node (lf 21378702983) (lf 197987) (lf 21378702983) (lf 21378702983)) (node (lf 25950509737) (lf 8881874289082384) (lf 25950509737) (lf 25950509737)) (node (lf 30253883081) (lf 26891292726) (lf 30253883081) (lf 30253883081)) (node (lf 64875251) (lf 11289068849166) (lf 64875251) (lf 64875251))) (node (node (lf 48050839) (lf 26212326424) (lf 48050839) (lf 48050839)) (node (lf 8202774059) (lf 26883428376) (lf 8202774059) (lf 8202774059)) (node (lf 31765017) (lf 8881882342146124) (lf 31765017) (lf 31765017)) (node (lf 65922747) (lf 6909215659555876) (lf 65922747) (lf 65922747))) (node (node (lf 10276865685341188) (lf 33865660462) (lf 10276865685341188) (lf 10276865685341188)) (node (lf 11267803901884464) (lf 7190827272011806) (lf 11267803901884464) (lf 11267803901884464)) (node (lf 9022690991124688) (lf 34415116348) (lf 9022690991124688) (lf 9022690991124688)) (node (lf 17694793515200) (lf 15966568216624) (lf 17694793515200) (lf 17694793515200)))) (node (node (node (lf 9804456457) (lf 205117) (lf 9804456457) (lf 9804456457)) (node (lf 8200149517) (lf 6414432739015696) (lf 8200149517) (lf 8200149517)) (node (lf 31864494795) (lf 34136456236) (lf 31864494795) (lf 31864494795)) (node (lf 120427) (lf 14315683858444) (lf 120427) (lf 120427))) (node (node (lf 4464137) (lf 209263) (lf 4464137) (lf 4464137)) (node (lf 63794867) (lf 7892177451498520) (lf 63794867) (lf 63794867)) (node (lf 124627) (lf 26892341306) (lf 124627) (lf 124627)) (node (lf 66448101) (lf 16236883769358) (lf 66448101) (lf 66448101))) (node (node (lf 79387) (lf 11841668929566) (lf 79387) (lf 79387)) (node (lf 16794286637) (lf 8881875362824216) (lf 16794286637) (lf 16794286637)) (node (lf 63059) (lf 33341632596) (lf 63059) (lf 63059)) (node (lf 17626208790764) (lf 6907841538446374) (lf 17626208790764) (lf 17626208790764))) (node (node (lf 15829951401634) (lf 51213370) (lf 15829951401634) (lf 15829951401634)) (node (lf 27567426181) (lf 7895889108576286) (lf 27567426181) (lf 27567426181)) (node (lf 124647) (lf 9016975707610120) (lf 124647) (lf 124647)) (node (lf 206089) (lf 15968447265852) (lf 206089) (lf 206089))))) (node (node (node (node (lf 75397) (lf 210207) (lf 17624163474492) (lf 75397)) (node (lf 23800925833) (lf 14595960645708) (lf 23800925833) (lf 23800925833)) (node (lf 14114132549) (lf 17339889245224) (lf 14114132549) (lf 14114132549)) (node (lf 62247653) (lf 9018624975064072) (lf 62247653) (lf 62247653))) (node (node (lf 7048439728771716) (lf 210255) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 8468586023) (lf 6767925729979408) (lf 8468586023) (lf 8468586023)) (node (lf 6020685853485730830) (lf 15420031537198) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 12814616116631596) (lf 17615036634124) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 14317311564936) (lf 210303) (lf 14317311564936) (lf 14317311564936)) (node (lf 50163367) (lf 14588952206360) (lf 50163367) (lf 50163367)) (node (lf 61011) (lf 28504533056) (lf 61011) (lf 61011)) (node (lf 6777925770117435480) (lf 6204153822991396) (lf 6777925770117435480) (lf 6777925770117435480))) (node (node (lf 16530959) (lf 15415754145832) (lf 16530959) (lf 16530959)) (node (lf 17062196783) (lf 23126890526) (lf 17062196783) (lf 17062196783)) (node (lf 25475661) (lf 58488844) (lf 25475661) (lf 25475661)) (node (lf 9024755801373886) (lf 8389845784776742) (lf 9024755801373886) (lf 9024755801373886)))) (node (node (node (lf 5511685) (lf 208167) (lf 9023997979191400) (lf 5511685)) (node (lf 7931189803) (lf 58820192) (lf 7931189803) (lf 7931189803)) (node (lf 31325522569) (lf 28498241576) (lf 31325522569) (lf 31325522569)) (node (lf 62771943) (lf 16236078462984) (lf 62771943) (lf 62771943))) (node (node (lf 9434640309031940) (lf 210267) (lf 9434640309031940) (lf 9434640309031940)) (node (lf 5444222897855681574) (lf 7191375148781584) (lf 5444222897855681574) (lf 5444222897855681574)) (node (lf 10892384785) (lf 66649134) (lf 10892384785) (lf 10892384785)) (node (lf 17074789935) (lf 31972685836) (lf 17074789935) (lf 17074789935))) (node (node (lf 78485) (lf 13770105589776) (lf 78485) (lf 78485)) (node (lf 127681) (lf 8949632767390744) (lf 127681) (lf 127681)) (node (lf 126615) (lf 28506630216) (lf 126615) (lf 126615)) (node (lf 9024343486091480) (lf 12254094320676) (lf 9024343486091480) (lf 9024343486091480))) (node (node (lf 25440785) (lf 17477875334188) (lf 25440785) (lf 25440785)) (node (lf 13219823971486) (lf 24469072926) (lf 13219823971486) (lf 13219823971486)) (node (lf 48719) (lf 29976721456) (lf 48719) (lf 48719)) (node (lf 34560930529) (lf 17615036643370) (lf 34560930529) (lf 34560930529)))) (node (node (node (lf 18632199) (lf 202035) (lf 18632199) (lf 18632199)) (node (lf 8200149547) (lf 6062176698642448) (lf 8200149547) (lf 8200149547)) (node (lf 54367883) (lf 26888671276) (lf 54367883) (lf 54367883)) (node (lf 33481412297) (lf 9023985094289416) (lf 33481412297) (lf 33481412297))) (node (node (lf 27824823943) (lf 209251) (lf 27824823943) (lf 27824823943)) (node (lf 25816291496) (lf 34129116176) (lf 25816291496) (lf 25816291496)) (node (lf 28105347729) (lf 27696602166) (lf 28105347729) (lf 28105347729)) (node (lf 16808995413) (lf 9018488341415950) (lf 16808995413) (lf 16808995413))) (node (node (lf 48053911) (lf 13770107686936) (lf 48053911) (lf 48053911)) (node (lf 25684698779) (lf 27420301336) (lf 25684698779) (lf 25684698779)) (node (lf 56994457) (lf 34144844876) (lf 56994457) (lf 56994457)) (node (lf 17346914925) (lf 8176265381054500) (lf 17346914925) (lf 17346914925))) (node (node (lf 10280714512909316) (lf 14044993460278) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 67470001) (lf 25811255326) (lf 67470001) (lf 67470001)) (node (lf 17622443339984) (lf 17620555857982) (lf 17622443339984) (lf 17622443339984)) (node (lf 201987) (lf 17615841949744) (lf 201987) (lf 201987)))) (node (node (node (lf 4758336132710927364) (lf 213313) (lf 4758336132710927364) (lf 4758336132710927364)) (node (lf 14645746213) (lf 7892176377756688) (lf 14645746213) (lf 14645746213)) (node (lf 31867642573) (lf 12806265531438) (lf 31867642573) (lf 31867642573)) (node (lf 32298539) (lf 16789594458124) (lf 32298539) (lf 32298539))) (node (node (lf 10884489743) (lf 207221) (lf 10884489743) (lf 10884489743)) (node (lf 91813) (lf 6766964731039768) (lf 91813) (lf 91813)) (node (lf 12504566293) (lf 28502960186) (lf 12504566293) (lf 12504566293)) (node (lf 33354359) (lf 8601361114520590) (lf 33354359) (lf 33354359))) (node (node (lf 79499) (lf 13426109218846) (lf 79499) (lf 79499)) (node (lf 21732014455340) (lf 34131213336) (lf 21732014455340) (lf 21732014455340)) (node (lf 113363) (lf 33881651296) (lf 113363) (lf 113363)) (node (lf 17626207213788) (lf 8174891259944998) (lf 17626207213788) (lf 17626207213788))) (node (node (lf 86569) (lf 14044996081728) (lf 86569) (lf 86569)) (node (lf 8036632260609156) (lf 30106239006) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 120515) (lf 6203737748031496) (lf 120515) (lf 120515)) (node (lf 203021) (lf 14319978842172) (lf 203021) (lf 203021))))) (node (node (node (node (lf 75399) (lf 218399) (lf 9023167708319806) (lf 75399)) (node (lf 31317118601) (lf 17344739735628) (lf 31317118601) (lf 31317118601)) (node (lf 5912387943877872708) (lf 25813876776) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 64346853) (lf 8174474916549640) (lf 64346853) (lf 64346853))) (node (node (lf 11279883) (lf 201041) (lf 11279883) (lf 11279883)) (node (lf 14914708015) (lf 7894100523119632) (lf 14914708015) (lf 14914708015)) (node (lf 28105870991) (lf 17069842143278) (lf 28105870991) (lf 28105870991)) (node (lf 34019333805) (lf 14317294477324) (lf 34019333805) (lf 34019333805))) (node (node (lf 13380115) (lf 217471) (lf 13380115) (lf 13380115)) (node (lf 25683650215) (lf 17337741761560) (lf 25683650215) (lf 25683650215)) (node (lf 6165082517612825622) (lf 8881880731533376) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 13238136269754456) (lf 7330053738222628) (lf 13238136269754456) (lf 13238136269754456))) (node (node (lf 15277104901262) (lf 12530072972332) (lf 15277104901262) (lf 15277104901262)) (node (lf 17062194719) (lf 12528165346334) (lf 17062194719) (lf 17062194719)) (node (lf 32815693) (lf 15349981936654) (lf 32815693) (lf 32815693)) (node (lf 17347443297) (lf 6908254392180778) (lf 17347443297) (lf 17347443297)))) (node (node (node (lf 18098693) (lf 204075) (lf 18098693) (lf 18098693)) (node (lf 5372024290913567754) (lf 65095288) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 8177645701663940) (lf 33330098216) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 64872167) (lf 7331424369671176) (lf 64872167) (lf 64872167))) (node (node (lf 10611335695) (lf 221531) (lf 10611335695) (lf 10611335695)) (node (lf 6589012497) (lf 7895337473710096) (lf 6589012497) (lf 6589012497)) (node (lf 13040392777) (lf 6768205708162102) (lf 13040392777) (lf 13040392777)) (node (lf 34288291535) (lf 17618526308364) (lf 34288291535) (lf 34288291535))) (node (node (lf 55913093) (lf 17068640497680) (lf 55913093) (lf 55913093)) (node (lf 50680473) (lf 7472301445513240) (lf 50680473) (lf 50680473)) (node (lf 23374409) (lf 34143796296) (lf 23374409) (lf 23374409)) (node (lf 33355323) (lf 13078728570916) (lf 33355323) (lf 33355323))) (node (node (lf 20003) (lf 26222821422) (lf 20003) (lf 20003)) (node (lf 17480567057566) (lf 6768202486936606) (lf 17480567057566) (lf 17480567057566)) (node (lf 114383) (lf 28374507580) (lf 114383) (lf 114383)) (node (lf 34560406209) (lf 8176266186360874) (lf 34560406209) (lf 34560406209)))) (node (node (node (lf 52236935) (lf 214327) (lf 52236935) (lf 52236935)) (node (lf 6051088909) (lf 6765864145661968) (lf 6051088909) (lf 6051088909)) (node (lf 14651005509) (lf 8739903607184428) (lf 14651005509) (lf 14651005509)) (node (lf 31332864681) (lf 16236883745804) (lf 31332864681) (lf 31332864681))) (node (node (lf 14177456430730) (lf 207209) (lf 14177456430730) (lf 14177456430730)) (node (lf 13217941246096) (lf 5921852599843864) (lf 13217941246096) (lf 13217941246096)) (node (lf 14390073069712) (lf 8741141899952182) (lf 14390073069712) (lf 14390073069712)) (node (lf 34022484723) (lf 8174475721856014) (lf 34022484723) (lf 34022484723))) (node (node (lf 6564361) (lf 15419375140888) (lf 6564361) (lf 6564361)) (node (lf 13081846043802) (lf 7895475986406424) (lf 13081846043802) (lf 13081846043802)) (node (lf 65385161) (lf 28508203086) (lf 65385161) (lf 65385161)) (node (lf 6849983639570143324) (lf 8319476771639332) (lf 6849983639570143324) (lf 6849983639570143324))) (node (node (lf 8033879178167428) (lf 51211318) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 102083) (lf 26885001246) (lf 102083) (lf 102083)) (node (lf 58987) (lf 12112894105608) (lf 58987) (lf 58987)) (node (lf 207763) (lf 16241715607602) (lf 207763) (lf 207763)))) (node (node (node (lf 27022135943) (lf 200005) (lf 27022135943) (lf 27022135943)) (node (lf 31856089771) (lf 11564211523600) (lf 31856089771) (lf 31856089771)) (node (lf 16245767640260) (lf 13219120837678) (lf 16245767640260) (lf 16245767640260)) (node (lf 62248651) (lf 14315952294924) (lf 62248651) (lf 62248651))) (node (node (lf 12853773) (lf 214393) (lf 12853773) (lf 12853773)) (node (lf 64317093) (lf 8737289582694424) (lf 64317093) (lf 64317093)) (node (lf 6128983214411523092) (lf 33871689786) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 65400563) (lf 17612083853332) (lf 65400563) (lf 65400563))) (node (node (lf 49102491) (lf 15415081746462) (lf 49102491) (lf 49102491)) (node (lf 8740697631) (lf 11566090571806) (lf 8740697631) (lf 8740697631)) (node (lf 114379) (lf 8954177916565600) (lf 114379) (lf 114379)) (node (lf 6886012574028577854) (lf 13078997006374) (lf 6886012574028577854) (lf 6886012574028577854))) (node (node (lf 6587436553) (lf 50415168) (lf 6587436553) (lf 6587436553)) (node (lf 19172871) (lf 33327476766) (lf 19172871) (lf 19172871)) (node (lf 8530729332999330) (lf 7329637663262728) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 200975) (lf 16793889441852) (lf 200975) (lf 200975)))))) (node (node (node (node (node (lf 9733) (lf 208149) (lf 17620136927292) (lf 9733)) (node (lf 14103628297) (lf 17480969944128) (lf 14103628297) (lf 14103628297)) (node (lf 54365831) (lf 8954169058195486) (lf 54365831) (lf 54365831)) (node (lf 27576869) (lf 6203875186985992) (lf 27576869) (lf 27576869))) (node (node (lf 27022140041) (lf 211273) (lf 27022140041) (lf 27022140041)) (node (lf 31721609898) (lf 7259819748120592) (lf 31721609898) (lf 31721609898)) (node (lf 10892381711) (lf 17479744648238) (lf 10892381711) (lf 10892381711)) (node (lf 65918635) (lf 22832763916) (lf 65918635) (lf 65918635))) (node (node (lf 10884489737) (lf 199555) (lf 10884489737) (lf 10884489737)) (node (lf 93751) (lf 7259820821862424) (lf 93751) (lf 93751)) (node (lf 8600134121530516) (lf 7895343916161088) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 64874167) (lf 6696460157996068) (lf 64874167) (lf 64874167))) (node (node (lf 57750676) (lf 17339227109406) (lf 57750676) (lf 57750676)) (node (lf 8740691487) (lf 22590017566) (lf 8740691487) (lf 8740691487)) (node (lf 108187) (lf 28355622920) (lf 108187) (lf 108187)) (node (lf 34560929471) (lf 16377544472614) (lf 34560929471) (lf 34560929471)))) (node (node (node (lf 99979) (lf 204069) (lf 8600956045414468) (lf 99979)) (node (lf 61166245) (lf 15421659725908) (lf 61166245) (lf 61166245)) (node (lf 31327621831) (lf 26887622696) (lf 31327621831) (lf 31327621831)) (node (lf 60132005) (lf 12250336224264) (lf 60132005) (lf 60132005))) (node (node (lf 53302923) (lf 218453) (lf 53302923) (lf 53302923)) (node (lf 8468059663) (lf 7261194137665552) (lf 8468059663) (lf 8468059663)) (node (lf 7825252091006094) (lf 17483234322478) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 17349179197644) (lf 17615841943564) (lf 17349179197644) (lf 17349179197644))) (node (node (lf 11415071251) (lf 13421542128656) (lf 11415071251) (lf 11415071251)) (node (lf 127671) (lf 24467500056) (lf 127671) (lf 127671)) (node (lf 108231) (lf 8883529998987328) (lf 108231) (lf 108231)) (node (lf 67498741) (lf 12116655366180) (lf 67498741) (lf 67498741))) (node (node (lf 8139281) (lf 14044990838828) (lf 8139281) (lf 8139281)) (node (lf 25954184863) (lf 41442334) (lf 25954184863) (lf 25954184863)) (node (lf 58043085) (lf 17620549042212) (lf 58043085) (lf 58043085)) (node (lf 17346916961) (lf 8315766725174314) (lf 17346916961) (lf 17346916961)))) (node (node (node (lf 43330181) (lf 198961) (lf 43330181) (lf 43330181)) (node (lf 12804953031818) (lf 66160252) (lf 12804953031818) (lf 12804953031818)) (node (lf 8177645701662856) (lf 45112364) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 8671741968485542) (lf 8317823746088968) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 4866635141830415366) (lf 217441) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 5478632320136138768) (lf 28491950096) (lf 5478632320136138768) (lf 5478632320136138768)) (node (lf 28105874121) (lf 7190830493237302) (lf 28105874121) (lf 28105874121)) (node (lf 34154073294) (lf 17623895037964) (lf 34154073294) (lf 34154073294))) (node (node (lf 14430743) (lf 13422886408216) (lf 14430743) (lf 14430743)) (node (lf 95803) (lf 8950045084254232) (lf 95803) (lf 95803)) (node (lf 25473561) (lf 8951426453121100) (lf 25473561) (lf 25473561)) (node (lf 66975475) (lf 16377276037156) (lf 66975475) (lf 66975475))) (node (node (lf 87715) (lf 30115938350) (lf 87715) (lf 87715)) (node (lf 17331157553) (lf 25005945886) (lf 17331157553) (lf 17331157553)) (node (lf 6345578553394901072) (lf 31999188028) (lf 6345578553394901072) (lf 6345578553394901072)) (node (lf 9059872261914816) (lf 13080339183664) (lf 9059872261914816) (lf 9059872261914816)))) (node (node (node (lf 52252295) (lf 219451) (lf 52252295) (lf 52252295)) (node (lf 8200149541) (lf 8736188997316624) (lf 8200149541) (lf 8200149541)) (node (lf 5984586550283113484) (lf 8952246791880748) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 8741766846058664) (lf 22027454476) (lf 8741766846058664) (lf 8741766846058664))) (node (node (lf 4464141) (lf 209261) (lf 4464141) (lf 4464141)) (node (lf 10774259677545490) (lf 7047752515075096) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 58963) (lf 7894518477127738) (lf 58963) (lf 58963)) (node (lf 66450165) (lf 13488094214158) (lf 66450165) (lf 66450165))) (node (node (lf 40184457) (lf 17068642594840) (lf 40184457) (lf 40184457)) (node (lf 8740173357) (lf 8951419473799192) (lf 8740173357) (lf 8740173357)) (node (lf 47691) (lf 30120394836) (lf 47691) (lf 47691)) (node (lf 34560404205) (lf 9023988852385828) (lf 34560404205) (lf 34560404205))) (node (node (lf 5299825134215644166) (lf 14594750326842) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 5840188786643076100) (lf 8739764289181726) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 117443) (lf 6202225919532040) (lf 117443) (lf 117443)) (node (lf 198921) (lf 8389847395389490) (lf 198921) (lf 198921))))) (node (node (node (node (lf 4650039322884967428) (lf 217369) (lf 16386939738172) (lf 4650039322884967428)) (node (lf 22726658697) (lf 52528712) (lf 22726658697) (lf 22726658697)) (node (lf 9816541705) (lf 14591099690024) (lf 9816541705) (lf 9816541705)) (node (lf 30722629) (lf 8174200038640648) (lf 30722629) (lf 30722629))) (node (node (lf 7048438653193348) (lf 211277) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 8468586027) (lf 8948669620967440) (lf 8468586027) (lf 8468586027)) (node (lf 6020685853485732934) (lf 17068231524398) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 16805841485) (lf 15965762901004) (lf 16805841485) (lf 16805841485))) (node (node (lf 28097979017) (lf 213919) (lf 28097979017) (lf 28097979017)) (node (lf 10915272581735446) (lf 8737564460603416) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 45639) (lf 7473268886903872) (lf 45639) (lf 45639)) (node (lf 127609) (lf 8385310030842916) (lf 127609) (lf 127609))) (node (node (lf 81439) (lf 12529536101416) (lf 81439) (lf 81439)) (node (lf 8471211551) (lf 7048715393062942) (lf 8471211551) (lf 8471211551)) (node (lf 8811378329097370) (lf 29975139340) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 9024756340350174) (lf 8176265649489958) (lf 9024756340350174) (lf 9024756340350174)))) (node (node (node (lf 3412485) (lf 200999) (lf 9023994757965904) (lf 3412485)) (node (lf 31319216777) (lf 17345813477460) (lf 31319216777) (lf 31319216777)) (node (lf 28104297097) (lf 8950871865464872) (lf 28104297097) (lf 28104297097)) (node (lf 27577895) (lf 13487288907784) (lf 27577895) (lf 27577895))) (node (node (lf 9434636550935556) (lf 214359) (lf 9434636550935556) (lf 9434636550935556)) (node (lf 14914706983) (lf 8738937776406544) (lf 14914706983) (lf 14914706983)) (node (lf 107089) (lf 17484844941358) (lf 107089) (lf 107089)) (node (lf 8882779749193900) (lf 27938289676) (lf 8882779749193900) (lf 8882779749193900))) (node (node (lf 76435) (lf 13213483681296) (lf 76435) (lf 76435)) (node (lf 65367705) (lf 6768201681630232) (lf 65367705) (lf 65367705)) (node (lf 126687) (lf 8950876160432200) (lf 126687) (lf 126687)) (node (lf 67498729) (lf 8385997225615396) (lf 67498729) (lf 67498729))) (node (node (lf 25443857) (lf 51206188) (lf 25443857) (lf 25443857)) (node (lf 34275686071) (lf 6767927609027614) (lf 34275686071) (lf 34275686071)) (node (lf 113357) (lf 15348110221354) (lf 113357) (lf 113357)) (node (lf 34560932601) (lf 15965762910250) (lf 34560932601) (lf 34560932601)))) (node (node (node (lf 3936775) (lf 208177) (lf 3936775) (lf 3936775)) (node (lf 16105366963338) (lf 17488084270200) (lf 16105366963338) (lf 16105366963338)) (node (lf 20223499) (lf 25009615916) (lf 20223499) (lf 20223499)) (node (lf 12674634408839240) (lf 8389841758244872) (lf 12674634408839240) (lf 12674634408839240))) (node (node (lf 27821153927) (lf 202083) (lf 27821153927) (lf 27821153927)) (node (lf 23801975441) (lf 8952243033784336) (lf 23801975441) (lf 23801975441)) (node (lf 28105872017) (lf 7895342573983798) (lf 28105872017) (lf 28105872017)) (node (lf 8813030826419378) (lf 6696319766251534) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 41758355) (lf 13424765463576) (lf 41758355) (lf 41758355)) (node (lf 8471209515) (lf 8739488605966360) (lf 8471209515) (lf 8471209515)) (node (lf 59093717) (lf 8952251086848076) (lf 59093717) (lf 59093717)) (node (lf 65918651) (lf 7331428127767588) (lf 65918651) (lf 65918651))) (node (node (lf 10280714513697314) (lf 33874049070) (lf 10280714513697314) (lf 10280714513697314)) (node (lf 50691761) (lf 7261196016713758) (lf 50691761) (lf 50691761)) (node (lf 15491736383696) (lf 34393341500) (lf 15491736383696) (lf 15491736383696)) (node (lf 197891) (lf 16241447172144) (lf 197891) (lf 197891)))) (node (node (node (lf 9808650761) (lf 208189) (lf 9808650761) (lf 9808650761)) (node (lf 14645748269) (lf 6555170228419600) (lf 14645748269) (lf 14645748269)) (node (lf 31863445189) (lf 8883527314632748) (lf 31863445189) (lf 31863445189)) (node (lf 29153899) (lf 15964957591564) (lf 29153899) (lf 29153899))) (node (node (lf 6581132809) (lf 218023) (lf 6581132809) (lf 6581132809)) (node (lf 49112723) (lf 21246262296) (lf 49112723) (lf 49112723)) (node (lf 108179) (lf 27429214266) (lf 108179) (lf 108179)) (node (lf 66448085) (lf 16374323247118) (lf 66448085) (lf 66448085))) (node (node (lf 15482395) (lf 13423424854046) (lf 15482395) (lf 15482395)) (node (lf 21723960603692) (lf 8952244107526168) (lf 21723960603692) (lf 21723960603692)) (node (lf 63051) (lf 33878505556) (lf 63051) (lf 63051)) (node (lf 17626208790748) (lf 8174478943081510) (lf 17626208790748) (lf 17626208790748))) (node (node (lf 15828072088710) (lf 17343529416762) (lf 15828072088710) (lf 15828072088710)) (node (lf 8036632798268098) (lf 28495620126) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 118467) (lf 10188751906824) (lf 118467) (lf 118467)) (node (lf 208137) (lf 16243326221372) (lf 208137) (lf 208137))))) (node (node (node (node (lf 83589) (lf 213279) (lf 17624968783932) (lf 83589)) (node (lf 31319216807) (lf 15420594372684) (lf 31319216807) (lf 31319216807)) (node (lf 10890807817) (lf 24471694376) (lf 10890807817) (lf 10890807817)) (node (lf 64344805) (lf 6204150064894984) (lf 64344805) (lf 64344805))) (node (node (lf 71179) (lf 213327) (lf 71179) (lf 71179)) (node (lf 6589009423) (lf 7893825645210640) (lf 6589009423) (lf 6589009423)) (node (lf 32132931275) (lf 14183613110318) (lf 32132931275) (lf 32132931275)) (node (lf 6561611424266754092) (lf 23638073356) (lf 6561611424266754092) (lf 6561611424266754092))) (node (node (lf 27963499150) (lf 211867) (lf 27963499150) (lf 27963499150)) (node (lf 50163351) (lf 15413589072920) (lf 50163351) (lf 50163351)) (node (lf 60999) (lf 8740318608402496) (lf 60999) (lf 60999)) (node (lf 13238136269760616) (lf 6274522567693348) (lf 13238136269760616) (lf 13238136269760616))) (node (node (lf 5155429569463331854) (lf 15419379335208) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 17062196767) (lf 8737565265909790) (lf 17062196767) (lf 17062196767)) (node (lf 32817757) (lf 15348102881294) (lf 32817757) (lf 32817757)) (node (lf 8989227831901374) (lf 8601226896791590) (lf 8989227831901374) (lf 8989227831901374)))) (node (node (node (lf 9705989) (lf 197931) (lf 9023998516062316) (lf 9705989)) (node (lf 5370334616419582986) (lf 17072546181216) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 31329723081) (lf 30108860456) (lf 31329723081) (lf 31329723081)) (node (lf 64869095) (lf 16373517940744) (lf 64869095) (lf 64869095))) (node (node (lf 9434640309819908) (lf 212315) (lf 9434640309819908) (lf 9434640309819908)) (node (lf 5444222897855681550) (lf 26881331216) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 13040393801) (lf 17350626701358) (lf 13040393801) (lf 13040393801)) (node (lf 12886153764588590) (lf 32779565068) (lf 12886153764588590) (lf 12886153764588590))) (node (node (lf 55915157) (lf 15419373043728) (lf 55915157) (lf 55915157)) (node (lf 86681) (lf 7050088977301528) (lf 86681) (lf 86681)) (node (lf 8670640303869078) (lf 30117249096) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 128635) (lf 6697284791723044) (lf 128635) (lf 128635))) (node (node (lf 25461273) (lf 17480964701228) (lf 25461273) (lf 25461273)) (node (lf 17480567059638) (lf 8738252460682270) (lf 17480567059638) (lf 17480567059638)) (node (lf 65119) (lf 15349990849584) (lf 65119) (lf 65119)) (node (lf 34560930497) (lf 8175853869497386) (lf 34560930497) (lf 34560930497)))) (node (node (node (lf 37556871) (lf 205107) (lf 37556871) (lf 37556871)) (node (lf 6588487181) (lf 10464699887632) (lf 6588487181) (lf 6588487181)) (node (lf 8247326714725514) (lf 27425544236) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 33481412265) (lf 11289062546444) (lf 33481412265) (lf 33481412265))) (node (node (lf 10877042234502) (lf 199017) (lf 10877042234502) (lf 10877042234502)) (node (lf 23801712784) (lf 8883523556536336) (lf 23801712784) (lf 23801712784)) (node (lf 30253882001) (lf 7895892329801782) (lf 30253882001) (lf 30253882001)) (node (lf 16271067733) (lf 11426507803662) (lf 16271067733) (lf 16271067733))) (node (node (lf 48049799) (lf 14044985595928) (lf 48049799) (lf 48049799)) (node (lf 25684694683) (lf 8739763483875352) (lf 25684694683) (lf 25684694683)) (node (lf 59093705) (lf 8953900354302028) (lf 59093705) (lf 59093705)) (node (lf 17346914877) (lf 9020690317477924) (lf 17346914877) (lf 17346914877))) (node (node (lf 45437605) (lf 14594749278262) (lf 45437605) (lf 45437605)) (node (lf 34410429616) (lf 8738939655454750) (lf 34410429616) (lf 34410429616)) (node (lf 52837) (lf 17622166470718) (lf 52837) (lf 52837)) (node (lf 203659) (lf 7331429738380336) (lf 203659) (lf 203659)))) (node (node (node (lf 4758337232222555140) (lf 215361) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 14641547789) (lf 21244165136) (lf 14641547789) (lf 14641547789)) (node (lf 31867640517) (lf 13218583964718) (lf 31867640517) (lf 31867640517)) (node (lf 28087851) (lf 17614231324684) (lf 28087851) (lf 28087851))) (node (node (lf 4463113) (lf 203659) (lf 4463113) (lf 4463113)) (node (lf 91797) (lf 7470652178059288) (lf 91797) (lf 91797)) (node (lf 15725791765) (lf 30113579066) (lf 15725791765) (lf 15725791765)) (node (lf 31780407) (lf 7329639273875476) (lf 31780407) (lf 31780407))) (node (node (lf 95899) (lf 13770109259806) (lf 95899) (lf 95899)) (node (lf 97855) (lf 8883524630278168) (lf 97855) (lf 97855)) (node (lf 113355) (lf 34150087776) (lf 113355) (lf 113355)) (node (lf 130687) (lf 8597103728156710) (lf 130687) (lf 130687))) (node (node (lf 6587436581) (lf 14594751899712) (lf 6587436581) (lf 6587436581)) (node (lf 8036632797480068) (lf 8741138678726686) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 120483) (lf 11288263542792) (lf 120483) (lf 120483)) (node (lf 206093) (lf 15969252575292) (lf 206093) (lf 206093))))) (node (node (node (node (lf 83591) (lf 220447) (lf 8601230118017086) (lf 83591)) (node (lf 46486181) (lf 17482170301516) (lf 46486181) (lf 46486181)) (node (lf 5911824443228325896) (lf 8738940997632040) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 62245573) (lf 12112897269768) (lf 62245573) (lf 62245573))) (node (node (lf 40705675) (lf 211285) (lf 40705675) (lf 40705675)) (node (lf 14911036943) (lf 25002275856) (lf 14911036943) (lf 14911036943)) (node (lf 32132931215) (lf 54041646) (lf 32132931215) (lf 32132931215)) (node (lf 34019330765) (lf 15966568210444) (lf 34019330765) (lf 34019330765))) (node (node (lf 39660179) (lf 219519) (lf 39660179) (lf 39660179)) (node (lf 25683644055) (lf 6556820569615384) (lf 25683644055) (lf 25683644055)) (node (lf 111315) (lf 8952249476235328) (lf 111315) (lf 111315)) (node (lf 13238136269230168) (lf 8174478674646052) (lf 13238136269230168) (lf 13238136269230168))) (node (node (lf 15281266963606) (lf 13424770706476) (lf 15281266963606) (lf 15281266963606)) (node (lf 17062190623) (lf 12803044301854) (lf 17062190623) (lf 17062190623)) (node (lf 59095765) (lf 16385203297294) (lf 59095765) (lf 59095765)) (node (lf 17347443265) (lf 8174891796815914) (lf 17347443265) (lf 17347443265)))) (node (node (node (lf 18106885) (lf 207147) (lf 18106885) (lf 18106885)) (node (lf 5372024291182003210) (lf 65111672) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 7614145052117128) (lf 33866971176) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 62770887) (lf 7331836686534664) (lf 62770887) (lf 62770887))) (node (node (lf 10615529999) (lf 207763) (lf 10615529999) (lf 10615529999)) (node (lf 8737021481) (lf 27418204176) (lf 8737021481) (lf 8737021481)) (node (lf 10891858449) (lf 7190418176373814) (lf 10891858449) (lf 10891858449)) (node (lf 17486886587598) (lf 16245742149644) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 109205) (lf 17343518406672) (lf 109205) (lf 109205)) (node (lf 65372841) (lf 7894513913724952) (lf 65372841) (lf 65372841)) (node (lf 31765077) (lf 27702369356) (lf 31765077) (lf 31765077)) (node (lf 66976507) (lf 13491047004196) (lf 66976507) (lf 66976507))) (node (node (lf 22051) (lf 26894700590) (lf 22051) (lf 22051)) (node (lf 17480431529118) (lf 7049677465744414) (lf 17480431529118) (lf 17480431529118)) (node (lf 130783) (lf 29985120316) (lf 130783) (lf 130783)) (node (lf 34560393921) (lf 8177090820087850) (lf 34560393921) (lf 34560393921)))) (node (node (node (lf 39657095) (lf 217399) (lf 39657095) (lf 39657095)) (node (lf 14641550885) (lf 7188076613873680) (lf 14641550885) (lf 14641550885)) (node (lf 10891856397) (lf 28499290156) (lf 10891856397) (lf 10891856397)) (node (lf 33481396905) (lf 17611278523404) (lf 33481396905) (lf 33481396905))) (node (node (lf 14177456430726) (lf 209257) (lf 14177456430726) (lf 14177456430726)) (node (lf 91699) (lf 6062590089247768) (lf 91699) (lf 91699)) (node (lf 15421268400272) (lf 8952248134058038) (lf 15421268400272) (lf 15421268400272)) (node (lf 65399539) (lf 12113702576142) (lf 65399539) (lf 65399539))) (node (node (lf 9857674860046344) (lf 39863832) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 17205419664554) (lf 27688737816) (lf 17205419664554) (lf 17205419664554)) (node (lf 56988313) (lf 30118821966) (lf 56988313) (lf 56988313)) (node (lf 6849983639570135100) (lf 8389845516341284) (lf 6849983639570135100) (lf 6849983639570135100))) (node (node (lf 85543) (lf 17480967322678) (lf 85543) (lf 85543)) (node (lf 104131) (lf 8739489411272734) (lf 104131) (lf 104131)) (node (lf 6381115388755739682) (lf 18269345800) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 209815) (lf 17616110385202) (lf 209815) (lf 209815)))) (node (node (node (lf 22720877189) (lf 202053) (lf 22720877189) (lf 22720877189)) (node (lf 31855040165) (lf 22586347536) (lf 31855040165) (lf 31855040165)) (node (lf 16247379040970) (lf 14043757704238) (lf 16247379040970) (lf 16247379040970)) (node (lf 62248619) (lf 16789862894604) (lf 62248619) (lf 62248619))) (node (node (lf 21242381) (lf 215971) (lf 21242381) (lf 21242381)) (node (lf 84629) (lf 6415395885439000) (lf 84629) (lf 84629)) (node (lf 6128982939130169364) (lf 34140126266) (lf 6128982939130169364) (lf 6128982939130169364)) (node (lf 66974455) (lf 5992772710976548) (lf 66974455) (lf 66974455))) (node (node (lf 49100435) (lf 15419376713758) (lf 49100435) (lf 49100435)) (node (lf 17062723131) (lf 6766965536346142) (lf 17062723131) (lf 17062723131)) (node (lf 128735) (lf 33887942776) (lf 128735) (lf 128735)) (node (lf 6886012574026480702) (lf 13491315439654) (lf 6886012574026480702) (lf 6886012574026480702))) (node (node (lf 14105727527) (lf 50366016) (lf 14105727527) (lf 14105727527)) (node (lf 54366919) (lf 33864349726) (lf 54366919) (lf 54366919)) (node (lf 117349) (lf 8174062599686152) (lf 117349) (lf 117349)) (node (lf 206095) (lf 17618526308412) (lf 206095) (lf 206095)))))) (node (node (node (node (node (lf 5639) (lf 211225) (lf 16248963387452) (lf 5639)) (node (lf 14105727497) (lf 14045667956808) (lf 14105727497) (lf 14105727497)) (node (lf 60657287) (lf 23129511976) (lf 60657287) (lf 60657287)) (node (lf 30726757) (lf 6274243931687944) (lf 30726757) (lf 30726757))) (node (node (lf 27022144137) (lf 213321) (lf 27022144137) (lf 27022144137)) (node (lf 31720821924) (lf 7893138450438160) (lf 31720821924) (lf 31720821924)) (node (lf 14919441935) (lf 14594320924718) (lf 14919441935) (lf 14919441935)) (node (lf 61707947) (lf 13079533868044) (lf 61707947) (lf 61707947))) (node (node (lf 23794622089) (lf 201607) (lf 23794622089) (lf 23794622089)) (node (lf 8470160935) (lf 7470927055968280) (lf 8470160935) (lf 8470160935)) (node (lf 8599858840176788) (lf 27430787136) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 66973415) (lf 6907566392101924) (lf 66973415) (lf 66973415))) (node (node (lf 112794) (lf 17343522076702) (lf 112794) (lf 112794)) (node (lf 17062723119) (lf 8737290388000798) (lf 17062723119) (lf 17062723119)) (node (lf 128715) (lf 29966235656) (lf 128715) (lf 128715)) (node (lf 34560925375) (lf 17614499772454) (lf 34560925375) (lf 34560925375)))) (node (node (node (lf 99987) (lf 207141) (lf 9023168513626180) (lf 99987)) (node (lf 31317117577) (lf 15421668114516) (lf 31317117577) (lf 31317117577)) (node (lf 28104298121) (lf 8739490753450024) (lf 28104298121) (lf 28104298121)) (node (lf 8601235784829092) (lf 7330599735944200) (lf 8601235784829092) (lf 8601235784829092))) (node (node (lf 13904191757451) (lf 221525) (lf 13904191757451) (lf 13904191757451)) (node (lf 14914706987) (lf 7472300371771408) (lf 14914706987) (lf 14914706987)) (node (lf 8389164252632206) (lf 58769454) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 17349179197612) (lf 23906509836) (lf 17349179197612) (lf 17349179197612))) (node (node (lf 11415071237) (lf 13422884311056) (lf 11415071237) (lf 11415071237)) (node (lf 50687641) (lf 8738251655375896) (lf 50687641) (lf 50687641)) (node (lf 126675) (lf 8953898743689280) (lf 126675) (lf 126675)) (node (lf 33484559065) (lf 6908253586874404) (lf 33484559065) (lf 33484559065))) (node (node (lf 17055257) (lf 15419380383788) (lf 17055257) (lf 17055257)) (node (lf 34276212407) (lf 17063668112414) (lf 34276212407) (lf 34276212407)) (node (lf 66435797) (lf 15348109172774) (lf 66435797) (lf 66435797)) (node (lf 17346916929) (lf 13079533877290) (lf 17346916929) (lf 17346916929)))) (node (node (node (lf 51718789) (lf 201009) (lf 51718789) (lf 51718789)) (node (lf 16105367230114) (lf 66668158) (lf 16105367230114) (lf 16105367230114)) (node (lf 104011) (lf 7190141956287532) (lf 104011) (lf 104011)) (node (lf 119401) (lf 8388192490790920) (lf 119401) (lf 119401))) (node (node (lf 21378702987) (lf 218465) (lf 21378702987) (lf 21378702987)) (node (lf 10700453750265896) (lf 30102568976) (lf 10700453750265896) (lf 10700453750265896)) (node (lf 30253883085) (lf 25817546806) (lf 30253883085) (lf 30253883085)) (node (lf 17486886587598) (lf 5851894829828110) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 14433815) (lf 11841667356696) (lf 14433815) (lf 14433815)) (node (lf 8471737907) (lf 7472851201331224) (lf 8471737907) (lf 8471737907)) (node (lf 31765065) (lf 30118297676) (lf 31765065) (lf 31765065)) (node (lf 66975467) (lf 16789594470436) (lf 66975467) (lf 66975467))) (node (node (lf 91811) (lf 83502) (lf 91811) (lf 91811)) (node (lf 33849917) (lf 8949633572697118) (lf 33849917) (lf 33849917)) (node (lf 34553051857) (lf 32002333756) (lf 34553051857) (lf 34553051857)) (node (lf 17695062999232) (lf 13492657616944) (lf 17695062999232) (lf 17695062999232)))) (node (node (node (lf 70153) (lf 198973) (lf 70153) (lf 70153)) (node (lf 6588484109) (lf 8876926486720528) (lf 6588484109) (lf 6588484109)) (node (lf 5984586550283110412) (lf 33331146796) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 17073763356840) (lf 13078728558604) (lf 17073763356840) (lf 17073763356840))) (node (node (lf 6581132813) (lf 197999) (lf 6581132813) (lf 6581132813)) (node (lf 49114803) (lf 7188490004479000) (lf 49114803) (lf 49114803)) (node (lf 109267) (lf 25818595386) (lf 109267) (lf 109267)) (node (lf 65399525) (lf 14312731080718) (lf 65399525) (lf 65399525))) (node (node (lf 56963733) (lf 17343520503832) (lf 56963733) (lf 56963733)) (node (lf 16794286651) (lf 30104666136) (lf 16794286651) (lf 16794286651)) (node (lf 63069) (lf 8741145926484052) (lf 63069) (lf 63069)) (node (lf 34560400093) (lf 11704606938150) (lf 34560400093) (lf 34560400093))) (node (node (lf 5299825683971458054) (lf 15419384053818) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 5840189336398889988) (lf 8950870523287582) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 117411) (lf 9776435043336) (lf 117411) (lf 117411)) (node (lf 200969) (lf 13494536666172) (lf 200969) (lf 200969))))) (node (node (node (node (lf 69253) (lf 218393) (lf 16799258171452) (lf 69253)) (node (lf 31317118629) (lf 17344202864712) (lf 31317118629) (lf 31317118629)) (node (lf 14114132551) (lf 15415736556584) (lf 14114132551) (lf 14114132551)) (node (lf 30722597) (lf 8385306272746504) (lf 30722597) (lf 30722597))) (node (node (lf 7048439726935172) (lf 216397) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 6589011471) (lf 37772304) (lf 6589011471) (lf 6589011471)) (node (lf 6020121941324106766) (lf 17343110479918) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 16805829165) (lf 16240641856524) (lf 16805829165) (lf 16805829165))) (node (node (lf 23660403848) (lf 215421) (lf 23660403848) (lf 23660403848)) (node (lf 10915272581729302) (lf 8878301950007320) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 61017) (lf 27699223616) (lf 61017) (lf 61017)) (node (lf 17345867381) (lf 8596416264948772) (lf 17345867381) (lf 17345867381))) (node (node (lf 8138255) (lf 13424769657896) (lf 8138255) (lf 8138255)) (node (lf 17062196791) (lf 7189452882466846) (lf 17062196791) (lf 17062196791)) (node (lf 113245) (lf 29976715276) (lf 113245) (lf 113245)) (node (lf 9024756340341950) (lf 8177090283216934) (lf 9024756340341950) (lf 9024756340341950)))) (node (node (node (lf 9703941) (lf 202023) (lf 8390129521055848) (lf 9703941)) (node (lf 61166217) (lf 17483252431956) (lf 61166217) (lf 61166217)) (node (lf 31329718981) (lf 27692932136) (lf 31329718981) (lf 31329718981)) (node (lf 29150759) (lf 14311925774344) (lf 29150759) (lf 29150759))) (node (node (lf 4830535838627795972) (lf 217431) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 14910508559) (lf 8879675265810448) (lf 14910508559) (lf 14910508559)) (node (lf 10892384841) (lf 65073198) (lf 10892384841) (lf 10892384841)) (node (lf 17349177612460) (lf 31165806604) (lf 17349177612460) (lf 17349177612460))) (node (node (lf 55913107) (lf 13213484482576) (lf 55913107) (lf 55913107)) (node (lf 98985) (lf 7894101596861464) (lf 98985) (lf 98985)) (node (lf 126663) (lf 27701320776) (lf 126663) (lf 126663)) (node (lf 67498713) (lf 8597103459721252) (lf 67498713) (lf 67498713))) (node (node (lf 25461279) (lf 17065558470700) (lf 25461279) (lf 25461279)) (node (lf 34275686047) (lf 7471615056047134) (lf 34275686047) (lf 34275686047)) (node (lf 129757) (lf 29975148586) (lf 129757) (lf 129757)) (node (lf 34560932577) (lf 16240641865770) (lf 34560932577) (lf 34560932577)))) (node (node (node (lf 10228231) (lf 197939) (lf 10228231) (lf 10228231)) (node (lf 88621) (lf 17488621141116) (lf 88621) (lf 88621)) (node (lf 54368971) (lf 8949635451745324) (lf 54368971) (lf 54368971)) (node (lf 12674634408839208) (lf 8600947992350728) (lf 12674634408839208) (lf 12674634408839208))) (node (node (lf 27824824975) (lf 204131) (lf 27824824975) (lf 27824824975)) (node (lf 25950509713) (lf 33323806736) (lf 25950509713) (lf 25950509713)) (node (lf 30253883025) (lf 27428165686) (lf 30253883025) (lf 30253883025)) (node (lf 125557) (lf 8174063404992526) (lf 125557) (lf 125557))) (node (node (lf 48049811) (lf 13425302336536) (lf 48049811) (lf 48049811)) (node (lf 5660817894048289818) (lf 7473126079240216) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 56994505) (lf 33339535436) (lf 56994505) (lf 56994505)) (node (lf 8954181570909370) (lf 8175853064191012) (lf 8954181570909370) (lf 8954181570909370))) (node (node (lf 5263725831013024772) (lf 12806293058614) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 67470015) (lf 7472302250819614) (lf 67470015) (lf 67470015)) (node (lf 17622443342040) (lf 34418262076) (lf 17622443342040) (lf 17622443342040)) (node (lf 199555) (lf 16378886649904) (lf 199555) (lf 199555)))) (node (node (node (lf 9808654857) (lf 209815) (lf 9808654857) (lf 9808654857)) (node (lf 14642600461) (lf 6766276462525456) (lf 14642600461) (lf 14642600461)) (node (lf 29717011141) (lf 8953896059334700) (lf 29717011141) (lf 29717011141)) (node (lf 28628523) (lf 16239836547084) (lf 28628523) (lf 28628523))) (node (node (lf 10876100105) (lf 199029) (lf 10876100105) (lf 10876100105)) (node (lf 63796915) (lf 8736602387921944) (lf 63796915) (lf 63796915)) (node (lf 109141) (lf 8950874281383994) (lf 109141) (lf 109141)) (node (lf 64342741) (lf 17611278546958) (lf 64342741) (lf 64342741))) (node (node (lf 81563) (lf 13425303909406) (lf 81563) (lf 81563)) (node (lf 11126791401141292) (lf 33325903896) (lf 11126791401141292) (lf 11126791401141292)) (node (lf 6237280849675981850) (lf 34146942036) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 17626208786652) (lf 12116923801638) (lf 17626208786652) (lf 17626208786652))) (node (node (lf 8104935117636742) (lf 17480968371258) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 7473132551373956) (lf 8740314044999710) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 118435) (lf 7328538151626760) (lf 118435) (lf 118435)) (node (lf 198925) (lf 16380765699132) (lf 198925) (lf 198925))))) (node (node (node (node (lf 99973) (lf 215327) (lf 8176268870715454) (lf 99973)) (node (lf 44387977) (lf 53560908) (lf 44387977) (lf 44387977)) (node (lf 14112033289) (lf 25008567336) (lf 14112033289) (lf 14112033289)) (node (lf 61196997) (lf 11700580406280) (lf 61196997) (lf 61196997))) (node (node (lf 3938827) (lf 215375) (lf 3938827) (lf 3938827)) (node (lf 14911036967) (lf 24465402896) (lf 14911036967) (lf 14911036967)) (node (lf 28105873039) (lf 15420568410158) (lf 28105873039) (lf 28105873039)) (node (lf 12815647311435820) (lf 13080339177484) (lf 12815647311435820) (lf 12815647311435820))) (node (node (lf 14317311564936) (lf 213375) (lf 14317311564936) (lf 14317311564936)) (node (lf 48058007) (lf 39869464) (lf 48058007) (lf 48058007)) (node (lf 36375) (lf 30115151936) (lf 36375) (lf 36375)) (node (lf 13238136269760600) (lf 11704338502692) (lf 13238136269760600) (lf 13238136269760600))) (node (node (lf 25677346447) (lf 44123688) (lf 25677346447) (lf 25677346447)) (node (lf 8470158879) (lf 8878302755313694) (lf 8470158879) (lf 8470158879)) (node (lf 24422989) (lf 28357195790) (lf 24422989) (lf 24422989)) (node (lf 131713) (lf 12117460672554) (lf 131713) (lf 131713)))) (node (node (node (lf 18094597) (lf 199979) (lf 9023998784497774) (lf 18094597)) (node (lf 5372024291182269986) (lf 17347424090208) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 29180138121) (lf 8881877510307880) (lf 29180138121) (lf 29180138121)) (node (lf 61198023) (lf 16785836374024) (lf 61198023) (lf 61198023))) (node (node (lf 73231) (lf 215387) (lf 73231) (lf 73231)) (node (lf 90673) (lf 8739487532224528) (lf 90673) (lf 90673)) (node (lf 10892382737) (lf 17488066179118) (lf 10892382737) (lf 10892382737)) (node (lf 12885122300288046) (lf 34393323532) (lf 12885122300288046) (lf 12885122300288046))) (node (node (lf 55915157) (lf 42803216) (lf 55915157) (lf 55915157)) (node (lf 127657) (lf 7190826466705432) (lf 127657) (lf 127657)) (node (lf 111193) (lf 33338486856) (lf 111193) (lf 111193)) (node (lf 33356411) (lf 8175028430464036) (lf 33356411) (lf 33356411))) (node (node (lf 25461265) (lf 25007256622) (lf 25461265) (lf 25461265)) (node (lf 8950050334534814) (lf 8878989950086174) (lf 8950050334534814) (lf 8950050334534814)) (node (lf 48671) (lf 16385212210224) (lf 48671) (lf 48671)) (node (lf 34560918209) (lf 8316591358901290) (lf 34560918209) (lf 34560918209)))) (node (node (node (lf 39654023) (lf 210231) (lf 39654023) (lf 39654023)) (node (lf 14642600491) (lf 6414020422152208) (lf 14642600491) (lf 14642600491)) (node (lf 105037) (lf 8739766168229932) (lf 105037) (lf 105037)) (node (lf 31333388969) (lf 12113699413004) (lf 31333388969) (lf 31333388969))) (node (node (lf 7258857692533894) (lf 201065) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 25816291472) (lf 8953892301238288) (lf 25816291472) (lf 25816291472)) (node (lf 30253879953) (lf 28501911606) (lf 30253879953) (lf 30253879953)) (node (lf 13097123365570644) (lf 9018625780370446) (lf 13097123365570644) (lf 13097123365570644))) (node (node (lf 6414433838244998) (lf 14594741413912) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 33738815147) (lf 8880500973279256) (lf 33738815147) (lf 33738815147)) (node (lf 65389273) (lf 8954175232211020) (lf 65389273) (lf 65389273)) (node (lf 17346910781) (lf 8177090014781476) (lf 17346910781) (lf 17346910781))) (node (node (lf 45435525) (lf 15419383005238) (lf 45435525) (lf 45435525)) (node (lf 35395) (lf 8879677144858654) (lf 35395) (lf 35395)) (node (lf 54885) (lf 9776422983688) (lf 54885) (lf 54885)) (node (lf 205711) (lf 9023440707180592) (lf 205711) (lf 205711)))) (node (node (node (lf 22720877191) (lf 222127) (lf 22720877191) (lf 22720877191)) (node (lf 14645746189) (lf 8736601314180112) (lf 14645746189) (lf 14645746189)) (node (lf 8318658068976836) (lf 15417615608878) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 62773995) (lf 12116920650764) (lf 62773995) (lf 62773995))) (node (node (lf 6581131785) (lf 211321) (lf 6581131785) (lf 6581131785)) (node (lf 125619) (lf 7892864646271000) (lf 125619) (lf 125619)) (node (lf 6128983214411523140) (lf 8952248670928954) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 33353331) (lf 14313536387092) (lf 33353331) (lf 33353331))) (node (node (lf 41760403) (lf 14044987168798) (lf 41760403) (lf 41760403)) (node (lf 8740697655) (lf 8953893374980120) (lf 8740697655) (lf 8740697655)) (node (lf 128733) (lf 8883534293954656) (lf 128733) (lf 128733)) (node (lf 17347436095) (lf 9019316196368422) (lf 17347436095) (lf 17347436095))) (node (node (lf 5513169417) (lf 15419385626688) (lf 5513169417) (lf 5513169417)) (node (lf 20746823) (lf 8881876168130590) (lf 20746823) (lf 20746823)) (node (lf 124611) (lf 6696318960945160) (lf 124611) (lf 124611)) (node (lf 208141) (lf 16244131530812) (lf 208141) (lf 208141))))) (node (node (node (node (lf 99975) (lf 198949) (lf 8177094309748804) (lf 99975)) (node (lf 23800924809) (lf 17482178690124) (lf 23800924809) (lf 23800924809)) (node (lf 5912387943877872648) (lf 8879678487035944) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 62245541) (lf 7330462296989704) (lf 62245541) (lf 62245541))) (node (node (lf 44899979) (lf 212309) (lf 44899979) (lf 44899979)) (node (lf 8468059687) (lf 8949631693648912) (lf 8468059687) (lf 8468059687)) (node (lf 32132404879) (lf 17070110579758) (lf 32132404879) (lf 32132404879)) (node (lf 34019330733) (lf 16241447165964) (lf 34019330733) (lf 34019330733))) (node (node (lf 40708755) (lf 221567) (lf 40708755) (lf 40708755)) (node (lf 98999) (lf 7190139271932952) (lf 98999) (lf 98999)) (node (lf 111303) (lf 33336389696) (lf 111303) (lf 111303)) (node (lf 67498743) (lf 8315216164049956) (lf 67498743) (lf 67498743))) (node (node (lf 15281266963598) (lf 12804950881324) (lf 15281266963598) (lf 15281266963598)) (node (lf 25954186935) (lf 13215362735134) (lf 25954186935) (lf 25954186935)) (node (lf 59095757) (lf 15348108648484) (lf 59095757) (lf 59095757)) (node (lf 17347441249) (lf 8315629286219818) (lf 17347441249) (lf 17347441249)))) (node (node (node (lf 39129733) (lf 208171) (lf 39129733) (lf 39129733)) (node (lf 25144153739) (lf 66123811) (lf 25144153739) (lf 25144153739)) (node (lf 8177095005538440) (lf 34135407656) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 62770855) (lf 8176261622958088) (lf 62770855) (lf 62770855))) (node (node (lf 10615537167) (lf 211297) (lf 10615537167) (lf 10615537167)) (node (lf 6589010449) (lf 8950868644239376) (lf 6589010449) (lf 6589010449)) (node (lf 13040392721) (lf 7894105623393334) (lf 13040392721) (lf 13040392721)) (node (lf 34154075366) (lf 16248963387404) (lf 34154075366) (lf 34154075366))) (node (node (lf 55913093) (lf 17476662393872) (lf 55913093) (lf 55913093)) (node (lf 65372825) (lf 25809682456) (lf 65372825) (lf 65372825)) (node (lf 23374361) (lf 8951014136257612) (lf 23374361) (lf 23374361)) (node (lf 66451187) (lf 14315683870756) (lf 66451187) (lf 66451187))) (node (node (lf 26147) (lf 27431573550) (lf 26147) (lf 26147)) (node (lf 98881) (lf 7190414955148318) (lf 98881) (lf 98881)) (node (lf 114335) (lf 31193878588) (lf 114335) (lf 114335)) (node (lf 34559345345) (lf 8389846321647658) (lf 34559345345) (lf 34559345345)))) (node (node (node (lf 43851399) (lf 220471) (lf 43851399) (lf 43851399)) (node (lf 8199099917) (lf 7258445358575632) (lf 8199099917) (lf 8199099917)) (node (lf 14651005453) (lf 30109909036) (lf 14651005453) (lf 14651005453)) (node (lf 17073763371208) (lf 11704333781004) (lf 17073763371208) (lf 17073763371208))) (node (node (lf 14177456166022) (lf 199021) (lf 14177456166022) (lf 14177456166022)) (node (lf 10770410849977362) (lf 6414433812757528) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 15421268398224) (lf 33333768246) (lf 15421268398224) (lf 15421268398224)) (node (lf 66448115) (lf 9019312975142926) (lf 66448115) (lf 66448115))) (node (node (lf 20574972553) (lf 42807320) (lf 20574972553) (lf 20574972553)) (node (lf 17205419664538) (lf 7895888303269912) (lf 17205419664538) (lf 17205419664538)) (node (lf 65385113) (lf 33340059726) (lf 65385113) (lf 65385113)) (node (lf 6849983639568037948) (lf 8600951750447140) (lf 6849983639568037948) (lf 6849983639568037948))) (node (node (lf 7394316839) (lf 13426116558906) (lf 7394316839) (lf 7394316839)) (node (lf 100933) (lf 8950595645378590) (lf 100933) (lf 100933)) (node (lf 118501) (lf 13487288883208) (lf 118501) (lf 118501)) (node (lf 218023) (lf 8316592432643122) (lf 218023) (lf 218023)))) (node (node (node (lf 27015844485) (lf 204101) (lf 27015844485) (lf 27015844485)) (node (lf 31856089765) (lf 6415394811697168) (lf 31856089765) (lf 31856089765)) (node (lf 16247378252996) (lf 15418152481838) (lf 16247378252996) (lf 16247378252996)) (node (lf 65920747) (lf 17614499761164) (lf 65920747) (lf 65920747))) (node (node (lf 10884489741) (lf 217465) (lf 10884489741) (lf 10884489741)) (node (lf 125605) (lf 6556133374842904) (lf 125605) (lf 125605)) (node (lf 32939281045) (lf 7895069038252096) (lf 32939281045) (lf 32939281045)) (node (lf 65400551) (lf 6203878945082404) (lf 65400551) (lf 65400551))) (node (node (lf 49100427) (lf 42810398) (lf 49100427) (lf 49100427)) (node (lf 8740695599) (lf 7048440515153950) (lf 8740695599) (lf 8740695599)) (node (lf 114331) (lf 34156379256) (lf 114331) (lf 114331)) (node (lf 6886012573489609790) (lf 14315952306214) (lf 6886012573489609790) (lf 6886012573489609790))) (node (node (lf 14103629321) (lf 51216448) (lf 14103629321) (lf 14103629321)) (node (lf 60658375) (lf 34132786206) (lf 60658375) (lf 60658375)) (node (lf 28627557) (lf 8385168833792008) (lf 28627557) (lf 28627557)) (node (lf 208143) (lf 15970863194172) (lf 208143) (lf 208143)))))) (node (node (node (node (node (lf 34311) (lf 213273) (lf 16386402865212) (lf 34311)) (node (lf 23800925861) (lf 14183106911304) (lf 23800925861) (lf 23800925861)) (node (lf 102985) (lf 12804386479144) (lf 102985) (lf 102985)) (node (lf 28625477) (lf 11425702497288) (lf 28625477) (lf 28625477))) (node (node (lf 5921439234722948) (lf 214345) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 31721609892) (lf 23123220496) (lf 31721609892) (lf 31721609892)) (node (lf 14918915599) (lf 15418957791278) (lf 14918915599) (lf 14918915599)) (node (lf 121453) (lf 13491852301324) (lf 121453) (lf 121453))) (node (node (lf 28089589385) (lf 211325) (lf 28089589385) (lf 28089589385)) (node (lf 10911423350197270) (lf 7893139524179992) (lf 10911423350197270) (lf 10911423350197270)) (node (lf 8600133718083732) (lf 8739768852584512) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 66973367) (lf 7329778860313636) (lf 66973367) (lf 66973367))) (node (node (lf 57750676) (lf 17480961031198) (lf 57750676) (lf 57750676)) (node (lf 17062723103) (lf 6415396690745374) (lf 17062723103) (lf 17062723103)) (node (lf 104091) (lf 14527762571272) (lf 104091) (lf 104091)) (node (lf 34291441343) (lf 7331428396203046) (lf 34291441343) (lf 34291441343)))) (node (node (node (lf 6836920372497540) (lf 208165) (lf 9023993147353156) (lf 6836920372497540)) (node (lf 46486153) (lf 55658068) (lf 46486153) (lf 46486153)) (node (lf 31325523593) (lf 7895340694935592) (lf 31325523593) (lf 31325523593)) (node (lf 118375) (lf 8175024672367624) (lf 118375) (lf 118375))) (node (node (lf 10346570253) (lf 210263) (lf 10346570253) (lf 10346570253)) (node (lf 14910510607) (lf 7894512839983120) (lf 14910510607) (lf 14910510607)) (node (lf 8389164252630158) (lf 17072526508078) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 16317982808236) (lf 25517651980) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 18977855382532) (lf 13424763366416) (lf 18977855382532) (lf 18977855382532)) (node (lf 65372855) (lf 8878989144779800) (lf 65372855) (lf 65372855)) (node (lf 108183) (lf 8954173621598272) (lf 108183) (lf 108183)) (node (lf 65399529) (lf 8174890991509540) (lf 65399529) (lf 65399529))) (node (node (lf 25443865) (lf 45172268) (lf 25443865) (lf 25443865)) (node (lf 34276212383) (lf 17475986545694) (lf 34276212383) (lf 34276212383)) (node (lf 113365) (lf 29974100006) (lf 113365) (lf 113365)) (node (lf 17346904641) (lf 13491852310570) (lf 17346904641) (lf 17346904641)))) (node (node (node (lf 51726981) (lf 203057) (lf 51726981) (lf 51726981)) (node (lf 16103487915146) (lf 66684542) (lf 16103487915146) (lf 16103487915146)) (node (lf 20748875) (lf 8949360573836332) (lf 20748875) (lf 20748875)) (node (lf 16267923017) (lf 8599298724896776) (lf 16267923017) (lf 16267923017))) (node (node (lf 27821153931) (lf 220075) (lf 27821153931) (lf 27821153931)) (node (lf 10699422554935312) (lf 8741136799678480) (lf 10699422554935312) (lf 10699422554935312)) (node (lf 28105874065) (lf 7895067696074806) (lf 28105874065) (lf 28105874065)) (node (lf 30729779) (lf 6203738553337870) (lf 30729779) (lf 30729779))) (node (node (lf 41759383) (lf 13423423281176) (lf 41759383) (lf 41759383)) (node (lf 8471737899) (lf 7895063669542936) (lf 8471737899) (lf 8471737899)) (node (lf 23368217) (lf 8741144852742220) (lf 23368217) (lf 23368217)) (node (lf 66975419) (lf 17614231336996) (lf 66975419) (lf 66975419))) (node (node (lf 84517) (lf 99886) (lf 84517) (lf 84517)) (node (lf 33849905) (lf 7050089782607902) (lf 33849905) (lf 33849905)) (node (lf 34553049809) (lf 34393335356) (lf 34553049809) (lf 34553049809)) (node (lf 17695061950656) (lf 14317294483504) (lf 17695061950656) (lf 17695061950656)))) (node (node (node (lf 5509489161) (lf 203069) (lf 5509489161) (lf 5509489161)) (node (lf 14642600485) (lf 6062589015505936) (lf 14642600485) (lf 14642600485)) (node (lf 28105348805) (lf 33868019756) (lf 28105348805) (lf 28105348805)) (node (lf 17073762832552) (lf 13491046991884) (lf 17073762832552) (lf 17073762832552))) (node (node (lf 10876100109) (lf 205711) (lf 10876100109) (lf 10876100109)) (node (lf 48064147) (lf 7469964983286808) (lf 48064147) (lf 48064147)) (node (lf 108227) (lf 8950049647657018) (lf 108227) (lf 108227)) (node (lf 65399509) (lf 15962004813838) (lf 65399509) (lf 65399509))) (node (node (lf 14863981684872) (lf 17480959458328) (lf 14863981684872) (lf 14863981684872)) (node (lf 16793237037) (lf 8741137873420312) (lf 16793237037) (lf 16793237037)) (node (lf 42571) (lf 8952252160589908) (lf 42571) (lf 42571)) (node (lf 9024618900871388) (lf 6696735304340518) (lf 9024618900871388) (lf 9024618900871388))) (node (node (lf 12529537205382) (lf 48842298) (lf 12529537205382) (lf 12529537205382)) (node (lf 5840189336935760900) (lf 27690310686) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 120551) (lf 7328125834763272) (lf 120551) (lf 120551)) (node (lf 201993) (lf 14319173532732) (lf 201993) (lf 201993))))) (node (node (node (node (lf 71301) (lf 220441) (lf 17623895038012) (lf 71301)) (node (lf 46486183) (lf 14183643782220) (lf 46486183) (lf 46486183)) (node (lf 14112034313) (lf 44063784) (lf 14112034313) (lf 14112034313)) (node (lf 26511909) (lf 8596412506852360) (lf 26511909) (lf 26511909))) (node (node (lf 7048439728771718) (lf 218445) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 14911036971) (lf 17474107497488) (lf 14911036971) (lf 14911036971)) (node (lf 6020685853485732878) (lf 17480549957678) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 12815647313020972) (lf 16378081334284) (lf 12815647313020972) (lf 12815647313020972))) (node (node (lf 27955371144) (lf 219517) (lf 27955371144) (lf 27955371144)) (node (lf 48064167) (lf 8948670694709272) (lf 48064167) (lf 48064167)) (node (lf 42567) (lf 7895893671979072) (lf 42567) (lf 42567)) (node (lf 17345866345) (lf 9018628733160484) (lf 17345866345) (lf 17345866345))) (node (node (lf 16530967) (lf 13770111881256) (lf 16530967) (lf 16530967)) (node (lf 8471207455) (lf 7893140329486366) (lf 8471207455) (lf 8471207455)) (node (lf 25475669) (lf 55343116) (lf 25475669) (lf 25475669)) (node (lf 9024756338244798) (lf 8319477040074790) (lf 9024756338244798) (lf 9024756338244798)))) (node (node (node (lf 18092549) (lf 207143) (lf 8601235755161704) (lf 18092549)) (node (lf 87595) (lf 58803808) (lf 87595) (lf 87595)) (node (lf 29178038921) (lf 7895890450753576) (lf 29178038921) (lf 29178038921)) (node (lf 27037223) (lf 15961199507464) (lf 27037223) (lf 27037223))) (node (node (lf 9434640309819914) (lf 218455) (lf 9434640309819914) (lf 9434640309819914)) (node (lf 14914706959) (lf 8950044010512400) (lf 14914706959) (lf 14914706959)) (node (lf 13040393805) (lf 66123822) (lf 13040393805) (lf 13040393805)) (node (lf 122479) (lf 31703726092) (lf 122479) (lf 122479))) (node (node (lf 40184453) (lf 13426105548816) (lf 40184453) (lf 40184453)) (node (lf 98969) (lf 25004373016) (lf 98969) (lf 98969)) (node (lf 102039) (lf 7895894745720904) (lf 102039) (lf 102039)) (node (lf 65393369) (lf 9019315927932964) (lf 65393369) (lf 65393369))) (node (node (lf 17052177) (lf 17068647837740) (lf 17052177) (lf 17052177)) (node (lf 34275683999) (lf 7893827524258846) (lf 34275683999) (lf 34275683999)) (node (lf 49759) (lf 28366108720) (lf 49759) (lf 49759)) (node (lf 34560932545) (lf 16378081343530) (lf 34560932545) (lf 34560932545)))) (node (node (node (lf 10231303) (lf 199987) (lf 10231303) (lf 10231303)) (node (lf 6588487205) (lf 5569595485728784) (lf 6588487205) (lf 6588487205)) (node (lf 53843595) (lf 25814925356) (lf 53843595) (lf 53843595)) (node (lf 12673603213496360) (lf 9023160460562440) (lf 12673603213496360) (lf 12673603213496360))) (node (node (lf 27824823947) (lf 207203) (lf 27824823947) (lf 27824823947)) (node (lf 25950507665) (lf 33860679696) (lf 25950507665) (lf 25950507665)) (node (lf 30253882057) (lf 8950873744513078) (lf 30253882057) (lf 30253882057)) (node (lf 16271074901) (lf 8314800894396430) (lf 16271074901) (lf 16271074901))) (node (node (lf 41758343) (lf 13426107645976) (lf 41758343) (lf 41758343)) (node (lf 25684698795) (lf 7895338547451928) (lf 25684698795) (lf 25684698795)) (node (lf 65385173) (lf 33876408396) (lf 65385173) (lf 65385173)) (node (lf 129661) (lf 9020278000614436) (lf 129661) (lf 129661))) (node (node (lf 10280713976038404) (lf 13425310200886) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 34544647857) (lf 7894514719031326) (lf 34544647857) (lf 34544647857)) (node (lf 17622443342032) (lf 16385215880254) (lf 17622443342032) (lf 17622443342032)) (node (lf 201607) (lf 16791205083184) (lf 201607) (lf 201607)))) (node (node (node (lf 4757210232804084740) (lf 211265) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 8199096845) (lf 7469963909544976) (lf 8199096845) (lf 8199096845)) (node (lf 31864494789) (lf 8954170937243692) (lf 31864494789) (lf 31864494789)) (node (lf 29152811) (lf 16377276024844) (lf 29152811) (lf 29152811))) (node (node (lf 12853775) (lf 205173) (lf 12853775) (lf 12853775)) (node (lf 8527424342803602) (lf 8877339877325848) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 15727897157) (lf 7895892866672698) (lf 15727897157) (lf 15727897157)) (node (lf 8883537143515348) (lf 8389842563551246) (lf 8883537143515348) (lf 8883537143515348))) (node (node (lf 79507) (lf 13216058474526) (lf 79507) (lf 79507)) (node (lf 21732013667372) (lf 33862776856) (lf 21732013667372) (lf 21732013667372)) (node (lf 114397) (lf 33344778336) (lf 114397) (lf 114397)) (node (lf 17419646130396) (lf 7330466323521574) (lf 17419646130396) (lf 17419646130396))) (node (node (lf 15829951136902) (lf 13770118172736) (lf 15829951136902) (lf 15829951136902)) (node (lf 8036082504795268) (lf 8951420279105566) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 124651) (lf 5851894024521736) (lf 124651) (lf 124651)) (node (lf 199949) (lf 17617720998972) (lf 199949) (lf 199949))))) (node (node (node (node (lf 71303) (lf 217375) (lf 8177093504442430) (lf 71303)) (node (lf 61166247) (lf 53577292) (lf 61166247) (lf 61166247)) (node (lf 14114132489) (lf 7894516061208616) (lf 14114132489) (lf 14114132489)) (node (lf 61196965) (lf 7330049980126216) (lf 61196965) (lf 61196965))) (node (node (lf 11278859) (lf 216399) (lf 11278859) (lf 11278859)) (node (lf 8468585999) (lf 8949356815739920) (lf 8468585999) (lf 8468585999)) (node (lf 32132931271) (lf 53516334) (lf 32132931271) (lf 32132931271)) (node (lf 34019333837) (lf 13492657610764) (lf 34019333837) (lf 34019333837))) (node (node (lf 27963499144) (lf 215423) (lf 27963499144) (lf 27963499144)) (node (lf 64843431) (lf 17062862806040) (lf 64843431) (lf 64843431)) (node (lf 60951) (lf 8741143242129472) (lf 60951) (lf 60951)) (node (lf 13237654830239832) (lf 6696735035905060) (lf 13237654830239832) (lf 13237654830239832))) (node (node (lf 25677344399) (lf 51204136) (lf 25677344399) (lf 25677344399)) (node (lf 17062194735) (lf 8948671500015646) (lf 17062194735) (lf 17062194735)) (node (lf 32815701) (lf 29967808526) (lf 32815701) (lf 32815701)) (node (lf 17347443321) (lf 6697148158074922) (lf 17347443321) (lf 17347443321)))) (node (node (node (lf 9710085) (lf 203051) (lf 9710085) (lf 9710085)) (node (lf 5372023466279846922) (lf 17484863044704) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 31327621769) (lf 8952246255009832) (lf 31327621769) (lf 31327621769)) (node (lf 61197991) (lf 17610473240584) (lf 61197991) (lf 61197991))) (node (node (lf 6316368399) (lf 218459) (lf 6316368399) (lf 6316368399)) (node (lf 8737021485) (lf 7262018771392528) (lf 8737021485) (lf 8737021485)) (node (lf 13040393745) (lf 17488603052078) (lf 13040393745) (lf 13040393745)) (node (lf 34288293583) (lf 17617720998924) (lf 34288293583) (lf 34288293583))) (node (node (lf 76421) (lf 51191824) (lf 76421) (lf 76421)) (node (lf 127641) (lf 7261195211407384) (lf 127641) (lf 127641)) (node (lf 25473621) (lf 33875359816) (lf 25473621) (lf 25473621)) (node (lf 32831035) (lf 9019453366887460) (lf 32831035) (lf 32831035))) (node (node (lf 18979) (lf 26221245486) (lf 18979) (lf 18979)) (node (lf 17480567059614) (lf 8949358694788126) (lf 17480567059614) (lf 17480567059614)) (node (lf 115423) (lf 28371355708) (lf 115423) (lf 115423)) (node (lf 34560406241) (lf 9020278805920810) (lf 34560406241) (lf 34560406241)))) (node (node (node (lf 43848327) (lf 213303) (lf 43848327) (lf 43848327)) (node (lf 8199099941) (lf 6554757911556112) (lf 8199099941) (lf 8199099941)) (node (lf 10891859525) (lf 27693980716) (lf 10891859525) (lf 10891859525)) (node (lf 33481411273) (lf 19074653196) (lf 33481411273) (lf 33481411273))) (node (node (lf 14175577117830) (lf 202089) (lf 14175577117830) (lf 14175577117830)) (node (lf 25816289424) (lf 8954167179147280) (lf 25816289424) (lf 25816289424)) (node (lf 15421268400328) (lf 30112530486) (lf 15421268400328) (lf 15421268400328)) (node (lf 13097123769010260) (lf 11701385712654) (lf 13097123769010260) (lf 13097123769010260))) (node (node (lf 78361) (lf 15415080173592) (lf 78361) (lf 78361)) (node (lf 25145726619) (lf 8950869717981208) (lf 25145726619) (lf 25145726619)) (node (lf 59093657) (lf 7895895551027278) (lf 59093657) (lf 59093657)) (node (lf 16807942717) (lf 8317827504185380) (lf 16807942717) (lf 16807942717))) (node (node (lf 60119717) (lf 47793718) (lf 60119717) (lf 60119717)) (node (lf 101059) (lf 8950045889560606) (lf 101059) (lf 101059)) (node (lf 54887) (lf 11700575672328) (lf 54887) (lf 54887)) (node (lf 206083) (lf 9023990462998576) (lf 206083) (lf 206083)))) (node (node (node (lf 27015844487) (lf 198981) (lf 27015844487) (lf 27015844487)) (node (lf 23801976485) (lf 8877338803584016) (lf 23801976485) (lf 23801976485)) (node (lf 15146256012484) (lf 47737902) (lf 15146256012484) (lf 15146256012484)) (node (lf 65919723) (lf 22295890956) (lf 65919723) (lf 65919723))) (node (node (lf 10876099081) (lf 213369) (lf 10876099081) (lf 10876099081)) (node (lf 47008405) (lf 22588444696) (lf 47008405) (lf 47008405)) (node (lf 6128138514200037396) (lf 33334816826) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 33353271) (lf 16237689075732) (lf 33353271) (lf 33353271))) (node (node (lf 41760395) (lf 14594742986782) (lf 41760395) (lf 41760395)) (node (lf 8740697647) (lf 8954168252889112) (lf 8740697647) (lf 8740697647)) (node (lf 113307) (lf 8953903038656608) (lf 113307) (lf 113307)) (node (lf 6886012574028586078) (lf 8175028698899494) (lf 6886012574028586078) (lf 6886012574028586078))) (node (node (lf 14103629349) (lf 50364451) (lf 14103629349) (lf 14103629349)) (node (lf 27038279) (lf 8952244912832542) (lf 27038279) (lf 27038279)) (node (lf 100003) (lf 6907425195051016) (lf 100003) (lf 100003)) (node (lf 197903) (lf 16381571008572) (lf 197903) (lf 197903))))) (node (node (node (node (lf 75403) (lf 199973) (lf 8319481066606660) (lf 75403)) (node (lf 31319216805) (lf 15420854419534) (lf 31319216805) (lf 31319216805)) (node (lf 5912387943877871624) (lf 8950047231737896) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 64342725) (lf 8174887233413128) (lf 64342725) (lf 64342725))) (node (node (lf 53288587) (lf 214357) (lf 53288587) (lf 53288587)) (node (lf 6319525391) (lf 7050087903559696) (lf 6319525391) (lf 6319525391)) (node (lf 32132402831) (lf 15421642156078) (lf 32132402831) (lf 32132402831)) (node (lf 31869737645) (lf 16378886643724) (lf 31869737645) (lf 31869737645))) (node (node (lf 7400970914441363) (lf 11221713563664) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 93865) (lf 7471614250740760) (lf 93865) (lf 93865)) (node (lf 126681) (lf 33873262656) (lf 126681) (lf 126681)) (node (lf 65400553) (lf 8385584908751908) (lf 65400553) (lf 65400553))) (node (node (lf 15281266961550) (lf 13425307579436) (lf 15281266961550) (lf 15281266961550)) (node (lf 25954186911) (lf 14589757512734) (lf 25954186911) (lf 25954186911)) (node (lf 66437853) (lf 28362962980) (lf 66437853) (lf 66437853)) (node (lf 17347441217) (lf 9019316733239338) (lf 17347441217) (lf 17347441217)))) (node (node (node (lf 43324037) (lf 210223) (lf 43324037) (lf 43324037)) (node (lf 31590275755) (lf 66143868) (lf 31590275755) (lf 31590275755)) (node (lf 8177644761352328) (lf 8954170400372776) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 64868007) (lf 9020686559381512) (lf 64868007) (lf 64868007))) (node (node (lf 4865508142411944966) (lf 213345) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 8737021457) (lf 27686640656) (lf 8737021457) (lf 8737021457)) (node (lf 13040390673) (lf 25012237366) (lf 13040390673) (lf 13040390673)) (node (lf 32139496654) (lf 16386402865164) (lf 32139496654) (lf 32139496654))) (node (node (lf 77335) (lf 17480957361168) (lf 77335) (lf 77335)) (node (lf 65360537) (lf 8738938850148376) (lf 65360537) (lf 65360537)) (node (lf 25473609) (lf 7895895282591820) (lf 25473609) (lf 25473609)) (node (lf 66451179) (lf 15964957603876) (lf 66451179) (lf 66451179))) (node (node (lf 84643) (lf 27700010030) (lf 84643) (lf 84643)) (node (lf 17071665) (lf 7471889933956126) (lf 17071665) (lf 17071665)) (node (lf 115297) (lf 31730751548) (lf 115297) (lf 115297)) (node (lf 17695063011552) (lf 8601227433662506) (lf 17695063011552) (lf 17695063011552)))) (node (node (node (lf 52240007) (lf 210235) (lf 52240007) (lf 52240007)) (node (lf 14645746219) (lf 7891764060893200) (lf 14645746219) (lf 14645746219)) (node (lf 14649952781) (lf 8741140557774892) (lf 14649952781) (lf 14649952781)) (node (lf 17073763371176) (lf 12116652214284) (lf 17073763371176) (lf 17073763371176))) (node (node (lf 74257) (lf 203117) (lf 74257) (lf 74257)) (node (lf 10774259678340642) (lf 6555171302161432) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 15421267873936) (lf 33870641206) (lf 15421267873936) (lf 15421267873936)) (node (lf 34022484709) (lf 8175025477673998) (lf 34022484709) (lf 34022484709))) (node (node (lf 40185493) (lf 39880216) (lf 40185493) (lf 40185493)) (node (lf 17205419660442) (lf 28494047256) (lf 17205419660442) (lf 17205419660442)) (node (lf 8741146621743256) (lf 33876932686) (lf 8741146621743256) (lf 8741146621743256)) (node (lf 6849983638762731580) (lf 9023164218658852) (lf 6849983638762731580) (lf 6849983638762731580))) (node (node (lf 7394315783) (lf 13770116599866) (lf 7394315783) (lf 7394315783)) (node (lf 11428729413) (lf 7895339352758302) (lf 11428729413) (lf 11428729413)) (node (lf 120549) (lf 14311925749768) (lf 120549) (lf 120549)) (node (lf 220075) (lf 8177091893829682) (lf 220075) (lf 220075)))) (node (node (node (lf 27017941637) (lf 206149) (lf 27017941637) (lf 27017941637)) (node (lf 23667758244) (lf 7048713514014736) (lf 23667758244) (lf 23667758244)) (node (lf 16247379040964) (lf 17067426214958) (lf 16247379040964) (lf 16247379040964)) (node (lf 62772939) (lf 12117457523724) (lf 62772939) (lf 62772939))) (node (node (lf 12853769) (lf 219513) (lf 12853769) (lf 12853769)) (node (lf 125589) (lf 7048714587756568) (lf 125589) (lf 125589)) (node (lf 8600134121530564) (lf 26893914176) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 65400503) (lf 6274247689784356) (lf 65400503) (lf 65400503))) (node (node (lf 78996) (lf 51199006) (lf 78996) (lf 78996)) (node (lf 8740695583) (lf 7470652983365662) (lf 8740695583) (lf 8740695583)) (node (lf 108235) (lf 34157427836) (lf 108235) (lf 108235)) (node (lf 6885977045520137278) (lf 15965226039334) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 6587435529) (lf 17068653080640) (lf 6587435529) (lf 6587435529)) (node (lf 52792967) (lf 8883525435584542) (lf 52792967) (lf 52792967)) (node (lf 30724709) (lf 9018487536109576) (lf 30724709) (lf 30724709)) (node (lf 198933) (lf 16245742149692) (lf 198933) (lf 198933)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x387e536acc3a352400f0038da93e7d1e64334ee32d68edd36ac0521049c120dc85fa17d9c8e6f68d8e08c85c5003c0521049c1217c9c3a0df800e149852a6f39c8a04e8d020e9848d003c00e83e46df0cb81a5003c0521049c124278f9e41583720f884467208c560f1809e6f3813a00390a63ea919a4268f9a43283aa0df8bfe3638bb6334848e13d9c5a7218eae1b743ab17c83aa70e4d2b1ea8c1627987cd0ebc8e62358b15014c5f270e80520eadbbe1349c59014c5fa7238d2a0eb80866f685fa723808e71d89e6716805200783aa1789c4a0de82320938ffe3e6909a17186928549c2d1e1d20642645c33f0901d0ebdc5a17e9c8e17c9c3a17d9bda3b89c863028eae1709c923b487861789c4a36382320eb9bbe01886e236a90d63ed91c50ebc3ae63345c317e9c8e1708d2b36387e5170c5c21f9c5e271245c33b88d2a17e9c8e7169c863ab8c0a17d9bda0de82324768f9a42685c617086861a2860671c879a1f98c2e3119c8271d87aa3479c8a3c287651f9dc5a17d9bda08c85fa7238ee27218eae3029bbe0188daa27689e671d87ae1f98b523b78b0a23d4dab36a824e3ec91e1471cee217d9bda17e9c8e27689e671d87ae47151db17e9c8e7168ee27218eae30285f66f691ba4768daa27689e671d87ae31191c71f988aa8594ee317d9bda71685fa723837e30e83b213d85e270b91c671283761a48d8e08c85c684f90a2479906d34ac5f66f69c5a17e9c8e17c9c3a7218c0a3aba1767209482633947a61d948617883ae0fd9c4a7048d8e08c8d1e7228ee24268f9a46e91da34a8daa22aa1713b8cc7a0df8ee21704d1f3358c52347617717e9c8e7169c863ab8c0a30b8e5632f85e23138c627129c8a0de8d8e3359482347cd1e2ed91ba48191913b8c6060f44ed33b48aea3b8617327689e61f99c7585bc7ae1f9616b3c28d79859c5fa7239c5a7218eae3028d29858cc6233051df3188cbd43ed0fa47391dd857c0ba0f5615b3f7920a42261570f383d200b8bce12561530df868612151c770b85f270ea0d614691c602e9bcd471dc2e17c9c3a0dfa0d614783d631e9c893edcfb6471614f4819051852cc623908cbd416c1f20564fa73e99059468cbb63ed91a1851ccee33c8b1584fc5f284f9c39850d052481908584fdbbe84ec12e129846584dd05684cd20a41a612f1a49c596c3c40e0dfa12e0ec8bba2ef9b0d84bc01a00783d62f3848d84accf6123612704b84ba1b5846684090c9846e1023f6610f1eb808e31187dd469c7ae0238c461f850034148f9a4698c993eccfb24006103481906517cc5f284060eb415920a4275b0f0f588ff00b848d23cc8fe2b988f1349e0b60c345f383a9c7631184fa7219c5a6ef84ee70b83aa336849a17d9bda8439c4a17c9c8e3029c8e3ab9bda018812e336849a6c3a11a349a123058a11f4708fe745d8fe5846c7ae22a87de1f9a1172a6a1132d38a05843c0621eb812e0dd869208c84724198f9a3f68ffe058824e22a89da1f960eb6ef84ee70b812e13e9c863368376716849a30388be01aa10e712869211ca0ea419610f01a87aa17b85f26f69c8e27981621f3a10b3f890f747990f583acf9a83a610310d837e83f9c76840801e01480866f685e217e9c4a7239c5a0de823236389e60938ffe3e6909a17186861a4848670b610704b84c2058610310da0fe71d837e0ec85f617885fa2ef8bf630e9bda7129c8e7169c8608c89e60de8d8e3ab8daa4768f9a42685c61a186921229c2d83fc37e0238c460ec60fb17e9c8d83dd1be83cd1e6410406f304806e0e860ef342814612460eb3f68161465cfa64658bb5356cb362a58b95354cd522ef8d59408c376027853e0f141b7489902106cc1b200b81b5839e0ea8399576256957d83ad566694896269660e725d896a69d60e30268c560f160df61d9872368986147ec1462c5511304e8cf61254fbf47c91f64394ccf33397b13eed1fa47f8fba3ef9112406883a28aca2a0ad60db4759111835dc1270e851270b60d32db8aa626a8b95833c1928274ccf5c18c925fc4ccb3338bba33260cb0fd83e66fd60c72db898a2268945827c2da0cc485b2dca09d210c85a2108a65830cd0235f60bf33f8d753a5ce963a48bf1221c2ee013487b2218a3a21e60bb1eb89fa30f87e533fccfe33e8b1582dc2de0b8804d82cd17e82bd21644e60ab0bb8149828d21645f609b2a98b6e264a09a8288ae63c28b91829cb721fd889a2618945828cb6e264a09f1fd894d826c7f62db899225160973a38f1d824cb6e2678b3a2e4608f3a08edd361cd021254d833618bce360608b2d68311821d032463923544cc48612382e63418d0a2c546b743c920a44c46b31ad8b121ac60833098cb981fcd2e81ecd362fc607734c8d3a2fc606f0bc83355e9ca9238a4ac32b097a668b834e59f4ac381b97e60d296cd284c9c22848ac227c60730b6833581bc3660d695d9733cb222d7897a2a18b856fbc36e0e65bbb6fb80660169bb96fbdcce0159bed) (ReplayFast.packedGroup 6 0x2d08b9b2db8aa62e663673caa1a58d8cb6e2aa8b990d0cb7a0d0635f1b9a0732dea071281ca9e2d389ca09d8a058d6caea0c163572d583018d4c7f62658881281cdce281634f0b683018d2e1be013433b2de83398d1e26e38a633f2dda33d8d0cc263778bd232f633f0a8875e81c633b0a1861985ece0a85e63372d383098a6cb4e27282768a663332dc87f6299632f0fe9e01409d0c240961bf2dea1bd8c6cb6e8c6511f463911d8cad146487632730b8cc18c8c3ba7c2631f8a48e2d064c18a064804d8c6cb3a2678b958c5cada441922645863134848eb58c3cb3a26288e98c2d1ee3884fbf3ef87918c1ce7e39e8bf18c0caee8bfcb123b7510f47d910d8becbf236f8df239854ff03694fd8bdc28e04082cd8bcce3247a92234898b664888ef188ecb6e88e50a347990a18bbce722d9871a37b8ef187ecb7a1fd899687e62eb3798e3183ecb7a1d7a0f98b9c89a23d49ef27089ed8b8cb6e2e662df33aa2658b6cc9262862d71efa0498b4c7ea20e5bcf2a79bcd3ebc01645d8fad84bcb7684b50178369015451d18e4515c1b2db8aae2e65bfb7259bfa0fb9c19448d22644862cf3a08dc63b5612b0e1a1298b2c72e8ad5bcf2729bcd8b1cb763d58df63c650531d68b764145bcf3709bcd8b0cb7a414606f2dea06d8afdf0222e9ced8aecb523b662b70ee8619420d1d642062ab38a92138aa92118ace29238a427b095826e013425b09e82598abc89a2c562ab48591ed8a9ce0e893cb763d7a24d8a8caea2bb86b98a7c9c236889f18a6cdd6281618f2dea18d84bc75684b629724d81b18a4e0ae47b628f378a169845c9ca84550c348590c18a2c9c21ef89e98a1cb420c2628339aa1a942ad22642a61af2d3a1ad89fcb5a098831189ec26289dc2e689562732d6a1c189be1ba47a626b1fa914f489914e28c62673808e0a2fc62632d0a1c1844c9ca844625f0908305896c262895cb5a0c1625348c912f475912d893ce763c6624b3758b4a3b562473dda239890cb7a1d6a06d88fcf5a88ecb3e2e661c70b6a1c588dc9d22c5623331b8cc1048c9ca048622f82d8309869cb6e2aaa1a588acb7a88a4a572958a6288ac73e81b5bcf2d28a0543ac9ca6f3503743a9035889cb3a2698b9542cd1f642c6223460901347d901137ecdfa37c8bf1096c25a013621f2d6a215886cb3e885ce823b562132dd874e3c68b120cd620f2dd874e81c620b3a28e862fc62072748e8636562031539f9987fcb763a3875a3c961fb066894587dc9ca2d18a0587cc9ca28161ef2d5a1eb263889a23b61e73088d4927fc9ca27f518b4639189878cb5a3b341230998a05047c11e0068121877cb3e3b561db318a1d73088cc1372cdb63728bf1874ce6e1b28eb5873cb5a3b661cb17286b9871cb7a1d182a20cd61c30b68309833c29e83361bf0bb818a0cc61872d0830542ed0ea42e513b8619139866cb6e2aaa19986ed22648861b72d98dee1c08ef186cc2620c161af099830586acb6637b87323bc4253097825201361772dba175869cb422e661a31fd8881867d216484513f44f8eb647d9219866cb423de8b99865c83e442d13a4859109864d1f644f618f1d482a281b616b2d98e6a3cda16a3bca18b484a1874859229860d13a485900d85fce8e37d8b763d987423c661772aaa17585ecc623c560a3828921136fcdb236f8bf140cd18e40c61772cf8f6e2e66173462918e47f616b3cda16739a8eb5414c28e81b4d5b2db8d590e6c0760e64fc703990524818fc5854cc8231f8a6584fcd0235e612f3a3a0fb3838f193e6c3823208f9983acbe62f380ae0f5501b4639019835c78640e60bb3088cbd724cc2a2108cc5723cc2235343a30db85ba00183a10e7c36e0e75c8b0508b15410cc323b54f9f3e79041721cab229948ff31e8d0223f83dd71dccf61225c733088c6e1098cbd712ccea1425c3b337854e04c846d51ecc6e109a15d41ac09e14f836e41a83c62e98bae0e5947a704506b0db90524159206482903a41a83962ea9c11473c0b6299504741186da434d1ce43446a31a8832a1d85c2f3188d79704c13214f846d6f6c79e16b5bcf2cd8a056efc13a12354832d68ed551ee10240e50ff45d90fd4d4e14e40e51e30db83a1476c14a471cae60c251af1fe8881466c3ee70450d710783d9429cc662fc509f1e585ad426c80e32750871ff804d419c12e058501f1ea89e61f24fff04a81ca0544fdf0198fc30db8c060e84f9b03183d917cc08a82e405347991ad003c052104800d0eaccea35242f70be82f6013400f1789c4a01483e200385f28358fc24198f9a42183aa70e858e07c9bbd3f0dc1201484467208c5600385f28359c2e0ea83e284b837611a84662ec800a00483c683a85c53ecd20a3f74fab2d48ed53e5d06e3e990213abcf960054d1f318a1691f9d0524819086161400f1f98d0200347e7014841270483721119c820ea9c8a0e985fa1789c5a7239c4a2ff8d8e0038cf67218eae4d48d1d003c00e01483a61a1837e122400f)) (q (ReplayFast.packedGroup 6 0x54c650b0d1958954bcde2379952d93fcb1e90864fb93fa4f9941c7be27b650344ea2818d1ce6a8d18ef185cce2a85c8b8593fe4fe57683565b364ff0d883465f964fb53194ea0d3958d93dc2825d964f32d5830948ec59214350bb42e923993bca7693acda22cba421939d1a2413635b2c4830584ccb128d6508b84c9089938c2e692764c79318871937cfb63485223488917953fc0ce53f64db3688e29935c01e04463c329ca3c1934c13a01350ef3088ed12edcbb643b64cf340848d36accf636a63f38fc8921932ce721c88ef1931c08285b64c39298b5a3d78e763b68c322dd82e61d08d961afa24e33a8386292a26692fc7b62c564bb2048e2d92dc9ea92cc7ba23b64af318a20992ac73a0b98e828724cb332a8cb22fc62df9298e763d78b5a3b68c32893a2de3c764a73d78e7652064a333a8bf1172c2e617263cb007a3c9172c5ca927ce8e1ae649b84287c5925cb562c56493440904d923caae446648b35c8d6e2fc648730d87dd446cb428b848cb27a911a23262938a48e21920ce6e457647f45491fd91ed15648b64773a38f2591cc7f6250646f223915d91acdf227564672c388f5918cc3e1f8645f1faa0c9916cb1e29b89721efa3b5915cb5687b889a914c7e230d88f58bfcb5a8bf644f02e83dd8bfe2fe895644b324a2e9911c28e86fa0ce09464433d58e7690fcdf63c5643b2d5a34d8eacdee8ea6437311a16d90cc28e827518744b918590bc7f626d642b1d78335909ca968a661971ef8b2a86589ed908e2b227c641f2d683090c0c2760c0641b09d8a01905e32a3ac6413245a2523bb640f82b89f1902ca620cd640736689e9900cb0a23e63eb0b98e828fa63ff02981118fec75a8fdce8e3c663f344b902d8fbe3062c563eb3b68ed62c58c3233c8d4d8f9c08223c45d338185d22754a332b58eed20eca328368839482ca96482510b86aa26e5e94cff0bc834120fce8e2c5429b20f910a27a423f0a6823d24eccfe24e88a58f8c7f625163df8c18ed58f6c0821f663d730c8d49481cb4283442a70a992058f4caaa3db8b918f3ce6a3ac60b382c89e98f2cb5634963c789489158f0c7be27ba3bf230911b44691418eec9228948ef58edc9ee82b917e2e1516345892358ecc29601363af378a3ab39a8ef18e9c3320bc8765173d15648b8efd08fc5ce08f63a330f87dd8e7c16a0874fbb3ee8e318e6e29227a639722689418e4cb422e5638709da3858e3cc066fb638b2c78f463688b8682c89f18e1c2da8e0cb4e0c0637f0a5823d8decc7a0f7516b39d8f1d3ebcfae45a637739c8ef184ecf5a84e62cb30a87dd855cf4636897a584ece0e849ce763c660e339d8f15832c88e2455c7734388f5704c8d22c552274128fe605940b302c8a65485cc3230d8e622968871482cb362e452070a6804d47dc8c2245912244551f333a8d4d3eeca8e3ee51e70dda12544cc38644c51d737ba2c90e6cc1e0e651d30e09c75472c38685551b70e19c75467c37270450d70e090d523fc38623f51930fca0c9463c3fa83845bf0dda13901bc36e01b43c30dc83c10dec37a16f45c70de85c516ec37a16e43c70dc83c511bc37611b44670dd846511cc37611c446b0dd846911dc37611d47c71ea87c51f2c7aa1f247c31ea87c11f3c7aa1f349f727089f50e5c36e0e5491b2d8891927cc9c227c49eb27089e92e1cb5e2e14ef32d98ef10c9cb6a0c94ef72d98ef53bbcb663bb4eff2d98efd248cb6224849172d88915247cb6224743930db8391458d18e45851534639151005d1e60054fcf4798fcd43cd20a43c503f482903d446d1d6446515747d915545dd1f647c515b4859159457d22645750bf48990bd41fd22641f50db43691d145cd0da46d510343691013fdd1763fd4fd345d8fd12edd2062ed4eaf4818ead45bd2064724fef4818fed2edd1922ed516b4678bb52b6d1722b6516745a8ad9458d16e2b6515f4588ad9456d1662b64a334568a31455d15628c51534578a313e8d15228c40173e880150f2c3720f263730b6a36f0a383353becb663be57a737997a585ecb7685e62272dba2258bdcab68bd623f2dda23d891cb6e8914d2b01c8d2970ec37670e5bbf0e19bbd857c38285760cf2dea0cd827cb7a82751130e19111825cc7a8304d972dda095361c38636147d71eb87d51f8c7ae1f849d72748d9508fc9d608f43b30df83b10f6c3820f643df0e083dd121c3861214b9f2db8b9d2e5cb6e2e54b932db8b910f5c3820f543d30e083d10f3c3820f34a0f2728a0d280c9ca2804a0b2728a09229c7b622947db1eb87d91f7c7ae1f749472dc89452e8cb6e2e844970e18495122c38612244930e18491123c386123494b2dc8949250cb72250494f2dc894d254cb722544f272dd8f253c5cb763c54f1f2dd8f1d6fcc00e6fc45df0e285dd0cfcb7a0cf43332de83310cdcb7a0cd4f1b2dd8f193c8cb763c8631b2a9a3198b1ce768b162a71d2a2a5881ce02881547b0e0947983bc38683b5b0f13b9b0d824caa6824636b) (ReplayFast.packedGroup 6 0x3d78e763c78cea1e186b211a8516167837a60283fa0fb9bea79c9e9e78b82161a4a2467a58b82624446b39d8f5e3c785b600195be33a878611aa24e145859e0de9e7278b84ba732451756f8006145502f0d392c11e1d02e98546db57b834e5c145c700d803a899451719685a511ac46a7d284b2753446b13784ae742437b30ea60e0ec40073d78e762d68eda00184f21e940078a9a24e3808e0a3d78e762d68eda95e9cf28b1a0ba3b585fa34e8d423758f1e33aa60e85b849a3a7877a001837a7b59ece7b29df641c9ed10dec5b61ac8eda1268e9e0de846a78b9ede7d2446b182939a1a29e2a0fb93164c6a0750dec5b61ac9f6698a9d89001c5b61aca2a68938e023828f5e39d8b5a3b6a57a73ca2c682e8ed617e8d3a3508dd63c78cea983a16e1268a5a28f8e9e1de837a21c851611a9de600183971719e99001dde61268e9e0e5869200186da7a443973159de61269dea0e58c060fb904e45c9fca2088c9d11ac46a1e18bb31a486967bc47871e180061b69e09001cc0600147877bd86db20899d111adf167bf846a784437b16d86b273c8cea1268e9e411837a98a939a171860a7c5846a7bf45c77f4a02a11acc1e001437b30180060e5903a84087860de86967bc83ee41a9dc2119c93635f437b11a8bb20de85c6004846635f89361b6860a0fb906a77046db7bc8546769439730191e20e580760fb9ef511ac47211a813235f8936770853a76940071a486da00190ce432a0f284091e20008471411dcf233a849a3a79dea1a486da43490ce43290a2840847211a801204c85ba35f89364119d9577ade727809de71a59d8b182939b4e6939e81d5cf30e083da00ea075434cbb22eb86921b690ce43290a23e9a102171837a004846635f83d224d90467819d960ee9021411c60a1519d89145c5b61aca57a17e849a1de90461458bb24349e7a1a486da43390a2171823217f9de5434cbb22ea849a1de80067f89fce01d8696478903a1e183d20de860a7be40072ec8baa1a486da433a0f242891e200185c5411e03a7fe9eaa01d8c1e478a62a41150731a286da3018076433a0f2478451717e849a14585920f4877a17f9f0e1a59cf241b907283c90d21b69dea7f89e7a01c8c024785f0f7a59fce7c39edf30183ee1b845171de865a1459e967e99fce100869260a45171a5a6321b690ca840846a145853a0f49edd98cdf8e79e840260a5cf311c846a04b853a73c662f011a26598ae62a1a5868a7d5662b7f486927d9662716687a556fcf5e1e9553375a84b27d854d754c95be0d8834e535662343b8cbd987c4e678a661b3d78e763c786ba1ac82fa93366173408489984c3fa77e660f009802a899644f31ea44d982cb362a5a2e1981d4c225e96a18ddcde28dd66032c88b8597fc74e06465fb2c889722e165f7068819e01365f32f58be235f65ef2ef8d7d97ac3de3828c7a3c965e72d389fd40bc6b21ae82fa1234acf40b912e40a8b6a05c87ea4558ace24665e30b98309977caea2bb86bd976ca5e0a78946968c8a2013481b206914d0c4c72e8f142732d382720c463c735887ea223a3c63bf41939688191975e0b68cd41930648887968833e0ce829e22165d303d80ea01342ff0bf8aee0c465cf39b8eb5972c2da0bf65c7268822d970c19a089422b041822996fc39e96ecc9e96dd17241365b339c92218d6cb5a8d68ed596bc2f20ce65ab2908a5e21f65a7201819625155bf56f835652b65a30ba82960cd659f3cc96e9924e4921f1637f0baa37d3afce2a4848ebd966cb5a8d3607b33aa079965cb523508ed9964cc9e963c0e63f491b1962ce8e2958f19961c93626d6583223891d204c81227a64f70a1a4f58ecc29e8ec657f1cf87a5958cb3a958657b16487a595dc99a2e7568b29d8a8a5a262133daa40a8b88a3e290a21191fe47e38c6573143911213f656f95b95a1902caee2ba874e902a56995bcf2e567656b1d38f1989acb6289a65672a989aa2e8483b2d887ea20e631f29da31e27c65632698b9d957ce6a442655b2f78d4d955c17a8fce3f20c965530b98305232cb2a1ef88c9593c34e593654f577a54b0d894ed951cde693b654383c8fe194fcd1a3ae65370d3980594ce53294ea5367ca84de73f653b12784ca1319d0594dc4ae12c9d2594ce4ba7919cbe12e9e2192ee4ba72e84d278a652f12784ce1319f59949c4ae12d9f9592ec4a61289cc5903c2360aa520348087361c89751480d7321c998e142bd0ae1c687325cd50af1ca87121cb978938bca829494817270881644d914a82b914e17091ee0ad881e38b4a1390390ad27dc08a85b45cf1fa85cd205c9c228489f620582b640285c2453920292e4817205882a45391ea38b652b0a2828657649130c989123bf652729d8a925ae48472198846299652331a8c66299651f2c789f1946d6c22a19ac9945d6ca94297e1944d6e20d397f9943d7260d3961543bcc2643b4f9f26188ed1b8c3963e786e1488d2222e1565b590975e0d1952554cd7825968346))) (q (q (ReplayFast.packedGroup 6 0x273941f0b98e822c5540f507895e25c940d507d41e2599409411caa24115e4f39d8b761ed89ce2d682da2c554977938f523d09495793d3fe3ce940570fd5be70f9e4e0fa9ee19b0cdc69afcb5a9aeced69adcb120c266b30d392c99abc29229966ab0d5925d9a9c4f235348a306388a225166a37508d4633b8f159a7ca6e2e164172cba41627c4a032cd8a0127ec9fa1f861b73cda1b58e2ca828e2669b04ea4cd52cc35652c54d71b394d59a5c86223b6693658994a3ce99594e4d3924e58bf1578d6f660b834e578668f6b79af63cc9af99a2c38a0e186c19a1c9d62fc5e070279e05463c37246366834d4839d99fc0ae043667b2f3848d99de5b63266673996839d99bc36656d666b1889b3b31b83d16c4db3a6c69b221319b116cee66a6ce84d26d0666b13284de6d86667019a639637d8c23d098dd998cc2e112a65f01f83b1996cfd241266572f38d4d994c5fa3b5508b1299089993cb762db8f89992dafe3d09ae1991cc7a0f66643306a63f019812a98edfce478663731b83d95e6d79a1ef978d835ccda11b45bb16ea0d6478663331e83d198bc0ba0f3662b18ea40d673c73667366276588f32652661f3358d21986c70e1cc98e5984cf4e3cd9955983cf2e65365eb6438f32647657b31b9b51944c0ae0f5640f02b83cd8fbc0ae6e7cc6e0f55b6b07080960375b6783c8add6cdc80e26b5b334d4a079184db366cc85321845b336cc9b656cddb366e7852e6da63af1c387021bd97517f3e5420545b530f5803a2fc5b4b3f981516c9c09a7f3461315785566c986126d25b3314d852a6cc86126d462df31e83d58b6c54604c846d0f2c09a0f2624f3d48f4a6bc61cf20b8c9d850ccde11b60f73148c9d81ec09e1569fcd80ecc622dc8b7633a8d757f3cc5a0f15fa70278c560f15f673ce9ae17d0c13a3615f170f19f0f32791724185eef09882fd7b7c6020c15ed331ea15d2b7c0660e44a2f2be8ade0c246132dc8b7a04e80ba06e460f1848a2e1835ecf2ac8aba04642bb0aea40d7a6c06a1f19e9784281557a4c05a6fb5e6703180ba2515e6333d84f26ef5e333049e2683d8d2178bcc5278b508b04b908978bcc0696e9e25119ccea31e8465789c0666fb508b337851e163908a11b5e0b0278c56781c526163a1420f15dff2e98bae3485df74408fd577ac12e144846d779caae8894ef73588ef5765c7ea2598919762ca623c58f1a31e86360f75d4b7529a522599a75752c95e25c9a59750ccea3515d132508952740c20e26f5cf302a82ba4325ccb2a78b4a37089fd730cf2e8eb5c4f2d4a3ed702c86230a80821f848cb29c88c9701cc2230c8e616faca7e2598b8508ec23a04d804d4caca7e2c98b85479d23248d912e46289162858b85435dd2679184e67e5506b0208c2a21887dd1abccf630e84f635343979449ae5001cf5e39da1ce2d6932a8b7802a2f88bc600e80068938e0a28f8f5e39da2c68a9877a3b586ae89187a643585ea353859213c84fa166a0ba1979be204390d27899e627999dfe730853a0e591e5411c26628046af39d8f5e2dd932a8b787b68938a4a2c58bc63c78d42411906a1aba619411ce763d78ed617e8d424115be349293260d89285411ce763d78ed60019be217a90456f8d32a4d5a2dd4dacb4a2d4a16d4cacf5e4caa6264d383860e2837e00190454cae24e3828f5e8b1932a196a6214cac65a00183860e286b20df83824ca9be27899e627999dfe14e83964da5be300983820e28036434865e0435bdf30d8c3e3b4589322d882269455bf56f84020fd840a6f755bf56f84060fb9c0556fe6126f853cf79784de751539b79684de750533f4cf9e7e75684ca7e4533f4cf9d361319cd54cfc4de1349e4d4cecb5234d8ed94c6d80a8b698c9434d0d210183ee70250d37bb83ea71350cb01e811941cc94635f504741190727d084de740507312b84b275250477899e6212e9cc12eccbb279e84b27554bb312e84ae73447877d49d121379e3112dc7862ec9d0612d9cc52ecc4c298747877579e8212c9f59182c60a12e84de78e460b74684ae7364397799868e789437b30e8ed1001c37a3d78e763c785b6001904633a87850dec5b61ac837a4f4a4a616d86b23d78e763c7a24e4118cea0de8dd24f3a2650decf5e39d8f1e4118cea0de8006893a2a61a1860a171906a97a8395182cbc62f2a2dd0e5cbb27b3868a7b2437b3d78e76873a24e382a2c64c6865a89380063d78e763c78cea0de839618285b68a987861ac907298a997d41cc60a65f86961a29e2a0fb982511ac3ee0fd9e450e5c46a41183963d78e763c78cea00185b68938e0a8b1878641ca60e19690c941cd0ee30e90710e5cf5e39d8f1e33a800616d8e9e1de878643490ee30e8c360e59f65434e24e3d78e763c78cea16d86b20018e0a380a2c635390d298a931b196a0b94c5c13606950d34ce933e81e50cb98883b241cdf667a684ae7f4506b0e18d0298b8491411cf5e145ce76873446b3d78e7687395be00185b68938a3e) (ReplayFast.packedGroup 6 0x92a88ae0a0a7820d383966798de20b5872639c8ef22b4d22a48d90320c9816a2b48e362249ac52b4c88a223a3e26ad48af92aa2a62da87ee5b296e25978b222a08de20b5872639c8ef2488922a82b88925af8e3622b88979d689ed224ca9a8a6481f11886991fcc0ee22047ef1fb95d65f897b22a48b2225c8b8645e918286e91761fc97625e98d9a92997fa8bba7125e147f31fb95d62a497e22c897b225c8b8645ea1ba8a997fa378a4aa5e1a4ca5d147ef18e87ee2a487f20d39a6667999ae2079ae63d7a4a639da24a3669ac65e98b2a1efa399207da668bb922e45da2ea324865a61947f318e87ee0a08a922d6a4c20e5834e95483023789a6666b82426b187322ca87be27b9136452a0ae2b485c247b82b6207a2e91fbd6ca5a48b222a089722e1917e82b87ee9e18f5e9298e768928d9a8a296bd1fbd6ca2d6a5520c0824291696bd092c9ee092824638d915627a889222587f21fb8da63678fad9e1d6e237896ca5a4965e2c88a8225c872696c6783945834e9dfc356530661b4848e258ebdf461f659831bf86f266061a38eba61a5e25fbb006801e0695fb32a98992868578f3d6a125599d2123ac553f54f96660d1978d7dade521279f397d1c26e0bf57970b8830959bd25e0d192e11a3c68e7da9fba1a49fd51a3c68e7d6868a7d1468f1a5868e7ec5547551966e0d197959dec7b22738a659ddd67a5e88346554555f5eb96860d1955d9daca769da677382e8c2299567634118aa28e8a761812c7be324a0499bfcb5a9ad4bb3040a6fe2ec661b1bca6199dbc88221d8c2a85b4e372708b2a456431b37891220c68ad1389ce262868e359dae39a38d64830b5a481705ca7670553074c1930a01367670b9a1b19d8c266844616b1bd86ca85a675f8e2a75b09082fd0c0cb4e0b983018f8c9968f8514f2da888e1fa88324419122453831b0c6891985acde22ca8da285a6757897a4ed9d4caa62648b959d3cb321efa2a99d2cd9a87ccb4287c67472cc8da21efa1d28ca89e987cca9609da1f19d0d4a20d495b52b4cb6686e914e2b4a2b19cfc99a2e58a3a29089462c383319a9cb2a94142370a78236013661b1ba86f65db54bf98683520d694bd986d5d20da949d6d4c3826d4657b0e0a57978cc4e678c5e0b0fd9e0904fcae604f619729ca195485cc22485658b33da6a594ec7369865deb1299de9852cc2685265270a58331946c75a962449f127a52592ece2e946520394ea4b942bd2023b990ad8baca928ba65a33cfa5a19c9cb769c965772d0a5759a7cb1e9a749fb30f89f986dce6a86d5d8b318a0b95a2c0c276242bb02a82b91d5ca925a245cb1d585c990ac2a290a439b0db8399474c4f2474673b13c91b59cdc28e88a4a032a58a019cccaae89163d32cfa3d1968ce721bda2b33788ef1201c94e252880696862ab368a2b227a493b25987ea245413f04f8939859cde28aaa16547dc88e47d672f0bc8331906c7ae2d3a4199cae72a3d38f464ff672b5008f52524672727387b22ae8df6299672316685059c7cf76982671b089821a04189ad4b5c34e4b567173718ed19c4cb5a978670f166850d9c1de1652166ff2f58bc632f64133529de18c3ca6e2cb8da23d1913e27c5e1750b8d1a4d55de32d5a6fd6fec2e61d0a49d411cb4e4114d771eb87b68c34b37785a19a9c187ae2fa8bd62f1926e51d94869c383462d08dde51492c23688aae2e58b36264898a32e941650b87be6fe4b377858b4249b83464b09c1a3da948e9c1948686694769c394523688bc62fa8dde2f880462f5803a0c581aa5108d7605c8b367785e1786682be9c19e163ca8f6a9c0a7129bc944251d942e5059486523895a22387ea3788e6a9048b37358938d27fca962cd89fd9bcc7b62f887b22f5899a9bc67131eb87b62ce89a623a670f1eba70b2a58b3690667031eb87b22f58bc62a989aa21c88760418cbd785e60a958a5662f18bd632e8bea37787ae51d942e505948651487be3689bfb8118c92196932d56fd5be6fe83fa1019e159b7ce9a2c542bf2f18be29c18d461eb87b62d582fe23b82be269a6de09892c10afe7020af5c17368a4150afc7ae9c18be22f18d462d587b623b89560c28b120bf82be9c2a1ee7bb92ca70592c64ac82428e282764aa5c1737d8f66705670b9c282fd0afe7060af670b0989e110afcbe22f18d462d5830a2be82fe0af867a4b042bf2fa8bd60af92c19c1e6e63dda27e40b67030d394619bfc7ae1ed88f99bec10a2ec66f7378a5b19bccd7a25066ef26888ed9bacd7a25442cb10e83b10afc2ca0af66e72d6a6d59b8cb5a3b585fe82266df0d1926d9b6cde62055e1378492660d192b1784c34e0d59241725cb123b65c3f9ad8ed9705e5f23c555bf7259f220fa9eb5464d5be70f919278483fe7054bb31eb87b22ad887d1e1cbb21e1502f40b94619b0cf729b066d70bf830a17fa6d32c494819b3c38e12d84e218266cb1a98b150afc9ce1ec864a0af8e1229966c73a08ed99abce0e9ab5ee32d687b6)) (q (ReplayFast.packedGroup 6 0x60a99e281299d26649a5a0b58e728bb888e38d922960acb6a60a986261698460b58e722708b2a22387ea459d15645959e36789a62324a83d6f7ce16332987a69ca04a6b6479b6f787d51ccce16196920633288aa6b5987669b87be324863a8eb99be8128f6a1e69afe1cca029092ce721c9a2b248a922e82b8249a10c77a065683f3788e721c9a2f1a0ee17a988683717fa6bda0cc2e2907682f929a82b17f82fda09cbbe2f38cbda08c8ae941681f21b8cc9a06c6023b768170f383d2030a15143ac27643a68130b8849143aca9643aa3a2280680f0d1959da02ca920a082b5956c1461254bc32f0a559a01ccf612468030df838613f67ff1cd873263a67fb375a4a59fdcf5e9d567873da87429e1a2e18b2c8528b267f329da29d3eecfba0bf67ef39b9c159eac92a2c5655f30d8cf2351624b33d8d457b1cc2232e900b2f38d453eec2422cc8e9e1de8e160658b4209d865a9f49ec6368a0de18e96be66a8de64028f6a2e78b9a2558fba698500b37982826b6a2821cc922e402917642ca7a97b1c2761de819617f865a2d0824222a8e1617d863a9578f6a8b88b9a7b18a3e332a3ae67ca062813a24a5e5a7ee0479ca2101882a61167ef166a70e13f8cf6125624b332a0623a788aa354a24a4c64fbb32480da3ee67eb0d196bd9e5cd1a62d655f9e5a4ee5af9ada95799a9402d00a403a1ba82b9cc28a79ad99f9c17224667e3029810d9f7c34656167db2ef8bde37767d71e58f199f4ca762a496bd9e5cde69e567cf0d194f59f2c4fa35467c70d195ed3ebcb4e17e8fad9f0ce0e3c867bf39b8e6a67a64832daa4819eeca762a29a5d9edc88e2578d624798ef99ecc7fe22067af257a6019eae2ea0ad83fa1864e2b5998e299e9c47a1af67a318e8775845e1161c9873663e611767a871e6554faf8458fad9d5ce763b665cb2d38b1594fc34656463cf3248b2a1efa769232cd0e23263831d08d958ddd20e86ea2818bdc4627d8615739ba1558a6c2de08f54df537836257362571c9a375855c6ce94f55bb3688d1a8f354d356e94d20d394a956ec3560d895b967cc7428fd41977bb8195513e4468bd419706582da5139a2a59e99f26628de69d58196513967a68aa29a67f99f26628a822c889722e1918245d82da8959a3e855a3818a6c1965139a2a59e82da8a6998a379a5ca9d5c24209da41e688a4ee68f65cb0b6a25668fa5ca8e0e38268865cb3798a820b6a1560d891fe554918a980895e686a7562b9a1f98a6c1965139a2a59e99f30a88b220d8a18e81ca09e55499ca06699f2733c95e68659f32a086e61d7a6f6690544f67c944e5b29a662a4a29a87199ae3799ccd8a6e1c666b8de60b6a59a6b8a74e8e09ac5513e29a972944e0b682769079ad5513e5ca8a68a822c8827609b96be5139452698836225c95862e1819245e86e61d3a1ba7309ad99e5cde2670629b87182da97282429169992379a4ee9079a6d67cd9f287199ae37982fe733e29a89c9ae167cd9f20bf9cce2c882da09d826e5af944e51483625618192650874e1cf9ada678830a2b9a1fa6aca2ee223895e35891e5733e1c609d99a967cdcce36882fe09b82569e5a2723798a822c882da5b7948651f8362567a0ce064804e1b9874e1cf818a6bf99f20c28e722b992228f8895e6af6797871a27266f5ccf871a796733a1c19e7c19a8275ccf2a08ae62d396be66a97a647f918a9809cce257958687e9ab19e5e2722a08b2287182da9e596de66f8de65e9a42247f8242462a6027338306257959e2b9a1fa6af67972a08b220bf82428a7a38a82b895625e895e47b826e095a7969e6cde638a679787193ae4ec952a668819a976a09d9e4c36254a642f21fa42e21e678f22ba4599e2ce6a48841977bb819668a97a20d396799e1ca3e8fd41977bb819527dcc3627d60b31fd88a1369cde2369422b25c87be82c8b85065c19608a863a5d8422b08a8de68e697d69e0c2760bf639b9d6a4ed065c19618ea399932c94a25487f626f639b08a99ae37982fe8a6c24209da4ee6b1624b346a065065c22a0d3a7824ae92c20bf824209b825609d96be8e2a45a255895e5a496b61fd88a201380ee065821d08ac22a5fda24a89fdeee5b7624b0d39ae13ebe10e283422b89f8229369c9724884ad325c956508ac63a08a47ef255822d0e5e0b6907422b08a87ee57597e29c497865d88de62c88a9222497d65d18ad20e5a4a6366a75a9084ad30a1a2ee48b90b2475865a5c148af090a08908ac7ee2d688ae08a92ba4b096ca5918a82379828a9c4965e0b587162b483963d7a4a639d8eda3668c3258a8e2a47a91fe06d918a0c9a60205a817a25596b62168dba9224ad31c582d60a28de62a08b222daa2ee39c922a48d922240c8892255895e0c996be5ad816a38d87f6222894508ac8ae1fb82829e0834e66b8de69c499e60b587162b49ae69298d9a5e9994a47a81b642a8326186816a05e83ba6ad9866265859e08a4ad31c582d62daa2ee39c8ad122bcb6a1fba2a6) (ReplayFast.packedGroup 6 0x3438e6e3ac51ff5a19639406e74e172a85a18e87f3595967659a8e6e2a08b569e09672a2287f21b382fe627824234f89568e247f39d6a30d172e74e1729fb20c0a87ea1d834e18ea399172c5ca9d3a87e69f834e9e09a2a0bf8242095826e677a4f20b887f293b8de666b47f367182d60a099a61c587f247a91fe06d901a0c9a80a05a80ca087898e6ab817a64f47f3512944601399a68ba8c8a196985e69789a242187f169fe74e0d3863a68a45cb9d3a7821729a7e71d9fb2a16a88358e96865a65c7729a819671d96ba5a1964171dcb265af89c236882fe090a4fe8e2a4b6379895644da19258d963a920921a39b8b562229c763ac5a7f172a78269f9fb2a1f834e8e6e75a6775a7f1728e169e08abea1f834e0bf82426718e6ea2099df665a54669f59c765ea5466775687379a399172e78229aa74e671a88e1729fb218e968659d966a59c8de239a8b263688e2b8aa954a22c8e29a23d9c69e0a74ea168a6a3858abe18ea88b595966a59c8e6e2d589a236882fe090a416343a887919a4f1671e74e6719fb218ea87ea1d59c7385a7822af8a6a9d3a87e18e99c5a20cb56268a4f22c388f63439c166b159c70bf82420d39a066719a1e2d589a239b89c22cb8da292da41644d8d0e920888a23d687f0d38249a1ec34e68a68770d39a05a16c1969d3deee271834a5b764db29da4d99d2deeea08644b2a2a74d8f3ca8a91249c77bb89c5697e7ba669a44a69749c7a08834a0d4877a27194c2a08a74a7ec834a2d0a3cda13cda29e663cf269a2263568a6a8f34d3f0bf9f460c282762c388f623b8d3e1f868230d6a8499fcc05a0e7645391488ed9ddc9a6356676f368a1d1638c7066386753226898e23d674b0d296a19d1cb429d963cf59796be368a3cd9c2cc1e47866e32d0a551941c24293b64c702e81a54fdc7be4fda45f256a45d92dcb2e9fc64070d6834a5a763cf2cb89c2874920e487a482451888a92d6187379a1858bfca462c561f32cba1d1878da523249851861c28a91f61732628b957fcc9aa3565fb30b9a4f1557cb26552ca8285c55471148cc9099c2660bf53f7a1393f554fc7be4fdca762ca89e94afc7be66952b77519c420709db9160c582619525b30d87d5447cda28f3510f22387ea256817a2464ebf3798ebd1d5c7be7fc47331fd89969db424b7bb8732a1687560924d133748dba2fc47570d493f50c6c88a456424b1cca85a443824a1d5831a53049173e98fe10c6cd120928b42481831a39d8f5a88fa60a2e78a3e29a89563c58d5e5a496b65af888e1fa8b2a1ef891647d9126343a0ae901a1e10c6c24a34492065a496b65b88a8a223895a1fa870e0c692065a4895a2238a8a445913690996be2ca87be94188c227a82423438d9a8bf475709294c20928d121d5a71259747574819692a1d96be2caa5763d696e21d5a5a248aa0aea08510f1cc93f6a164d172a989922e44d13271824a5b749c74fd835227148a734288a5271c9c6092920653049c74fd83522714c8f4438831287dfe222f9d55271d3f609294c25a4953e5af8d5a255899a5ad89c6496965d271e74a22392be4ad911e3468d123458e6e1b286f20b587ea2238a8a2cc8b6a874920e48690be448a48228791761a6891a28889c670e8e2241b8c8e465511f39b86ca2cc8eba487911e23087ba9c2553f2a2a746495965d496c2e649653f709296794fbca2683250871ec9085092d256092525b09da185495c2e68a1424b0d28249458c9921fd8aa69319fb1092d9ca87c824a3d68e769b8424b87c8b4290993ee09282d62da83160d1955e9d4954a39c87264589545092c3160d1955e54f925a495824a55253ef90992064fb93f66909a2209299fd9b6cfb23f261f30d2a1f268f424b1ef8b2a27082d60a08a922da8de209263a33838f1587cc31687ca7760a08b6a48199fe0bf82428e8a6d99dac99a96966db2cc8a9268887be9b6a76a6628c9218f98318e8cda268861f39dd88aa9c2a1f248182728e868772668d59a1cc08a921686f3e0a60947ed1fa44c686b3088cb9a16e85a5b261572cca1553f1d18e0268fc5a19d94a15b98b9a18d94a15d9865a16c34aa164ddb09d8dd9a17cda23ad61131c387066554ddb376a111a16c73268a58eb1c186fe63a6857361a55aa14c2e22c5684f44b9141287c88e448915e287a0c9a12c34a5b267979e59ad5a11c3de2008c7a254500b2ee90099f3cbd62fa8e129de66df2fa8be21eda6dd9bacbc62f58cb99b5e52232e64372f587b22f887b69ba4bdb2f28bda32f642329da4211ccdeee1cc4fbb13c8d511cccfba9e08732a10604b023a43580ac5f60bf5bdf090a551678cb423dda6d560ac346559473322a8e161cc96de8918f762a9865a1e696be60a9691458c9c22ca916160ad5ee332a0491ccc65a1cc99e28918f762a9811e1968e16332a7ce0d1982a559516322391628ac59e31cca80d60acc920369c9d1ccc65a0a08a922da88aa385920633287323dda71295d879aa0b9bde378863a)))) (q (q (q (ReplayFast.packedGroup 6 0x2d69c3d162c58a4238fa681e4f973e5919da4acdf63c869273c28d81a48cc6e8574daf3058dad92ce4b268a62db336a2d943ec8b220987c5407c49a3534daf279901e43e8dad3e6ca4218a8f99a47cbce33068d73d398b9a34e8d2a35691b33684713e6cf9a0f680c229969179caa9134fa946a3d294656ccc86233159176cc99166538f4a64359173d38f466455b3365999523d499190e7db320e763a78e98771781cc5a0f99e05a43cf4655749c73d289c5a42c02e0078115a41c4f699869033d18f3a5bb55975658f3a3d195ad565d5963cb959172ec02e007810d182c2c60bf44b712d860a13a84be72e68ff7e29e760f99ef5219ce5e2198cc9996c05e99680e5a3ec13270ea8f70618ff641d68f3301839d418d06241ea8ef0f1800a11b4cc730a8cc52e4c9aa08ecaa62e440fb08b82260c282fe03e80ee08e68eb26999de93c82fe2c3808a23b68e744da6a5677e7766774253094a34d9d0c74e00142eb0ba83319cfc2da896642f0d295f17bac99a9cf56779d094cf0d7834a53355c30fa83fe7ba54bfa36a42e26f54b352f95c252c9675a38dc6e20a9ff5a37c7fa21f68db2ac8aaa26f68d768e9ade3d09af9a34e8d26908f3a68a68d33cf8f526b968cf619a8cb61c8f4661d57ff6008f325ff665b9968399a31c13a12543431d682f28fd8d96298a69a0d05df777d87c5a30cf463cb9ae5a2fc13a12168bb0b5828a1c58325a2dc09601581c203968b32fe8c568735cdb300918e1f190f241550d74359cd9003c0d625d800d048caa20484d073418491a2bcb7a0b6a2f1097c25e0bf491f448a1ba24768ab3daa6094fbe1ba4488d624fb8eeda29caaa2e868a331e859a167a4cea27c02e0f5689b1009e25a25c09e14983c5a24c0ae1058119969c2da0ce50d796990d613184ca75750d79699d3a13790d5969c4e213984ce7495cdb736a5a672f84ea43565a7135a5a5736de5273684d27a0688f39d8b3e3d68ed5a22cd0612268832d6a6c5a1fcdee3d09221595cde6595687b3838f25247c9222478a2628c687784b8e0e1258d063c5673f066a73e2b98aee2518a5e0cc686b3a38f15a08c622a08685b20a87c5a0fc69e361682310483cda02caaa3d8a2e1342cd0a123626f89ba1b56c0caaa3d8911932bccae328a209692da4a3d39b01868c03601081a5660d982868413f2c3813d485cab2485651f29ba51d9eeca829ee655f235a55d9a9ca729a965270baa525956cd0a95648172a388158facb5a8fa4acf25a8acd8f1c95a8f1431337b8311975c27297565db0a5a5d90a6ca720a6567359c88ed9edd5523d095a19d3c42616b5b036918f426c065a71369cc593fce6a3ae64bf371a21d92cda423cc9a3d692da4a3cc9a4591fc80225164735b88f325b75aaf6ab99fd915c98e08861f72a7a1f5901c03a01187b206989454fbc95e4fb639b30e83a635360b3265a0b165cc71e65c62ff350850969fcd369224dd369f8dba2fc8dd269f62f3273a4bd7cfc4ba7cf62eb2c98eb9252c89a25262d3226a2fe25462af2dca2ad8ade4b227b629f43c91a98a6c2568a66293226898691c62372fc8e9688d5f1b383874a3c85c837209eaa0fa9f1988fe29227c60878218325861cb229ed617b1ee824227b4a8b7bb8a89820c7366435c77226a5a56abc96668659c730da16d511c2420ad4a8b2a285ca2d68d3e7d199c62df9446677d2066775a5f47e814212359c72a2a87a59e4ecf85ea86a8208ecd638c7be5ae4a8b2a286660d6824a1728b5a0d299c62038d3e7d198e1677c9a693c8b0e91449fb02289f9638d6a293c8b0e91489a65b2456f58a856e58446ff1bf98e15acca3a2515643092984d4abcde28bc4a8b7bb834a57b834a67185ca4aba7123248a8a5b8a83e59752af17292ae3d6a5622df834a57ac24a5a852af67799c62a2880e1728b6a0d2835a09295ea4ac92ae2d68d3e7d1a4063248396a0c96ba697a4f227082fe5ac8b061fa9aae86196416abce762dd8e0e0a98a6620285fe69fc5d281f8edd697c98e91559df1728e16671880e34f8abd660c70e66059c77bb834aa0885ca2cfa0d25a4569b88f8a3e5e346b30fc9b250e5df460e5438b0e283861ac4d3f09da089172e74e68f969a1728d3e9d39679172dde6172483f22782fa20f591f1fa895a20d569b9d39a0a1728b7e09256570a2872a8ad4d3f9d38d3e68f50170ad90168b44d3f595969a17289a68c68b3a9d39fb22a48d3d5a6c5ca595a2262a5a74e688567330d8d49595e74e0d3944534fcda22cb99ca39b8d3e0bf989e09086ce44fd13e8a7563b0e9859614354470929a0947fca92379a47d473c71e647513b2f38d49388d22e45d8e21172deee172501b730913a92d4eb32c383091fcc0be47345cb9d385ca1fc9fb20c0a85a59a969a18e91fd38acde239a8e291fcc5ca9d3a85a1fca7823ac96ba0bf824293b8de618e96413acc5caa16a78238b8b26406a8822d5a4f20bf8b0e09096be368a38a93fa4b62558de686488f658d921a) (ReplayFast.packedGroup 6 0x3fed9126528f523d38f42656995e910996111dcb1639da0bd04cc132153890aa3d847535acc5a242818635a90da3fe59bb0fe8c5620a8c0e7c3918d0b0c0aa0b0810d66bc3ee315809e7c559a3109a231666cfd645c8c9d558cc5640042cb01f82c9513c082921521b01588b6a164e2722d81ee558496b38996ae666896a6aa943a50da951389c96a9cf9aa925ace9e3d299a26a1921a25a8e266a5496b48699a26a189c65f2828e8278b2e3688f4a1de943a50d836a55e944e0669a5669e9bea45fa19e87c896a676521b27197ca0b696ae0d99a962d0a25e6689a8627197ca2cb8da23d2a42292d8de6864999e486a18e87c99d9668ce9e385877a668a86e6a559ab0b6a1ad668c3667bb96ad389e746389496b6849eee5ab8a923d283028639a866678de693a82429b88969389c77a3899a960d9835a5ab97ca615e3721908765389daaa676877a66a9aa629d8da287ca19e47ba79a389999e18f985632499a269559ab19b96ae0d2a2625f259a32a98f82446599b0d7957925ac3666a5425b0969bcd248c7ea25a8921664cd628ee4ad7a4ba69d2b2cf3a2a089662b59d96448912e45e92322e18aca8ac4ad72a08de22b58ac6488598b2a0997f3688de28d14a332d0a34d174ce7a174493b6fa8d6245e912286e8a3224e58272d48d429b1576337da3f5591e252832552b373a1f54eccb3a26288ed4ebccb6a70521f3dd8b9d3decaaa3de8ba1453cf7a8d851472d4a2d13d5e5223304e1b3d0870a86148133718e763d594810a6c29a66288120b697620d28e19204c81266fa25a591829a66293ae4ec834a5d8a9520d79529204c81266b914654a914e591829a66293ae4ec835a5d8a4460bf4813204997e453a746591514f0a6998a204997e0d9925666b51470a6998a204997e0d7836a591a74666b481320499ba0a6998a45397620d29145453c29a66282da19b96460d9a28666b514719b9645204c812386deee59148130a6998a27197620b6881238699aa368a1f2487914692d82420d999ae2d0835e54aa0d28d5999254f9999386c29a66289c68e19761204c29a6628f4e3cd8f4a66b99c26c099b90a6deee59198ee5d8829a0d399ad0a6e9c654a98ee5d89eee5918b7e8668b4283499ba6648a9220499be3dda562982a5762e7999a66a865a66889562ca824a1ef89c26098c92036914e3868299204e9c654a8b42834999286699ba63b976220499c29e1a8aa3da997e66aa56295d89c22cb8da266699a254f888e9209135204deee591a19a66e8a92a71952a2d0a0d26648b7e63b97620a08b6a378a792092999a7eca77665f99aa89589c22cb8da248a922e388a0ae2049155a71d8ee5d89eee0d196459e4cf323cb99ae86699b963bdeee591a26266ba79263b93ae4eca93f7d1819163bdeee591a26266ba7921d399c289899ae4eb93b263b8f32a5499bd63bc2da89899ae1cf874e670a9428cd99aa666997e39c98ee1b9a0da668a1c20bf8ae6090a1fa9169991836cb22257a93d452df2a1e79f61450cf522a24a2b1c88d6239c8efd170c7be25ca6a6450914a83685c228a8835003d26e505800e50b69c32ac8881a6fc93636069bb2d58eb223e69b73ce9865a16cc02a1669b30bc8e8e1d686bda6bc1e605468ef3168cde150a8ed294e14e84090222eb919d213ca5228e8a5e291a522115884e33069ab1148cc1783df567bf853e773438f0e39e0e0fe9c810e3c38e1019c81400d0020f15bbb0179bb9a69cc2235169a38089f621509f098a3cb2e368a28d56ad5aa3cc958da67da3a3d19a3da66e0ee33d9c8a1246997846846da64c28e0cc698f52192fe2719475a62d8ca2719721a61d59a53989c65675733536824a55046ff1bfa9865d486ee5cc69871ba86fa5cd610b8428161a60c1d20719bb1a5fc82a7a666af2dda6ad4b7c2da4b892de82d697b68987be68069778789a991bfc6f21bf697304d82da06a696f04a81c698e67db22f9e9998ec4e6304a63944ecbba44e63d79f6a3d59fccc1a9fc5bc76f181e672a58e763c973a1c598e59eac32a9ea696b1168cc9a59e12ea22a6163c54c67319a52221087e22a78cc9721ccc232f8dfe721449fa59a52e1279f29a59de467a084aa78a6963090a599a57c24a64a683b06f85a59e9c4ba12b9cd5388cde2388a25517bc5ee0bf646b39da8398fcdbe670a84b26ed50a310f8cc13a5de621e88ed136dc04e0bda7a516ec7be0a644731fa896a05ca3f10e8cbf232f8e9636d85da91a40130e8906e11c800200485b90e8e0f242883a14d4c2c6a5743cb01683ca4d49beda57c07a113820a9f8695b30484e6789695714a8d699cbc28e9cb6953833839585cd12286ea0ca2898eed0cdcb3a85c42370bc8336969826e08d830a04ea5dda53c51218665571faa555a52ca3e8b86947902a1c1a50cb5687060a329f8972855a0a29805ba36e8a8167c4481f39b86ce207693f358888e4798ef5a4ee0fa2c4a429a4dc0c60f569332aba391a4bc91e45e5c3f350908f)) (q (ReplayFast.packedGroup 6 0x3a6ce9a0d292fd3a6e1f22fa86862f8930a3a78e9aa2b8b42860530b87c86862f88bea0d2a24e4c28e9aa2b8b4283e624f85da18123ac7ae1ed8b5623a61f36c0a1830d9946183ec36651a60bf3a39c972db8b420b9a2f1693ce8238a5a13867a1f138acb7a0bca2f12a8cda22c98f462a08e2909acaa209a59f71eb904537fcdfe2de82a29de598b33d9bbd65fcaee725596b65586ee67a59476519a4a6bb59671bc99f5651e24e6938f4668d4d6b3358d6964ee146879593322f9d69640c4ee0b258ff3369de91d1cd5233a8d4a2ee8c3687b8d7d186e262186994a54683621d148c72d8888e45788c5605c06a058563329c9a129a9560f17e8e61582dc36511c1de6f2461b186994a58287462a494461d386e65838f2a658938a4e3997e833a5d6650560f9829962637994120cce1e20c54474e2938e58347477bb9629186e2721d19eee1cf874e1b9879619899c2186962e63f996a6598a8639ca2ee37b8b2648d9222462895697082da93c993a9eb9931186e2721d38662670865a1d19eee1cf86e63798a82651981658c9902608828639ca2ee4ab922e40490b25118619605e27265186e61d38662670998a7bb98168e19621605e2721d386626708a821d18de61b99946730922e39a92ae42c901266282861868286196a38660594470bf83fa51159472a08746379874e19899c265ba38665182fe090a4e9670d9c23ce8f4665b59c365a8f32659437b17e837a0ec47471d18299637cf2e65f51a30dc8c5a468537f4dd89664df589b6f983f2780560fa54995d582e19a6564e97621934e3a59356a4f4e976029eee1b9874e1cf8e9620e95fa626828647590b248ba3aa7c54e971d398d21b9980a0ee9eee20e8dee8bb922e42c861a0a18e9619896153a5d80a0ee8dee1b9883a8bb922e42c861a7bb828645da3ce540960e7c5998a8e196091afc2f23a0873e0ce86ba1af8e9695f58830d995f959dc72e8614a17637989d246c83a257891a448912e45e92329808a1a8618ef239c9881246c88e2578b2220ea5822468d622858a2696c98812b3d23244ba45d05cd8ce05c8a0b2cfa1c105cd8ce05ca1765c898ca85d8b7e20e8a8a3dda562670417363381729cc989e54383525c841736338a0a59d989e5438f764468a6a2cf8b9e85d950282f961656d95f64058de683e898a9c4960657e81722b34ecf39d8ecd75cc88221e87d242159c320e98ca09298a5533c7be75c45d336e85d1282ca0a1909611282d8ce860a17628299c21de8a0a20e94ce2a29721533d4ce282ca0a0d7934e4d5a9525434a0b871989d09ac26a28261f7022a2c986bcb429e1619720ea19a63298a6092a1938989721231d11623155037bb95026284ebf29d8da23af5503540989e58492060d7950d540d8a289897228c6a0fa86492060d19501864e31a83e8b7e20ea19a481824a84e60fb2df883a580a19a092961582fc3465c85d97223915ea394acf2b3a8b96a9ca3e3c55a872ce9c19630c86e26f4fab2cb98c139ec2864754bc339e8faa2f05a7b04aa9ad637c366584512b0d99615323d12a3878c8d636c05ea1658c70d396110aac03a01282aa9de58c329c89f162fc9a223d58b337da92a92b8f1953fdeda76d853e7ca483b20e94fe6c098b220e866282f989d62cc83a20494fd4b4d28a0d392d15cac62298c561b02287d953fcf2a53fa1a620e54ff53f989e631961a5ca8f42587a73e0d6972d5cad61a20e866e583561b62e94fe0d9989d3a5c5ea3a554ff198883b20e9aa620e94fe76555130f4a632382a0e153fc83a69ea742197961220e97294d6c33e0ce8a622c4a569405d5f60a295b520ecf2a982935a586980a9238b424468b9a2e78a6a255931a0a698a262d89c262fa562262883a585951262c828653f9016090834690e972562fcf2a98298b62d08b9a628931a2e7a48e602961262980da62f54fb0d194f920ecde658498ae0a180da20e58bf255a75a865569b1ef9c794d6c63a4d6989e3d4864262e98de584969a1d7834a5c8535b6308f2a18e989e4d6961692398da62f8e7683e9a854d6d8c218e989e4d7935a0d7834a544a9525c958c3630a18318e989d84ec3465445a1386082b5637d8c284e9699635c34a62758c368498cd586d61a8d998c1586d61a632865a6278f4a633561b196989e586969b6328f3e634561b630961a5a658c362ea19258698c28b198d6637989d864d8d6627866a63658d7630961a19d800669e58c319a98d662f98c23d2a191635c66a86b98d686461af3d3a193196989d82fe8d6633561b1969619765d8ca62e8f466335a7b63298ba3ce98d15cad8ba0d39721586c66a765866618f989e6328f4a82f87621dc9a7a5ca961969ecb4269ea88d82fcf4a7c5e2726335f0f2d08b9d765c66a6a9d89e62e98df3d498c9635d8c23d498d5631d8de3d38f366315a870d69725636da866368f526315a873cf8f4262f5a7b17fa551695c34a5845a133d298c9670c34a5c9572b0d2972966fc17e3fd905d) (ReplayFast.packedGroup 6 0x4a1937125acaa2461940651683124929fb225a524b693949a0c494422579bde8e24aa34618b564928b7a7b883125108de24c78aa25008e1a4e54aa31af94420c48a824c7a7ae45ea1ba2a88a428d79cc14c7cbea0c48e162f18b7a7b88dde2df91863e18b561af94325088da24de92875108be22f58d62362a0693becd621c28ef92a8d1862d58aa2492d43a1af94420c48a829eb918245d8b7a7b893369e6a18e4ed4aa32d591861af83122a08b7a5109ee22a893e2500a7ae39a917a4fb93712a8c31237894422a8942238693812a8c3122de9ee28638b7a385a7ce0a383664b28aa24a951872df83123859e4e453e2422988f928fe4eef3bba1fd1afc312385800e3ca8f521af93ba52591178fe8eef298a2411afc3123ce8f4600386be4f5a7424f646bf0c48f3a3d18f2a3bb86be5264eef3caa5193a6ca2e7b849eb0d992e10c4c31227a92fd37fd31e0369261289d28649249eb4618b4227a93fa51d914e46149eb00393d2461a7460d292c10c4ca26003831237f93ca27a8e9a4ac49eb289831237f92660d789e937fc9ea0c49476893926e3a6835e4b049eb51d89ea4614313289947600394423bb91164618aaa37fa24e72592068e48e66255829a4e3831250551872899461445d1164f29fb250951172aaa22650b4eef2899476003948e3bba24e4f24eef7789475289d4765048a263bb9de25234eef00393da3bb93ba1d38f6697ca9293bbe0fa2b5c3664a64a278d8947680b941250b94422898f323ca8ee62de8ad61af94852b5dee25574a274e3895e2c88d623bb8e6a286a18624e86e61cba5ae05a891e2b5917a445a7ae2ac8a8637fa2c24a54a1b2578b222868a262e1918683254134bf834e50451e70d392a93bbcb2222391e685c8eee45e8a1a2e163670da926d8d8c00e4f4620f2ac887d87cdee249d602f0039fb24f45de337da5f287f555f5578f423d39499557d4023cc94054ffce8e2dd87b627382e6925502f0d693fd3a6c04600e81ae9cb400f3a6800e51d426b3689449003deee003902e0038b3609a534b5058c924cb53375168da2526532b5148da2521491b0d892f5177d49a4ed946e50e945a379895e368955d0f6d46a50ca0da526400f0038b4287092fd003d2fe09a9eee196826a003a20e298874e0f6a5f23c843db3a68bc62f58cbe09a800e793891a1d3a20e1a1804a2faa1c6177877a1eb802a00e8f2a0f6810e96a89ba23aa0e64caa02e7ef868a7fe532b065a1e10f6c26a0039e4e246874e1a1804a2faa1c61778be201184960f6491b2f88bc6a508d450f6c26a778a7220f6400f89c800d1a3e9b661e400f09a8e9a1a182da2de89ce011803a3dfa6de2d5800e96987a606b8bc62f88d461a1804a2faa1c6177804616684960f6e7061a3400f2f18be227386860b68b7a9b78b56351826a871932a3a68bd600e83da246a7ce0118796125800e0bfa72217d90d63a59335003ce9a2f18bd632f87ae00a803a0439be226da5aa00391914cac65a09a491b09a8686510804600e8a42883a09e81c816a06b865a1b9a2720b6a4f22f88046125a1c600a8bc6351a7220ec84b63a5988a4d2891a4d9426b4fe8e9a09a932a8d892fe4fea1f20d781be4c292c187cce9a09a932a87c63630d4a1f349ba702518532b4fe932a87c930a8c261f30d9a3654cad32a2a093fa3d4826a3a694422a29cca2eca1f29eb942d87ce1f2280a36187cd17a86ea5a245fa19e3d48b1e9db836687c4bb31998bb18f3e6029a794218d9c36a490530b011803a0a39309684da129db61f34a092ca79392cd779ca9a9794eb73688eb5684d21293659f72ada6ad09ad3fa3a69de6684826a51999f68d9426b68487ae41193fa779826a51894423a6a1d22a0a1f29eb83660d692a6a50928187cd17a86ea5a20d992ce0d69e4e4a061d351d8f525185a13514941677993fa09a932a9ee94426848f522c789662e1917a86ea5a28749e4e52361d34fea1f2684dde6518532b3a6947509adde63a693fa510826a5059476518948651489663d4a69e3689a1245f426b3a694421eb941651d946252189663d48b264ca917e867a1d2366826a8f1c3664b051ff0a191fd779d3fa8f39de62d0a8ae39982da3a69442505947652386f6378a4f250ba3c64e35de78f38b7e4fe8e9a4bf94765238f3e092942e0d292c2779835249b63cf8f38f5a88e8a3e97ca0e18f3d3fa3a6a262a6363bb49083524a063670d992c58d8c3664aa634f0d992c98d1c3664b352874c792858c2c35a0da9245280ca9a90649ff280860227f4eb73ada19e8c262f30d893e94c7c0d2033931d63be1c663b422b29b82298b4e43e8accb1293c5ccb1eb87b62d5a6ed3a6ce9a19893f9506c76681c42bf0af9de1504deee4b044b79b384b5445c7ae5049cca50649eb86693f9230cb3227087be29ca48244591362308ea227a625b0d49265893caaa2de89ce2d082da446a1763d8a6dd87cc35a4bf61830da95853a6ce9a19b92c183ec28e9c9530b06ba09d))) (q (q (ReplayFast.packedGroup 6 0x34856776cf84026de54430fd944156ec4125ca555f0fd8916510553f00b8d85526cbfa34850db24da92541ec62298b4d67337945a314907a4368d65525cfe6a6b546f516946b6d29075516c51e850505b1478cde11b90763f99059512d1023fa8165510cc56a25543b02099c5509cc060fb94233158c9d504c0e600281511acc52a1ac540b3189409503d03ea3c53a73958f914e4d3a64e49a4a68b529320a92910e4d03e0e4540b27489ce308a4a1501ccea35f540308485ad4fbc09607580e54facb064f9cae20c249833c28f811adc7c61ad89814f6cfb20554d6b0738d694f5c90a4f2e07a4f1d05e3fd81854f0c4a275753bf4ef93c273f84be74953c313a84c27ca53bf74e9f3a12e9f952a8cc52016840620b8aa14eecbba2ef8d7925fc97e69449cb272a5c94e9ce164e953b700e804606953a765193923ce8f2e68c53a329ca2894e7dafa4e5cf366bd4e272098e254e4d9463d08f3e3cd9ae94e1c7628e8876d4e0cd7a84f9c494dfd3767d0537b33785426c9a13611b53771aaa6c94dcc05607b80e535ac09e35a536f1088a0d35ac55a04a8d69429dd627a184e68054e0738190a515fd58a15f99494d6c2f29275337922a4414c7cda254f4daf4fe938e15f926d01cc07236b4f9b2988f994c4c54ea3e530b1bf98e54a9c06698e529b019a96d4a4c05e7364e333cb8e3138acb2e38a4a5701d8a55247c0566da4203080891d37fc3e237f52871d39359494ce0ea5950fb30390f9492c4caa2652232ce99dd08acb2208a4043011804136ac4f636a51ef33aa1e5479c0ca6ee518701fa89145dc42e99a4b4b1ed8b49411e4360034faf9bc800d04fcafe04f48a705188a5342c1463424d7735d800d374cb523744f87340a855399ca7688f4e332cc95b938aca768aa4bb3273a6dd2e9cb2a8f04043010a3c92d2e4060034b3709d8fad248e2522484ad731b8acb10ca5112a8e5ba0e44a9b2d58b4e85b4a57307a4920e64a0f02ba2dd280cc126fb415b056a542a56415b01988ba073815925ac386007804604e888524ecc127a442cf1a3987103fcab603f82cd247c1fe0799d31224dcea74f855a72a487f77e9e561569d8d172dbee2e9a8950f6c09e054817e0c4cfee3f642bf1cf819a96b426b09a9469003c5ca00382be8d883020c4800e0f69eee21f9442224a6b236891e5224e6b22a08f4622494224aaa7ae46091765e9863a4e948939d6a38a257834e4a943db0f69461177c24a50945cb4fe889221f800e0c485ca2719469172c87e8d8800e0c49c963a385de17283522719275224c312385887e9ca800e2a2835a9aa487f9c4a3611afe6aa4fa461728fa0e10f6cb36003d2fe00383da185a2624f246170f692fe2de83121af9ee251a8616871a22a4ea8a42379a41a51282fe090a4ee3ca8f2e946946d185c6be0f692fe2de9ee251a83127bb92b22a48e164faa91221f93aa3798286224891e512a4da47a90aa86ea1b651b875a93885b618586fa4e1491f2de9ee251a87ae2d38a0e38a8d9a3a3a79a89b946d224d3aa3798e16a44946a090a4ee09d944921fe18e4bf46bf4bf82f28a145df3d28f3e52643db4bf83da7bb800e4f4873e96b85de011803a06b45df21f873e96b816a224893a295a18e1af87ae1ed8be20118bc6196891e8fe87a6166848e35285de97788f9247c73e24e8a562df8969177c3122a08b7e510940e177a3ce378917a460891e45d8d6238c9312324937525ac3123858be22f58f7e35fa47524ecb7a7b8489388a8a42906487f0c4889224e873e96ba22a290887e3858bd62f1865a32f487f1eb87b221c820e21f493b25a8d9a1eb9de6224893a25a83122de83625618da287c493b25a88920c48b7a24e92aa3689ee24b2496b28088922de83125109ee225a92ca4aa9fb24a9895e9d7496b2248b7a7b8a1c61af8312510896a4e994563798b26552895e4a4496b224831287186be5108b1e2a0a75a27ca0ae47b917e5e9a7ae7ec93a1224c6be0c4800e510896a22493d62c98a024f182da871939e379954a908895e090a3564f048932a688924f14a9b9d093da3788b1ea58a42125ac00e4a686be0c4944224e93c636893d69d093da3788362494a1c6732939e4db96764f0493b36687ae77943db4bf800e0f693ba2b5800e4bf83da1af83122a094421eb828e0b690468dca09e4f186e605a8b1e24e93be6fa8aca46093da45d9e4e90a93d6a13939d24ed2fe0c48e162ec93090f6c6be0c4944246183da25a94063788aa25008b269068a9a4f7893a4dc4aa32d29a4d25ac3da9068a9a29091862d387ae411a346a2b8e662de9ee21af83122a09442378a34e2c9896a4dfa35e488496b24e8e1a7ec94090f6d1861af83122df8e165108be22fa8bd62f18aa26938e2a3e18e6625a924a4a193921c29fb20f652870c48de22fa8e162f19a4e37794424a1938238692937ec94214a1c6be0c48da24a183669d99291492c31225a8aa22fa8e162f19a4e3778b7e4618f861af93e65008da2) (ReplayFast.packedGroup 6 0x38ca32a4c764af68f8d1a682641b67f87be68263977a19d6212c9f5d475d22e42c91d565ec7221cb99798b9c59a95f4e1b1c88e19844e11290697ed712e0227129dd969fcb52263a2e669fa395928c00e0669045927ca761de9af24e48da23ef50b73d29ae1323d3f6323a45d420d08242d64971fa957d924c70a1bd9735232cd9a23264233799a113efcfbe9e656473d697f93becefa3589645684cb2e684637f316a9550f2c3ea0f2480712f8805364cc72364636f2fea61d4e9c7a24e9415b04a81598a5c21296158df2cba37d3e6ca766374a4f2938f9981ae36e92c5ee30fea8b1185cf5a1855cff0169ee13a4c8be81a45db3a485d937ccdf273f50fb01790f9492c0baa084af33019249010c02e010413f2bc813d6e9c2128a54c672ee8c656e8dba66e842370e28235684cf4a6844ebf2cb8ebd170ca6e170596b2dca7a9162c52616257775dd99698dfcf4a9db59af30199ad2f0cbc23b4438f032838d451cb724515f6b43887916f4d4ca271949d0bec2fa227a235660c1ca6f4510f6569a9a6ae910e69a4acf3588ace3be45d7175a37d288ca229084ef31ec87b67da4a232888ef11dac76a6609fdd3bdcf4e5674e1b3588ace3bd4a1b3588a1a38664836a28f4e6a7647712d883991bc29a65283ba619584f64a99960ee984d911c94600364378518d4990ac7be7fd64232d8a46d906c70a1c39741901c8be7bd63f766d986e0ee995563edffa79e83ee7be577b2908a6239857771c286f663e42eb5dd87be5de40f7086a0aa03da5d28ec82e987acb5287a63cf262a3958f2ca66854a9358f0cc22668636f9928f4e3cd9ae55edc7be5ed63631368eb98d7d5127c26357123801e0ec63533c78e8aa31634f6c89fa18d1e0e234ca265880ddb68809f296eedbba76d632f8fe875a2988cfd8c4c3ba73b62c349983664904bdf2f48bdd882e20a90f62ab92281b18a2c21623c626f2ac8e612f7cbde35f625320b9001845e1165f862433d396dd845cf4e5fd60fb2baa9491ccc3e679e41032ad81021cc59436b69ab23589941821cdf67fcdc069a85f9f93289b51aecb0a2c386b97e2c95241fcae62c28ed5248c2d639c8726821417728a8d6205d8921159d07e1595f6b254800d7ccdad63d39a21796c3565615e53040a0f9487cb3e4875d7b75e9e5279f84ea7355e5313884e67565d7b75e9eb2137a00943adf467fca77643a5e3ba2291f9759c24a5c159931cd817a6645ce32f98bca352583f8cb9be560bdc6e7a38406804539b01e821d4ccce964cc4f1360f8f3260b4e132bb86c1131ce123c484c61329d653c4d39a7e74e137a29e5a1349ce1364cf123648e11788e62e9038219400c09a315a5912ffcbfe387900174bca3a28f8c85746df5e14d9dad6d8cae62bb81496d6df8a74b84ba7cc5b577d183b16c8db227d884d27485b2312984a275a44bf1ec87b6250800d127c49e6c884be12884d678e44bf79484be7885b23127a52e1389f696c6cd063b653a32ca93a16c5d1b6a228ed904cccde04c53cf6c593ce13184d27395b1775a9e8e1329fa14f0e24284597421c897ed4efd3be6d89b1a12e9b554efd3be6d684d26c553bf12984a26c844ab4ef84aa74684a64f05d1b12a9f5a1349d1912ac4d613684aa741624f1499ec9890e1165e0623f121a8be050833170bccea70b4ba72238ba56a9e1726024617185a2395bedaa6a0542ef03496f906bc0a606c81ae0bba36e72e4f573088f55889c24a61c61ff619836257b613784d987587ccdf63c6618761c868e001a8cd85cc5921e88796166865e57b94f60d183625c198664468a4281c615b2c28f0e25445db17689d5850cb962e78aaa3e061373cb987183ecab68d460872508946357816a8218efd65cc702a1f57572628b3a2e754db2cb8e6a3cd8de2368a31293654b352c94da5d583620d1979d5d5d4b20d794d94c2e4c2122415b13981591bfc6fe4c297561c4872a5dc575765c9755553cb5a8234d1334494838c19481536d4b253683660d294e1536d54e0d394d94d6c75a4d660cb0298936083a03981acc0e01a87c580ec13a06b5f3b30e84fa0b288de7ce602f4f68fc97cec4fa469a0fe10f88817b8cc061019bed795c09a0fa80e5779ccde150846d778cbba995537b04b83ea12c937974fcb762dc8d8173fcdb22754fc70158fc52a7ca9e1f8536b73f99491b7c386a0fa68504dcc6233a8d7a3c48f0e80e8c2a74f832e1b79fba04d8b160eb936a7505d3f30a88422998cba2a787e24969fba0ca83ad74ecb468b95d3318082fd428cc2e42846df02d86dd32fcc2e10f8cbd21dcab221d5cff6448f4e6575cdb1069ed138be4ba38b8a6e29e96cd1a5dfde7ed86967d85a4f6939c0d008c0220455cab13f9c9794c8839400c09e31585264005a4f6939efd712e44e7c25beb14f854e7c15bbb7b6855a7e6567359c8d516dadc360fe9f91693c4067805a4b1908299677da4268f8f2e68e53973cf9395671e15a16359473f981f205958e733588be)) (q (ReplayFast.packedGroup 6 0xa05984e7c252af22d88ba7fd89f68074ac30ba967e571859a0b997e22b0a12e55a9eee0c28ae62d3a3e28eb9ff64ab834a6819a1e1ef99f92b0d5c61668f865f887723a39eee16687721658ac290fa6325724583562858268a4f877f7968a3e1a12e844a08268d4f8763aa53a3e1976268d568b5d0979e84486fa84b975d59fd67e7bb94b159fd67e945565b596a7fe1cb974159fd7e26a2867a93a564398b95cb91b9f09571db926e6a3ea7b1553f6fe93c317982fd471de0a7c249cb54fa379258d92a64887be64f492777681c675a471312685b10bac2ea0b6a2860ba82da1c4896283381be003945e9759d6a0bfa41e6b19ae27d1825617f85f6013a0267a3812686f8da24a98a426b7a01e82195691c4c2ea4f082da0c595c69e7819a0ce8a5e0a891c625187122659dda2988a5e06f89026e49b9a856968a3c59f0a249809e2c589ca2d6a3ae7b19ff61269d6a01a812a0c4c1520c481811c4c7667f797761c4997a64355c74f09a2a6a2958a15f9fa216b85aa12695c620389767fc55c70f884521138436107a01271b9e8e7c28c067a4a5b650955b339d8b5a65a5573563835e5b3496326da0066a2958a2589ab555adab66b98d828088d6265253c319893c11c4d9ea66d871265555430fa9f094f0da8aa109add0bbc2ee57180d656c42ef03382ed4abd69e638968d461da960929aed3e1da060929a2d3b3caea9ad4a9759098711dac24a55c42eb4619eee2a58f8685d91867bb8a963e18ece0ba876a0d295691dad5ca0d1876a68095551dac24a2a295410bad3c21da8b3e88ea60a2e68a6a1e69ff65ee82ea4ab97c65ed97d90bac2ea5df52af1bd8e724ab863e33353c32cfa60a2e6879a9604ecf4619eee2a58f863b393c20d291867bb8a963e18ece691984a2a29a0d4f0cf864f08ecd572d66a092967d4f0d3c255ac3525318a8a96854c7531824a52d53c369196693b3d3c22cf8e763b6a88e30c9b926e686169828b9a47c879a3b39ff68049792333835e53985965e0a1694f0cb3e9828b9a1e695c93e1d7e25b2834a68a4ac32a28ac12a5d1864f0a17646193c23e19eee5c7a36a4468a968eb9ff655aa5761968d82332a0228049942a5d824a1ef9a6955ad6960d1a36a4468a968eb865a332811e804a8e2a5d824a55a56978da911a2a5a3ae7fd865a332a012a5d824a5b087be5a5571f5c7921d8bdc4b275a57bb5f297de1ef97b95c7d11a8da865a219a5694f0cf865c793c27f7864e1dd62274db9f095c7d7e26b7824a6a24f87461971e3e15c4b144851a1479c495e0ccf69569c8a125571f2cfa2a6001a36a8668ece804865a8d7a976333824a61c83f61e59fa13e1d1867bb8f86204a4a63668b5a9fd80068a9a4ea5a79a8e64a99965e09f6233d92f35e584953e1e4a62d6a7f630c8d9a8a98e760019b926e695d24bd92f25d797425c7a3463e19f625e088125f957830a186e65e98de647a879642aa94e7e8571f5d097825c791b68bd616b17e84fd461deee46159332aea085536e04a7fd806a22f946e8075187536993285a91865f8616b64c94da4619a8a09286626b75ec7354a4ba80751878da911a8668a3e461a51a8079ec69a8a16a1968c3a889616b7b1865a9385ff326fa0056f4cdf6a369ff164cd4da6f4a16a64c97e1572dff657295ce1ef95c564ce566982a3ae7fd97c296e993280765bb95d911a28f8b42a02a566354900a7b1a6a28048c3a0c28cce2c485963c5a0c213f6593368a61985ae16a6f48a8a0d2a5a25b2616b6f4a59268a5bd353694b26129bd22d0a80aa61835e5755bd30d283526f49b02531584b52ca60a612a36a8eba581612d84a691e60a2d0a36a8eba80a7fd824aa5e584b59a834655054db691984a85aa60a964a5ba4468aaa5fe97d65fc94da5fd65bb2a2834a968e566982911a8eb8aaa7fd96965a987be5b06593959a60a8eb9a027fd8a8a5e45a27807925a7fd5a03959a60a446a3ae2aa9ff66809a0e1ef9a25960d7927fd652f2cca4fd948c4267c2596794ba5226599a4195accce804652f5e8a4925fe65231c38726672616b6129a469828b428b88aaa948a52e5e897fa5fd97f25e1a16a5f5652f0929a3a0d296d9889e0120478cce60ba225938e976804584b691984a461e4e27e8865a9598b42446a19a2e788668048ccea5d824a61c840a10083f671b9e8e4619f09938e56643a859a1678d52938a01d612da46946a01e94b9fa2982865a8daa19a8eb9ec6047a01271b8ccea5da8e2102824a612652f354865a9f2a1728daa19a7b1811e60b65235a897c20d19575946e60a196a36a938e19a8eb8cca7fda01264ca975691da46938a516354859a9e887a5938da46807a4ba938a51593ac24a6b764bb92e9ae1938e02a9c3546f354849a1ab8c3a7d89d4204b946e80864cb0d297e192ee4ba62e5a471db93c27f757ab3469aa13adcde239a8eb55e6da462a297a95e4d79a5e464bb3469a8992cc3f2787618b862a3a98cac72e8ea531f5b78d1a5a84e33) (ReplayFast.packedGroup 6 0x8ff53c704a944202793c5513c20e045537b7d8812e51651e37a38c1e01a91e12b4cad275a806a16081827e880ea2df937a1ab9f626c8944e80189be06f946e4abd2ae0bf544f04b806a07e911609c8fda804a1021fb945a808537b75a806a7e880ea2df9e8e4f3937a4128fe63ff9dda4459d02801511707e9116059537b0e68af20f883e68049f0a308a2312b4cad28019d6a80788be30381827e884da01a858203a8b7e26f81be08381667768fe23faa0f23ed98e6808937a1fba0127829f0a283c41628347ef31887ed4dedd6a7e8a01e13691e27a34ad375aa01e22f8c0e0609fa2136806a16081fa1f381668088fe243d8e92208a01231898a614387ef112a325160c7ee7fd858271b81827e887ee7fda10e7a383fe4f39d6a01581ea6e49b9a807850e24e904a3f98152049812e7d8a3ae2d391311fbdd6a0609fa271b87ee2b4a01e801805607a80ea2df89ae240937a1ab9f626c8812e0548fda8408fee516a02224d9dda025851a061537b1ee9d6a71b80567e881ea7a393ce0ff8c1e6fb904a3f98fd23ff8152776800a04b80e67d8a8e233d9112804a712a694ad3801805607a80ea2df84da30388be0598fe23f68fea43d8fee3ed98da639a01280889ae2408936776809604a8186149852e7c291767f747ef2b481821fb51ab00293712b4c18271b80ea2df8ad27fc508b10281ea4229f6233d882a300a0f646a91b240f8fd22bca8b67a39dda13d9bbd2b4dfa275a81ea2b495753accae63ac497f182811d09cc82209c47cf059a11e98741830609d6a03a8b7e496a00675291161f3897e80795761f0820a0bf92be01e9e8e9219ff63079e9a208a0121158c22876884e253525b08589bd1f3c18275a82fe1f3a0126249ff609da3d91f3c0ea22e897e55d820a776812a115906a7fd806a3039cf282781563f890f65f087ce0d6832290687967f7427322d8c027a642472fe88bea5f418371b9d6a03a8b7e0608246804827280189be08481be0bf9dda025925aa1c9ff5496d2be71b882a49652bf0bfa7ca4abc6029af525b71b9d6a6e49b9a7a389629968f8712684b23549f623abe3ea2d6a41e2c4a99909cdd6a06082468049c6e4de88b64ab82727fd47c304b812a3e19f61091dc6e01580ea2df8c2296299a27d89f0a04b809a091a00626f89ae08481be2409dda14f81863fc8fb269e849a12c9de24289e8d091cc229629f6271b80ea07b824625c88b65599ff68439e8e25884b26118596628424771b81ee30899a27c2809a9629f6204b837601581563f88fda43d8fce0919ff6160d25a09cc272921424771b87aa20987c23ab87c603980e20918c162589df2180a025060dc6e75a80ea2dfa01e4af81be160a00626b821224082fe776944e06088be7fd82768eb4183804812a71b809601580ea0558fe23f690f63f38fee63681827fd834e843982e247544f03a9c6e4af82127768b7e26b890251388be87d9ff5513c12a71b809606f805603a81563f88fda3f38fee06181820d683220d39fde24783e233287960f89b926e6966a2ae8656a05a322661458380788ba160a0124dec82e694458303a9d4a255a01e160937a12684e61309e8e7d890a2a2fa0ee91f537b22e80ea4af81be01581663f8a0f243d90fa7fda10e30a9e8e6688c125509e25160e01e22e86861609a5220998a67fd84e68439e8d160e01e22e80ea4af81be015849a160816613b8fe27a3a0f243d8c1278990fa0fa9ff67c28c2a66852bf2df89be80181ee22e9575445c8ba22da01e5139ff5437c1c67764fbf22e88be8018c5f2159ff52b0e0224de9f09258dc6e7a3982e0fa8c226689f09160df62807849a04b850aa46a10e41d9ff63f988be60543bf808a0ca77642eb7d884c275a40eb0ba925603a43130629b6103ac0ea0baa18e0ba95c612680ea0c5858206fa0ce445a5e275a956a2b98b4e240819a87ea3ae776a8467fd812a7c289622b0806a0ef8311160cfbe317866a1604fbf44592be15f8c5e1609eee57183a67a39fa2126844e114841e71ba0127c29cfe3158c0640e83ca853918e1be8792437a1ba1be830255c8e2e3ef8d9a88794da7309ae1536e49e6b352bf3179a29160c5ae1609fa1317d5c6871873e95f8592590a5ad028cc5e02883c54abc8ba22d9a253e1de627764ac366592be663467f82b93a103ad67e2b097e203a9fa25729a8a092968a1949add03acac259f95ca5f882ea3e1877203a82ea3a39fa25729a8a092968a06f95c60b9830a90782fe19f8b4e7129ade7d8a43e7e89d6a53692ae143a006402962724da0c119fd90e653834a19f962503ac2ea7e895ca5a282e67769fa20c282260868ae62d3810603aa3da26ba8467fd9f0a14989615a2e86268a55cb7e882ea5719d6a06f82e60bf87a60c2a41e1d0873a2d3956a1969e227c2984e4ab94da8019e8e14389960f9925a617a42a6104ac359f82ea5719d6a0b99b926e6859a1658ac2084830a0bfa0062d392ae68197be0d28a8a5a79a8e2ae8656))))) (q (q (q (ReplayFast.packedGroup 6 0x303a7d9056e67203941531889fdd03ac62e299400b0029ff6056847650e8b3603a413f14685127769f0a1059ed103ac00a7fd847641aa012060815a50e8b4e0208c361eb880e75a9b926e69e8e03a849a4f384b247c9f628088cf67988d56776813e7c2855a66b413f0e180ae474a0b63a091f903ac00a7fd847641aa0123019d6a0198182215a006056943a2d3808230d87ae20380ea6e686367e881fa1008af278b904a413a0223f9917233a8ffe05494263279dda049812e7c28c4e029813e7d88382361a0b688d46373019d6a01987c218d8fe283c9bee0fb9f0a0e080ae88b4637054897a05844770029ff61f29d6a71b80560029ff605681822039e8e11d9fa24f381ea0ff86367a38ade75a493b0158fe63f491aa05448470159a7a9b693ed11dde8e75a9c6e0158c361eb880e24e847607ba0062118852301a01124ede8e12ca58a7d8485f666a8b511ddd6a1f09e8e01581523f88fda83c8fce8409cfe8048476776947a7959f0911de58a7d89e8e75aa8b670e83e20faa0227c291de31891f20e0972a62c9381056c00a7fd87ae060880e75aa01e11d885e215808241a8fbe801a0122fe815a0df8c468128a9a3499fa207e957603b8939349cc4664082ca7d8849a09d8c9704b8cda77c8d22018a121056e012807a00675a9e8e1398c967c2815a14398a5056db926e6815a776820a108a15e98ba7e20a4a151325c3ee509a5b6a56415b13980662fe81ce05687ce0fba226808447775a81820029ff611da01d293c49a10d83b124ec276349492713b813a44c447711d87cb2cda04911ddc6e015880e7a384e611d9fa207a83fe24e86374128fe63f4941111dde8e1399c6e015880e03a8b7e11da006214a01260b9cfe4128fe669e9dda8a59e2e80844777a384e63049c6e0159b926e681ee22e87ce059a0223f8a0f26fb83e260b83ea30a91de3189f0a2938e3e210400b0609d6a00286362499fa2160a01e11d8182002880e18d892675a9fa2160a01e3ab886e8048c02255806a1ea80ea2df86ae7d8837604b8ce62c88f86776820e961a0221478cde314945a359906e01490f64658c961f28dea36795493e1c12e01a8ffe3f88fda3e9a102510945a7c28a0e8084eaf7e89d6a8018476294c8b607e806a29481662ea8c023f6a012840a9064459f61160c80e3ef8c0e3a484da3e190fe2948ce607291c2801812e77685827d8492718d800a249a01e376cc3a13e82c9249c63600281822039d6a3ef8926801886e21aa0123ab849a0b28c42376a0266a089e646cc5f677c4eaf3a490fe4708c0e03a8b7e339a36e04aa0228a59dd9249ceae12684c20b2a6627d88bbe8049bbe776812a2494eaf3a490fe4708c0e339a61e04b812a8089f627768ce313ba69918dc00a75a806a060880e03a8b7e7a38c1e18d9fa24f38a52801886e8048af2100904a4138fe645c8ffe83d9dda808820e9614a5301a81fa22da49a059463775a81820028ce28079e8e6e49b9a18d84b23ab9f61249c1ce09c463775a81820028ce280787c27a38c1e01a880e03a8b7e6e49b9a33988b6801886e21aa0123ab9f62294a02218d9dda249946a70e46376e49b9a02986360f883ee7c2a15e0f3862a85446373379b926e6839a40ea14e840a8ee11b9f0a1528422857a62e7f786368544a538a5936e7769f0a0fb8a5240e83993abc4f23ab8fb9339c06a84287c5338de8e01a880e3ef8e9213990fe44091c23fa8166058812e04a9f6277685822b4c1f6801458321ba0ca804a36e808400b060880e75a9c6e1609fa207a8ad23e1a01e00284771aba34d002dd6a060880e1609fa271b81ea3e1a01e2b4806a46c8476804840a3008ce23f88ffe0549dda002812e0399f623f584f69a6917283da021338c40a0148fce83d80e64fba0220269dda1199f0911ddd6a06085827e8880e71b8ad246c895607a8f868078c3a0df806a03a9b926e39b966e686ae51b9f622d6812e0548fe23f690f684091165168baa3388ce680887c61f28c622c88a6e9a7917a45f915e82b82d20c3824227c8d9a3b58b0a8c18476265926d46cc80e71b81ea3e1a01e01a87ba801887a22d81663f88fda43da1021f18baa44586ae7d8511704b9dea11b9f0a1468c6e106a15e7764f8701a84da22f944a3a44ad375a9fa207a806a7a393ce0ff839a996904a0029b49160c5824af858271b9d6a01a8182203a01e30388be3a490fe44091b23fa8a5612684c27d89b0e7c28ad280483fa5084ad330b843e6d54ac302182fd295c1e6059458371b9d6a01a81822039b926e69e8e307858280787c2295a0063e188471f088468049cfe5259049211c7c203a8b7e6e49b9a308a58a7d88ac20548fe283c9e920f883ea7c29c7231b8a4e38f88452b0c1be07089b6776893651e8ac1295c1ee22d9e99160de8e71b806a22f8e921398a56440982e0fa8fea7c29a7a51e9dd9060dd6a0609fa21608ad27fda10e8f6808241a9e8e4f3a76280480662bc904a3f98ffe4459dda801820e) (ReplayFast.packedGroup 6 0x8019fa280885da77681e20ef9e067c245db160a0067e8a02200288aa1769f0a0f9852a75a806607e99c605945db10c80a1160c2a60289fa200288aa2379ff675a806a160807e30e85da1269b2299883b280484167c28846808a69a776812a0728916510484702885820a98c3a01f85da12683b21059f0a0f8800a75a88de7fd806a7e888aa2119dda04a81ca259e07a245c91605548470a985da1269fa26629b21176c2a616080a201f800a75a88de7fd806a7e888aa176a022133a01230088467d8812e0588ce63f8880e3e98a0e7c29442776820e24da3fe6a189b9211c0a216085da80884ce80482a630e807e0029d6a2379ff601a9fa213da0ca0ec9dda1058ffe5579f09176c2a61608c3a028807e0029d6a2379ff601a9fa222a85da7d887ef13d87cf11083b1176c12e41645830a9800a4f39d6a2379ff601a9fa222a91e2651904910cc432a4842a70289fa200288aa80782a60df807e1fba0122fe85828019d6a23c84da07e87ae1f3a0222839f0a0fd8c5678285da7769f620299f420bda4f11f3cbfa8db87ce4708002161cfe6057458380787ee8048bfa7e882a6028800a22a9d6a13685828088a0e7c283f631585da7d8a0ca77681ca7824583807800a02882a61fb9d6a1609fa2136a01222a8cd6314a36e46e91c23eda14e840916e3f990961619f0a0fd852a510a8ee8df858e0f19dda7d8890206f809280e458701f800a22a80ae10585860459dda06f812a05745830289fa21608c5d1fbc2a6028800a11287ee31884ce23c9c0a6cc85f654a47ef0a980a21128c2e01f800a6e49b9a80887ee23c9c0a2188cc23328c6673c95291fbe01e7e89d6a02882a6998849a112807e00288aa21b8586776812a072815e3fa8fb63024587029944d133c86e1fb42a78079fa200288aa7a384ce0a9a00616186b3804863775a81fa01992262bc45db33685129379061161e01e7e882a68019e8e1338c12028800a22a9d6a14388f207e806670281661f38b463faa02223d8fb62278d22336a4ce7d842a78079fa27a384ce00288aa75a850e01982a67c283be80484022bc9e324128cd63368fe68089f62058812693342a70199fa21338c12028800a22a83e6280903a412904e8408fe63ed98fe0a943bf2b580a10a9cffe98783be7d840a37e8800a22a9c6e18d82a6161849a176a0060819d6a6c88cf6028a012102882e0f09bbe77643c3015812a80ba8b5028dc6e0029fa218d82a6161849a176a00675a80566c8820622a9b8e6e58c8a2119f0a02683f21aca02247ba69a776822204a85260558fe23f68fa63f38fee02883c24dc80de06191fe259959a8f495891acc00a75a805608188aa1ac90563ec8156049a129211ccf630e841a8d545db126800a22a88de7fd9d6a6c8805e07a8cf6176a0229a69dda025812a0558fe23f690f63fb98da8048cc63189f0a14981862408d7d176ccf60029d6a07a88de7fd805e23888aa422a01287985da7c2809a0fc86b2415905e3ec8fd205580e6049880ea018e823b584463938cc9176ccf68798c6e106a0baa27a2cea0145870a9863671b9fa200288aa161a0060819d6a01581663f88fda3f3a1021768b36804840a20b9372211809a7769f0a1049ed12cdc00a18d82a67e89c6e1619d6a01588aa80182060598fe23e98fda84085da2cd9f624458bae3319f0a02683f214483c5331cc6233a9cda106a1da327e0a635f4b370a9800a18d9fa271b858675a805622aa00608181663f6a1021768fee13da69a36a9dda0888c9e3a7809604a9f0a05c83f2149950a211896606145db75a9fa2808937a8089fa271ba00608184f66629dda088894a2429505161c00a22a88de7fd9d6a01781ea0598fe23f68fe63e990f63f3a10242498da80485da7c2809a0fc86b280885867d891161448bae0f145db75a88de7fd837e22a8c6e106a1d682e880e26187c60038baa30591168099f6233d8dc90a9c63671b9fa200288aa8079d6a01584da07a81663f88fda3fa8fe60148fa643d8fce8408fb64248cc67d88b3680188f277f8d260a9a0122fe840a87342a775a84da015800a22a81ea0598fea3ed8fda3f88fa63f3a1023319f6277f9b926e682a67c2809a0fca8960399dda2039f420c091a50a9c37e31187ae3408c622fc808e1069b3aa2782a638184968f29c9239285d9349e01e8088c0b9878c0a17ea025331c4da3369116526a0112cdc8aa1368b3680881ea6e49b9a161a01210298da77f858e7fd88ce2368cc67c2a8961489dda4df9fdd331ccc6776852e56e9fdd331cc7a34089367d0a44e84b8d89161cfee07a80563189626776809604a8c9e7c283f214980de161834a05f4c9f3188c2e825841a8298cc12cde61e1aca36e3038c0a7c2a0127fda02631b841a02388523318dce9184adfa3898da8a7a0f518ddc6e7e8800a22a9e8e01683fe75a93ce07a81666d98fe101cce9e10f90a232f83b283f880e3858dc60219ff6809807277c462f0169fce73f447704580a64374183)) (q (ReplayFast.packedGroup 6 0xdde0c2226a13e08280a6589813a16b81a690288f50dcc00a02880160189f0a75a8c6280783727a38c2e10f90a20ef9f620dd83c371b84ce21888f10ddc00a22a809a01583763f8a1050efc4ee340a3550ddc80e43d8fce3a493727fd88528014373002801675a8c6280788aa1398066a56904a3f9812205981627d8812a8309dda24d9d3a80188f207b9c0a71b42eb01d82e9054c4526a985ad018c01631880a20029b926e6842698c83d600b80c60309c862ef8c2e4ee8d7e84b889a7998d86263850a1694017028800a22aa02200580623769c6e054a0120dc9f0a0fe9d6a1f080560dd9dda798a9a24a49b267fd90562378fb280181ee055437701581c22594373054a01202880160188dda13e800a22a840e83f9d6a7fda8e21f08c02a0e9e99054c0a2005806230e84fa808800a22a843e0eca0fe0219ff677c87aa0549f620dd8cde0dc9f0a31685fa178a0267ed8c160ef4373018801602884fa30e843e0ec801a71c864698d4153018801602884fa30e843e0ec801e0028daaa018b523a0a651018de8e05495327a38062005800a84a82fb050a4f10a4e01200288aa71b982e07083c220ba8e2237a005054de8e00288aa0a4a01230182fa7d881527c283ee75a81229509e25054c01604f9c6e8088cde028800a22a842275a87c20488fda8409c3a11b9dda152815298b413f00288aa73f813e41242fb7a3829201880167a3a01200288aa84a9d6a04980660588fe283c8fc10a4de8e005a022028800a22a82927d88cde0bea9a275a87c2a6581210bec0a2808800a22a947a7769c3a41d813f3f9813d0a4c0a20059e8e808800a22a9e6277682920a99f0a027855a75a87c201981623f88fda3fb82ea7fd88de801890a07381850bae0f29c2429300280167a380620288cf68798b527989dda0e18c228089b9a71b805a75a9a7a3f88fa60a483ea2589f0a8a491d231b800e0bea1290a4d80a81ea521018c01680880a200288aa12684f275a9f621f08cde0488fe23f6a0f2840846e70ea9a21529dda7f7947a8048c0673f9e2671b83e2082909d005e022028800a807806200582ea126a01e33588aa160843a99882ca6c3a0fe8048bf63109f0a7fd8c5280983721ea85f6178841677c4017018849a808a01e16182ea71ba01e028800a22a9b0e7c280168048bfa0fe829275a805616f858e77681c204a896516fc0560fe8b4623691a6801880e07b9001163c0a26e49b9a24940170289b0e7c2809a0dc800a22a8c2e10f9d6a0eca0fe01580867fd88f277c87aa1639dda070812a0558fe243d801634a823280985ea7ed458f08485a5161c062160e01e7a384331399d690a4dc6e2b79ff501bcb568ab4063808a01e028800a22a8062804a36e46e91be84090f601b843271b82927c285827d89de604b9d69160d9023108c468099ff634a91b10a4c07e10e9b926e69b0e02b9f6270e9dda082a15e9f8811690382922ada15110cc06e808800a22aa36e4708fe646f90f601491ba85380a26e49b9a6369ff610c9f0a0fe9ee2463a07a801a9a21559dda23388da13b9fde4dda8bd10cc0a200288aa6c39f6275a812e015816101bc06e808413f75a8123019906501bc00a22aa36e46fa0f27a38fde75a4063807a022028800a22a806e30b843e75a813e71b99027d8812e8fb9f0a77990763f98162057806201a81be77c9ff61809c0a2188b46048811d04fc0a275aa02200288aa015813e10f8c2e3359b0e13b9f0a0eca0fe0dc8c5a0219ff677c87aa30385fa178a026105dfb60efcd2a3638bb501be01e80880a200288aa7a39d6a019806e04fdf6204b81623f6a10270ea0d6776947aa68406f7a3800a028a022807813e71b9d6a019845622a82a67c283be776812a35a81628018fe2085886e83c811e0b1806e77c43bf115820a029a03a8a48116047a3e6a07867a16b42a7115a3ed04fde8e3049d6a0a9813e7c242a7016800a22a83ea7a4904a3f98a5504fde8e028947a776812a07092a5028c0a20a9843201f8c3a04f849a1f3413f7e88582801858680484320ef82a6028800a22a9d6a07e84167d8813e04b815e3f68fe6840909216f858e0f883f67c280ae99195ba1878695105cc3a01f84f69a683b27768416471458710c83be160a0060a980a27e8a662112849a8769d6a20388622949ff510cd3ce7a39fa210ca012160a00600288aa18d44337a393ce7e8800a02883be1619f0a0f9858280188aa10c9f6275a806607e81663f88fda83ca1026fb8baa77a44330ef858280182a60289fa200288aa75a806607e81663f8a0f23e9843277685867c283e617245873188ac910cc3866e49b9a0299f4210c9c2e7c28e8e0f9839a7fd87ae02082f60eb43bf160a0060a980a27e8a0220ef849a4f3a34e30e807e0ec84167c2852a998a01275a81fa6629dda24293c50efc5828019fa2808800a22a83be7d89d6a07e812e16194590efc3be0a98c3a028807e1fb458716190750efc5828019fa200288aa7a386b27a38582) (ReplayFast.packedGroup 3 0x4a8d867768ad26e99626a6f8c728fe42eb0328c7a10383d683f80927fda8e2636805e4408fd6a0e80e5018e01e00580a20028c620189f0a75a83720ba90a20f080a200583e230b83be7d884c204b8cda31890a22038cbe00288aa6e49b9a015a1063f88fda38f90f68408e92467a91a8359ff6776868614e88427f78662191832e1d842eb0dc83e200280a20189f0a75aa01e22a9e8e13983ea71b82ea7d8850a33681223f6a1024679dda08285a50bac0627c283727a383ea71b800a028801675a806680784e60f88c6222aa0c20dd9dda829812a330816230a8fe20ba9ff5))) (q (ReplayFast.packedGroup 2 0x8418fe23e990f646398da14e9ff67f788ce236832a3c38b150dcc00a028801680780628049d6a01581622fe88aa10382ea7b49b0e1269dda7d89a7a336a4de3fa4163018a01200580a27a3816260b83ee889416300280a2005a01e75a806613988aaa56904a3f9812205881667d88126) (ReplayFast.packedGroup 1 0x3770288016002a01e018a01275a805605888aa6e49b9a6e9a9be3389f62))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(1,34291942078),(2,34413281340),(3,105667),(4,979480920168843990565),(5,34422194236),(8,7048439057683078),(16,53815435),(20,203625),(24,17623922573372),(27,17208109275802),(28,620166931559886625344651324),(40,34405941308),(44,4439367835568378503),(58,4006810751189470870),(61,955710540241934460199566),(62,3970499860179797137),(63,13833189533829),(64,3826349694823768708),(71,13766483845257),(72,9434640316910093),(76,2002452160196910598),(77,578987895468062001688551567),(79,2363492782932191103497),(84,16035432388648),(86,923635650297814322180),(88,17623904485436),(92,30244141100),(93,2291985805262741009),(96,3840053625231882),(100,6838846670840452),(101,15410374416960),(107,7261059937279625),(108,27690344591),(109,211743),(128,27963433481),(138,4511584128113225),(141,13357128957589),(142,17622442811593),(143,24602290323),(145,1967268540397655049),(146,8812358572575),(148,3970004594207298694),(150,4566418394878383238),(151,78469),(153,109209),(154,4547524318470662752),(156,3699934612167178),(158,13353360888966),(164,1211115943907418023403021),(166,93238),(169,31319215753),(170,4439367833563511960),(174,12528190827145),(175,14250884808337),(176,11565176787588),(178,15691842407049),(179,8953903049671208),(186,162555573272133027926319924531209),(187,3608801554493612553),(189,6838640511356036),(190,53827211),(191,148),(192,109243),(196,15209863127691),(198,7519155002404807706),(201,10066995192540174),(204,21381065870),(205,30255718093),(206,25543128206),(207,25543126158),(208,9024747865200287),(220,4620001023588585481),(221,2365442002860907712009),(222,9024608411929220),(226,49903267),(227,4186670233060135433),(228,27012670441988),(229,34008024198),(230,20075359784997),(231,2003119425784651268),(232,2162474519576435314850),(234,17349448419500),(235,4511953607518947994),(236,15691170269828),(241,10351220965264902),(242,1840990801943611913),(243,24471752326),(244,30917873831),(245,30914203270),(246,217635390199799850734596),(247,30917873286),(268,9016009993247269),(281,16455819415183),(282,6203733590430247),(284,1015996634260212034577),(285,619916045064668990602748429),(289,25009673866),(290,31455795371),(291,31452124810),(292,16105367230090),(293,31455794826),(295,16241463478317),(298,31721608237),(301,31720032301),(303,62496963),(305,16791217694765),(325,34426714860),(345,7443821132408181774),(347,11840168157720),(351,15412515340849),(354,2001853407536631311),(366,1071787896534285455880),(368,1750392628251469832),(369,17556679805063),(371,157513921144741622433232223254),(372,66447031),(373,25140471955),(375,4042416295539687455),(379,91813),(380,32936921749),(386,78473),(387,21311373730854),(388,4295286040600321071),(389,34291965153),(390,25954172462),(395,1893062500639052809),(415,28671613377097),(419,8952246255809064),(424,6768549335742095),(427,31863166629),(429,923799119578130554884),(430,27296102066),(431,7894725453447199),(438,11566118388264),(439,310080955790626680631388362378),(440,2237308258629996581),(447,13219151821887),(452,13217940185133),(460,3752770632618889767),(465,17349448390801),(469,4402417356131045948),(474,2069715348913343446544),(481,14316511207469),(486,9024613790093509),(496,4620036895155427851),(497,11406618723912196),(498,53578405),(501,15696548434117),(502,14595962014340),(503,15695473642116),(504,15696547383940),(505,5316502733550800912),(508,8670640303840903),(513,4294759441364491396),(516,66976505),(517,572496795310984970644500),(518,1951427610150745149837846),(519,5660923447027194394),(524,1550128205238847148428356),(526,45154860),(527,4601497697046066827),(531,16042291978889),(534,16383207117454),(535,970295055908102478345),(537,31329723048),(541,8775229331048584),(542,15970888681608),(543,2198338930803937926692),(545,6838846670838916),(548,4293630721249009164),(549,23376993233476),(552,14321486209675),(553,27702433451),(555,129557),(560,610339731838715503605279),(561,577126495305366597022732),(562,4421872182921302540),(570,31730014915),(572,31730014916),(575,16448427742887),(580,473585201443758029317548553238),(582,7894720860140049),(583,9291426235685385),(584,984165112332262958710294),(590,3736927377509272525321),(592,16383207118022),(593,14321487285390),(594,16383207119502),(595,16383207115918),(596,16383071587470),(600,1211115367905987794073641),(602,25546276491),(607,26887659657),(608,9059734283714751),(625,16808968735),(626,16448967235239),(629,17212950832818),(634,6874167928699929),(635,11969020535539732),(636,11970670340647444),(637,16315023723157),(638,32935873173),(639,30254925989),(641,127701),(642,66437791),(644,10950323550071316),(645,13217264878124),(646,2310318100881637935),(647,7331833062660668),(648,1000377853881888057104563226),(649,3609752219764674569),(650,13449173369910831),(651,223),(652,59063956),(659,15691840555053),(674,13213634720287),(677,2291438679580091633695),(678,30659676804),(679,8776605868591748),(680,2003299476452690441),(688,84613),(691,1182883606523214594607),(694,7786519121491432474),(700,20080192932365),(722,27968486544),(737,12393708111573072),(740,17622442807953),(741,30256771280),(742,34418833609),(743,34418833616),(744,34418831568),(745,1948551218833166868),(748,4584538968477758618),(752,17626207217324),(758,33347162275),(759,63823566),(767,2327981201389800975),(791,4619053383230195772),(803,159987345389664694688725371972),(805,619670112440868667839763981),(807,8425176210707086),(811,4602520039787431074),(812,4367733621030212258),(815,17073763345061),(818,33347178664),(819,8739490763428382),(831,13081841052814),(833,17273598334602),(834,53303467),(836,4620603775853364386),(837,17622442811081),(839,17693045019327),(842,22280833894933),(847,129749),(852,33885100204),(854,59091664),(861,31734471363),(864,66707150),(865,32126883466),(868,8742730934877878),(869,17626474052795),(873,310085877799219447712748094),(874,33885083301),(875,26222862385),(877,1182384384219665763208324),(879,4566420599288202402),(882,8777776389260450),(884,2338024973927742795426),(886,31856085641),(892,17419647444658),(894,8777913827689634),(895,7050294053843465),(900,17209580414122),(902,1182883747260702946863),(904,1182883714622579308063),(905,3681984076846471689),(906,4512205833284164),(907,17072550654041),(908,2292234983700730413),(909,7516303142908367898),(921,1182775522678407211540),(926,10915890115400217),(932,22279759104525),(933,3482842190580051500),(934,66422459),(940,203),(941,605636534120277048601148),(943,2310249385299310647),(947,251),(948,34426185964),(952,34022746348),(955,34288006815),(956,62490254),(957,8876374710583824),(958,605636406575208221671983),(959,13449173917031486),(964,2346778489588897054760),(965,17626477227246),(966,17626477227198),(967,17626477223102),(968,17626476174526),(969,17557085609150),(981,2190144353389540102294),(990,33479303361),(997,1913118077396995599),(998,8744182524478),(999,7754814358917828),(1000,7498148007314492438),(1001,203559),(1002,11971292036370964),(1003,34150385297),(1004,201485),(1006,17349171307179),(1009,969752721797568010761),(1011,203529),(1012,207625),(1017,207629),(1021,207631),(1022,16385350631982),(1023,9432784883685892),(1024,970258039749507813892),(1026,33885114060),(1028,215833),(1029,3284683118814965783),(1030,4477021452532756),(1031,16317982808109),(1032,10351220562611727),(1033,161567),(1035,8739150377304607),(1036,219935),(1037,221983),(1039,201509),(1040,9024618899032796),(1041,66684558),(1044,34274623129),(1050,31326309001),(1052,4313690220284972174),(1054,25679711887),(1055,34426185931),(1056,159535),(1057,7085755747341444),(1059,67238636),(1062,12680200686454824),(1063,25682071696),(1065,8390120394225709),(1066,211767),(1067,12806291783231),(1068,215863),(1069,8881872275030081),(1070,196407),(1071,211771),(1072,213819),(1074,7048439730082438),(1076,4185614698131509797),(1077,31721605165),(1078,17693038444175),(1082,59091601),(1083,34426180325),(1084,201541),(1086,22279761463817),(1088,208709),(1090,1182883750152150728217),(1091,6025549010090127391),(1092,31858448015),(1094,67224280),(1095,2310249382210212393),(1096,211791),(1098,4473633003842863660),(1099,217935),(1100,7826077119501962),(1102,33885114028),(1103,310076433066922211494098964),(1104,6765380030988831),(1105,4566455298993501326),(1106,3483510826905657386),(1107,4602555154229720735),(1108,7732335187937758230),(1109,7588219999861902358),(1110,7516303143849202714),(1111,7444245549811274778),(1112,4187377981426866377),(1113,295536007888346133676176406),(1114,17626478009534),(1117,61177511),(1121,2347211963526798688287),(1122,220001),(1123,20217631100425),(1124,8174891275718697),(1126,1921456566119264700936),(1128,7335878853892539431),(1129,28506688165),(1131,8178677569393288),(1133,31858448555),(1138,12806295212199),(1139,4582421288110028319),(1140,16311526971047),(1141,13484349277884950),(1142,22857456779),(1143,17074569463976),(1145,26349670917),(1147,17349448422060),(1148,16455824414892),(1149,1016519721563463126084),(1150,4511425704489997978),(1152,22860030509),(1153,59085457),(1154,34418830032),(1156,195449),(1157,9024342274187465),(1158,11406962991569417),(1159,34016174273),(1160,30252802692),(1166,16243745968804),(1170,25679448719),(1172,17626459625643),(1173,115387),(1174,7895689151472265),(1185,17626462240398),(1190,14639439373),(1195,67238565),(1197,4617888244367908881),(1204,6062934520283692),(1205,6872793539172377),(1207,6766068979761182),(1212,31464715435),(1217,2327141174671534258206),(1218,8989432367896747),(1220,2002345645007969798),(1221,10878518894214),(1222,8739491302920748),(1223,8880500969331224),(1226,17345813475957),(1228,1783395486920488067628),(1229,2356526289790286267554),(1230,17626208783053),(1231,15966583967789),(1234,13770111906409),(1236,23795670665),(1238,34274632863),(1242,17347423306286),(1243,32124522121),(1244,4758656093816885766),(1245,4006951489216804523),(1249,4620498492505027742),(1252,8954181163516033),(1253,17350628015681),(1254,14313687686277),(1255,8954181138575425),(1256,23380213668425),(1257,17694789583025),(1259,8775229331034760),(1260,15489719178436),(1261,26213949583),(1262,66707173),(1263,29976777773),(1264,179),(1266,524902932689793821971462),(1267,17615851421741),(1269,524930602805904386298886),(1270,13832683062039556),(1273,108186),(1274,211),(1277,2183831177381321289),(1279,34279360187),(1280,14388186927247),(1281,32140283086),(1282,16455825729186),(1283,27020857723396),(1286,8950049662385814),(1287,8916931445363899),(1294,16315023723145),(1296,20217631886863),(1297,5005534751367688),(1310,31319215759),(1312,4620604463048131746),(1324,15418974089360),(1327,2300806873320189403272),(1329,1173031198911122395377680),(1331,4618590962878550540),(1332,6414433836384822),(1333,2069391583973744081453),(1335,3824622079513503774),(1342,3284682143588957721),(1343,3176526907431739439),(1344,30244114476),(1348,9024756726190247),(1355,8949356814462480),(1359,66945723),(1361,33347178673),(1363,34021169339),(1368,2165429058339360262),(1381,4584539095698829840),(1386,2347211959403764051984),(1388,2356524915329209286287),(1390,32128192165),(1391,4295601049061874729),(1392,4617889892538796553),(1400,4041992231683391528),(1402,3680294132850376216),(1410,6202225922679304),(1411,9024343482937509),(1414,14595962014357),(1417,16454879893135),(1420,1533938089839831048),(1422,31720821393),(1425,9059799894916126),(1427,4546042442138545183),(1429,10915477798539807),(1430,2069319526379706695743),(1433,6795940444041697372),(1435,6874167941038105),(1436,4547983230514599084),(1437,8177296161661481),(1441,8812902001207),(1442,15418976682033),(1446,2143357926891024847368),(1452,14940098106510),(1470,1211282291472819027529895),(1482,32128192679),(1484,965136501286810178060304),(1493,34418826957),(1496,17626476936379),(1502,17625670340759),(1504,4511953608862430379),(1507,17557488255678),(1509,112779),(1510,2328764090394368604224),(1513,13238136269205017),(1514,8950866228075053),(1535,2347284862384803463710),(1545,17626196965037),(1546,13763241590297),(1547,4619860081033377833),(1551,2996169749554024996),(1557,17480565735065),(1568,3356740293159580716),(1572,7191369915599373),(1574,2996169743511343652),(1580,2365785690005681306786),(1583,8318657665536657),(1584,8213379964543113),(1585,11840176543775),(1589,13217236532761),(1591,13378667591008827),(1595,50675254),(1598,4186670233060145193),(1600,15691842144905),(1605,8883534311785006),(1607,5911824375046506504),(1612,4620675384100624537),(1614,2328567378978154305690),(1625,17480565734463),(1626,2309813579994122501775),(1628,1173569424516829970999),(1631,34426181787),(1632,2363746079900447283720),(1636,1182883747329690066463),(1642,55918233),(1646,3842321375841801),(1647,5315868105148994566),(1648,8954181138563630),(1651,2346201810574659575327),(1655,8954181155095104),(1656,66437825),(1660,17626476151483),(1661,8986473002528409),(1668,4406377427796539),(1682,78390),(1683,4185192348230111782),(1685,11840168155167),(1687,4511848055746156715),(1694,9432437393461764),(1695,1206541333038802223580305),(1707,7261750340919872),(1728,66974433),(1731,23801450149),(1732,29976774701),(1733,9024614859102379),(1734,2365749202912829068938),(1736,17615036637741),(1741,15421268400201),(1742,31320527015),(1748,8530729332986023),(1749,30646816933),(1750,6908254392180781),(1752,29706755211),(1754,4185542257601958439),(1767,31316856454),(1768,2365081049073094523942),(1769,16452052925583),(1774,4293630721252155439),(1775,31452124815),(1777,6202225919533582),(1779,34022468244),(1780,2365785796659521099920),(1782,17686587592848),(1783,57767445),(1784,7894722234359848),(1786,8385296055686671),(1787,10280714513697284),(1788,14311925762056),(1790,34276210354),(1793,9024343484254936),(1794,31328406153),(1796,2310120247737570400922),(1797,2310249455769659924),(1798,34418833561),(1803,34154076905),(1807,34426165933),(1811,612804715951486085588665498),(1820,17074301002407),(1821,14321488044679),(1824,2143575159334322085929),(1825,1102436881185352412123286),(1826,4511425704497862283),(1827,16317984118956),(1829,12117758003329),(1834,23666968705),(1838,11565311006345),(1840,26267918594622),(1842,27567425169),(1843,7261187830225472),(1848,33885083811),(1852,13766483585673),(1855,20080191621641),(1860,2199205067248520760457),(1862,4293417954743442986),(1867,16386434642598),(1868,125605),(1871,122591),(1872,17349448419532),(1874,14183645102673),(1881,3031986892741581352),(1884,1097585026607238968054920),(1886,16248978067501),(1890,17074570515112),(1893,295422652519701086927598612),(1912,31870261420),(1917,9330740770671108),(1923,4185333223974271023),(1924,15419375165471),(1925,14044990863981),(1928,12530611211921),(1929,10280714513697293),(1934,4006951487064331930),(1939,34291943071),(1940,15970754441873),(1942,14587881891871),(1944,31856088719),(1945,14321487269511),(1956,10280714513697289),(1957,11440145759998980),(1958,1804118820294498826),(1971,8775843361131652),(1972,32122162831),(1975,32941099674),(1978,30253334161),(1979,153),(1987,67224272),(1989,23127193644),(1990,17626474054327),(1996,8881056099123796),(1998,2189837756013632381605),(1999,2364359765720039447053),(2000,32126883471),(2001,133),(2009,8881872276617337),(2010,14645503622412336),(2018,4620604464116370574),(2023,4295322534408691854),(2025,10351427123695119),(2028,105147),(2030,21244223109),(2035,10312046829900804),(2058,165),(2059,9329083434669060),(2062,14179201261190),(2066,28507736741),(2074,17488628777089),(2075,25550470806),(2076,49888918),(2077,4566173758381447842),(2078,20218434833935),(2079,4566173758384342178),(2081,4620675384100630732),(2082,129684),(2083,17418838718651),(2084,34418825929),(2085,32132126375),(2086,8987504600776334),(2087,41757838),(2088,2310247731867973165),(2089,27836912270),(2090,13904193068171),(2091,213845),(2092,27835835019),(2093,13353362459780),(2094,17074301029544),(2095,34284603067),(2096,32138435755),(2097,15489719176334),(2098,16452051345033),(2099,41755271),(2100,30256763537),(2101,10492439491008010),(2102,1182883748497923013679),(2103,8883532694874664),(2104,17626478013678),(2105,14183645126737),(2106,31585291913),(2107,27295045803),(2108,203557),(2109,12674015933009960),(2110,34425663201),(2111,26486067365),(2113,9436912354597380),(2115,27432946341),(2117,8881876169425438),(2118,153357),(2121,17626478013630),(2122,31854777994),(2123,34426681015),(2124,128660),(2125,8883526779076136),(2126,4473632454073138713),(2127,34154073259),(2128,8954178075467968),(2129,8354875116201114),(2130,17693851636392),(2131,199463),(2133,13378874284209709),(2135,30914203279),(2136,16455287541928),(2137,1182883855705276723260),(2139,15696548432516),(2140,25950509608),(2141,66450145),(2142,11976244269723733),(2143,34290893499),(2144,14587881891905),(2145,4475465418103915048),(2146,13414058937318455),(2147,49114783),(2148,30244100126),(2149,7930528442400812),(2150,65389249),(2151,213885),(2152,21918982287),(2153,67236577),(2154,13449243308617247),(2155,34284602043),(2156,57750681),(2157,26267918565943),(2158,211839),(2159,21380014731),(2160,112799),(2161,50687647),(2162,17205419667098),(2164,17072546185793),(2165,16317849112744),(2166,16455825723560),(2167,17626208790753),(2168,7191378381820492),(2169,17349179200172),(2170,17413864523921),(2171,27836909713),(2172,17626477228734),(2174,14252096437905),(2175,15415751233553),(2176,4293630996130062383),(2177,34289608370),(2178,2365785690349556040866),(2179,8776878598490248),(2180,34284602015),(2181,17626207205563),(2182,17626207208123),(2184,181017),(2186,25953123990),(2189,566865534806481813436712090),(2191,12804953030294),(2192,8876924466397720),(2193,34016178369),(2194,17349177612459),(2195,3068292482136298511),(2196,970258356408856613380),(2197,13449243308357151),(2198,7894718998413855),(2199,57750549),(2200,115359),(2201,8989020060222626),(2202,7444104398663094806),(2203,9024343486091465),(2204,129695),(2205,66418324),(2206,66418329),(2207,66123800),(2208,13449243309403679),(2209,115354),(2210,8317625658843785),(2211,2292234983697579068),(2212,31998188233),(2214,93843),(2216,29712021170),(2217,34291942071),(2218,1206439822641312350937231),(2220,128717),(2221,1607637500245367379241492),(2222,17626208786637),(2223,8314930137954342),(2224,7894720084738576),(2225,34291970750),(2226,16039743163012),(2228,17626476960973),(2229,2365369486836025825865),(2230,10492441772709391),(2231,32122162822),(2232,34418833624),(2233,9020487257898641),(2234,6849983639568040508),(2235,26268053304887),(2236,7894725432455697),(2237,9016003412645413),(2238,620167079206041196209210530),(2239,17413587686564),(2240,34021169307),(2241,8918925657080994),(2242,13421542163009),(2243,2256100635178203156),(2244,5844736329667084),(2245,5931036075014788122),(2246,59087561),(2247,2183901960995908116),(2250,13449243309403695),(2251,17626460667534),(2252,8670227180917398),(2253,109210),(2254,10915272581729305),(2255,66940575),(2256,8883537141147816),(2257,1211282345517047767194274),(2258,1792258112351080090756),(2259,9019316733245485),(2260,4620674414095718031),(2261,8248834239844517),(2262,34426185876),(2264,1795682111209819930384909),(2265,26210255425),(2266,67224265),(2268,49888921),(2269,13414058937314847),(2272,17626474054331),(2273,109215),(2274,4406374609231892),(2275,10281058111080964),(2276,59093200),(2277,8385584908761133),(2278,16317976498853),(2279,27955367951),(2280,17626477223095),(2281,8950050333469838),(2282,13449243309407287),(2283,28507738309),(2284,6836922120737924),(2285,1182342260393806694420),(2286,6871830673523224),(2287,6146716136868451396),(2288,16317841236647),(2289,26212352577),(2291,16385488820934),(2293,8883537142196396),(2294,14595962014345),(2295,2365749485080650286242),(2296,14252096430734),(2298,4620602948528993964),(2300,5992631518648840),(2301,4583551050282745895),(2304,17280321821380),(2305,3536670214398692365),(2307,24471752329),(2308,8882572779423404),(2309,1182847721010469317140),(2310,7191381593590336),(2311,129690),(2312,4406372993365559),(2313,66437845),(2315,4473492266346106911),(2316,41759374),(2317,2328567203056293861530),(2318,53821076),(2319,17626477228782),(2320,34291970798),(2321,14320815146638),(2322,2310249386641496649),(2323,32125832847),(2324,3970641080187719812),(2325,7297276175522952),(2326,4510276845343252),(2327,22967089928777),(2329,16247379040923),(2330,9024756743525032),(2331,15417634504743),(2332,8954168253661720),(2333,16240926607489),(2334,6903672856501586966),(2336,8881882343446593),(2338,4602202692574348450),(2339,67224217),(2340,6555167948570142),(2341,14175558733328),(2344,34142502545),(2345,34291968193),(2346,34007774903),(2347,8880506338050093),(2348,2364179410627099641865),(2349,23381431069204),(2350,8881882354735712),(2351,34426188475),(2352,34291942075),(2353,11497396838026),(2354,15414394389017),(2356,3500820990655270020),(2357,7047339142091398),(2358,13238136807418965),(2361,5282237079677338658),(2362,8741134645893663),(2363,4512205833284116),(2364,105114),(2365,8738252460667415),(2366,8741138687139960),(2367,6849983777409644604),(2368,12006684053761567),(2369,5251284343254101),(2370,15412515323417),(2371,4473633420460737068),(2372,30914203273),(2373,15414409109600),(2375,23380216818196),(2377,41756302),(2378,8736602387934743),(2379,6849983777409636924),(2380,23666968621),(2381,4584534557796123161),(2383,4547519636010188313),(2384,150285),(2385,4512205824618004),(2386,4545197467452587033),(2387,4545198019899867678),(2388,57767572),(2389,520199608588817691063318),(2391,33885099717),(2392,34418825873),(2393,34418823825),(2395,8954167179932176),(2396,12805490428047),(2397,34418826897),(2398,8530729735639207),(2403,6505733887642307588),(2404,13414058667855957),(2405,17626208770733),(2406,66403988),(2407,2347209425097643311640),(2409,49888910),(2410,15969947823752),(2411,25550470798),(2412,605636407174237379394619),(2413,185125),(2415,1895107531070523908),(2416,14321480449681),(2417,14114516705928),(2419,6849983638758520891),(2422,1922197201079376878724),(2424,112827),(2426,4583551732242743342),(2427,32138447566),(2429,3735817413582200452),(2430,12393708110518857),(2431,4600510672747176580),(2433,7188076619407896),(2434,67224277),(2435,4475461011590397998),(2436,8952241020240430),(2437,32126884011),(2440,9024618629549224),(2441,17484845742638),(2442,25948147337),(2443,24471752335),(2444,32125833383),(2447,3521465836117517),(2448,4119600161627661),(2451,34560130752),(2452,17626208778405),(2455,15691170269833),(2457,3521465836116490),(2459,3104046132817582110),(2461,10317281478887464),(2462,31049471626),(2463,5922471102452356),(2464,20285677914628),(2466,33603536538),(2467,8954181163483768),(2468,17488091873838),(2469,4205109735787696777),(2470,32123213455),(2471,24206461151824),(2473,23376050819604),(2478,34426185948),(2479,67238644),(2480,66450113),(2481,17626205108411),(2484,34426185883),(2485,2291601657314299973782),(2486,137993),(2488,59078292),(2489,131325),(2490,33347178691),(2493,605636461217432907840571),(2494,15969947570841),(2495,129787),(2496,17072682010257),(2498,20075359783428),(2499,16243745966225),(2500,129723),(2501,34426188524),(2502,4042487289214214798),(2503,34016176833),(2508,34016166553),(2509,25953123993),(2510,31858451115),(2511,66403993),(2512,34291942047),(2513,59078297),(2514,58753567),(2515,16037454368400),(2516,16247378778769),(2517,17626478008540),(2518,21),(2522,15489718362759),(2524,8742042120313000),(2525,30254930577),(2527,10464713260568),(2528,213),(2529,17553723327163),(2530,605636534014242895994942),(2531,8910455272938057),(2533,8881053409519693),(2535,27824827537),(2537,8174058293451307),(2539,12393708110519885),(2540,8177645701632135),(2541,8950044011315728),(2542,15421669438041),(2543,8952248670680672),(2544,17626474052791),(2545,11565283687953),(2548,28494066265),(2549,9024756340327089),(2551,14587878456857),(2553,6019629290723229201),(2554,14588952198673),(2555,2310249385299310100),(2556,20081801185801),(2558,34291952321),(2560,46226083),(2561,16311525660298),(2562,34290909916),(2563,17336668012057),(2564,16105367230107),(2565,7825802244214951),(2566,8918857740798613),(2567,17073757835401),(2569,33347719848),(2570,245),(2571,66976449),(2572,129675),(2573,67238549),(2578,15413589082655),(2580,8811378329097355),(2583,3507191623460580272700),(2585,15416273437233),(2586,17626476174523),(2589,9024754713187978),(2590,17557083487415),(2592,34426181819),(2593,31733162189),(2594,33737496747),(2595,34291968225),(2600,8422351589691025),(2601,34425127632),(2602,34284612289),(2605,9293627406424585),(2606,19661703626254),(2607,25009673871),(2608,17484845742713),(2610,8883526779060776),(2611,8883534305493544),(2612,17488091906177),(2614,17140329846928),(2615,8178677567555720),(2616,4618591518413066812),(2618,30256765585),(2623,3537025986808805417),(2624,4584534145881129496),(2626,13766481745545),(2627,4406377435939408),(2629,8883534312603777),(2631,16180409634984),(2632,31316856463),(2633,34556714175),(2634,17626476960958),(2636,59089049),(2638,34426678943),(2640,105119),(2641,34426684063),(2644,17412108402321),(2647,4042411690388642847),(2650,33347178633),(2652,14177053777542),(2653,8739769938924108),(2656,12112894108175),(2657,8883525440799248),(2658,8737565267231276),(2659,17350645333057),(2660,21381067406),(2662,2310120247737564354731),(2663,8883530000286272),(2665,17349179200204),(2666,16042568028337),(2668,34274628767),(2670,61971140),(2671,34154062479),(2672,8776879538801800)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s32546,get4 s32546 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s32546 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x381ddc27bc853e7d24deb78a9e0214f9d91376e00e7d5854e7734d9f07181e66f24d970f483ce2ee801a0ec4c737589cee1509d05287ca1e7ff8c727574d8b17184067199bca1579c51171de86764855e79c447f47283ce0f4847ea1a8bba1714c9b3158c06326a5b67894c973259a4d319cc660fba00e1569dcd35acd968d44d677749cae1399d91349de727f584e67534d230f383d200ba67906cc1b231984e6805855a7744ce73c5a86aa224ce3365a88a3c749432509f01325cc960fb83fa6f94cdb301840699d9cfd335d86a61f8f4260e4cc770a9c661539bc9091c24698499523d0996d327c5427034c9779f9c5e0fa9efd152cc961529f0614e9f5d325df4a7f685427bc4c8b1f08b769f08f2228fa815152c5561529ec931cc8b67fa4c677a1855a764494373b84e678041b3758855a72b41a7342a8be04e81a602d80be250a22a06c4c5f142a475310dffe79e84e67554a1f28788ba22c9d51069e03a0698942297a229304cc127c19eca1539da5304cc126fa85427754c137d7855a76b4c0b1fba4892ede4826824baf210936a0ee82992eac3ea70d4b4774981c676d4b37340a0c282c84952b7cc6284f4ad700b801e0464ad311ea3b12b2caca0f983f679f4acb78084027bf4ab784597a1010c5f60104a572ba9795294c34e5304a0f5628ef65544a0384b9f41259c49a12249638eca09d23fc13a0cb81b9146d25223f45131469dae1449da5146c51a893420708181ea75549277809d9279f8bfe7a249174fe948e3d09461233cf320d896dd214d6e20d89ae5211c07e99f484360c98663d398751fbd3fa5218f4e51847c7a348516119c466059c7c66b78f4e6bd415f6a69a8a3d19a9d005e02a0054003057800205947cf568959e3cc95891f1cf5242d47c32928b023c546b355495a23cd959d1a5cf3a6014637989995d04fd87604f9865178c05603945db17c8e61172d9de4e5939e3d29afd16fe06a163cece90f452773ba4067c040630189f061499dd5161e46aa3445836ed9c6222f9c55147ca3a25444cf56595aa56942930a496e511de48e8da811d11bd95a6528f4665743c30f0995d119e99e68a441710283f27bf41ab02d81a90f0cffa65286763d199590efd9c2655a60e654439b562959a3ce95a10dde68ea309f666bf4373567958a3d195990baca3a398429396796cd091e5ea646416307f944504fcf3261e4123746851e1469dd5005c01600240a30289be61029e7d028c4020ff9c5d01cd89a0ff83e6703406314a853676940532d59131005d0d61438839002c0a2005805233a806237684fa30e9c6e3528072804800a0f883fa0ec9f0a006a2dd002c0a2005805201884fa30e8cea35280728048dda71b800a22a9d6a1f080560ba9f0a0268122237a00607b882e055a6da039412300288aa0288016014806213e8dda71b8c3a33a8d4a01ca01275a87c27fda8e230081e67a640733188071018c016028805200288aa7a380620f8813e71b936e7c283ee804a1da203886e218a0067fd816201d8c1e1f19f624408fea75a84b2048413f7a38cea03283ea60b89627c28c6251e8c9d018de8e0148016028800a22a806271b813e80181627d89d6a01984b20488fe283c9bee0e68c067fda012115886287641630148016028800a6e49b9a13c9e6284a81167769d6a0498b5223981ce47b9ff609ca01104fc05200580a200288aa6e49b9a23788e27fd9d6a0459f6212c81229508399045ccea13c91b66978e823a393ba35240637a38016028805200288aa03280627c2809a045a0060589f6275a84b2048813e3f8a0123f38c223189372203a9a9058c05200580a20029b926e6838613c9e6284a8d0a7769d6a01181420a48c223189c4e47b41170329e8e014800a22a88de7fd9d6a30781167d884b2048a5427a44117014800a75a88e20058cea0289b926e684f2798a12a46d9a5e77681423a0993a0a440637a380ca005805233a80a20028c7a5018d7a226806279983d60f7842684ba0124749f628bd813d018c0a2014801631e940600284662619d6a776a3c20a44053028800a22aa01e018a0122fe9d6a05880520f8811671b824623c8c4683f990217d849a3259f61091c016028811671b936e7c2816201f80520f8800a8079d6a22a821606b83727769f6204a853e130a0d641d8fe6841815e01a8c5e11d411701483e2058800a028801680780628049d6a22a80560fe9f0a7b49b0e56e9dda7d89fde130a106846a2d9014c16200280a2005a01e018a01275a8bfa22a824671b936e10e807e7c28c560dd88f2311a0fe640849a7d88cda3e58d2277691be08280a6014909a04543774db9f0a10e821606b9dda0dc9f6233684c23e5437313b85a506bc21624d9ba6a6f85ae1d381ad091e01e018a01275a8bfa01583727c2824680181ee8944247018a0120dc9f0a315800a02880168079d6a015816222a9b926e68376776812a07082460559ff63f888ce2368fa646390221549f627f784ee4dda615) (ReplayFast.packedGroup 6 0x105477319682cd152e46a11b44171059c0d042e02a04241672508399042dcaa0598016042859e1658ffa152877226d84668b48d5126dce769c4a2724e147733eda069042c1660058772042859226d8c12354867611b854a1d3846e31c83720798c9e423a4f1304c10a1dc879645a49b7059810a164877230489b619d846d26dcef220e8016838994a3808e0a2e087862c2938a81f410b1dc801616a8ffa31c8fbe04284668b49bd1042c5aa3fe8c723ef87721f081660058d4226d89be910854a3048f520798c9e04295b252c4773059877241686769a48c720dd839a0798c9e907a272423c0a64c5505b0598c1219da6911dccffa81aa8d2152865289c87713efc01612f8fbe07d9059422e92a45a84650bacd2e34da07e37e82ea32150439ed95892c2df9e4228ae62c290412f0cdb22f0508b3538cf27e74f53554959a3d4958941cde7e75684b27d5416772a9072198816541cc1661e5854a9a48ece3c74acba07a695287d6da3ce96e11ccdf8e1cc9ef911acaca7b6846a7e4416705984fe41c407328780727b650737258167005907216b85a23fe82120828fbe15284be2e0816621090664c8907734ea345059c0163258c2268a945e41da06a059a20a90fa2b240250778d18fb79c4a41e0b6876d25de8d23ed874a25d8b5a6998ca236fa3dd41ccc123fe4e4b3929da541bd8326198f5261c506760c98663d09879418ce4e9af505b4168d3a283505b283958a49aa3469ed4feb2d4a6b93f9ddae76484b272b4fdf7c1a00e0fb9e853f3cc2e030c0c26ce4f9724293113cdcc6e9884583160a3827c691c9048c1228804ef79a482ce0e6857a88040a30289e4670d84067e44a03280a44d2eacbaa3bd40c331b9b9e03180c13bac58284f47ef15787ed3abdece5834e3f0328941367ce0e54441d32e08cd5058d60a05881d276d4d8739da595349c53e7414d231569561317cc625894bab0769d560709dc9076c1ee0769cad2bbc0aa02c451314494fd295c0626ee43f70799d250fcdb6a0fd83f27174a1f01c8baa79145e302685e1250cd9e72b81d26ed492f85c85a51f1c7c63b648cf38f9ced22eda9a6a28f3a6a847ef3ba99611f1caea900474b6a89a0a3d09a8916fcaee91940c30309c85149e5e216f44c32d5a751057c74a38384c1005c15e005841e80a8526057800a0058c5e1f1908e1fb859a1938d211fbc00a81a858e160cc7a98c85820f547c71f1a8a216687ee4188375149c016149885319885ad1fbcb761f08ece3f64527005815e00285ae14985163f78fcd1b7d36e7c6a40d160c02e84b8d85149d05a00244c33b38f1906cdc2a71884c26ed415f80a815e0028c5e21481b1057c5260028c5e06c8016057908e160859a1678d0a985a69a85f8d8284f813e200a3e23188c964968945160c5260578676149800a31781b2005815e423858285f8d8637d97962baa7d5160cd020028d7a04f8c62325879619e9cba0bf85e6125a2a297845270028c5e06c8852057866a00280164238bb623388421498216287906a22e98f9149c00a31781b2057908e81a8df614997623c68a563614527057800a31781b2005908e2108c963938e5e31885a22ed88ce81a8df61fb8d023c3858211ea12e1b78bae30a8525160c8423178d023258c6235f8bb674f9f42361821e00797968b2892e2b885822998f361898bae7c09cee4a69e01233c15e005866a16b45dba3685da52f415f0028c5e06c815e214cb567ec85bf5e58d85057c01600287c616f859a42383760dc82fe05793520b192863fa415f00287c600585be48e81b2166908ea33815e0dd837232591de30a85820339eeea518fe516fc00a1f18c5e06c883a418a6169a689420dd846e1d08eae35941b306c858e00285be349923a06c908e04f801616687ce18d88ce1e5867a19382fe0a693520ee88523e58eea7bc48cf00285be349923a06c908e04f801616687ce18d879619e864e969829a0ee88527bc88ce5964d2716f800a31781b2423801620e89424298d6a18d85561e58d2535acdf633945bf00281b242385bd06cc00a31780161f181b248e908e0dda8ce11b9f1a0a683ba1e59f0635a9ef21579da506cc00a1f18c5e20e8942418837611ba382a2f81b1418e8822d69b15416d08e0dd504f53090230d595d53facfea3fbd6de5b28f465b64feb0ab83629454fe75b6a5163d196dd3f7c63a98c4fdb7c696f933ecc7a7b4a6320f5874a38380c63c68b0a33e90713f3c3761e58c893f0e136a32986d3efdefa7d485428004fb751793f23d094893e5df067a183ea7194f4f51f945e3d393f13e1cb56a214c9f70a8c9e7194f3776483ea7694f131f687d60068bba0f54ef77169bb60739bc9362cd8a8039dce1579fd1381cef67f9882e715453b14e8e053bdc8222099c5d3abc55234948bb3aba2be38f83ee22e9e813abe00a22e9d59392ddce0fb9d9138fdcc60fb9d59335dffa79e840671645473358f123d38f3661b453b1519da614e9dad151c5521519ec9)) (q (ReplayFast.packedGroup 6 0x36f81e104dcdf633a8c62876940a35f8ab224fa33204d88760cb9fba0b041fb045a6e619a8465009cd4226f8d3a37d85da52f848a6f387ae85b8db2009a075078d07e5ac413f7529a666a2895a6ad4117131854a0788062005811616984f213e81fa24b9d8a11b83722338c961e5813d07ec016078854a04585a6131810a0188cea161837a13e8d4664ca9a6485811e07e458700581e215284c60429bd20dec79637da2b23c6411713180160788592354806233a8d4a2ee9406226810a20e8c3a19d846e15283720458b5659c41172dd8936238837a045a61629299f1152c01601881e21668746131c1e2042879600141e3198810a01880161969d8a80a846a861874e19781e1122cdf689b410b042866a12243c30e188868e98ad21d9437b0f08379122c10a196a8d10f0cdea12c81c676b437b73b9b1e72b811634941677fe9c5a20a9fe1042c166042866241941e31b69865042c1e2042816611a86624aba0690bae306275a075042c16600581e204282ea082866241985a213e8c950bac85205941fb325a171042c16619881e20598062005a06a31c810a419a06a33a8c960858d8235e88023ed8945042d06616c904213e8109078c01670b8061059c0160189d8a0b3816680a8469059c2ce0dda8d27628cea059859a3608d7a2009de2263889a251820a87aa0fe32541670b3a8d2762839a16984f213e879632588ce9a4813f14e81ae07d98f9042ce4a07188cd01cc07207e813d01fc7b21eda44501cc1e272b4063005810a01881668e09112042801633d806201f81668e0848a0e18ef241d8a560f0807e295810a018801633d81668e0848a13d807211a981d01cc07e2958ef2042801633d8062059a38212284f60e1854a90f8cae125981e00b801e01c867a046416701887c22dd810a005816613d86ae36a8b521a7416701880160428386059813a84a91123a3a43e3048465059c06201f801604282ea059858e11941670f88ef233d83868389076899883a43b81650bac07e01880160428cf60ba8842119846a8b4a9a50bac07e018a442161846a41b41674cf8c320de8e1e131414733d8386899a86a444413f76d81ce7e3407f01880160428cf613c807e4c2a382124814293c8fb901fc0160428cf601884f21f08b769ce8e8e35a9a5e2d68465018c016042806230e807e1968165018c07e1968016042813e05182ea11a807e61982ce19e95ee018858a0d391128b99705162c46a0d894f5018c46a1a3849a1de858a1d28062607413f01f865a04f469f33d8c9e46d413f005810a33d9bbe05182ea11a88a60b3807e005810a0e18cf64cb813e19e8bc21a3883a0de8dfa2fc8c8608687fa1a748a70ba82ce01f80160428cf619e94f66ef816272ea12901fc1460ba810aa34866a01f47339c491110ded33e2fd8c3213187320de9eda7e69db60278d210dec4ca24941e374981e2755407f81a8016419846a0fc84f601f83790bac146042801679882ea2298daa81a859e04f86363f78c661e59da61fb9ef10bac2ea1aa88a7042801613c8e010bac10a0059e6213c814633d838616ca8d281a90421138bc23bc80162ea8b0a34d88de0baa07e37e8e52a378c8620089b91dcc02e935474b11a9eda7918c9a7e447337499cee2ff9cad1a7cad684a445b24a88a5111cb5a507414704280160518c22111816713d8cf68d54147059845a05180161d2869e35086ab19883751a7c01604281661d286aa3088cf635187721cc869e21b89ae083a1d631a8e4e7e2469f0058c220428cf60e184be37e867a3938916328869e2fc473341aa81e1cc4773059906a1d286aa63086621ccc2ce22e87721cc88b6a3f4147059845a0058c220428cf63538d4a2d486aa059874a20e8ca66c4838625da12a05181427138aca328867a2b54acb2b28cc925dcbd6003a29233046ab0598016308810a33d845613c9c8e3528b521aa82166c58d0a88588ee70288623708cc91aac10a059801613c845616941fb07e81ca772469f1e9822644486aa1a789d5162dd267589cee1dc858a72b474b059845a25d816681a80163ab8d4241a810a13c8c22419a8fe1dc874a21b89ae0838cc231a89523edcb0e907474b1cc88b61d24977059a06a0058eae350810a13c8c2233d98c212f904225d8732116906525dc74a81a897a25d4eaf005810a81a8e0333d8cab907a712a04491708982fe02990c91dcdd2673b83e67314167059891619d877201c8166418813d329db3e6d784ca6c74917245810a0058c221dc816601c90663298e4e81a83865204773042801633d816613c8c224188d49059e8d205980721dc4c9f3a09a5d059c376a348016308810a33d838613c9e627238ef22d48c9e2348166167a6926c5a12a3a0814245189ba32aa2366d39b8a1569b2d059cc9e33289a20594c9f2ea821e0e642073278e027e382067164e0307b81fa70d4c9f74982066ed441701f8ead0fcc3f21059ed931cc4fa30e83b237180868d64c1341d89b787493f9105c3f2) (ReplayFast.packedGroup 6 0x5bd410b9648109105ce7238644138eca071077c1dea609bc5077c1fe07781f26ea44031c987225ce43df03696310e0d732555437b86781090cbe69a96b42eb379a3390b1d61627195b5096c2a21d9416705996d9091c34a5fe41fb57589c65b6418f07e818e57541fb0d2835253041e30d297f1074c34a5fd418f0d2835e539416757a95d5051d7f60929a9d048cb326a0411f2d0a0722908b95042cb2ea1740a3531949d01ccb2e3688a76859406329d8eb5002c01600240271f983c5005c0620098072005820a108811e16b4017005811e018802681a810a7b4814698b401704780a2018802601c947a02e8382005810a7b4a15e16b85a21008bd632082123508166419a9c233581d204f9a66063825a8eb8e05047c026018810a18ea62d042c2c601c40a301880720058c3a13e840e6d540730188026005810a028a15e83a8bba2f5812207880727b4811d01cc062042802600580a20488072078e15e31f80ba6e79ed21058466059c402a3440a301880260429ed298b80a2051c62232240a30188026028810a98b81461919391028c06204280267b4840202e9b9e051a02a0289065051c062009810a048d07a1e9410b051812200980620059caa444810a1198376280a381051c41201841373818165048c06200980ba19483de2f58bce2eea44e19d8412005810a047e06a352814613f410b0188026104801601cc73272a40270188072009810a10885ae0098062042842204d86de0788375042c1360098072018810a944a40e31e8c8207e811e645939204887c2a1d9cba67da909047c1fa0188026042a51231f8c8231e80ae6e7a40e04d807219584160479cba2ac9caaa1d86221518246184848a03a41fb0188026042a51231ea40e04d80727c681e20ef8fc2133857a2d141e3193a40d04dc062009813610880ae903807216b864a043807a8224137018802602b80720058136042a5126e78c7a10082ce3bda6920de81f904dc06200980ae01c8016042a51283aa40e6e78c7a320865611f8622187811e72e810e2ac9caa125808284a98261ae9f9e21c410b018842a009c1e204d810a0098072018801616984f20ba909e32242eb18d87ce38f8cc5078c136042802601c806211a832e1608122058951904dc02601c84c6042806298c807204d864e16b4137042806298c80261938469042c062107816200980722838162009807219d8371009c02601c806204289423d4839a8a99511042c062107802601c80620e08016058951a3d4839a930810a3bc812241d91b5042c06200980720588f520e6a2a693089ca1049ca9009c072018866200985ae0baa2c65ca8401009c66201c80620e0801610b802601f8baa410a44233a8c7a35f81e204d8109009c42e018841e198807201883820058162410a44233a8c7a35f80262f0851a72a8c3a49b933510bc42e01844c7250837103ac62a03a448b59d9b5d11fc66e211446b01c816228343f322a81550cbc1621f342eb058904104dcdbe41f410b042894501cc2ea01c8062005832e04d846a42285a23fe840213c84fa0fc884218891769038dda1018cc511ac7c22dd859a7c68fda10083d22ba8b122eea43504dc32e0ba8ef201c8062005846aa34a06a41985a23fe84f213e8d4234c813637683f21018cc6191a40d04ddb3a187813511ac32e0ba8072018801616687961989c720b3a69211aa62a362446b18e8d950fcde86764854e78a432f0ba8072018832e3fe81220fc8c8a100846635a862211f4403367a0e10fcc01601c82ea0cb8ffa048837a33d8ef20188382a34a06a41981fa31b8c226cea57a8c1861e37c432f0ba8072018832e7c69e210cbc2ea01c8062005832e0b3a692048837a0dd8f3607e437b33d84f630ea35507ec0a2903862217181fa76d8402773432f1939e2104dc38231b8c2282e813635342eb0188c7a0058cea01c82ea35e832e98c8e0e5ca8f1a39d8646119432f31e8cea35ea632501859a8a98cfa2638d510bac06201c801633a82ea31e8d7e944a4550bac2ea72a8c3a33a9d4231ea6321749b510bacc7a3ba407301c82c7107806101cc07201842739069a2107ec1fa7e687ee7e141fb14d852e7f6413737e8dbe0ba411788389ad042ca3a2969c0501cc42a086406304581fa09c806216b8379018c27204581fa16b806200581fa8768cea9b9a9a63188c22045827228384663d3810a01c8d7e24d8c0a2268bea04d98b101cc07221b816109cc32e0de81be07e81169b988420428b7601880164da85a213c84fa32588ce085820a63e853a37a93ea7838e4a2e08f0e0fb812a0bf9a2a09c807a0b19ef65b2a55e30d8a9a0d28b160b6a1150dec10a045a6e61198df607e8842005846a0fc8daa10580a614493690cbc10a045a6e61198df607e8f4e2dd80160188cea3088c62a69a1da50289a22ac832e5018c0a1fda0a68cc8bea3a1820a62c887639386260eb86a2881432f018801607ea1da33aa6e6a698c6235fa5c6218a1ed078c07e35fa2fa))) (q (q (ReplayFast.packedGroup 6 0x211a5fe6be438b033a26203388420e280cea50877a1b5438b033a262033a942871826a1dea3861ce859a0bf824217da70e95c8d0e969874e0dd81960e2a5466a0473b1ce80cea50877a20088433caa9460dd480306595760d89a891cec0cea50865e1de8fee21d40cf18e80cd1b5c1966a746c30d197851a5c196675446f11b88a6231446f53286965b443730d894e5033e782197865a0dc80ce11b82fe7d196da1b5a4f61b099b11b5d6da94a9ade1b0c242481922261c9ad269a83de6a644cf2d589a203e43bf0ef97f111bc0ce5fc80ce19783bf56682cf0d196d9033c0ce0bf85f69c3859a13f8cf609a846e0b383726b842cf0b382990e2da829fb99750b3c0ce0bf85f69c3859a13f8cf60dc82ce09a846e5f842cf197865a0dc80ce7d182fe090838a0a18de62da82ce6199862837920620598450b3c0ce0bf85f69c3859a13f8cf6090837209a83be0b3846f2d092f10b3dac692d846e0b391350efc3720339f460bf8242951824a6a092226b1438b37983be95195ce5ae824a4889a81033c29a0e2837219784ce5fd8f2a19694e65f597e25c195d60338da22d0a2e22e7a36a11d8866333a82a72644cf0e2865e0dc8de6133a80e0e282fe090865e0dc8de61338f2a9f7828a2da8de6368a50a205a36a60a45bb55d956632480da16e44cf19682fe09096de0efcf2a5af8da22cb96ca57ba31e8da88010e2c29a197838a0bf82420ef438b0e282fe0908346561a546567438b0bf82420e2437319783725fc834e5b643732df865e09a83720bf824217da70e1338f4622e8fed133cd0e13386c21b5976a9fb97591b5d64e39b834e705963d1b0d6360d39751133c38a0d383bf5fda5465f5438b5b7a5465af43732df838a3d18fee0dc83465fd438b534838a953835622994c90e2c38a5a194dd0e2d68679642cf42a965509ae71209a429f28796c90a4c29e0a495c292c42c33788f2e93b426b49582690a7c2926ff83e6708429371095c2797426b19882ce871873e196829e88aa7360a4a3862219f462f18bea00393264ea92b2519938e09a8dde0af83ba49982c20339c1d0b3c63a19884ce196859a788a5e22d38b1a2ba82fe09082e693c82921a1877a54f838a19785e617d85fe38ba2a21b0850e1b98d0e23388c20ef82ce6a49aea0dd82490b3c49a21086763a986d6433a0f20b38f2e66c9aca2848e790b3d9b66bba3f66b38de68c782ce7b98af273d44cf19888fe1ce87421b9a5e22d58b4e0a4865a0e288ce0ef865e230a53e1338841233d7e65fb97ea3e697d1230d6ce5b488c25ae4843461884223349175b395d2092969d23fe5e24f0a2a1233d9b23e699a50e2cfc20e243bf65383bea5744cf0d184cd231e53e5fa48c33e696d50e2ca965c042930a4838a54f88c2221a4a20d89275230e7364b288850e2c6622308292196a1c654fa736221a4a24e39be20d8924e49f838a49c48c30a4953e198a1c69cda386221938e4b392aa4a5872e3e692c5221c73e08d82fd0a4c63a221829222ec34e5fd48a70d3a549221c29219796dd1a5c356577429319882910b3df2613d9e190a4c2920b3a5e20c093c26fea2a21b9834e5db975a3e697650b3c65a0a482fe0c093c20909bfa1a582ce0d3970a95196fd1a5c886229834e1a548a70d3974a2119801221cf460d3a5465f7838a5cf429319682fe97882422d3865e4f09bfa8a882921b988865929652406963d221c88695195f2576962e21096e9221d5ce5b195e6210962121dc1965a848533788e6a3cb8da2599a4d9211ce7a1cb90ba8ea48430a291d68a0438b39e872e42c922e730403f011802e007803e0e2481f4ed90450e2c38a36d480332496911fecc9267440331fe97f9008c03200847fb3ce97f11fbd7f63cc97f91a5d7fe3d186951f9ce5646446a31a896a10a4cb7ea408291161c75a0cbceee0cba9b10d0c342161448b12296d916ecb2a16e458325685811f3c3ee326441b1068fcd1f0c07e976453b256853901ccf2e01c474b0159a791cccbfa83d40b702d88fd1c8c3fa40046df0fe8fc51b6df3a81246bb94ca80643546a325796b51a3c59a1678e950a7e62e0f3829e33f40170059fa119dcf2a00545cf29c85cd192c72639a8b2e173c28a37b89c22d985d217346371cba189189c28e50644031bd8401174c28a27082d629c87ea455916640a890ea2e425b827825a96945c7171836617445c71719681184cf3201c45930b58591176c2b68888b85174c36255645c70da94c916cd6d20d79591161e61688f8a62339416f1c582d605b858620745931c7881d163c71e58a458b332883a540931a8b54587409a8b9160c7be29c87ea323453b1ef8b2a14e457b9858ce1153cd1a231454b91e8a29151d9826f0453b1fa91f514dc88e25688c1146cf2e6a745135fc97f63cb97f9131cda22cba4da484a5cd122d6de3cb96e105dcde205d41232cb812110bc42e5b941fb07e96dd078c1e25b6447f1c3a49111ac9a623c442f577824a5aa442b60d8a8a) (ReplayFast.packedGroup 6 0x62d9f467bb810a20e825e0af831a08a8da24d7a5fe0c7431b4d1a5fe0c642bf04295fe4d0834e97f9715097deee0af825d0c7e50e042431b04296020d397190afc10a1ed800e4a3a1fa4b5425f0979f4697f972105cc1be7bb8172042961e0d383665cb82be627988e1968e950bbdeee042866228542eb4b481090b1cb562688eb20bb82fd0afc1724d9936254587e65cb417305c8875067ca829bd41730bf826e0af819e8639eee0b98172627810a29b883a0d9836a4a3928a57d94a21c08dee8339f1609ea4f2221a1be0629602255895e1f09605067deee0678172627a66e04242bf7bb819e05c989e042a66e7c5817262782c61bd82be04286ca8a391290b1c172627810a620819e5c481723b998550afc19e05c989e3b9810a0d982be5c495fa19586250afce727bb810a05c989e0da83660678a6e2c78ee64a3928a56d94a20b69f461f9a4f257d941a5809972297a3b225789562289605067c1720ee989d05cc19e1908171067c19e097d8c6042419f05ca1c65c8417320e829a05c917a86e831e067a71263341a30d8950d05cc19e7ec810a05c8362543810a05c834e0678a6e042883a5c898a60af82c505cc19e05c81a2584810a29b89da20e98a25439fb209798a60b1e7ae62b425f0978101068c10a0d597229cd9611067c19e0a6810a29b8b1e2708b5e20e8dee06898968bb871a48da5b22578252629a9425c841a30428a6e2c7883a0688b8645ea1ba8bb9895068c1720428b1e2708b5e20e8956628989662ba2ee1fd922a06882c65c841a339c8dee068419f625829a37b810a29b8b1e20e871a96c819e25b950d094d0320a282d60c98906454419f067950d068c28a0b5831a248419f04283620679eee581419f0428b1e29b8dee20e871a96c897a0d8835605c82ea2d58472829934e4d5972258481a2067825111cdeee57f42eb7bb96010b1c68e97042c30bfa17a87b417305c82420b0972220e810a916a94262942c304282c205cc17263282ea0b197210bac10a2c7883a29b817263282ea62989722e1917a86e98ee96698ce0c7e32a62142eb0b1a43a5c842c7042834e19e961105cc2fe04281725c882c309898c505cdf1605c97220b182420b042c70428b7e1de883a065a43a6294173368810a2df877a20e81966298b56385880e29b8172090a552625834e388961219c931905ccda23788a6e2c789c22d7a51e4068e668e2831e2069135042d8ba05c82ea62782c621d82fe090810a40698861cd872e63b97210b1c2fe62e82ea627a19a0b1826258542c762e82ea627a19a0b197260d1847262e82ea865989d11cd8ba211950d0bac2ea0eedeee69542eb86498b90b1e26262e410b63498ba0ba989e0428f62898a98a05c410b62e8b4287082ea62798ba05c883a0b183ba5c98876042970e379a54668482429b89711042c17221d883a84b97121b28e6e042863e6028c9254043bb6c098b90b1c2c60ba98d50b1c2ea62798ba0ee9eee2d08172a0282c50eedeee2d08172161a93a57e95f6982a80a62da42258542eb62e81722298e6ea2a98b62cb8f6a7c39502884a19a7bb883a05782ea56d901658595f62da824a0b587163799602958898a528847258142eb62e8f6a8daa8aa62da21286682ea5c983ba62aa3ae19685890eee56284e42eb62e8f6a057a21220e82ea5c3824a622a56253e42eb62e8172a2a98b63688f6a4468a3e2d0883a5e9a54647a824242a83062c48f1a1b982ea62183ba1969809229d8ba2d0a78662547e77d1a0ce0a8a29a8d242931f98291221cb269e248779e098b5219cd0e9e584c26a048472d0a8e90e3c38e720919a6fc48432109ca613a9d9d210c4e21379cb1200c4ea7ea479b12e9f2d1dac8765b6474f652829a2119865133dcca133473b1eba1ee00341bb086822e24c81b91b5cf2a4bf8d11197cb3e4878b9a26c45db89c94e5174e30290745bb86893b68aa459b5b8901a5af45477bb8373945904e0d383710bbc2428ad426b7bb96c907adeee53041d74ad854607581ea72d40f303ca7b1033e56e566403303382fea0d80320bf80ce09a8ec6180a70d09ac0ce00ca41e2c48afa2c182fe1668b5a09aa30217d978213f4033033a27200c40d72c88b1e6a04033198865a19780ce17480d600ca71e891921e3dd8aa621984761e68cce53982ee71e97b25f087be5f5403303597e21ce85d2035865e00c877a93e829f06597c1035c5d219780ce16e829e9c7a2464878f762a9886611da7c6033879a0b383465a896be5a480d632496990a7c65e1ce85ba174835617683460a745bb19780ce1b58b7e9c7a2464878f7617495862a9886625584761e6959a53d94c255d85ba559824a38780da5a646d71ce865e1748a521b5958d174c0ce3509c3e93ca08a1e885d11cee82e03346d70e6876a53845d38c0860214344731748471176c34624540cf19880cd0e2cb262a185d9033c0ce898838a19698720e29af603388420339f46197838a63b94725b694766b78362656959a)) (q (ReplayFast.packedGroup 6 0x78d9d9a7ad81327aa44ab1fe99ed0c7cc420c784e213a9cd1127cf0a4ee447300c90d6042440310091ce5eb4413003841110cde3e1379d1d0e0c38212ba2f50e0de8e12e9ce50dec37a7a39ce613a9ec10dec37a10ca01d0dec4e21379d850c7deae1379d750c6c82a1b742cb91c96c90afc42603042ab1fb834e91c411f446851e19741136bd86ce0b999ed035df3674584d27d540a30e1837ea00a532042407f140849e042404b2eea5ed011c00e0e1a4d100ece82a22402b1379e35003e78212d80d600382be3d29475003c2ca003807e011a576923802a00e8b4234581122f18bd612d8cba0358bea0288dde1eba062728a04e20a82aa4984047011807e2f180a22f8831e351404701f84b60038be2011a6ea9c089922d284be347811d011c07e35d8bc60039162505807e35d80d61de80a212d8f8250b8f2a82f804603593d21b28bea12d8bc60288dde1eb94520b28755011c07e2df80a212d802a012804600e949250c824a8989305035c2be0b280d60c6942e01f80a20038be22f18b3a35d898a3528032850431b01f831e0c680d601f8bea12d8bc60288dde2f893e235180323da9e16819431b0358f2a50b868e01f40d722a93fa2f180a22f88d462fa84b6377804600c810a785848e8069f7e12e9d8101fc07e4fe82be2f88bd60e08d7a12d807e0288f922f1831a35194620de8a82035a9162fa8dde00387ae27194520b2942e4bfa04e81988b22e1a05645f8936867a32e63793d10e0cef212d80a20038382066a98d0e0e366518437b12d94750c6c4b600a87b62d5862691489560b2947612d80a201fa91651880d62a08b8645fa0ae86793fa521945250598de3ea9bde4f440d70288b1e2c9945501fd46201f80322f88bc60288d4a00a8046123867a0ee407f00c8be22f180a235282be03584b601f8f7e0de9e160c6437b2f88bc6028a4110b2c0a212d932a51d407f00c8be22f180a235282be035810a12d807e23a93fe255947651493d29a78e6e1b3837a45f407f00c8be22f180a235282be0359e160c682ca01f84be9a687a20ee42cb00c80462f88bc60288d4a14189be03580322f88bc60288d4a00a82be785831a12d87ae2f5879e11c83b232f82ca96aa6fa81c85090c6c0320428be20119d8680784ba1239f810afc0a2521410305394cd035c0a2518948612d8f4651d40a3035a272028881d035c02a2f88bc61ce80d600c8d4e1968671035c73a3a68b5a89c80a215c800e00a831a04084aa70682be0e080d689c80a215c84b64c092e24b6930e4ba92e69ee8e721bd8da512ac4b63eb8f8d0c6c73a89c80a215c8fae4b082be0e089e90aac35e4a840a302882aa15c800e00a9e4e0c6873a0af83824b892ee4ba83664a081029e392e50e0c4b62a2902d0c6ce760038b7227387b62d68b1679380a20aa802a00e831a1af92dd0bac4aa8d342bf12d946617792f5028c2aa15c8b7e0039e4e3d6a48e95d85ba4b08b3e39d8eda2f88bc6353849a1b5802a00e81123a68bd612d8cba3a787ae01184960af93b602884fa16b83e20e082ea71b9c7e7279bfe300835e1b842eb0e080d20ba438312d863e0e040a32f88bc6353802a00e811212d81d613f9c42028a39a37f8a2516ec00e2fa87b22f1a3ce16ea0c50aacf5e19580069d0a2a63d7803212d800e2dc87ae1ed8be21ec8bc69298516353a1ee2d293b626189527bb8d922af82a91b5cb3e34545733ca84b600387ae2f88bee2f58bc615c947650ba1ee49b868e5188f3a5239e4e0d586d51a3d75600346570038be22f180327c3898a353997e8a1457322a85723ca800e51894522cf8d1650587be2f18bd612d8cba51d8f2a00387ae00a803a95da48e49b81124b080d271e934a196835e4fe45733ca84b62f88bc62df89b651d80323ce8d4e145948d12ddeee12d86564fea3c651844b715c873a2f88bc600c8d4e00a84b619ec59e19cc3b211c465715c800e2668fae3d8a8a5162ca7e97e4573195858a7bb85724a79242898836a4ac46571629eee15ca3ba4a7458b1628b42a02858a2d0800e2dc86560b6a1769788bb1195c57259b835e18fc34a491462700387ae1ed8b563e7458b15c9eee162a2c2497458b15c835e8bc45738669eee4b094620d8926d142de12491891a4a044b700c8be201184b6141c48e0ee44b79b080322f88bc635244ab6c89f3e75144732f88046123825d0eec4aa14181090c7c00e1eb87b64ec431b0c692460da92f50c6e30a89642ef1e286750bad3de0d492e50afd38e36b8032042857249b425f14284b6042422b08a9736641870e63c422b08a8706673422b5e2870a5dc41a31bc86ee5d341732a0a4f20bf82428e2a4162558d0e16f410b04281720689eee58441730bb9eee042817208a989e0d9835a4a3928a58595b6161a33e8e1a95257e95f662da422633422b05ca82e9e098ce05c9f460bb9eee042883a62d825e08a873a93c9fb297f82fe0c782428e2895616f8d0e7058e6e625425f7bb82ea196863a4cc422b) (ReplayFast.packedGroup 6 0x5c86ce6799fb26a286061de81966b7a17e6b9866a1d3417318d97e209a9eee5b2867a6b8803219d8172343a4ba1309fb22d59ab66798eb2a6e98be1ee9a662a386866b7800a3d99ae619285b51a1c67a6b88de638a869505cc67618d97e209a867a6b886866a29fb293c99e60bf8b1239b824205c9ae61a39ade70586979e09ac51a3c0323d98df63c58746807417309a867a6b88ee68a0817248a9ade8678a0693f8b2e6b1468719d867a6b8826a00c877a22a81963549ade1778f666b9a37694b463709a867a6b880321de82da93c994a6a28d5292e868619d85de18d81966b98f666b7468709a867a6b88032042945e1b399e67d1873e064463719d863694b467b2d6a1c25f8a6e619e9a8a09a8f2a3dca4e919edfb219e826a00c810a19685d2a0c86b919ec26a158c2fe1e885fe3fa426b09a868e158460f7768f0a770456389c97e109ac26a6b89a2a1af829a0a185621a1834a5f8860e19e810a0e982da68a835e8cda4f25629ac66a282fe165824295c821a032810658c9a65183da2a1b286760d297e20b6829a1b582860ab867a517835e8cd958a6b1a0ce0bfa46e5a28a7a0f3824209e87927c29cee04990e61a08e5617d90127bf9e0218b82b516dca066b1456368aa4ca1a59ae6679994a3a386be0a686d61d6a9b24d6845e16d86e237d866a3c9a46e5a28d5e183908215846e367986964539ae51b5da2a1be99491afc6966b99a2a0d2a33e5f846977bb96ca3b9867a0429a2a517834a0d79f465f8958a0b6800e0bfa0ce0c2827a06283c26d8467b68a867a6b886d21a5849a0028f927ec9a2aa198d5292e9f9619a85a119ec69619e9a2a5f8a27aa12467b68a945e9cf850a19e96c91a5da2a126a866652945e67984621b1868e5f88b7a0b686962d6850a16a9b5e78e9f291a5c49a68aa86665299e61bb86c61a397e26b886760b68792438a19e855a4f26a2468f68a834a09a467b0d7958919ce2fe042465f0d297b1195dad209297d518fdef27149fca7f499ba7f5463b0508309184c61213484a26eb4627a019b19184dbb212e9c25174c0320bf826e18083b230e85d1177c67680745bb340829d003c00e1f94583003a5f50f0c00e0f0427b003827915cc00e258451f0039a7d03dc00e03d451b003a3b1142c00ea5443a300383a108dc00e08d40fb00380f9141c00e374439700383950bdc00e0bd4193003819113ec00e32c44eb003a489138c00e37244df003a265131c00e82d43df003a07d0a7c00e2fc404f003804d05cc17238580622d5a1c20dd829d044c112a50811205c8f3a0a781710e0c3827d89d221379e410a7dfb200c810a93c82fe2c18afa0b8805218e85f642b877694c87a20e09f6d05cc0627bb81726bc96eea50a53505cdeee01881725b58a927eca7be00c810a67a86ce9e082fe19d9ace0908da22cb913d05cdeee00c810a05c9fb25988e6e1b3a7820bf96c6090a30d05cc34e7ec8b563d1a782870978a5f78e6e3688171044c00e0188032042811250d9aaa6a58f460a797ca871999e3799f468e181926a0873e67686ce131429f0189a967bb834e5ab41136a780626a28062044829e0038f2e00c810a1de9f468e19a8218486ce50a86961cf81910a7cf2e1de829d044c34e7bb96a1018e262481a19a21190ea2db8b7e7bb80320188b6204497b26989a725a49a6a694824a0a089c229e8de22ca888e3ca8f2e4469a6e28da3ea674872639c82d62b68e36459903648a8911044c0622d8a26243a9206211a3ae2d0a19a2db9eee00c83de6be96da6a697f26b48a8e2ca888e1ef89c2044a2463dd865a28d98728fa80da67b991e39c82d68c541136a6895a6b480320428d526bd84e234681128978ba50f7c062898884643a8b7e7bb99e20f784ea255895a7c396a23ca85050f7c0320428b7e43a884689899e20f780626bf9a9e0518582358995d13ac0320428b7e43a884689899e20f780621fa812236884ea6a897c21468e6a664992d13ac88e4e887be346a3bd0f7dad66a09ada3cb84f9018c0620f7a2625f343df211a19a13a806269d90ea6ac9eee5ad8282196985a9d683dd018c84686684ea0188b4243a8b7e7bb8032042899a7baa5764878f2a05985066bd9afa0449a9a5fc9ad20c1824218ea6a69408299141c032042814613e9a826a897c2140cda239a863a442829913ec24a5f58e325fe44eb4818b7e6969a6a6949eea95d97b23ca8249018c06213a899a196985913ac06243a9206211a3ae8668032042a3924879f0e2908d523ca84e213aa79e28c98ee6ac9abe090a54513ac03204290ea211a19a481a3ae4878d521389f0e3ca8b7e19684bf7599851018d0ea48188468eba19a0f88cca12f899a01844bf6ac9a766ae87be3249fe5018d20686683e233290ea211a3ae2df8032042921e7c38d523ca84be7ba84e2324814601897aa80244e36bd9a9a6b487be3469fe9018cd5232481468028122018886512fdab26b09a766ae9abe2ca8d1a21444b76bd8c9269b4133)))) (q (q (q (ReplayFast.packedGroup 6 0x1268ca91a3cd860424687126a4b9014c49a014467b126a435192c49a84a46371269b15186c49a77845eb126a23d176dc3e04245cf126a999172c49a87945b7126967116ac49aa0145a71268745168c49a47c459b58e8109165c49a8f5456f1268d05153c49aa22454b1268d09144c49a15b450f12691f9140c49a46d44ff126a77113dc49a98544f3126a69913bc49a6ef4493126a0fd123c49a83b448b13d8109121c4ee042448313c810911ec48204243a70e981090ecc49a0ec441712685a10efc49a169433712684850c9c49a16a42cf1268d510a1c49a3554283126849109ac49a12342671438109091c4fe04242371268d4907ac59604241e311e810906dc06205c807206d8f2a869a2625fc97a23cf97f906dcf2a06d9a42923834a5b841b706d95521ac8f3e85d959906dcf2a8698846481a60a95d85ca2d08f2a2e789568a182fe65f824234381763cf9a9a69a9ad22e99ab905dda0a67f9a1a2e99a2101cc06205c80722aa81767bb8b42211920685da39226681e26909a0a67f9a3e686a2622cc8e6a8a1a5e20bf82d2659824206d91369a98a0668841e305d8aaa8e4899a255a17648181ea5b896de5a496b639a81e21fa999258a41eb07aa26209141eb05d834a078caaa8e4899a48188462d0a26297897b25f397c25e184165d141b786e8a2105dd552053deee051e2620634103554834a0474073018817201c81027bb9552530834a28294e5040c07205c80622cfa0d2211810268e9afa69a9a9a2d981465fca2869c482fe0b499ee0908e720d296daa4c82662669ad26ae89c22ca9d95051d4721424103040a2722a296465e88de221197c22cfa0d25ec92fa0e58eb29da97ce2b39745040ca8a2118b3e8348b9e95da26225597b25e897c25f397fa1fa8de23be974501cc06205c8f8201c959e6bda562898814501ccf8201c814e0408a8a89897f9053da3a7bba2620784103378a5669588a8a040a2625eca44a5f04103982a2625f540733e09552568959a378959aa61a60a28ca506561406305c8062866810201c95a203381ea5678172866959a0538d5a5618502047414f05c959e053a31a5598e6a255898a55f87ea89894e66649519053c172866959a55d824a047e2625394073040817286680723caa48e122a2620d1851101cc10205c811e053a2625fd97fa3788b4200c810a9e097d693b807209086ce9549785053e19a89897f1047c34605c811ea4c810286696da5b8814e5b7411f040834689f8172040811e0d1814e7bb96e1053c2fe090a782098859a1cd9629047e19a6bd9afa04799ee9d182cd047ce6a866895600c810a0b583465b682666b489c22cb811e69a899e2649a9a6ae814e153411f86682666b480320429a4a2cb8aae1c98e6a86a85ce48a9aba86783368559a99040c17286680629cca2720ef8172018a71289ca73204095361b0965d040c1728668f769c7921e891811e89c895629aa73205d823604081665b896be575898a89596b648a92321faa0ae44ba7e62b181b508dc1720478176018a71e487a24689c8a6a9cc95a2530958653989c23788b6605c824a0a0a25655d922e262a496455410305c811e05d83463dda36a9c78b4200c810a09aa1c28eb97c204097d505dcf768daa7322d0806255996920d1a1c25ec411f05c8f768daa73208d811e05d83465a4417705c811e08da71e9cca7ea05c811e08da73286682ce04782360d1811e05d921e2558f7600c82860424177047921e9cc96e25a8898a9c496b6597817658a41b706d8d9a9af41b79d689f1047c236487a24629a8a363dda36a9c7a732866806200c8b6e56894c256695865598de20a089c2152a3ea55d95362ca8e720b58726047913622ba6a5047cb6a3dd81b686e915e0c98efe222816a357811d152c9c20a08de22da8956262a71255f95361faa26a39c82d61c991563e8910640a922e0c98efe243915a15288160ac89e220d454b277883108dc062176921e2558f768daa71e2d08032042823687097c25f597b20a1c14e907997e232a6d108de2462908f768da921e9cca19a262a71209a96e25b6965e5a495d65ad823681c426b8918f769c4921e2628a6a290a36a9c7a19a09a97f26be9ad269a9aba67b98ee81c8b6627087ea0a18dee152861909ae2723dda712487898a8da97fa5ec97ce5e181765d1423705d861905cc26a05c829a19385b67bb96ca09a817263b97e20a0823619e9ae200c810a1de9ade0659a8a7ec99e60b5994a164871e43190320c9816a05e9ab6130898e1d1894916ddeee09a817263ba51508dc26a05c829a3ca867a1a1837684b80326b8810a67986ce19d417309a85b65f882da05c958a19e9ae200c810a0bfa4f26a28d5292e814e75786ce679873e08d45b77bb96ca942817316d826a00c867a6b8810a05c86ce67986365f8994a1ca864a1a1837617a9bf91a1c66209a464b09a817200c810a19e9ae21b399e67ec8d5292e85b63a9a0361d086a916dc26a7bb96ca00c810a19e9ae2) (ReplayFast.packedGroup 6 0x26ca0e60c7450f1529376143428733d8c3a0a145131289d35143c54a1539c8a0cd450b33d869500ac02a74544eb2108d65005c0162009d4512dcb5a00e8ed9104cf4228643df12d987501dc0769c242d70e182d50f0e53209143571318b15069c1a600c435300c83c103ec0a203e433307b8939099d0d609940a72ba8e11011c0a601140232168022201432f095826e01142d731885b90b2cfb21d242c37a782c280c42c7208806a30088b61ad40b34329cf202c42c37c487ce75b428b7f39bed094c15e05c423f2389c1107ec1727339a09065c1720d3800505bce567944167917853a4498ea219f415f0d98005051c5d608f8765044df8675384a67d2403f0df804e02388ed001c14600c967a0598b4205c819604496e200195d68cf829a58a8146833815e5b7803e5978e6e0598b4205c8b4e5af8a6e00c967a8908b565a88b1a2b9810a4ae82fe090a45a8c3827a5a496da0629b6287e96b69eb917e82ba19e27b8eba22f866a57b91ca8c4403f0598aea051800657581125b892ba1d6803e05ba0ce05ec27a0bf416f05181662d0817200c82c1059c00687095d5057c00689c95d5051c006575a26200195d605192ba14281125b8800657581469d0815e59e414700195d689896de05181125b8800657581661d6965e58a846259e85120b6810a2dd817219d800a3e48f020da94c293c96a20b3931e8289b7e7e59f5a5a4841617a89660cd850e0418cb62ef801e2a6a5a9059c14659e810a00195d604496e28cf832ea50829a59782ce4c786ea7f54147042800657581125b8877a8848676a508179042c00657581125b8814604296de1b386d2597967a1cf832d042c14600195d604496e29d0967a1b1810a597415f530836a05c414700195d6051a2725b7414700c967a00195d604496e24ae86ca597a9b21d681e27d18411001c14659ea74a051967a001831604496e22d0a80a07e414705194c20c5815e05b8b7e8668846059417b0b3931e1da8f66177416f00196de04496e205c816e5978e6e00c86ce9e082fe5af82428c396da3d98009057c16e59780065b780321b38146530815e0a68f2a58a85924319032a2e817a5ada57619d416f1de800604496e285f9fb286b8fee1da415f00196de193815e3fb877a1da9fb25978e6e05c8b2616382c5051c35605c8252051829a057c1125b88f6a057414704496e20d58172094803200196de2d0a786597816e58a400704496e200188125b6967a0518d5e0a294c20b2914205c42cb04496e220496da2d68f5aa23a4262e4a5769588d9a5af96925ad93f65a8428b00182530d49679051c1125b8800659e835a1858171001c1125b8a2a60a6828a930965e0b580061b9962a3d792ba929851630c8dba05181728da969248786162558d5e13aa5565ad41479df81125b88f5e145a4a630c88125b6962a8a9829a930965e00c8146168901e8388cf22968252a2e902a42c965619695ed094c16a05e89525ad414704496e24ae83969298dba3d7851630c8d9a93080322d68636597962a118a7fa5af80061b98e7634b83de137880a0bf8f1614782421808d5e5ada51e480817a1599135044c11259e82525758ee60b28b7e05142cb044967a094a74a5754253067825259782ca863829a58a811259e8f424ae850a5b7a32a48d918a39a87028339fb25a8858a83696925ad82fe82c82790b2c1120b0c19659e42537d1811259e819e3d0a9420b692ba094833215c8a5e0a8829a8bb9236462a3365af836a9a794c225588a21a84253a5096a2067811259e8f421bd8e7209496b68369629094c19e044967a0668195067e26205c41970da94c1044cee60b2a94257581129e096bd044cee601881965b786420b2a6c25b681120a683565308a1e597a2ee48aa0ae48d871a2a08de22d989c22c7819e09482c25ad411306596de9b0a1c604495d50b2c6620b24643065a7125b742cb0188b7e1de8a1e1da41970659fb20658ee60188f3200c965e0b2829a8bb922a430a942575859258a42cb5978ee606580623cc8b2639aa1c657587260b1e1c657580321b3a4f22c18afa0b8962a014859211890be7d29d06483a36245241973b980623cc8b7e1de86621da41470d481b5044c3165b681123ca81461de8a8a06341470448f2a5b68de205189da9f48ee659e80622df8b1e3df876a2d6a4aa59783561c9a5b289594c2255922a82b9f463ac82c691441135b68ee60b2967a0188b7e28781960d58062530a6e604442cb5b6877a3cf83522a294c1051cee60b28172018864259e81b606f81450b2c6ee0b29eee5af42cb1908ee628196da0b286e253042cb2df82ca4ae96de00395d62718a8a06581111bbdeee34f96bd1b8d0227bba1c60da9679189da0a0659a39126c49a189403b12680390eac49a0ea46bb1269ce1161c49a1ae410b126858500fc03e042403300c81090cbc49a0cb457b12685790d0c49a0d046d712691391a7c49a1a746c31268ce51afc49a99741a712681a50f0c3c20424697)) (q (ReplayFast.packedGroup 6 0x3329fea624a0090e4c5dea298b9e2cfa566958852614f8c3e30a8f12806a00a12ba0dd0ccc53a0389e8275782127ff820a71883921e8a00a105882e1019cfe0cc90490e4c53a0389e82106820a7189d5e015821206fa9227c083ea13b824620385e20e48fc914fc5de149a56295987d513bc4ee105a8261e88f7a177453b0389e820829c62757805608481be1149ffe802882e30187220acc41e7c040e31069d5e0849ffe0829c626c384867c084ee0268bbe0ac80e27fa84921998005038c2b201581be20980e23f290f2486a00a10f8591106c25e0849ffe0829c62106880e209882e7faa00a469852f0918525106dd5e7d6812e097820a71880560849ffe06f9b7e6e0852e14e9fea21e88b61069f020ac809a80b80e114ec212097808e3118eb22a688f61f242b30ac85f677b452f09781be14b9fea3e1a10d14bdd5e7d6812e0979ffe22d9e9a0bf8c16180a019149d20a177451f9588b3e877851e165450b14283c1144df3268744d717185b268c44d32d68f8912fd90a588836664f44ab6879a162579a810a2cc1e0a2444311084650d6dd4672d9d6e14b83221df97390a2c0660a2401307a80326048012969981a0d696f1126c6ce56b446330c82350edcb3e126423733d8235074c9aa26987dd005c1d200542c30b083b66e84443110a069117c36200141937d18191110cf2a3b3a1f110bc4421af43df0f787a210ae02a099441316480310f7c7a20bf867e93c82e600c82e217d8585035c0d6144414305093ea2c543a3812a31a46941130448642193438f14f83190dbd51e11895390b4c2da4768571092cf6a10442473959545074c1d213684d280741d376184d675a4197001817206583665e841772f483a1048cb6e2c4812104ccb42978830a2c480122db8b06048e02a024c2465e08265004c2fe21181be2df9f460048bca0df83862f9825e35185fe01de88e06d401307a856a2d0830a2c482d20bf8eb2898979697888468349eee13180929daa7828eb93c217d85fe18d9b02a238cca1a08012097845e1498496a1da87a3348f2a1b9862204881327aca05a8179fc27c7a03e0db86c23638c5a1eaa4e601d413389881325c18a8a61c413389888467bb8b7e04c842e074979904ce2622118b428348b7e04c97f25f0865644797b104ccb428348cca211a3ae7bb8a8a68e99ee1b2834a7569fe622f96a5048c8462d0a0d27bb8b7e0f78cce10a824a12a8e6e2a2869a4309f6a68e401307a9eee6c086821818b428348ccaa2388468eb830a2c48b06898a5e206f8b6e2df8d0e5e0900a501a3a2a1e8f2a18881760e3820a00483de33381222a2842a33383de09284aa39b8eba4839122443401304c86c20049dde8109f227f1a00e75fa0527de88b614f869263d40130049d167dc9ed67dd867a76c401333784be00486927fe8f9677344bf76f8f967ef413379a9e3604c869279f438f2d0a0d207a8cca898a5e221181be7bb8b7e12f8c9656f838e092853a7359bf67a89e367ae812e20988b63059e9914ed0d214e8cde1a480121b0cc1a307a04512fc1ea12f41772d081ea0bf8242898a5e22119eee2df895608584be2d0a0d233288467bb8c9600186c205d46372df86e910ac63610a46eb06f81b51b0c34a5e186ca5fd467b22d890a1569925092e9760f78cce12a824a1b29a3912fc42a12f95f20d2970918dc3de33389c690b407f0df838601f45973d6a755128c67a128456f2ef82810dace8215b42a30da83660a8453b14e9ed60fa9c3114ec4060fb9c0113dc5fe398449ba20849912bd83e10183ee703441380a8412099841200c879614e865a09784f628f8e0a2e8a0c226683bd104c67e00c84aea238b3a8b88a3628f86c230e85961048f19165c0322dd879614383c112bc67e00c9b0298285962cea2e228f865a9e1a56200c978e18d909e12b46c308d83aa3a28f1513dd9f200c84f61b044132c4a2850c0c34a00142a30d69eee52782da2c98e6a0a886ca93c94ae863830252a958629ba60665c42a30d69eee52782da93c9eee0a894aa86d9236462839a0d6949e0b6a336561a69e29b8e6a48aa19e8baa0ae2c994b622c88950a8e29a7bb835a52782a2827923e10494ba7d18581104c35a7bb949e52982da104a4f252d46e32c18aee131439b3b9839a41086cf2df8ee606d439b1988ee60e68b7e06d46c72d5a1b119fc03219f86b733d86a31a582cd0c3e1322d6a2760c38b06173467f19f84bb80a83c1035c0d612e84a67e4467f00c82ce1e8a6e519edb5a12984d27d346431908799128db5a1289d0d144dd161449d59193c1121909d2910cc4328e544af17483c110cc43212e84ae73745d319685d1190c4d21289d0917accca00a8196333446f535846d175cb5a0bfa6fea0643372d083368a1451b81b896a14645bb2d5a4f20cde5e20b88335164cac20ec458f33d8696172458b0bfa4f201e84c5159c54a0bf454f3b08679152cc3a02183b114ecf2283e8f1d00ad0729e98029147cc321684517) (ReplayFast.packedGroup 6 0x2f406710183fe0fa80b5018c266008825e019806203e80120c940673168c5201f40630048062054a009018c0627189e8233680320189c627a09cfe40ea14e4128fd20198022097813a01680120309f02898a4c5030dd5e004809a079810203740673859d5e7a08062718805a01980220049b7e1778f923e38e760309f02026918e1559fd607985e2037880e0ab89be26e81962d59969030c41e50040670199c620998063113806202fc01216b40b77e5807f802947a7c040677a0807e0199ffe8028c062a8406701f80667e580227a0947a7c083ea004815101fc0667e58022357801201f825e11481a61c4407f7a0805a7ffa00a3018c52101882e96f406715a8265018c7a217780272df824a01840237749e820049d5e099825e00880260199c62070807e1e885de807a286866824a65f80cd01fc0120c985ae9d383e27c0a07a0b29055019c266009801211580b5009c2667a0801280280260f8840602d9c61009c0267faa00a7a08c06757806601f9c62070809620a815901fc266004807e10880b716b808300487a211d85dd01fde828028c06757806602d4027802826600480267188856113897d009de827578066101807e7a0840675781c20258066039880e004812a0099f0281e80e2415890240f8fb273f83f214540277a0840675781c2099801210794f2157909e7f540230e19dd27578d5e7ff81ce242802671880be80282c67fa8082004844e008957d02fc0267189dd27579ffe073890a019812a0a99f02027855a0618ff23ec80be7fa88b605540bf218852e70240277749ffe2429d5e073812a357802680280be7749d5e7ff81ce0049fea23c8e2622d885a55b40bf7ff9b7e6e08c2a02f83e20fa80c27c040bf7749b7e6e080be0af9f01009cc06314840620b885d004c012718802677480c68029d5e80a9e8204a81be18b80ea80a825e10a841603ec7a203e40eb10a82b210a81ea00980120879c62031a00a80a825e7749d5e04a81be05b9fd603a80fa6df842a07aa02a0979b82143859e2e284d103adb7e10a81ea0049c6280a825e6e081be0099dd2757812a031a00a05b9fd6143821e03a813d05bc096154832266f918d04fc42a07aa02a09780fb0cd85dd03ac01271880ea031a00a0099dd2757812a06f8f0a2e2a01615680e20c686de2409fea20388da26b401310a844e10a82167ff80ea80a825e0099dd2757812a06f80fa7c080be805813e830a13e004a576177413f10a81be0099dd2757812a03a82167ff80fa7c080be805813e360820a004c42a03a802677487a23c284167f58552004413f31d8eb225140fb10a82167ff80ea0099dd24dba5128058c82242894e61640eb031a00a80a9e8210a802677483e210183ee7189f02085936e944a40e7ffa016320862218a890a2539fd60cf83225f340c780a825e10a9b7e6e0813e2ee8bbe30980fa7c084260f483d600b80c6125862203a861e397a2a2332a08e2a993a617740fb05b9c6204f8c26806a02a7a083ea03e842a0099dd2757a02a7a0806604f8bf630a9fea05b9c620fa81767ff809606f90563f2a07a039a016203804a2668246177417720988b677da8b505bc17605ba01505dc026774842a0a99f020859ffe04f8c2a8a284567fa9d5e80a825e0128ade05d85527f5849e177a09aa298cc905dc8b664b416f04f8c2a7fa9d5e10a82167ff88b60a99f028a28026774855a64b413f10a84520099dd26e09b7e10a82be7c0a02a097813e71882162139ffe05ba016253855a242993505bc3863408c6285882d605d8b3504fc0267749b826df842a0af9f02027a02a7a09d5e04a81be0fa813e805855a81e905e3f48ff6247817e0c8834a7f58796604413f80a9e826e09b7e10a82be7c083ea0979d5e0099dd22b7a1624779b0220385dea2da14a3f2a01a03ed03e9fc40e3027855a4f240bf027855a4f540b70e79f0101fd40e3f240732038159009c1be0389f9601f820e71883ba03e80725898c5e43684f224da096313a00a7f59f02102877e0268522009407380580fa0f780e20999f9601c81720e480b67f5853264440b7644852a4929f0101cc07e03e83de3ca80e20ee820e7e581be6df9b822df89a62668b8a2e3807211680b67f585321df991102dc13a3c18f0202d8b16299832a02f81b903ec07e03882667e581be177a01e9828b7e26989aa1e383a27fa81b6092827101fc0e204f807e35683a2099407f04f80e208283de01f8f8e3e48b5a39d8ede03e89fa0bf407f08283de7ff807e05c83926ab99fe1308972682407f038820a0f79ffe01f84ce05c839205b413f0829ffe04f92060f78f2a05c8392a6e862605bc1fa066816e06543930d9829b7bb800504fdfea08283de7ff829aa6e813e06683337bb81950a6c0e208283de3ca9ffe01f81be2df8d5a01c9b023d6833267f9a6269a9a6e2718ebe5ec800e0a6433303888262089c628028cca1128265082df0e17740e308282127ff9d5e038853a0cc85de958a566a298392))) (q (q (ReplayFast.packedGroup 6 0x15d80060e282f102ec3a200c83fe29ba69e46090120ad8005020c0ba0788ece04880a20bf826217d826e09983c2444832e14681e6020a0ce0a980b600c829287f40bb0bf81220988195020c2fe02e83ce0cb8632020415f30c80fd024c2fe098a27204883720bf8092180826289c81be0574093907816e2c48afa2c18b5a9c48091078c21a07780b5048e2862c1816e0b98b42048416f0b982e20bf85862b0854a0ec856e0ee41670bd82be39d8ee1016c1be0658b7e01681b5057c1962df807504dc87a04d8179053ceb287e414739082f62f68395047c23689d828102dc29a02da2720ab814e0dc40b702d83320c040ff099a24a0f040b70c0811e05c815e03f831a078905266a866e02d816654d40ff0c682da078839e06783660a8800603f86c655e40ff19b99aa561a3720a3a43249e86060b680b654ba54605ba44a090958205e80fe0518581047c316047431b0c683020e4a33e06d431b0ca9eee1058005078c29a0c682ae0d281e289894ed105c3668989525104c39205c440b2a981790ccc022539414f053830102dc40a02d9eee001834a0cc440b56383920cc428b0728289100c68a08a402700984a90ffc02612f435b00983590fcc02657841970098195051c02605143df00986250f4c026100422b0098229096c02609643cb0099a290e8c0265a2439f00986b10e6c02692b438300986fd0ddc0264e1436f0098a890d3c026993433f00984150c9c0260c9433300995550cac026548431b00995590c0c02655442fb0099a190bdc0263e442f30099a3d0bbc02660c42cb00998390b1c0263e242bf0098f8d0acc0261db42ab00997a10a9c0261a042730098761092c02668e420f0099a21082d3ea28b83ad07edd2e46b41f72ac8a9d078c026135414b01382f6078814907cca6e8ed41e70bc875287241cf0099a0906ec6767fd41af7e18f0a7e841530b386d205441a70098f8a002417b0699eee001865e05e41a78989eee094817b00999fd05bcde68dc86e63d28da29518f9aa438242257a43a6a841673799a1286041570098f920024153346801104fdc5622f9bb504cc02660398221b29811045c02604c41030bf80fb83380bd037e58e1cc406700c85fa4f383c20998ec6118401700980323738dd63e482ea36a801500cc0263ca80de1198032a348e762d48ed603e9d3201940fb0098f2a037a8d2119803239d933a8ae8d2e03a84de849868e14086a690740eb009837e0e18065038c02667240df009817219d80de0388ab67bb834e04240e3a508031037c0323ca85da3ca80329c58dc692f866a8d6854a031807d00cc02600ca2720cc40330bb9eee00980de03880322ed80263579a1a68f846603a8a062ac851205999fd03ac026119a06a3d38f2a0658df683382fe8708bde012827a13d818a0b59b61037c02605c80de11940e3009a06a1198f2a90f80260384033009a06a1198f2a00ca43e038caea7bba1c206540df283866e1174033009a06a35c8d6e1198f4e138803102fc18a09e4033009846619b802619d878a119803239784423ca819668f875e0b68ea63aa917693c866a8218bae7c94033009846637d8f2a5de8e622ae80263d3817200181960d88a0e833a1be05e4027009803254f802602f83de00c9fb219fa8821aa40bf00980327ec867e0f780bd033c95204540c397880c502fe02a03040a72efa91d020c0a6978403319680be00c8c3a104403302083c202f867e00c80c70be85a9020c0be19f8b5600c808218e85a9020c7a2020838200c408302f867e02087a2031859e19a9eee00c86760dda94611b40c702f867e02081720319eee2d5a1c20aa40c77bb87a202f867e020a94605c8032031a4f21698b122e0a43e1e189a217a40c71e880be19f8082a51867611b803102fc66280a80be09740c30de803102fc4721e8803212d837a0dd879615e4083174807f01985620f04067019a9422118331019c6720c983c1018c89ea14405b39d8f5a1478615008deee0c0401301680662d080620049b7e6e080be008859655480323dd850e807a6c67d6839a0db402300880660188012556824a1264023016807e0198062008a0160048e9e030a01e02080cd030cf0a0f78f8102fc05a01f8022805877a02f8e9e0308f4a260a01d030c07e018801256640bf01880662df81b60198b420188012165959d02de26253a40830929551016c0627f58012016955200c83de1e9865a0ef405b1de805901fc0120198062866807e7f5805a554407f01f80668669b021db9256019407f898806717783de004806601f9f960e4857d01fc02280585de019805a7f58f0a0049bda3e28f8e1948e465538765016c0121df9f960c985ae0f88452113841e10da00a7189f027a08c56026805a8e38c0640e83ca85386fa0f140670188012554406301880667e540630189c6201f9dd2008a016020a0ca06b843a097408375781f67ff407f0719d5d019c1f275740630799d5d008e02a7a0802201883e20199c620998082) (ReplayFast.packedGroup 6 0x1549feea499fc9017c17a0c981be08489960178e924408fd601d9dce76983fa178407704a8181017c05e72b9d5a73b80960fe99ba0378552758a926753406b26a8325018c12a04b9dad007c01600781b28fc8062703840e1594063018801e70a81b28fc9bb60209c46022806a17d9bd501adc6a363802e7158c1630e87aa01a823201d89e622a824e16890067198cde468408b0079d328fc408300785ee8fc407700b9c5671a81be04b806a7a58d29018c326005403705a8941007c01e163801e00b81366c29b0600d864a14080ae01882ce06988e220f40636c29b06014c0c61a740370078016798803500fcc3a36a80ba02c401f00583260059bb600484e66f980520f8801e00b813e00f81367179b0e7039b0a6c181be0849bca04a806271980761549c52a498f0a143899a2d681a501dc09e00b9fa64178ff605f81860c88902a49863d018c55a16e992d014c33e005403f00584e66f9803b10f833d007c0166ed80121399be600b813e7159c6e19d89fe00e843e30b83be0ec846a00780866a083b66f589e671aa1a68d0403b71b867600b801204f801604d9c5e00f83be11a89aa878803900fc0120059bb613984366f9403b8699a9900bc0160c9802e02282fd00bc02e9e0803e0148062812a16e30f8ee200e825d018cb5a268a885014d1a61f887da01f8bbe1a5403f9e0802e00f91a61f685ba097403f00b8012005920600282f60699eee00f8ab22688b5623d85be227830609580520df849210f9d71014cb5623d889e2bf8b76014825d00fc08e0e6402f9e08c3600b91a61f887d6007808a237803e33d811d00fc17a005878601fa3f220b86d6a6a802900bc02e237808100dc94202d402f02088d62398c3600580ea0b882de0b985aa00ba2920c983aa71d803e01f402f02080ea0b882e616a87d230d801600b83aa293807d00bc08203a82de0b888e601d87d230d801600b8b7e018837e0ec84c642193ae00d8155018c0ea0b882e616a82de23980761f4801601f86ba0bd908601840eb30d88e601d80ba082402f30d8082239807600b80bb2c08af62c4854d00bc0ea02088e601d801608287d20b882de00b86ba421a31a0bd80634eb833d00bcafa2c187d223588e6018802e50f80b903ac08223980761f4801603c810e3b0802e046807e0df80e9046c38679884c604683ae6dc9b862429b29046db766e2890a6cb402f34b802e00d826a01f40371ff80363b08d2e1f488d630d93ea0ec80aa10386da08293ae10f81fa28f82da0af850609c8f25043c7d223588e630d85b61ae82360d382f60b18cee07d8df60828b060b882de13190861fc86da3f98786242843103cc016211832503ac4c6082406321183be2a98b6e34b8ec203a810e02e844601880f216a843e01f410f29189d213e8881020c9f60bf407708e8009005c0760058012099a9ba02085d60e640837bb808201d82660048016a6e85d6023c6860d9931d020c0760cd83b9005c07609980820238c46048810e07489a2002a04a0058119048c076099808284391a69dd807609991a60028066046ca06059407701d84b9043c22e02040ef1868cc1031cb3e3b2800902ecb5a0d540770208cf6163807604d822230d813a407823616a88d64fa80a901dc58e02080761ad88e223788d2268817a02e8daa3b080c602a8a2e17340c76c19b6e20a9b7902ec08201d80ae1ad8ca66c480ba0b180c63a382e608f40bb6c488d22388ec202cc44617340af33d89a61a8407733d808206f800a2df89a640782ce30c8075020c0b602081fe0fd80b502aca2e1114083058820670d9b066c29bb602084ca12980126f99c2a33d813a0a080aa0a1845a11140ab234844636a40937d5882a7d3408370d84da6ed407b0578265011c31209e40030bf85f609983c233d80ba00b826a04880320bf85f60f0808201e825601180a202e802e15c85fe09d8a2e1828122000837202e80820bf807a28b860a024812202880ee0b182f637d8e5a02c86e24f9400302b826603f810e0009d6a73980aa73e410f76a9da277680ab0f987820fc400302a80ae07280b603b810e787811a3ff800201a88aa8f69ea5046db463f88fa65109ebea5a8e5e3d5410f98f8bf63068c1e1f8a04d03fddba7519e5e7eb81c699040bb02082fe01e825617d83c2011826633d85e61828ece02481220288eb2162810e046827a06fa3e2049803203f82ce4028bf60528d7e02e82a60bd800e8e883760d6a66679b9e9e1009e8d02eceb202082fe01e825617d83c2011860a046810e0898266028858a02482ce052812200c84c60c28ae221b884a21a8a2e385864602ea09e29982720e08e3a0b040bb3ac80820bf807a09585f60f08046182811a043a3e2089826633d80a209e858a02482ce4028d7e0f5814a03f8bf621b895604981be09d943a0328122090827e0ae831602e816e0799d2673a9cbe74d83ee04c41e79999e4a7639dfa01a83d905bc87e999889102ec0320e880ba05b80060d9838a0b2416f)) (q (ReplayFast.packedGroup 6 0xc800e4f38c3a10b400f003a71233d82821238b5a3b08a2e0504013003a7122d68b6e0048ec24fa85cd004cb5a009800a9c4800e33d82828b88aa62ab8771003c02a0f08c3a10b800b00a803a2d68042002889a00388f623e8986004400f010800a2268b720038ec2011802a2d693ea01b80aa0b6801d002c02602d802a0778b5a175830a009a97200682e20b681aa2c38afa2c18052010800e002802a2d68c3a34b804a00f83b218484a200586660dc401700a8f6e2678b8e9b5801605e4053010800e002802602d802a2d6a41e2c18afa2c385be00f8202184404789c80260038f5a1514043175802a1ab93be4fa8b5a30e901e85180260b69eee00b400f0148b5a00386ae011400f01480428248052003804300980b600a8b5a00c80660758ed604e8369003ca2e0148b5a0108602003830e1f140430148ed2886804216a4053014802a0ee8c3a2d6901e39fa651014c02a0ba8032002861200980b6824817a0349eee042404f00a85d6099404b30d88de407404765f9ede3b4403b142826500ddeee065402f02d800606383460aa402b0c980270009eee016400f37591a5000c2fe8338002062803600082fe833832e833a94289c8002062802e0bf40030b6a28689c8032a50800200e800e0cf8026015866a0bd4027000803a017800f000803a0bf800e0df808612182d1003c00200e81ea00382da89c830a0bfa0cea5080260c4802d003c2da8a1a2723b3802a8278a620038f160bd800200e8a5e290a9920bf8eb2833a94205185f2011821e21c90c9011c216033402789c82da8a182fe00aa33e8278a5e298800200ea0ce07a83ce0038ece3c58046120838609e847a01285e6881829e31287ba00982daa64a286094402700082da827827ea6482fe090830a2d38b1a8a1a9420018026255803205c81f2083402700c821e03283ca2a182b6403901282b918227b80262e1404b3b3802a8278a62000803a07a800e3c582da8a1a2724e940474e98c85003c00200e802a0b6833a8278a62290a9928cf82fe89ca9423c2804a2f78046750825e0b584f60a9400300a82da0cea09e2978eb22548f0a000800e011c02a0bf837e02182d20d08485003c2da8a1802a0ce8eb28278a5e2548f0a0c28b4e89c814ea5080020bf817aa64824200c805607a82520018172073820e0bb80da170400300a82da0ce8eb28278a5e2548f0a0c28b4e0bfa94289c814e586a28600c800202880f60d0866a0e9859a003807a03f87820f7402f00b825d00ac2da8a1a27200c82fe3b38eb2833a94200aa79e06682960b1825a9a2a02a018403b0b6a286a50a71a000402b00a80a20bf803a03e822500ac02a011805e12140470bf82da0c2837e833804500ae272a50804e0e1802a097404f0138102096404fa50a2720b6a28600c82c6015803a0bf8ece3aca0ce9a280be949939a052403b0b6830a2d3a28689c80320bf8ece3aca0cea50804e05e82c60148216084825a827a5269a2803a018c05609b8149015c2ce0de403b021a04a052803a96a4053013817a0bfa0ce00080a204180be078404f0b6a286a509b35007c69e0ac811200783d208a40370df827900bc02a09e400f7d182fe095a0ce013a1be29781921b98eb2062a0aa049800e8988676120848a0d4800208981e20f8810626b9d121838f0a06b9d6a7a3828a06e402b2f28be6351401f11f81a208a401720a80d5004e782469400b005833e11480160cfa02a004803600780560029d920709e2a00b9e7600a838e1079e01004c01201a801233da02a0029b3e6d0802e04d8052172400b0058326004800a018806b33d86960b388e20304063015821d002c016020801200288aa186a02a00d801600780563f981c212c802e7d38c1e4798096056880e0248c22a6a400b0058036007805680a8fe607080b612c802e7d38c1e47981761e1809601880124f68fca039880e0248246308845200289a603b4057005802e0cf8326084845204d403700b801600d9cae015947a01a4057005803672b802e015806b04d82120c94057007a02a7319cee0fa809a004801600d9cae7989d0600b9d5230791e60159d6231685429a083c5015cc2216883aa0c98c6287a940500dc036007809600b9d5280a9cc630791e6005805601a83e201c817a20a8452756406b80a802e7548012007806a203882a7568c2287580a603b86d61a5807d01ac0b600b9d5280a9cc6307801200791e605e89a226a800a05684067568e5613f40578e780b5004c01e00ba02a4798016004807601581360c790fa20991023f5806a02281da13a809602080e5022d47a0cf832673b83e206f809a039406b00490fa4408fd620984e607b806a13a947a0cf9e020f885e101acc0e0208175015c01601584520cf405700ba02a0048076007801675e882a05e806a00ba02a75e801e004807620a80160028056107833d020c3e20cf407775484e679d405f10d833d015c05e7549ef67f983260fe809a015817a06f821226586de0379dc6) (ReplayFast.packedGroup 2 0x8b88b9e982840a008802608382fa14d81cd009c9a602d402326680b5000c00202d401f0088013004801e02d800a5fd82aa21197c20548115007c29a0d782a9005c0362df9eee00581b5002c01a00280b60458035006deee005c1be00b401310482a9003c36e02d400b013800a00a8012))))) (ReplayFast.packedGroup 1 0x1800200240070029eee0018362067400b7bb819600780166c0800a004824a0bc801a00380222d0a5e203840233ca8b42))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z88:=m.sepC 2 (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z322:=zl 6 0 [7,4,2,14,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z367:=zu 7 0 [5,15,23] (by decide)
  have Z368:=zu 7 0 [5,15,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z491:=zu 9 1 [8,13,25] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z497:=zu 9 1 [11,13,25] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z502:=zu 9 1 [13,1,25] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z504:=zu 9 1 [13,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z718:=zl 13 1 [12,15,9,5,29] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z721:=zl 13 1 [12,15,5,29,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z723:=zl 13 1 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z729:=zu 14 0 [15,10,6] (by decide)
  have Z730:=zu 14 0 [15,10,30] (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z797:=zu 15 0 [7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z953:=zu 18 0 [22,26,2] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1078:=zu 20 1 [21,4,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1170:=zl 22 0 [23,20,18,30,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1241:=zu 23 1 [21,31,7] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1441:=zu 27 1 [26,25,19] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1443:=zu 27 1 [26,25,59] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1446:=zu 27 1 [26,31,59] (by decide)
  have Z1448:=zu 27 1 [26,19,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1450:=zu 27 1 [25,31,19] (by decide)
  have Z1451:=zu 27 1 [25,31,11] (by decide)
  have Z1452:=zu 27 1 [25,31,59] (by decide)
  have Z1453:=zu 27 1 [25,19,11] (by decide)
  have Z1454:=zu 27 1 [25,19,59] (by decide)
  have Z1455:=zu 27 1 [25,11,59] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
  have Z1457:=zu 27 1 [31,19,59] (by decide)
  have Z1458:=zu 27 1 [31,11,59] (by decide)
  have Z1459:=zu 27 1 [19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1641:=zu 31 0 [29,15,63] (by decide)
  have Z1645:=zu 31 0 [23,15,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1669:=zu 31 1 [27,23,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1753:=zl 33 0 [32,35,37,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1843:=zu 35 0 [34,39,51] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1944:=zu 37 0 [36,39,33] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1980:=zu 37 1 [39,33,45] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2003:=zu 38 0 [39,34,6] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2015:=zu 38 0 [34,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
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
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2172:=zu 41 0 [45,33,57] (by decide)
  have Z2173:=zu 41 0 [45,33,9] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2365:=zu 45 1 [44,61,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2455:=zu 47 0 [39,63,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2475:=zu 47 1 [45,39,63] (by decide)
  have Z2478:=zu 47 1 [43,39,63] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2636:=zu 51 0 [50,59,35] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2742:=zu 53 0 [52,61,37] (by decide)
  have Z2751:=zu 53 0 [49,61,37] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2780:=zu 53 1 [61,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2960:=zu 57 0 [59,49,41] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2985:=zu 57 1 [59,61,25] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3053:=zu 59 0 [58,57,63] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3085:=zu 59 1 [58,63,27] (by decide)
  have Z3087:=zu 59 1 [58,51,27] (by decide)
  have Z3089:=zu 59 1 [57,63,51] (by decide)
  have Z3091:=zu 59 1 [57,63,27] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3093:=zu 59 1 [57,51,27] (by decide)
  have Z3094:=zu 59 1 [57,43,27] (by decide)
  have Z3096:=zu 59 1 [63,51,27] (by decide)
  have Z3097:=zu 59 1 [63,43,27] (by decide)
  have Z3098:=zu 59 1 [51,43,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3158:=m.sepC 61 (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  have Z3186:=zu 61 1 [60,63,53] (by decide)
  have Z3195:=zu 61 1 [63,57,53] (by decide)
  have Z3198:=zu 61 1 [63,53,45] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3206:=zl 61 1 [60,63,57,53,29] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3241:=zu 62 1 [63,60,30] (by decide)
  have Z3244:=zu 62 1 [63,58,30] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3264:=m.sepC 63 (by decide)
  have Z3265:=zu 63 0 [62,61,59] (by decide)
  have Z3267:=zu 63 0 [62,61,47] (by decide)
  have Z3268:=zu 63 0 [62,61,31] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3271:=zu 63 0 [62,59,31] (by decide)
  have Z3274:=zu 63 0 [62,47,31] (by decide)
  have Z3276:=zu 63 0 [61,59,47] (by decide)
  have Z3277:=zu 63 0 [61,59,31] (by decide)
  have Z3280:=zu 63 0 [61,47,31] (by decide)
  have Z3283:=zu 63 0 [59,47,31] (by decide)
  have Z3291:=zu 63 1 [62,61,59] (by decide)
  have Z3293:=zu 63 1 [62,61,47] (by decide)
  have Z3294:=zu 63 1 [62,61,31] (by decide)
  have Z3296:=zu 63 1 [62,59,47] (by decide)
  have Z3297:=zu 63 1 [62,59,31] (by decide)
  have Z3300:=zu 63 1 [62,47,31] (by decide)
  have Z3302:=zu 63 1 [61,59,47] (by decide)
  have Z3303:=zu 63 1 [61,59,31] (by decide)
  have Z3306:=zu 63 1 [61,47,31] (by decide)
  have Z3309:=zu 63 1 [59,47,31] (by decide)
  have Z3311:=zl 63 1 [62,61,59,55,47] (by decide)
  have Z3312:=zl 63 1 [62,61,59,55,31] (by decide)
  have Z3313:=zl 63 1 [62,61,59,47,31] (by decide)
  have Z3314:=zl 63 1 [62,61,55,47,31] (by decide)
  have Z3315:=zl 63 1 [62,59,55,47,31] (by decide)
  have Z3316:=zl 63 1 [61,59,55,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3335:=m.conC 9 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3380:=zb 5 5 (by decide)
  have Z3382:=zb 6 0 (by decide)
  have Z3384:=zb 6 1 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3390:=zb 6 5 (by decide)
  have Z3412:=zb 9 0 (by decide)
  intro h16 h56 h70 h78 h87 h90 h92 h94 h120
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s32546 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 9 4 (by decide)),(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),bk1.1.1.1.2.1⟩,⟨Z1002,(zp true [31,61] [32] 0 1 (by decide)),Z1002,Z1002⟩,⟨bk107.1.1.2.2.2.2,(zp true [14,59,62] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk49.1.2.1.2.2.1,(zp false [3,18,20] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨Z185,(zb 33 5 (by decide)),Z185,Z185⟩,⟨(R Z1143 u94 94),(zp true [7,21,37] [] 0 0 (by decide)),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1996,(R (zp true [22,28,61] [] 0 0 (by decide)) u87 87),Z1996,Z1996⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [5,20,24] [] 0 0 (by decide)) u70 70),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨(R u16 Z371 16),(zb 59 5 (by decide)),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u90 Z1353 90),(zp true [11,21,37] [] 0 0 (by decide)),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2203,(zp true [31,35,59] [] 0 0 (by decide)),Z2203,Z2203⟩,⟨bk107.2.2.2.1.1,(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),(zp true [14,59] [32] 0 1 (by decide)),(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨Z1579,(zp true [14,19,47] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨bk109.1.2.2.1.1,(zp true [59,61,62] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3241,(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),Z3241,Z3241⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 17 2 (by decide)),(zp false [33,51,54] [] 0 0 (by decide)),bk65.1.1.2.2.1.1⟩,⟨(R u92 Z1029 92),(R (R (zp true [38,55] [32] 0 1 (by decide)) u56 56) u120 120),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1866,(zp true [19,35,47] [] 0 0 (by decide)),Z1866,Z1866⟩,⟨bk113.1.2.2.2.2.2,(zp false [3,23,63] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 41 3 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1161,(zp true [7,31,37] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨Z2043,(R (R (R (zp true [22,41,55] [] 0 0 (by decide)) u56 56) u87 87) u120 120),Z2043,Z2043⟩,⟨Z2780,(R (zp false [5,23,57] [] 0 0 (by decide)) u70 70),Z2780,Z2780⟩⟩,⟨⟨Z459,(zp true [7,11] [32] 0 1 (by decide)),Z459,Z459⟩,⟨(R u92 (R u90 Z1442 90) 92),(zp true [11,26,47] [] 0 0 (by decide)),(R u92 (R u90 Z1442 90) 92),(R u92 (R u90 Z1442 90) 92)⟩,⟨bk107.1.2.2.2.1.1,(R (R (zp true [31,55,62] [] 0 0 (by decide)) u56 56) u120 120),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z3089,(zp false [17,20,63] [] 0 0 (by decide)),Z3089,Z3089⟩⟩,⟨⟨Z776,(zp true [21,35] [32] 0 1 (by decide)),Z776,Z776⟩,⟨Z1602,(R (zp true [14,22,47] [] 0 0 (by decide)) u87 87),Z1602,Z1602⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3274,(R (zp false [20,24,29] [] 0 0 (by decide)) u94 94),Z3274,Z3274⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 22 3 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1078,(R (R (zp true [55,61] [32] 0 0 (by decide)) u56 56) u120 120),Z1078,Z1078⟩,⟨Z1888,(R (zp true [21,22,28] [] 0 0 (by decide)) u87 87),Z1888,Z1888⟩,⟨bk113.2.1.1.1.2.1,(zp false [3,39,51] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z322,(zb 47 2 (by decide)),Z322,Z322⟩,⟨Z1218,(zp true [7,38,62] [] 0 0 (by decide)),Z1218,Z1218⟩,⟨(R Z2072 u56 56),(zp true [26,28,62] [] 0 0 (by decide)),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R (R Z2837 u87 87) u120 120),(R (zp false [5,53,57] [] 0 0 (by decide)) u70 70),(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨bk43.1.1.1.1.1,(zp true [11,14] [32] 0 1 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R u92 Z1464 92),(zp true [11,31,61] [] 0 0 (by decide)),(R u92 Z1464 92),(R u92 Z1464 92)⟩,⟨bk43.2.1.2.2.2.2,(R (R (zp true [37,41,55] [] 0 0 (by decide)) u56 56) u120 120),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨bk109.2.2.1.2.2.2,(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),bk109.2.2.1.2.2.2,bk109.2.2.1.2.2.2⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [22,41] [32] 0 1 (by decide)) u87 87),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R u16 Z1639 16),(zp true [14,28,47] [] 0 0 (by decide)),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u16 Z2455 16),(R (zp false [29,53] [46] 0 1 (by decide)) u94 94),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨(R Z3312 u120 120),(zp false [20,53,63] [] 0 0 (by decide)),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 28 1 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1105,(R (R (zp true [7,11,55] [] 0 0 (by decide)) u56 56) u120 120),Z1105,Z1105⟩,⟨Z1964,(zp true [21,47,61] [] 0 0 (by decide)),Z1964,Z1964⟩,⟨(R Z2677 u120 120),(R (zp false [5,17,24] [] 0 0 (by decide)) u70 70),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z354,(zb 53 4 (by decide)),Z354,Z354⟩,⟨(R Z1278 u26 26),(zp true [11,14,31] [] 0 0 (by decide)),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (R (zp true [26,55,62] [] 0 0 (by decide)) u56 56) u120 120),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2984,(R (zp false [6,29,30] [] 0 0 (by decide)) u94 94),Z2984,Z2984⟩⟩,⟨⟨(R u92 Z599 92),(R (R (zp true [11,55] [32] 0 1 (by decide)) u56 56) u120 120),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R Z1517 u94 94),(zp true [11,41,59] [] 0 0 (by decide)),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨bk45.1.2.2.2.2.2,(R (R (zp true [38,55,62] [] 0 0 (by decide)) u56 56) u120 120),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,⟨Z3186,(zp false [17,53,63] [] 0 0 (by decide)),Z3186,Z3186⟩⟩,⟨⟨Z957,(zp true [28,37] [32] 0 1 (by decide)),Z957,Z957⟩,⟨Z1753,(R (R (zp true [14,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z1753,Z1753⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [3,5,63] [] 0 0 (by decide)) u70 70),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3339,(zp false [24,51,53] [] 0 0 (by decide)),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 11 2 (by decide)),(R (zp false [29,51,63] [] 0 0 (by decide)) u94 94),bk1.1.1.2.2.2.1⟩,⟨(R u92 Z1017 92),(zp true [35,41] [32] 0 1 (by decide)),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1840,(R (zp true [19,22,31] [] 0 0 (by decide)) u87 87),Z1840,Z1840⟩,⟨bk49.1.2.2.1.2.1,(zp false [3,18,39] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨Z189,(zb 35 3 (by decide)),Z189,Z189⟩,⟨Z1149,(zp true [7,21,59] [] 0 0 (by decide)),Z1149,Z1149⟩,⟨Z2015,(R (R (R (zp true [22,31,55] [] 0 0 (by decide)) u56 56) u87 87) u120 120),Z2015,Z2015⟩,⟨Z2742,(R (zp false [5,20,39] [] 0 0 (by decide)) u70 70),Z2742,Z2742⟩⟩,⟨⟨Z389,(zb 61 1 (by decide)),Z389,Z389⟩,⟨(R Z1382 u28 28),(R (R (zp true [11,21,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨bk43.1.2.2.2.2.2,(zp true [31,37,62] [] 0 0 (by decide)),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,⟨Z3047,(zp false [17,18,51] [] 0 0 (by decide)),Z3047,Z3047⟩⟩,⟨⟨(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94),(R (zp true [19,22] [32] 0 1 (by decide)) u87 87),(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94),(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94)⟩,⟨Z1583,(zp true [14,21,28] [] 0 0 (by decide)),Z1583,Z1583⟩,⟨bk109.2.1.2.1.1,(R (zp false [5,17] [46] 0 1 (by decide)) u70 70),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3255,(zp false [18,30,63] [] 0 0 (by decide)),Z3255,Z3255⟩⟩⟩,⟨⟨⟨Z35,(zb 18 0 (by decide)),(zp false [39,51,54] [] 0 0 (by decide)),Z35⟩,⟨(R u92 Z1033 92),(R (R (zp true [41,55] [32] 0 1 (by decide)) u56 56) u120 120),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z1875,(R (R (zp true [19,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z1875,Z1875⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [3,29,30] [] 0 0 (by decide)) u94 94),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨(R Z268 u14 14),(zb 42 1 (by decide)),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1165,(R (R (zp true [7,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z1165,Z1165⟩,⟨Z2048,(R (zp true [22,47,61] [] 0 0 (by decide)) u87 87),Z2048,Z2048⟩,⟨(R Z2784 u120 120),(R (R (zp false [5,29,33] [] 0 0 (by decide)) u70 70) u94 94),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u78 Z486 78),(zp true [7,28] [32] 0 1 (by decide)),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u92 Z1448 92),(zp true [11,26,62] [] 0 0 (by decide)),(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨bk107.2.1.1.1.2.2,(R (R (zp true [35,37,55] [] 0 0 (by decide)) u56 56) u120 120),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨(R u92 Z3094 92),(zp false [17,23,53] [] 0 0 (by decide)),(R u92 Z3094 92),(R u92 Z3094 92)⟩⟩,⟨⟨(R u16 Z785 16),(R (R (zp true [21,55] [32] 0 0 (by decide)) u56 56) u120 120),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1610,(zp true [14,26,28] [] 0 0 (by decide)),Z1610,Z1610⟩,⟨bk109.2.1.2.1.2,(zp false [18,30] [46] 0 1 (by decide)),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,⟨Z3283,(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),Z3283,Z3283⟩⟩⟩,⟨⟨⟨Z88,(zb 23 4 (by decide)),Z88,Z88⟩,⟨Z1093,(zp true [59,61] [32] 0 1 (by decide)),Z1093,Z1093⟩,⟨bk45.1.1.2.2.2.2,(zp true [21,28,47] [] 0 0 (by decide)),bk45.1.1.2.2.2.2,bk45.1.1.2.2.2.2⟩,⟨Z2648,(zp false [3,39,63] [] 0 0 (by decide)),Z2648,Z2648⟩⟩,⟨⟨Z331,(zb 48 0 (by decide)),Z331,Z331⟩,⟨Z1238,(zp true [7,47,61] [] 0 0 (by decide)),Z1238,Z1238⟩,⟨Z2080,(R (R (zp true [26,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z2080,Z2080⟩,⟨bk113.2.2.2.1.2.2,(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [11,22] [32] 0 1 (by decide)) u87 87),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1471,(R (R (zp true [11,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1471,Z1471⟩,⟨bk43.2.2.1.1.1,(zp true [37,47,61] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨bk109.2.2.1.2.2.1,(zp false [17,30,33] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨(R Z904 u26 26),(R (zp true [22,61] [16] 1 0 (by decide)) u87 87),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R Z1647 u28 28),(zp true [14,31,37] [] 0 0 (by decide)),(R Z1647 u28 28),(R Z1647 u28 28)⟩,⟨Z2482,(R (zp false [29,63] [40] 1 0 (by decide)) u94 94),Z2482,Z2482⟩,⟨(R Z3316 u120 120),(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨Z159,(zb 29 3 (by decide)),Z159,Z159⟩,⟨Z1109,(zp true [7,14,26] [] 0 0 (by decide)),Z1109,Z1109⟩,⟨Z1972,(R (R (zp true [21,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1972,Z1972⟩,⟨Z2681,(R (zp false [5,17,39] [] 0 0 (by decide)) u70 70),Z2681,Z2681⟩⟩,⟨⟨(R u16 Z358 16),(zb 54 5 (by decide)),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u90 Z1284 90),(zp true [11,14,47] [] 0 0 (by decide)),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (R (zp true [28,35,55] [] 0 0 (by decide)) u56 56) u120 120),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨(R u90 Z2990 90),(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨Z618,(zp true [14,21] [16] 1 0 (by decide)),Z618,Z618⟩,⟨Z1534,(zp true [11,47,61] [] 0 0 (by decide)),Z1534,Z1534⟩,⟨bk45.1.2.2.1.2.1,(R (R (zp true [41,55,59] [] 0 0 (by decide)) u56 56) u120 120),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,⟨(R Z3206 u94 94),(zp false [18,20,33] [] 0 0 (by decide)),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R Z984 u87 87),(R (R (zp true [28,55] [32] 0 1 (by decide)) u56 56) u120 120),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1770,(zp true [14,41,47] [] 0 0 (by decide)),Z1770,Z1770⟩,⟨bk113.1.1.2.2.1,(zp false [3,6,63] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3357,(R (zp false [29,30,51] [] 0 0 (by decide)) u94 94),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 14 0 (by decide)),(R (zp false [29,54,63] [] 0 0 (by decide)) u94 94),bk65.1.1.1.2.2.1⟩,⟨Z1021,(zp true [37,41] [32] 0 1 (by decide)),Z1021,Z1021⟩,⟨Z1849,(R (zp true [19,22,61] [] 0 0 (by decide)) u87 87),Z1849,Z1849⟩,⟨bk113.1.2.2.1.1,(zp false [3,18,63] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨Z193,(zb 38 0 (by decide)),Z193,Z193⟩,⟨Z1153,(zp true [7,26,31] [] 0 0 (by decide)),Z1153,Z1153⟩,⟨Z2021,(R (zp true [22,35,47] [] 0 0 (by decide)) u87 87),Z2021,Z2021⟩,⟨(R Z2757 u56 56),(R (zp false [5,20,63] [] 0 0 (by decide)) u70 70),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z402 u70 70),(zb 62 0 (by decide)),(R Z402 u70 70),(R Z402 u70 70)⟩,⟨(R u92 Z1391 92),(R (zp true [11,22,41] [] 0 0 (by decide)) u87 87),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨bk43.1.2.2.1.2.2,(R (R (zp true [31,41,55] [] 0 0 (by decide)) u56 56) u120 120),bk43.1.2.2.1.2.2,bk43.1.2.2.1.2.2⟩,⟨Z3073,(zp false [17,20,23] [] 0 0 (by decide)),Z3073,Z3073⟩⟩,⟨⟨(R u16 Z732 16),(zp true [19,47] [16] 1 0 (by decide)),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1587,(R (R (zp true [14,21,55] [] 0 0 (by decide)) u56 56) u120 120),Z1587,Z1587⟩,⟨bk45.2.2.1.1.1,(R (R (zp false [5,29] [46] 0 1 (by decide)) u70 70) u94 94),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3262,(zp false [18,51,54] [] 0 0 (by decide)),Z3262,Z3262⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 18 5 (by decide)),(zp false [51,57,63] [] 0 0 (by decide)),bk1.1.2.2.1.2.1⟩,⟨Z1044,(R (R (zp true [47,55] [32] 0 1 (by decide)) u56 56) u120 120),Z1044,Z1044⟩,⟨Z1879,(R (R (zp true [19,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1879,Z1879⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨(R Z272 u14 14),(zb 44 0 (by decide)),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1170,(zp true [7,35,37] [] 0 0 (by decide)),Z1170,Z1170⟩,⟨Z2053,(R (R (R (zp true [22,55,62] [] 0 0 (by decide)) u56 56) u87 87) u120 120),Z2053,Z2053⟩,⟨Z2807,(R (R (zp false [5,29,54] [] 0 0 (by decide)) u70 70) u94 94),Z2807,Z2807⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(zp true [7,35] [32] 0 1 (by decide)),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R u92 (R u90 Z1452 90) 92),(zp true [11,28,62] [] 0 0 (by decide)),(R u92 (R u90 Z1452 90) 92),(R u92 (R u90 Z1452 90) 92)⟩,⟨bk107.2.1.1.2.1.2,(R (R (zp true [35,41,55] [] 0 0 (by decide)) u56 56) u120 120),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3099,(R (zp false [17,24,29] [] 0 0 (by decide)) u94 94),Z3099,Z3099⟩⟩,⟨⟨(R u16 Z795 16),(zp true [21,62] [16] 1 0 (by decide)),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R Z1619 u87 87),(R (R (zp true [14,26,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [23,29] [46] 0 1 (by decide)) u94 94),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3296,(R (zp false [20,29,63] [] 0 0 (by decide)) u94 94),Z3296,Z3296⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 24 2 (by decide)),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨Z1097,(zp true [7,11,21] [] 0 0 (by decide)),Z1097,Z1097⟩,⟨bk109.1.1.2.2.2.1,(R (R (zp true [21,35,55] [] 0 0 (by decide)) u56 56) u120 120),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2662,(zp false [3,57,63] [] 0 0 (by decide)),Z2662,Z2662⟩⟩,⟨⟨Z344,(zb 48 5 (by decide)),Z344,Z344⟩,⟨(R (R Z1249 u87 87) u120 120),(R (R (zp true [7,55,62] [] 0 0 (by decide)) u56 56) u120 120),(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨Z2088,(R (R (zp true [26,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z2088,Z2088⟩,⟨Z2958,(zp false [6,17,63] [] 0 0 (by decide)),Z2958,Z2958⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [11,35] [32] 0 1 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1504,(R (R (zp true [11,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z1504,Z1504⟩,⟨bk107.2.1.2.1.1,(R (R (zp true [37,55,62] [] 0 0 (by decide)) u56 56) u120 120),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3169,(zp false [17,33,51] [] 0 0 (by decide)),Z3169,Z3169⟩⟩,⟨⟨(R Z908 u26 26),(zp true [26,37] [32] 0 1 (by decide)),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u92 Z1669 92),(R (R (zp true [14,31,55] [] 0 0 (by decide)) u56 56) u120 120),(R u92 Z1669 92),(R u92 Z1669 92)⟩,⟨(R Z2486 u80 80),(zp false [30,63] [40] 1 0 (by decide)),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3321,(R (zp false [23,29,63] [] 0 0 (by decide)) u94 94),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z163,(zb 31 1 (by decide)),Z163,Z163⟩,⟨Z1113,(zp true [7,14,47] [] 0 0 (by decide)),Z1113,Z1113⟩,⟨Z1983,(R (zp true [22,26,28] [] 0 0 (by decide)) u87 87),Z1983,Z1983⟩,⟨bk49.2.1.2.2.2.1,(R (zp false [5,17,57] [] 0 0 (by decide)) u70 70),bk49.2.1.2.2.2.1,bk49.2.1.2.2.2.1⟩⟩,⟨⟨Z363,(zb 57 4 (by decide)),Z363,Z363⟩,⟨(R u92 (R u90 Z1335 90) 92),(zp true [11,19,31] [] 0 0 (by decide)),(R u92 (R u90 Z1335 90) 92),(R u92 (R u90 Z1335 90) 92)⟩,⟨Z2173,(R (R (zp true [28,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z2173,Z2173⟩,⟨bk43.2.2.2.2.1.2,(zp false [6,54,57] [] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(zp true [14,31] [32] 0 1 (by decide)),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R (R Z1545 u14 14) u26 26),(R (R (zp true [11,55,62] [] 0 0 (by decide)) u56 56) u120 120),(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨bk109.1.2.2.2.2.1,(R (R (zp true [47,55,61] [] 0 0 (by decide)) u56 56) u120 120),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨(R Z3210 u94 94),(zp false [18,23,51] [] 0 0 (by decide)),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨Z989,(zp true [31,37] [32] 0 1 (by decide)),Z989,Z989⟩,⟨Z1781,(R (R (zp true [14,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1781,Z1781⟩,⟨bk113.1.1.2.2.2.2,(zp false [3,17,23] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3375,(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 14 4 (by decide)),(zp false [30,51,63] [] 0 0 (by decide)),bk65.1.1.2.1.2.2⟩,⟨Z1025,(zp true [37,61] [32] 0 1 (by decide)),Z1025,Z1025⟩,⟨Z1858,(R (R (zp true [19,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z1858,Z1858⟩,⟨bk113.1.2.2.2.2.1,(zp false [3,20,51] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 39 1 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1157,(zp true [7,28,47] [] 0 0 (by decide)),Z1157,Z1157⟩,⟨Z2029,(R (zp true [22,37,59] [] 0 0 (by decide)) u87 87),Z2029,Z2029⟩,⟨Z2769,(R (zp false [5,23,39] [] 0 0 (by decide)) u70 70),Z2769,Z2769⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zb 62 3 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1397,(R (zp true [11,22,61] [] 0 0 (by decide)) u87 87),Z1397,Z1397⟩,⟨(R u43 Z2225 43),(zp true [31,47,61] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z3077 u28 28),(zp false [17,20,39] [] 0 0 (by decide)),(R Z3077 u28 28),(R Z3077 u28 28)⟩⟩,⟨⟨(R Z772 u80 80),(zp true [21,26] [16] 1 0 (by decide)),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1591,(R (zp true [14,22,26] [] 0 0 (by decide)) u87 87),Z1591,Z1591⟩,⟨bk45.2.1.2.1.2.1,(zp false [6,30] [46] 0 1 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨Z3267,(zp false [20,23,33] [] 0 0 (by decide)),Z3267,Z3267⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 20 3 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1067,(R (R (zp true [55,59] [16] 1 0 (by decide)) u56 56) u120 120),Z1067,Z1067⟩,⟨Z1884,(R (R (zp true [19,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1884,Z1884⟩,⟨bk113.2.1.1.2.2.1,(zp false [3,30,39] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨Z309,(zb 44 5 (by decide)),Z309,Z309⟩,⟨Z1204,(zp true [7,37,47] [] 0 0 (by decide)),Z1204,Z1204⟩,⟨Z2060,(zp true [26,28,31] [] 0 0 (by decide)),Z2060,Z2060⟩,⟨Z2830,(R (zp false [5,33,63] [] 0 0 (by decide)) u70 70),Z2830,Z2830⟩⟩,⟨⟨(R u78 Z503 78),(zp true [7,59] [32] 0 1 (by decide)),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u92 Z1456 92),(zp true [11,31,41] [] 0 0 (by decide)),(R u92 Z1456 92),(R u92 Z1456 92)⟩,⟨bk43.2.1.2.1.2.1,(R (R (zp true [35,55,62] [] 0 0 (by decide)) u56 56) u120 120),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨bk45.2.2.2.2.1.2,(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [22,31] [32] 0 1 (by decide)) u87 87),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R Z1623 u87 87),(zp true [14,28,31] [] 0 0 (by decide)),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [29,39] [40] 1 0 (by decide)) u94 94),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3303,(zp false [20,33,51] [] 0 0 (by decide)),Z3303,Z3303⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 26 2 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1101,(zp true [7,11,31] [] 0 0 (by decide)),Z1101,Z1101⟩,⟨Z1955,(zp true [21,38,59] [] 0 0 (by decide)),Z1955,Z1955⟩,⟨Z2670,(R (zp false [5,6,53] [] 0 0 (by decide)) u70 70),Z2670,Z2670⟩⟩,⟨⟨(R Z350 u87 87),(zb 51 4 (by decide)),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R Z1253 u120 120),(zp true [11,14,19] [] 0 0 (by decide)),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R Z2098 u120 120),(zp true [26,47,59] [] 0 0 (by decide)),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨Z2973,(zp false [6,20,51] [] 0 0 (by decide)),Z2973,Z2973⟩⟩,⟨⟨(R u16 Z576 16),(zp true [11,47] [32] 0 1 (by decide)),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R Z1513 u94 94),(zp true [11,38,47] [] 0 0 (by decide)),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨bk107.2.1.1.2.2.2,(R (R (zp true [38,41,55] [] 0 0 (by decide)) u56 56) u120 120),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨Z3179,(zp false [17,51,53] [] 0 0 (by decide)),Z3179,Z3179⟩⟩,⟨⟨Z932,(R (R (zp true [26,55] [32] 0 1 (by decide)) u56 56) u120 120),Z932,Z932⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (R (zp true [14,35,55] [] 0 0 (by decide)) u56 56) u120 120),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk49.1.1.2.2.2.2,(R (zp false [3,5,23] [] 0 0 (by decide)) u70 70),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨Z3326,(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z177,(zb 33 1 (by decide)),Z177,Z177⟩,⟨Z1125,(R (zp true [7,19,22] [] 0 0 (by decide)) u87 87),Z1125,Z1125⟩,⟨(R Z1992 u70 70),(R (zp true [22,28,31] [] 0 0 (by decide)) u87 87),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [5,18,39] [] 0 0 (by decide)) u70 70),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨(R u16 Z367 16),(zb 59 2 (by decide)),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R u90 Z1342 90),(zp true [11,19,59] [] 0 0 (by decide)),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2178,(R (R (zp true [28,55,61] [] 0 0 (by decide)) u56 56) u120 120),Z2178,Z2178⟩,⟨bk107.2.2.2.2.1.1,(R (zp false [9,29,63] [] 0 0 (by decide)) u94 94),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨bk109.1.1.1.1.1,(zp true [14,47] [16] 1 0 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1575,(R (zp true [14,19,22] [] 0 0 (by decide)) u87 87),Z1575,Z1575⟩,⟨bk109.2.1.1.2.1,(zp true [47,61,62] [] 0 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨Z3234,(R (zp false [18,29,30] [] 0 0 (by decide)) u94 94),Z3234,Z3234⟩⟩,⟨⟨Z995,(R (R (zp true [31,55] [16] 1 0 (by decide)) u56 56) u120 120),Z995,Z995⟩,⟨bk43.1.1.2.2.1.1,(R (R (zp true [14,55,59] [] 0 0 (by decide)) u56 56) u120 120),bk43.1.1.2.2.1.1,bk43.1.1.2.2.1.1⟩,⟨(R u113 Z2521 113),(zp false [3,17,39] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3384,(R (zp false [29,33,57] [] 0 0 (by decide)) u94 94),Z3384,Z3384⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 9 5 (by decide)),(R (zp false [29,39,63] [] 0 0 (by decide)) u94 94),bk1.1.1.1.2.2.1⟩,⟨Z1005,(zp true [31,62] [32] 0 1 (by decide)),Z1005,Z1005⟩,⟨bk107.1.1.2.2.2.1,(zp true [14,61,62] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk49.1.2.1.2.1,(zp false [3,18,23] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨Z186,(zb 35 0 (by decide)),Z186,Z186⟩,⟨(R (R Z1145 u70 70) u94 94),(zp true [7,21,38] [] 0 0 (by decide)),(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨Z2003,(R (zp true [22,28,62] [] 0 0 (by decide)) u87 87),Z2003,Z2003⟩,⟨bk113.2.1.2.2.2.2,(R (R (zp false [5,20,29] [] 0 0 (by decide)) u70 70) u94 94),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z372,(m.conC 0 (by decide)),Z372,Z372⟩,⟨Z1360,(zp true [11,21,38] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨Z2204,(zp true [31,37,47] [] 0 0 (by decide)),Z2204,Z2204⟩,⟨bk107.2.2.1.2.2.2,(zp false [17,18,30] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),(zp true [14,61] [16] 1 0 (by decide)),(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1580,(R (R (zp true [14,19,55] [] 0 0 (by decide)) u56 56) u120 120),Z1580,Z1580⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3244,(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),Z3244,Z3244⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 17 3 (by decide)),(zp false [33,51,57] [] 0 0 (by decide)),bk65.1.1.2.2.1.2⟩,⟨(R u92 Z1030 92),(zp true [41,47] [16] 1 0 (by decide)),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1869,(R (R (zp true [19,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1869,Z1869⟩,⟨bk113.1.2.1.2.1,(R (zp false [3,24,29] [] 0 0 (by decide)) u94 94),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 41 4 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1162,(zp true [7,31,38] [] 0 0 (by decide)),Z1162,Z1162⟩,⟨Z2044,(R (zp true [22,41,62] [] 0 0 (by decide)) u87 87),Z2044,Z2044⟩,⟨(R Z2781 u120 120),(R (zp false [5,23,63] [] 0 0 (by decide)) u70 70),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z463,(zp true [7,14] [32] 0 1 (by decide)),Z463,Z463⟩,⟨(R u92 (R u90 Z1443 90) 92),(R (R (zp true [11,26,55] [] 0 0 (by decide)) u56 56) u120 120),(R u92 (R u90 Z1443 90) 92),(R u92 (R u90 Z1443 90) 92)⟩,⟨bk107.1.2.2.1.2.1,(zp true [31,59,61] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨(R u92 Z3091 92),(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),(R u92 Z3091 92),(R u92 Z3091 92)⟩⟩,⟨⟨(R u16 Z782 16),(zp true [21,37] [32] 0 1 (by decide)),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1604,(R (R (R (zp true [14,22,55] [] 0 0 (by decide)) u56 56) u87 87) u120 120),Z1604,Z1604⟩,⟨bk109.2.1.2.2.1,(zp false [17,63] [40] 1 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨Z3276,(zp false [20,24,53] [] 0 0 (by decide)),Z3276,Z3276⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 23 0 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨(R Z1089 u87 87),(R (R (zp true [55,61] [32] 0 1 (by decide)) u56 56) u120 120),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1889,(R (R (R (zp true [21,22,55] [] 0 0 (by decide)) u56 56) u87 87) u120 120),Z1889,Z1889⟩,⟨Z2626,(zp false [3,39,53] [] 0 0 (by decide)),Z2626,Z2626⟩⟩,⟨⟨Z323,(zb 47 3 (by decide)),Z323,Z323⟩,⟨Z1222,(R (R (zp true [7,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1222,Z1222⟩,⟨Z2076,(zp true [26,31,37] [] 0 0 (by decide)),Z2076,Z2076⟩,⟨(R (R Z2838 u87 87) u120 120),(R (zp false [5,53,63] [] 0 0 (by decide)) u70 70),(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [11,19] [32] 0 1 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1466,(zp true [11,31,62] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨bk43.2.1.2.2.1.2,(zp true [37,41,62] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨bk109.2.2.2.2.2.2,(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [22,47] [32] 0 1 (by decide)) u87 87),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1640,(R (R (zp true [14,28,55] [] 0 0 (by decide)) u56 56) u120 120),Z1640,Z1640⟩,⟨Z2456,(R (zp false [29,54] [40] 1 0 (by decide)) u94 94),Z2456,Z2456⟩,⟨Z3313,(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),Z3313,Z3313⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 28 4 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1106,(zp true [7,11,59] [] 0 0 (by decide)),Z1106,Z1106⟩,⟨Z1967,(zp true [21,47,62] [] 0 0 (by decide)),Z1967,Z1967⟩,⟨Z2678,(R (R (zp false [5,17,29] [] 0 0 (by decide)) u70 70) u94 94),Z2678,Z2678⟩⟩,⟨⟨(R u16 Z355 16),(zb 53 5 (by decide)),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R Z1279 u26 26),(zp true [11,14,35] [] 0 0 (by decide)),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(zp true [28,31,47] [] 0 0 (by decide)),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,⟨(R u90 Z2985 90),(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R u92 Z605 92),(zp true [11,59] [32] 0 1 (by decide)),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1521,(zp true [11,41,62] [] 0 0 (by decide)),Z1521,Z1521⟩,⟨bk45.1.2.2.2.1,(R (R (zp true [41,47,55] [] 0 0 (by decide)) u56 56) u120 120),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3195,(zp false [17,57,63] [] 0 0 (by decide)),Z3195,Z3195⟩⟩,⟨⟨Z959,(zp true [28,41] [32] 0 1 (by decide)),Z959,Z959⟩,⟨Z1754,(zp true [14,37,59] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨bk113.1.1.1.1.2.2,(zp false [3,6,23] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3351,(zp false [24,51,54] [] 0 0 (by decide)),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 11 3 (by decide)),(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),(R u1 Z18 1)⟩,⟨Z1018,(R (R (zp true [35,55] [32] 0 1 (by decide)) u56 56) u120 120),Z1018,Z1018⟩,⟨Z1841,(R (zp true [19,22,41] [] 0 0 (by decide)) u87 87),Z1841,Z1841⟩,⟨bk49.1.2.2.2.2.2,(zp false [3,18,51] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨Z190,(zb 37 0 (by decide)),Z190,Z190⟩,⟨Z1150,(zp true [7,21,62] [] 0 0 (by decide)),Z1150,Z1150⟩,⟨Z2017,(R (zp true [22,31,59] [] 0 0 (by decide)) u87 87),Z2017,Z2017⟩,⟨Z2751,(R (zp false [5,20,51] [] 0 0 (by decide)) u70 70),Z2751,Z2751⟩⟩,⟨⟨Z398,(m.conC 7 (by decide)),Z398,Z398⟩,⟨(R Z1383 u28 28),(zp true [11,21,59] [] 0 0 (by decide)),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨bk43.1.2.2.2.1.2,(zp true [31,38,41] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z3052,(zp false [17,18,54] [] 0 0 (by decide)),Z3052,Z3052⟩⟩,⟨⟨Z724,(zp true [19,26] [16] 1 0 (by decide)),Z724,Z724⟩,⟨Z1584,(zp true [14,21,35] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨(R u109 Z2328 109),(R (zp false [5,20] [46] 0 1 (by decide)) u70 70),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3258,(zp false [18,33,51] [] 0 0 (by decide)),Z3258,Z3258⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 18 1 (by decide)),(zp false [39,57,63] [] 0 0 (by decide)),bk1.1.2.1.2.1.2⟩,⟨Z1034,(zp true [41,61] [32] 0 1 (by decide)),Z1034,Z1034⟩,⟨Z1876,(zp true [19,37,62] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨(R Z269 u14 14),(zb 42 2 (by decide)),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1166,(zp true [7,31,59] [] 0 0 (by decide)),Z1166,Z1166⟩,⟨Z2049,(R (zp true [22,47,62] [] 0 0 (by decide)) u87 87),Z2049,Z2049⟩,⟨Z2785,(R (R (zp false [5,29,39] [] 0 0 (by decide)) u70 70) u94 94),Z2785,Z2785⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(zp true [7,31] [16] 0 0 (by decide)),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u92 Z1449 92),(zp true [11,28,31] [] 0 0 (by decide)),(R u92 Z1449 92),(R u92 Z1449 92)⟩,⟨bk107.2.1.1.2.1.1,(zp true [35,37,62] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨(R u92 Z3096 92),(zp false [17,23,54] [] 0 0 (by decide)),(R u92 Z3096 92),(R u92 Z3096 92)⟩⟩,⟨⟨(R u16 Z786 16),(R (R (zp true [21,55] [32] 0 1 (by decide)) u56 56) u120 120),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1611,(zp true [14,26,31] [] 0 0 (by decide)),Z1611,Z1611⟩,⟨(R u109 (R u78 Z2364 78) 109),(zp false [20,23] [46] 0 1 (by decide)),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3291,(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),Z3291,Z3291⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 23 5 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R Z1094 u87 87),(zp true [59,62] [32] 0 1 (by decide)),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨bk45.1.1.2.2.2.1,(R (R (zp true [21,28,55] [] 0 0 (by decide)) u56 56) u120 120),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,⟨(R Z2649 u56 56),(zp false [3,51,54] [] 0 0 (by decide)),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z333,(zb 48 2 (by decide)),Z333,Z333⟩,⟨Z1239,(zp true [7,47,62] [] 0 0 (by decide)),Z1239,Z1239⟩,⟨Z2082,(zp true [26,37,47] [] 0 0 (by decide)),Z2082,Z2082⟩,⟨Z2942,(zp false [6,17,30] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [11,26] [32] 0 1 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1477,(zp true [11,35,59] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨bk107.2.1.2.1.2.2,(zp true [37,47,62] [] 0 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨bk109.2.2.1.2.1,(zp false [17,30,39] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨(R Z905 u26 26),(R (zp true [22,61] [32] 0 1 (by decide)) u87 87),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R u92 Z1656 92),(zp true [14,31,38] [] 0 0 (by decide)),(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨(R Z2483 u80 80),(R (zp false [29,63] [46] 0 0 (by decide)) u94 94),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3317,(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z160,(zb 29 5 (by decide)),Z160,Z160⟩,⟨Z1110,(zp true [7,14,28] [] 0 0 (by decide)),Z1110,Z1110⟩,⟨Z1975,(zp true [21,59,61] [] 0 0 (by decide)),Z1975,Z1975⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [5,17,51] [] 0 0 (by decide)) u70 70),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z359,(m.conC 9 (by decide)),Z359,Z359⟩,⟨(R u90 Z1286 90),(R (R (zp true [11,14,55] [] 0 0 (by decide)) u56 56) u120 120),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (R (zp true [28,37,55] [] 0 0 (by decide)) u56 56) u120 120),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨(R u90 Z2991 90),(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [14,21] [32] 0 1 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R (R Z1540 u14 14) u26 26),(zp true [11,47,62] [] 0 0 (by decide)),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨bk45.1.2.1.2.2.1,(R (R (zp true [41,55,61] [] 0 0 (by decide)) u56 56) u120 120),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨(R Z3207 u94 94),(zp false [18,20,51] [] 0 0 (by decide)),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R Z985 u87 87),(zp true [28,61] [32] 0 1 (by decide)),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1778,(R (R (zp true [14,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1778,Z1778⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [3,9,29] [] 0 0 (by decide)) u94 94),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3359,(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 14 1 (by decide)),(R (zp false [29,57,63] [] 0 0 (by decide)) u94 94),bk65.1.1.1.1.1⟩,⟨Z1022,(zp true [37,47] [32] 0 1 (by decide)),Z1022,Z1022⟩,⟨Z1850,(R (R (zp true [19,26,55] [] 0 0 (by decide)) u56 56) u120 120),Z1850,Z1850⟩,⟨bk113.1.2.2.1.2.1,(zp false [3,20,23] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨Z194,(zb 38 1 (by decide)),Z194,Z194⟩,⟨Z1154,(zp true [7,26,47] [] 0 0 (by decide)),Z1154,Z1154⟩,⟨Z2025,(R (zp true [22,37,38] [] 0 0 (by decide)) u87 87),Z2025,Z2025⟩,⟨Z2759,(R (R (zp false [5,23,29] [] 0 0 (by decide)) u70 70) u94 94),Z2759,Z2759⟩⟩,⟨⟨(R (R Z403 u70 70) u80 80),(m.conC 6 (by decide)),(R (R Z403 u70 70) u80 80),(R (R Z403 u70 70) u80 80)⟩,⟨(R u92 Z1392 92),(R (zp true [11,22,47] [] 0 0 (by decide)) u87 87),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨bk43.1.2.1.2.2.2,(zp true [31,41,59] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨(R Z3074 u28 28),(zp false [17,20,24] [] 0 0 (by decide)),(R Z3074 u28 28),(R Z3074 u28 28)⟩⟩,⟨⟨Z750,(zp true [19,47] [32] 0 1 (by decide)),Z750,Z750⟩,⟨Z1588,(zp true [14,21,59] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨bk45.2.2.1.1.2.2,(zp false [6,23] [46] 0 1 (by decide)),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,⟨Z3263,(zp false [18,53,57] [] 0 0 (by decide)),Z3263,Z3263⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 20 0 (by decide)),(zp false [53,57,63] [] 0 0 (by decide)),bk1.1.2.1.2.2.2⟩,⟨Z1063,(zp true [47,59] [32] 0 1 (by decide)),Z1063,Z1063⟩,⟨Z1880,(R (R (zp true [19,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1880,Z1880⟩,⟨bk113.2.1.2.2.1,(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨(R Z273 u14 14),(zb 44 1 (by decide)),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1172,(R (R (zp true [7,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1172,Z1172⟩,⟨Z2054,(R (zp true [22,59,61] [] 0 0 (by decide)) u87 87),Z2054,Z2054⟩,⟨(R Z2809 u56 56),(R (R (zp false [5,29,57] [] 0 0 (by decide)) u70 70) u94 94),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u78 Z498 78),(zp true [7,47] [32] 0 1 (by decide)),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u92 (R u90 Z1453 90) 92),(zp true [11,31,35] [] 0 0 (by decide)),(R u92 (R u90 Z1453 90) 92),(R u92 (R u90 Z1453 90) 92)⟩,⟨(R u107 Z2241 107),(R (R (zp true [35,47,55] [] 0 0 (by decide)) u56 56) u120 120),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3105,(zp false [17,24,30] [] 0 0 (by decide)),Z3105,Z3105⟩⟩,⟨⟨(R u16 Z796 16),(zp true [21,62] [32] 0 1 (by decide)),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R Z1620 u87 87),(zp true [14,26,59] [] 0 0 (by decide)),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [23,30] [46] 0 1 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3297,(zp false [20,30,51] [] 0 0 (by decide)),Z3297,Z3297⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 24 3 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1098,(R (zp true [7,11,22] [] 0 0 (by decide)) u87 87),Z1098,Z1098⟩,⟨Z1939,(R (R (zp true [21,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z1939,Z1939⟩,⟨Z2663,(R (zp false [5,6,17] [] 0 0 (by decide)) u70 70),Z2663,Z2663⟩⟩,⟨⟨(R Z347 u87 87),(zb 51 0 (by decide)),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R (R Z1250 u87 87) u120 120),(zp true [7,59,61] [] 0 0 (by decide)),(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨Z2090,(zp true [26,41,47] [] 0 0 (by decide)),Z2090,Z2090⟩,⟨Z2960,(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),Z2960,Z2960⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [11,37] [32] 0 1 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1506,(zp true [11,37,59] [] 0 0 (by decide)),Z1506,Z1506⟩,⟨bk107.2.1.2.2.2.1,(zp true [37,59,62] [] 0 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨Z3171,(zp false [17,33,63] [] 0 0 (by decide)),Z3171,Z3171⟩⟩,⟨⟨(R u90 Z920 90),(zp true [26,41] [32] 0 1 (by decide)),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨(R (R Z1675 u80 80) u94 94),(zp true [14,31,59] [] 0 0 (by decide)),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨bk49.1.1.1.1.2.2,(zp false [30,63] [46] 0 1 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3322,(zp false [23,30,39] [] 0 0 (by decide)),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z164,(zb 31 2 (by decide)),Z164,Z164⟩,⟨Z1114,(R (R (zp true [7,14,55] [] 0 0 (by decide)) u56 56) u120 120),Z1114,Z1114⟩,⟨Z1986,(R (zp true [22,26,31] [] 0 0 (by decide)) u87 87),Z1986,Z1986⟩,⟨bk49.2.1.2.2.1,(R (zp false [5,17,63] [] 0 0 (by decide)) u70 70),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨(R u16 Z364 16),(m.conC 2 (by decide)),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u92 (R u90 Z1336 90) 92),(zp true [11,19,41] [] 0 0 (by decide)),(R u92 (R u90 Z1336 90) 92),(R u92 (R u90 Z1336 90) 92)⟩,⟨Z2175,(R (R (zp true [28,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z2175,Z2175⟩,⟨bk43.2.2.2.1.2.1,(zp false [9,17,39] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(zp true [14,35] [32] 0 1 (by decide)),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1572,(zp true [11,59,61] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk109.1.2.2.2.1,(R (R (zp true [47,55,62] [] 0 0 (by decide)) u56 56) u120 120),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3211,(zp false [18,23,57] [] 0 0 (by decide)),Z3211,Z3211⟩⟩,⟨⟨Z990,(zp true [31,41] [32] 0 1 (by decide)),Z990,Z990⟩,⟨Z1782,(zp true [14,47,59] [] 0 0 (by decide)),Z1782,Z1782⟩,⟨bk113.1.1.2.2.2.1,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨Z3378,(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 14 5 (by decide)),(zp false [30,53,57] [] 0 0 (by decide)),bk65.1.1.1.2.2.2⟩,⟨(R u92 Z1026 92),(zp true [37,62] [16] 1 0 (by decide)),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z1859,(zp true [19,31,59] [] 0 0 (by decide)),Z1859,Z1859⟩,⟨bk113.1.2.2.2.1,(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 41 0 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1158,(R (R (zp true [7,28,55] [] 0 0 (by decide)) u56 56) u120 120),Z1158,Z1158⟩,⟨Z2032,(R (R (R (zp true [22,38,55] [] 0 0 (by decide)) u56 56) u87 87) u120 120),Z2032,Z2032⟩,⟨Z2777,(R (zp false [5,23,51] [] 0 0 (by decide)) u70 70),Z2777,Z2777⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zb 62 4 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1403,(zp true [11,26,28] [] 0 0 (by decide)),Z1403,Z1403⟩,⟨bk107.1.2.2.2.2.1,(zp true [31,47,62] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨(R Z3078 u28 28),(zp false [17,20,51] [] 0 0 (by decide)),(R Z3078 u28 28),(R Z3078 u28 28)⟩⟩,⟨⟨(R Z773 u80 80),(zp true [21,26] [32] 0 1 (by decide)),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1592,(R (zp true [14,22,28] [] 0 0 (by decide)) u87 87),Z1592,Z1592⟩,⟨bk109.2.2.1.1.1,(zp false [6,54] [46] 0 1 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨Z3268,(zp false [20,23,51] [] 0 0 (by decide)),Z3268,Z3268⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 20 4 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1068,(R (R (zp true [55,59] [32] 0 1 (by decide)) u56 56) u120 120),Z1068,Z1068⟩,⟨Z1885,(R (R (zp true [19,55,61] [] 0 0 (by decide)) u56 56) u120 120),Z1885,Z1885⟩,⟨bk113.2.1.1.2.1,(zp false [3,33,39] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z310,(m.conC 4 (by decide)),Z310,Z310⟩,⟨Z1206,(R (R (zp true [7,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z1206,Z1206⟩,⟨Z2062,(zp true [26,28,37] [] 0 0 (by decide)),Z2062,Z2062⟩,⟨(R Z2834 u120 120),(R (zp false [5,39,53] [] 0 0 (by decide)) u70 70),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(zp true [7,61] [32] 0 1 (by decide)),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u92 Z1457 92),(zp true [11,31,47] [] 0 0 (by decide)),(R u92 Z1457 92),(R u92 Z1457 92)⟩,⟨bk43.2.1.2.2.1.1,(R (R (zp true [37,38,55] [] 0 0 (by decide)) u56 56) u120 120),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨bk109.2.2.2.1.2.2,(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),bk109.2.2.2.1.2.2,bk109.2.2.2.1.2.2⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [22,35] [32] 0 1 (by decide)) u87 87),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R Z1624 u87 87),(zp true [14,28,35] [] 0 0 (by decide)),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (zp false [29,39] [46] 0 1 (by decide)) u94 94),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3306,(zp false [20,39,51] [] 0 0 (by decide)),Z3306,Z3306⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 26 3 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1102,(zp true [7,11,37] [] 0 0 (by decide)),Z1102,Z1102⟩,⟨Z1956,(R (R (zp true [21,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1956,Z1956⟩,⟨Z2674,(R (zp false [5,6,63] [] 0 0 (by decide)) u70 70),Z2674,Z2674⟩⟩,⟨⟨(R Z351 u87 87),(zb 51 5 (by decide)),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1254,(zp true [11,14,21] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨(R Z2099 u120 120),(zp true [26,47,62] [] 0 0 (by decide)),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R u90 Z2976 90),(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R Z589 u28 28),(R (R (zp true [11,55] [16] 0 0 (by decide)) u56 56) u120 120),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R Z1514 u94 94),(R (R (zp true [11,38,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨bk107.2.1.1.2.2.1,(R (R (zp true [38,47,55] [] 0 0 (by decide)) u56 56) u120 120),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3181,(zp false [17,51,54] [] 0 0 (by decide)),Z3181,Z3181⟩⟩,⟨⟨Z936,(zp true [26,62] [32] 0 1 (by decide)),Z936,Z936⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [14,35,59] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨(R u49 Z2505 49),(R (R (zp false [3,5,29] [] 0 0 (by decide)) u70 70) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3328,(R (zp false [24,29,63] [] 0 0 (by decide)) u94 94),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z179,(zb 33 2 (by decide)),Z179,Z179⟩,⟨Z1128,(R (R (zp true [7,19,55] [] 0 0 (by decide)) u56 56) u120 120),Z1128,Z1128⟩,⟨(R Z1993 u70 70),(R (zp true [22,28,37] [] 0 0 (by decide)) u87 87),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨bk113.2.2.1.1.1,(R (zp false [5,18,57] [] 0 0 (by decide)) u70 70),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨(R u16 Z368 16),(m.conC 8 (by decide)),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R u92 (R u90 Z1347 90) 92),(zp true [11,21,26] [] 0 0 (by decide)),(R u92 (R u90 Z1347 90) 92),(R u92 (R u90 Z1347 90) 92)⟩,⟨Z2179,(R (R (zp true [28,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z2179,Z2179⟩,⟨bk107.2.2.2.2.1.2,(zp false [17,18,20] [] 0 0 (by decide)),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [14,47] [32] 0 1 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1576,(zp true [14,19,31] [] 0 0 (by decide)),Z1576,Z1576⟩,⟨bk109.2.1.1.2.2.2,(R (R (zp true [55,59,61] [] 0 0 (by decide)) u56 56) u120 120),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3235,(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),Z3235,Z3235⟩⟩,⟨⟨Z996,(R (R (zp true [31,55] [32] 0 0 (by decide)) u56 56) u120 120),Z996,Z996⟩,⟨bk107.1.1.2.1.2.2,(R (R (zp true [14,55,61] [] 0 0 (by decide)) u56 56) u120 120),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨Z2522,(zp false [3,17,51] [] 0 0 (by decide)),Z2522,Z2522⟩,⟨Z3388,(R (zp false [29,33,63] [] 0 0 (by decide)) u94 94),Z3388,Z3388⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 11 0 (by decide)),(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),bk1.1.1.2.1.2.1⟩,⟨Z1008,(zp true [35,37] [32] 0 1 (by decide)),Z1008,Z1008⟩,⟨bk107.1.2.1.1.1,(R (R (zp true [19,21,55] [] 0 0 (by decide)) u56 56) u120 120),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨bk49.1.2.2.2.1,(zp false [3,18,24] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨Z187,(zb 35 1 (by decide)),Z187,Z187⟩,⟨(R (R Z1146 u70 70) u94 94),(zp true [7,21,47] [] 0 0 (by decide)),(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z2006,(R (zp true [22,31,41] [] 0 0 (by decide)) u87 87),Z2006,Z2006⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [5,20,30] [] 0 0 (by decide)) u70 70),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z385,(m.conC 1 (by decide)),Z385,Z385⟩,⟨Z1371,(zp true [11,21,41] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨Z2205,(R (R (zp true [31,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z2205,Z2205⟩,⟨bk107.2.2.2.2.2.2,(zp false [17,18,33] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94),(zp true [14,61] [32] 0 1 (by decide)),(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94),(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94)⟩,⟨Z1581,(zp true [14,19,59] [] 0 0 (by decide)),Z1581,Z1581⟩,⟨bk109.1.2.1.2.1,(R (zp false [3,29] [46] 0 1 (by decide)) u94 94),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3246,(R (zp false [18,29,63] [] 0 0 (by decide)) u94 94),Z3246,Z3246⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 17 4 (by decide)),(zp false [33,51,63] [] 0 0 (by decide)),bk65.1.2.1.1.1⟩,⟨Z1031,(zp true [41,47] [32] 0 1 (by decide)),Z1031,Z1031⟩,⟨Z1870,(zp true [19,35,59] [] 0 0 (by decide)),Z1870,Z1870⟩,⟨Z2574,(zp false [3,24,39] [] 0 0 (by decide)),Z2574,Z2574⟩⟩,⟨⟨(R Z244 u70 70),(zb 41 5 (by decide)),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1163,(zp true [7,31,41] [] 0 0 (by decide)),Z1163,Z1163⟩,⟨Z2046,(R (R (R (zp true [22,47,55] [] 0 0 (by decide)) u56 56) u87 87) u120 120),Z2046,Z2046⟩,⟨(R Z2782 u120 120),(R (R (zp false [5,24,29] [] 0 0 (by decide)) u70 70) u94 94),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z474,(zp true [7,19] [32] 0 1 (by decide)),Z474,Z474⟩,⟨(R u92 Z1445 92),(zp true [11,26,59] [] 0 0 (by decide)),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨bk107.1.2.2.1.2.2,(zp true [31,59,62] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z3092,(zp false [17,23,33] [] 0 0 (by decide)),Z3092,Z3092⟩⟩,⟨⟨(R u16 Z783 16),(zp true [21,47] [32] 0 1 (by decide)),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1605,(R (zp true [14,22,59] [] 0 0 (by decide)) u87 87),Z1605,Z1605⟩,⟨bk109.2.1.2.2.2.1,(zp false [18,23] [46] 0 1 (by decide)),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,⟨Z3277,(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),Z3277,Z3277⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 23 1 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R Z1090 u87 87),(R (R (zp true [55,62] [16] 1 0 (by decide)) u56 56) u120 120),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1890,(zp true [21,26,37] [] 0 0 (by decide)),Z1890,Z1890⟩,⟨Z2628,(zp false [3,39,54] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨Z328,(zb 47 4 (by decide)),Z328,Z328⟩,⟨(R Z1223 u56 56),(R (R (zp true [7,47,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2077,(R (R (zp true [26,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z2077,Z2077⟩,⟨(R Z2839 u87 87),(zp false [6,17,18] [] 0 0 (by decide)),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [11,21] [16] 1 0 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1467,(zp true [11,35,41] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨bk43.2.1.1.2.2.2,(R (R (zp true [37,47,55] [] 0 0 (by decide)) u56 56) u120 120),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨bk109.2.2.2.2.2.1,(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (R (R (zp true [22,55] [16] 1 0 (by decide)) u56 56) u87 87) u120 120),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R u16 Z1641 16),(zp true [14,28,62] [] 0 0 (by decide)),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨Z2475,(R (zp false [29,54] [46] 0 1 (by decide)) u94 94),Z2475,Z2475⟩,⟨(R Z3314 u120 120),(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨Z141,(zb 29 0 (by decide)),Z141,Z141⟩,⟨Z1107,(zp true [7,11,61] [] 0 0 (by decide)),Z1107,Z1107⟩,⟨Z1969,(R (R (zp true [21,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1969,Z1969⟩,⟨(R Z2679 u120 120),(R (zp false [5,17,30] [] 0 0 (by decide)) u70 70),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨Z356,(zb 54 0 (by decide)),Z356,Z356⟩,⟨(R u90 Z1281 90),(zp true [11,14,37] [] 0 0 (by decide)),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (R (zp true [28,31,55] [] 0 0 (by decide)) u56 56) u120 120),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨(R u90 Z2987 90),(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u92 Z607 92),(zp true [11,61] [32] 0 1 (by decide)),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1523,(R (R (zp true [11,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1523,Z1523⟩,⟨bk45.2.1.1.1.1,(zp true [41,47,59] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3198,(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),Z3198,Z3198⟩⟩,⟨⟨Z960,(zp true [28,47] [32] 0 1 (by decide)),Z960,Z960⟩,⟨Z1755,(zp true [14,37,62] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3352,(R (zp false [29,30,33] [] 0 0 (by decide)) u94 94),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 11 4 (by decide)),(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),bk65.1.1.1.1.2.1⟩,⟨Z1019,(zp true [35,61] [32] 0 1 (by decide)),Z1019,Z1019⟩,⟨Z1843,(R (zp true [19,22,47] [] 0 0 (by decide)) u87 87),Z1843,Z1843⟩,⟨bk49.1.2.2.2.2.1,(zp false [3,18,54] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨Z191,(zb 37 3 (by decide)),Z191,Z191⟩,⟨Z1151,(R (R (R (zp true [7,22,55] [] 0 0 (by decide)) u56 56) u87 87) u120 120),Z1151,Z1151⟩,⟨Z2018,(R (zp true [22,31,61] [] 0 0 (by decide)) u87 87),Z2018,Z2018⟩,⟨Z2754,(R (zp false [5,20,53] [] 0 0 (by decide)) u70 70),Z2754,Z2754⟩⟩,⟨⟨(R (R Z400 u70 70) u80 80),(zb 61 2 (by decide)),(R (R Z400 u70 70) u80 80),(R (R Z400 u70 70) u80 80)⟩,⟨(R Z1385 u28 28),(zp true [11,21,61] [] 0 0 (by decide)),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨bk43.2.1.1.1.1,(R (R (zp true [31,38,55] [] 0 0 (by decide)) u56 56) u120 120),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z3053,(zp false [17,18,57] [] 0 0 (by decide)),Z3053,Z3053⟩⟩,⟨⟨(R u16 Z729 16),(zp true [19,26] [32] 0 1 (by decide)),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1585,(zp true [14,21,37] [] 0 0 (by decide)),Z1585,Z1585⟩,⟨Z2329,(R (zp false [5,23] [46] 0 1 (by decide)) u70 70),Z2329,Z2329⟩,⟨Z3260,(zp false [18,39,51] [] 0 0 (by decide)),Z3260,Z3260⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 18 2 (by decide)),(zp false [51,53,54] [] 0 0 (by decide)),bk1.1.2.1.1.2.2⟩,⟨(R u92 Z1035 92),(zp true [41,62] [32] 0 1 (by decide)),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1877,(R (R (zp true [19,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1877,Z1877⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z270,(zb 42 3 (by decide)),Z270,Z270⟩,⟨Z1167,(zp true [7,31,61] [] 0 0 (by decide)),Z1167,Z1167⟩,⟨Z2050,(R (R (R (zp true [22,55,59] [] 0 0 (by decide)) u56 56) u87 87) u120 120),Z2050,Z2050⟩,⟨(R Z2786 u120 120),(R (R (zp false [5,29,51] [] 0 0 (by decide)) u70 70) u94 94),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u78 Z492 78),(zp true [7,31] [32] 0 0 (by decide)),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u92 (R u90 Z1450 90) 92),(zp true [11,28,47] [] 0 0 (by decide)),(R u92 (R u90 Z1450 90) 92),(R u92 (R u90 Z1450 90) 92)⟩,⟨bk107.1.2.1.2.2.2,(R (R (zp true [35,38,55] [] 0 0 (by decide)) u56 56) u120 120),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨(R u92 Z3097 92),(zp false [17,23,57] [] 0 0 (by decide)),(R u92 Z3097 92),(R u92 Z3097 92)⟩⟩,⟨⟨(R u16 Z787 16),(zp true [21,59] [16] 1 0 (by decide)),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1614,(zp true [14,26,41] [] 0 0 (by decide)),Z1614,Z1614⟩,⟨(R u109 (R u78 Z2365 78) 109),(R (zp false [20,29] [46] 0 1 (by decide)) u94 94),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3293,(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),Z3293,Z3293⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 24 0 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1095,(zp true [61,62] [32] 0 1 (by decide)),Z1095,Z1095⟩,⟨bk109.1.1.2.1.1,(zp true [21,28,62] [] 0 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R Z2650 u56 56),(zp false [3,51,57] [] 0 0 (by decide)),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z335,(zb 48 3 (by decide)),Z335,Z335⟩,⟨Z1241,(R (R (zp true [7,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1241,Z1241⟩,⟨Z2084,(R (R (zp true [26,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z2084,Z2084⟩,⟨Z2946,(zp false [6,17,51] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [11,28] [32] 0 1 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1490,(zp true [11,37,41] [] 0 0 (by decide)),Z1490,Z1490⟩,⟨bk107.2.1.2.1.2.1,(R (R (zp true [37,55,59] [] 0 0 (by decide)) u56 56) u120 120),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3153,(zp false [17,30,51] [] 0 0 (by decide)),Z3153,Z3153⟩⟩,⟨⟨Z906,(zp true [26,28] [16] 1 0 (by decide)),Z906,Z906⟩,⟨(R u92 Z1658 92),(zp true [14,31,41] [] 0 0 (by decide)),(R u92 Z1658 92),(R u92 Z1658 92)⟩,⟨(R Z2484 u80 80),(R (zp false [29,63] [46] 0 1 (by decide)) u94 94),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3318,(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z161,(m.conC 5 (by decide)),Z161,Z161⟩,⟨Z1111,(zp true [7,14,31] [] 0 0 (by decide)),Z1111,Z1111⟩,⟨Z1980,(zp true [21,59,62] [] 0 0 (by decide)),Z1980,Z1980⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [5,17,53] [] 0 0 (by decide)) u70 70),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z360,(zb 57 0 (by decide)),Z360,Z360⟩,⟨(R u90 Z1287 90),(zp true [11,14,59] [] 0 0 (by decide)),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2155,(zp true [28,37,62] [] 0 0 (by decide)),Z2155,Z2155⟩,⟨(R u90 Z2992 90),(R (zp false [6,29,63] [] 0 0 (by decide)) u94 94),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(zp true [14,28] [32] 0 1 (by decide)),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R Z1541 u26 26),(R (R (zp true [11,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨(R u45 Z2312 45),(R (R (zp true [41,55,62] [] 0 0 (by decide)) u56 56) u120 120),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3208 u94 94),(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨Z986,(zp true [28,62] [32] 0 1 (by decide)),Z986,Z986⟩,⟨Z1779,(zp true [14,41,59] [] 0 0 (by decide)),Z1779,Z1779⟩,⟨bk113.1.1.2.1.1,(zp false [3,9,39] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨Z3372,(R (zp false [29,30,54] [] 0 0 (by decide)) u94 94),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 14 2 (by decide)),(zp false [30,33,51] [] 0 0 (by decide)),bk65.1.1.1.1.2.2⟩,⟨(R u92 Z1023 92),(R (R (zp true [37,55] [16] 1 0 (by decide)) u56 56) u120 120),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1853,(R (R (zp true [19,28,55] [] 0 0 (by decide)) u56 56) u120 120),Z1853,Z1853⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 38 2 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1155,(R (R (zp true [7,26,55] [] 0 0 (by decide)) u56 56) u120 120),Z1155,Z1155⟩,⟨Z2026,(R (zp true [22,37,47] [] 0 0 (by decide)) u87 87),Z2026,Z2026⟩,⟨(R Z2760 u56 56),(R (zp false [5,23,30] [] 0 0 (by decide)) u70 70),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R Z404 u80 80),(zb 62 1 (by decide)),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u92 Z1394 92),(R (R (R (zp true [11,22,55] [] 0 0 (by decide)) u56 56) u87 87) u120 120),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨bk43.1.2.1.2.2.1,(R (R (zp true [31,47,55] [] 0 0 (by decide)) u56 56) u120 120),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨(R Z3075 u28 28),(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),(R Z3075 u28 28),(R Z3075 u28 28)⟩⟩,⟨⟨Z764,(R (R (zp true [19,55] [16] 1 0 (by decide)) u56 56) u120 120),Z764,Z764⟩,⟨Z1589,(zp true [14,21,61] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨bk45.2.1.2.2.1,(R (zp false [6,29] [40] 1 0 (by decide)) u94 94),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3264,(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),Z3264,Z3264⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 20 1 (by decide)),(zp false [54,57,63] [] 0 0 (by decide)),bk1.1.2.2.1.1⟩,⟨Z1064,(zp true [47,61] [32] 0 1 (by decide)),Z1064,Z1064⟩,⟨Z1881,(zp true [19,47,61] [] 0 0 (by decide)),Z1881,Z1881⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [3,29,57] [] 0 0 (by decide)) u94 94),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z300,(zb 44 2 (by decide)),Z300,Z300⟩,⟨Z1201,(zp true [7,35,59] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨Z2056,(R (zp true [22,59,62] [] 0 0 (by decide)) u87 87),Z2056,Z2056⟩,⟨(R Z2810 u56 56),(R (R (zp false [5,29,63] [] 0 0 (by decide)) u70 70) u94 94),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u90 Z501 90),(R (R (zp true [7,55] [16] 1 0 (by decide)) u56 56) u120 120),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u92 (R u90 Z1454 90) 92),(zp true [11,31,37] [] 0 0 (by decide)),(R u92 (R u90 Z1454 90) 92),(R u92 (R u90 Z1454 90) 92)⟩,⟨Z2242,(R (R (zp true [35,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z2242,Z2242⟩,⟨bk45.2.2.2.2.1.1,(zp false [17,24,51] [] 0 0 (by decide)),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨(R u16 Z797 16),(R (zp true [22,28] [16] 1 0 (by decide)) u87 87),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1621,(zp true [14,26,61] [] 0 0 (by decide)),Z1621,Z1621⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [23,54] [46] 0 1 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3300,(zp false [20,30,53] [] 0 0 (by decide)),Z3300,Z3300⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 26 0 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1099,(zp true [7,11,26] [] 0 0 (by decide)),Z1099,Z1099⟩,⟨Z1943,(zp true [21,37,59] [] 0 0 (by decide)),Z1943,Z1943⟩,⟨Z2664,(R (zp false [5,6,23] [] 0 0 (by decide)) u70 70),Z2664,Z2664⟩⟩,⟨⟨Z348,(zb 51 1 (by decide)),Z348,Z348⟩,⟨(R (R Z1251 u87 87) u120 120),(zp true [7,59,62] [] 0 0 (by decide)),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨Z2093,(R (R (zp true [26,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z2093,Z2093⟩,⟨(R Z2971 u26 26),(zp false [6,18,63] [] 0 0 (by decide)),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z559,(zp true [11,41] [32] 0 1 (by decide)),Z559,Z559⟩,⟨Z1507,(zp true [11,37,61] [] 0 0 (by decide)),Z1507,Z1507⟩,⟨bk107.2.1.2.2.2.2,(zp true [37,61,62] [] 0 0 (by decide)),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,⟨Z3173,(zp false [17,39,51] [] 0 0 (by decide)),Z3173,Z3173⟩⟩,⟨⟨(R u90 Z926 90),(zp true [26,47] [32] 0 1 (by decide)),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [14,31,61] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk49.1.1.1.2.1,(R (zp false [3,5,6] [] 0 0 (by decide)) u70 70),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨Z3324,(zp false [23,53,63] [] 0 0 (by decide)),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z173,(m.conC 11 (by decide)),Z173,Z173⟩,⟨Z1115,(zp true [7,14,59] [] 0 0 (by decide)),Z1115,Z1115⟩,⟨Z1990,(R (zp true [22,26,47] [] 0 0 (by decide)) u87 87),Z1990,Z1990⟩,⟨bk113.2.2.1.2.1,(R (zp false [5,18,23] [] 0 0 (by decide)) u70 70),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z365,(zb 59 0 (by decide)),Z365,Z365⟩,⟨(R u92 (R u90 Z1337 90) 92),(zp true [11,19,47] [] 0 0 (by decide)),(R u92 (R u90 Z1337 90) 92),(R u92 (R u90 Z1337 90) 92)⟩,⟨Z2176,(zp true [28,47,62] [] 0 0 (by decide)),Z2176,Z2176⟩,⟨bk43.2.2.2.1.1,(R (zp false [9,29,39] [] 0 0 (by decide)) u94 94),bk43.2.2.2.1.1,bk43.2.2.2.1.1⟩⟩,⟨⟨bk109.1.1.1.2.1,(zp true [14,37] [32] 0 1 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1573,(zp true [11,59,62] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨bk109.2.1.1.1.1,(zp true [47,59,61] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3220,(zp false [18,23,63] [] 0 0 (by decide)),Z3220,Z3220⟩⟩,⟨⟨Z992,(zp true [31,47] [32] 0 1 (by decide)),Z992,Z992⟩,⟨bk43.1.1.2.1.2.2,(zp true [14,47,61] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.1.2.1.1.2.2,(zp false [3,17,30] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3380,(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 17 0 (by decide)),(zp false [33,39,51] [] 0 0 (by decide)),bk65.1.1.2.1.1⟩,⟨Z1027,(zp true [37,62] [32] 0 1 (by decide)),Z1027,Z1027⟩,⟨Z1862,(zp true [19,31,61] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨bk113.1.2.2.1.2.2,(zp false [3,23,39] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 41 1 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1159,(zp true [7,28,62] [] 0 0 (by decide)),Z1159,Z1159⟩,⟨Z2038,(R (zp true [22,38,59] [] 0 0 (by decide)) u87 87),Z2038,Z2038⟩,⟨Z2778,(R (zp false [5,23,53] [] 0 0 (by decide)) u70 70),Z2778,Z2778⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zb 62 5 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨(R u92 (R u90 Z1440 90) 92),(zp true [11,26,37] [] 0 0 (by decide)),(R u92 (R u90 Z1440 90) 92),(R u92 (R u90 Z1440 90) 92)⟩,⟨bk107.1.2.2.2.1.2,(R (R (zp true [31,55,59] [] 0 0 (by decide)) u56 56) u120 120),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨(R u92 Z3085 92),(zp false [17,20,53] [] 0 0 (by decide)),(R u92 Z3085 92),(R u92 Z3085 92)⟩⟩,⟨⟨(R Z774 u80 80),(zp true [21,28] [16] 1 0 (by decide)),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1599,(R (zp true [14,22,31] [] 0 0 (by decide)) u87 87),Z1599,Z1599⟩,⟨bk109.2.1.2.2.2.2,(zp false [17,23] [46] 0 1 (by decide)),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,⟨Z3270,(zp false [20,23,53] [] 0 0 (by decide)),Z3270,Z3270⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 20 5 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1076,(R (R (zp true [55,61] [16] 0 0 (by decide)) u56 56) u120 120),Z1076,Z1076⟩,⟨Z1886,(R (R (zp true [19,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1886,Z1886⟩,⟨bk113.2.1.1.1.2.2,(zp false [3,33,51] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z320,(zb 47 0 (by decide)),Z320,Z320⟩,⟨Z1207,(zp true [7,37,62] [] 0 0 (by decide)),Z1207,Z1207⟩,⟨Z2064,(zp true [26,28,47] [] 0 0 (by decide)),Z2064,Z2064⟩,⟨(R (R Z2835 u87 87) u120 120),(R (zp false [5,51,53] [] 0 0 (by decide)) u70 70),(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨(R u90 Z505 90),(zp true [7,62] [16] 1 0 (by decide)),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u92 Z1458 92),(R (R (zp true [11,31,55] [] 0 0 (by decide)) u56 56) u120 120),(R u92 Z1458 92),(R u92 Z1458 92)⟩,⟨bk43.2.1.2.1.1,(zp true [37,38,62] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨bk109.2.2.2.1.2.1,(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),bk109.2.2.2.1.2.1,bk109.2.2.2.1.2.1⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [22,37] [32] 0 1 (by decide)) u87 87),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1625,(zp true [14,28,37] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3309,(zp false [20,51,54] [] 0 0 (by decide)),Z3309,Z3309⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 26 5 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1103,(zp true [7,11,38] [] 0 0 (by decide)),Z1103,Z1103⟩,⟨Z1959,(R (R (zp true [21,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1959,Z1959⟩,⟨(R Z2675 u120 120),(R (zp false [5,17,20] [] 0 0 (by decide)) u70 70),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R Z352 u87 87),(zb 53 0 (by decide)),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R Z1275 u26 26),(zp true [11,14,26] [] 0 0 (by decide)),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R Z2100 u120 120),(R (R (zp true [26,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u90 Z2979 90),(zp false [6,23,63] [] 0 0 (by decide)),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨Z593,(R (R (zp true [11,55] [16] 1 0 (by decide)) u56 56) u120 120),Z593,Z593⟩,⟨(R Z1515 u94 94),(zp true [11,41,47] [] 0 0 (by decide)),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨bk107.2.2.1.1.1,(R (R (zp true [38,55,59] [] 0 0 (by decide)) u56 56) u120 120),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨Z3182,(zp false [17,51,57] [] 0 0 (by decide)),Z3182,Z3182⟩⟩,⟨⟨Z941,(zp true [28,31] [32] 0 1 (by decide)),Z941,Z941⟩,⟨Z1731,(zp true [14,35,62] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨bk113.1.1.1.2.1,(R (zp false [3,5,33] [] 0 0 (by decide)) u70 70),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3335,(zp false [24,30,53] [] 0 0 (by decide)),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z180,(zb 33 3 (by decide)),Z180,Z180⟩,⟨Z1134,(zp true [7,21,26] [] 0 0 (by decide)),Z1134,Z1134⟩,⟨(R Z1994 u70 70),(R (zp true [22,28,47] [] 0 0 (by decide)) u87 87),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨bk113.2.2.2.1.1,(R (zp false [5,18,63] [] 0 0 (by decide)) u70 70),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z369,(zb 59 3 (by decide)),Z369,Z369⟩,⟨(R u92 (R u90 Z1348 90) 92),(zp true [11,21,28] [] 0 0 (by decide)),(R u92 (R u90 Z1348 90) 92),(R u92 (R u90 Z1348 90) 92)⟩,⟨Z2201,(zp true [31,35,47] [] 0 0 (by decide)),Z2201,Z2201⟩,⟨bk107.2.2.2.1.2.2,(zp false [17,18,23] [] 0 0 (by decide)),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(R (R (zp true [14,55] [16] 1 0 (by decide)) u56 56) u120 120),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1577,(zp true [14,19,35] [] 0 0 (by decide)),Z1577,Z1577⟩,⟨bk109.2.1.1.1.2,(R (R (zp true [55,59,62] [] 0 0 (by decide)) u56 56) u120 120),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3236,(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),Z3236,Z3236⟩⟩,⟨⟨Z999,(R (R (zp true [31,55] [32] 0 1 (by decide)) u56 56) u120 120),Z999,Z999⟩,⟨bk107.1.1.2.2.1.2,(R (R (zp true [14,55,62] [] 0 0 (by decide)) u56 56) u120 120),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk49.1.2.1.2.2.2,(zp false [3,17,54] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3390,(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),Z3390,Z3390⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.1,(zb 11 1 (by decide)),(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),bk1.1.1.2.1.1⟩,⟨Z1016,(zp true [35,38] [32] 0 1 (by decide)),Z1016,Z1016⟩,⟨Z1837,(R (zp true [19,22,28] [] 0 0 (by decide)) u87 87),Z1837,Z1837⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨Z188,(zb 35 2 (by decide)),Z188,Z188⟩,⟨(R (R Z1147 u70 70) u94 94),(R (R (zp true [7,21,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨Z2012,(R (zp true [22,31,47] [] 0 0 (by decide)) u87 87),Z2012,Z2012⟩,⟨Z2734,(R (zp false [5,20,33] [] 0 0 (by decide)) u70 70),Z2734,Z2734⟩⟩,⟨⟨Z386,(zb 61 0 (by decide)),Z386,Z386⟩,⟨(R Z1381 u28 28),(zp true [11,21,47] [] 0 0 (by decide)),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2206,(zp true [31,37,59] [] 0 0 (by decide)),Z2206,Z2206⟩,⟨bk107.2.2.2.2.2.1,(zp false [17,18,39] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),(zp true [14,62] [32] 0 1 (by decide)),(R (R u78 (R Z722 u70 70) 78) u94 94),(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨Z1582,(zp true [14,21,26] [] 0 0 (by decide)),Z1582,Z1582⟩,⟨bk109.1.2.1.1.2,(zp false [3,39] [40] 1 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3252,(zp false [18,30,39] [] 0 0 (by decide)),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 17 5 (by decide)),(zp false [33,57,63] [] 0 0 (by decide)),(R u65 Z34 65)⟩,⟨(R u92 Z1032 92),(R (R (zp true [41,55] [16] 1 0 (by decide)) u56 56) u120 120),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z1873,(zp true [19,37,47] [] 0 0 (by decide)),Z1873,Z1873⟩,⟨Z2575,(zp false [3,24,51] [] 0 0 (by decide)),Z2575,Z2575⟩⟩,⟨⟨Z263,(zb 42 0 (by decide)),Z263,Z263⟩,⟨Z1164,(zp true [7,31,47] [] 0 0 (by decide)),Z1164,Z1164⟩,⟨Z2047,(R (zp true [22,47,59] [] 0 0 (by decide)) u87 87),Z2047,Z2047⟩,⟨(R Z2783 u120 120),(R (R (zp false [5,29,30] [] 0 0 (by decide)) u70 70) u94 94),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(zp true [7,26] [32] 0 1 (by decide)),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u92 Z1446 92),(zp true [11,26,61] [] 0 0 (by decide)),(R u92 Z1446 92),(R u92 Z1446 92)⟩,⟨bk107.1.2.2.1.1,(zp true [31,61,62] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨(R u92 Z3093 92),(zp false [17,23,51] [] 0 0 (by decide)),(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩,⟨⟨(R u16 Z784 16),(R (R (zp true [21,55] [16] 1 0 (by decide)) u56 56) u120 120),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1608,(R (zp true [14,22,62] [] 0 0 (by decide)) u87 87),Z1608,Z1608⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (zp false [18,29] [46] 0 1 (by decide)) u94 94),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3280,(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),Z3280,Z3280⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 23 2 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R Z1091 u87 87),(R (R (zp true [55,62] [32] 0 1 (by decide)) u56 56) u120 120),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨bk45.1.1.2.2.1,(zp true [21,26,62] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2636,(zp false [3,39,57] [] 0 0 (by decide)),Z2636,Z2636⟩⟩,⟨⟨Z330,(m.conC 10 (by decide)),Z330,Z330⟩,⟨(R Z1224 u56 56),(zp true [7,47,59] [] 0 0 (by decide)),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z2079,(zp true [26,35,47] [] 0 0 (by decide)),Z2079,Z2079⟩,⟨bk49.2.2.2.1.1,(zp false [6,17,23] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [11,21] [32] 0 1 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1468,(zp true [11,35,47] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨bk43.2.1.1.2.2.1,(zp true [37,47,59] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨bk109.2.2.2.2.1,(R (zp false [17,29,63] [] 0 0 (by decide)) u94 94),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨Z883,(R (R (R (zp true [22,55] [32] 0 1 (by decide)) u56 56) u87 87) u120 120),Z883,Z883⟩,⟨(R u16 Z1645 16),(zp true [14,31,35] [] 0 0 (by decide)),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨Z2478,(R (zp false [29,63] [40] 0 0 (by decide)) u94 94),Z2478,Z2478⟩,⟨(R Z3315 u120 120),(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨Z158,(zb 29 2 (by decide)),Z158,Z158⟩,⟨Z1108,(zp true [7,14,21] [] 0 0 (by decide)),Z1108,Z1108⟩,⟨Z1970,(R (R (zp true [21,55,61] [] 0 0 (by decide)) u56 56) u120 120),Z1970,Z1970⟩,⟨(R Z2680 u120 120),(R (zp false [5,17,33] [] 0 0 (by decide)) u70 70),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨Z357,(m.conC 3 (by decide)),Z357,Z357⟩,⟨(R u90 Z1283 90),(zp true [11,14,41] [] 0 0 (by decide)),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp true [28,31,62] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨(R u90 Z2988 90),(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R Z613 u80 80),(zp true [11,62] [32] 0 1 (by decide)),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1528,(zp true [11,47,59] [] 0 0 (by decide)),Z1528,Z1528⟩,⟨bk45.1.2.2.1.1,(zp true [41,47,62] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z3205,(zp false [18,20,30] [] 0 0 (by decide)),Z3205,Z3205⟩⟩,⟨⟨(R Z983 u87 87),(R (R (zp true [28,55] [16] 1 0 (by decide)) u56 56) u120 120),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1756,(R (R (zp true [14,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1756,Z1756⟩,⟨bk113.1.1.2.1.2.2,(zp false [3,6,39] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3353,(R (zp false [29,30,39] [] 0 0 (by decide)) u94 94),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 11 5 (by decide)),(R (zp false [29,53,63] [] 0 0 (by decide)) u94 94),bk65.1.1.1.2.1⟩,⟨(R u92 Z1020 92),(zp true [37,38] [32] 0 1 (by decide)),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1847,(R (R (R (zp true [19,22,55] [] 0 0 (by decide)) u56 56) u87 87) u120 120),Z1847,Z1847⟩,⟨bk49.1.2.1.1.2.2,(zp false [3,18,57] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z192,(zb 37 4 (by decide)),Z192,Z192⟩,⟨Z1152,(R (zp true [7,22,62] [] 0 0 (by decide)) u87 87),Z1152,Z1152⟩,⟨Z2020,(R (zp true [22,31,62] [] 0 0 (by decide)) u87 87),Z2020,Z2020⟩,⟨(R Z2756 u56 56),(R (zp false [5,20,54] [] 0 0 (by decide)) u70 70),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),(zb 61 4 (by decide)),(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨(R u92 Z1388 92),(zp true [11,21,62] [] 0 0 (by decide)),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨bk43.1.2.2.1.2.1,(zp true [31,41,47] [] 0 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨Z3063,(zp false [17,18,63] [] 0 0 (by decide)),Z3063,Z3063⟩⟩,⟨⟨(R u16 Z730 16),(zp true [19,35] [32] 0 1 (by decide)),(R u16 Z730 16),(R u16 Z730 16)⟩,⟨Z1586,(zp true [14,21,47] [] 0 0 (by decide)),Z1586,Z1586⟩,⟨bk45.2.2.1.1.2.1,(R (R (zp false [5,29] [40] 1 0 (by decide)) u70 70) u94 94),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3261,(zp false [18,51,53] [] 0 0 (by decide)),Z3261,Z3261⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 18 4 (by decide)),(zp false [51,53,57] [] 0 0 (by decide)),bk1.1.2.1.2.1.1⟩,⟨Z1042,(R (R (zp true [47,55] [16] 1 0 (by decide)) u56 56) u120 120),Z1042,Z1042⟩,⟨Z1878,(zp true [19,41,47] [] 0 0 (by decide)),Z1878,Z1878⟩,⟨bk49.2.1.1.1.1,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩⟩,⟨⟨(R Z271 u14 14),(zb 42 4 (by decide)),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1168,(zp true [7,31,62] [] 0 0 (by decide)),Z1168,Z1168⟩,⟨Z2051,(R (R (R (zp true [22,55,61] [] 0 0 (by decide)) u56 56) u87 87) u120 120),Z2051,Z2051⟩,⟨Z2787,(R (R (zp false [5,29,53] [] 0 0 (by decide)) u70 70) u94 94),Z2787,Z2787⟩⟩,⟨⟨(R u78 Z496 78),(zp true [7,31] [32] 0 1 (by decide)),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u92 (R u90 Z1451 90) 92),(R (R (zp true [11,28,55] [] 0 0 (by decide)) u56 56) u120 120),(R u92 (R u90 Z1451 90) 92),(R u92 (R u90 Z1451 90) 92)⟩,⟨bk107.1.2.1.2.2.1,(zp true [35,41,47] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨(R u92 Z3098 92),(zp false [17,23,63] [] 0 0 (by decide)),(R u92 Z3098 92),(R u92 Z3098 92)⟩⟩,⟨⟨(R u16 Z794 16),(zp true [21,59] [32] 0 1 (by decide)),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1617,(zp true [14,26,47] [] 0 0 (by decide)),Z1617,Z1617⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3294,(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),Z3294,Z3294⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 24 1 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1096,(zp true [7,11,14] [] 0 0 (by decide)),Z1096,Z1096⟩,⟨bk109.1.1.2.1.2,(R (R (zp true [21,31,55] [] 0 0 (by decide)) u56 56) u120 120),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨(R Z2651 u56 56),(zp false [3,51,63] [] 0 0 (by decide)),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z341,(zb 48 4 (by decide)),Z341,Z341⟩,⟨Z1244,(R (R (zp true [7,55,61] [] 0 0 (by decide)) u56 56) u120 120),Z1244,Z1244⟩,⟨Z2086,(zp true [26,37,62] [] 0 0 (by decide)),Z2086,Z2086⟩,⟨Z2949,(zp false [6,17,53] [] 0 0 (by decide)),Z2949,Z2949⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [11,31] [32] 0 1 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1503,(zp true [11,37,47] [] 0 0 (by decide)),Z1503,Z1503⟩,⟨bk107.2.1.2.2.1.1,(R (R (zp true [37,55,61] [] 0 0 (by decide)) u56 56) u120 120),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨Z3158,(zp false [17,30,63] [] 0 0 (by decide)),Z3158,Z3158⟩⟩,⟨⟨(R Z907 u26 26),(zp true [26,28] [32] 0 1 (by decide)),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1660,(zp true [14,31,47] [] 0 0 (by decide)),Z1660,Z1660⟩,⟨(R Z2485 u80 80),(zp false [30,54] [46] 0 1 (by decide)),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3320,(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z162,(zb 31 0 (by decide)),Z162,Z162⟩,⟨Z1112,(zp true [7,14,41] [] 0 0 (by decide)),Z1112,Z1112⟩,⟨Z1981,(zp true [21,61,62] [] 0 0 (by decide)),Z1981,Z1981⟩,⟨bk49.2.2.1.2.1,(R (zp false [5,17,54] [] 0 0 (by decide)) u70 70),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨(R u16 Z361 16),(zb 57 3 (by decide)),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1306,(zp true [11,14,61] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨Z2172,(zp true [28,41,47] [] 0 0 (by decide)),Z2172,Z2172⟩,⟨Z2993,(zp false [6,51,54] [] 0 0 (by decide)),Z2993,Z2993⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(zp true [14,31] [16] 1 0 (by decide)),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R (R Z1544 u14 14) u26 26),(R (R (zp true [11,55,61] [] 0 0 (by decide)) u56 56) u120 120),(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨bk109.1.2.2.2.2.2,(R (R (zp true [47,55,59] [] 0 0 (by decide)) u56 56) u120 120),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨(R Z3209 u94 94),(zp false [18,23,39] [] 0 0 (by decide)),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R Z988 u87 87),(zp true [31,35] [32] 0 1 (by decide)),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1780,(zp true [14,41,62] [] 0 0 (by decide)),Z1780,Z1780⟩,⟨bk113.1.2.1.1.1,(zp false [3,17,18] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3373,(R (zp false [29,30,63] [] 0 0 (by decide)) u94 94),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 14 3 (by decide)),(zp false [30,39,51] [] 0 0 (by decide)),bk65.1.1.2.1.2.1⟩,⟨(R u92 Z1024 92),(R (R (zp true [37,55] [32] 0 1 (by decide)) u56 56) u120 120),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1856,(zp true [19,31,47] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨bk113.1.2.1.2.2.1,(zp false [3,20,39] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 38 3 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1156,(zp true [7,26,62] [] 0 0 (by decide)),Z1156,Z1156⟩,⟨Z2028,(R (R (R (zp true [22,37,55] [] 0 0 (by decide)) u56 56) u87 87) u120 120),Z2028,Z2028⟩,⟨Z2768,(R (zp false [5,23,33] [] 0 0 (by decide)) u70 70),Z2768,Z2768⟩⟩,⟨⟨(R (R Z405 u70 70) u80 80),(zb 62 2 (by decide)),(R (R Z405 u70 70) u80 80),(R (R Z405 u70 70) u80 80)⟩,⟨(R u92 Z1395 92),(R (zp true [11,22,59] [] 0 0 (by decide)) u87 87),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨bk43.2.1.1.2.1.2,(zp true [31,47,59] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨(R Z3076 u28 28),(zp false [17,20,30] [] 0 0 (by decide)),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨Z767,(R (R (zp true [19,55] [32] 0 1 (by decide)) u56 56) u120 120),Z767,Z767⟩,⟨Z1590,(zp true [14,21,62] [] 0 0 (by decide)),Z1590,Z1590⟩,⟨bk45.2.1.2.2.2.1,(R (zp false [6,29] [46] 0 1 (by decide)) u94 94),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨Z3265,(zp false [20,23,30] [] 0 0 (by decide)),Z3265,Z3265⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 20 2 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1065,(zp true [47,62] [32] 0 1 (by decide)),Z1065,Z1065⟩,⟨Z1882,(zp true [19,47,62] [] 0 0 (by decide)),Z1882,Z1882⟩,⟨bk113.2.1.2.1.1,(R (zp false [3,29,63] [] 0 0 (by decide)) u94 94),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z308,(zb 44 4 (by decide)),Z308,Z308⟩,⟨Z1203,(zp true [7,37,38] [] 0 0 (by decide)),Z1203,Z1203⟩,⟨Z2058,(R (zp true [22,61,62] [] 0 0 (by decide)) u87 87),Z2058,Z2058⟩,⟨Z2827,(R (zp false [5,30,63] [] 0 0 (by decide)) u70 70),Z2827,Z2827⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R (R (zp true [7,55] [32] 0 1 (by decide)) u56 56) u120 120),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u92 (R u90 Z1455 90) 92),(zp true [11,31,38] [] 0 0 (by decide)),(R u92 (R u90 Z1455 90) 92),(R u92 (R u90 Z1455 90) 92)⟩,⟨bk43.2.1.2.1.2.2,(R (R (zp true [35,55,61] [] 0 0 (by decide)) u56 56) u120 120),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨bk45.2.2.2.1.1,(zp false [17,24,63] [] 0 0 (by decide)),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [22,28] [32] 0 1 (by decide)) u87 87),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R Z1622 u87 87),(zp true [14,26,62] [] 0 0 (by decide)),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨Z3302,(zp false [20,30,63] [] 0 0 (by decide)),Z3302,Z3302⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 26 1 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1100,(zp true [7,11,28] [] 0 0 (by decide)),Z1100,Z1100⟩,⟨Z1944,(R (R (zp true [21,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1944,Z1944⟩,⟨Z2668,(R (R (zp false [5,6,29] [] 0 0 (by decide)) u70 70) u94 94),Z2668,Z2668⟩⟩,⟨⟨(R Z349 u87 87),(zb 51 2 (by decide)),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R (R Z1252 u87 87) u120 120),(zp true [7,61,62] [] 0 0 (by decide)),(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨(R Z2096 u120 120),(R (R (zp true [26,47,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R Z2972 u26 26),(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨Z565,(zp true [11,47] [16] 1 0 (by decide)),Z565,Z565⟩,⟨Z1509,(zp true [11,37,62] [] 0 0 (by decide)),Z1509,Z1509⟩,⟨bk107.2.1.2.2.1.2,(zp true [38,41,47] [] 0 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨Z3176,(zp false [17,39,53] [] 0 0 (by decide)),Z3176,Z3176⟩⟩,⟨⟨(R u90 Z927 90),(R (R (zp true [26,55] [16] 1 0 (by decide)) u56 56) u120 120),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [14,31,62] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [3,5,20] [] 0 0 (by decide)) u70 70),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3325,(zp false [23,57,63] [] 0 0 (by decide)),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z174,(zb 33 0 (by decide)),Z174,Z174⟩,⟨Z1122,(zp true [7,14,61] [] 0 0 (by decide)),Z1122,Z1122⟩,⟨(R Z1991 u70 70),(R (R (R (zp true [22,26,55] [] 0 0 (by decide)) u56 56) u87 87) u120 120),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨bk113.2.2.1.1.2.2,(R (R (zp false [5,18,29] [] 0 0 (by decide)) u70 70) u94 94),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z366,(zb 59 1 (by decide)),Z366,Z366⟩,⟨(R u90 Z1341 90),(R (R (zp true [11,19,55] [] 0 0 (by decide)) u56 56) u120 120),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2177,(R (R (zp true [28,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z2177,Z2177⟩,⟨bk43.2.2.2.2.2.1,(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨bk109.1.1.1.1.2,(zp true [14,41] [32] 0 1 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1574,(zp true [11,61,62] [] 0 0 (by decide)),Z1574,Z1574⟩,⟨bk109.1.2.2.1.2,(zp true [47,59,62] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3232,(zp false [18,24,51] [] 0 0 (by decide)),Z3232,Z3232⟩⟩,⟨⟨Z993,(R (R (zp true [31,55] [16] 0 0 (by decide)) u56 56) u120 120),Z993,Z993⟩,⟨bk43.1.1.2.2.1.2,(zp true [14,47,62] [] 0 0 (by decide)),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,⟨bk113.1.1.1.1.1,(zp false [3,17,33] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,⟨Z3382,(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 17 1 (by decide)),(zp false [33,51,53] [] 0 0 (by decide)),bk65.1.1.2.2.2.1⟩,⟨Z1028,(zp true [38,47] [16] 1 0 (by decide)),Z1028,Z1028⟩,⟨Z1863,(zp true [19,31,62] [] 0 0 (by decide)),Z1863,Z1863⟩,⟨bk113.2.1.1.1.1,(zp false [3,23,51] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 41 2 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1160,(zp true [7,31,35] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨Z2041,(R (zp true [22,41,47] [] 0 0 (by decide)) u87 87),Z2041,Z2041⟩,⟨Z2779,(R (zp false [5,23,54] [] 0 0 (by decide)) u70 70),Z2779,Z2779⟩⟩,⟨⟨Z455,(zp true [7,11] [16] 1 0 (by decide)),Z455,Z455⟩,⟨(R u92 (R u90 Z1441 90) 92),(zp true [11,26,41] [] 0 0 (by decide)),(R u92 (R u90 Z1441 90) 92),(R u92 (R u90 Z1441 90) 92)⟩,⟨bk107.2.1.1.1.1,(R (R (zp true [31,55,61] [] 0 0 (by decide)) u56 56) u120 120),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨(R u92 Z3087 92),(zp false [17,20,54] [] 0 0 (by decide)),(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩,⟨⟨(R Z775 u80 80),(zp true [21,28] [32] 0 1 (by decide)),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1601,(R (zp true [14,22,41] [] 0 0 (by decide)) u87 87),Z1601,Z1601⟩,⟨bk109.2.2.1.1.2,(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),bk109.2.2.1.1.2,bk109.2.2.1.1.2⟩,⟨Z3271,(zp false [20,23,63] [] 0 0 (by decide)),Z3271,Z3271⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 22 0 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1077,(R (R (zp true [55,61] [16] 1 0 (by decide)) u56 56) u120 120),Z1077,Z1077⟩,⟨Z1887,(zp true [19,61,62] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨bk113.2.1.1.2.2.2,(zp false [3,33,63] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z321,(zb 47 1 (by decide)),Z321,Z321⟩,⟨Z1209,(R (R (zp true [7,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1209,Z1209⟩,⟨Z2067,(R (R (zp true [26,28,55] [] 0 0 (by decide)) u56 56) u120 120),Z2067,Z2067⟩,⟨(R (R Z2836 u87 87) u120 120),(R (zp false [5,51,54] [] 0 0 (by decide)) u70 70),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨Z512,(zp true [7,62] [32] 0 1 (by decide)),Z512,Z512⟩,⟨(R u92 Z1459 92),(zp true [11,31,59] [] 0 0 (by decide)),(R u92 Z1459 92),(R u92 Z1459 92)⟩,⟨bk43.2.1.2.2.2.1,(zp true [37,41,47] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨bk109.2.2.2.1.1,(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),bk109.2.2.2.1.1,bk109.2.2.2.1.1⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [22,38] [32] 0 1 (by decide)) u87 87),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R u16 Z1633 16),(zp true [14,28,41] [] 0 0 (by decide)),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨Z2435,(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),Z2435,Z2435⟩,⟨(R Z3311 u120 120),(zp false [20,53,57] [] 0 0 (by decide)),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 28 0 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1104,(zp true [7,11,47] [] 0 0 (by decide)),Z1104,Z1104⟩,⟨Z1962,(zp true [21,47,59] [] 0 0 (by decide)),Z1962,Z1962⟩,⟨(R Z2676 u120 120),(R (zp false [5,17,23] [] 0 0 (by decide)) u70 70),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨Z353,(zb 53 2 (by decide)),Z353,Z353⟩,⟨(R Z1276 u26 26),(zp true [11,14,28] [] 0 0 (by decide)),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R Z2101 u120 120),(R (R (zp true [26,55,61] [] 0 0 (by decide)) u56 56) u120 120),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨Z2983,(zp false [6,24,51] [] 0 0 (by decide)),Z2983,Z2983⟩⟩,⟨⟨(R u92 Z594 92),(R (R (zp true [11,55] [32] 0 0 (by decide)) u56 56) u120 120),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R Z1516 u94 94),(R (R (zp true [11,41,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨Z2294,(R (R (zp true [38,55,61] [] 0 0 (by decide)) u56 56) u120 120),Z2294,Z2294⟩,⟨Z3184,(zp false [17,51,63] [] 0 0 (by decide)),Z3184,Z3184⟩⟩,⟨⟨Z953,(zp true [28,35] [32] 0 1 (by decide)),Z953,Z953⟩,⟨Z1742,(zp true [14,37,47] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [3,5,39] [] 0 0 (by decide)) u70 70),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3337,(zp false [24,39,51] [] 0 0 (by decide)),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z182,(zb 33 4 (by decide)),Z182,Z182⟩,⟨(R (R Z1142 u70 70) u94 94),(zp true [7,21,35] [] 0 0 (by decide)),(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨(R Z1995 u70 70),(R (zp true [22,28,59] [] 0 0 (by decide)) u87 87),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [5,20,23] [] 0 0 (by decide)) u70 70),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨(R u16 Z370 16),(zb 59 4 (by decide)),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R u92 (R u90 Z1349 90) 92),(zp true [11,21,35] [] 0 0 (by decide)),(R u92 (R u90 Z1349 90) 92),(R u92 (R u90 Z1349 90) 92)⟩,⟨Z2202,(R (R (zp true [31,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z2202,Z2202⟩,⟨bk107.2.2.2.1.2.1,(zp false [17,18,24] [] 0 0 (by decide)),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94),(R (R (zp true [14,55] [32] 0 1 (by decide)) u56 56) u120 120),(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94),(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94)⟩,⟨Z1578,(zp true [14,19,41] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨bk109.1.2.1.2.2.2,(R (R (zp true [55,61,62] [] 0 0 (by decide)) u56 56) u120 120),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3237,(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),Z3237,Z3237⟩⟩,⟨⟨Z1001,(zp true [31,59] [32] 0 1 (by decide)),Z1001,Z1001⟩,⟨bk107.1.1.2.2.1.1,(zp true [14,59,61] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk49.1.2.2.1.1,(zp false [3,17,63] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3412,(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),Z3412,Z3412⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
