import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def s10709 : Store4 := (node (node (node (node (node (lf 90119) (lf 5302231115) (lf 123156241842200) (lf 855777391849898026)) (node (lf 88859811084653856798556166) (lf 7047258181) (lf 927847086018904128) (lf 88859811084653856798556166)) (node (lf 15839109290) (lf 8523817079) (lf 8265006128515753967656) (lf 15839109290)) (node (lf 34638710399019) (lf 3162411) (lf 74770817613832) (lf 34638710399019))) (node (node (lf 1122313) (lf 123709085573321) (lf 1144050657881211000) (lf 130849266171952)) (node (lf 26940786647049) (lf 66527500509225) (lf 136347495153688) (lf 26940786647049)) (node (lf 105015105904783) (lf 9445854497302812360920) (lf 9372062976718496792620) (lf 105015105904783)) (node (lf 69823350956063) (lf 3440973) (lf 8560226073697495678984) (lf 69823350956063))) (node (node (lf 113261375783055) (lf 2023641) (lf 112159850332190) (lf 113261375783055)) (node (lf 1044936279962452104) (lf 15906726093) (lf 1008911876090232856) (lf 1044936279962452104)) (node (lf 11289920815357025861650) (lf 2105473) (lf 1144037459110920250) (lf 11289920815357025861650)) (node (lf 1581121) (lf 3260781) (lf 129749620228108) (lf 1581121))) (node (node (lf 6510092319) (lf 1040479) (lf 864785696119324716) (lf 6510092319)) (node (lf 24741897609229) (lf 17248936169) (lf 1008900880973791262) (lf 24741897609229)) (node (lf 105015642841255) (lf 17249018081) (lf 1144050653250650196) (lf 105015642841255)) (node (lf 125358017388738) (lf 3506559) (lf 8560036937906308562980) (lf 125358017388738)))) (node (node (node (lf 1597575) (lf 100344827939109294114947084) (lf 136352529055774) (lf 855777391849996330)) (node (lf 6715398561535624495238) (lf 15638241445) (lf 1144019868133081152) (lf 6715398561535624495238)) (node (lf 34637904994347) (lf 17114800375) (lf 9371954888128416448552) (lf 34637904994347)) (node (lf 1423172670715281452) (lf 3211569) (lf 7674647250169005228040) (lf 1423172670715281452))) (node (node (lf 110510650499207) (lf 114912724066449) (lf 105562780467224) (lf 1044936275599523896)) (node (lf 57728186064937) (lf 13282196222757233557544) (lf 783720896249823256) (lf 57728186064937)) (node (lf 131404458746023) (lf 17181868268) (lf 1008901980485533742) (lf 131404458746023)) (node (lf 34638576082975) (lf 3391829) (lf 9445669789237164769288) (lf 34638576082975))) (node (node (lf 13959831694) (lf 8120901717) (lf 139647641436190) (lf 13959831694)) (node (lf 90068884532267570048622626) (lf 15906480301) (lf 1008919572671741976) (lf 90068884532267570048622626)) (node (lf 1466533) (lf 70926620958785) (lf 8265060184905422045248) (lf 1466533)) (node (lf 4362575929) (lf 3375481) (lf 107756703416332) (lf 4362575929))) (node (node (lf 417827) (lf 15101264080) (lf 94567664353324) (lf 417827)) (node (lf 33538393350181) (lf 140753462165712) (lf 864786790262095902) (lf 33538393350181)) (node (lf 1515577) (lf 3187075) (lf 7674485120582419595272) (lf 1515577)) (node (lf 15503777927) (lf 9664225304) (lf 1044925280483147812) (lf 15503777927)))) (node (node (node (lf 1006706695) (lf 100949364644900102929465414) (lf 1116987276527599660) (lf 1071950177185005610)) (node (lf 8486322024707295297670) (lf 15369543845) (lf 113259362025550) (lf 8486322024707295297670)) (node (lf 61027123601455) (lf 17114783975) (lf 864785690750566444) (lf 61027123601455)) (node (lf 35738356244527) (lf 3424567) (lf 1044909887320457224) (lf 35738356244527))) (node (node (lf 2885787659) (lf 14027399313) (lf 123154966773784) (lf 1044942872669356092)) (node (lf 92919941079177) (lf 9150634525732254580904) (lf 918828887084204056) (lf 92919941079177)) (node (lf 26941189365801) (lf 17181868268) (lf 9371810776238875213870) (lf 26941189365801)) (node (lf 69823216672815) (lf 3490135) (lf 1062939679260966924) (lf 69823216672815))) (node (node (lf 2080563219) (lf 15101272265) (lf 918826692624613416) (lf 2080563219)) (node (lf 128654404575394) (lf 17114718443) (lf 774711497837576222) (lf 128654404575394)) (node (lf 16443187365) (lf 17249067233) (lf 1008911876090396736) (lf 16443187365)) (node (lf 140750441922744) (lf 3506553) (lf 747675607495917582) (lf 140750441922744))) (node (node (lf 11611218085) (lf 876645) (lf 1008901983707070510) (lf 11611218085)) (node (lf 59927477755949) (lf 2007157) (lf 105557411708958) (lf 59927477755949)) (node (lf 66524279021593) (lf 3285391) (lf 7231862342004387381256) (lf 66524279021593)) (node (lf 99135754527527676485877828) (lf 105562780467235) (lf 1062939679261163556) (lf 99135754527527676485877828)))) (node (node (node (lf 11208302727) (lf 44535523156041) (lf 1116999922857476160) (lf 107756703416368)) (node (lf 57727112241189) (lf 16040927463) (lf 1117015862554853472) (lf 57727112241189)) (node (lf 61027123585039) (lf 70926621024313) (lf 900814489111822380) (lf 61027123585039)) (node (lf 35738356211743) (lf 3350935) (lf 7674728314962298044424) (lf 35738356211743))) (node (node (lf 9961448981879698046982) (lf 102762974726248130400632900) (lf 94567664025630) (lf 9961448981879698046982)) (node (lf 101716168319113) (lf 15906726059) (lf 1144008871808172056) (lf 101716168319113)) (node (lf 1369129474381430824) (lf 115457138711704186634616894) (lf 864791188308705334) (lf 1369129474381430824)) (node (lf 140200551833775) (lf 3514795) (lf 855777391849848844) (lf 140200551833775))) (node (node (lf 2080563215) (lf 761939) (lf 1116985076229275688) (lf 2080563215)) (node (lf 33538393350187) (lf 17114718383) (lf 864785690750451742) (lf 33538393350187)) (node (lf 34638441930791) (lf 17249018049) (lf 9371954901322555981888) (lf 34638441930791)) (node (lf 46734412161093) (lf 3359103) (lf 936826793187835918) (lf 46734412161093))) (node (node (lf 1368103) (lf 1925349) (lf 105562780467258) (lf 1368103)) (node (lf 59926403915789) (lf 2007283) (lf 1144026463994478622) (lf 59926403915789)) (node (lf 12953526441) (lf 3490079) (lf 7231871349203642138632) (lf 12953526441)) (node (lf 114912455598217) (lf 123154966773827) (lf 1044926379994775590) (lf 114912455598217))))) (node (node (node (node (lf 155655) (lf 1679437) (lf 123158389325848) (lf 1062942977795948586)) (node (lf 127005338443943) (lf 7852630117) (lf 105562780631104) (lf 127005338443943)) (node (lf 15839109284) (lf 8121147447) (lf 9150449844055423057960) (lf 15839109284)) (node (lf 33539064487979) (lf 3195179) (lf 882780298319101960) (lf 33539064487979))) (node (node (lf 40134926082057) (lf 15101206735) (lf 9663922200) (lf 140746078781488)) (node (lf 57727649128485) (lf 13282196222757368004648) (lf 774711497837576216) (lf 57727649128485)) (node (lf 131404458746027) (lf 9445854497302812360888) (lf 819750793585803310) (lf 131404458746027)) (node (lf 34638576148527) (lf 3457357) (lf 8707800026287440527368) (lf 34638576148527))) (node (node (lf 9731948680) (lf 135254427353238) (lf 9664364574) (lf 9731948680)) (node (lf 32438747504683) (lf 1941733) (lf 1116998268757737496) (lf 32438747504683)) (node (lf 16308953267) (lf 70927023808609) (lf 8265042170506912530496) (lf 16308953267)) (node (lf 4362592313) (lf 3482023) (lf 140746078683148) (lf 4362592313))) (node (node (lf 6510092313) (lf 778271) (lf 900814493138354220) (lf 6510092313)) (node (lf 33538124898317) (lf 15906709713) (lf 1116987273641295902) (lf 33538124898317)) (node (lf 135802505322663) (lf 17249018049) (lf 74772361117704) (lf 135802505322663)) (node (lf 5302198343) (lf 3178881) (lf 765702099828031524) (lf 5302198343)))) (node (node (node (lf 13020446854) (lf 13960323268) (lf 107213926907948) (lf 882798990016872490)) (node (lf 8486322024707362447522) (lf 15906676933) (lf 109960827142216) (lf 8486322024707362447522)) (node (lf 26941189349391) (lf 16712130791) (lf 7084333445201925619756) (lf 26941189349391)) (node (lf 173727132655660) (lf 3244337) (lf 828737102253850632) (lf 173727132655660))) (node (node (lf 92368641532038) (lf 15101206733) (lf 112159850332184) (lf 1071957873766400056)) (node (lf 57727649128457) (lf 15638257833) (lf 94561892663320) (lf 57727649128457)) (node (lf 131403384938639) (lf 2097396) (lf 1144009971319914542) (lf 131403384938639)) (node (lf 69823216705583) (lf 3473749) (lf 765702099425329164) (lf 69823216705583))) (node (node (lf 13959831688) (lf 8120967257) (lf 774711504548495400) (lf 13959831688)) (node (lf 90068884478223274941366282) (lf 15906676941) (lf 123151745450008) (lf 90068884478223274941366282)) (node (lf 16443138213) (lf 1729453183464112192) (lf 9150503900445091135552) (lf 16443138213)) (node (lf 4362543153) (lf 3424633) (lf 127550328635404) (lf 4362543153))) (node (node (lf 1351843) (lf 17181712600) (lf 1116987275252531244) (lf 1351843)) (node (lf 26941055082509) (lf 140753327947984) (lf 1144009971319816222) (lf 26941055082509)) (node (lf 66524279136281) (lf 3195139) (lf 6125057697579801018376) (lf 66524279136281)) (node (lf 1646665) (lf 13087408152) (lf 1062939679261065252) (lf 1646665)))) (node (node (node (lf 2617319431) (lf 100948774286038799349235726) (lf 1116999921515298860) (lf 9445588743135569625130)) (node (lf 1384489) (lf 7449944167) (lf 123154966773844) (lf 1384489)) (node (lf 61026184060943) (lf 17114783927) (lf 1008900880973905964) (lf 61026184060943)) (node (lf 35738356244511) (lf 3391803) (lf 1071931485487333384) (lf 35738356244511))) (node (node (lf 2885804043) (lf 15101206673) (lf 136349106503704) (lf 1071964470836232252)) (node (lf 128104447402149) (lf 7315742763) (lf 927836086473162776) (lf 128104447402149)) (node (lf 35737416622125) (lf 2089087) (lf 9150593962542034059310) (lf 35737416622125)) (node (lf 69823216607263) (lf 3391835) (lf 1153011673150554124) (lf 69823216607263))) (node (node (lf 3691241495) (lf 16711950553) (lf 927833891879370792) (lf 3691241495)) (node (lf 128654538793122) (lf 17114718439) (lf 1116985074618007582) (lf 128654538793122)) (node (lf 2007225) (lf 17249067201) (lf 1116998268757901376) (lf 2007225)) (node (lf 17181450430) (lf 3187075) (lf 765690006005432334) (lf 17181450430))) (node (node (lf 15369314469) (lf 876647) (lf 1116988374764159022) (lf 15369314469)) (node (lf 59926672416781) (lf 1675403390463279188) (lf 139646432919582) (lf 59926672416781)) (node (lf 12953526455) (lf 3293449) (lf 8560027915313891016712) (lf 12953526455)) (node (lf 99135164195684672269221896) (lf 105564056191040) (lf 1153011673150750756) (lf 99135164195684672269221896)))) (node (node (node (lf 11208351879) (lf 53331750412365) (lf 1144021520621748288) (lf 114354578489392)) (node (lf 26940786663433) (lf 16040911015) (lf 1144037460319125600) (lf 26940786663433)) (node (lf 105015105904807) (lf 113643749955258445950812216) (lf 1116987273641623596) (lf 105015105904807)) (node (lf 69823350956087) (lf 3375433) (lf 8560172030501967134728) (lf 69823350956087))) (node (node (lf 96216999387271) (lf 12544200349672429731908) (lf 100065222246430) (lf 96216999387271)) (node (lf 128105521160357) (lf 16040943787) (lf 1008901980485435416) (lf 128105521160357)) (node (lf 63225878470707) (lf 140754603131118) (lf 8265006136212335362102) (lf 63225878470707)) (node (lf 105565935550638) (lf 3228009) (lf 1062942977795899404) (lf 105565935550638))) (node (node (lf 10551960982613777367054) (lf 12765696389844770111562) (lf 1144006673993547816) (lf 10551960982613777367054)) (node (lf 26941055131661) (lf 16040960233) (lf 900814488306286622) (lf 26941055131661)) (node (lf 93696104730989123407855638) (lf 2105569) (lf 9372062987713613070400) (lf 93696104730989123407855638)) (node (lf 112163609419970) (lf 3383707) (lf 1044913185855340558) (lf 112163609419970))) (node (node (lf 30239724216359) (lf 1925351) (lf 123154966773818) (lf 30239724216359)) (node (lf 59927477723149) (lf 16712114405) (lf 1117015860944044062) (lf 59927477723149)) (node (lf 16711688377) (lf 3162407) (lf 7674593206973476683784) (lf 16711688377)) (node (lf 8560226109437932765320) (lf 123158389719136) (lf 936839987327369254) (lf 8560226109437932765320))))) (node (node (node (node (lf 155659) (lf 59928551661581) (lf 107215269134366) (lf 828755793951522858)) (node (lf 100616656707719) (lf 15906709733) (lf 1008911879311720512) (lf 100616656707719)) (node (lf 1433647) (lf 8523800631) (lf 9371810772940340330536) (lf 1433647)) (node (lf 11585104751533025091626) (lf 3244331) (lf 936823494652854280) (lf 11585104751533025091626))) (node (node (lf 9740205152082650513412) (lf 14027448465) (lf 94567664025624) (lf 855785088431390776)) (node (lf 57727112224777) (lf 13282128667113555558440) (lf 1008898681950502936) (lf 57727112224777)) (node (lf 131403384971407) (lf 9445854496202495295672) (lf 7084369475098456277038) (lf 131403384971407)) (node (lf 34638576148511) (lf 3359055) (lf 8781587002582412951560) (lf 34638576148511))) (node (node (lf 114358941237384) (lf 1777753) (lf 123154966773790) (lf 114358941237384)) (node (lf 58827831894059) (lf 1941709) (lf 1008916274136809496) (lf 58827831894059)) (node (lf 133053122240674) (lf 70927023808577) (lf 9150485886046581620800) (lf 133053122240674)) (node (lf 70922862583857) (lf 3195253) (lf 101159096745996) (lf 70922862583857))) (node (node (lf 319523) (lf 1843297) (lf 918828891647868972) (lf 319523)) (node (lf 59927477723179) (lf 17248919761) (lf 819750793317302302) (lf 59927477723179)) (node (lf 9076626847213796245654) (lf 141303956119745) (lf 74772361216008) (lf 9076626847213796245654)) (node (lf 13490512007) (lf 3211649) (lf 765702100633337892) (lf 13490512007)))) (node (node (node (lf 872488965) (lf 15839396045) (lf 1008900885470511148) (lf 1044928579018129450)) (node (lf 8486285992611741450374) (lf 15906676901) (lf 112159850397772) (lf 8486285992611741450374)) (node (lf 61026184060971) (lf 17114783987) (lf 8264925065921484406828) (lf 61026184060971)) (node (lf 1564735) (lf 3195187) (lf 7674674271766769500168) (lf 1564735))) (node (node (lf 109962438246537) (lf 14027432081) (lf 113259361976344) (lf 9445615772429915291704)) (node (lf 57728185999369) (lf 16712016073) (lf 864785690750451736) (lf 57728185999369)) (node (lf 131404458745999) (lf 2097388) (lf 8265006131814288850990) (lf 131404458745999)) (node (lf 69823216705567) (lf 3359063) (lf 90163174998028) (lf 69823216705567))) (node (node (lf 2080579607) (lf 8120901705) (lf 783718703803252776) (lf 2080579607)) (node (lf 95669055742114) (lf 15906480301) (lf 1117015860944044056) (lf 95669055742114)) (node (lf 2007219) (lf 17249067257) (lf 9371864829330008408128) (lf 2007219)) (node (lf 70922862534705) (lf 3449251) (lf 129749620326412) (lf 70922862534705))) (node (node (lf 1368227) (lf 17181712592) (lf 1144008873016803372) (lf 1368227)) (node (lf 59926672416805) (lf 16577880243) (lf 100059450884126) (lf 59926672416805)) (node (lf 66524816023593) (lf 3219847) (lf 738665108900970504) (lf 66524816023593)) (node (lf 57729796874309) (lf 9664225310) (lf 1153011673150652452) (lf 57729796874309)))) (node (node (node (lf 2617368583) (lf 130855776862350) (lf 1008911880586788928) (lf 101159096746032)) (node (lf 26940786663461) (lf 7047274535) (lf 136349106503764) (lf 26940786663461)) (node (lf 25841409253391) (lf 2039929) (lf 1116987273641410604) (lf 25841409253391)) (node (lf 69823350956091) (lf 3178813) (lf 7231979435594699227144) (lf 69823350956091))) (node (node (lf 1171471) (lf 8265082710607389065360) (lf 139647641436184) (lf 1044949469739221052)) (node (lf 101716168335497) (lf 7449960491) (lf 1008900880973791256) (lf 101716168335497)) (node (lf 11215908654132681343016) (lf 70927023792239) (lf 9371954891426951331886) (lf 11215908654132681343016)) (node (lf 106115691372719) (lf 3490139) (lf 93461709930508) (lf 106115691372719))) (node (node (lf 12282159239) (lf 16711885001) (lf 92368641097768) (lf 12282159239)) (node (lf 1417261) (lf 16040911023) (lf 783720896249823262) (lf 1417261)) (node (lf 2007205) (lf 17249067233) (lf 1144019866924777536) (lf 2007205)) (node (lf 17181450424) (lf 3219847) (lf 78069352497166) (lf 17181450424))) (node (node (lf 15369347237) (lf 942183) (lf 1144009972528431150) (lf 15369347237)) (node (lf 33538124849165) (lf 16712114419) (lf 1116998268757737502) (lf 33538124849165)) (node (lf 12416639145) (lf 3162383) (lf 747672308155727880) (lf 12416639145)) (node (lf 99135754527527676485877768) (lf 105562780491840) (lf 765703200144965670) (lf 99135754527527676485877768)))) (node (node (node (lf 13356032135) (lf 53331750395977) (lf 1117015865977405536) (lf 127550328635440)) (node (lf 57727649128487) (lf 15503777959) (lf 1144050654458658936) (lf 57727649128487)) (node (lf 96218744414351) (lf 113643491687329514818043960) (lf 9150593961442522431532) (lf 96218744414351)) (node (lf 35738356146207) (lf 3424585) (lf 8781532959386884407304) (lf 35738356146207))) (node (node (lf 113809185431687) (lf 103367511432038938879508502) (lf 105562780467230) (lf 113809185431687)) (node (lf 1044928033423917192) (lf 1639370194458083372) (lf 1008906378532012056) (lf 1044928033423917192)) (node (lf 11289920815357227327522) (lf 140754603131070) (lf 1008911876090232890) (lf 11289920815357227327522)) (node (lf 139650863194294) (lf 3309929) (lf 4026925068) (lf 139650863194294))) (node (node (lf 4362330137) (lf 6241820749) (lf 783720902826508332) (lf 4362330137)) (node (lf 59926672416811) (lf 17248936173) (lf 927836086473162782) (lf 59926672416811)) (node (lf 93696104730989123407757334) (lf 2105537) (lf 9150593979034708475980) (lf 93696104730989123407757334)) (node (lf 1026932878649893058) (lf 3408255) (lf 1071934784022216718) (lf 1026932878649893058))) (node (node (lf 88858040197222780681601030) (lf 8929278100447367282850) (lf 900825488254632000) (lf 88858040197222780681601030)) (node (lf 130303739125925) (lf 2040053) (lf 7084324435803647606824) (lf 130303739125925)) (node (lf 16711622825) (lf 3211559) (lf 8560036922513145774088) (lf 16711622825)) (node (lf 8560262138234951729288) (lf 13086474264) (lf 1044926379994873894) (lf 8560262138234951729288))))) (node (node (node (node (lf 77978150488493595035746308) (lf 100344237589254090412032012) (lf 123158389325854) (lf 7010591503803715354666)) (node (lf 100617059360903) (lf 16443580645) (lf 1116998270368809024) (lf 100617059360903)) (node (lf 26941189349415) (lf 16712130803) (lf 9150593959243499175976) (lf 26941189349415)) (node (lf 35738222026797) (lf 3178801) (lf 1044909887320358920) (lf 35738222026797))) (node (node (lf 92918464454791) (lf 14027432137) (lf 9664151576) (lf 882806686598266936)) (node (lf 31339370061833) (lf 13282196222757367775272) (lf 1116985074618007576) (lf 31339370061833)) (node (lf 105015105872015) (lf 8523833403) (lf 864786790262194222) (lf 105015105872015)) (node (lf 69823216705591) (lf 3375445) (lf 9002947931467330224136) (lf 69823216705591))) (node (node (lf 114358941237384) (lf 5973385289) (lf 136349106503710) (lf 114358941237384)) (node (lf 90067113590792198824411146) (lf 1941677) (lf 1008918473160097816) (lf 90067113590792198824411146)) (node (lf 12416606373) (lf 70927023611969) (lf 9371846814931498893376) (lf 12416606373)) (node (lf 35738222010417) (lf 3252619) (lf 104457765879820) (lf 35738222010417))) (node (node (lf 352291) (lf 140752589619408) (lf 927836090902626348) (lf 352291)) (node (lf 59926403964941) (lf 130857723298000) (lf 95661404307486) (lf 59926403964941)) (node (lf 9076653868811560468630) (lf 17248821441) (lf 936823494652559368) (lf 9076653868811560468630)) (node (lf 13893165191) (lf 10939924504) (lf 90163980402724) (lf 13893165191)))) (node (node (node (lf 4630585349) (lf 15839371460) (lf 1008913530458210348) (lf 1062942977796046890)) (node (lf 8486322021408760414342) (lf 16443547845) (lf 1144026465202847820) (lf 8486322021408760414342)) (node (lf 26941189316623) (lf 16577880247) (lf 9150368781461153497132) (lf 26941189316623)) (node (lf 35738356244535) (lf 3227955) (lf 936823494652952584) (lf 35738356244535))) (node (node (lf 1006739467) (lf 15101206729) (lf 9664364568) (lf 882809985133166652)) (node (lf 101716168335525) (lf 16712016041) (lf 900814488306286616) (lf 101716168335525)) (node (lf 1071952929991475342) (lf 1999084) (lf 9150449847353957941294) (lf 1071952929991475342)) (node (lf 34638307647519) (lf 3473751) (lf 90163980304396) (lf 34638307647519))) (node (node (lf 3691192343) (lf 8120901657) (lf 864783497096069160) (lf 3691192343)) (node (lf 1053937981860438178) (lf 69826438094895) (lf 1144037459110920216) (lf 1053937981860438178)) (node (lf 1515685) (lf 2105599) (lf 8265069192104676802624) (lf 1515685)) (node (lf 140750441922744) (lf 3473785) (lf 140746078781452) (lf 140750441922744))) (node (node (lf 1400995) (lf 843877) (lf 864786795630952494) (lf 1400995)) (node (lf 33538393350157) (lf 135256306770098) (lf 864791188308672542) (lf 33538393350157)) (node (lf 66524816023577) (lf 3252619) (lf 738665109706276872) (lf 66524816023577)) (node (lf 57729259970569) (lf 13087408158) (lf 1044925280483246116) (lf 57729259970569)))) (node (node (node (lf 9597689991) (lf 1712209) (lf 1008913531800387648) (lf 104457765879856)) (node (lf 22542605918217) (lf 7449927719) (lf 139647641436244) (lf 22542605918217)) (node (lf 61026049810447) (lf 66528306077753) (lf 8265006130714777223212) (lf 61026049810447)) (node (lf 35738356211759) (lf 3277117) (lf 7674701293364533772296) (lf 35738356211759))) (node (node (lf 43433863667727) (lf 696403) (lf 92368640737310) (lf 9445615775728450175038)) (node (lf 128105521160359) (lf 16040960235) (lf 1116987273641295896) (lf 128105521160359)) (node (lf 1369121227842879528) (lf 70927023726655) (lf 9372062977818008420398) (lf 1369121227842879528)) (node (lf 140200686117039) (lf 3318163) (lf 93462515236876) (lf 140200686117039))) (node (node (lf 10330573028832560988168) (lf 136354476007624) (lf 1008898685172187176) (lf 10330573028832560988168)) (node (lf 26941055131685) (lf 17114718415) (lf 94561892663326) (lf 26941055131685)) (node (lf 31339772796967) (lf 2105593) (lf 9150593972437638709312) (lf 31339772796967)) (node (lf 1614019) (lf 3416479) (lf 882783596854083598) (lf 1614019))) (node (node (lf 1026915284316102818) (lf 942187) (lf 918834389206007862) (lf 1026915284316102818)) (node (lf 59927477723173) (lf 16712114419) (lf 1144019866924613662) (lf 59927477723173)) (node (lf 16711622839) (lf 3424537) (lf 747672308961034248) (lf 16711622839)) (node (lf 128107132035269) (lf 107215269789760) (lf 91263492030502) (lf 128107132035269)))) (node (node (node (lf 7305658333200028598407) (lf 114912858316945) (lf 1144037463741677664) (lf 129749620326448)) (node (lf 57727112241161) (lf 1908841) (lf 94560953024536) (lf 57727112241161)) (node (lf 131403384971431) (lf 113643749955258445145505848) (lf 9371954890327439704108) (lf 131403384971431)) (node (lf 69823350956079) (lf 3457353) (lf 9445615746041636225032) (lf 69823350956079))) (node (node (lf 113811198713999) (lf 1777863) (lf 109960827043870) (lf 113811198713999)) (node (lf 1044936279962468488) (lf 1941739) (lf 123151745237016) (lf 1044936279962468488)) (node (lf 11289920813158002606098) (lf 140754603065534) (lf 1144019866924613690) (lf 11289920813158002606098)) (node (lf 139650863194286) (lf 3342697) (lf 104457765781516) (lf 139650863194286))) (node (node (lf 6509813785) (lf 778319) (lf 819749699845537836) (lf 6509813785)) (node (lf 33538124898341) (lf 16040960209) (lf 94563637493790) (lf 33538124898341)) (node (lf 105015777091751) (lf 17248821441) (lf 9371954907919625748556) (lf 105015777091751)) (node (lf 125357748953282) (lf 3441023) (lf 747687701318516772) (lf 125357748953282))) (node (node (lf 88859811120685952419553314) (lf 7852597349) (lf 918839886764146752) (lf 88859811120685952419553314)) (node (lf 11611226276) (lf 2007269) (lf 8264916056523206393896) (lf 11611226276)) (node (lf 1116998273120780456) (lf 3326247) (lf 7674611221371986198536) (lf 1116998273120780456)) (node (lf 8560262142083443753096) (lf 107215269134360) (lf 93462515286058) (lf 8560262142083443753096))))))
set_option maxRecDepth 524288 in
private def p10709 : Prog := (q (q (ReplayFast.packedGroup 6 0x26c04a4013813e004a040c0650101019e03380ca8427097c1094239846e08e2130c2610671016e131805a8423097c108425b8772096a0efc3b903bd001e1ea8006857b0f541e242b387860e8a156c3cd07950a261eb828885530e641df429d876e0dca14cc3d306e9096e1da825a85130ecc12d423d875e08f20efc3b10479034e03780d283af075c0ef407780d601da066c06f01990236036808c811701b4045408980da02220edc1d703b507760eb81dc81a301bc06840cf80de033a105c28904150a5e1a0812285131184141c23306b609b213bc25506ae0ab4190427586ae09ce17e832a80fb0c4403e4271845e08ec196426785f20312105c517041612b211dc2bf027d08be16182ff0661082e02f84d8840b0f341ce420384fa01a4183832083c3008c23141d1863e0f241ed826107b20ce20d3c32704c2069c1828338838f0c0c18f41b1846e08ea0c5c1e303e906261ed83a4816701bc059418386b604f203dc1b100f506061a782d9067d058e1a68309067901ee03d815c82c31344251805f09fe112c02e84fd02b30d9c09a415786ba07520a5c3d70725051e11b81d9047105160f1814187b60eb411e413f861a0c4413e413d845e09441334135846609b2096c35f04d504ae1a8826a8247094c1354121879a0e4208bc3cd06ed0446185830704f9042608b86208193087c10540c782f60742062c2d105a609f203fc25300fd02ce15c80ce811f0b14196407f86ca09aa03ec299067501a617a82fb04f900ce1dc8378800701b414e8002800b0aec0674003803a023a000c06900e2000c0348001015e1634088857f0b0a00cc06281090b2e163c0e380048067163c2c28069000202bc2c681c7000204442bf8003056a169415985a304e609c403480b30b4202bc2c681890126161409a82dd071616a41b7831907760a8a001c069000202cc2d080af0b1a161400182930b4a163c0e3807d0066052c03f859681770c8c12083248007163c034800101661684057858d0312024c2c281c700fa052c2d3827f062e00cc2cb8161000604d4151809187160f1c1dd407f800205840018069015e163405985a10b4e0c5c0c4806b0252142c287814505da0d8c1914003800204442bf858500d6000a019c1110afe16140848181006501f62c28069000202bc2c681c7022215fc2c48183006604240028596806701a42c28001015e16340e381110afe019c0c48093019208141c0400580d2000405981110afe06242c2806b020a043408585a50ad20a6c00d809102c6144426b800505d60d9c289805f095500160c4840b00020a6c034807301661684057858d00d60adc16e827d0b520c6428a82f70645000e086810b0b4a15a414d801b0255000600181470b1201a40498111055200041c08369070e062409b8584800315ec03480030176168414a8111055215fc0c480930aae019c06480c704ee00040028081027e0502001c111055215ec2bf8067031201a4049858d000605242c4815700fe0df41b68383071a163c0c1813d04ee0322001c06900e2163c01980690af609cc2c68111055215fc0338189012616140e3800301960004141807c800700cc034857b02220aa42bf806701260e0c1b6837d00fa000400181490b1100ce08882a90b1a01a405f82730af60a5c2d2858f0b0a071c0ac85970afe019c0c4812106d20e0406580330ad204b417081d50a1504862c6858f072a16140e381890315000e08882a90af615fc033818900d2024c1398275052a032c2d08383070a02ec1b6836f0b1a0df41c78157000601f2088c585029e163408881c70b1d04460888597024215ec08d80690166078403580cf05720aec173412180ca04442cb814f0b1a062403480930b0a080c08281210ad2048c141c37b040b0da41c381348407078403580cc8223080c1b4837b0222078403580d08223053c2c680690126161415c82bb0b4a0b9c08880b30af601940ac829700fd080e0f0818900d2024c2c2806b070e04d4082811109f507860388068827b01940ab813c824704140f080150b2e048c040400786d6001a0c4c1890b09048e14b81230b490786082806502b201fc03e8297002a1694092856880d3161403481898ace03bc2c7406980d2053c2c64069829201a203ac1d703c101a62c4828900d201d42c2858f038e03f42bf863d031101d610281d7051201d4141820303c10a0e2c2858f038e05542d385a30506062c15e8396840b05542d385a30506159c2cc8205099a0af61b883c1057913362c2858f038e18fa0c4c1830c7213340c4463f872e062a144c5850b1e071c035807705120a342d080a909fa0d74175463d8afe1614154810b0c7a006c2b4463d8afe1614035810505520434046829b0b4918e631c85848c770dec1e983868c73159c01880db018d15ce1ea83828aaf060c2c741818302163a27dc0cf05761692266c4cd072913d60eb829103b913361e98380827f0df41ea838c8007000c09f44c380d60a4403b401380260a5404043cf80ba10fa1d4c17903a90e7e1e7836187860e7a154c57b0b0a041c2bf4095813a02542b941ff84a60d8413541fb83fe08fc0fd42a787ae0ea2137c2a904de0a9a103c201040d034e15d80d285970c4c0df412b82560242160c2c1059609f2250c4a109ea155c02f84c28943128427d805d0999128603180610941) (q (ReplayFast.packedGroup 6 0x76141801d0052093402e8061099e1294150816d03a212fa00ec283008a00a412681eb04c601740308013094a100c200805b054205b400584cb018608dc26481e3003a00fc25e401d86260154121801d03d203140a6815302c903160a182c1065d030e10f80c8808b0c5401481eb04ad00ee078820880530a0c0144035825609040e4402980520184062805d0026131c11484bb097e07dc10682cd016612d40c380c3006a06fc304402980c2031402e84010806004c00584c7005200ec1148044818b018402e84c4810f078c10c81f2810b06a4298407b833a148a038c2190195016e030805d098d00fe181805303bd00ce1a781f103760cf200fc2ff05f209f2009c0970026007c0198283007e015e1f583e7004100fe00f803d050610d42168201085e08dc12e842704c6079a01ec35b05e900ce04b8013003e0a0c214401f80ba007c1418478803f00f40198351065a0fdc1f9801e807b0a0c01e82630912071c2418327035a0a2c240403d891211f424181d904ba093c0d84037818a0d5419d403386aa04d2009c033002600d62018401004100ce0098097006612d426084bf0802100c01b803502da12941918330806b00d42604037898206fc0e184c1097e00d6267831f07be0ab4267830104920c6c17883248067004c25f80970982133c18f83dd02960c9c0fc8187030a030c25d8263066200fc26484cb04020502010c34f065a007e0f681ca8027017404b801302e205ac280853b003e121404b853d0aa206e404b8417082a098c14f855906020c9c13083dd02820084100854e803f025c009816b0a76105c20a825b003d008601e800a803f14f40fb852d02d614ec0b88501082e1054026855906020acc1f084850066016c01a80370a9e002c02a8027010a007a009c071012e105c20a8013069e09c40f84013812e093c0c0853d009a1564180832703a20c741ee83df07c20a9c1568117024200cc18d805b006a008429d815d02b604ec08280128043105c20a824f00ae154402a800b0042097417b808703ca150a038c097031a14ec0dd852d030214f4038807b044a082a03dc0d5019a0d3c07040718a760c0c0dd852d0a7a01342ac81a707be0f84090803302ba01ec02d810f022a140413f8071041509fe06a80cd0c01063604b8181082e10540c6825b8626072e1a7822f03960caa0c6c53d049e15640df8301064e0c741ef82ad06360bc40c6832504150636296853d01aa030c13f80cd02ea140409886008303025c0c681f703020a92112c34f0495079e193825b063d06e60dc8180807f089401f8048807b01540428027007a007e0f3801e854b0a7c29e81a10a810a7e0c981ad0ab107e62608193097d07de0fb819d032614a20fbc53d035214b2039c1f903ee01ca145c23704ba0a2a14ac2df06750a2e100825b06390a2614581dc83630c9c0d6831d07ba0a9c0d841d186020c9c0d681d084ff03343034057849e013402b426985720342133c06b00de03fa110c3530659084e1b381d48397099c19d41b7836e0c120e4c351067901ce03980c0838707240e181cb0c2d07960f2801e83e30b641a7833a828308dc12e828880b3098c10081e303e20e6c0c4814100b2084a0e3c251044209a2009c013013e015a009c27f052a015c009837d06fe0af415482f3054a01e612e82f680e3013c181824f055a045c09081c700ae057414f802100f201c405e43238646002a198c42300c210c2192c2c7065d0c8e01d8027008500260368008802b027400a408f86b6023a0e3c24f038d0c7e1a28327032a0c76180826081330bf4194409786ba04da04ac099012e02542f080a10af90c5e1ac8272826f04dc0ab430f8c32175c085860a861b0c341a4834708410c3620c834308350c2e1638328812f02642c385e9012e17e217dc05f08090aee15d82fa85df0d040ea40658a5a14c41a1852e805704a405f401380ca004a00cc019005509ee13d80ce856b018c24f421b80ba13820d9c05d00c212d209bc153065500c606d8030823b0a6c045408d836614fa004c08d001209f2040c21b08a1019e08e80ce806300c415a810d026e0bbc0334015802a020217dc125019d020614a810f026e18ec040428f8b7a179c07c861e85170a2c147832881330264051809d015615aa04cc2fb014a02642ba42fb85f615b2184c5ed01ea170a183c28d00ed0c161a981d285f7027c2ef429d8076002a12fc29d0779092e163832c83bf077c18f414584be05120fac25f03c607d2070c1a30186184a06fc2c70205035e12580d701be17fc07a85b481af035c07580e90b6d037e06f80e10b79092e12585e70b5a038c2f1424b849616ac07785e48497036c06c85ae8493092c124824f09950bde0ec81b085eb088c136422b845609b2177c57307110bb6116804685d70bf405d411f8576047c06742b3864e06ac130429182f202fa11ec2af017508ee14581dc84730e7c18e420784ba081c159823883bf077c1e841ed858608ea0ebc28f03ad032e0f180ca819303240eb828b041900060f6829f03de000203ac29100e9050e187814305dd07d611e836103e9071e0b581c685cf078c10940018002030202ac05500150b8616e804a85670acc1d5425b84b60f8216ec0270015094e129826884230d44189833c81970804108407380e601d203dc30500f500160378004812b) (ReplayFast.packedGroup 6 0x187418c800e806b0c4c01a405988e611c41a18474807b016401e409b813e027404d8590822715342a483430a95039e243848906861212045c27b0115019e10a8067046901960738064820f01f4024405980b2174c08385d0805700ac0e7405982160162087c05502c90436186841f082e0d1420e40ed829e0752055c45908b60d0c22b40a9838a03b2053c0ab013617f2051c0a30b22029c31440a3815602a42c54025804a043408585dc814302842b780ab0bdd028605180a10b21042600e82dc820b055419540ff8a9215440ec854281f710cc009842a81f310a4227802308f903de0cf819509cd022600d808881eb0b4c168801d04f900de1a7803681e7080410c82e681970d5c06540f1803a0a72076c1cd0c4903ae2ea81090bfd039607580e50686154a075c34701cb15541a4856081c303dc07080e481cf039c1a483470a6d039e29a83450a650396281850106861412070c349068a1422012c6110226174a007c00f00490246048813881bb05ec175409584ba025202dc05b061203a407785b280b7173c2f980eb0c45016608785f4807f00fc02c805b034606bc278405b80b613ba00fc01f0655018e07680dd00c6017422240dd890a017c21e40d381fe035c010409f8b02027c30e40c98192034c07080f101ba16da070c5bb01b21732069c0c901e6036c077860e8193032406985b501ca16f2069c0fb01ce17fa064c5c10c06038c30f40c78242153204ac247028d01fe16581ba80b300fc02c407380e6076a03ec12501a5019e12a81fc803b025c03f801d05060fac132807c803b007403f80630129007603380c700fe0fec20e801d080d031e03f8067018e01fc1a4840700ba100a063c41d00c2102203fc3ff07ee0bec141841680cf019c18b840500ce0c5c1ff807f00be105a03fc06700fe03241fb4067818e019c06483ea818f031c0338402818f019c04ac06107f901f602e83ef0506101a033c05d03fe018c203405383b2167a027c2b900cd00a614181ff01ea082c1af8028808b0be40a1402984ca10e4115802108ca004c2354021804200a40228213041501160108341026a03d2010c04f0416008413a812a80430084027820a8043008408b8044809f00a4177403d8bee175408a85fe805300a408b8341007a048c014403d807a082c0278053068e12e2029c4b5009f00f4105812d007a018c105403d82f600a60148097028100d6045811d06220cea014c03d006a00a40e0817e805300f401a820b068209b410b826b048a04f409d815901f2117c0b0804f0a36146426f83030051013e0b0823708d60c0c02784af0052127a027c30302c2013c0f0805308c60c0c0b08029854200a2029c4db09ba0a840fa402982c2014c01d823700fa12c401484b280fb08dc01181f508cd00f60b9803d04160d141a480350682031c0b08183026a00b4093821101c2057c0a8807d0129031e010812a807b12dc0b9820b00ba138a01ac035052e031a01ac0c7068205e41058035007a0d1409a846c807b052c0634035818e00f401a40c7829a00840a6803d02c60414063820a829b0414105817d0255041601e834103a500f60bc803d02ea04140dd414b88d60d0409a4021881e103401040c7825601161a484110826008201ec17d008a031c01e4045808a05e40a0c20b09420d24096c21b096904ae09585210692147a095c345068e1472022c179008a0a0c235404584160d041a28045024f0a0c2364045808a07c2012c01103de009412f826e824313e4030855f0506123a03ec28700fa0ac208bc2fd069a0caa065c2fd02fa08f2062c43d002611fa01fc03f018a13b40c884e4818b063c0cb84e6807f064c01f40598a4e13a40d28524807b032c286403781c20cb411782f903da00da01dc121090604ac2498141024e0d0402c803d092e0484241803b0256124c18080c5025a060c17a830b042609b4122848b022e12441788169042e08e40c540c580b2115409584930242120c150848b06ce04f202cc121090604ac249817904250116120826a807b089401dc12b09260484241812d088604ac2498127068209b409584930242120c2178251091601fc24a824f024e0d0410b80c5091a00ec1d08205007a12440ea817908aa045c022403b8256124c12882410242120c03f8495024e0d04234803b0446124201dc217085e0134245824f0242120c1008059092e0c040ea817908aa045c01682a103ea09642b2856301de00ea02cc0590441049e09581270925050603f849482770d9c115412b885e017c2214099858e0d5c04c41218242110a093c44304ca07fc24a80c500261232062c2c5065e031423482c502aa030a062c2cd041e0834062822703ad048602e842e822f10bc22a8023091503e61b382f481ef116425380f70a06017426940f781ee056428340f7894e017c26940f5884a017421c40ed866210a2061c0ed0185031e06384d481db03b407a80e901d6173207ac0ed0b8203d414740ed81ee03e407685bc8187045c06185ad01f60a3a061c0f10185045e2f585b101de17c2070c351065502260af8127015e0222065c28308b903261198252818f017c25440c5859a0cba03cc24700f1030e07985ae80f70d8c063405b835214e202cc2e505290116150818a807f066403d401d803a0a0c02e806108061004009805b045a0b82014c1d900b1))) (q (ReplayFast.packedGroup 6 0x11fc03c83a7028a0bd4240405d868204da029c3ed00a6017c1f4405387d2014c1fa805d07d9014e00983f8804b014c01240758052014c2df405982f20162029c0ef01b216e2011c28d00d1004e1b38136800b000c1a2835b026a07fc002400386b6000c09e8135079e0d6c09a803b06b6000c02e835b027a023c14481ff0046000c09a833303820994220844703b205bc31681750026066c0de8636800704d4047826503fe000a011c35b026a023c132802304ea000a011c35b00ba04f409a802d011e110421f8437004608bc0ee8053007501ce01d847d03b211fa037c31302cd006600c84848053185c2e380db0c11007e06a801e80430084014406d81aa02ca035c0df005101a606a807680cf0354066406581aa034202cc02102aa01dc146832e803b00740874055803a044201bc01d006d013e00e80548017007400540498206030c0144015802a021427b4047858e00a2022c22500510106037806b04ce035c014403d813200a201ac0c9020200a2019c03309ce14ac0d08526806700cc0ce808c806713cc0cf84f08063064c0c884ea805703c402140298056025c10582b5005100ae04b820b00c200a601484e10366025c105402581c61802010c35d0495004e21d801308ed007e06b8269018500061a080008033087423e4015832a005200bc1a101ed00560d681ab09d1003e062848680130174224400588660174223400381f6108a000c1050002001419682c7009e034a000c0050002005c00c80050002000c19680b1058e048a000c00f00020cb415f82c3002a000c00b8005001200d4073400f80020cb41638021057e0b0c00a8003002e001400480350156016409880250baa1884018809e8003005400b800500da0cb41d480e7022a005c1d48093065a0b1c01082bf058a000c002806d05360b6c16f811f003a035c05280af00ea007c0fd800f061e04cc000847c803f00f430e4015865a000c16380a70245000e196800500da005c001802b000a007c00a80170031007e00a80030082005c0db8045015500560028003002e01b41968015016202d400f8033039e039a00ac0050006010400b806d065a0054015c0e7003f0b6408a4015858e0b140bc8021012600ac0e782e9023601cc00f4003800a005c00a80190092011c00a804105d2007400b800500da0cb416282c7015a03b405080a3098605dc00180668093010406e4047802a010400b800502520b6403d80ed008b02840a780a2802b0cb4002806d0082011400e80b5010602c406982b900290116196800500da005c0208083008a0ba400e82c3058a0afc101823f04aa08ec0334045800a020c036832d003a0482020c32d00820a1415f82c700ee03440694041802e0014036832d00820b6c157801d015a039a020c0b70009005e00b824b00820c1c1964035806a0cea018c1190115002614d811d008a002200bc031002e0012018c24b000a00c40588041865a008413480d680630cb4020824b03aa008400e8093008e0bb41718231018213d4007801f022602cc19682b909ea001403680830236005405480650c6618c4313862f06320cdc2ad401f801e009400f804900620c640e6809100d1019607f80650a8e0d0c2a24069850209bc15181ef0526164a024c0490b9100c631585c500621812024c6330062182a020c049065900f62ed810b0c1900ce08d80d2802f02d4021401580d202ea002c32d01d60014069801705b20adc12580ce800b00cc00b80eb05ae0b64020832d051a031c19680eb002e01ac169801d000a00cc16c82b70172075405f40058066005c19680eb05ae0b6416d809b007a02f40698041002e03ac16c803305ae114c22b832d05be0b6c00280d50592020400a403d81d600cc00b82d705b2010419680eb05b6026c019801705b20adc03e844d007a03f4067407d802e03ac035832d05a6007401982d9056e01f405fc2c7014a02fc01e40a588e211bc1a480a508e501f6075832d05b60a42019c0eb01c201f4196828d0066031e1638076817f0adc16c80ce806703ac070803300fb01f40694033817e005c19680eb003a0adc035828d027e03d40228032817f0cb407582df03aa02fc06340e1865a03ac024c2df0091005630d85d90c6a00542fd40c7820e034a05fc0b90095007e30680db0b95005e04b832d058e0cb4075801f057602fc069806b002e029c086800a817f03ac19680bf003e0aec05380d2817f0cb4075801f0576034c16d809b017e0382032c0c703b2039407f401f865a0b1c1968117003e029c03280b30079007e08b80eb003a0b5400f832c824702cc0694117865a045c0694121856e0292089c06f0229031e08980c7068a0d1c2ae40ed889e116c1a3845681cf039c07683450692126a08cc1b5019d045e163826881d70cb4163826901d503b624e83470931029e14682c7019601da04dc09b014e17da075c27301d5029e04d80a70aed03ae07580ed01a5007e03582bf003d03ae19680d301d601ac08ac33b003a07b2075c0d3022a043403580eb002e002a075c32d01a6045c07582e3017f053c05f40eb865a0afc086806b01d60ba208bc32d058e0c1a08ac03d025e0192075c2ab003d02b60f6833a814b01a41954025804a03aa051c0a30c3a18540568580814302842f38581014a187205bc0b703a9027e08c8616801f16042ea86150c32) (q (ReplayFast.packedGroup 4 0x554015800700360cbc0a4814f00ce0014006801100110036036800f001a005c00a8018802f005c01880188027006c0034005802600140064011800a004400e402180960002001c0030042008e0aa8047065d0086001806a800f010c0004003803e008c0348007006900060008002802b025c00a4019812e00ca009c097007d004604b807e801f025c0df4005812e06ea001c09700c500060098003001e0014000400f808200da006c029004a01d2004c04f00dd0006000806304ca023c0ff800e800f09e40324005800a0022000c0010911000e00180570869000e00184290002001c1ae815700b2016a001c42300c2000a003c045086a0084214800304ca018a001c001000610c2000c33300ba001c073800d068e000423d81870079003602e83f30666001c073834105fa032c01e822f00020ca422782c5057e11fc02a8277003200b407c80730512166411a82e305be0c8405d859b0b06167411f80e9013a0cdc10a85710af202242ca4007800a0174047847f07e2013418a82650682014c129818306560d2c10b822308fa0bc401d807307c60f942408247012a081c11b8299074e0eac0c4836101e601c40438011005e0cd4167800d000e00e40288144809b0174002842900ba0d040028487087a0c04127804d007608dc0c1847d011e) (ReplayFast.packedGroup 1 0x104002800b0092000c003800105c6004c0044005800a008a004c0bd0005001e0108001804e0002002c0010082007c00181090016))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10709 : (runProg 5 (evenMask 217) (s10709,get4 s10709 0) p10709).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [40] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 29] [40] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  intro h8 h16 h70 h78 h88 h90 h94 h120 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u62 := (R u126 Z3158 126)
  have u77 := (R (R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94) u110 110)
  have u74 := (R (R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94) u110 110)
  have u111 := (R u109 (R u77 Z2321 77) 109)
  have u105 := (R u109 (R u77 Z2324 77) 109)
  have u101 := (R u109 (R u77 Z2326 77) 109)
  have u125 := (R u109 (R u77 Z2327 77) 109)
  have u73 := (R u77 (R u74 (R u65 Z437 65) 74) 77)
  have u10 := (R u74 Z459 74)
  have u76 := (R u90 (R u78 (R u74 Z497 74) 78) 90)
  have u66 := (R u90 (R u78 (R u74 Z502 74) 78) 90)
  have u106 := (R u90 (R u78 (R u74 Z504 74) 78) 90)
  have u13 := (R u77 Z618 77)
  have u79 := (R u109 (R u78 (R u77 Z648 77) 78) 109)
  have u69 := (R u109 (R u78 (R u77 Z653 77) 78) 109)
  have u93 := (R u109 (R u78 (R u77 Z654 77) 78) 109)
  have good : Claims4 f s10709 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u45 Z1892 45),(R Z4102 u76 76),(R Z7570 u88 88)⟩,⟨Z959,(R u49 Z2525 49),(R Z4861 u8 8),Z959⟩,⟨(R (R (R Z1145 u70 70) u88 88) u94 94),(R u43 Z3005 43),Z5377,(R (R (R Z1145 u70 70) u88 88) u94 94)⟩,⟨Z1468,Z3517,(R (R Z6820 u88 88) u94 94),Z1468⟩⟩,⟨⟨Z141,Z2080,Z4728,(R (R Z7657 u88 88) u94 94)⟩,⟨Z1001,Z2648,(R (R Z4934 u76 76) u79 79),Z1001⟩,⟨Z1188,Z3099,Z5507,Z1188⟩,⟨Z1582,Z3674,Z6869,Z1582⟩⟩,⟨⟨(R (R Z350 u69 69) u79 79),(R u107 Z2229 107),(R (R Z4776 u8 8) u79 79),(R (R Z350 u69 69) u79 79)⟩,⟨(R Z1041 u88 88),(R u126 Z2768 126),(R Z5016 u76 76),(R Z1041 u88 88)⟩,⟨(R Z1279 u26 26),Z3264,(R Z5746 u93 93),(R Z1279 u26 26)⟩,⟨Z1625,Z3814,(R (R Z6978 u70 70) u88 88),Z1625⟩⟩,⟨⟨(R u16 Z787 16),(R u45 (R u43 Z2394 43) 45),(R Z4803 u8 8),(R u16 Z787 16)⟩,⟨Z1101,(R u120 Z2871 120),(R Z5217 u79 79),Z1101⟩,⟨Z1397,(R u120 Z3307 120),(R Z5861 u106 106),Z1397⟩,⟨(R (R Z1782 u66 66) u106 106),Z3885,Z7406,(R (R Z1782 u66 66) u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1967,(R Z4244 u79 79),(R Z7597 u94 94)⟩,⟨Z983,(R u113 Z2552 113),(R Z4867 u8 8),Z983⟩,⟨Z1150,(R u107 Z3031 107),Z5411,Z1150⟩,⟨(R (R Z1541 u26 26) u62 62),Z3546,Z6833,(R (R Z1541 u26 26) u62 62)⟩⟩,⟨⟨Z174,Z2088,(R (R Z4741 u8 8) u76 76),(R Z7736 u94 94)⟩,⟨Z1007,(R Z2654 u56 56),(R Z4952 u76 76),Z1007⟩,⟨Z1192,(R u126 (R (R Z3206 u94 94) u125 125) 126),(R Z5537 u93 93),Z1192⟩,⟨Z1586,Z3708,Z6873,Z1586⟩⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),(R u43 Z2245 43),(R (R Z4783 u8 8) u79 79),(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨Z1064,(R u120 Z2776 120),(R Z5037 u76 76),Z1064⟩,⟨(R u90 (R u74 Z1341 74) 90),Z3283,Z5763,(R u90 (R u74 Z1341 74) 90)⟩,⟨(R u16 Z1637 16),Z3858,(R (R Z7002 u70 70) u94 94),(R u16 Z1637 16)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z2483 u80 80) u110 110) u111 111),(R (R Z4807 u8 8) u106 106),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1106,(R u120 (R Z2891 u88 88) 120),(R Z5225 u79 79),Z1106⟩,⟨Z1413,Z3318,Z6742,Z1413⟩,⟨(R u107 Z1830 107),(R (R Z3975 u8 8) u76 76),(R Z7429 u88 88),(R u107 Z1830 107)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z2017,Z4358,(R Z7602 u94 94)⟩,⟨Z988,(R u113 Z2558 113),(R (R Z4883 u8 8) u106 106),Z988⟩,⟨Z1157,(R u107 Z3042 107),(R Z5454 u93 93),Z1157⟩,⟨Z1574,Z3575,(R Z6851 u94 94),Z1574⟩⟩,⟨⟨(R u1 Z200 1),(R u120 Z2094 120),(R (R Z4746 u8 8) u76 76),(R Z7777 u94 94)⟩,⟨Z1018,Z2678,(R Z4958 u76 76),Z1018⟩,⟨Z1202,(R u126 (R (R Z3210 u94 94) u110 110) 126),Z5550,Z1202⟩,⟨Z1590,Z3722,(R Z6942 u70 70),Z1590⟩⟩,⟨⟨(R u43 Z525 43),(R u107 Z2273 107),(R Z4791 u8 8),(R u43 Z525 43)⟩,⟨(R (R Z1093 u69 69) u93 93),(R u120 Z2815 120),(R Z5193 u79 79),(R (R Z1093 u69 69) u93 93)⟩,⟨(R u90 Z1348 90),(R u126 Z3293 126),(R Z5774 u106 106),(R u90 Z1348 90)⟩,⟨(R (R Z1674 u80 80) u94 94),Z3863,(R Z7086 u94 94),(R (R Z1674 u80 80) u94 94)⟩⟩,⟨⟨(R u90 Z920 90),(R u49 Z2491 49),(R Z4821 u8 8),(R u90 Z920 90)⟩,⟨Z1110,Z2946,(R (R Z5258 u79 79) u93 93),Z1110⟩,⟨Z1433,Z3324,Z6786,Z1433⟩,⟨Z1858,(R Z4009 u8 8),(R Z7457 u94 94),Z1858⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z2050,Z4580,(R (R Z7653 u88 88) u94 94)⟩,⟨Z993,(R u113 Z2602 113),(R Z4895 u8 8),Z993⟩,⟨Z1168,Z3070,(R Z5475 u106 106),Z1168⟩,⟨Z1578,Z3613,Z6863,Z1578⟩⟩,⟨⟨(R Z321 u8 8),Z2176,(R (R Z4769 u8 8) u79 79),(R Z321 u8 8)⟩,⟨Z1029,(R u113 Z2714 113),(R Z4965 u76 76),Z1029⟩,⟨(R (R Z1226 u8 8) u56 56),Z3234,(R Z5653 u93 93),(R (R Z1226 u8 8) u56 56)⟩,⟨Z1616,Z3763,(R Z6963 u70 70),Z1616⟩⟩,⟨⟨(R u16 Z729 16),(R u45 Z2298 45),(R Z4796 u8 8),(R u16 Z729 16)⟩,⟨Z1097,(R u120 Z2822 120),(R Z5212 u79 79),Z1097⟩,⟨Z1365,(R u126 Z3303 126),Z5782,Z1365⟩,⟨Z1742,Z3880,(R Z7139 u94 94),Z1742⟩⟩,⟨⟨Z936,(R u113 Z2507 113),(R (R Z4849 u8 8) u93 93),Z936⟩,⟨Z1114,(R u126 (R u90 Z2979 90) 126),(R Z5291 u79 79),Z1114⟩,⟨(R u90 Z1450 90),Z3465,Z6799,(R u90 Z1450 90)⟩,⟨Z1876,(R Z4031 u8 8),(R Z7507 u88 88),Z1876⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1943,(R Z4104 u76 76),(R Z7574 u88 88)⟩,⟨Z969,(R u49 Z2527 49),(R (R Z4862 u8 8) u106 106),Z969⟩,⟨(R (R (R Z1147 u70 70) u88 88) u94 94),(R u43 Z3009 43),Z5379,(R (R (R Z1147 u70 70) u88 88) u94 94)⟩,⟨Z1471,Z3519,(R Z6822 u88 88),Z1471⟩⟩,⟨⟨Z161,(R u120 Z2083 120),(R (R (R Z4734 u8 8) u76 76) u79 79),(R (R Z7659 u88 88) u94 94)⟩,⟨Z1002,(R Z2650 u56 56),(R Z4937 u76 76),Z1002⟩,⟨Z1189,Z3100,(R Z5521 u93 93),Z1189⟩,⟨Z1583,Z3675,Z6870,Z1583⟩⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),(R (R u107 (R Z2241 u105 105) 107) u111 111),(R (R (R Z4778 u8 8) u79 79) u106 106),(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨Z1044,(R u126 (R u120 Z2771 120) 126),(R Z5018 u76 76),Z1044⟩,⟨(R u90 Z1284 90),Z3270,Z5756,(R u90 Z1284 90)⟩,⟨(R u16 Z1631 16),Z3830,(R (R Z6981 u70 70) u88 88),(R u16 Z1631 16)⟩⟩,⟨⟨(R u16 Z796 16),(R u45 (R u43 Z2395 43) 45),(R Z4804 u8 8),(R u16 Z796 16)⟩,⟨Z1103,(R u120 Z2878 120),(R Z5219 u79 79),Z1103⟩,⟨Z1404,(R u120 Z3308 120),(R Z5981 u88 88),Z1404⟩,⟨(R u43 Z1789 43),Z3887,(R Z7411 u88 88),(R u43 Z1789 43)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),(R (R (R Z1991 u70 70) u101 101) u110 110),(R Z4328 u93 93),(R Z7598 u94 94)⟩,⟨Z984,(R u113 Z2554 113),(R (R Z4870 u8 8) u106 106),Z984⟩,⟨Z1151,(R u107 Z3033 107),Z5421,Z1151⟩,⟨(R (R (R Z1545 u14 14) u26 26) u62 62),Z3547,(R Z6839 u94 94),(R (R (R Z1545 u14 14) u26 26) u62 62)⟩⟩,⟨⟨(R (R Z188 u66 66) u76 76),(R u120 Z2089 120),(R (R Z4743 u8 8) u76 76),(R Z7738 u94 94)⟩,⟨Z1008,(R u120 Z2661 120),(R (R Z4955 u76 76) u93 93),Z1008⟩,⟨Z1193,(R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126),(R Z5541 u93 93),Z1193⟩,⟨Z1587,Z3712,(R Z6933 u70 70),Z1587⟩⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),(R u43 Z2248 43),(R Z4784 u8 8),(R (R (R Z405 u70 70) u80 80) u88 88)⟩,⟨Z1065,(R u126 Z2777 126),(R (R Z5042 u76 76) u106 106),Z1065⟩,⟨(R u90 Z1342 90),(R (R Z3290 u56 56) u62 62),Z5765,(R u90 Z1342 90)⟩,⟨(R u16 Z1642 16),Z3860,(R (R Z7004 u70 70) u94 94),(R u16 Z1642 16)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z2484 u80 80) u110 110) u111 111),(R Z4810 u8 8),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1107,(R u120 (R Z2892 u88 88) 120),(R Z5234 u79 79),Z1107⟩,⟨Z1423,Z3319,Z6779,Z1423⟩,⟨Z1837,(R (R Z3976 u8 8) u76 76),(R Z7430 u88 88),Z1837⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z2018,Z4360,Z7611⟩,⟨Z989,(R u49 Z2576 49),(R (R Z4889 u8 8) u106 106),Z989⟩,⟨Z1158,(R u107 Z3044 107),(R Z5459 u93 93),Z1158⟩,⟨Z1575,Z3591,(R Z6853 u94 94),Z1575⟩⟩,⟨⟨(R u1 Z206 1),(R u120 Z2095 120),(R (R Z4748 u8 8) u76 76),(R Z7779 u94 94)⟩,⟨Z1019,(R u49 Z2688 49),(R Z4959 u76 76),Z1019⟩,⟨Z1203,Z3211,Z5578,Z1203⟩,⟨Z1592,Z3735,(R Z6945 u70 70),Z1592⟩⟩,⟨⟨(R u43 Z531 43),(R u107 Z2274 107),(R Z4792 u8 8),(R u43 Z531 43)⟩,⟨(R (R Z1094 u69 69) u93 93),(R u120 Z2818 120),(R Z5205 u79 79),(R (R Z1094 u69 69) u93 93)⟩,⟨(R u90 (R u74 Z1349 74) 90),(R u126 Z3294 126),(R Z5776 u106 106),(R u90 (R u74 Z1349 74) 90)⟩,⟨(R (R (R Z1675 u80 80) u88 88) u94 94),Z3866,(R Z7098 u94 94),(R (R (R Z1675 u80 80) u88 88) u94 94)⟩⟩,⟨⟨(R u90 Z924 90),(R u49 Z2495 49),(R Z4823 u8 8),(R u90 Z924 90)⟩,⟨Z1111,(R (R Z2971 u26 26) u62 62),(R (R Z5267 u79 79) u93 93),Z1111⟩,⟨(R u90 Z1440 90),Z3357,Z6788,(R u90 Z1440 90)⟩,⟨Z1859,(R Z4010 u8 8),(R Z7460 u94 94),Z1859⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2051,Z4588,(R (R Z7654 u88 88) u94 94)⟩,⟨Z995,(R u113 Z2614 113),(R Z4897 u8 8),Z995⟩,⟨Z1185,Z3075,(R Z5496 u106 106),Z1185⟩,⟨Z1579,Z3652,Z6864,Z1579⟩⟩,⟨⟨Z332,(R Z2177 u10 10),(R (R Z4772 u8 8) u79 79),Z332⟩,⟨Z1030,(R u113 Z2720 113),(R Z4974 u76 76),Z1030⟩,⟨Z1267,(R (R Z3258 u111 111) u125 125),Z5667,Z1267⟩,⟨(R (R Z1619 u79 79) u93 93),Z3795,(R Z6967 u70 70),(R (R Z1619 u79 79) u93 93)⟩⟩,⟨⟨(R Z750 u13 13),(R u45 (R Z2312 u13 13) 45),(R Z4798 u8 8),(R Z750 u13 13)⟩,⟨Z1098,(R u120 Z2867 120),(R Z5213 u79 79),Z1098⟩,⟨Z1383,(R u126 (R u120 Z3304 120) 126),Z5787,Z1383⟩,⟨(R (R Z1779 u66 66) u106 106),Z3881,(R Z7140 u94 94),(R (R Z1779 u66 66) u106 106)⟩⟩,⟨⟨Z941,(R u113 Z2511 113),(R (R Z4854 u8 8) u93 93),Z941⟩,⟨Z1115,(R u126 Z2983 126),(R Z5304 u79 79),Z1115⟩,⟨(R u90 Z1452 90),Z3498,Z6800,(R u90 Z1452 90)⟩,⟨Z1886,(R Z4032 u8 8),(R Z7533 u94 94),Z1886⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z1962,(R Z4216 u79 79),(R Z7588 u94 94)⟩,⟨Z970,(R u113 Z2549 113),(R Z4863 u8 8),Z970⟩,⟨Z1148,(R u43 Z3018 43),Z5381,Z1148⟩,⟨(R Z1490 u13 13),Z3521,(R Z6823 u88 88),(R Z1490 u13 13)⟩⟩,⟨⟨(R Z164 u8 8),(R u120 Z2085 120),(R (R Z4736 u8 8) u76 76),(R Z7733 u94 94)⟩,⟨Z1005,(R Z2651 u56 56),(R Z4947 u76 76),Z1005⟩,⟨Z1190,Z3104,Z5522,Z1190⟩,⟨Z1584,Z3680,Z6871,Z1584⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),Z2242,(R (R Z4779 u8 8) u79 79),(R (R Z401 u70 70) u80 80)⟩,⟨Z1057,(R u126 (R u120 Z2774 120) 126),(R Z5024 u76 76),Z1057⟩,⟨(R (R Z1306 u73 73) u93 93),Z3271,Z5758,(R (R Z1306 u73 73) u93 93)⟩,⟨Z1634,Z3843,(R (R Z6992 u70 70) u94 94),Z1634⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z2435,(R Z4805 u8 8),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1104,(R u120 Z2880 120),(R Z5223 u79 79),Z1104⟩,⟨Z1410,Z3309,(R Z5993 u94 94),Z1410⟩,⟨(R u107 Z1819 107),Z3888,(R Z7414 u94 94),(R u107 Z1819 107)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z1993 u70 70) u101 101) u110 110),Z4350,(R Z7600 u94 94)⟩,⟨Z985,(R u113 Z2555 113),(R (R Z4877 u8 8) u106 106),Z985⟩,⟨Z1152,(R u107 Z3037 107),Z5426,Z1152⟩,⟨Z1572,Z3555,Z6842,Z1572⟩⟩,⟨⟨(R (R Z193 u66 66) u76 76),(R u120 Z2091 120),(R (R Z4744 u8 8) u76 76),Z7753⟩,⟨Z1009,(R u120 Z2671 120),(R Z4956 u76 76),Z1009⟩,⟨Z1194,(R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126),Z5546,Z1194⟩,⟨Z1588,Z3716,(R (R Z6934 u70 70) u88 88),Z1588⟩⟩,⟨⟨(R u43 Z519 43),(R u43 Z2250 43),(R Z4785 u8 8),(R u43 Z519 43)⟩,⟨(R (R Z1089 u69 69) u93 93),(R u126 Z2780 126),(R Z5048 u76 76),(R (R Z1089 u69 69) u93 93)⟩,⟨(R u90 (R u74 Z1343 74) 90),(R u126 Z3291 126),Z5767,(R u90 (R u74 Z1343 74) 90)⟩,⟨Z1643,Z3861,(R (R Z7005 u70 70) u94 94),Z1643⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z2485 u80 80) u110 110) u111 111),(R Z4812 u8 8),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1108,(R u113 Z2934 113),(R (R Z5247 u79 79) u93 93),Z1108⟩,⟨Z1431,Z3320,(R Z6781 u88 88),Z1431⟩,⟨Z1849,(R (R Z3983 u8 8) u79 79),(R Z7433 u88 88),Z1849⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z2048 u101 101) u111 111),Z4570,(R (R Z7643 u88 88) u94 94)⟩,⟨Z990,(R u49 Z2579 49),(R (R Z4891 u8 8) u106 106),Z990⟩,⟨Z1160,Z3052,(R Z5461 u93 93),Z1160⟩,⟨Z1576,Z3598,Z6856,Z1576⟩⟩,⟨⟨Z300,Z2097,(R (R Z4750 u8 8) u76 76),(R Z7782 u94 94)⟩,⟨Z1023,(R u49 Z2694 49),(R Z4961 u76 76),Z1023⟩,⟨(R Z1223 u56 56),Z3216,Z5580,(R Z1223 u56 56)⟩,⟨Z1603,Z3739,(R (R Z6959 u70 70) u88 88),Z1603⟩⟩,⟨⟨(R u107 Z558 107),(R u107 Z2276 107),(R (R Z4793 u8 8) u106 106),(R u107 Z558 107)⟩,⟨Z1095,(R u120 Z2820 120),(R Z5208 u79 79),Z1095⟩,⟨(R u90 (R u74 Z1353 74) 90),(R u120 Z3298 120),(R Z5778 u106 106),(R u90 (R u74 Z1353 74) 90)⟩,⟨(R (R (R Z1677 u80 80) u88 88) u94 94),Z3868,(R (R Z7109 u88 88) u94 94),(R (R (R Z1677 u80 80) u88 88) u94 94)⟩⟩,⟨⟨(R u90 Z927 90),(R u49 Z2496 49),(R Z4825 u8 8),(R u90 Z927 90)⟩,⟨Z1112,(R u126 Z2973 126),(R Z5274 u79 79),Z1112⟩,⟨(R u90 Z1441 90),Z3382,(R Z6794 u88 88),(R u90 Z1441 90)⟩,⟨Z1862,(R Z4011 u8 8),(R Z7492 u94 94),Z1862⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2060,Z4700,(R (R Z7655 u88 88) u94 94)⟩,⟨Z996,(R u113 Z2617 113),(R Z4902 u8 8),Z996⟩,⟨Z1186,Z3076,Z5500,Z1186⟩,⟨Z1580,Z3654,Z6866,Z1580⟩⟩,⟨⟨Z333,(R u43 Z2225 43),(R (R Z4774 u8 8) u79 79),Z333⟩,⟨(R Z1038 u88 88),(R (R Z2760 u56 56) u62 62),(R Z4997 u76 76),(R Z1038 u88 88)⟩,⟨(R Z1276 u26 26),(R (R Z3260 u111 111) u125 125),(R Z5712 u93 93),(R Z1276 u26 26)⟩,⟨(R (R Z1621 u79 79) u93 93),Z3799,(R (R (R Z6973 u70 70) u88 88) u94 94),(R (R Z1621 u79 79) u93 93)⟩⟩,⟨⟨(R u16 Z783 16),(R u45 Z2334 45),(R Z4799 u8 8),(R u16 Z783 16)⟩,⟨Z1099,(R u120 Z2868 120),(R Z5215 u79 79),Z1099⟩,⟨Z1385,(R u126 (R u120 Z3305 120) 126),Z5829,Z1385⟩,⟨(R Z1780 u66 66),Z3882,(R Z7142 u94 94),(R Z1780 u66 66)⟩⟩,⟨⟨Z957,(R u113 Z2521 113),(R Z4859 u8 8),Z957⟩,⟨Z1128,(R u126 (R u90 Z2985 90) 126),Z5317,Z1128⟩,⟨(R u90 Z1454 90),Z3500,Z6801,(R u90 Z1454 90)⟩,⟨Z1887,(R (R Z4056 u76 76) u79 79),(R Z7534 u94 94),Z1887⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z1965,(R Z4236 u79 79),Z7589⟩,⟨Z979,(R u113 Z2550 113),(R Z4865 u8 8),Z979⟩,⟨Z1149,(R u107 Z3028 107),Z5409,Z1149⟩,⟨Z1521,Z3545,(R Z6824 u88 88),Z1521⟩⟩,⟨⟨Z173,(R u120 Z2087 120),(R (R (R Z4740 u8 8) u76 76) u93 93),(R Z7734 u94 94)⟩,⟨Z1006,(R Z2653 u56 56),(R Z4949 u76 76),Z1006⟩,⟨Z1191,(R u45 Z3121 45),(R Z5532 u93 93),Z1191⟩,⟨Z1585,Z3707,Z6872,Z1585⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R u43 Z2244 43),(R (R Z4781 u8 8) u79 79),(R (R Z402 u70 70) u88 88)⟩,⟨Z1063,(R u126 (R u120 Z2775 120) 126),(R Z5031 u76 76),Z1063⟩,⟨(R u90 Z1335 90),Z3274,Z5760,(R u90 Z1335 90)⟩,⟨Z1636,Z3854,(R (R Z7001 u70 70) u94 94),Z1636⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z2482 u110 110) u111 111),(R Z4806 u8 8),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1105,(R u120 (R Z2889 u88 88) 120),(R (R Z5224 u79 79) u93 93),Z1105⟩,⟨Z1412,(R u120 Z3310 120),(R Z6725 u70 70),Z1412⟩,⟨(R u107 Z1828 107),(R (R Z3974 u8 8) u76 76),(R (R Z7425 u88 88) u94 94),(R u107 Z1828 107)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z1994 u70 70) u101 101) u110 110),Z4352,(R Z7601 u94 94)⟩,⟨Z986,(R u113 Z2556 113),(R Z4882 u8 8),Z986⟩,⟨Z1154,(R u107 Z3041 107),Z5428,Z1154⟩,⟨Z1573,Z3557,(R Z6850 u94 94),Z1573⟩⟩,⟨⟨(R u1 Z195 1),(R u120 Z2092 120),(R (R (R Z4745 u8 8) u76 76) u106 106),(R Z7769 u94 94)⟩,⟨Z1017,(R u120 Z2672 120),(R Z4957 u76 76),Z1017⟩,⟨(R Z1197 u88 88),(R u126 (R (R (R Z3209 u94 94) u110 110) u125 125) 126),Z5548,(R Z1197 u88 88)⟩,⟨Z1589,Z3721,(R (R Z6937 u70 70) u94 94),Z1589⟩⟩,⟨⟨(R u43 Z522 43),(R u43 Z2252 43),(R Z4789 u8 8),(R u43 Z522 43)⟩,⟨(R Z1091 u69 69),Z2807,(R Z5050 u76 76),(R Z1091 u69 69)⟩,⟨(R u90 (R u74 Z1347 74) 90),(R u126 (R u120 Z3292 120) 126),Z5769,(R u90 (R u74 Z1347 74) 90)⟩,⟨(R (R Z1673 u88 88) u94 94),Z3862,(R (R Z7008 u70 70) u94 94),(R (R Z1673 u88 88) u94 94)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R u49 Z2490 49),(R Z4816 u8 8),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1109,(R (R Z2942 u105 105) u125 125),(R Z5248 u79 79),Z1109⟩,⟨Z1432,Z3322,(R Z6784 u94 94),Z1432⟩,⟨Z1853,(R (R Z3984 u8 8) u79 79),(R Z7456 u94 94),Z1853⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z2049,Z4572,(R (R Z7652 u88 88) u94 94)⟩,⟨Z992,(R u49 Z2588 49),(R (R Z4893 u8 8) u106 106),Z992⟩,⟨Z1164,Z3067,Z5468,Z1164⟩,⟨Z1577,Z3602,Z6857,Z1577⟩⟩,⟨⟨Z320,(R u45 (R u43 Z2103 43) 45),(R (R Z4768 u8 8) u79 79),Z7802⟩,⟨Z1024,(R u113 Z2708 113),(R Z4963 u76 76),Z1024⟩,⟨(R (R Z1224 u8 8) u56 56),Z3220,Z5585,(R (R Z1224 u8 8) u56 56)⟩,⟨Z1607,Z3756,(R (R Z6962 u70 70) u94 94),Z1607⟩⟩,⟨⟨(R Z589 u10 10),(R (R Z2294 u76 76) u106 106),(R Z4794 u8 8),(R Z589 u10 10)⟩,⟨Z1096,(R u120 Z2821 120),(R (R Z5211 u79 79) u93 93),Z1096⟩,⟨Z1362,(R u126 (R u120 Z3301 120) 126),Z5780,Z1362⟩,⟨(R u113 (R u65 Z1714 65) 113),Z3875,(R Z7138 u94 94),(R u113 (R u65 Z1714 65) 113)⟩⟩,⟨⟨(R Z932 u66 66),(R u49 Z2499 49),(R Z4841 u8 8),(R Z932 u66 66)⟩,⟨Z1113,(R u90 Z2976 90),(R Z5276 u79 79),Z1113⟩,⟨(R u90 Z1443 90),Z3434,(R Z6797 u94 94),(R u90 Z1443 90)⟩,⟨Z1875,(R Z4012 u8 8),(R (R Z7503 u88 88) u94 94),Z1875⟩⟩⟩,⟨⟨⟨Z139,Z2079,Z4708,(R (R Z7656 u88 88) u94 94)⟩,⟨Z999,Z2628,(R (R Z4922 u76 76) u79 79),Z999⟩,⟨Z1187,Z3077,Z5502,Z1187⟩,⟨Z1581,Z3656,Z6868,Z1581⟩⟩,⟨⟨Z336,(R u107 Z2228 107),(R (R Z4775 u8 8) u79 79),Z336⟩,⟨(R Z1040 u88 88),(R u126 (R u120 Z2762 120) 126),(R (R Z5007 u76 76) u93 93),(R Z1040 u88 88)⟩,⟨(R Z1278 u26 26),(R (R Z3261 u111 111) u125 125),(R Z5716 u93 93),(R Z1278 u26 26)⟩,⟨(R (R Z1622 u79 79) u93 93),Z3800,(R (R Z6974 u70 70) u88 88),(R (R Z1622 u79 79) u93 93)⟩⟩,⟨⟨(R u16 Z784 16),(R u45 (R u43 Z2393 43) 45),(R Z4801 u8 8),(R u16 Z784 16)⟩,⟨Z1100,(R u120 Z2869 120),(R (R Z5216 u79 79) u106 106),Z1100⟩,⟨Z1391,(R u126 Z3306 126),Z5831,Z1391⟩,⟨(R (R Z1781 u66 66) u106 106),Z3883,(R Z7399 u88 88),(R (R Z1781 u66 66) u106 106)⟩⟩,⟨⟨Z958,(R u49 Z2524 49),(R Z4860 u8 8),Z958⟩,⟨(R (R (R Z1142 u70 70) u88 88) u94 94),(R u126 (R u90 Z2990 90) 126),Z5322,(R (R (R Z1142 u70 70) u88 88) u94 94)⟩,⟨(R Z1464 u76 76),Z3506,Z6812,(R Z1464 u76 76)⟩,⟨Z1889,(R Z4084 u76 76),(R (R Z7569 u88 88) u94 94),Z1889⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10709 ok10709)
