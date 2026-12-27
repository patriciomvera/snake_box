import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s23289 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107212987236382) (lf 57349) (lf 57349)) (node (lf 7583834153) (lf 138550008840238) (lf 7583834153) (lf 7583834153)) (node (lf 1071971074416623758) (lf 8560117987306438590472) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 132507192074449)) (node (node (lf 1155085) (lf 918834384642424867) (lf 1155085) (lf 1155085)) (node (lf 1531963) (lf 1080973869248479278) (lf 1531963) (lf 1531963)) (node (lf 16711950553) (lf 765703206855852070) (lf 16711950553) (lf 16711950553)) (lf 9445854497302812229816)) (node (node (lf 972878685320429704) (lf 1117024662070427760) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 1581121) (lf 8855364999165921312826) (lf 1581121) (lf 1581121)) (node (lf 1876163) (lf 8560136017098110894116) (lf 1876163) (lf 1876163)) (lf 3350935)) (node (node (lf 88859811084653856798556166) (lf 102266124582952) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912455614601) (lf 1044951121154342920) (lf 114912455614601) (lf 114912455614601)) (lf 1117020816129425608) (lf 3424585))) (node (node (node (lf 1335435) (lf 1080971123556745246) (lf 1335435) (lf 1335435)) (node (lf 12416606373) (lf 900825490133680192) (lf 12416606373) (lf 12416606373)) (node (lf 1080987069898670280) (lf 846764700271607820) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 68727597867123)) (node (node (lf 5301985295) (lf 927848738104918074) (lf 5301985295) (lf 5301985295)) (node (lf 9224227824150620029098) (lf 7600896327959819272246) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1810587) (lf 114360619106346) (lf 1810587) (lf 1810587)) (lf 14020088513050675347548)) (node (node (lf 12684894349) (lf 819749700785061918) (lf 12684894349) (lf 12684894349)) (node (lf 565315) (lf 8265060184905422045248) (lf 565315) (lf 565315)) (node (lf 7852630117) (lf 1153049059365027882) (lf 7852630117) (lf 7852630117)) (lf 3473695)) (node (node (lf 7046766629) (lf 116553870065704) (lf 7046766629) (lf 7046766629)) (node (lf 8560262142083443769480) (lf 950362886608748582) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 68727060930637) (lf 3424599))) (node (node (node (lf 13221601413) (lf 136352529055784) (lf 13221601413) (lf 13221601413)) (node (lf 34638441930791) (lf 1008922876307046484) (lf 34638441930791) (lf 34638441930791)) (node (lf 1098999269653364932) (lf 140748226936846) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 16980549845)) (node (node (lf 3422740499) (lf 1080971125838446656) (lf 3422740499) (lf 3422740499)) (node (lf 12685107373) (lf 8855337975369133785142) (lf 12685107373) (lf 12685107373)) (node (lf 15101305037) (lf 1071957877122252856) (lf 15101305037) (lf 15101305037)) (lf 17248936127)) (node (node (lf 720663361889681550) (lf 7084369466302363254814) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 112713432342661) (lf 9150666030031676768320) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892455) (lf 140751448539196) (lf 1892455) (lf 1892455)) (lf 3326251)) (node (node (lf 103915460059301) (lf 1080966172666970152) (lf 103915460059301) (lf 103915460059301)) (node (lf 12249124504285601153092) (lf 17181573203) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 139104127590605) (lf 3342697))) (node (node (node (lf 1122313) (lf 112163272884270) (lf 1122313) (lf 1122313)) (node (lf 35737953558569) (lf 900822184887795758) (lf 35737953558569) (lf 35737953558569)) (node (lf 1728663) (lf 140751448162318) (lf 1728663) (lf 1728663)) (lf 2039929)) (node (node (lf 10671546515) (lf 1117004870861127756) (lf 10671546515) (lf 10671546515)) (node (lf 35738356211743) (lf 7600923351756606799930) (lf 35738356211743) (lf 35738356211743)) (node (lf 193520556818520) (lf 140750240350270) (lf 193520556818520) (lf 193520556818520)) (lf 17248821441)) (node (node (lf 1351843) (lf 9150449838557864919070) (lf 1351843) (lf 1351843)) (node (lf 15503843527) (lf 9298167931624653324364) (lf 15503843527) (lf 15503843527)) (lf 66528037642281) (lf 3244349)) (node (node (lf 4228243495) (lf 1117009263874179112) (lf 4228243495) (lf 4228243495)) (node (lf 8117504253868195217548) (lf 1044923083607834632) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16175194343) (lf 3375481)))) (node (node (node (node (lf 155655) (lf 819744752982736926) (lf 155655) (lf 155655)) (node (lf 1466419) (lf 1008906383632629814) (lf 1466419) (lf 1466419)) (node (lf 132505178595533) (lf 936853185225015304) (lf 132505178595533) (lf 132505178595533)) (lf 141303419347153)) (node (node (lf 112711552835723) (lf 1080963977066709046) (lf 112711552835723) (lf 112711552835723)) (node (lf 33539064487963) (lf 1117004865827602478) (lf 33539064487963) (lf 33539064487963)) (node (lf 2040025) (lf 855775199403425830) (lf 2040025) (lf 2040025)) (lf 8389615675)) (node (node (lf 2080595979) (lf 1135043458626453624) (lf 2080595979) (lf 2080595979)) (node (lf 1441187619047702584) (lf 9150539925943575281722) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892547) (lf 7231970444888118886438) (lf 1892547) (lf 1892547)) (lf 3375377)) (node (node (lf 126455045701766) (lf 113261241024552) (lf 126455045701766) (lf 126455045701766)) (node (lf 114912455598217) (lf 116009885581332) (lf 114912455598217) (lf 114912455598217)) (lf 7449976939) (lf 3391821))) (node (node (node (lf 1089541) (lf 13087637544) (lf 1089541) (lf 1089541)) (node (lf 16443138213) (lf 1008911881190768704) (lf 16443138213) (lf 16443138213)) (node (lf 1728707) (lf 1153024868095590412) (lf 1728707) (lf 1728707)) (lf 13724936101522781798484)) (node (node (lf 86871016292486) (lf 1116999922454822970) (lf 86871016292486) (lf 86871016292486)) (node (lf 1548349) (lf 9150422830154240180278) (lf 1548349) (lf 1548349)) (node (lf 2056395) (lf 828760198708920370) (lf 2056395) (lf 2056395)) (lf 14020088509751603462204)) (node (node (lf 120957017735308) (lf 1008900885134966814) (lf 120957017735308) (lf 120957017735308)) (node (lf 1630403) (lf 7822347334334842257472) (lf 1630403) (lf 1630403)) (node (lf 7852564517) (lf 1153025970157371442) (lf 7852564517) (lf 7852564517)) (lf 3195173)) (node (node (lf 57728185999369) (lf 138546786975784) (lf 57728185999369) (lf 57728185999369)) (node (lf 7181279307) (lf 950363986388828202) (lf 7181279307) (lf 7181279307)) (lf 13429788193594314358860) (lf 3318163))) (node (node (node (lf 2617319431) (lf 13087637550) (lf 2617319431) (lf 2617319431)) (node (lf 93696104730989123407757334) (lf 1135030262943416416) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 680007) (lf 6936741461720796839950) (lf 680007) (lf 680007)) (lf 8121147507)) (node (node (lf 1243039678052057092) (lf 1135014321366990912) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 16980123837) (lf 8855355989767643299894) (lf 16980123837) (lf 16980123837)) (node (lf 16980353237) (lf 882808891795603516) (lf 16980353237) (lf 16980353237)) (lf 140754267521214)) (node (node (lf 1319071) (lf 8855256897381701435422) (lf 1319071) (lf 1319071)) (node (lf 117111747289221) (lf 9298077857433082495048) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449927719) (lf 1044949475913433156) (lf 7449927719) (lf 7449927719)) (lf 3162419)) (node (node (lf 103915460010125) (lf 927847081589604392) (lf 103915460010125) (lf 103915460010125)) (node (lf 12249124504285601103884) (lf 720654014831771656) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 9298240007368016167116) (lf 3260781))) (node (node (node (lf 109960357789828) (lf 131954482479150) (lf 109960357789828) (lf 109960357789828)) (node (lf 1405158271937331240) (lf 1116994970222805038) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 1108004269683425430) (lf 127554087092244) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 13872496543863466033208)) (node (node (lf 12282159239) (lf 1080977173353726030) (lf 12282159239) (lf 12282159239)) (node (lf 34638576082975) (lf 9150449853951027707962) (lf 34638576082975) (lf 34638576082975)) (node (lf 1153045214430691488) (lf 130855843659886) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 141304224686273)) (node (node (lf 1351717) (lf 8855337962174994251806) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 9150666037728258162766) (lf 1646665) (lf 1646665)) (lf 108807456308923179341512744) (lf 3408193)) (node (node (lf 7449600047) (lf 1135030259721961512) (lf 7449600047) (lf 7449600047)) (node (lf 8707854109071898083468) (lf 140748226887688) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16040911055) (lf 3473785)))) (node (node (node (node (lf 1138821) (lf 878307491057238046) (lf 1138821) (lf 1138821)) (node (lf 11289920815357025861650) (lf 864793394579767354) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 123709085556937) (lf 1071971069651173384) (lf 123709085556937) (lf 123709085556937)) (lf 1153054011597586640)) (node (node (lf 13758734477) (lf 1135014320695902262) (lf 13758734477) (lf 13758734477)) (node (lf 34638576115755) (lf 1117009263874179118) (lf 34638576115755) (lf 34638576115755)) (node (lf 680011) (lf 1062940782262845478) (lf 680011) (lf 680011)) (lf 16980598971)) (node (node (lf 1269899) (lf 864777994169024542) (lf 1269899) (lf 1269899)) (node (lf 141300197744801) (lf 7600959383852160712768) (lf 141300197744801) (lf 141300197744801)) (node (lf 1925283) (lf 1071971071664439334) (lf 1925283) (lf 1925283)) (lf 3227925)) (node (node (lf 31338833174565) (lf 136350985551912) (lf 31338833174565) (lf 31338833174565)) (node (lf 128107668971721) (lf 116011094507580) (lf 128107668971721) (lf 128107668971721)) (lf 16040960235) (lf 3457359))) (node (node (node (lf 4630618117) (lf 102265520603176) (lf 4630618117) (lf 4630618117)) (node (lf 16443220133) (lf 1117002670294368328) (lf 16443220133) (lf 16443220133)) (node (lf 64327672045589) (lf 765699907113009166) (lf 64327672045589) (lf 64327672045589)) (lf 16980549875)) (node (node (lf 113260302033030) (lf 918839888039215168) (lf 113260302033030) (lf 113260302033030)) (node (lf 173731159187514) (lf 7600923349557583544374) (lf 173731159187514) (lf 173731159187514)) (node (lf 1810525) (lf 1044932980823097394) (lf 1810525) (lf 1810525)) (lf 9445872513900345000124)) (node (node (lf 120958896832652) (lf 819741997224280094) (lf 120958896832652) (lf 120958896832652)) (node (lf 42336097181701) (lf 9298086860234290741312) (lf 42336097181701) (lf 42336097181701)) (node (lf 15638241477) (lf 8560136028093227171896) (lf 15638241477) (lf 15638241477)) (lf 3326245)) (node (node (lf 10994736874783047434250) (lf 954863182198259752) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 15772262603) (lf 1062965521945559082) (lf 15772262603) (lf 15772262603)) (lf 139104127639757) (lf 3473761))) (node (node (node (lf 9597689991) (lf 123156846370912) (lf 9597689991) (lf 9597689991)) (node (lf 101717107859607) (lf 900819985864507438) (lf 101717107859607) (lf 101717107859607)) (node (lf 974871) (lf 936852086116024334) (lf 974871) (lf 974871)) (lf 2040055)) (node (node (lf 2080563219) (lf 1080973874818842696) (lf 2080563219) (lf 2080563219)) (node (lf 1548461) (lf 8265096208204882935862) (lf 1548461) (lf 1548461)) (node (lf 2072797) (lf 1098981673909780540) (lf 2072797) (lf 2072797)) (lf 17249050865)) (node (node (lf 1581217) (lf 7379535385880762466334) (lf 1581217) (lf 1581217)) (node (lf 8412670170696942895236) (lf 8855392028460266979400) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257863) (lf 1071984268622545000) (lf 15638257863) (lf 15638257863)) (lf 3359031)) (node (node (lf 1062952877763674276) (lf 1116998268757737512) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130306155323589) (lf 738678308946083848) (lf 130306155323589) (lf 130306155323589)) (lf 9298226494919463764140) (lf 3342703))) (node (node (node (lf 9597722763) (lf 837769590141796387) (lf 9597722763) (lf 9597722763)) (node (lf 16711622839) (lf 927847081589604398) (lf 16711622839) (lf 16711622839)) (node (lf 6510288969) (lf 747687708834709540) (lf 6510288969) (lf 6510288969)) (lf 141303956300021)) (node (node (lf 12416458889) (lf 1080980471888609364) (lf 12416458889) (lf 12416458889)) (node (lf 106115691372703) (lf 8855337977568157040698) (lf 106115691372703) (lf 106115691372703)) (node (lf 827427) (lf 1071984265401319528) (lf 827427) (lf 827427)) (lf 9482761497348356702400)) (node (node (lf 1315106069256880132) (lf 9150512888952648220702) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 12101460469257547055112) (lf 9298239993616737894484) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 136904835915977) (lf 3547567)) (node (node (lf 61027123585063) (lf 102266124582958) (lf 61027123585063) (lf 61027123585063)) (node (lf 12322920488879339945998) (lf 8560027915313891016712) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 7584211053) (lf 3219847)))) (node (node (node (node (lf 1138823) (lf 927848736225869854) (lf 1138823) (lf 1138823)) (node (lf 12550824083) (lf 1008908582655885370) (lf 12550824083) (lf 12550824083)) (node (lf 8855446076609906966728) (lf 936826797213990924) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 16443662515)) (node (node (lf 5301723147) (lf 900827140340645946) (lf 5301723147) (lf 5301723147)) (node (lf 105015911276715) (lf 1135043453861691438) (lf 105015911276715) (lf 105015911276715)) (node (lf 104576584825608356753915930) (lf 801734202898137130) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 16846315707)) (node (node (lf 12550660251) (lf 1080950779504033822) (lf 12550660251) (lf 12550660251)) (node (lf 9445602264933595545760) (lf 9150485886046581620800) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7315726437) (lf 1153024870108856362) (lf 7315726437) (lf 7315726437)) (lf 3277079)) (node (node (lf 7046766631) (lf 105557411610664) (lf 7046766631) (lf 7046766631)) (node (lf 8560262142083443769540) (lf 950352990869733412) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16040943787) (lf 3473749))) (node (node (node (lf 9463472261) (lf 109964249595944) (lf 9463472261) (lf 9463472261)) (node (lf 134153036562596) (lf 1117004869317623884) (lf 134153036562596) (lf 134153036562596)) (node (lf 9003002018649834406084) (lf 855771899660582926) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16980582645)) (node (node (lf 122889) (lf 954870336271843392) (lf 122889) (lf 122889)) (node (lf 12953559227) (lf 9150449851752004452406) (lf 12953559227) (lf 12953559227)) (node (lf 6241820749) (lf 855785095008075832) (lf 6241820749) (lf 6241820749)) (lf 17249034487)) (node (node (lf 10551960982613777399822) (lf 954849988058660894) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 97926681115941660810297348) (lf 9298113881832055013440) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676901) (lf 1153029269363392572) (lf 15906676901) (lf 15906676901)) (lf 3326247)) (node (node (lf 1053944578930204834) (lf 864793387331960872) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 8634004080183119200394) (lf 950362887414054962) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 132507057823917) (lf 3162467))) (node (node (node (lf 11208351879) (lf 107214866432046) (lf 11208351879) (lf 11208351879)) (node (lf 9076653869361651925142) (lf 1080963973643681838) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2023641) (lf 936856484162600974) (lf 2023641) (lf 2023641)) (lf 16577880247)) (node (node (lf 1237139) (lf 954875282128011340) (lf 1237139) (lf 1237139)) (node (lf 35738356244535) (lf 9150666024534118629430) (lf 35738356244535) (lf 35738356244535)) (node (lf 1843297) (lf 1044939577892864062) (lf 1843297) (lf 1843297)) (lf 17249018081)) (node (node (lf 303139) (lf 7600923336363444011038) (lf 303139) (lf 303139)) (node (lf 98531217785703672605851654) (lf 8265096220299510841420) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15503777959) (lf 1153052362060709992) (lf 15503777959) (lf 15503777959)) (lf 3277113)) (node (node (lf 1062952877763625100) (lf 1008918473160097832) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 121509793800333) (lf 828750301493657608) (lf 121509793800333) (lf 121509793800333)) (lf 13503521126143666995246) (lf 3228021))) (node (node (node (lf 10403045515) (lf 864791188308672547) (lf 10403045515) (lf 10403045515)) (node (lf 1581241) (lf 1116998268757737518) (lf 1581241) (lf 1581241)) (node (lf 14564368585) (lf 855774099891798052) (lf 14564368585) (lf 14564368585)) (lf 141303956283577)) (node (node (lf 101165808402568) (lf 1080987066810892384) (lf 101165808402568) (lf 101165808402568)) (node (lf 12819325111) (lf 8265060181606887161914) (lf 12819325111) (lf 12819325111)) (node (lf 106994141370981130044981282) (lf 8560036937906308562980) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3260675)) (node (node (lf 1368103) (lf 9150666011339979096094) (lf 1368103) (lf 1368103)) (node (lf 114912455614661) (lf 950352988990685192) (lf 114912455614661) (lf 114912455614661)) (lf 136905372803273) (lf 3293509)) (node (node (lf 532527) (lf 116559775957038) (lf 532527) (lf 532527)) (node (lf 131405666967695) (lf 936842190108573704) (lf 131405666967695) (lf 131405666967695)) (lf 132507192107241) (lf 3506557))))) (node (node (node (node (node (lf 90117) (lf 94568940027934) (lf 90117) (lf 90117)) (node (lf 925737) (lf 837769597792239670) (lf 925737) (lf 925737)) (node (lf 1071970524325265550) (lf 936852085713371144) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 141303419363537)) (node (node (lf 1207006482449645572) (lf 927848737836482614) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 34638710399027) (lf 1117002666804314158) (lf 34638710399027) (lf 34638710399027)) (node (lf 1843417) (lf 801732003874881574) (lf 1843417) (lf 1843417)) (lf 9187586568371679461560)) (node (node (lf 118759605141640) (lf 1135039055815114787) (lf 118759605141640) (lf 118759605141640)) (node (lf 4362592317) (lf 9150512904345811009594) (lf 4362592317) (lf 4362592317)) (node (lf 1876131) (lf 6936741474914936373286) (lf 1876131) (lf 1876131)) (lf 3383707)) (node (node (lf 88859811120682653817520134) (lf 105564659515432) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128106595147913) (lf 950352989259120652) (lf 128106595147913) (lf 128106595147913)) (lf 1117024664621465800) (lf 3457353))) (node (node (node (lf 1597579) (lf 1116999920575774750) (lf 1597579) (lf 1597579)) (node (lf 16443187379) (lf 918839888643194944) (lf 16443187379) (lf 16443187379)) (node (lf 1080987069898653896) (lf 114359947853836) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 68727597867093)) (node (node (lf 25840603750407) (lf 954870335869190202) (lf 25840603750407) (lf 25840603750407)) (node (lf 9224227824150620029082) (lf 7822257256844736544822) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1728715) (lf 1044928582776586282) (lf 1728715) (lf 1728715)) (lf 14020088513050675347516)) (node (node (lf 14832377997) (lf 837764099294576670) (lf 14832377997) (lf 14832377997)) (node (lf 581699) (lf 8855355995265201438784) (lf 581699) (lf 581699)) (node (lf 7315693637) (lf 7010609522600271380530) (lf 7315693637) (lf 7315693637)) (lf 3490079)) (node (node (lf 3825541129) (lf 123151745138728) (lf 3825541129) (lf 3825541129)) (node (lf 8560262142083443753096) (lf 950357389318963242) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 13429788193594314408036) (lf 3490135))) (node (node (node (lf 13221798021) (lf 138549404860456) (lf 13221798021) (lf 13221798021)) (node (lf 34638307680295) (lf 1135023665873649748) (lf 34638307680295) (lf 34638307680295)) (node (lf 729159) (lf 6936723447322287325198) (lf 729159) (lf 729159)) (lf 16443547861)) (node (node (lf 945853788618670227) (lf 1116998271643877440) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 16980091067) (lf 9150485880549023481910) (lf 16980091067) (lf 16980091067)) (node (lf 16980386013) (lf 1098979474886524984) (lf 16980386013) (lf 16980386013)) (lf 16846348479)) (node (node (lf 855771900802187414) (lf 7379517371482252951582) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 125908377215173) (lf 9298239982621621616704) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449944167) (lf 1153049060572987452) (lf 7449944167) (lf 7449944167)) (lf 3178801)) (node (node (lf 95119232770189) (lf 1135009369000722472) (lf 95119232770189) (lf 95119232770189)) (node (lf 12249052438445024641036) (lf 720652915320127496) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 139104127590573) (lf 3178861))) (node (node (node (lf 4899282953) (lf 113262784528430) (lf 4899282953) (lf 4899282953)) (node (lf 66524816023607) (lf 954865381221548078) (lf 66524816023607) (lf 66524816023607)) (node (lf 2023623) (lf 91270202834964) (lf 2023623) (lf 2023623)) (lf 66528306077753)) (node (node (lf 12282159251) (lf 1135019269370642508) (lf 12282159251) (lf 12282159251)) (node (lf 35738356146207) (lf 7822284280641524072506) (lf 35738356146207) (lf 35738356146207)) (node (lf 141302345441441) (lf 114362363936836) (lf 141302345441441) (lf 141302345441441)) (lf 141304224751857)) (node (node (lf 1368227) (lf 9298023791147809767454) (lf 1368227) (lf 1368227)) (node (lf 13893165191) (lf 9298239989218691383372) (lf 13893165191) (lf 13893165191)) (lf 62129453998121) (lf 3277117)) (node (node (lf 3154436111) (lf 1135023662652096552) (lf 3154436111) (lf 3154436111)) (node (lf 8707800064226900869260) (lf 1062937482117349384) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 132507192058063) (lf 3408249)))) (node (node (node (node (lf 155659) (lf 878301993499017246) (lf 155659) (lf 155659)) (node (lf 11289668611578869858322) (lf 1080963977670688822) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 123709085573321) (lf 936856483759947784) (lf 123709085573321) (lf 123709085573321)) (lf 141303419314385)) (node (node (lf 11610988677) (lf 1080971125167358006) (lf 11610988677) (lf 11610988677)) (node (lf 67624059232307) (lf 1135019264605519918) (lf 67624059232307) (lf 67624059232307)) (node (lf 761931) (lf 882796797167697958) (lf 761931) (lf 761931)) (lf 2072827)) (node (node (lf 3959676955) (lf 94568603516958) (lf 3959676955) (lf 3959676955)) (node (lf 106115691421881) (lf 9298113878533520130106) (lf 106115691421881) (lf 106115691421881)) (node (lf 1892515) (lf 936852087726637094) (lf 1892515) (lf 1892515)) (lf 3522833)) (node (node (lf 1035927981061849222) (lf 116559775957032) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128107668906181) (lf 116011093688340) (lf 128107668906181) (lf 128107668906181)) (lf 7315742795) (lf 3490125))) (node (node (node (lf 2483101701) (lf 10939121704) (lf 2483101701) (lf 2483101701)) (node (lf 12685090981) (lf 1080969475228827712) (lf 12685090981) (lf 12685090981)) (node (lf 1990867) (lf 1153025967607234572) (lf 1990867) (lf 1990867)) (lf 13724936103172250566740)) (node (node (lf 927828394254614662) (lf 1135014320964337722) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 68723839311931) (lf 9297996782744185028662) (lf 68723839311931) (lf 68723839311931)) (node (lf 1663131) (lf 846774597218435122) (lf 1663131) (lf 1663131)) (lf 141304224768237)) (node (node (lf 120958896832666) (lf 1080958479173025822) (lf 120958896832666) (lf 120958896832666)) (node (lf 1663171) (lf 8265069192104676802624) (lf 1663171) (lf 1663171)) (node (lf 6778560549) (lf 140751448457266) (lf 6778560549) (lf 6778560549)) (lf 3227941)) (node (node (lf 1400875) (lf 837769590141796392) (lf 1400875) (lf 1400875)) (node (lf 5167996939) (lf 950367284923760682) (lf 5167996939) (lf 5167996939)) (lf 139104396091627) (lf 3375457))) (node (node (node (lf 2617368583) (lf 107214867365946) (lf 2617368583) (lf 2617368583)) (node (lf 105015777091763) (lf 1135039059036438640) (lf 105015777091763) (lf 105015777091763)) (node (lf 679959) (lf 1153019370671587342) (lf 679959) (lf 679959)) (lf 8121147495)) (node (node (lf 1243039678052057092) (lf 918844288233209928) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 12953559213) (lf 9298077847537477845046) (lf 12953559213) (lf 12953559213)) (node (lf 1810645) (lf 114361827065916) (lf 1810645) (lf 1810645)) (lf 140753999085758)) (node (node (lf 12953329823) (lf 9150404802561591132190) (lf 12953329823) (lf 12953329823)) (node (lf 8412670172896167502018) (lf 9150512912042392404040) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6912794663) (lf 140751448604740) (lf 6912794663) (lf 6912794663)) (lf 3195187)) (node (node (lf 130304812884133) (lf 954868679756480552) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912724082829) (lf 936826796945555464) (lf 114912724082829) (lf 114912724082829)) (lf 9298240007368016167084) (lf 3342701))) (node (node (node (lf 2885787659) (lf 136352529055790) (lf 2885787659) (lf 2885787659)) (node (lf 1405189058262908968) (lf 1135009369000722478) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 6510288981) (lf 846767993437601812) (lf 6510288981) (lf 6510288981)) (lf 113643491687329514818043960)) (node (node (lf 10805764233) (lf 1117005970372755534) (lf 10805764233) (lf 10805764233)) (node (lf 34638307647519) (lf 9298023806540972556346) (lf 34638307647519) (lf 34638307647519)) (node (lf 1153045214430625952) (lf 134154378543220) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 141304224555201)) (node (node (lf 1315073083908046852) (lf 9150485867354883948574) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 57729259987013) (lf 9298276019115222040654) (lf 57729259987013) (lf 57729259987013)) (lf 108807751456828358694338600) (lf 3440961)) (node (node (lf 7449468943) (lf 1117024657037197352) (lf 7449468943) (lf 7449468943)) (node (lf 1695823) (lf 6125057697579801018376) (lf 1695823) (lf 1695823)) (lf 1080995317913796814) (lf 3506553)))) (node (node (node (node (lf 1204357) (lf 900809546275553310) (lf 1204357) (lf 1204357)) (node (lf 12550856883) (lf 900822191598796858) (lf 12550856883) (lf 12550856883)) (node (lf 132505178579145) (lf 1098992667415445512) (lf 132505178579145) (lf 132505178579145)) (lf 1990771)) (node (node (lf 918828891447050372) (lf 864793393975787578) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 94905178124558541550665754) (lf 1135023662652096558) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1007691) (lf 1071947981517602854) (lf 1007691) (lf 1007691)) (lf 2056435)) (node (node (lf 1532059) (lf 918821190502776862) (lf 1532059) (lf 1532059)) (node (lf 141300197728441) (lf 7822320312737077985344) (lf 141300197728441) (lf 141300197728441)) (node (lf 1990851) (lf 1153019372550635562) (lf 1990851) (lf 1990851)) (lf 3277077)) (node (node (lf 57727112241189) (lf 138550008840232) (lf 57727112241189) (lf 57727112241189)) (node (lf 119311039013001) (lf 116011228725310) (lf 119311039013001) (lf 119311039013001)) (lf 16846266603) (lf 3539279))) (node (node (node (lf 2483200005) (lf 107214866432040) (lf 2483200005) (lf 2483200005)) (node (lf 103366442500260) (lf 1135017068803883080) (lf 103366442500260) (lf 103366442500260)) (node (lf 64327135043605) (lf 801728704132038670) (lf 64327135043605) (lf 64327135043605)) (lf 16443662549)) (node (node (lf 927828394254614662) (lf 918841539252813888) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 173731159212093) (lf 7822284278442500816950) (lf 173731159212093) (lf 173731159212093)) (node (lf 6510321749) (lf 1071954578587369522) (lf 6510321749) (lf 6510321749)) (lf 9445872513899808129212)) (node (node (lf 1302559) (lf 837756396002197534) (lf 1302559) (lf 1302559)) (node (lf 46734143692805) (lf 8265096213702441074752) (lf 46734143692805) (lf 46734143692805)) (node (lf 15638241445) (lf 936856486981173304) (lf 15638241445) (lf 15638241445)) (lf 3162407)) (node (node (lf 102815948431499) (lf 1008906378532012072) (lf 102815948431499) (lf 102815948431499)) (node (lf 13758980235) (lf 1071972721200316458) (lf 13758980235) (lf 13758980235)) (lf 130307900154029) (lf 3490145))) (node (node (node (lf 11208302727) (lf 123158389948512) (lf 11208302727) (lf 11208302727)) (node (lf 135802102669479) (lf 918834384642424878) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038938879508502) (lf 8781496933888400261134) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 16712130791)) (node (node (lf 2080563207) (lf 1117002671837872200) (lf 2080563207) (lf 2080563207)) (node (lf 2072765) (lf 8855392018564662329398) (lf 2072765) (lf 2072765)) (node (lf 794719) (lf 140750106132540) (lf 794719) (lf 794719)) (lf 17249050849)) (node (node (lf 1843361) (lf 9150422816960100646942) (lf 1843361) (lf 1843361)) (node (lf 8412670172895966150788) (lf 9150539933640156676168) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638257831) (lf 1071986467645800556) (lf 15638257831) (lf 15638257831)) (lf 3506487)) (node (node (lf 1062944631225090188) (lf 1135012667535654952) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912724033677) (lf 747685508200841224) (lf 114912724033677) (lf 114912724033677)) (lf 9298240007367613317292) (lf 3457393))) (node (node (node (lf 10403029131) (lf 837769597188259894) (lf 10403029131) (lf 10403029131)) (node (lf 12953526455) (lf 954868679756480558) (lf 12953526455) (lf 12953526455)) (node (lf 8120967257) (lf 765702107344224292) (lf 8120967257) (lf 8120967257)) (lf 136905775554745)) (node (node (lf 14563942537) (lf 1117009266760155220) (lf 14563942537) (lf 14563942537)) (node (lf 12953575607) (lf 9150485882748046737466) (lf 12953575607) (lf 12953575607)) (node (lf 876647) (lf 1099005863165591656) (lf 876647) (lf 876647)) (lf 3162371)) (node (node (lf 11611185285) (lf 8855392005370522796062) (lf 11611185285) (lf 11611185285)) (node (lf 12101532526851584983048) (lf 9298276022413756923988) (lf 12101532526851584983048) (lf 12101532526851584983048)) (lf 136905372803301) (lf 3195205)) (node (node (lf 4362461225) (lf 105564659515438) (lf 4362461225) (lf 4362461225)) (node (lf 12322920488879339913230) (lf 6936723444023752441864) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 7584211049) (lf 3375485)))) (node (node (node (node (lf 1204359) (lf 954870333990141982) (lf 1204359) (lf 1204359)) (node (lf 16308986035) (lf 1080966176693944378) (lf 16308986035) (lf 16308986035)) (node (lf 1008921229322191048) (lf 1152999579327774732) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 16846315699)) (node (node (lf 5301723143) (lf 918836589504331834) (lf 5301723143) (lf 5301723143)) (node (lf 105015911211163) (lf 7084387493895012302902) (lf 105015911211163) (lf 105015911211163)) (node (lf 1810643) (lf 828755800662409258) (lf 1810643) (lf 1810643)) (lf 16846250171)) (node (node (lf 12550627475) (lf 1116979577059868702) (lf 12550627475) (lf 12550627475)) (node (lf 1153027620231151776) (lf 9298059838636526469184) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7852597349) (lf 1153025969620500522) (lf 7852597349) (lf 7852597349)) (lf 3359007)) (node (node (lf 57727112241161) (lf 109955994992680) (lf 57727112241161) (lf 57727112241161)) (node (lf 7969930299079227113608) (lf 950362886474530852) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 15772246187) (lf 3490133))) (node (node (node (lf 11074084997) (lf 113262784528424) (lf 11074084997) (lf 11074084997)) (node (lf 1499191) (lf 1135019267827138636) (lf 1499191) (lf 1499191)) (node (lf 990910679573217476) (lf 114359947870222) (lf 990910679573217476) (lf 990910679573217476)) (lf 16712114405)) (node (node (lf 106505) (lf 1008911880586788928) (lf 106505) (lf 106505)) (node (lf 12685107373) (lf 9298023804341949300790) (lf 12685107373) (lf 12685107373)) (node (lf 8389369941) (lf 882806692772347960) (lf 8389369941) (lf 8389369941)) (lf 17249034479)) (node (node (lf 10551960982613777367054) (lf 1116979577059917854) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 97926681115943859833552900) (lf 8855446067257749012544) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443547845) (lf 1044949475376562236) (lf 16443547845) (lf 16443547845)) (lf 3162411)) (node (node (lf 1053936882281627786) (lf 918836583665713192) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1679437) (lf 950367286131720252) (lf 1679437) (lf 1679437)) (lf 139104396091597) (lf 3342691))) (node (node (node (lf 11208417415) (lf 105564055535662) (lf 11208417415) (lf 11208417415)) (node (lf 9076626847213796245654) (lf 1116992771199516718) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777815) (lf 1044949472289554446) (lf 1777815) (lf 1777815)) (lf 2023655)) (node (node (lf 1302679) (lf 954875284275494988) (lf 1302679) (lf 1302679)) (node (lf 35738356244527) (lf 9298239977124063477814) (lf 35738356244527) (lf 35738356244527)) (node (lf 1585320401457348696) (lf 1062953976402378814) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 17249018049)) (node (node (lf 319523) (lf 7822284265248361283614) (lf 319523) (lf 319523)) (node (lf 13893181639) (lf 8855392030659290234956) (lf 13893181639) (lf 13893181639)) (node (lf 9076870068535266164902) (lf 1153055660595642472) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3309881)) (node (node (lf 3154468903) (lf 1117004865827602472) (lf 3154468903) (lf 3154468903)) (node (lf 130305886822541) (lf 846764700003172360) (lf 130305886822541) (lf 130305886822541)) (lf 110620845065368920025317422) (lf 3277173))) (node (node (node (lf 11476787339) (lf 864791194952532022) (lf 11476787339) (lf 11476787339)) (node (lf 16711688377) (lf 1135012667535654958) (lf 16711688377) (lf 16711688377)) (node (lf 16711885013) (lf 114360216453156) (lf 16711885013) (lf 16711885013)) (lf 141303956185305)) (node (node (lf 118757994446984) (lf 1080987068958376032) (lf 118757994446984) (lf 118757994446984)) (node (lf 12819325087) (lf 8855355991966666555450) (lf 12819325087) (lf 12819325087)) (node (lf 1892581) (lf 6936804524210208047140) (lf 1892581) (lf 1892581)) (lf 3285391)) (node (node (lf 30239724216359) (lf 9298239963929923944478) (lf 30239724216359) (lf 30239724216359)) (node (lf 128106595147973) (lf 114358336774152) (lf 128106595147973) (lf 128106595147973)) (lf 9150666052579048063176) (lf 3342661)) (node (node (lf 7583834159) (lf 123156845821998) (lf 7583834159) (lf 7583834159)) (node (lf 1071971074416656582) (lf 936846588155150344) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 141303419363565) (lf 3539325))))) (node (node (node (node (node (lf 155653) (lf 107213927727134) (lf 155653) (lf 155653)) (node (lf 925761) (lf 864791195556511798) (lf 925761) (lf 925761)) (node (lf 114912858317001) (lf 8560136001704948105224) (lf 114912858317001) (lf 114912858317001)) (lf 141303419347177)) (node (node (lf 11610988683) (lf 954870335600754742) (lf 11610988683) (lf 11610988683)) (node (lf 34638710399019) (lf 1135017065582231598) (lf 34638710399019) (lf 34638710399019)) (node (lf 16711885001) (lf 828753601639153702) (lf 16711885001) (lf 16711885001)) (lf 9445854497302006923448)) (node (node (lf 1269787) (lf 1135039055815114819) (lf 1269787) (lf 1269787)) (node (lf 4362592313) (lf 8265096210403906191418) (lf 4362592313) (lf 4362592313)) (node (lf 1925351) (lf 6936804525309719674918) (lf 1925351) (lf 1925351)) (lf 3178765)) (node (node (lf 100066766635142) (lf 109962706092072) (lf 100066766635142) (lf 100066766635142)) (node (lf 119311039013061) (lf 950352989393338382) (lf 119311039013061) (lf 119311039013061)) (lf 1117024664621449416) (lf 3342667))) (node (node (node (lf 1597587) (lf 1135014319085289502) (lf 1597587) (lf 1597587)) (node (lf 12685041829) (lf 927847087897952320) (lf 12685041829) (lf 12685041829)) (node (lf 696403) (lf 1044923083876270092) (lf 696403) (lf 696403)) (lf 13724936103172250681444)) (node (node (lf 43433863667727) (lf 1008913531397734458) (lf 43433863667727) (lf 43433863667727)) (node (lf 9224227824150619963546) (lf 8264979114614571089974) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2056403) (lf 1071950180540858410) (lf 2056403) (lf 2056403)) (lf 14020088513050675216444)) (node (node (lf 14832607393) (lf 864785697058848798) (lf 14832607393) (lf 14832607393)) (node (lf 614467) (lf 9150503900445091135552) (lf 614467) (lf 614467)) (node (lf 7315693605) (lf 936852088531943474) (lf 7315693605) (lf 7315693605)) (lf 3522847)) (node (node (lf 7046897705) (lf 131948911902760) (lf 7046897705) (lf 7046897705)) (node (lf 1663051) (lf 950360687853895722) (lf 1663051) (lf 1663051)) (lf 13429734148749317144652) (lf 3359067))) (node (node (node (lf 882795696314450053) (lf 138551552344104) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 93696104730989123407855638) (lf 1080987067414872160) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 974937) (lf 7010510423617259749390) (lf 974937) (lf 974937)) (lf 9298276040563618513108)) (node (node (lf 151734014066692) (lf 1116999922857476160) (lf 151734014066692) (lf 151734014066692)) (node (lf 12953559213) (lf 7822338321638029361206) (lf 12953559213) (lf 12953559213)) (node (lf 1843421) (lf 140749837697080) (lf 1843421) (lf 1843421)) (lf 140754267586798)) (node (node (lf 855771900802187406) (lf 7527091324072197799966) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 117111478853765) (lf 9298276011418640646208) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047274567) (lf 1071971073275052094) (lf 7047274567) (lf 7047274567)) (lf 3211569)) (node (node (lf 130303739125925) (lf 900825483422728232) (lf 130303739125925) (lf 130303739125925)) (node (lf 12249124496039062568972) (lf 936825697433911304) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 130307497500845) (lf 3195245))) (node (node (node (lf 13490004103) (lf 116561319460910) (lf 13490004103) (lf 13490004103)) (node (lf 66524279136297) (lf 1008908577555300398) (lf 66524279136297) (lf 66524279136297)) (node (lf 1630359) (lf 103364830920724) (lf 1630359) (lf 1630359)) (lf 13872496543863466164312)) (node (node (lf 10671546503) (lf 954876383787122766) (lf 10671546503) (lf 10671546503)) (node (lf 34638576148527) (lf 8265006138411358617658) (lf 34638576148527) (lf 34638576148527)) (node (lf 141302345375905) (lf 127557308776552) (lf 141302345375905) (lf 141302345375905)) (lf 141304224751841)) (node (node (lf 1400995) (lf 7822320294045380313118) (lf 1400995) (lf 1400995)) (node (lf 15503777927) (lf 9150539936938691559502) (lf 15503777927) (lf 15503777927)) (lf 66527500509225) (lf 3350935)) (node (node (lf 7449468967) (lf 1080987063388209192) (lf 7449468967) (lf 7449468967)) (node (lf 8707854109071898132620) (lf 1071944681372106760) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16175194319) (lf 3424633)))) (node (node (node (node (lf 77978150488493595035746308) (lf 878304192522305566) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11289920815357227327522) (lf 1116992774689718326) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 132505178595529) (lf 1044949471886901256) (lf 132505178595529) (lf 132505178595529)) (lf 1153054011731837160)) (node (node (lf 13758472325) (lf 1116999922186387510) (lf 13758472325) (lf 13758472325)) (node (lf 33539064422427) (lf 1117005965339246638) (lf 33539064422427) (lf 33539064422427)) (node (lf 1007709) (lf 114360350670886) (lf 1007709) (lf 1007709)) (lf 16980599027)) (node (node (lf 1302683) (lf 86864505929758) (lf 1302683) (lf 1302683)) (node (lf 106115691421857) (lf 8855446063959214129210) (lf 106115691421857) (lf 106115691421857)) (node (lf 1990891) (lf 8560136018197622521894) (lf 1990891) (lf 1990891)) (lf 3178773)) (node (node (lf 1035927981061849222) (lf 123156845821992) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 119310502109321) (lf 116009886548010) (lf 119310502109321) (lf 119310502109321)) (lf 7315742763) (lf 3359055))) (node (node (node (lf 1409392645) (lf 13086605352) (lf 1409392645) (lf 1409392645)) (node (lf 16443220153) (lf 1116998272247857216) (lf 16443220153) (lf 16443220153)) (node (lf 1728659) (lf 1153049057351761932) (lf 1728659) (lf 1728659)) (lf 139104933028083)) (node (node (lf 113259295359110) (lf 900825489529700416) (lf 113259295359110) (lf 113259295359110)) (node (lf 173727132655674) (lf 7379562420672666271798) (lf 173727132655674) (lf 173727132655674)) (node (lf 2056347) (lf 855781796473192498) (lf 2056347) (lf 2056347)) (lf 141304224719085)) (node (node (lf 990895282853200012) (lf 1116987276192055326) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 1613893) (lf 8855365002464456196160) (lf 1613893) (lf 1613893)) (node (lf 15906709733) (lf 7010609525898806263864) (lf 15906709733) (lf 15906709733)) (lf 3260709)) (node (node (lf 10994520702000933650442) (lf 864791188308672552) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 99740291179273090748661770) (lf 116012436766762) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 132507057873101) (lf 3408225))) (node (node (node (lf 4764852231) (lf 105564660326464) (lf 4764852231) (lf 4764852231)) (node (lf 101717107957927) (lf 837769590141796398) (lf 101717107957927) (lf 101717107957927)) (node (lf 974919) (lf 7010591488410552565774) (lf 974919) (lf 974919)) (lf 8121147447)) (node (node (lf 151738241949700) (lf 954873085252239432) (lf 151738241949700) (lf 151738241949700)) (node (lf 139101174472877) (lf 7822347328837284118582) (lf 139101174472877) (lf 139101174472877)) (node (lf 16980353229) (lf 1044938478381236284) (lf 16980353229) (lf 16980353229)) (lf 137455464202430)) (node (node (lf 15100813471) (lf 9297978755151535980574) (lf 15100813471) (lf 15100813471)) (node (lf 7822338331541218279556) (lf 9298086864632337252424) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040927463) (lf 1153049061109858372) (lf 16040927463) (lf 16040927463)) (lf 3227955)) (node (node (lf 130303739076749) (lf 1008911876090232872) (lf 130303739076749) (lf 130303739076749)) (node (lf 112713566560397) (lf 1152999579059339272) (lf 112713566560397) (lf 112713566560397)) (lf 8855504637150434525356) (lf 3162479))) (node (node (node (lf 2885804043) (lf 138549404860462) (lf 2885804043) (lf 2885804043)) (node (lf 12953526455) (lf 900825483422728238) (lf 12953526455) (lf 12953526455)) (node (lf 5973385289) (lf 114361826246676) (lf 5973385289) (lf 5973385289)) (lf 13872496543862660726840)) (node (node (lf 12416458903) (lf 1135020368882270286) (lf 12416458903) (lf 12416458903)) (node (lf 106115691405495) (lf 7822320309438543102010) (lf 106115691405495) (lf 106115691405495)) (node (lf 843877) (lf 17181573280) (lf 843877) (lf 843877)) (lf 141303956250849)) (node (node (lf 1315106069458231330) (lf 9298059819944828796958) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 57729259970569) (lf 8855446078252865290324) (lf 57729259970569) (lf 57729259970569)) (lf 136905372803303) (lf 3506497)) (node (node (lf 25841409253391) (lf 1135039055815114792) (lf 25841409253391) (lf 25841409253391)) (node (lf 12322920488879339946054) (lf 6789140484234552836104) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 1974385) (lf 3539321)))) (node (node (node (node (lf 1335429) (lf 900827138461597726) (lf 1335429) (lf 1335429)) (node (lf 12282388627) (lf 927843789363068986) (lf 12282388627) (lf 12282388627)) (node (lf 132506252353741) (lf 140751448113160) (lf 132506252353741) (lf 132506252353741)) (lf 7852679219)) (node (node (lf 1171471) (lf 878307492936286266) (lf 1171471) (lf 1171471)) (node (lf 94905178124558541550600218) (lf 1080987063388209198) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 614427) (lf 1098969579281874982) (lf 614427) (lf 614427)) (lf 2056427)) (node (node (lf 10671579283) (lf 954849988058611742) (lf 10671579283) (lf 10671579283)) (node (lf 869299194305118368) (lf 8265042170506912530496) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1990819) (lf 936852087995072554) (lf 1990819) (lf 1990819)) (lf 3293461)) (node (node (lf 3825541159) (lf 100059182383144) (lf 3825541159) (lf 3825541159)) (node (lf 128107132035209) (lf 13959954515) (lf 128107132035209) (lf 128107132035209)) (lf 15906726091) (lf 3375445))) (node (node (node (lf 4630683653) (lf 105564055535656) (lf 4630683653) (lf 4630683653)) (node (lf 134153036562610) (lf 954875282731991116) (lf 134153036562610) (lf 134153036562610)) (node (lf 102762974726248130400632900) (lf 828750301896310798) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 139104933028069)) (node (node (lf 1006739465) (lf 927848738507571264) (lf 1006739465) (lf 1006739465)) (node (lf 12953559227) (lf 8265006136212335362102) (lf 12953559227) (lf 12953559227)) (node (lf 6510321741) (lf 140749435043890) (lf 6510321741) (lf 6510321741)) (lf 9335178535360133824700)) (node (node (lf 10551960965571011592206) (lf 864777994169073694) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 46734412128261) (lf 8855392024062220468288) (lf 46734412128261) (lf 46734412128261)) (node (lf 16443613413) (lf 1153025970828460092) (lf 16443613413) (lf 16443613413)) (lf 3211559)) (node (node (lf 129205167038635) (lf 1080963973643681832) (lf 129205167038635) (lf 129205167038635)) (node (lf 15772278987) (lf 1098994318964588586) (lf 15772278987) (lf 15772278987)) (lf 139104396091621) (lf 3514795))) (node (node (node (lf 13355786375) (lf 136352529481848) (lf 13355786375) (lf 13355786375)) (node (lf 105015642841255) (lf 927841584031383598) (lf 105015642841255) (lf 105015642841255)) (node (lf 1777875) (lf 1153024868229808142) (lf 1777875) (lf 1777875)) (lf 16712130743)) (node (node (lf 3691241495) (lf 1135017070347386952) (lf 3691241495) (lf 3691241495)) (node (lf 16980091053) (lf 9298113876334496874550) (lf 16980091053) (lf 16980091053)) (node (lf 778319) (lf 882809991307231294) (lf 778319) (lf 778319)) (lf 17249050817)) (node (node (lf 15101075617) (lf 9297996769550045495326) (lf 15101075617) (lf 15101075617)) (node (lf 1630279) (lf 9298239987019668127816) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 9003074085033454960744) (lf 16040911015) (lf 16040911015)) (lf 3178809)) (node (node (lf 1062952877763674252) (lf 1008916274136809512) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 130306960662733) (lf 765699906710355976) (lf 130306960662733) (lf 130306960662733)) (lf 1957999) (lf 3482023))) (node (node (node (lf 11476770955) (lf 837769590745808950) (lf 11476770955) (lf 11476770955)) (node (lf 136902151184567) (lf 1008911876090232878) (lf 136902151184567) (lf 136902151184567)) (node (lf 8120901705) (lf 828752502127525924) (lf 8120901705) (lf 8120901705)) (lf 141303956300009)) (node (node (lf 14564139169) (lf 1117009268907638868) (lf 14564139169) (lf 14564139169)) (node (lf 12953575583) (lf 9298059835337991585850) (lf 12953575583) (lf 12953575583)) (node (lf 942183) (lf 1071986464424575084) (lf 942183) (lf 942183)) (lf 3187075)) (node (node (lf 15369347237) (lf 9298113863140357341214) (lf 15369347237) (lf 15369347237)) (node (lf 12101532535098123534344) (lf 9298240000213807661152) (lf 12101532535098123534344) (lf 12101532535098123534344)) (lf 132506789388489) (lf 3227973)) (node (node (lf 385065) (lf 112161729380398) (lf 385065) (lf 385065)) (node (lf 114912858300559) (lf 936839991085285384) (lf 114912858300559) (lf 114912858300559)) (lf 7584194665) (lf 3391869)))) (node (node (node (node (lf 1597575) (lf 1008913529518686238) (lf 1597575) (lf 1597575)) (node (lf 8929061901273685835922) (lf 1116994973712973882) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1080978823360118984) (lf 747685508469276684) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 9224480056519836713138)) (node (node (lf 3154370575) (lf 918841538850160698) (lf 3154370575) (lf 3154370575)) (node (lf 138001528610987) (lf 7379535399074901999670) (lf 138001528610987) (lf 138001528610987)) (node (lf 1810635) (lf 846770199171924010) (lf 1810635) (lf 1810635)) (lf 2072701)) (node (node (lf 12550627467) (lf 1134993975837786142) (lf 12550627467) (lf 12550627467)) (node (lf 1153027620096901280) (lf 7600977398250670227520) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 7047258181) (lf 936856486041649194) (lf 7047258181) (lf 7047258181)) (lf 3408159)) (node (node (lf 3825541157) (lf 112155286683688) (lf 3825541157) (lf 3825541157)) (node (lf 8560226109437932765320) (lf 1044951123033391140) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 9224444023324234301610) (lf 3359063))) (node (node (node (lf 13221568645) (lf 123158389325864) (lf 13221568645) (lf 13221568645)) (node (lf 34638441930803) (lf 954876382243618894) (lf 34638441930803) (lf 34638441930803)) (node (lf 1098999269854716114) (lf 1071944681774759950) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 16712114389)) (node (node (lf 149534520999944) (lf 1008913531800387648) (lf 149534520999944) (lf 149534520999944)) (node (lf 1548475) (lf 7822320307239519846454) (lf 1548475) (lf 1548475)) (node (lf 8389369933) (lf 114361558630456) (lf 8389369933) (lf 8389369933)) (lf 17249001711)) (node (node (lf 86441664369572064459407374) (lf 1134993975837835294) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 117111747322053) (lf 9150593972437638709312) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443547813) (lf 1071971073140834364) (lf 16443547813) (lf 16443547813)) (lf 3244331)) (node (node (lf 8633913990596238000266) (lf 954865381221548072) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 59928551710789) (lf 116012436914236) (lf 59928551710789) (lf 59928551710789)) (lf 139104396091565) (lf 3178857))) (node (node (node (lf 13356032135) (lf 107215269134382) (lf 13356032135) (lf 13356032135)) (node (lf 9076653869361651826838) (lf 1135007169977434158) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728711) (lf 1062963870799069198) (lf 1728711) (lf 1728711)) (lf 2023607)) (node (node (lf 1237127) (lf 1008918479804039244) (lf 1237127) (lf 1237127)) (node (lf 35738356244511) (lf 7379562422871689527354) (lf 35738356244511) (lf 35738356244511)) (node (lf 1585320401457348696) (lf 1071961175657136190) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 17248952545)) (node (node (lf 352291) (lf 8265006123018195828766) (lf 352291) (lf 352291)) (node (lf 15503794375) (lf 9150539935839179931724) (lf 15503794375) (lf 15503794375)) (node (lf 1908841) (lf 1153052362329145452) (lf 1908841) (lf 1908841)) (lf 3359035)) (node (node (lf 3154468879) (lf 1008922871206674472) (lf 3154468879) (lf 3154468879)) (node (lf 130306960629901) (lf 855771899257929736) (lf 130306960629901) (lf 130306960629901)) (lf 16175194347) (lf 3309941))) (node (node (node (lf 13624500363) (lf 864791188510081078) (lf 13624500363) (lf 13624500363)) (node (lf 2039993) (lf 927851479636181038) (lf 2039993) (lf 2039993)) (node (lf 1777877) (lf 1044925284241702948) (lf 1777877) (lf 1777877)) (lf 141303956185273)) (node (node (lf 118759605141654) (lf 1117015865977405536) (lf 118759605141654) (lf 118759605141654)) (node (lf 12819292319) (lf 9298077849736501100602) (lf 12819292319) (lf 12819292319)) (node (lf 1925349) (lf 8560118002699601379364) (lf 1925349) (lf 1925349)) (lf 3293443)) (node (node (lf 88858040197222780681601030) (lf 11543101480) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 110514274869385) (lf 116012436488200) (lf 110514274869385) (lf 110514274869385)) (lf 1117024664621465828) (lf 3211591)) (node (node (lf 925743) (lf 131952938975278) (lf 925743) (lf 925743)) (node (lf 936862535504150670) (lf 6936804508817045258248) (lf 936862535504150670) (lf 936862535504150670)) (lf 132507192107217) (lf 3383707))))) (node (node (node (node (node (lf 90119) (lf 107212987285534) (lf 90119) (lf 90119)) (node (lf 1369155863667130408) (lf 954863188104085558) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 123709085573325) (lf 1153024867827154952) (lf 123709085573325) (lf 123709085573325)) (lf 132507057856721)) (node (node (lf 13758472331) (lf 1008913531129298998) (lf 13758472331) (lf 13758472331)) (node (lf 33539064487979) (lf 954875276826345518) (lf 33539064487979) (lf 33539064487979)) (node (lf 1777865) (lf 846768000148668454) (lf 1777865) (lf 1777865)) (lf 2056315)) (node (node (lf 2080595987) (lf 1135039060579942512) (lf 2080595987) (lf 2080595987)) (node (lf 4362575929) (lf 8855392020763685584954) (lf 4362575929) (lf 4362575929)) (node (lf 1990887) (lf 7010609516003201613862) (lf 1990887) (lf 1990887)) (lf 3260685)) (node (node (lf 126456052375714) (lf 112161729380392) (lf 126456052375714) (lf 126456052375714)) (node (lf 128107132035269) (lf 116012436537358) (lf 128107132035269) (lf 128107132035269)) (lf 1925227) (lf 3375437))) (node (node (node (lf 7158066364012550996100) (lf 11544059944) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16443220147) (lf 954868685662224448) (lf 16443220147) (lf 16443220147)) (node (lf 1745107) (lf 1153019370537369612) (lf 1745107) (lf 1745107)) (lf 13724918087124272316500)) (node (node (lf 113810124955787) (lf 1080971125435793466) (lf 113810124955787) (lf 113810124955787)) (node (lf 9224218816401005428890) (lf 8855274924974350483510) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1728667) (lf 140748898172970) (lf 1728667) (lf 1728667)) (lf 14020088513050138345532)) (node (node (lf 103364831690892) (lf 954857689606422558) (lf 103364831690892) (lf 103364831690892)) (node (lf 1614019) (lf 9298077853035035983936) (lf 1614019) (lf 1614019)) (node (lf 7852564549) (lf 1153024870645727282) (lf 7852564549) (lf 7852564549)) (lf 3178789)) (node (node (lf 7046766601) (lf 136347495284776) (lf 7046766601) (lf 7046766601)) (node (lf 5302231115) (lf 950362886877184042) (lf 5302231115) (lf 5302231115)) (lf 13429788191944845590604) (lf 3391835))) (node (node (node (lf 1105927) (lf 11544059950) (lf 1105927) (lf 1105927)) (node (lf 93696104703966975552176150) (lf 1117015864433901664) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 729111) (lf 1153012773601722382) (lf 729111) (lf 729111)) (lf 2023543)) (node (node (lf 151738241949714) (lf 1135012670153392192) (lf 151738241949714) (lf 151738241949714)) (node (lf 1581245) (lf 8265060179407863906358) (lf 1581245) (lf 1581245)) (node (lf 14832804045) (lf 855787294031331388) (lf 14832804045) (lf 14832804045)) (lf 140754267586750)) (node (node (lf 855771350710796430) (lf 7822239229252087496734) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 125908377247941) (lf 9150503904843137646664) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047274535) (lf 1153049060707205182) (lf 7047274535) (lf 7047274535)) (lf 3244337)) (node (node (lf 130303739125901) (lf 918839882200645672) (lf 130303739125901) (lf 130303739125901)) (node (lf 12249124504285601153036) (lf 1152998479547695112) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 139104127393965) (lf 3244397))) (node (node (node (lf 13490004101) (lf 123158389325870) (lf 13490004101) (lf 13490004101)) (node (lf 66524816023593) (lf 1080966172666970158) (lf 66524816023593) (lf 66524816023593)) (node (lf 2023575) (lf 104464342564884) (lf 2023575) (lf 2023575)) (lf 13872496543863466164280)) (node (node (lf 12282224791) (lf 1008919579315667022) (lf 12282224791) (lf 12282224791)) (node (lf 34638576148511) (lf 8855301948771138011194) (lf 34638576148511) (lf 34638576148511)) (node (lf 1013430876934635680) (lf 129756332032108) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 141304224751809)) (node (node (lf 1466531) (lf 8265042151815214858270) (lf 1466531) (lf 1466531)) (node (lf 8486430125394151096454) (lf 9298113889528636407886) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 108807751488355205487820840) (lf 3375425)) (node (node (lf 4228243471) (lf 1117015860944044072) (lf 4228243471) (lf 4228243471)) (node (lf 8707854107422429315212) (lf 1098966279136378888) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16040943823) (lf 3449251)))) (node (node (node (node (lf 1106053) (lf 864780749256523806) (lf 1106053) (lf 1106053)) (node (lf 11289920813158002606098) (lf 1135007173199233078) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 132506252353743) (lf 1062963870396416008) (lf 132506252353743) (lf 132506252353743)) (lf 1085498367919587536)) (node (node (lf 112711552835717) (lf 1135007172595253302) (lf 112711552835717) (lf 112711552835717)) (node (lf 67624059232299) (lf 1135020364117164078) (lf 67624059232299) (lf 67624059232299)) (node (lf 761883) (lf 1044926383753330726) (lf 761883) (lf 761883)) (lf 16980599019)) (node (node (lf 1269907) (lf 837756396002148382) (lf 1269907) (lf 1269907)) (node (lf 141300197744829) (lf 9298239979323086733370) (lf 141300197744829) (lf 141300197744829)) (node (lf 1925315) (lf 9002857875967457067046) (lf 1925315) (lf 1925315)) (lf 3195157)) (node (node (lf 2751782949) (lf 131952938975272) (lf 2751782949) (lf 2751782949)) (node (lf 128106595131529) (lf 116010826072120) (lf 128106595131529) (lf 128106595131529)) (lf 7449960491) (lf 3408207))) (node (node (node (lf 2483134469) (lf 107214597963816) (lf 2483134469) (lf 2483134469)) (node (lf 16443187365) (lf 1135012670757371968) (lf 16443187365) (lf 16443187365)) (node (lf 1744981) (lf 747685508603494414) (lf 1744981) (lf 1744981)) (lf 16712114419)) (node (node (lf 113260302033034) (lf 900827140743299136) (lf 113260302033034) (lf 113260302033034)) (node (lf 1423205656265465914) (lf 7527136373262611120182) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1126020867216195738) (lf 114361155977266) (lf 1126020867216195738) (lf 1126020867216195738)) (lf 9445872513900345131228)) (node (node (lf 120958896783500) (lf 1135001674701570078) (lf 120958896783500) (lf 120958896783500)) (node (lf 46734412161093) (lf 9150512907644345892928) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443580645) (lf 936852088934596664) (lf 16443580645) (lf 16443580645)) (lf 3309861)) (node (node (lf 10994736881380318601250) (lf 918834384642424872) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 13893214411) (lf 1044951123436044330) (lf 13893214411) (lf 13893214411)) (lf 132507057873069) (lf 3440993))) (node (node (node (lf 4765048839) (lf 107215270019136) (lf 4765048839) (lf 4765048839)) (node (lf 105015777091751) (lf 864791188308672558) (lf 105015777091751) (lf 105015777091751)) (node (lf 581655) (lf 936849887092736014) (lf 581655) (lf 581655)) (lf 16712130803)) (node (node (lf 1237015) (lf 1008916280780783688) (lf 1237015) (lf 1237015)) (node (lf 16980123837) (lf 9150512902146787754038) (lf 16980123837) (lf 16980123837)) (node (lf 1810637) (lf 1071960076145508412) (lf 1810637) (lf 1810637)) (lf 17249050873)) (node (node (lf 12953329823) (lf 7084387480700872769566) (lf 12953329823) (lf 12953329823)) (node (lf 8412634141899923931268) (lf 8265096218100487585864) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577798375) (lf 1062977069367787624) (lf 16577798375) (lf 16577798375)) (lf 3309875)) (node (node (lf 846771849111306380) (lf 1080969471201902632) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130305886871693) (lf 114358336258056) (lf 130305886871693) (lf 130305886871693)) (lf 9298240007368015970476) (lf 3285391))) (node (node (node (lf 5033517067) (lf 138551552344110) (lf 5033517067) (lf 5033517067)) (node (lf 1515703) (lf 918839882200645678) (lf 1515703) (lf 1515703)) (node (lf 8120901717) (lf 140753058463764) (lf 8120901717) (lf 8120901717)) (lf 13872496542763149099064)) (node (node (lf 12416376969) (lf 1008922877850550356) (lf 12416376969) (lf 12416376969)) (node (lf 12953575611) (lf 8265042167208377647162) (lf 12953575611) (lf 12953575611)) (node (lf 876645) (lf 1062977066146562152) (lf 876645) (lf 876645)) (lf 141303956119745)) (node (node (lf 10773348921001831055364) (lf 7822338308443889827870) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12101532535098123534404) (lf 9150666041026793046100) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 132506789404873) (lf 3522881)) (node (node (lf 61026049810471) (lf 100067101294638) (lf 61026049810471) (lf 61026049810471)) (node (lf 12322848423038629232654) (lf 6936714436824497684488) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 62129856946281) (lf 3187075)))) (node (node (node (node (lf 1597573) (lf 918841536971112478) (lf 1597573) (lf 1597573)) (node (lf 16308953267) (lf 954865387127341114) (lf 16308953267) (lf 16308953267)) (node (lf 132506252353737) (lf 720654015100207116) (lf 132506252353737) (lf 132506252353737)) (lf 16846332147)) (node (node (lf 2080497675) (lf 900822190994817082) (lf 2080497675) (lf 2080497675)) (node (lf 105016045559987) (lf 1135030259721961518) (lf 105016045559987) (lf 105016045559987)) (node (lf 1007643) (lf 140748629737510) (lf 1007643) (lf 1007643)) (lf 2056379)) (node (node (lf 10671579275) (lf 1008893184392364062) (lf 10671579275) (lf 10671579275)) (node (lf 1153027620231151800) (lf 8855337980866691924032) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8929278100447367282850) (lf 8781496949281563050026) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3326229)) (node (node (lf 2751782921) (lf 102258474074152) (lf 2751782921) (lf 2751782921)) (node (lf 128107668906121) (lf 127557510103144) (lf 128107668906121) (lf 128107668906121)) (lf 15906726059) (lf 3391829))) (node (node (node (lf 4630814725) (lf 107215269134376) (lf 4630814725) (lf 4630814725)) (node (lf 134153036513444) (lf 1008918478260535372) (lf 134153036513444) (lf 134153036513444)) (node (lf 102762974726248130400632852) (lf 846764700405825550) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 139104933028053)) (node (node (lf 122893) (lf 954868685058244672) (lf 122893) (lf 122893)) (node (lf 106115557187757) (lf 8855301946572114755638) (lf 106115557187757) (lf 106115557187757)) (node (lf 8389402717) (lf 846777895753318456) (lf 8389402717) (lf 8389402717)) (lf 9445872510601273245884)) (node (node (lf 10551960982613777399830) (lf 918821190502826014) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 97926681079912863791333380) (lf 9150539929242110165056) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676933) (lf 936856487249608764) (lf 15906676933) (lf 15906676933)) (lf 3227943)) (node (node (lf 837764100167843978) (lf 1135007169977434152) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 13893197963) (lf 140751649718314) (lf 13893197963) (lf 13893197963)) (lf 132507057823949) (lf 3539297))) (node (node (node (lf 10134610055) (lf 138551552737404) (lf 10134610055) (lf 10134610055)) (node (lf 135801968418983) (lf 954863182198259758) (lf 135801968418983) (lf 135801968418983)) (node (lf 1777863) (lf 1153025967741452302) (lf 1777863) (lf 1777863)) (lf 2023667)) (node (node (lf 10256632915856606773254) (lf 927853686511222860) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1564735) (lf 8855446061760190873654) (lf 1564735) (lf 1564735)) (node (lf 778271) (lf 114361961283646) (lf 778271) (lf 778271)) (lf 17249018097)) (node (node (lf 15101075617) (lf 7527136360068471586846) (lf 15101075617) (lf 15101075617)) (node (lf 5302198343) (lf 9298276015816687157320) (lf 5302198343) (lf 5302198343)) (node (lf 16577781927) (lf 1153051262549065832) (lf 16577781927) (lf 16577781927)) (lf 3211577)) (node (node (lf 8707709974640019669132) (lf 1080973869248479272) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306155323533) (lf 801728703729385480) (lf 130306155323533) (lf 130306155323533)) (lf 62129856700463) (lf 3178869))) (node (node (node (lf 13624254603) (lf 878304194132918326) (lf 13624254603) (lf 13624254603)) (node (lf 16711622839) (lf 1080969471201902638) (lf 16711622839) (lf 16711622839)) (node (lf 15101272277) (lf 846766900637040676) (lf 15101272277) (lf 15101272277)) (lf 141303956283625)) (node (node (lf 14564139145) (lf 1135023667417153620) (lf 14564139145) (lf 14564139145)) (node (lf 105015911309471) (lf 7822338323837052616762) (lf 105015911309471) (lf 105015911309471)) (node (lf 942187) (lf 6936723459416915230756) (lf 942187) (lf 942187)) (lf 3252619)) (node (node (lf 1026915284114751620) (lf 8855446048566051340318) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12101532535098123517960) (lf 950349690455752712) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 136904835899593) (lf 3260741)) (node (node (lf 7583686697) (lf 113261241024558) (lf 7583686697) (lf 7583686697)) (node (lf 131405666967751) (lf 8560036922513145774088) (lf 131405666967751) (lf 131405666967751)) (lf 1657386792662171752) (lf 3416479)))) (node (node (node (node (lf 1204363) (lf 1080953531370700830) (lf 1204363) (lf 1204363)) (node (lf 12685090995) (lf 1135009372222488634) (lf 12685090995) (lf 12685090995)) (node (lf 1080987069898670284) (lf 765699906978791436) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 2007157)) (node (node (lf 5301854223) (lf 927843788759089210) (lf 5301854223) (lf 5301854223)) (node (lf 7010609527555859234970) (lf 7527109351664846848054) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 2056413) (lf 855777398426681386) (lf 2056413) (lf 2056413)) (lf 68727329366077)) (node (node (lf 10805797005) (lf 94568603566110) (lf 10805797005) (lf 10805797005)) (node (lf 1597507) (lf 7822338327135587500096) (lf 1597507) (lf 1597507)) (node (lf 7047258149) (lf 1071971071932874794) (lf 7047258149) (lf 7047258149)) (lf 3440927)) (node (node (lf 2751766537) (lf 113254932529192) (lf 2751766537) (lf 2751766537)) (node (lf 8560262138234951729288) (lf 950352991003951142) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 1941613) (lf 3408215))) (node (node (node (lf 11074117765) (lf 131954482479144) (lf 11074117765) (lf 11074117765)) (node (lf 31339772796967) (lf 1135020367338766414) (lf 31339772796967) (lf 31339772796967)) (node (lf 1098997070630109380) (lf 1098966279539032078) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 16980549861)) (node (node (lf 3422724115) (lf 1080969474624847936) (lf 3422724115) (lf 3422724115)) (node (lf 16980091067) (lf 8265042165009354391606) (lf 16980091067) (lf 16980091067)) (node (lf 15101305045) (lf 1044936279357980728) (lf 15101305045) (lf 15101305045)) (lf 17249001663)) (node (node (lf 105014166282383) (lf 6863008537417445982238) (lf 105014166282383) (lf 105014166282383)) (node (lf 125907840344261) (lf 9298167925027583557696) (lf 125907840344261) (lf 125907840344261)) (node (lf 15369543845) (lf 1098992670905106492) (lf 15369543845) (lf 15369543845)) (lf 3260715)) (node (node (lf 1053944578863022218) (lf 1008908577555300392) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 59928551661581) (lf 1098994320172548156) (lf 59928551661581) (lf 59928551661581)) (lf 132507057627309) (lf 3211625))) (node (node (node (lf 7305658333200028598407) (lf 109964249595950) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1515577) (lf 864793387331960878) (lf 1515577) (lf 1515577)) (node (lf 2023635) (lf 1071971070053826574) (lf 2023635) (lf 2023635)) (lf 16577781943)) (node (node (lf 1499287) (lf 1080976073842098252) (lf 1499287) (lf 1499287)) (node (lf 35738356211759) (lf 7527136375461634375738) (lf 35738356211759) (lf 35738356211759)) (node (lf 193520556818524) (lf 1098982773421408318) (lf 193520556818524) (lf 193520556818524)) (lf 17248952513)) (node (node (lf 417827) (lf 8855301933377975222302) (lf 417827) (lf 417827)) (node (lf 13490512007) (lf 9298113888429124780108) (lf 13490512007) (lf 13490512007)) (node (lf 66528037642313) (lf 1153055660864077932) (lf 66528037642313) (lf 66528037642313)) (lf 3178813)) (node (node (lf 7449468971) (lf 1080980466318344232) (lf 7449468971) (lf 7449468971)) (node (lf 8707854109071898132676) (lf 114359947821064) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 132507192090831) (lf 3252619))) (node (node (node (lf 7453250302387237781643) (lf 878307492667850806) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16711688377) (lf 1008916274136809518) (lf 16711688377) (lf 16711688377)) (node (lf 15101272265) (lf 140748495519780) (lf 15101272265) (lf 15101272265)) (lf 9445854497302812360920)) (node (node (lf 118759605059720) (lf 1135030264486920288) (lf 118759605059720) (lf 118759605059720)) (node (lf 864796144299327646) (lf 7822347331036307374138) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1990885) (lf 936852087592419364) (lf 1990885) (lf 1990885)) (lf 3318163)) (node (node (lf 88859811120685952419553314) (lf 100067101294632) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 128107132035271) (lf 114358336872456) (lf 128107132035271) (lf 128107132035271)) (lf 1080992019110461640) (lf 3408201)) (node (node (lf 532521) (lf 136350985551918) (lf 532521) (lf 532521)) (node (lf 1071971074416656526) (lf 936849886690082824) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 141303419363561) (lf 89620801191966))))))
set_option maxRecDepth 524288 in
private def p23289 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1cec37a87050e1a1d0c04183bb0c5617242f68605040e0694606462b978a2f3c016850f019a169e217843306a6302a27bcc09182a163c6d7428d819214e40018bc50382300c183874718260a3430881c517f21f2c5e7815d00d600b4159875f0ec21d8c37a86f70df61cec3ec87070362020c27b83bb0c5210bc2198c0b08630c9c1a9428d8192070460183070e8e304c014804318162f3c190843305661d8437b87750fb20ce431583690cc2198c6068c150c0a160a064c28d00860c9c3a380c902ea10c41dd83531b6211e45be8d9e8863070460183070e8e304c607869f019205d429082b30ec21d8c37b86fb0fb21f242d385a909ee10c2312c3270e8e304c0e08c03181e1a7c290816116fa169c2d485870bda17d46b18c0d0a9a145c2be864f0d261872146c1c118060c1c3a38c13181e000c5e28c0b051a2f3a218c6250bda17d46b18661181a0a3e2a6857c851b0efc01883210d3e148421982b3067636743b040c980061d1c6098d9b18162f3c2198daa8007000c5e7406f8fde1d7a001c1c1180600fc30881cd0e8e304c607869f02ea14840e18bf90b1a05743e5808116fe2dec001842f086610c4605832706a60eec2d387c30dea1cec6e481b1051a0a3c037806d09321e9438187090179000e0e08c03060e00fc30881cd0e8e304c607869f02ea14840e18bf90b1a05743e586e9034a06546068bf50e2a168c3e187c70dea1bdc39d87110362000c00580c88e2b154c3a38c130382300c607869f0a4216340ae81610bda15f4330862b0fae1bd439d81b100da36645e546e98e8e304c0e08c03181e1a7c290858d0dd217b42fa8d63181a15342be86610c561f6437b876105651ba62d182071bb61f12308c1c118060c1c3a38c1302c205dc2998539181a303c2fa81a50d3e263c4c189930dd218420e0c747182605845be822b179e2ffc0e0803f039205dc6cd85331816303421981a50cc617464c58715132107061128bfb179e1d1c6098161178a00b40e08d9b18160c8429384331b160cec1dd89f5077e303c29c859702ee174400882bf037927d65e281c11b36302c3a38c13179e00b4219822517f602fc0b08bf90f9627d429c8177001e370c0358bcf044a2fec05f8747182618540af822b17fe058439d87490362083c2c7823f18222fd42aa81889b1702fc3bb86fb0e2603224facc0b178a303c1f183bf13e907065e7802d044a2fec05f87471826057c0e081cb02e605d41628bf90f96303c2c6806b0a4206c439d86f50e1a1f0c6c583bb077e302c1938353085e03226c5cc0f0b4a081410189988e8f36dc6c58dc703862f146ea82811bae14f46c58dc7038a37440e181611bba01ec15081bf182214146cc8bf502b61524117822917fe2fec18381951bb21d1a6eecbc5016e2f2a6edc7f10e89375e6c581611bae0a046ee8bf51bb6062400c805905422f2c0f58c109bbb05840f281e318222f2c03d82a09bb705842828555037e304403d81eb1795376611d823f17ea06140c380190a0a06fa6ebcd8b1b8e070c5e28dd5845e08a45e78bff17f600b418380bf055a1d8437b87110189371e6c5853d02c205dc117822900222f3c5ff8bfb060e057c6e982ad0ebe1bd46e3874917ea08fc6de4dd382c20a040db4d8b8a7a05845fc815d0f96362c0bb822f045208c401f8bff17f6300c5e28307050e36ea6c5c7cb17f205741188c031b16372439d822f0dea2ffc3af8db5860e0ab26c5cbf9050e36d23e5cbf91b1607743e5805917951f2e5fc81611b16077c0c4855518211c0638087ca8e8f1d1c10347338fde1cca6e8cc0f0bda17d46b18c0d182a373e2a686770af91d1e3a3817f0e6f1bdc39b47bb835e16343a084f90e021eea0d7c58d035d37362e485938b2616542574dcb840e1ccc3f787429b9337240d78bc50b1a07346074dc980d606b26e3c00f0022062428281ba9b8b1d243f787d69b871bd438680ca9b831d2437a875f055936fe2cb81ba9b7b02fc1054dbb80d60ab40d68da90ebd36e60b081769b6f08c460147558e921fbc3aa4db584522fea6d9cda90e0936c619380430a7e0d3a6d7c6c1182136b619380430a7e0d4238ac47b087d1bfe37f87149b572f146058b7d181e0f8c1df8a35099611026d4c7ef0e751d2e39a87f10e95369e11d818687d301d40dd43e387d212741f14da587660f926d1cd83025d368623c8d9f899610f26cec7df0ee9366e0b080430a7e05da6ccc0590311365e03d8d958b3206ea2e9c4bf08ee139a2e7c5cf09fa174a6c9c15d009607b40c040b18ffa1c6a057c0af003202c26c8c0490a8e06026c7c2d102e608e26c6c6190a5e19123c1c7d50f05362e5fa81db17f1161630585838b0a13ec2c14d8983fa28aa6c3c199031e2fc21c5c10d02810dee1c5837b08d11a662cc85ea87471a6c34c8516873b0e8c22b839c9b0b121c07f4d83821e04440134d818f5a35fe3fb87969afb1fdc3d643c3874e0f0a35cc4690d7212ba6bdc35b075e10141fe4d79881635de1ad84009aeb1a5c3644d738d221ad22edc3af07bd0a862cc81be8207122408040f98206116c07c429f854212b414f45c18a86163c2ed45b18b62170428b4d718232050a6b7c2e11acd35b6269846b096613726b5c10d028535a625a84de9acf035409b4d65896a0f0a6b1cc110be2303a039c07300ee12ba6b0c15902dd) (q (ReplayFast.packedGroup 6 0xaac3524bff8eee260c328814d104e331c5fcc2ab13021a5c08c82a50d9a365c0a24777829a1b6c17a827b06311c2631c8993096e1c244c187751302042c36d84d3029a18f413d898b063211ac179897f0eee359a481c4d10d651c265fc87090d0e125c269814d0d122604089863d131635b43d587fd0e36359c4bf882985f21c5610982a28e13240c328814d0c3e209c414870917fe041408589810e2a1a5c4c98d6d0f5a18bc31d87f70fea1a8409584cf130e16844c786d718171b14604c5dd0bc2145a5ffc4d31ada1eac3fe871b026e359c067897f04e22fee24480fc97f3264c38ac651029a209c414868b0d9e134435986c50b221c542f08bf58df625f25e7c7fd0f550bc617880e702851cae244872a9797054c262812a978b02744be4b7f9ada2df618487b316f71ed43b649f5890a15e4342415589020552482c4cd0b761aca377c7ab1ad90bde17b80e71ae105560aa86ee829b0534481c63d13151f763fe876706111c2625d84b313261c244c6414d829a187c3e387db931a131424086d909d11c8e26284e8829b187c391890b029a1f1c4c647d986b60e823e3c4b305520b4c15e87c68faf1d0c35247c38fee1fd2391c2c70266054c4c687230f851f2e26b82dd021604da377c4c50dde13a23bfc7970fee1dfa3e3c99313021a2435287431ad91d8e244827f0ec51f0e31c89928f73109423584370ef336046b647778e361ff43d584dc8eeb1a5c32886db05de1b1a384c4810e111d8e0a7874981b603f23a3c6a509ba1d0e6be87f48e7719442b685170d2a1774362472b81be03f2391c2a9096e242c30f89830e461cac4bf80df0caa1cec3fb87f50d4a1a244c0825985f2084c12c473b93061c8c26b84890f5a35b426e898b08e2109c4c280ff0dea0df4234472b896e135c30f863d131635b43d587ad0ffa1fdc38d87f51ade125c35247238552135c244825f04ee25fc17083090ece1da43b687fd0fee1ed438d87f50f6635bc6b6848f092e042c4c58981084e132c161843d1326187c35247158c5a18d428b47118f6a1c8a384c4c30dca13a2383c7b30f6a1faa382c3090e361ff43b3470381be197412c46fb83f6263a37bc2e312f905be01b816e8deb11e4265843a8de7131c19e843a8ab301d46ca45578ab2155c23446e98d2e1974363462b82ee1c9a313c52d0af90dee298837b0b0107c6120854903e1189624486510d05184e23e80fe8c23154c6cc45d18e5a0abc2d4c7cf0ec5169e03681ed0361162609f82fe84af095c23441f182b206440f8817e86770c841df833a8a8336a439343dd8f521de20b8c15902e10f3e1e783dd095d146e1e684ae87b30f6425744f18bde13c227cc35f004d13de1908433067113c62c485a286a71cac3ef876105590a3623c846884ab047408d802683831ff43f0418b8de60032065c15b047e0832037c5390b9500b619383db06a500a6190852708660cea001c7471826000c5ff806f005a2f3c3a38c130086302c21981c1180600a4008800317fe05cc1108bfb02be02fc065870d0dea1d2410882871ba62fe20bbc7ef0e9100b660a87471826000c5ff802d00df1854037402d80062ffc016806f84422fea016c25500de1d1c60981c11806303c34f8521179e057c10480bf051a1bd43a482110506302401685330a7e303460585f50642062c6d7402d8382300c5e780bf02be082414686f50e9208441438bf90e8e304c12a8c0f0d3e14840b0817703862f1401684ef085e10cc605832706a6133435a84a907c913be31480cb0dfe1f72146c747182607046018255181e1a7c2908bcf0f861f5c314842f0866302c193853f06a60eec3124255979e000c5ff81c118061d1c60981610a7205dc0e2822117f21f2c5fd815d050e185405f82111b9203263a687df0e7901be5e7800317fe070460187471826303c290869f00de095460685f5120a292c48189ed120e08840ba819917f62fd430a80bf0316304406487490dea1f0c3eb85a90c520eec2d340c98aaa0584064418b8b12150c0c5425580de1d1c60981c11806303c34f852100062ffc299867d0afa08842a0854d17f630446b1815f0c2a1624482818b8b4613e43e187ef0f7101be3a38c130382300c607869f0a422f3c0018bff02c217b40378c0d0a6617fc0bb8c11044216245fd85a302be185405f87c30f8e1bd437b87490e2208441438bf903862f1401680c480df1d1c60981c11806303c34f8bcf00062ffc2ae860f04422fec0af8615017e1b04604828306060844157806f0e9103266d3820e80070704601874718260c1c0018bc50192062c27784f10a36149c6068c0b0086366c0e28bf90f9601ac0d8873b0dea1c14386875f179e2f1403585391806304c01682b301061a741dd8c150c5618142e4418b81921d1c6098b7d182a13dc0218c0b179e10cc2e88c0d0c0a2df43a38c1309ee2f3c0218c0b0866174460681c118060c840148017051a305434e80c90a720c1c0b08611032a2fd40c585530afe15f41b4866106721dd43bb8d8b0dee1bec5fd87610fb6095415686271812184c14285170b2e2fe2308c04302e6262c2e784c70881174602181a50cc605cc2e8418b8aa6062c2be805b00ba19ec33a846889ef000c5e280c90c2207145fc806b02ba1f2c29c81c118061d1c609828d182a1a741838bcf005a36ec14284f70362) (ReplayFast.packedGroup 6 0x260c1f4814912160b74258897c887f109c137847d0472366c21f4715836e1c6c34b81130e2926161d284ae8e3705344c8898d130606dc16b82fd05f2242c4c0897d0962264c15586890e8e187c311898b0d37109c2658d968963134408584d3013a04e438d87fd0f5635b44c584270c82365a1f4c4b1058e0fa425881b70d361b8413683188f671fdc3f143e9896206dc4c683e9130205344c8847309a6379c4c984b709ba0bcc3d687f70fea1a241398ded1316188c3d986a5131e0aa436f83188f6712c40db827301be26340a6899108e6134c6f38993096e13743d787e70f021ecc3da87eb0c4603f407c848700c226142af8dc39b8619926f3c4b1036e1a6c413c65d1bc11a6e25882f3036d0fa625881b7104e0bb408982b904260a7c6f382a3025a1a6c1f44ded81be37ae23e80fc9bc31b546f04de7893e12841514d6b884a188c21b4d6785560c22374c2f90dd112c625887c7036d262607382fd1ad51f1e2418da0896326340a68991130611cc26984b1132612dc26e87ad0fee1fd43e389811bda303c23e8de68f8f044c15e8d6689631f1c485814d1322260c23984d3096206dc6f5898105ba042c6f6845708fa121c4c589851ada1eac3d787fd0fce1c6c3c082d304de1f2c09c8d6701f204c422780950956044403080390126027c1ba89890abe0ff4204898e9bdb36840db4deb82260b0c6b34da181be09bc07e4d67896204aa3e3c1b701ce1f1c6b5482987f202ba3e3c2fd036d12c64c181b7029a264424f84a10962131426584d1131a262c4c98d6d0c461eb43fb87f5181e26043e38828978b084c1378234930f360c09446fb9afe1f8a0dbc6fb058e06da3a3c4d308e612dc3a341b78df605440db497f884e36820dbc1b7131a131437d84830dc213a20dbc9871216135c0db8993029a264423984b709ba1eac3fe871b178a04ac26b897f020a044c6b34bc592fe06dc4c98987121605344c8847309ae12dc26e87b70ee21c2c3d987b50fd6193425084cb1316188c334825f024e03e40408061178a02f24c3c6fb0296261c187898c930f043437d814b025605344c8847309a606dc4c984b709ba1ecc3da87eb0f5a1fdc3cb86fb029625fc32684cb099e262c4c384250c4610d4334832f04be261406d848701f932d601c80928ea31ff43a84ca78fc619a2187c4c5021a036c2418d6b09d20c3c0954bf5899604aa0dbc6fb02a21bec16784d10daa1a2c66986b10256209c0898111021e26040db8ca7050e32d430c821c838307043a8479d8ffa1e7422946578cae196c28b46fb8df6054c5fa47dd85c21f746054bf5931a05344c8847309a61bec4bf898304c619340a4890b01aa0b8431a830905522fd44c984b709ba1eac3d987fd0f6a1d443f582450cd2082430f8623046a262c07a8d9f884e367a5fac983040a263c3688bf49bd3109c6cbc47d08792fd6268898312fe05344c882630df6052448582e109a611cc06a863506120aa43268bf51302302c38d87fd0d161f84358861f0cd12fd626886fb130625fc0a4890b05c205344c8826309a611cc06a8635040a263c18482a90c9a1a446cb86b30c3e16ec33489870fca12d43f387af09b91f7638d82ab0fb91bee5fa898d0906131427486dd0df537962418dd497eb25fc4c18bf512160b8406a84d7029a2644131864d08e618d418482a91bca264c25b82ab09ba26043d981130f6a04ac3f584cb0cd2379e311898a9bcb25fc4c18bf5121605344c884d708e613446f281051ade1c6c3fe87ab09c137964c1897f029a26441318bf512160b8426b80d508e618d418482a902551dbe3b8876e97eb260c6f284c5090613a436e8bf49bcb05344c8898d08e6134c06d8d6b05ae25fc4c182631bca264c25b86eb09ba26045bdc7b305562dea6f2c10d1bc71344169812a8f231f543c84d6793020b9c6b34de18d161b1a6efc64109921ac26eec27901f1376e1d783fa9bb30b246ebc27906391bae06d8d7089871bac2614d7185f635c26eac6d30987130c2744dd385da374615c831485e304341784dc9885612ba6e3c073004d370e226837489b711c426d4767899210f2316c7670eda1ff43da871b0f6618b409b46fb92fa1bec4c147258ee21c926ddc5a11abd36de2628c109b2f134434882c30d611c16382813696f72dec18446358ece1db43fe87b50e361ecc09b848f09b905360a686510c6a260c36d8d971b5f12243404dab875e369e2f283fa9b3b0bd40a184ad0d8d36560a58d949b2f18d413d89829b2b0bd46b54bcf979e1c6a34ac3f90bd51a4e34a86930a2d35f6296857e9ac71a5c17d86cc982b109c263843c98270af40974c11884e10f2605c0d50f952ffe25b84d30f56137a5fcc30719711f6e1d283e68873109c21c470989a21c223bbc7b50f651cee26886ae8e130b4c35846f786be11a22b9c5730e7518d65fa84890ca2053436b827d0d0118b622384dc829b05344c181f912f909d636b86510c5a18d43458c0a829b05443ed87090eee242c0a686f7130505363bb890b0e120b5c0a686db0eea0c644c0827505ce25fa3bbc70905ae05343bb89830db61dd418c898104ea25fc172897c8eef1ddc384814d19a619e41828cb68eef1c2416b8651029a209c31c8bf913251c26384890b0eee260c30f86390c7a264c4c584b71ada1eb43fb87f517fe0bec4c08c0f8d12))) (q (ReplayFast.packedGroup 6 0x1ebc058878d0f121e5c51686231c2e0cb41cd835b1cae28923cbc4870af20e841ce8463065a1e5a72fc2e70216384272ec84d109e396e6c18de29c1b03747064e599c62041409a80cf01aa36141378a04930b0e741d0834106aa11741af8d83130a0fba72bc46506aa36143dd825f0c3939561f983f1089e394e24a81349ca30d6c20f4e3d9c7a3612727c623096611ac26e87af0f1203ec07c846108ca097c4c086689c9b109c257843b025201041e68e2e9c97053421b4e498d161ad2723c041069d391603880928287119c0a14e43882e131423f84e69c83124c3504e3f845a04aa71ec48508ca119c1cf87cf0d0538ee604812e9c73027c3dd4e3785f638d634b86c69c671b1c36282d70baa04ec1f886f78f221c8202bc0570ded38c66bf876509a210d430f82d30d6a04bc2cf8081079118762288668842f196410b861c9c5f01cc049471588ee1c523d4c095013e1ea2716c5171c570ed42ef83fa8f471e8c3df4e298d2e12ba713c135092e1a823bfc5070c8908561bb877f0869038e07182148767021c1d94c5f8bae028462f4e2585a61ad2711c32f1c2d38263288e089c3f0d541ad8e1e8f9f187c3e743b387660f82710c35707dd387e6c88a2493e700f41a647a78f4e27ca3e7c32d086903a607487ce9c3b0b4c0974e1b81621eac26e4e1985861ad270bc4b30c4636066b68d810869261e26289869c2b03840134e0380c20dc210ac215018537f629d834e9b7b1bec21a4d97898a139a6c8c3a707dd362624a83ee9b0f147c6b0428b85161262315c62b041d35a6298834e8ffb1ff4332497d8abe0dda3fec44d06dd1fde05887ab09c10fb61d383ec8fe30d6c1cc47ef87fa28923f3c03d08751f9607487d180aa11a23e7c0e3004d1f362448dfc8ae71b5c2b947bb89aa380a0aec15d0f751f162698d68896312dc258463589a618d2316c4d30c591f062368d968f7312cc3dc430f82a20c3a2d3c40d12f905be295816e89e31464278452382b6169a19dc52306751ed60cb8d868f4f07e46c447a582be36f20cdc19b1b2106be0ae81ae8273135c09c417d82b605f2270c4d309c1083e0af820e841b057c106421182be0842105c15f041506060ad818082ff056c0bf41b182ba06c20d6c15d03590cde190833686730c8419c416d82b205b21f7c4d507dd10de2128436886b109421a44df89a6137a09ec4d7027904d626b81348277135c09d43f389aa0fca1f6c4d507d90fc626a83f082d705640b547198f6a1c623b9c7f10ee51c3e3f8870e8e531fc439447a38fe21f12229c7e708a51e263f387e48efb1fdc3be47658fee1e2224cc7fd09311d763fe875c875b1d941d647a18eca1f423cfc7650f811dee3b2877a81af1f3c06b47598f9e1d62389c7cf0e25062e3f7818a8f0b1fbc3e644998f4a12623bec7a70931114e3d084528e331e8c22946f98f3e114a1d6c78507590d663be835881af1c6406b400d8df20032709c5470307056c0c144db89a6136a708c0d5026f135c09b4e0f821a052406d81429adf135c6b747c782a61f1a395c2770e551bd621386f4805300d40144d9982c636622acc1650ab10a860b282a086970c9c1a54351864e0d4230ec42b0c39030e21680c2831b058c0c6418982c606220c3c163030d06160b181848883109c220443b884e10ea1dcc32b07710d36193834c869f0c9c1a7436786520d9a0dfc165037d06e60b281b8837b05940de41bb82ca06ea10ec1670439104623f841085e3052c17847678d161d9a413c2f3104d18460b186109c1b009c06c80fa9c1712142bc8e098dae1a123fac59f065a02041df87f5144510f623d84cb084e10f2703c35d08d1381619783709c0704d424a83ee887b18f421e47978f5a1fdc3cb8425086a187c36b867e9c03134431c82d30d161b3c35847b38dc6134431c82d30f661ac435b868c9bf314bc32285070af9302615482bd1bf21a92318c631181116ae2d586568d6f16d431f86b69bff0d6c2344dfd81fa03e423380610d0615741bb4dfb870611a2208c4c10822139a6fcc68914211e2e3fc87b50f151dc63b887f88d03037c07f45738d021a14317857289bb134c26e44b188e612c26fbc2650c9a19a2258c4b10d4937d61378dec9be7191c2ea86c49be318e4340468d8d1e1a3428b47df895a1ad23c0c7e70f011d363ef874c9bdf1c1c33647db8b3e1f6a6f3c65d05fd36fe132864d0cd9365e2b28063065e0dda6bdc47d0e29264e04083c69323068c05e498f88a219b24c6c09f14491c6e23d871a931719443404983899a1324511832f144d1ea66bd8a248dfb00343d486fc8e070be438147158c821c524c0c6470c9a11a406f8a0492fb0d6c6d3479b88ca03ea3b8c7b50f351c2e3b8870a8f1b1ff43c6490b82ca36fa3fac41307c51c6e213871a8de7109c37947d58aca11d4031835706e91f4e3ea87d28f67194c2b6867e8e07084c38147698c7e1ad23b3c6cf0ca21b1a38dc6370ecd1c5621387668e0b135c382470384de1c0a258c66907d31ecc3fa4125824a054c1f441b78f861da20a6c6fb0cd10496092815107d104960a68991131a11cc26983e9130606dc09282d3132612dc26e87ad0fee1fd42588981181e187c3118de9131512c615e81b6887f0ebc25741b7829a26444c68983036e1c544c084b113260aac34487470c3e188c21f898a8963) (q (ReplayFast.packedGroup 6 0x3e407e806100ca0e241be80db1b0639344928bf502521a1c15486a50f521c2c3fd4077816a11f437984cb08760d142da884d109e38f4032838906fa03bc6c18129012601dc038814107fa24945128e41813e30ea71ec0b5099611f460885b5109a213c07d80dd1b0638fa2dac0b51af616d271dc7890cd138c634b86cc8b6b16d45174e1f9c8e04ba6d5c4091b55263623183a08b6b28a425b8e1f016a11f409284cb08763044196861f0b6a288423884db00c61ebc3c487811b860dc41bb8a2d06aa15747188e088b6b02d4265847d1822187c0a489250876049451484b7109a213c37983451446137c3d587ad0f5e1edc3c687c30f121c2c4c685b5145a11cc6fb8a0501be09bc07f806100ca0e246c187a91c7538c6265847d1822109c07686738ce611a2713c35b07f5387e70f8d7b0169387e5148a2b145e12dc05a847d099610ec608832d0c3e16d451684731c3e288c3798a2109b6157c3d78e258f121e043fe4e1f896e13743d687650f86168472083c08b6b10f405a45ab8b6a16aa70ec45908ce03ea627c0410699261623380fc8f4f12ac1f246af8a760d421a0c35707d909d61a8853707c902d61a08a211452289c259846b016a09d4511832f09ba1ebc3c48781130a28b462780f900c236341bb42759c3a13343d385bb016a0d045108a29144e12cc23584dd0f5a1ebc6bf87890f02387c21a832d0bb628941ab8275145a369407c80611b1a0dd213ac84d109e09d43574e1f9c3a13343d385bb016a187c6f182d30fbd313e1378125140a260e2b28dbe8d5f13342dd86e30d161aba3e6c4cf0eaf360c095473b86ae38e233fc48904fa313a199c4350f9a188c51640b58f4e0d045108a29144e12cc2358d6d0f5a1ebc6bf87811c3a19fc51680b5065a0ccc1978983144616ec2ed8a250faa0d5c39d8149145212cc6b687ad1afe11ac21b87ab0f1a02c421284d3124a027c3dd84510ead1cee30f873a816b289c514846b09660d045108d6d0f5602c43d68d7f0f5e1e0470e8765086a187c712837706de113c70f8a2302922494268873b0b3e0f241e080b51ca5387e70f87a69c4b289c514846b09660d0451087a71ada1eb46bf87af0f02387433f8d8d1459387e2dd84cd0e7538663488e188e770b4c724467f8cfe387c196832f1306288c2dd85db144a0d5c39d83748bb710242ed4e1f86ee1cee03181248cff1b8c426884f0aba19fc1978a230b761a2c13a873a8cff122421a861f0ca219fa70eca29144e11ac1a08a211ada1ebc3c48781145e261451686231b860492705c6030d991d5e3d787890f5619a43ce80d501a209a4062870f0ead370e03185651b85369612f866f1b1b15940924c4f8ca215ca4c2c7a704fa1944244884d109e15ca4c0c6cf0d161fd632886c48f9b10d430f827d0f991cae22b846501fd0ece29f843086831e9c5148a270682019c03283b30e5639723f7c4d10b76104c0438da48e571344426884f00ce01946c18061096611ac0a489250e56288c26e87ab0f6e02c43c6870b131a1fbc2068a25074e027c1f780bd089e020409a812f02160b0c50847ef89a238743d4c081012602f403b80710fdd1cae49287a909a212cc23584dd0f6e1c2c05e80811c390ece5178a290f4e04942438a27096611ac3fa83b3145a188c26e87af0f1237dc6d08a0487671fd41a08a270766288c0338065090e15e44c0840d144a0e9c3958a05189e249406d8984989f11ac25984dd0f561e34058865101aa027c09d83f10dae0b5c2ea86ca93031cac0928487189e0e646cd843109f606344c04c4f890e11944c2c27d01f926066728c8d032631ea3fac341144e0ecc5118a2f00ce018424384b308d6052407884dd124a1eac3d687b701621e343e1870b131a261451686231c2e0cb44c08399081a28941d3809f07de02f422787f51c4d26065178a27145a188c2ba8db9181208cc6c68238876728bc426884f00ce01946c18487099e0ecc094812b010e009c06c80c3043e03f21d9c413099e01940338487096611ac426884f189e15742bc838f070628b41d98623004e137421687af0f1226043324c4f829224943d480f10826133c0928065090e11ac4c28a2d1c2e0cb41d9839906b602ac62781a518b526163288e0a8f671e443d8479781b60402346c44f07dd0d0651387970f660d04511848701f6036c3468924868321344278413090e03ec23280dd07360d0472d47b38f2e289c0a489250f66288c346c46b096613743d5878d131a1eb43b280b109a2121c346840d144a0e9c04f83ef089e04d4082810b14220b0c348812f01020f0c1e3832d0b3e0e7c30586b28d1b11ac25984dd0f561e344c680b10f5a121c426884f07360e8419685310ade1a347188e59095602543f7c09f0fdd1ece3cb8487144e213442787b3029224943d484130b76134424384b308d6213442784dd0f561eb43c68d7f130a0e6c1d0832d067e15bc21a868d0c3e38924c2c4d1090e2134427846508c60d5422e835b06ba28941f783a507be0cfc1bd868d13091e5e5138a2f0f2e121c259846b1c9e28b471e84dc8f2f121c259846b029224943cb8a2309ba1eac3d7878d0f1238f451686231c2e0cb44c6839b073e10342ae8a250cca027c1d3844d07dd26361ad898d1c3d38f63d68d7f0af209f471e4797829224943d48413090e12cc23584dd0f56) (ReplayFast.packedGroup 6 0xa6e14d84ae9dcf10a41948edb8cba3b6a772c4d1065610a40898691095d3b8e23e843a9dc31a2c195842909a204342574edf86560ca46d34a29864e0ca45144edd891210a419486551db7037c2344ed9813e30ca76bc6d70fe91fc620687f08d4712fc21d448d8d4612343544e9d898a3a724fbc09f013a27da016c0410a6e00b276ac9d11396188c4e94ed384f203f2436c86d10de145a768c16702ca0a9a485c0751215066e2ce851682b7056c0cd44ef8c2a13ba73ec03f1cf93b3e27e8db89d9b14cc01f8db89d9718541084ec983420492763c5331d8b00ec6dc4ec38aa6189e30286269d830e540344ebf810a009a75ec55300a6063275dc58d03613ae62aa81869d6f01640c24eb580a60622759c05303093ac6029855303110a2e33b864485130a241454ea780923a9a757c55503113ab602481829d57163c0d84e538a3e17cc2a18e5302d93aa62f985430ad11cde39b81809d4f15240c04ea58b66145a751c07b05413a865e7813a9d3f15546cc402f805e05aa2a0c54103613a7624184e88d0b12243424e9b8056358234ac5910aaa17f434a45a589da13cc2d24e9982a2049a74bc09f0c6f1fdc09c45e388f6132431b843887bf178c1b083fa868f131c1d784090b6e0d1c1ef438f871e14c401e83509d2b054c7214e9388e239ba748c47109c13a3e221844f09ba2f3c09b4e8d899e0244097466b8c9a15943354e8b88ea157c7124e89837206fc03a81d89d0f00f4298838f069d3a162cb8539038a173267ac5610abe2752678ccf50bea33c2741c2cf0daa054413c831897d706840cc81a717d5305e2398c169d0317e431349038d16240a73fc8fd0abe233a73ec5391b71346e1438d1a8987099473e415782ae130a73ec4730ac237bc26e4131829604c273dc3f11cf3122c26e4e77896a137273ac0b9188139ce284850f0bd5091e0ad815f048d39c626585509cdf12dc26e44918e421e4438f84d7013e0d5c229849107dd39b6089812c9cd7127c25082a49cd3155c0c64e67876e009a379c4790de516562ca83b89ccb11e41d04e638186009a730c1dd03d6329272ec1e31925396e020843a826304340964127824e12840984e598d121a9272bc0710159394e2b48e4f8f3e1cc2708c10d099e04aa492c9251c21179e2f383369c9b0fe420f4e4b874e0fc2724c5bd0d6538560728e148287128424f82f502860bd4363414d8c460532275c4c109d538f6197814d829a10d2511ca230279154608982b9025510de2de81d0872312e421b437f87220dfc234454f8aa2153c2344de1880a0f826bac5bb0b7a024a60bc6690e0e1372485c1c71215302623786230976392a275c41509d52f2660b80bb179118d617080d50c6a0c22151c113054528be1a286f4945b397c50f4a2b8c4619a2514c4850af20e62513c3f9084128960fe8a0080df165c0374a238dee0fca510c40907fd18c631886c494231ac416784d10daa1a2c359853502260bbc6ba82a51bc216440b2845f0cae281619584ae931714f43224925979e35b2427c2a90d492136175809d02751fee2cd807d03751fb617481388d631b5434584d1059e1ac23d4c5350b22145a3c3c6db13151c8e008872285471a5c1514723899e021c6d14719817a04d40408105025d1bee04f80bc8d1b133c25745e78ef61cc22e9c5e90bce145a20bc537069d0cce36286c70baa0b5c38c83f280ef1bec19980770d1a213442784bf090610ec608853b082e0d3c3f387a901f1105e25f8483182210ec2e983450712105c07c8093022238fa37dc84f109a01dc3468333097e120c60885d308760f4c1a48417890604c44c380dd045a03f2199c68d00ee120c39183330d1a379403b4333882e249406d83330d1a01dc24184c5021a0e2c07d81290072391237cc7f30d41105e5178a270666288c03b841708de1b6451644178d1a01dc24184c509ce12e420b8a250816103c5108a2b065e1be422687ed145a188c2af84350df6199237cc68d00ee120c26284e7082e28942078a2b0b421f1c50280d509ae12e421287ed145228b424986230c9a1a843e186f8882f0e9c26b84b9084a1a3403b8483098a1fec2738a2906ae288420b8a2b0b421b645168623181204ac0988113010228441e3868909321e1a604c2bd181228443f98da58d121262514c0770f8e281406a868d098a135c25c84250fda28b436e86230c9a28ac3ce85a10f0e1fcc1e38c09010204c2199c68d00ee120c6ea83328e331e4c39281388667289c5178333011a1c623f6c6d900ed1c6634680770822288424184c109ce101c512835709aa1054515846d084a1f1c3f68a05124a035436c8a2d0c46157c32686650e321faa3fdc105021604ac15e8a10866728bc25d80770d1a120c26084e7080e28942088a2108da04c409487c705520af408284ab021a2814508892501aa1a24173809f027a1c7438f8d7f0f861e0435383330b3e0cb41f347ed81b60e2c07d805100d11a360a980768ce71a3409a40b58e4a1fb203bc0b51af601da2dac087025101de2da80b508fa132c03b867301f203f43f380dd00d119ce5148077144211c405a84cb08fa304430f8a2f096e16d421387a91c7a03bc034805509ba1ebc3c48da50ce628b23d4c4cb182210ec020822d026101de05a84cb08fa304430f843b145228bc25b85b5109a213c379834500ee)))) (q (q (ReplayFast.packedGroup 6 0x2a5c0fb89e8965b100c30183fc8a0f01c4796433584f20b1c795815106020eec6ee8e9900721b7c0de85a11e3e359419a82350472353c596808502ea3bc40b38661043a141c289857d19e92cb601c83bb0126007c10e84ff1b710cd633083bb1bba3a642d080390a1a2cb419a8085037e37e40e88161045214f4322851319ea3c0e0878f0299eb0eec0138065084633d219ac661077600e4049801f066a14f46dc4ef18036036407e848700d10cd6778833504653cbe06c80268ccf135c08586890ccd3cb602880a89e57054473884cb1cfe11f41dd8f2d07763caa796ca2f1dee0b1c5fa82791bea3c8477c8f1a9e57054477d43b380860eca2fec5fd0d890d8e1b18026838305ec0e04f29872a160a793c10f04393c96020812e9c3f132c220897f1a3a387a02dc185030e016c2ab4f2387121f9c1a74f1d80fa06fa1e4c35f05190f161e2848b079102d605a8e5e8383070412442f385e60c526b4c3871ad13c2e2378d6a9d7f044c34b82a4867300dc295833907ba1cbc6b04e758a0a1722712ce7517d1369604f83ee9a9f07342e7450d89fa14343224d338a7601042184b2d965a152a3c5c4bd07921e2c35048f9899608bc47c46f98d122c5c37c4cf599ea353a68ec5350a6e1102596c4ff0a1a172258bc4d71b4925de2378475169d25ce785866892bf01d404941b383660a9247cc97f1e391c3e05883ac8a9714d4322439186b60a3219ac4ff04390c8e2658440809f10941c884350f3a02fc19a804f0a9603143878322903f16bc28b40e3821e038a24cc61f1b010c6e36f82ef063506f60de836f1676383c25a82fd156e11cc26e87af0f1205240868de3168625dc47c436f81b63652199c8891116009a0dec81f1676389424c861f165a207c59d83331686257c4b98e250932187c23984b5162e13743d7878107760cbc169826f047208d46d8821308462b9c0de8d371a66042c68e8663050a3a3c1b7449988e612d424c4e25903e2cec4af8333168638944b94e51873e39441ce4e25890e037c26888c1117e0b4c13780ff00ce01946c18da301c62d5675f8076965b1a6c59a4973956e11cc25a84dd0cd71eac05883ad14ed0cce40f8b3b08e612d44af86610d3a1bc44bb866b156e0ccc24ccb171b02137459a87af1dc60cb47128565139d0cce24380df118222fc32e86e915ce042c24c84271dc6367c1468dff0a760d541ae8b2d0d26027c19944998dd22b9c24c8b348cd7207c4bb8b3b12e619aa4bbc62312ee11f459a466b88e612d458b84dd0f5e1e2433589ce92e7207c243897312ef187c3118d9f166925ce40f8b3b096a11cc26e87af0f1223e66fb89ce903f2d5425e815111f225dc2398f23103e25241398ded12e6188c6c08969090e3682791c4730fd61ddc73b4ddd82a2377240fc4731042207c0a883bb058e09e474c80f900723c844b986231bee24626b2c65d05e6037c13981511d3203e407e8b6d890e2db247cc151058e09e474c80f9130a23e406f8da1090e0bcc5b6c03904ba2c36029806891f30b1c74c815104f203e401c84d707763c7c79188fb11f22b5c586810b0d123c845b6846f0c46199c3f18df713c9199e3e18d7f097a11bc31184351aca199a6c0c32f1b013c8e2398f1f058e3a640a8827901f200e425e84dd0f5602c47918e5f075a299a791c3bb1112222c553849915a63c8623e8efb17ea3bdc6c14499897a11cc26e842506b2188c3d687c30f56135c25e810b0d1212646b2c3bd0d412dd61d28d6496ab37645ba897b1e4205441398ded16e20eec1638da1090e2d5478a832f0846338a790c4b515b611cc26e87ab0162397c5878f1f85de0ae40a88eec9e3b36c42204f1b82c208ca742c61f0d3537660a8868f8daa37620dec4d11d0a1ad4256868f025e01d40e181bc9e33027409c4f178b3e187c35a47579e120b443ab4f15989e049a789c5d71c953c460ff81249e1f0e9c04f81350dee0fba786c20102493c2e1f486a0930f05944c38075004d3c260458f0785a2049a782c09f12b53836771847d1bfa367a22dc45b1c19086610c8f0381b2030a780c45508c203f24c2c4591309017e06e805e9dff059c0b1825a8f37115c3cd4efd80a200e40344efb9dc6132c23e8d9f0a760d3c3f38e5b01f208b40934ef9821e059c10e85131b0519be2438ee3071203ea333c42509721df2222c667088a19ba6dec4b908de157c1978dbd0cdd36960858da4901708e4119861904392026404880b004d3bde06e806501f53a762658e8182260af40954e5388fe102c2734e23897a0cbc0a64771897a188c1978c0f0ee210d270bc1a11ca519ae132866a898719342614dcf88e2388a426c52f1b9d0eb606a884c86b311ac70b4325864a0eb2191c32306b11a8e2a68e8082df05640b7433b80620cea23bc4770d45399e0a98e9c82af120c0ab43ff88020ffc1b18e669deb04340a4812a851b109c1464ef38162135c34487cb0216112c24c42598cba09623a4c1490e913bc611c82330c321912710c3a71c413bbe2148329091219442344bf986062fe26aac5611aa91aa625e86a10d52124c15483c70102049a776c2790629357e3118d5e9dc7132c7714eeb8c46356a162c2c506393ba613f86510db61a1273fc3271dc51e1e13f84890f0d33e66a785f11aa12fde25a8c1697d739fc47d47b597d61ed467c819f17ed) (q (ReplayFast.packedGroup 6 0xee62ea8f4c80e701cc1dc488f80b202a23eec4731cdd04b6160812c8f33117425747958976303a3abc1eb02711d4e13187dc8e23033c07e42458c9a035412287530eee1c443ab478b9e621f843f580b10eee1d5e6b78715891e1372096c091025919be2df809107c918d63748f4f0de1187617182e114b9124604f84750c9a0b8406a8491027513ae36e84ea8a23111c30e444b819206c2207c2dd1acd07de08582dd1d2d070623982630c6904f62f28f4c809f013c6bd81c1009e054c1dd809303ee3bec241815307763b8c26284e71b6e14ec79180fb01ba03e430f832d064e390c5178e811c7e08b46c18127112622fc46380810d1216843c5404f83ee013c04981c102a613147408ae302161f1c55982e701aa193424184e70a222c4c23a844b0266103c5948f05092204f2288c1531c86112e59a82031395024e0e08483098a054c27383bb08963b8c38a8db71df639fc517866f0ab60e247218ef701b203e44c388f91c7e08b40888d83024e024c28885c903a1112e0e081531bca112a37cc26704c626c2225c1c102a6399c24184c509ce013c3e38e81040a1be41318ad3081e112a37cc6dd16e22b4c3ee8b0688972b54566844b1545102e12f8704816b0cbc38f404f8382399c36e86d308de120c262815303ee013c3ca840b0c463a045a18abb15d61be458d855f016a36fc4e946f9918e232477b875688171e5402781c11cce1b743698483098a054c0fb840b04be3a0407e80dd0f32223c2d0871d0df209944e28153098a3a0425c84251ca626e479989c8911f22fc46087578eae01da3cccabb04ca274a37cc4b9084a2a6c55686f91ca60e9c558471d89720cbc2af879888171e5402781c11cce1b7425c846f084a120c262815309ce07dc740871d111e36f42d0840b1123080c4dc488f88de2adc573864d0cce329a205c6890df225cc1d3864d1562102c556471d8f2a013c0e08e670dba1b4c23784c502a607dc5a18abb1b7a193458d86691ca61f84598878d1e69013e0e0804f04ce1f1c131825f1cce1b4c262848302a603f406780dd111e22443e586670e3922460e08153098a3a044d5488f911e22443ab8a0e809f070473386dd0da6013c311899383fe3cda3f1c205161d013e3ca81c11cce1b7436984b9098a120c0a9804f0fc6264c0db820515b5264e553887310ee36f454e8a031dee1d5a3f1c1c1098a054c74047958f8e07023c7c1f914fd013e17082630c9a11bc25c8e3d009d1c7e23784b9086912f634585aa809f035432684d708de12e433487e10fc602c43a88d7f009e04ea0e0c1c1097a07e44d144bd83fe0702224cee31c1a132c7924401857a2f121e4c65f1c0d0ede0fc81ff134507060fb81c1117a22ec34585ab037a080c4e6404f8492091404f804e851b019c0328b551b4507060fb8b3f0e3e1e3c55a864d01aa0a34599846f0c4629d417589cd04ca07046fb428d890e22f445d84270996367c517855b051a2b9408982bd0d2e304c10c84af00e6009c06e80650792361432b82230b360a9a146c4871b3e18cc30f855b145e109c06a84bd117a22ec08586891cbe112438e872116561f0c3c8835b0ba61a842d08b3b0b4e10341da83b70802195c02b8f2f05191e3e38f848703ee2cfc45e88bb01be038c1378d8500ce01946c180270cba0964572884f1666199c38e878f1326113c6a78077010a04bc24d8dff0f29353e168807693272b940858d4f026d213e7248ee2851b109c1468dff06aa1e564c98b2a8e3f07dc59f84bd07762c5423a8f55156a1c7c599832f0c4610d43ca80b1075a29d238fcab50c9a2c5423a8ee3099611f46cf8e0d1b62187c31980131cb6304c5728e5f109e1c7c12f8e3a909f0a043448e5f043a1c7411987c3109d3d560fb8b15167e12f41dd80df04de27342b28f5316660cbc31187989ea7132c23e8e0d1ea31f9c07f4f4f8c063d3632e82f91c61392606f865d04de0a341be8d8493bb14dc1a549d589a23d323ccc4750f3115662ac82a4937f0b5472449b385fe1b1a3b8c97713ba27544f489b30ee21c0c4df4f4d82260b0c0974c138226304a7a5c0df04de03fa4c9c3a71b491ff60e881cf0b3e264a3ccc4350f3235fc3c187e30ff93d262b08444836f0aac16e8c0f036e0c227a3c59b07711df61d184ae8897027c1d384bd09ae042c16e86890272112438e844b0ef93d1605c83709e8717547184f4188be1b121cdc47f06b6102c1cd44f9865213e279fc59f09193cf62cf83c49e7704d404e8a5e9e7314dc29683989e6f08144f64f359e2629ea224c4d708913c3e32e86c488930e9c04f8f0f026a11243be871c9e670e9c37c404d809a041c084800d0e260312798c64d04c619a273ac0b11e3118c616e8e748b570b4c26886d10d6616ac3184f2b893e375a532c1f914c91ade32d86cc8c8712ac09746318d160b4c26886d10d6e18c4384455b8c86367a1b2c3650ab5392634586d11c913c4e0528f129de30a8478e8111095d39d61708aa49baf12b40974d4f9a9e0b8c16e8a649a9f2b941748a7483ef19840a881f702ae131424184e70f8e0b1c13c8ddd1d0203f45e58e99007203740348ef9071208d41198ee302c214f46c185130c891aa62d086a899eb129c2344a9789f639d2285c5010a1215ea0fbcdd903ed0cd6281850b0af907de0a882c71bae0c0419a86df037a) (ReplayFast.packedGroup 6 0xd5c12f837100c203fa1efc3af14410d1e21383af08120f7c1a3467388e639bc3d787890f5a35fc3d586231361125e04f84938f1a02c424b84930ce510ee1a4843a936337dc3efc36b0cc91c6604f87188f3b1a4432089b08a8b133c2a24773899e171c3ef8e8c8a8b12ac08f83e686d712dc23984251ad60d643ce80350a3a15141b58569066e1dcc3df49b7813e39524d8c4cf0226109c609851b0881190e0858642931f13442e380911bae1aca3bec72101621e443d58e7907dd1c3e38787aa8bb71b1436385d505ae1fb409c848f092a13743d983f087470eb452f4347868e1df219fc409075e0f7c1ad8e2b074616dc19f85da8747145c1d18dc8930f0e9c04f86728fdb1c8405887910f5639ea321c09d0fd90f862678435065a190c1f0498388c203746e3490586c211a245fc54f0af922de13780f891370a1c65148818ac236fa3fbcab71cbe2b9a3f5c68b115e22b42d547e18d161b4448247c98a6e10c23e3c68b117222dc2d54793837a2c8a3b8c1131da11dae63f818f192d1d5e292816c8ea70ac42d487c88e9f10ec6fe8c108e97013c4ec472581aa0b8409d444b85c2112a388c173039d1c160cb8ea68d5302c43e5464b82ce059414f46499132225c25e44398a6e14d421c46318f261c9409a4621858e3a62286c7eb0eee1f72179c26d05e513ae5568e5f15b912ee0288026881f11bc51543e988ea388a10cc46f0976188c79883e9181d06de23a8982823711bc3118df68127046c10c404d8126013426c804f1cce1b740db8407040a2d8a13ac27507c1091e1e98c4e836f3c345254093809a06dc0498b61080e29220dbc1b7081e091a260c09d14b9103e239840f097f1fdc72f440f809a103a123c04d0c3a091c1338263136d091e239804d048e1a5c20781c1048a1e2c15482090c3e044c0938237054e070e01f807503863b3c0dd440f83f22972123c04d02b906de026824704ce06dc16e810b1bea278c4d48d6d1cea1eaa123c26f009a33140db82dd19721b046608df5009a368424382dd0216091c2078d6d0f5602c43ab440f83e6278a123c47315262a144d48d6d0aca1eac3d780b10f12263c3e541b78e0605760fc8a6a814712ec3118c0e809b05740518247036e12fc026840f009e041c5ac44bf809e041c563440f848e028c0ae8e9d036f06dc131804f158e101c50441b7881e12fc25d8623009a06dc55244bf95a21d4c582440f8c6212fc08582ab081e1c143b5869b0f12187c288415d8146091c0ae82671b42121c6fa823b0ee22764203812482bb1c0c6fa80a3048e057425d8623036e12fe0498af9080e28620aec04f16b2101c52040a382ba028c248c14d08e639bc3d787890f561d44058864d04c61242051c0a304ce11de0fc8994814711dc0518107899e3a02051c4731cde11dc25f82470f5e1e2426083590c46111428e86690c96113432384b70f5a35fc7858035064214443e187ab0f1a02c433084eb026e04ec24b810702121a8406285f50e1a1c5c3cf81ff0ad2360452988810146062a275c30105ae0b8c7188e3514a6175437883ed0bca2952260c1f914ad12fe74e847689230b8406a82450f1635bc124866d02761884083804b0a8e06640f182110e96060223bc477029b1d4c0a64477892211dc2398e6f0f5e1e243d58751097e193417080d5009a09243368199137912fe2398e6f0f5e1e243d687c30eca1eac3c680b11546280c3118359080e14443348445065a2a7c226855d1b9e38e454e86a91542121c3f88aa688ef11dc248c26704c626aa23bc47308ee0aa42488e850f15124643b887314063c242038f2088ef11cc73787b70ede11da0aec70302b9031e3d280bf0e9e1bfc06380c5006a0d620aec15d0922099c137823b029a37d4330813305a203e409380850982188c796830719a230dc28681bf193a07744cb449182ba099c092415d892212fc154866104de331411d814d1bea11cc73787af0f121eb43e187ab016212dc0998da1024e3c2407c8407090e02141a68cbb0642130431185110cd21114661864b0c9214742868f2d037e30d464d8bf905ae1b0409b8e61092e057435044c183fe26f225fc26f05a232da248c23b029a37d42398e6f0f5e1e2450b8623088a36842438d8d142511de0e0830908970b8c526414d88e639bc3d687c30f561d7405884b702160b74155814c88170bfc670440781223c1a123c48309b222fc2038247009a102c3e384eb0895091e20384831b2e10541234407917e120c203804d0f8e102c208c205154d102e31184bb181e06dc3f9825f01621c443e544078f8e091c203875308160814569440b8ea6120c26084e708ee0f4c2054407848e120c26084e7080e104445f87c7097e2bb457f8491154512fe12384830982139c3e3847707a6102c13182e101aa049c09482a9020a1c12205c12705a225ca123c4831b2e1f1c26c824702160b7415587530816013c562440b890612fc23b8c110a763c8c07d80f9019e102a123c8bf09b2091c26c88bf090612fc73f8477182214ec79180f9045a3bec1a2804f11363c82225c093153d091e0498af6829b1a246078ef30f960a5409c82930d4e18842c580d100da0774225820e809b188c25d846f084a135c326826305c20354798814d18121f84190803501621d443ce8d6f0276091c0264973840a282a45fc4c51d01))) (q (ReplayFast.packedGroup 6 0x2341eb83e11dbe0d8c6d543e1943e27dc50a84930d410dd6267812f07c212b41ba43e589f21c0c23985f707ca042c0a68e9716ce17941ef80950c6d0f962678b0b1cde1eac0588a1701220b447468105095604e42dd84090b7e0f922fbc2e305ba298a27cc0df0cba09bc213847d1dc61bcc27c45bb813e2bfa2acc2671e91146e4c5823289d70b544c744259dc60cf458d43e38abe17da1bac6090bf90dae3358ae28413146c56e4135822604840488558818f11cc270820902a21eac3d780b10f121e0406383e3084a157c08584730c8629ec169836b08a2113409a80b906e910960a880c70f560f8c058867287c7031c3d787890f5602c410484cf02a211cc212855f07c6304c57582d3025e04141b584511e75109606387ad1afe133c0a8847307c6304c5758ae71af60b4c2dd8ae3025e1514256832d0d6a187c21a40c78412011c0a884eb099e031c21287ab0162190c539865d06d209bc06f842708fa3b8c27cc0ff06921f9403444eb8f5e1e043c48209099e054423983e3182613ac6e189b889d7187c311869b15c50f8e0a880c684b3059c78d420988e61384023826f01be133c0a887ab0162082412c84eb1a9e04bc08883e30e1a05443d580b10a3608221f1c26f01be197477f80e307c6146c169848709f233d409744eb84de037c0718087011a197477f851b090e361477384ea8a37190c53642598f5602c4137851a84130824023815104b2133c609889084131eac058804704de0544104866d0ce71be416986728e1b019c6c246f98c8629ea339c7e10c8629da336c7ab0162146e2678689018e146c212866b8c8629ca212c689096e1eb43e187ab084a188c1ac8b170d420cb43ed451b81be133c213869b08fa3b8c3798e7f0c3e03fc1a488ad0e8e197415487e51b450826023826f01be038c2678151041209646098ae715ba2bac3f78d8500ce19aa1f1cb1b1192231c28d42098f5a133c1f1825918262b8c5738add0826082212cc26f01be038c043808d04b219ae44a88930a362b722f6c0651b09146e6c284eb80ca009a1f1c6f30e062b72122c2d11d19082625987c31afe11cc311835907c20cb41548f3f07c5011e104804708e60914248826305c207043c5861f079607e40ff82490d3635b44ef43cb84c611cc17081c1092207ec10084e10493193406a87ab0f5e02c43a887891cbe04ec124866d0562012c2a387370ec10916104804702a211cc270824508e61eac3d780b10f12397c44080d313710dae332861f0ee601da122c473048a2cd43358d6c848b133c6bd8b431cde1eac05887f702260daa104c151008e08241228d7b079613ac16984730b8e1dcc74685450c3e041419684e10f561eb43d780b11afe1e2426b81370a2210d437c44eb808e25ca21ac4b30869135e16e844a89830ebc3cc8402879709140a88d7b008e082454d8ab31ada1eac05881a8848b05440238209048a0814553814d15b5091655d8ab715361a2403b82d11d1a091430f86230d362aca122c4731cde1eb43e187af096e1a842cf8545065a3a2c1ac8aad0de62aca104c4cf182602444b98076808f011c0c5c2d30fc104261d7840907c9011e0a88473008e114432681091576130427087ab0162187409d41098c9a114432384cf08e604cc73787ab016204240a6818b140616fc04882d11d1a041425584ad026e0f944d982d71c15062e08982bd1d1a19340fc89ee82131eac058864d0796034e08982bd1d1a01da023c151099e11cc02380d30212062c13182e103821e2c12282a90c3e082434d82371e2216fc0488e8d02ea05cc255854507ca104c1a8418b9556130408582dd0c6d042655d84bf15d5034e02384cf02260af46098e8d1e22044c0a88abb0d2e034c59c8d6d0f5602c41d68a7a81a7133c213851b1dc5011e0a885ed077611cc26b84b71cde1eac3d687af016235fc3c4804709d60534248887510e219cc5518d6b06b2188c01a866904ce1c6406980d1018a1c340c58109012e0c1409c4673892205342398e6f0f5e1e2434d86f30c3e2a743328565135513ae2398e6f0f5e1e043c487ab0f1a02c42f683bb09ae1d6c06a86731cbe2b8c771869b0de60cb430f84eb0cd2097c39d8ae11b560d54701872a8eb711cc73787ab01620f2e54d81a98c86293a063c09100ed011e2398e6f0f5e1e24267828102260af46098e8d008e12440d480c70cd2188c50340c7892211cc73787af0f121eb46bf84b704ce1d6c0688a071ad60d6431187df018e00d433283cb018a1474389872d1ac20c1c3a38687095e2ee45df822917351f7e13384731cde1ebc3c487ad1afe12dc6b583590c46031c01a8665018a1474389872d1ac20c1c6928cff045234fa3adc2670bda0eec26b86f90e3311cc73787af0f121eb46bf87ab0c461f7a0d4c113099e06a2023c15108e639bc3d580b10bda0eec26b804701aa19cc1b886ff875a29ca1b8c113099e0dae60981a9884e3b8c1e68e28808f133c609808d010e020415e809308e639bc3db870b0f5e1e243d68d7f0f5612dc43f887d10f221ec013804701ba0dc45598d6b06b2188c01a86690cca06a406880c50e1a1bfc0c5875b012e264413441a990f621fc08980b10bda133c1dd84d706d606a42b28719155a0cfc558437190f621fc08987810f12133c239847d1dc61a6c3798347065a187c5568ab10cd2) (q (ReplayFast.packedGroup 6 0x1a5c1b182490ca2122415e827d04b215ca124c4b7068e011c38184b7099e044c34b81c109320dc456782490f5602c41d68a8c838317940e04499888a0b841718a5a868f1a5c0a88133068e194436b87f51c6a1ba42f085e5030e02bc16b844514e22724558809d02f6311a1a3c151008e0d1c3818ab8868f011c0a884cf02261a5c1b180d5068e2cdc6b683fd8f5602c41d68a78868f044c267842f0de60d1c1fe8b1889270d5c3be447b8b7e0f9a19fc44503ae0cfc3d586f31d222d5a124cd6d1cde23d44798b6508e20922228ce911699111622284de8583044c1608e8c889735b4222c1d70f550ff604f847109b60d5c3d5877d0f1a1eea1f7c3ad07cb2f3c26f43e186560c9c1f3434791862cdc1a38b2e87bf02ec60c43cb8dae1ba20aec0a502b90f063bb8e6e86eb1ecc1f7436b8e1e35b219fc4b709662dca146c47b1829092619f834716a5082600e8023065202a41fe41d78f1a02c404f813b0272113c6c441c1875e10243cc8dda8353020479e4047826e075c0d482d309a2011c12484870382038c06f826f1dce09646c2806500ce368c01380851e210706146869d08e6082425a84dd0f5607040ff80b10c862652146cd7b0d3a11cc1e084b509ba070422242498796092423984b509ba1eac05882dd021604e43e5844f0c8607fc4cd828d1af62682124c3cb07be1a7423984b509ba07041f087ad1afe1d943d580b10d160b4c268837507ca0cbc124849506d604e21f2c64915e207f4530437585a609bc12c8d7b0d16228c2d5837487c31a2c43b88730b5610421efc44b05ae1a2c32e86c70da20f7a1e5c3cb1af611cc1f084b309c21eac0588643150d0f8623984dd0f5607fc058864313390f2e169820904de0964345889d0b56081457d42099af6082425983ca84131a2c10488db11b216aa1e5c69d08e613740e081ff135d0f0657b8a9f038235b2146c32f05190dae747828d9ada1ebc3c084731e89092638f8f170781075e0d48137008e0b4c34881d70e06044c7688ee50b561a741248473096a13740e081ff08ed09261048d6d03822b240fe8a5284132b141e58b5a838311cc13182e1038207e412441d782260b4c26886411c3e38620d4c151026e0b4c268804708e6075c6bd83e50352038c32e80df04de3bfc1f08209090e3614773828c841313643c98473096a13743d787810f5a1d943d580b10d160b4c26884930d6a167c1b5820908a20cbc05d83c48927187c1b5871d04110f86137865d01be3bfc6bd868b07c216ac2438ee6835305440eb8473008e04dc1f284b509ba1eac05881a887cb35ec58f8d6d0f5602c41f243e1896a1a2c36887c70fd6126438443a38aea0f820ebc151026e0b4c023847309b2044c3488ee51da235ec38185ab0f26075c25a84dd0f5602c41d184c3075a2662228c32f12f90e8e0fe8a4e83af2c7c6b687ab016211420aec2e3027505361748a9a826f011c0a88137029a0e8c23984910e06075c25a84dd0f5602c4321815c83af1c0c57e864303ae02c43778b5e892307fc4d4448d896a113670d8642874707e430e84731516297425a826303821374124c1ff0491053609b83a303f205340ff8996888b07fc4d543a38e0604dc34b81f908e639bc3d787890f5a1d943d5878d01621244529848d14ae0d643118dcf065a2944243899504ce15643348511088a29642268e390aba1fc452a413788e604dc3d580b1074629ec1d6864315761c0c57543a388e604dc3d580b10f5a124c1f281a903ae0dac3338a5f03ea26e20d4c3a31cbe06a21d1c3a31535124e381869708e604dc3d787890f5a1d943d5878d01621364228848d09f20d643118dcf065a124c3348511088a1134326855d1c722ab455884870fe226b42b0879289f31bfc559449389260eb413289988927293c0fa89ac891b044c21384cb1dc6304c257832d01022dd2228ca6f075a2aba1f2ca6f0c862b7a1f0c56f0a2d075e13780df109e3d4a09bce6f09ba12d4593413581ba03fa063c9d50cba0be434b81351c61021e2e381d6808f11cc2708087026e011c16980c708a20f842598047018e1eac05887ad1afe021c09b82d308e60f942e387730f9e1512228c7ab01623a341f2c643040a27f21f0c047018e1eac05887cb0f5e1e2409b8d7b05a60f843b9861f0a22099c32189a087c31eac058864313f1011e04380470e06031c1efc20503f2299a1bac205160d0d8e2148a04826f021c0638137029a264a19bc643140104de0238703026e031c04387e2826f011c063836308e639bc3d787890f5a35fc3d580b1096e198402384f902a2021c26c86f10e06197406383bb06ea3a3408284ad0d8e0b5c09c813708a203441ef862306b23c2c2888665006a0314133851d0e2e1dec19b855f13810f7e04e8a6286eb011c04387030317286c0fe89f0810f062c063804708e60f946b687ab0162021c08582dd029a190c74b8139012a2a3c2f283de810f011c06383e51ada1eb46bf84f901be19741378eff099e11cc1b1808706ea0c9c19684350c3e08e429f80431b360d440488e8d090e36146d184a70fc90dd62a28374810f1c0c23985bf010e188c50f43638e060b441b143758e063a341b1c1f913e1021e6b687ad0f861c0c2cf85bf010e0aa42468a1e810f16fc2cf8d6d0f5a1f0c6bf87ab0966037c32e826f1dfe1c0c0718375010e) (ReplayFast.packedGroup 6 0xb8416e8aa88253044c096404d9cce1b8436e848302a6375426286d90d7a04a4093810d05a2013403b46bd9cce1b8436e848302a6375436c86cf0e2e11b406e80fb1dfa01541c5804d00ee0b442038bcb083a129c25584030d7a1c52026c1ff009a081448c47178906054c73386dd0dc21c646ea86d9098a054c38b8f1105a23c245e58ef5021e07fc02687ff1002009a026c153040a01344f5471782a6136403b82d11e12101c5e587170e361c74027820316811c761018b228e37274402789c68e3302141b344d789ae1c6449f82db12611c6616c82df12651c5e0868811101e360a38ac0dd0fa101e603c810d01551c3e52f893505ce293a386c0df01b60bfa274c0d913050a564fd8153098a1c344fe848309d21b8414a470d8906131436e84e88e13037c13c8da11bba188422c8b6c8a3b121c07c80fd024e04ac033851c8bfb11f47718bf5099603e407e8127007a14720a0ca2f1b062fd208bc117028106ce01382550365085619782148bbf177c7134425884a14bc3c3426b84d61d542fe40f581ea03b423443c187821fe20a1c2c7029604340a1812a8dff053c06d8d9d08b203f237cc1490dd5017602e81888def10ac23446ef818e041a36cc6d91ccd1b3e2418d968d4f036c342c27d17f504de09b804c8b6f16dc28b46738fce1d3a337c089011e009a336c6510d9519ae68e844118220f6c23c8e46833710a421584a3094a066a324c637198e0a0c1488c9c8c6f0a0c1438c9e8c6318c472e8c3c8c6307ac0f28c2e8c3b006400880688bfb185410745f78a5200cc6b045e9832235821f8c7390e8206c60c080070361039e07383f1095a051a098c2cb012204c22edc2f51d05174e0288e56822b04540a045bb82a239c2062c0bf0189120624085b19ca2108a2d5cc0706da34e22cec53b1c8d120624284810845166e0ff820314ed162e2f985f51ab9017e02d805e8a371e2444045118a22146a0f9c12503e627ea204c4cf075e1024337457780f606fa2b9c0db0c423774163838b00723844722457193f627fc1e4891e8ab311cc270427382a209cc6f643499dc611f40a884cb058e3bec13c862102560d2407e851d895a043c4c1430b9c1e3bd418587488a3731d40d28c7c8a2306840ce8cbe89f3386c1d643f18cba1b320e0c48b0f5607041f843f383ae0fcc3d5848e89b71a5c3624451849e0612212c27f0d09104616c8d6687930d9c1e48dd914010f261b380471092211c16386211bba09e401c83c913f211f45fa80fd01ba360a1e4c36705d227bc25b864d0c4604941328c1686cf3c4403b43258a3608d2174c2c71ac90a5610280768273042c16e8138848b037c32a8294812f0ba4122809706e235b426784510d161c6c3678a3d0b8e0b54359409786ce0c9412282e907761eac0588643012e3804547429584ee3bfa04bc10b05ba1eac0588139012e190c3d687c305290c961b3824502a20ba41e487ab1ada0c921e4c0b10c8629c21b3c0c7048a227c450815115c20ba433f820516010916122836705ba13021b3c4c105d2031c16b876706ce35b426f8e91096e2bd43798b0a86cf031c17482450ca21eac12482d70916175436684ad0952129436b848906ce104406f82771dfe3b9c1e484db0d2618ec34143678dae0b5c24484cf0822037c1b386b888230b84208424589820ba40a882d70ece09146b684df1d2212dc2128b38848b0ba416b86510f56122c2ea86cd095a054412243678ca2122413b825d01fe014c2ab8366848b091403b44db8aee15c4349432596521c6c3798b311d262c4214ac10b0eba12dc34482ab1de61a9c14a858b064a1d040d8448f827604e4223871489171e3405889b687e71c843f6879108860fca1f8c4df09c2122c1f84371896e137a124c09f01621e340eb82d704921b2a174c04705d20dc46b68b650de63a445a5437186e2011c3d580b10c862a32174c4c106e2054402382dd05d229e21b8c151018e011c5748b03013e13e40eb87ab1ada2c243798af309b60dc4247813889f30b8c53444c183ae11163d58444892b044c77c443588d610d2249c47312ed11b62438ef6887f17fc42643fd8b363c721d8c4751b850856236821486e311c404f849281a70ec42ce40c781a60ff421f80c706e110fe1618691099e1b3c35985c71e210dc61fe80d31dca044c34882c31da2133c0238495087e10ac1b885e90ba616c43b44371899e044c0698691008e0ff424a843f08be1e7416187e1040a2b645b780d509660dc224ac2c30fc21e7410284948933027c04e8a8c892b2b645b78b6905c2112a1fec0d302a2011c24a80c707f912561618691099e1b3c35985c700ed0ff655c83fd0929111604f844509c2123c245844302721bdc6d243f1888e0fc224acd6d1d222cdc3798b188383123c26f40d3892a034c0e0899287e3027c31883f088a311443798b66892b034c0a881c1168607f453d43718d2e38c416b837081a71c0c0698205096e12541f781c1058227f224ac0d3038208140fc8a5886e3130404a8ea109bd034e0a880d2867f027c22284df05ae1eac36680b10f1a09262ea8e5483831a5c0a88113099e011c0e08249067e194436b87f50baa0d1c1b881f9151d0cfe26781130d2e07045b58b45067e0b8c54c4371868e29c40fa89c8868f1b1c16b809f0bb6111c2218e33092a288a124c4cf0226))))) (q (q (q (ReplayFast.packedGroup 6 0x1eb2006c04d0019018e20a8152801b1b640678157001a234c4678063102a033c4698ee111aa0aac34483270e8e187c31183231199018e23981f6801b018c3aa815707761b64067841b08e239dc3d5878d0682175471087b70ede1eb43e184b5074e0d5c00682350d120aac35280990c3e08d431180951b4a1044193809b01ce0306191881a81370c9c1918884801b11c473b87ab0f1a38840068099814221aa006c327063e144c01284711cee1eac3c68e21013602641ab83a71b4a0d042ea87b70ede1ebc25a828109aa1a2c3688bc11a961b2478783ed06620b5c10e8d2b02be0a240608309001a098c06b475582ae018c36c80cf004600743ad841b1d221eb43e1875511c63b8436888170156027c63047558d120aac25b87550d491d6e36c847b03f221223aac61f064e2384311832311b5018e03188dd08f6214a031c0cf0776106c47e80170a12140400e8581107a01a42b2806318191b661f28837019e23140ab88110db2013445e46d988520ca426086d905ce1ebc43f87811db61f5424388ae8e13188c45c46d9864e35b477188b881cf0bf4073447b899e0c9c195809108f5051e05681468d7b0b3c3f0466d88d6360231bccc70c6e32b2222ce73130108d6050886e819f033c163823487cb036c2224235819e0f94336815104fe0a0401285130476087407c8233046a3b1c33b82c48cdb3ba406744458046007438440cf87ca01340678157088a1cac4084445917a0b9c26043e58912033c214832907ca3b6c43f43e589120134214832907ca3b6c16b8157002e0094011801d088a221a1f2c157009a1af44438017004a008c00e83e50382175436d866c888b13041f2c7631011033e36c80cf04c307fc41e40cf8e5609840678e011049033e16e81571dde033c3e580b10889098677780cf065210a42448edb0556005c0128023003a0f9440482d906e21edc3b7830904c220021f2c4b707ca1f2a395c0db1ddd12c60858924889b07ec432431b8d2e1314089836286331f0c3ca415782ae01344734157864e3b8c472815711da3b847728819089a22820abc31911d60c9c77188e502ae22d43118137103205247078157116a04dc40c82fb1312228444182ab0d12193413184b086330c9c77188e502ae22d4214832909123bbc76d80cf01b6220c40c82e11ada1eac058872b0275055e0ab8319142223b218cc75110760c6447588e50c461a7428985010c8a05440ab82b90226143c284812b099e235c18d88e90b9215f42d08d548ea30c9c771415782ae0c6439dc51305d2009410e82c9858e0c9c28982791dc60c920abc2c902ae239a164c2c905d2220c45085db1d061a2c36a881905ae377c085892511c91c26056870886330c643ba88a086330b1c13d873b1032052c36d82f506311cee0aa88e7087a2394226c4b308d61134431472b813a218a392c5b9103d1c6e05b8c548dff02dc5e145bb97aa2f5c1438bda86cf09e438d433797de065c67b42ed83f20a52139c273125e0bb403b82790dfe1b7c5128a4a85db07e4500427384e601345248d6d0f5602c43958337143e0d9c17686bc86cf1cdc500433784e601345248d6d066e1eaa139c04d1492290c213847d06ce24bc39d8a3b0f8a1eac058878d0ea2287c1398a3f013e0e9c6d283550b7601dc3928edb141d09ce1b3892f009a292439d8a3b0f8a1eac0588a4308fa09cc519835b084e3b6c3954751809a29241b3892f0e7628ec3e287ab0f1a02c45218273146611f4213810b1cbe261c5078a3f06b63b6a39dca4304e61bcc519433781620cda1b3c739148509ce0268a491d221eac0588739125e0d9c13985bb145a283a39cc4cb0d3611f40a4810d1c7e1d22395c72b141d1cde0fc80768e570eb4500471f81b61c2238ec26d1ba513e625a84f88e370b1c12c471998e2068464746a7833e31c225cc24f1d71085603184b9042917e629685f90b951a161e98d6889ef11a41298e68806b00d427b4673817e3b2a31ec041069e25fc218433b886600c46c5833a89df10cc01a80bf09dd04de34e81368a1b1934131850d081d054e0a986ce89a70164056445389a226fa208c26308210fb626983ed1be6114a2a8c6511c690a3631e828c8a3b0344135446f891209f407f43b186d20cbc6118c4f19c50d262a7857e86670b8c78c430f821a05246f1430b82921a9a098c1311369050629a85c8826304c40ff8ab6826304c4564814115ae1c6c187894882830504569813115920ccc560832f09b2108c0a88ce306163c52199c48702a211b4185812714160214045833301b23b4a185c2cb141505060988ac902a2222444584cb08fa26d418589490e3613641a4846d058e05021a4cac1084619cc0318bde8263222444581310de60d22098c4cf02a22b4c098894907622b6c0ab8ad71ada1eac05885510e310ec61d8804d15ad0ec6569868515b211bc31184cf02a222244458e6f0f5e1e243c08279058e147456083b113691a160a88889111618841638685011a03743e64131826215ce0a885728263133c098410188b6040238dcad702aa013c56c4719954e190c52c4129899e04a238bc533117d002e7358e6c800f002c003823f041e148e27a8182836315242c781ef036113ce3998da91b2613cc29141ed9a3e07b4688470982920e2a35bc1871d721ada36ec047009d1af60a88708825b) (q (ReplayFast.packedGroup 6 0x97c230817904ba064425384a5085610b415482a5043a2e8c141820b041a0024291429b807210a4216807109750a56272842285130a7414d40a981520a2400685e5052a217417a86df0d96119c6ca429583fe20b2054c00d05120cac194801d8046007405485e5080502d631180b4851321a4101882c84c3098446081fd10b9098610281f910d1090e03883f909a508d628c854309e21e8c2b4420989ae1c3a0fbc3c9052904ce01b813283af149c27741c18ca210920dfc4b50cd90086011802080df0714037418d8b2217e20bdc3b50bbd00d6293803482af0cac0ab415f839a39f203ec07d1e8d05762cc8ef0804300843914157841200320aaccc5032a325a0a3c4cf099610c2099c52b0bce05ba094c48309121bc208cc041005a0f6c732841681ab07740368eba819f131c21d40b399e217c42f98cee815702ac64981df190102ae0f281db1949027e4b1895b0c46258203ccd7108ce358a006c079001a051c06a80b302a2007409980230156055c04f8e4118821b7c20f4079819e0034059807901aa013c0a388dc81ab0c6c00640cf819e02cc03c811901aa02cc03c8661019e1364378800d008e04a420f8cec823301dc09b885681ab01e4067800d016604cc0ab850f0a26008c2848501003a011c055809f188230ec3018f4d031a18c4436813710b9033e772800d80f2033c00686d50cc21cea006c00d112a02cc0ab804d114a13041718858819f00340678e671149033e03c80b3008e02cc0998157004600740af40b387ca02ca060c0cf119902ce006880d01aa02cc40e8119001a20340128017003a008c0aa880900f211cc25b84dd0f5e1e24060815d10210306326832704c63cc4207861f0181057636f82ef04f20ad418b4155801a203403c84011dca198419385130a023b8c3224119823201e4006880d10421984193850f0a26140477181471dca206c2e48261104a19146af411982ae02cc40e882100f200344068661064e3b8c40d84b31ada1eb43b281471dca205c13086f1074e0f1c15c80811d31035677288248167003418d880c80f301e411a800d01aa203203cc079063602cc08c8079001a055444a40b382323b7403c800d01660c6c43b40b38166003406a885881670074284818d004608d405982e1060200340ab80a501aa0bfc622817b1065035618d8079846a01e408c800d02ae22940df82f910ce207444380d5014a1dd445e86970ca2051c46e83a702ba1c843c88f1311f61b5c71941bf80f2003445281190ca2143c28485511c621b5c2f5407983ae04640068157046a090c0df807903ee175414481c110190a262ea81570ca21b5c71a82d707e6205c4128e4b0f660dc20fbc1f7049220320fbc1f70493194436b84da83ef194436b82490f5607da0dfc243003a008c05584d9001a055c164841b0af206fc14442fb8f6e1c2c05e41bf8dc60c9c2f18ee5114635b43d5848b0baa06fc42542c9864e178c5148289013e3164772889d11460cbc44c42899dca2032121c44509b2107c00e80230156055c006850f0a02172412186510d2e01e462e82891042237c25a833e8513098426081c105ae3d0a130c8170b422092121c5010a1e172444e88ab101a229c04f85a118b908d6395811880f3027c03c41d78232051c0ab800d046a098444c81f70f5612142898509004a008c00e872b1dce02ac406821d10ee063404f81d7012e3b641218c2e84c313641b48421001a229c0ab8023003a21640568e7318bd08d6006847b109507de19383711ada22ac2f188a283db194436b8e36828f1a5c195842902261a3208cc00d1152055c19381191046013447e8ee311ea35b43d5848b03ae0ee444682eb10d5046600688a901b60464011801d05f6051a0dfc5bd0c19057e055809f1881054e0af855f02a5057e4688561107104e64788623120d033e31188d4801b003406781510502144c01282e9043a1a3c16440e788a6134400b84290d7a1a2c717862080f30284403400d80f2003436c8205009a23ea03cc00d00f21b640ab847307ca039a006c00d08520ca404c800d0db204e474a8260827301e436c813902be1db43bb855882bf10440ff8f1108a6211209cc1ff105d02662438eda80f3033c36c81ff1081003604c80790019026e40e804f11b901e626483270c821102006c04d001a01e420c86d90132026c067850b064e04e446888f111be0cbc6a481538aca20fa09cc04d001a01e420c86d90132026c067850b02ae04e42eb885f064e157c6a48861065e219209cc0cf0832142c09c855f1ce6354209cc419119e23344658d6d0f561e340ab8e4b0502143c0118509003a06fc42f85eb05b63c4c0f68d45102a0bf40c6407981323b8436c800d009a026404d815700f2124c073c1f701af081441040798132133402680cf001a142c5f58ee10d1620741b18157003a01e4210809f18b5026e067815711fa23d46b687ab01623b844118139014a21aa04cc04d019e003428586d90de21d4404c809b11a6242442a80d70ac6210206bc2ab05a2350a04dc5130a020134067800d0de21d44322850b01362fac47f8eeb11dd026e2898501009a033c36c800d0de21d4404c86450a160c9c04d88d511ee157c6a68d5b086631ba04dc0cf0db2003402687510132124c25b84dd0f5a1f0c60786230899026648088fb120e23c46b686230632) (ReplayFast.packedGroup 6 0xf41d0403583be163c00485f30a861d043d085d8805f19cc06481ac80531cf43a686728013077c7554005884e00145cc8029005e0024763838f0392072c118822517562e0c5d88bb517120cec5d1400980522e240048bab175e00145cc842708be1154118822b176a2e943418433034a198c4f04009800a2e640178427001100be0148005173200bc1158ba4805f097c22a846101fd00a60668ba7000a2e6425384a5084e2e24014802f060e0aac5d28221045e0a9c5da869f176207340168a1708662eaa017c0290d3a00d40028b99019a00fc5d38161094610ac2148427085a11740af8bb10d3e01dc5da8bb702ea08bc1148645174a012c33b8baf034a17d44e786ed010a0244013805300b22eb40178b2d083500a601a80cd174e00145cc8161094a126c0658bb1018a2e94183807702ea00a435a86b30452012c0998baf034a17d44e78089005e2de402489c481132ebc2fa8005173200fc0b08429084e10b422e845500a6009c034808906d234cc1cc82350c062eca099c43f0aa6066a014c005173205844e981a5032a068c5d78b9f16f20a6c0148b84818b2e240658005173208845d184a5045e2ed424d86b504e6033400280c51731032e066800502be2e6201ac005173203340af8b89000a2e6401a8229176a032c099813f175610cc0668161094a109c230849b08aa1ad407f8f01029e0a6c4ba8b85013a2a4a09fc0051732033421383b307a62eb2004c0091b5904ce5da80cd000a2e645d3869f02be2ec201acba717120c040658ba5174600d411e82831b821e92065c0cd000a2e64252849b044208bc5d18bb502be1ad45d380cd000a2e640af8bb10d3e09cc062c42703ae2eac04883b2806b2e3401a8ba880972e945d1845f08c22e7c12d8195047e26b2017c42708ba11541cf83a107a60eca003c51f0326151c2b44005800e00140178ba4800f2eb45bc800701722e12003cb79018a001c5d780cb0c020da40258a2681972de406280070172032c5c240c596f2031405d8b82818b2de40cf80b9170a012c0628baf0266032c3008e4c81972ebc5bc802b033e05ac39387331766048406540c5833e00ac0b580b9170a1cc43cf87270e66147c7548bb304862e7c2a3815b03fa15a2003c00702d2012406281d282670eec1e98133175504860f28704819718445cf404b975a012c5db40c5884e0da41b68bab07a22772025c4e517190126213804a8067093c759402f81e22e32003c005174a001c017822d176900be2948007000a2e94017821f0342063c0cf8ba317122ebc5cf8b790c2a00cc05f8ebd02e208ec315402f8a5200145d2816d0e5a1c4c5c48033005e087c5d1402f818a2e22003c0071d922eba003c007173e063c0924007974e00145d28125033e2de475e824f17520c0c1368076800b00145cf802f000d00d61888bb6805f00a43088b84805302dc05c8b8316f22eb401c80531d81001e0ce8029174e0c1c0b48baf0a3e05b43948745000e2ec40e885f500ee081c5db802f170a2e345d68311029e2ea441481e9176500be0f38b8d06222ea2003cb8d00922de40ce8baf0a3e05b4398879f0e0200bc0248b7900522ebc0b48bab000e073c7644007800a2e7c0b1829b171200d41b48bad07ae001c5db4035833a147c0b6872f07ba00145cf8163085610a470b803517662ed42aa87a880932ebc0ce802902d2109c0928049039e0db40168baa80532e34090802880970da41b68bab048e2eb2024c005173e385c05c8bb31d3e2e12014c19d000a2e7c5c180290196154c0b18169085610a409281d30a5a1c942bf8395175900de3048422805f002401e84270d5e27cc1a88bb5077614dc3318bb10bea16942b34029975e0b44764400987122eb2003c4a308ba139420d8b2d0845001621380050a56149428f8bab17622ebc016838f01962e0a002c029000e08fc5d18005085608ec216821d052e2e9c140872d0b5236d2003c007170600a439381770e6600140c8800916f20124756817d0a922ecc01781e3170900be5d6802f1051002601b817f02fa13d4004804b041e2e145d18167053500de0f18b850a0e00be09f8b8c800f064400280290e4e1ccc0bb872f005e2eac01b81590e5a1c4c00382a901020336253849b025d001e5d38b8d06420c345c48007044e2ed421980cc800f05e412f845f08c2096c5d1823f000e02fc3d286fd0502012c2c48b84805f00bc5c181830e621e7c0028191084e2eb405d8b79071e0e244f98baf0d5e0f442a38bb51762198c2b38bb70bde1b045d94183807a032e05d8b78805f1cc43cf8191175a0104213868507a62ebc699834d0a8e2ed41b486630ad500a60148191084e00ba002c191084e001439a8729019600be295852517562ec4016802f1705032e00287350e5200a62f48033171100165d482410322109c00281770e4e00a47098183175e13b42f4803700562eac1c78b78805306442138001009217a46c38b790a562ebc1c78baa800b2ea41208191000a07840bf400584162e9c5d48241032213b427a80291746083c0658005001217a40be872d05b61d6413440298a8e2ebc5d481f11766090422f825f08c205e412e8191085610b40b3821d044e0afc15d8b89176a06342fb8bb10e5e0f7401481e102f900a6213804b00922e145bc838f05362eac5c183bf0051082e5d4824108be))) (q (ReplayFast.packedGroup 6 0x81452240d186320c24168820101a209cc36b843d057a194418082a9039609f46d781d313ea187c4d98687039a11ac2388aec839712dc36b8651055207cc0bc825f1b5e187c60781cb045907ce1688803100a19fa068c2d104e60c6406882bd05a2286c16882bd03f627c2068c319040207cc16882a90266034412e420186160c22068c4b702f2042c16e868917fe0804058875d0f96302c149844701a209ac1164309863207cc16881e0841b07fc1064015802a005c33f42fd8c3e08b20e6c4b7039908b625b822c842f18bc10b422d878239620f9c319045a013416881f2858f0bf4707422d858e0b4413984b705a201dc09b82bd0fba1eb43e1822d12460c84607422d8fba1edc3b787ad0f860b4403b82bd0552383c0a480db05ae0bf4116830904c6280c0518a068643187c311869b124d08b6265822c863f09bc06f806701fd0c6e72f8130844f089c5e341cb83961fca18cc2c71a9d0c5e13b868084570d0c115431586d21602129c0851b06398a128c25104a50c4e1eb8422838f071c18941159a76300c1b68d3681c3038408a431380ea32d20adc1db02b50c460ca81991a61063675c818c85231804148430d86d2108a148c54d05210bee25087a685f30f341ec42f586be395a02bc0571cad0bce77e840d0ba50b7e07980eb08d1091e12381f50b35091e12389ce83bb38541c54073824601cc004411d823a31240ed8c42823b077408e40838106300a12dc2df186d03a6074825a85e3024476642eb9a1e34242198c6a85130fd4144857685cb01a4244871483cb2efc5dd8433171506c66d481b0824304840f28dca85bf02e45ed42d9921a268c4cf844b134106360c681df03ba314a15bc05300720ada164c2c917de069c68042c98342067c60242c5866e067c0c78bf2857f0fac1b4841c85770da41a741819c9e3aa2041c0b918a10026091811f095d001e0358009010500060d081db0a3e151c00387bd0f7e1ccc394818100023582129c25308d10ade077806907020e4c27b42b583b6151c2b4879f07e10abe279872702dd0a960788126853b14dc723429b86d2106a14bc5e504910a461fc8698851f16ac6a1428b8e96279a004cdb3001109fe5718ae90c462baa136c9a303fa2792115c40d04560e42112c225129909a6102825d83f227f2123c1f91349091677284bc82db05b41ff40cb8a5e032a0e0c6db0381090e02c84508043006401040cf88fa033a120c0410d0905ee206817a847b17842ee85e5001a145a11dc42f076108d65e480b90dfd08b66f4822d1bd508c632f822b88c619647164227816e2f32112c2df1279087e24c893b014225c2107c0b718ad083628e82928417197c48240e586520cac072420983f21242103c5e51dad07c65be87c483df1954138868283d7109c21c8dcc83d305cc119405d88d2155c02e41e784be1e5a0f1c5c51d4907860fc89fe83af3194664843319a1074e1228edd0cfd0076195801c839b1f5c73741cb888e1aa20e4c95505b225320c9c5ad0b6d052e3838f30828b14cc29e868281cb100c006408f811e1c42053c3d303b1002e0e48b59014e25bc0c98b1f01ca2bdc3ba8b5d008e064c58f80e515ee002c053896f01ca2bdc3818a8705d62b12072c193163e03945ae86db04fe28d40a1c15105890396053896f03262c7c0728b5f03922d643ee87ab0162397c1748ac481cb064c6ec8b1e814f072c0a580a71e1228d2053c8db0df22bdc0e482f1158a23640a186df05ea04340a581451b2a03840728027014e2a1c20f82e519ad072e0c98b1e8393399c0c986e1163d06ee3698e66832707e4543418d9a2e07ac624416d86520cac1fd800c823b078c681407981720f7a037c4fb0efd002e177800b19b628443ba806f18f201e409282b70376331c18a86e10dbe097c08e8cd90bea27b44f289eb0d3e1f7423987af0f1219a432682f302610476177806f18f201e409281bb0dbe0adc663800b19b60c04140811d0a6214bc66a8cdf02de1a7c2e84079831e06840cf8cd919123ac45ee406f85de3744177806f06263382037c2ef198e002c66d8301050201bc1178cde80df1a7c15787610e9a088463386731959002e177806f056e01e463c81c5039a002a03cc1bb0dbe0bbc03c8cd90a5a04763ba82ef0afa0a3c32d8e3080f30bbc03782b7198e068428f8301050205b2037c2ef1726284434b8ce10dbe173c0378597023a0f5466b406f85de01bc63c8a1119c21b7c64f80790b2206342e58cd909f614dc2f58cd5039232240c9816f0e4e335c27983f91871072617786970e3a1ada03cc2ef19c21b843ba869700f101be1778ce10dbe1b8450887750d2e14e403785cb193e164403ccf4d00f233742b881ef0d6e32220ddc2ef19c106e607e80d9101505b61a9816c835b08cc405812b003612520b5c6370c9205ac1428c98832303742f641838346067c67e417f81b6052407d417d85f635b2096c12d12960b644a9411d83761fec0dc811d095d053626b8209029a0b94175894e829b05344a0417982160b74316830882e3122413e8df082d7192465541699a6a349c1488d18803b0ca400e800c82b31d0c350414f802601a209fc2dd05c22aaa099c2051255032e2158427051503262528f40818b14146cc4089872a1612025c04b0342067c5c0404b96ee069c5ce4049884e117422a87c913ba) (q (ReplayFast.packedGroup 6 0x188c0df88af0b4e007400a80a91192009446288b90c46001c45985130a02191428785c90de236ec460401782920972003c00d065236ac2878501003a04142e5859f0776009400b832b099e02440998275000e00c409289008063144c0128501003a1914284857b002a1bc40a98d5a800f140428480250af6005400e86f101ae04e400683270a1e10a404c81f3024a11cc04d80c11a863534616803109ba1ec43e983e30baa001c0728d210512351c1818709119104e600e84b3096e23da092c025002a08144624105824a004a073c4090025035e00a88bd015307e4054409b803a157c0604099803a009409c8900803b0074368868b08520cac26884af020a3b8477281bb01ce004c04c81450135026606b80a901321eac05886430666225204cc0250ab235b447a401d803a13ac009401d83763b8404d8ee50286007404c4143804a238447a88a9104611ac24680a881333b84073809901af035c408409983763b8404d868b1dca039c02384290652055c21181430132102a0a1c2d70d8e19740a6409b804a026c47e40e781ce176c36a81430a1e140416789030b9a055c1eb8620828b171c092c091024904ce00683270656133c0488de0824b133c1f040c783e6031a086c2d50025031e0ea801280ef0cec26f40258e56007413080158286004e0f980c704e6009403b8015021a05245fa82cd0026188c18581e08027004c00a8149021a2fd41668d6d0f5a1f0c37580c704e612dc0128077181e06b2083c47302961f72063c30f002900961b78015804a1c0c09280150026041c5068025028a031c51c81330f89051600a8125141a041c012811300262fd41668d6d02671eac05881b8824b041c01281251e3e01da092c013008e044c09b82d0820f009434b8771002a24b44908f1f00ee041c13982450265041e00984730fba0c840a54025802a004c0a28025125a248423981070f5e1e240c58273064237dc092418b804a201440184bd125608146ec8076804b00540a2818b020e1eac0588025140606e61d681f6804b00540a2818b004a041a0c5c013143a28340858e5f05ce02c449287ab059a1f147488a390de628c20a2c01505d201dc0f0814505d201dc00a8013008e04dc6fa8273059a378c6b681050f5602c419981f6828b0ba40e98076820f156400940258f5602c432181f6802b041c0c581b9002610f41668d6d0f5602c4328848904fa09640a28269040a09ec33f8015004a36e4149427b8636286a134c27d04b2201433f81328373062c34b87710371074e0e9891e828b18ec0a28238837306e40e9c3010e6d06e6054867f04d1041e083818b837201da083c18b002610f41668d6d0f5a1f0c083418b8e06074c0c542798b3a049a13bcb7b1cdd07be26581c183e604aa0d6c73713e106a60f98cd282e313444ea81a91ae505460f98e108027013400982d2820f09dc24480df087a11bc16681070c3e18e43ca8272820f08e476381ee8027054400985731251004e13c8985002609cc0d686e702e1004e31082ed04f207cc083885110a61a7417481b9148e013c51b87cd01ba004a083c2d305de054415c81070c423a04176895f1cd506b652381ad146e013c2ed8928835b188426881f3011a209c358863f04f2377476281ac83731dd413d81f302a2377424481c11d8a06e2176c0391bba0b4e176807682f312dc155817885a3378c13942cd93f207d409242bd857a33e20fbc1f713fd0b2e1be838d08d1021e0488086857b17cc6a9428b88fa3d42136c1a717b10996145826c828705440a186d504f20b3418e423b8996022c3a742278c4624520a1c2e9009a050a0a7c32317e9050e0a786db04f2050a0dec227017202ec60d415981223a342df82fa829f37741b3862102a20b2c13c836f0a0e0af418e86c101ca08ec0a882790596188418e86df06de02440a7828b0045053e13c862102a237741b785071e3e02441658301057a0c7416b86df0d823acc0a781590c62296a0acc33b05a2056448d820312f1056625886311521053e19d8473029e0b4c0ac81bd123a130c4bd41bd88e612fa0acc64d1386099418c414f864a053c19b8130829f11cc19d814f001606f473b84bf0f5e146c48a414f8d1211cc31184b1029e06f42d081591ced053e0a78936864b11cc19282030662243a168c2d112a50b4e4a682d3155503460688348867712d4259800a866f080c0fe8994866326ac4cb84f913750c8e5178322864b06f457d432388da360a18cc9c306322c3a18fcd1b1a510c6623985611bde1382184c30917a2069c63e428b83ea080c54a41b398c6066463440a787a2029a011c28b122d007e01180190022007c0d943098342067c5f041b38c9606ca169cacb091a2972168c3ef14d10af60f98eec829f07d4489401b8036053a10ec20304390aa631d8238843b07f44cc40d18cea37ea009cdeb01f2004c00d82931d8a13fc10e80d0853b160c2438716802703f42438069002600ec149418d831a0472090c19702410a4e0f9880a83d307cc0f4408f83e6023a11bc1f3046d08e60f9823884d70f6c14e425983e6096212ec1f3024d06b674081ac847705442fe41b99b4206e2119c1f3046508061dd823a81a3034419241fb878e26720f9c2d301a10736243831e8397188c11640d18612034402681cb05a22144429867e8397034418c804d05a2) (ReplayFast.packedGroup 6 0x4f44b682ab0262259417e869a827b02640734131809a0fcc07383fd014a04944b58473004a25440f682ab03950496073830f0262383c16b82c70e7207b402683f307fa0094092847304c504c61fd81ec814b0294073c20703da07fc4eb40a583da029416e804d07e602641fe812508e604dc26083f1150a12340738b48824b05b40f640a583da01341f98025112e0494579813702862bd2012c04d0df2044c10383f3004a2a044b486ef07b22d44381836b026100960f683f30df2044c10c802512d62a0c37783d9168e2d4c0528d6d07e21eac09e80b1075a2b0a012c02503d9081e10281ed802a29b40fa89c4804b0f2c01283f303da081c124837112d9092617084c1052e0fc2103c9430d2e194412486d7040e17541a383f087fb074c09242198df200941fe821912d90ff61f98137004a0fee0fc8a8487eb0054374813d0de10fce00a878f16290b8e07181490e3e0b8c00b42cf81160b3a1b8c21912d6204c092820512d10866026821906e2259431189670fba041c3d689430f86028c381895086e308640268967099612dc34d847d0c3e0dc43d687c3181e25440098c12843301340a487391c1e0b1c375849305ae0864131c26305562a742868aec84c7098c55e81cb1539098e13183f316fe2bb21f9c26304ed08665778abf04322d3a1f8c015162207e453e431d8c0a181c18e43ef807200ec0ec43cd864606841e642378c36185c11b43ed82263c9a13dc0c104f50fae1fe80c687cb005423b89ac85ff036407f408782c2059404341f3802a0bfa08ac1f3022909e60f98278800f07cc003412b83e604aa152c1f3054901f60f9807c807f07cc01f42c183e60b02046c1f301190a3e0f9828e812307cc048417183e605c21f1c1f31d7d05660f98158814f07cc053401f83e6007a0c6c1f303190c460f98310859307cc164408383e6020a175c1f305d5075e0f981d683cb07cc0f2416983e605a20b5c1f302d50f860f985ba823b07cc08e426983e609a21efc1f31e550f760f9864a87b307cc22443d583e6387a1e7c1f31de904360f9810c839f07cc0e7402183e6008206bc1f301ad0f360f98cf6879307cc5d043c783e634321e0c1f31a7d0ee60f98d06876b07cc66443b183e634da1d3c1f317750e8e0f98cce872307cc5cd438f83e631da1c6c1f317dd00c60f98030871707cc655437583e6348a1b7c1f318d90db60f98b9086cf07cc698436583e630821b1c1f319fd0d5e0f98c86869f07cc682434983e62f6a1a1c1f31a5d0d060f98cb6854f07cc153429f83e60a7a19bc1f31a290cce0f98c9c866307cc61b432b83e62ff2194c1f31a590c9e0f9871b1851094e0b38236824f07cc093854504a50c960f98d3a864707cc0cc818f1a010c860f98d0a863b07cc6a0431b83e634f218cc5d30a0e3bf424385a706b60e6406d84a305961afc7074301820a37fa162c1f30589096e0f9825a83b307cc0ec42e783e63332151c0dd0e2a03fa088c1f30545033e2658111019e04e2088c1110b6904e62138e1d0f3611f409c846885130a2417342d5807201c416a42ef8b1635642f88d5685db11644c642e983e6332a0a9c6050bf60d940a942e7980206845f642e5820a1b3213cc16102ca00c2003c69b1dc6001c13c408d811a049a095c1270256396c06040738246164c1e78072825b0b94096896105ce2ae2172c12d15d10b8e1378071027603e416ac051004d0b4e2538715018105ee06f817b1c190b460f984270766129c12942cf810a009a15cc2b903fe080c59a42b9939608144ef40cd83e60332097c1f3025d09160f98252807f00fc09341c9872a3ca433a82e4827700e407c407d80fa165401840a5874e0b8c05282b90276123c22783748377187c083417b82f6109c23c8391041619640dd81450fe104fe09f81c880270074009410d9d1200c2043c10d010d00960128244859b059c30c80a8856b066415a41b9811606e20b6c1f9150501e661d80b917bd006e6bb801b02d9000e03c800285872f4c0c78bd0858304cc1534213842609bc11942bd95d22b94023894e857302c43d587210f2239dc2218d908513069c0c1427b8186009a13ac2bd0bea33e2139c779086908ee0f98bbc802708ec009415982b2004a0e8c1d10025029e0538012803f007c00941b98372004a0f4c1e90025055e0ab8012811f023c00942698ffa004a130c2c100250956203801284a73a3400942319b1e004a115c5b3002505ce0b980128117022c00941c5838a004a0dac1b500250216042801283ef16bc00941d983b2004a0f1c5c5002507862e1801283bb16e4009417582ea004a0e7c1cf002507562e3801283a7059c0b0827d046506c629a80a8810f021c00941ad809a1bc2046c08d0359045e08b8026829f1ccc0d84007800e053a0e8c0070cdd06ee003822a8373001c12941ad800e1f32074c00701d1064e00381dc8317001c1184157800e078a0a9c0070325040600381008297001c2744145800e0e8a0a1c007097904e6003845a8267001c12a4125800e19fa082c0070cad0396003869281af001c6d140c1800e360a054c0070a2d009e0038026813707cc67d409988a6004a048c4370025009616180248063074400940258d221dc2003c751000d00760488012801b16fc0094007809a0074012800d0656005406b80070152232446288b91166)))) (q (q (ReplayFast.packedGroup 6 0x9204dc01d024d020e243802480fb112441882ab108501de14481a5030606745f8407184fa040a02ec113054d015e48e82ab121d01561a481a705cd01261cf8024806f104c0124015840a0052015c5190569006e1a48bd507c22f845f38be30b1a17d422f400983e6116c07440018056047c09180010012006c296860502be0074042890b1b9a1ab4372807d0c7a1a8c2c1839b01a235e200dc605084e00b415c81e50d5a19dc6fc4009805600043028123023e057c004831304821bd415c808b0036079435680ca8037181418983d70a5a164c6e680770d5a1aac1bf82530295002601580010c0a14b4091811f003a08ec1b78dcd0d5a19ac31e83c1057210cc1d84001800200ac091811f0012013400d8037003a071c19b403787ae0c4c1c081c7000a026a00dc001005600dc00d848700e1006e48583368013006c0268008803718240158037063a020c17683db0232012422b835b00ad0026304802b02be00e402a800901e209ac30e8069161a3bf4188823304723b8c0a48d750c32006c2a581c70ce2054a02ac0f104b10026091811f0c1203cc02a859302be03c40758233047214d4180800880ab1174213802d0731002629a8123023e164c03982cd09520d7435c40018056002407980090072057c02e82a3035600ac00080f104d63bf412c8ee30292013402a801b823a18242fd834300360b64182834680ab002401c800100d20154026802b0246047c189823b01350006004806102be0174151802b0246047c04080010c1213941c483810dea026c1e483a70722099415c82af02f9026e0af859305be01de03b8651082d01de356825303c20412000c02b0246047c03b800106b63ce41cc83db009218f43568dcc80030da40af805d0056047c11d832506c60c8403980010be61aec18d4077801200ac091811f02be01dc37a83990fe211741ae80730b261aac11b80f1026206c411c40778012057c02e82a3035600ac091811f07b6012429b837d0b260b7c082865d063206344154009805600dc004807101060e843ec82f4801300ac01b815f00ba0a8c2718479005a04541eb8609001211dc15c81db0d5a0baa038c123023e0f5c30484e51ca201dc016405d82c600ac038803900a62c3407980eb00ba0e0416781b9085a095c734405d805601c407580f301e2048c00e8039161a026c1cc846308ba017204dc04900a6058c73482cb0cb2038a038c02b006e026c091811f00e2182400481fd048d01c60b18083022a08ec03880590116007408c802d0a6e164c013846506ba030c1ea40098246047c1eb860909ca0994004802d070a01de0f586ad07a900261eb860909ca167c04086f508ee16c403b833b0d5611543d680090eca0e940fd4037804a09ac073811507ae0a52015c15f071e00dc12d809b06920ba401583d70c12242c199814105ce147c6c387270e621ccc3c2879f02b60d5c34a83a30be6077c75482bf0b81050601b82e912160ccc04583d70136057c1c78d69076a05bc393814106d20ce40cf86a31d860e8c0a78356833f19dc0eb41418c1235f41ce8584806f0db401c80370c0a072417440d18c0a034201bc14105d201341eb80368283067c1da815f071e0b9c28f81c106d2007419c816f0e621e7c75483a30b2217ec0eb86ad0281067e135838905d1026e0af82c505923b0c33e809b034606741c6409b8656067c04d40e1803201c4070431186220d0c0d283c6866b0c441e3432386ce06641a742a386460f341e340d19dfa121c01c804d0a5a034420b8627066a1aac151854e81a33bf424380d103a6036416a44778902105a1cec3d706261b9454b431d81ce04f20e0c38f03420b9a073c31d01cd045e24f84ad038104561ce811500490386070811680fb00c403e86ab095d05c66b687ad0eca06fc197861f02e10a8e06e84d10182052c097426184c209140108293094e05cc151802688e30374167446d803a031a230c35b0049049623f80248027132c23e842701be09bc32e884f00260a8c14580d681c70494071445f8a421a7c3a985a2843b0c1c0ca8346802b005410e412d802a04b215cc01505710af600a82bc835b00540d6427f802a09fa123c015048d027e00a809e829b00540a6445b802a379a094c0150251116600a870c88a7005476a4451802a18d2227c0151399113600a885a889700544074449802a20d2223c0151175111600a8aba888300544e3443f802a2c7221dc01512ad10e600a8b24886f0054557442f802a2c82215c015116110a600a8b2e884b00545704423802a256220ec01515c5106e00a8ab2883300545994417802a1bc220ac015167d104600a8910881700544e54409802a2742203c01513a50ffe00a8ae887f700544dc43f3802a2a6a1f8c01515bd0fb600a8ae487b3005444943cb802a29ea1b8c01514bd0dae00a8a6e868f00544cc42fd802a29ca170c01514e90a5e00a8a4e851f00544b04263802a2572124c0151281086600a895a840f00544a741ed802a24d20e6c01512c5072e00a8ab88323005459e416d802a2baa0a1c0151569030e16680c2803701a4028801a8257132c095413d873a0092098c1d30a06058428a864504a5049612c8191018207341f681e881c7038c09782cf04de0642073c28f0c120452052c01514f1009607380a5004a07b402683fd07e604944a8896b08e6) (q (ReplayFast.packedGroup 6 0x57c2ae80350056323474f85550051006e110801a80571634015401b85d209740e1811700ba00646508287195d0016017801b000a065c6464005803601b40178197000a01fc6484005805e001400d806d0066318c0358c8106ae167c063822f0442090464a8c831916148434f8433050e18543148dc50ce500ce00d802f032e068c642401b803600cc5ef803300ea015203dc27901ca034c0824075800a01ac30280310a660fbc13c85ff00ea056c33d86750ada066c38a806880eb1b3c03580050c0a031c01785ff015600c413c82f10da207fc00382e1014a0bf41e5836b0c46373c675814100ca08bc01d82ce80ab33b4019c06b000a1804303860b00622fa4091805501ee0324019406b805e00140358075038608d403d81c517c62f7c1488be50be2091c3058be880f701ac01780750386065c05d8c1c80eb0b0c036c197005e1a9a035c00500ea0314036806b0cfa02240c78c7a80d701ac0c78c7480eb0314017876a80db0314017876b018a01ac0178c85000a19f40448c8c80d700bc0ca819d18e1015601781548077036407e403381de14cc2a7827d062900be0028eb1000a154c6cc800500f2006c3058e2480533ad403c401b8406091a002c03b000a0c2400d871900520fbc02981630062076403a8027085a3abc08c4029825e0014184801b0e3200ec019800500361c6405c8058803706640c78c7c800b00ec0a280290036071402c824f048601b4002401b8052051401d801b0166155425c8e9f00b2070c75a8234803700a40a2803b003609740e1803300b1006e01481450076015400d80c7046a01ec75b8d99111e141417b85768037070c117801b034e33bc6798cb100d6328a014c03b028a00bc1178139026606cc0148199190632442fa806b018a3202035c2870b1a117a014ccef191e32c412e81c31946076c1438029035d00be11781390266057c0d981c5017e06646128ca3196201ac0ed8287005d02fe6418c810c2a02fc143821102ee1d7c0ff82ac828b088401d4139992a0664679413386ae0664173412f9216097208cc1d9056e00d2062c1c304b902e601d824d04423acc184403b8a2200ec03fc15f04b900ee28880b9034a09b401d8199190a014c5c78069010601fc05c81a50332321475a826c8173144465f81a3032a2f846478053031200ec2aa803500a62e5c034811900ff155c06f8eb280db058c0af823500a600ec1608133095201fc0498026806b09d406240059d6e00d400c800506620a1c6184005806a006400280b907c1001600c8ebd000a226c1734005803206940d0800519360a1c1a040059d7a3ae400c806d000a0a1c1b682b705d100166398005194a057c15b85f3018b183c123406d80da02dc60f406d80320a1c05b836480b305ac14f8018806b031464c801902d6016461980351d6a04ba01ac06d0aaa154c6598035196101661c580591d3e36646598553030a077c658824f19520c1c0d28346818b04e406285768273058c09c805304ba00e403a8f03004d04e6619812f81722f5a000c001035103ae0758246824f00dc006860e820311840e08da681d704040ad82711c11006600c804d03f5006600c81ff03f2265a038c26f04b100660f884d900320af40758207087a05d420e83f31ada1eac05883ad06e1006607583d900320fc43e287af0f120974038808d81b211c200cc0eb07b20234007801901ba04e420e8d6d0f5e1e24038c8b700e203ec1f983ff07f606dc04140eb81d6049c12a83f0824f0f6407583bb000e05f420e40eb83e2081c26c82bd01d6049c1f840eb83e2136415e843d083a03c4030812f00ce03aa097cd6d0f5e1e0423581bf065e187c1bb855d0c4903ae07881f109b20af421e83bb02ae10746b687b70e1603cc030820707b2019406083fb0416020409780cd09a205b4075861f01e21944312814505bd055e1d982a9086103ae26c8273065a35b43db870b0f5e1e043d687c30f5612cc23580f301d607c415e8061040e06fc1fd820b01020efc06686a1092e1944212815708d1082e37d8203084a091c0ad81d682fb0974040806103e2081c0be809d06e107c639c841d1ada1ebc3c4846b07b20c3c171830b07e60ffc13f8df707f5074e23e8f4a82eb122418b415786aa3814230412783a6122400e810f048a09541ef80df0caa3d2c10b84a7012e0b4c105803d02ae049a04cc099048d043e122810f003a133c21e81d3091209f4130829308ce193c329817302ea11bc0ab80d70136079403241b987fa091a095c47d0d3608a40f8812b01d606e20f8c4cb08fa396c771806502a3007415d400b8292383c16b8b7f03e2054400541fb94ca0fb20ebc1c108c2075a08fc4cb025d01ce08f807280af015c208402b8bea00aa067c0cf000d038600880e081c70104071406986d201a20f9c369084107ae1b4834a83cb0da41a841e186d20d32012c3a10049075e1cc802483930d1401241c7880a00920e0c40d004906c61c3802483570e24012419f867a00920c6c37d0049060e1bc802482b715e401241538ade00920a7c575004905161c1802482830e5c0124123872a009208ec385004904661c9802480cb0194012406780ce009208ac4790049040e1af80248203121401240e984b20402073c3d10f91038e1e9843081a30c8c0d283348197008c489804713b5030e2ae8145042a) (ReplayFast.packedGroup 6 0x35fc0e5841b016a0064222406783f22a22029c6f70151013e131800d085e013c0c8401d813224f2006c01500a60074006402d850200b201ac035048d0196080824680c7053c123406183ae091a02fc0c3048d00660b8801880bb1be400c405b87ea006202cc17b048d015e109801880ab0a0409f405382b2091a00fc01f0031012e1798246809308f412340458316091a021ce2b048d01061ee8018807f114400c403d8802006201dc093003100de71880188067044400c40318e060062017c6970031009630182468043044c00c401184360062006c04d0019003e050809d084500360078ee3001a021c098400d80420034008800f02e60112010c00d0022020c00780370042040c06e8049001e11bc04d80cd03c622fa010c4cf0041004626782a500ca019c12c80d6801b097400681f3099e003c1d783e703c60754771813104560414609824507be0334017803101ea00441fc86c5035a05d40874011819a09142678011037a023c0948024806311941fb846f035a1b12017c0f101e60b7c169836103d20b34118400d801e003404d402b836a0062014c153048d003e026802b0052060c0d5811d001e07240cf803104b200ba018cf4b07ca1ce46cf861f087a109c1118031019e03ec74e816508b20162018c25f0046032c07a87c50c8e1eac5fb80b1134e0eb448d402f8996184c0468024802312ac256811302ba100a007c02f001e038c281808d003a004401580290356047401180fb006200cc2084031808e269c0fc8408805f003c0718503011a00a40d5846e801f000c00781d88023000c007801109fa1be40864011801e000c07181d8801f00a400781c1002a091a007c3d1005206ac20f8609001e039c2138029023a06ac0c1853707a2107c304800f01ce004439c80ae802338940de8073002211a404680ed04b100460fb81050d8600ba007c00f0022010405681bc805b0064155813e805700a40d881ab00061ed40018029023a06ac0c181b100ee012c128805a805300b40188029099600ac01d8c128053000c01481eb03ba0762015c02d000600f401584fd03ba043201ec031005a000c0ec81cf0a6e07dc30482bb007a15dc0de403b805614ec34d40318006029a016c04d0006029c186402b80820542014c041003a0782012c13501ad00260e082468007000c1d9853f00860aec0048003076614fc02182bb022a05840a388f9007e035c04680fe8013058403280c10256047a001c04302c2133c001800900ca008600e80d6801301340018061099e14fc021802d00ba058419681e51af637a414680550452007408f801701ae0b4c0288053004a00a420b8021003a006400480308053007400b825d1bd208a46bd80190776058400681090052015c04b89e9055600aa014c017064e1afc009814d07ca0ca41dc823f06e90096323801d004237a430f828d004a00ec2ae8563048e003408480d1002e058406382a100521afc009812d043e311462681f5043900ee01d837308860dda01dc7810f5e3a440ff8190804b11d42b286650fd21e0c1bb4003803a017c00184cf0a7e010c016805d05a2058400b8f4b01ae043c06e8103053a00940e380af0075017e267853f008600b40b0805e8007133c29f8043005a0584001805f83ca015401f82ff03a2035a001c00d00ba00dc001803700be010c00684cf00ba14fc1688161024e054c0ad806305f6070c0a5807b06f5018e16882f907d612ba02fc4ad0489000e23681c31d46000a02ec0430a7e00740a38c1280ab08bc60a403f808614fc01680dd1bd208bc07f403b808614fc168802d00bd00ce0fc81ff134e243436e80ca80630c9c0188283006500d614d860b009100ce1078c2a8063312c05b8c26805f059c0b283dd003205a401782850506344a017c16702ca0f7400c831f02d100b6041847d03c9009e0338065004d00a6177860d048d006e1f1801880030004002825d0102007400d81f9089200ba00dc99d1056080400389a08003006c002825d006600740008031002a00a40168019000a0ba463d8ce7055614943ab87310e02168c2c3810c805b07e4140899d13461f141748c7b19ce33b43d78303060e1e2466b8cbd053232bc3ab8e9d0e4e1cb44d081770b5211ac158869f19d61ee433c87a51e62269a014c01b000209e4002825d0116021400e80330102113c22087c518f6339c3db85250e1600a41408347005a02f404a809d03261042016c00505d20d4c74d4029800a00cc227801b04ba007422087c50f6e1c2c3d580b1002a00040188279011602140408019005230ec05e8ea3006a33a43088121191900a604a81930822190c1a34001800a097400e801b006602042cf890b0002091c10281fd089e11043e284b518f632843d6876504d20f141d483ab0a8205ba000c00504ba0004485801d00360244014802d1d3a01f4003402998f633b467186050bf605bc2958ce5030233a200dc25d02be339c00d8161000a0974014808105d232f4183801d005f11041008007081500ae2208063089d00a60148ce5000a00cc12e82e9003600ac042801d007e05845ca8cbd060e110422784b50f8a1eac0178079032630ec743841101aa338c39f83bd0b520ab458b82b2805f097400d8161010a00fc017808301d100ce262812509cd00be0a0803b05a900a6014825d0057070c650402984ba))) (q (q (ReplayFast.packedGroup 5 0x10541f4864d1312050a003c00d04be1ce40268419088e10bc70780db0e3e05240bf83cf04ba014424e84d101c200e420a827b0496050c32685d307d20192001c00303720034026800703fe008a001c003000e026424881f9000d000e00180070012003409b81b900cd00260038003026e06e43e287ab01620024018800f075a07fc4d3400f8372001c0fc8a5a80131eb43e187ab0eba02c409b84b702160b740bc87cb18160aac344820d181d000e0dc800d001211cc001800f084e3b8c34d84cb08fa18cc2ad8d7b0022037c13781d305160aec0c68eda80231a6c30f82d7000e0044020802f0036012401582e4802300b41168054801f0264006800305ae004c020803b001211cc003833b09ba1ebc3c08789006200bc019801b003e00440158225001e099c00c8945128e1f043118359081e009c02f832d0c8e04f43638025006d00660fc811b1271004e006800908e6001c19d84dd0f5a1f0c00182db003a001c05189388007002423980070006004c1558277045a099c30f86230d362452009c013000d000e0038003002702640fc893c8007002400381ff0062003c34d81bb0005003e00383e5044e041a001cee30006015c1f24009800e07fc48d4007809a001c0dc804e800f001c00481b901490026003800f0012004c3e287ab01620eb40dc81ca801300340038009001a003c00380190d363b8c29d832d08fa132c03884b50f8a1eac3d680b10eca190c010811f0102396c1e18059057603ac2144019801a013419d80130f8a1eac0588643013206e432e805b005e0cfc2144013801a00260dc8438800f0034007804d0cc211cc003833b09ba1eac058800906d60eb432184370132197402d802f067e10fa004c00d001e11cc003833b09ba1ebc3c4804700120bf400c8013052e02641e5811b068d006623984dd0f5a199c04c83ca8027004c17e4009801a003c023800108e6001c19d84dd0f5602c4330864300320022009c013007900660268099007d004e30f81bf01063682004c00d001e11cc003833b09ba1eac0588643075a027402380010cc2106c00c8099001211140578623187e31040378025030e18c2003c00d008e11cc00381ef089a10ac2468020801f003c04c81cc801f00a4124800f0896004a014c00f0d36187c03587af0f1206e414784731bee1042007c00d0d3a01ac3d787890f5a35fc21d821903720a3c04f80b5086a0cb4007824902361042007c00d010601ac3d5878d087607b4225804d01be00a421180af001e364472583550baa3b6c21680cd01922e1c0428027006900a6030800908c2018c0148043008a014a035c00d0f8a10ea00cc7c50f5a) (ReplayFast.packedGroup 2 0x2c12f80030e3e052400b800f01f204ec0048082802302641044007800606e4003804d076d003e001817f0292097401c871f00a201a42e983cf093a0192003c04d0322001c00780830e91003e0268191000e1c7c0a4825d01f204ec004c05100d1001e0068739009a1064217814904be0f3c00384d10106)) (q (ReplayFast.packedGroup 1 0x24006800303720b1c34e80070e720cec38f8149002e0014229840b07ca10242208dcf0c9a000460b80830096079a004c00700061ce4008805d0556) (ReplayFast.packedGroup 0 0x2a00040018009061e0f2c0fa84068003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23289 : (runProg 6 (evenMask 217) (s23289,get4 s23289 0) p23289).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.H4 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4481 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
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
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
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
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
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
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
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
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h24 h40 h64 h76 h78 h84 h87 h90 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u74 := (R u90 (R u78 (R u76 Z497 76) 78) 90)
  have u12 := (R u76 Z565 76)
  have u14 := (R u78 Z671 78)
  have u88 := (R u24 Z1201 24)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s23289 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4192 u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 Z1219 24),(R (R Z5429 u22 22) u87 87),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R Z2047 u111 111),Z6843,(R Z2047 u111 111),(R Z2047 u111 111)⟩,Z2872⟩,⟨⟨Z247,Z4481,Z247,Z247⟩,⟨Z1466,(R Z5555 u87 87),Z1466,Z1466⟩,⟨(R u107 Z2274 107),(R Z7307 u16 16),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3101⟩,⟨⟨(R u76 Z616 76),Z4712,(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1625,Z5734,Z1625,Z1625⟩,⟨(R u113 Z2509 113),Z7456,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3328⟩,⟨⟨Z959,(R (R Z5316 u22 22) u84 84),Z959,Z959⟩,⟨Z1870,Z6010,Z1870,Z1870⟩,(R Z2678 u84 84),Z3654⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4240,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u90 Z1335 90),(R Z5464 u22 22),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R Z2100 u72 72),(R Z6923 u16 16),(R Z2100 u72 72),(R Z2100 u72 72)⟩,Z2947⟩,⟨⟨(R u8 Z310 8),Z4528,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1514,Z5656,Z1514,Z1514⟩,⟨(R u109 Z2317 109),(R (R Z7326 u16 16) u40 40),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u78 Z711 78),(R Z5210 u22 22),(R u78 Z711 78),(R u78 Z711 78)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5763,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2527 49),(R Z7626 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3464⟩,⟨⟨(R u24 Z1002 24),(R (R Z5334 u84 84) u87 87),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1888,Z6366,Z1888,Z1888⟩,Z2748,Z3719⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4304 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1365,(R Z5494 u22 22),Z1365,Z1365⟩,⟨(R Z2206 u74 74),(R (R Z7067 u16 16) u64 64),(R Z2206 u74 74),(R Z2206 u74 74)⟩,(R u90 Z2991 90)⟩,⟨⟨(R u1 Z420 1),Z4576,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u78 Z1553 78),Z5676,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u109 Z2357 109),(R Z7359 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u127 Z3246 127)⟩,⟨⟨(R Z772 u111 111),Z5248,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1770,Z5783,Z1770,Z1770⟩,⟨Z2575,(R (R Z7786 u40 40) u64 64),Z2575,Z2575⟩,Z3525⟩,⟨⟨Z1126,(R Z5369 u84 84),Z1126,Z1126⟩,⟨(R Z1964 u40 40),(R (R Z6669 u40 40) u64 64),(R Z1964 u40 40),(R Z1964 u40 40)⟩,Z2777,Z3800⟩⟩,⟨⟨⟨Z141,(R Z4392 u87 87),Z141,Z141⟩,⟨Z1418,(R Z5533 u87 87),Z1418,Z1418⟩,⟨(R u107 Z2234 107),(R (R Z7162 u40 40) u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3052⟩,⟨⟨(R u107 Z551 107),Z4640,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1578,Z5710,Z1578,Z1578⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R Z7376 u16 16) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,(R u127 Z3300 127)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5274,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u107 Z1827 107),Z5830,(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2646,Z3601⟩,⟨⟨(R u24 Z1153 24),(R Z5405 u84 84),(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨Z1991,(R Z6774 u16 16),Z1991,Z1991⟩,(R u127 Z2818 127),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4206,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1254,(R Z5449 u22 22),Z1254,Z1254⟩,⟨Z2078,(R Z6857 u40 40),Z2078,Z2078⟩,Z2880⟩,⟨⟨Z283,Z4498,Z283,Z283⟩,⟨Z1472,(R Z5563 u87 87),Z1472,Z1472⟩,⟨(R u107 (R u76 Z2278 76) 107),(R Z7312 u16 16),(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,(R u45 Z3115 45)⟩,⟨⟨(R u45 Z633 45),Z4724,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R (R Z1648 u16 16) u64 64),Z5740,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2513 113),Z7532,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3392⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R (R Z5320 u22 22) u84 84),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1876,(R Z6182 u74 74),Z1876,Z1876⟩,(R u49 Z2682 49),Z3672⟩⟩,⟨⟨⟨Z35,(R (R Z4256 u22 22) u84 84),Z35,Z35⟩,⟨(R u90 Z1342 90),(R Z5468 u22 22),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7008 u64 64),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R Z2971 u26 26)⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z4544,(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨Z1519,Z5660,Z1519,Z1519⟩,⟨(R u109 Z2325 109),(R Z7343 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3184 u64 64)⟩,⟨⟨(R u78 (R Z719 u74 74) 78),(R Z5217 u22 22),(R u78 (R Z719 u74 74) 78),(R u78 (R Z719 u74 74) 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5768,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2531 49),(R Z7711 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3489⟩,⟨⟨Z1009,(R (R Z5338 u84 84) u87 87),Z1009,Z1009⟩,⟨(R u45 Z1898 45),Z6418,(R u45 Z1898 45),(R u45 Z1898 45)⟩,(R Z2760 u22 22),Z3756⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4316 u22 22) u87 87),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1385,(R Z5501 u22 22),Z1385,Z1385⟩,⟨(R u43 Z2216 43),Z7098,(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u43 Z3002 43)⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z4584,(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨(R u90 Z1558 90),Z5683,(R u90 Z1558 90),(R u90 Z1558 90)⟩,⟨(R u109 Z2361 109),(R Z7363 u16 16),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u127 (R Z3261 u111 111) 127)⟩,⟨⟨(R u78 (R u76 Z804 76) 78),Z5254,(R u78 (R u76 Z804 76) 78),(R u78 (R u76 Z804 76) 78)⟩,⟨Z1775,Z5794,Z1775,Z1775⟩,⟨(R u49 Z2588 49),(R Z7818 u40 40),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3553⟩,⟨⟨Z1138,(R Z5375 u84 84),Z1138,Z1138⟩,⟨(R Z1969 u40 40),(R Z6732 u16 16),(R Z1969 u40 40),(R Z1969 u40 40)⟩,Z2781,Z3814⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R Z4408 u87 87),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R (R Z1434 u12 12) u26 26),(R Z5539 u87 87),(R (R Z1434 u12 12) u26 26),(R (R Z1434 u12 12) u26 26)⟩,⟨(R (R u107 Z2241 107) u111 111),(R (R Z7183 u16 16) u74 74),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u107 Z558 107),Z4660,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1586,Z5714,Z1586,Z1586⟩,⟨(R Z2484 u111 111),(R (R Z7385 u16 16) u40 40),(R Z2484 u111 111),(R Z2484 u111 111)⟩,Z3305⟩,⟨⟨Z883,Z5281,Z883,Z883⟩,⟨Z1837,Z5847,Z1837,Z1837⟩,Z2651,Z3615⟩,⟨⟨(R u24 Z1157 24),(R Z5410 u84 84),(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨Z1995,(R (R Z6778 u16 16) u64 64),Z1995,Z1995⟩,(R u127 Z2830 127),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4216,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1279 u26 26),(R Z5454 u22 22),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2086,(R Z6871 u40 40),Z2086,Z2086⟩,(R Z2892 u88 88)⟩,⟨⟨(R u78 Z293 78),Z4508,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1477,(R Z5574 u87 87),Z1477,Z1477⟩,⟨(R u45 Z2306 45),(R Z7316 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u109 Z3141 109)⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z5198 u84 84),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1661,Z5754,Z1661,Z1661⟩,⟨(R u113 Z2517 113),(R Z7554 u40 40),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3415⟩,⟨⟨Z991,(R (R Z5324 u22 22) u84 84),Z991,Z991⟩,⟨Z1880,(R Z6258 u16 16),Z1880,Z1880⟩,(R u113 Z2708 113),Z3684⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4270 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u90 Z1351 90),(R Z5478 u22 22),(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨Z2174,(R Z7055 u16 16),Z2174,Z2174⟩,(R u90 Z2979 90)⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z4558,(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),Z5665,(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,⟨Z2329,(R Z7348 u16 16),Z2329,Z2329⟩,Z3207⟩,⟨⟨(R u78 (R Z723 u74 74) 78),(R Z5223 u87 87),(R u78 (R Z723 u74 74) 78),(R u78 (R Z723 u74 74) 78)⟩,⟨Z1744,Z5772,Z1744,Z1744⟩,⟨(R u113 Z2551 113),Z7736,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3496⟩,⟨⟨(R Z1065 u22 22),(R Z5357 u84 84),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨(R u109 Z1924 109),Z6434,(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2768,Z3761⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4350 u22 22),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1394,(R Z5523 u87 87),Z1394,Z1394⟩,⟨(R u43 Z2224 43),(R Z7139 u40 40),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u127 (R u107 Z3031 107) 127)⟩,⟨⟨(R u43 Z525 43),Z4608,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u90 (R u78 Z1562 78) 90),Z5693,(R u90 (R u78 Z1562 78) 90),(R u90 (R u78 Z1562 78) 90)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z7368 u16 16),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u78 (R u76 Z815 76) 78),Z5259,(R u78 (R u76 Z815 76) 78),(R u78 (R u76 Z815 76) 78)⟩,⟨Z1781,Z5803,Z1781,Z1781⟩,⟨(R u113 Z2604 113),(R Z7834 u40 40),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3572⟩,⟨⟨(R Z1143 u88 88),(R Z5379 u84 84),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1981,(R Z6764 u16 16),Z1981,Z1981⟩,Z2785,Z3825⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4469,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u90 Z1443 90),(R Z5544 u87 87),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u43 Z2247 43),(R Z7293 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3079⟩,⟨⟨(R u76 Z608 76),Z4680,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1604,Z5721,Z1604,Z1604⟩,⟨(R u49 Z2494 49),(R Z7389 u16 16),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3316⟩,⟨⟨(R (R Z908 u22 22) u26 26),Z5295,(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨(R Z1859 u40 40),Z5858,(R Z1859 u40 40),(R Z1859 u40 40)⟩,Z2662,Z3620⟩,⟨⟨Z1166,(R (R Z5420 u22 22) u87 87),Z1166,Z1166⟩,⟨(R Z2020 u40 40),Z6788,(R Z2020 u40 40),(R Z2020 u40 40)⟩,(R u24 Z2844 24),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4228,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u90 Z1286 90),(R Z5459 u22 22),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2096,(R Z6895 u40 40),Z2096,Z2096⟩,(R u113 Z2928 113)⟩,⟨⟨(R u8 Z304 8),Z4520,(R u8 Z304 8),(R u8 Z304 8)⟩,⟨Z1503,(R Z5584 u87 87),Z1503,Z1503⟩,⟨(R u45 Z2312 45),(R Z7321 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u109 Z660 109),(R Z5204 u84 84),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1674,Z5758,Z1674,Z1674⟩,⟨(R u49 Z2523 49),(R Z7604 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3427⟩,⟨⟨(R u24 Z996 24),(R (R Z5330 u84 84) u87 87),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1884,Z6298,Z1884,Z1884⟩,(R u113 Z2720 113),Z3712⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4280 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u90 (R Z1359 u74 74) 90),(R Z5485 u22 22),(R u90 (R Z1359 u74 74) 90),(R u90 (R Z1359 u74 74) 90)⟩,⟨Z2202,(R Z7060 u16 16),Z2202,Z2202⟩,(R u90 Z2985 90)⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z4568,(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨(R u78 Z1548 78),Z5669,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u45 Z2334 45),(R Z7354 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u127 Z3238 127)⟩,⟨⟨(R Z748 u16 16),(R Z5229 u87 87),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1755,Z5777,Z1755,Z1755⟩,⟨(R u113 Z2555 113),(R Z7781 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3506⟩,⟨⟨(R Z1090 u87 87),(R Z5363 u84 84),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1939,Z6498,Z1939,Z1939⟩,Z2773,Z3765⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4380 u87 87),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1409,(R Z5528 u87 87),Z1409,Z1409⟩,⟨(R u107 Z2229 107),(R Z7152 u40 40),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u107 (R u76 Z542 76) 107),Z4626,(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨Z1573,Z5702,Z1573,Z1573⟩,⟨Z2435,(R Z7372 u16 16),Z2435,Z2435⟩,(R u127 Z3296 127)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5270,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1807,Z5823,Z1807,Z1807⟩,⟨(R u113 Z2617 113),(R Z7847 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3585⟩,⟨⟨(R Z1147 u88 88),(R Z5392 u84 84),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1987,(R Z6769 u16 16),Z1987,Z1987⟩,(R Z2809 u63 63),Z3845⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4473,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u90 (R u76 Z1451 76) 90),(R Z5548 u87 87),(R u90 (R u76 Z1451 76) 90),(R u90 (R u76 Z1451 76) 90)⟩,⟨(R u107 Z2270 107),(R Z7299 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3091⟩,⟨⟨(R u76 (R Z612 u74 74) 76),Z4694,(R u76 (R Z612 u74 74) 76),(R u76 (R Z612 u74 74) 76)⟩,⟨(R u127 Z1611 127),Z5727,(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u49 Z2505 49),Z7406,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3323⟩,⟨⟨Z936,Z5307,Z936,Z936⟩,⟨Z1864,Z5978,Z1864,Z1864⟩,Z2671,Z3639⟩,⟨⟨(R u24 (R u8 Z1209 8) 24),(R (R Z5425 u22 22) u87 87),(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨Z2032,(R Z6812 u40 40),Z2032,Z2032⟩,Z2867,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4194 u22 22),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u24 (R u8 Z1220 8) 24),(R Z5443 u22 22),(R u24 (R u8 Z1220 8) 24),(R u24 (R u8 Z1220 8) 24)⟩,⟨(R Z2048 u111 111),(R Z6850 u40 40),(R Z2048 u111 111),(R Z2048 u111 111)⟩,Z2874⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z4488,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨Z1467,(R Z5556 u87 87),Z1467,Z1467⟩,⟨(R u107 (R u76 Z2275 76) 107),(R Z7309 u16 16),(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,Z3102⟩,⟨⟨(R u76 (R Z617 u74 74) 76),Z4713,(R u76 (R Z617 u74 74) 76),(R u76 (R Z617 u74 74) 76)⟩,⟨(R u24 Z1627 24),Z5735,(R u24 Z1627 24),(R u24 Z1627 24)⟩,⟨(R u113 Z2510 113),Z7492,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3341⟩,⟨⟨Z960,(R (R Z5317 u22 22) u84 84),Z960,Z960⟩,⟨Z1873,Z6050,Z1873,Z1873⟩,(R Z2679 u84 84),Z3656⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4244,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u90 Z1337 90),(R Z5465 u22 22),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R Z2101 u72 72),(R (R Z6926 u16 16) u40 40),(R Z2101 u72 72),(R Z2101 u72 72)⟩,Z2958⟩,⟨⟨Z317,Z4532,Z317,Z317⟩,⟨Z1515,Z5657,Z1515,Z1515⟩,⟨(R u109 Z2322 109),(R Z7327 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u78 Z712 78),(R Z5211 u22 22),(R u78 Z712 78),(R u78 Z712 78)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5764,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2528 49),Z7697,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3465⟩,⟨⟨(R u24 Z1006 24),(R (R Z5335 u84 84) u87 87),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1889,Z6406,Z1889,Z1889⟩,(R Z2756 u22 22),Z3722⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4306 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1371,(R Z5497 u22 22),Z1371,Z1371⟩,⟨(R u43 Z2212 43),Z7086,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u90 Z2992 90)⟩,⟨⟨(R Z455 u74 74),Z4578,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u78 Z1555 78),Z5677,(R u78 Z1555 78),(R u78 Z1555 78)⟩,⟨(R u109 Z2358 109),(R Z7360 u16 16),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u127 Z3250 127)⟩,⟨⟨(R Z773 u111 111),Z5249,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1771,Z5784,Z1771,Z1771⟩,⟨(R u49 Z2576 49),(R Z7790 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3545⟩,⟨⟨Z1127,(R Z5371 u84 84),Z1127,Z1127⟩,⟨(R Z1965 u40 40),(R Z6715 u16 16),(R Z1965 u40 40),(R Z1965 u40 40)⟩,Z2778,Z3810⟩⟩,⟨⟨⟨(R u8 Z160 8),(R Z4396 u87 87),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1420,(R Z5536 u87 87),Z1420,Z1420⟩,⟨(R u107 Z2238 107),(R (R Z7174 u16 16) u74 74),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3067⟩,⟨⟨(R u107 Z554 107),Z4644,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1580,Z5711,Z1580,Z1580⟩,⟨Z2480,(R (R Z7377 u16 16) u40 40),Z2480,Z2480⟩,Z3301⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5275,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1828 107),Z5833,(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2647,Z3602⟩,⟨⟨(R u24 Z1154 24),(R Z5406 u84 84),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1992,(R Z6775 u16 16),Z1992,Z1992⟩,Z2819,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4208,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1275 u26 26),(R Z5450 u22 22),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2080,(R Z6863 u40 40),Z2080,Z2080⟩,Z2883⟩,⟨⟨(R u78 Z290 78),Z4500,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1473,(R Z5564 u87 87),Z1473,Z1473⟩,⟨(R u45 Z2299 45),(R Z7313 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u127 (R u109 Z3134 109) 127)⟩,⟨⟨(R u45 Z634 45),(R (R Z5193 u22 22) u84 84),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1652,Z5741,Z1652,Z1652⟩,⟨(R u113 Z2514 113),(R Z7533 u40 40),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3399⟩,⟨⟨(R Z986 u84 84),(R (R Z5321 u22 22) u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1877,(R Z6198 u74 74),Z1877,Z1877⟩,(R u49 Z2687 49),Z3677⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4258 u84 84) u87 87),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u90 Z1344 90),(R Z5469 u22 22),(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7015 u64 64),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R Z2972 u26 26)⟩,⟨⟨(R Z348 u72 72),Z4548,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1523,Z5661,Z1523,Z1523⟩,⟨(R u109 Z2326 109),(R Z7344 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3186⟩,⟨⟨(R u78 (R Z720 u74 74) 78),(R Z5218 u22 22),(R u78 (R Z720 u74 74) 78),(R u78 (R Z720 u74 74) 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5769,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2532 49),(R (R Z7722 u40 40) u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3491⟩,⟨⟨Z1042,(R Z5352 u84 84),Z1042,Z1042⟩,⟨(R u45 Z1899 45),Z6422,(R u45 Z1899 45),(R u45 Z1899 45)⟩,Z2762,Z3758⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4328 u22 22),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1387,(R Z5504 u22 22),Z1387,Z1387⟩,⟨(R u43 Z2218 43),(R Z7127 u64 64),(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u43 Z3007 43)⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4592,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u78 Z1559 78),Z5685,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (R Z7364 u16 16) u40 40),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,(R u127 (R Z3262 u111 111) 127)⟩,⟨⟨(R u78 Z806 78),Z5255,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1778,Z5799,Z1778,Z1778⟩,⟨(R u49 Z2591 49),(R (R Z7822 u40 40) u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3555⟩,⟨⟨Z1139,(R Z5376 u84 84),Z1139,Z1139⟩,⟨Z1973,(R Z6742 u40 40),Z1973,Z1973⟩,Z2782,Z3817⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4412 u87 87),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1437 u12 12) u26 26),(R Z5540 u87 87),(R (R Z1437 u12 12) u26 26),(R (R Z1437 u12 12) u26 26)⟩,⟨(R u43 Z2243 43),(R Z7206 u74 74),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3076⟩,⟨⟨(R u76 Z596 76),Z4664,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1589,Z5715,Z1589,Z1589⟩,⟨(R Z2485 u111 111),(R (R Z7386 u16 16) u40 40),(R Z2485 u111 111),(R Z2485 u111 111)⟩,Z3306⟩,⟨⟨(R (R Z904 u22 22) u26 26),Z5282,(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨Z1840,Z5850,Z1840,Z1840⟩,Z2652,Z3616⟩,⟨⟨(R u24 Z1158 24),(R Z5412 u84 84),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1996,Z6779,Z1996,Z1996⟩,(R Z2836 u87 87),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4218,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u90 Z1281 90),(R Z5455 u22 22),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2087,(R Z6872 u40 40),Z2087,Z2087⟩,Z2893⟩,⟨⟨(R Z296 u72 72),Z4514,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1489,(R Z5575 u87 87),Z1489,Z1489⟩,⟨(R u45 Z2309 45),(R Z7317 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u127 (R u109 Z3143 109) 127)⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z5200 u84 84),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1664,Z5755,Z1664,Z1664⟩,⟨(R u113 Z2518 113),(R Z7587 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3417⟩,⟨⟨Z993,(R (R Z5325 u22 22) u84 84),Z993,Z993⟩,⟨Z1881,(R Z6262 u16 16),Z1881,Z1881⟩,(R u113 Z2712 113),Z3688⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4272 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u90 (R Z1354 u74 74) 90),(R Z5479 u22 22),(R u90 (R Z1354 u74 74) 90),(R u90 (R Z1354 u74 74) 90)⟩,⟨Z2175,(R Z7057 u16 16),Z2175,Z2175⟩,(R u90 Z2982 90)⟩,⟨⟨(R Z352 u87 87),Z4560,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),Z5666,(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u45 Z2330 45),(R Z7350 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3208⟩,⟨⟨Z724,(R Z5224 u87 87),Z724,Z724⟩,⟨Z1746,Z5774,Z1746,Z1746⟩,⟨(R u113 Z2552 113),(R Z7748 u40 40),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3498⟩,⟨⟨Z1076,(R Z5358 u84 84),Z1076,Z1076⟩,⟨(R u109 Z1925 109),Z6438,(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2770,Z3762⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4352 u22 22),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1395,(R Z5524 u87 87),Z1395,Z1395⟩,⟨(R u43 Z2225 43),Z7142,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u107 Z3033 107)⟩,⟨⟨(R u43 Z530 43),Z4612,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u90 (R u78 Z1564 78) 90),Z5694,(R u90 (R u78 Z1564 78) 90),(R u90 (R u78 Z1564 78) 90)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7369 u16 16) u64 64),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u78 (R u76 Z816 76) 78),Z5265,(R u78 (R u76 Z816 76) 78),(R u78 (R u76 Z816 76) 78)⟩,⟨Z1782,Z5804,Z1782,Z1782⟩,⟨(R u113 Z2605 113),(R Z7837 u40 40),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3578⟩,⟨⟨(R Z1144 u88 88),(R Z5380 u84 84),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1982,(R Z6765 u16 16),Z1982,Z1982⟩,Z2786,Z3829⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4470,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u76 Z1445 76),(R Z5545 u87 87),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u43 Z2248 43),(R Z7294 u16 16),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3082⟩,⟨⟨(R u76 Z609 76),Z4682,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R u127 Z1605 127),Z5722,(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u49 Z2495 49),(R Z7390 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3317⟩,⟨⟨(R u90 Z926 90),Z5299,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R Z1860 u40 40),Z5860,(R Z1860 u40 40),(R Z1860 u40 40)⟩,Z2665,Z3633⟩,⟨⟨(R u24 Z1206 24),(R (R Z5421 u22 22) u87 87),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R Z2021 u40 40),Z6797,(R Z2021 u40 40),(R Z2021 u40 40)⟩,(R u24 Z2847 24),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4232,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u90 Z1287 90),(R Z5460 u22 22),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R Z2097 u72 72),(R Z6900 u64 64),(R Z2097 u72 72),(R Z2097 u72 72)⟩,(R u113 Z2937 113)⟩,⟨⟨(R u8 Z307 8),Z4522,(R u8 Z307 8),(R u8 Z307 8)⟩,⟨Z1506,Z5653,Z1506,Z1506⟩,⟨(R u109 Z2314 109),(R Z7322 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u109 Z663 109),(R Z5205 u84 84),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R Z1675 u88 88),Z5759,(R Z1675 u88 88),(R Z1675 u88 88)⟩,⟨(R u49 Z2524 49),(R Z7611 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3460⟩,⟨⟨Z999,(R (R Z5331 u84 84) u87 87),Z999,Z999⟩,⟨Z1885,Z6314,Z1885,Z1885⟩,(R u113 Z2726 113),Z3713⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4288 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1360,(R Z5486 u22 22),Z1360,Z1360⟩,⟨(R Z2203 u74 74),(R (R Z7062 u16 16) u40 40),(R Z2203 u74 74),(R Z2203 u74 74)⟩,(R u90 Z2987 90)⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z4570,(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨(R u90 Z1550 90),Z5670,(R u90 Z1550 90),(R u90 Z1550 90)⟩,⟨(R u45 Z2335 45),(R Z7355 u16 16),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u127 Z3239 127)⟩,⟨⟨(R Z749 u16 16),(R Z5232 u87 87),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1756,Z5779,Z1756,Z1756⟩,⟨(R u113 Z2556 113),(R Z7782 u40 40),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3517⟩,⟨⟨(R Z1091 u87 87),(R Z5365 u84 84),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1943,Z6574,Z1943,Z1943⟩,Z2774,Z3774⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4382 u87 87),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1410,(R Z5529 u87 87),Z1410,Z1410⟩,⟨(R u107 Z2230 107),(R Z7158 u40 40),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u127 (R u107 Z3042 107) 127)⟩,⟨⟨(R u107 (R u76 Z545 76) 107),Z4628,(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨Z1574,Z5703,Z1574,Z1574⟩,⟨(R (R Z2457 u16 16) u40 40),(R Z7373 u16 16),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5271,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u107 Z1815 107),Z5824,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2626,(R Z7848 u64 64),Z2626,Z2626⟩,Z3586⟩,⟨⟨(R u24 Z1149 24),(R Z5394 u84 84),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1988,(R Z6770 u16 16),Z1988,Z1988⟩,Z2810,Z3847⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4474,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1452 90),(R Z5549 u87 87),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u107 Z2271 107),(R (R Z7301 u16 16) u40 40),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3095⟩,⟨⟨(R u76 (R Z613 u74 74) 76),Z4696,(R u76 (R Z613 u74 74) 76),(R u76 (R Z613 u74 74) 76)⟩,⟨(R u127 Z1614 127),Z5728,(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R u113 Z2506 113),Z7444,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3324⟩,⟨⟨Z941,Z5308,Z941,Z941⟩,⟨Z1866,(R Z6005 u40 40),Z1866,Z1866⟩,Z2675,Z3641⟩,⟨⟨(R u24 Z1210 24),(R (R Z5426 u22 22) u87 87),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R Z2043 u111 111),(R Z6833 u40 40),(R Z2043 u111 111),(R Z2043 u111 111)⟩,Z2868,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4196 u22 22),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u24 (R u8 Z1221 8) 24),(R Z5444 u22 22),(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,⟨Z2076,Z6851,Z2076,Z2076⟩,Z2877⟩,⟨⟨(R u78 Z281 78),Z4492,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1468,(R Z5557 u87 87),Z1468,Z1468⟩,⟨(R u107 Z2276 107),(R Z7310 u16 16),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3103⟩,⟨⟨Z618,Z4715,Z618,Z618⟩,⟨(R u24 Z1630 24),Z5738,(R u24 Z1630 24),(R u24 Z1630 24)⟩,⟨(R u113 Z2511 113),Z7522,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3372⟩,⟨⟨(R (R Z983 u84 84) u87 87),(R (R Z5318 u22 22) u84 84),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1874,Z6118,Z1874,Z1874⟩,(R Z2680 u84 84),Z3670⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4248,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u90 Z1338 90),(R Z5466 u22 22),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6927 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R Z2968 u26 26)⟩,⟨⟨Z320,Z4536,Z320,Z320⟩,⟨Z1516,Z5658,Z1516,Z1516⟩,⟨(R u109 Z2323 109),(R Z7329 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u78 Z713 78),(R Z5212 u22 22),(R u78 Z713 78),(R u78 Z713 78)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5765,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2529 49),(R Z7699 u40 40),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3467⟩,⟨⟨(R u24 Z1007 24),(R (R Z5336 u84 84) u87 87),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1890,Z6410,Z1890,Z1890⟩,(R Z2757 u22 22),Z3733⟩⟩,⟨⟨⟨(R Z87 u74 74),(R Z4308 u84 84),(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1383,(R Z5499 u22 22),Z1383,Z1383⟩,⟨(R u43 Z2213 43),Z7087,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2993⟩,⟨⟨(R (R (R Z480 u12 12) u14 14) u26 26),Z4580,(R (R (R Z480 u12 12) u14 14) u26 26),(R (R (R Z480 u12 12) u14 14) u26 26)⟩,⟨(R u90 Z1556 90),Z5681,(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R Z7361 u16 16) u64 64),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,(R u127 (R Z3258 u111 111) 127)⟩,⟨⟨(R Z774 u111 111),Z5250,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1772,Z5786,Z1772,Z1772⟩,⟨(R u49 Z2578 49),(R Z7805 u40 40),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3546⟩,⟨⟨Z1128,(R Z5373 u84 84),Z1128,Z1128⟩,⟨(R Z1966 u40 40),(R Z6725 u40 40),(R Z1966 u40 40),(R Z1966 u40 40)⟩,Z2779,Z3811⟩⟩,⟨⟨⟨(R u76 Z176 76),(R Z4400 u87 87),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1422,(R Z5537 u87 87),Z1422,Z1422⟩,⟨(R u107 Z2239 107),(R (R Z7179 u16 16) u74 74),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u107 Z556 107),Z4652,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1583,Z5712,Z1583,Z1583⟩,⟨Z2481,(R (R Z7383 u16 16) u40 40),Z2481,Z2481⟩,Z3302⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5279,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z1830 107),Z5840,(R u107 Z1830 107),(R u107 Z1830 107)⟩,Z2648,Z3613⟩,⟨⟨(R u24 Z1155 24),(R Z5408 u84 84),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1993,(R Z6776 u16 16),Z1993,Z1993⟩,(R u127 Z2821 127),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4212,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1276 u26 26),(R Z5451 u22 22),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2081,(R Z6869 u40 40),Z2081,Z2081⟩,(R Z2888 u88 88)⟩,⟨⟨(R u78 Z291 78),Z4504,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1474,(R Z5569 u87 87),Z1474,Z1474⟩,⟨(R u45 Z2300 45),(R (R Z7314 u16 16) u40 40),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z5194 u84 84) u87 87),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1654,Z5743,Z1654,Z1654⟩,⟨(R u113 Z2515 113),Z7534,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3412⟩,⟨⟨(R Z988 u87 87),(R (R Z5322 u22 22) u84 84),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1878,(R Z6242 u16 16),Z1878,Z1878⟩,(R u49 Z2688 49),Z3680⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4260 u84 84) u87 87),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u90 Z1346 90),(R Z5470 u22 22),(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7030 u64 64),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2973⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4554,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),Z5663,(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨(R u109 Z2327 109),(R Z7345 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3195⟩,⟨⟨(R u78 Z721 78),(R Z5219 u22 22),(R u78 Z721 78),(R u78 Z721 78)⟩,⟨Z1731,Z5770,Z1731,Z1731⟩,⟨(R u113 Z2549 113),Z7733,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3493⟩,⟨⟨(R Z1063 u22 22),(R Z5353 u84 84),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1913,(R Z6426 u40 40),Z1913,Z1913⟩,Z2763,Z3759⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4330 u22 22),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1388,(R Z5521 u87 87),Z1388,Z1388⟩,⟨(R u43 Z2222 43),Z7129,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u43 Z3009 43)⟩,⟨⟨(R (R (R Z485 u12 12) u14 14) u26 26),Z4600,(R (R (R Z485 u12 12) u14 14) u26 26),(R (R (R Z485 u12 12) u14 14) u26 26)⟩,⟨Z1560,Z5687,Z1560,Z1560⟩,⟨(R u109 Z2363 109),(R Z7365 u16 16),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u127 (R Z3263 u111 111) 127)⟩,⟨⟨(R u78 Z807 78),Z5256,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1779,Z5800,Z1779,Z1779⟩,⟨(R u113 Z2602 113),(R Z7826 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3557⟩,⟨⟨Z1140,(R Z5377 u84 84),Z1140,Z1140⟩,⟨Z1976,(R Z6747 u64 64),Z1976,Z1976⟩,Z2783,Z3818⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4414 u87 87),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u90 Z1440 90),(R Z5542 u87 87),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u43 Z2244 43),(R (R Z7259 u40 40) u74 74),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R Z3077 u64 64)⟩,⟨⟨(R u76 Z597 76),Z4668,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1599,Z5719,Z1599,Z1599⟩,⟨(R u49 Z2490 49),(R (R (R Z7387 u16 16) u40 40) u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3307⟩,⟨⟨(R (R Z905 u22 22) u26 26),Z5283,(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨Z1853,Z5853,Z1853,Z1853⟩,Z2659,Z3618⟩,⟨⟨Z1160,(R Z5413 u84 84),Z1160,Z1160⟩,⟨(R Z2017 u40 40),Z6783,(R Z2017 u40 40),(R Z2017 u40 40)⟩,Z2840,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4220,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u90 Z1283 90),(R Z5457 u22 22),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2089,(R (R Z6873 u40 40) u64 64),Z2089,Z2089⟩,(R u49 Z2902 49)⟩,⟨⟨Z300,Z4516,Z300,Z300⟩,⟨Z1490,(R Z5577 u87 87),Z1490,Z1490⟩,⟨(R u45 Z2310 45),(R Z7318 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u127 (R u109 Z3145 109) 127)⟩,⟨⟨(R u109 Z657 109),(R Z5202 u84 84),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1672 u88 88),Z5756,(R Z1672 u88 88),(R Z1672 u88 88)⟩,⟨(R u113 Z2519 113),(R Z7599 u40 40),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3418⟩,⟨⟨(R u24 Z994 24),(R (R Z5328 u84 84) u87 87),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1882,(R (R Z6269 u16 16) u40 40),Z1882,Z1882⟩,(R u113 Z2713 113),Z3707⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4274 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u90 (R Z1356 u74 74) 90),(R Z5482 u22 22),(R u90 (R Z1356 u74 74) 90),(R u90 (R Z1356 u74 74) 90)⟩,⟨Z2176,(R Z7058 u16 16),Z2176,Z2176⟩,Z2983⟩,⟨⟨(R u8 Z354 8),Z4564,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u90 Z1546 90),Z5667,(R u90 Z1546 90),(R u90 Z1546 90)⟩,⟨(R u45 Z2331 45),(R (R Z7352 u16 16) u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3209⟩,⟨⟨(R Z746 u16 16),(R Z5225 u87 87),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1749,Z5775,Z1749,Z1749⟩,⟨(R u113 Z2553 113),(R Z7775 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3500⟩,⟨⟨Z1077,(R Z5359 u84 84),Z1077,Z1077⟩,⟨(R u109 Z1930 109),Z6442,(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2771,Z3763⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4360 u22 22),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1397,(R Z5525 u87 87),Z1397,Z1397⟩,⟨(R u107 Z2226 107),(R Z7144 u64 64),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u107 Z3035 107)⟩,⟨⟨(R u43 Z531 43),Z4616,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u78 Z1565 78),Z5696,(R u78 Z1565 78),(R u78 Z1565 78)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7370 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u78 Z819 78),Z5266,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1784,Z5812,Z1784,Z1784⟩,⟨(R u113 Z2614 113),Z7844,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3581⟩,⟨⟨(R Z1145 u88 88),(R Z5385 u84 84),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1983,(R Z6766 u16 16),Z1983,Z1983⟩,Z2787,Z3830⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4471,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1446,(R Z5546 u87 87),Z1446,Z1446⟩,⟨(R u43 Z2250 43),(R Z7297 u16 16),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3083⟩,⟨⟨(R u76 Z610 76),Z4684,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨(R u127 Z1608 127),Z5723,(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨(R u49 Z2496 49),(R Z7392 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3318⟩,⟨⟨(R u90 Z927 90),Z5301,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R Z1862 u40 40),Z5864,(R Z1862 u40 40),(R Z1862 u40 40)⟩,Z2666,Z3635⟩,⟨⟨(R u24 (R u8 Z1207 8) 24),(R (R Z5423 u22 22) u87 87),(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨Z2026,(R Z6800 u40 40),Z2026,Z2026⟩,(R u24 Z2853 24),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4236,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1306,(R Z5461 u22 22),Z1306,Z1306⟩,⟨(R Z2098 u72 72),(R Z6918 u16 16),(R Z2098 u72 72),(R Z2098 u72 72)⟩,Z2942⟩,⟨⟨(R u8 Z308 8),Z4524,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1507,Z5654,Z1507,Z1507⟩,⟨(R u109 Z2315 109),(R Z7323 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3158⟩,⟨⟨(R u109 Z664 109),(R Z5206 u84 84),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z1677 u88 88),Z5761,(R Z1677 u88 88),(R Z1677 u88 88)⟩,⟨(R u49 Z2525 49),(R Z7612 u40 40),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3462⟩,⟨⟨(R u24 Z1000 24),(R (R Z5332 u84 84) u87 87),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1886,Z6330,Z1886,Z1886⟩,Z2731,Z3716⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4296 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1361,(R Z5488 u22 22),Z1361,Z1361⟩,⟨(R Z2204 u74 74),(R Z7065 u16 16),(R Z2204 u74 74),(R Z2204 u74 74)⟩,(R u90 Z2988 90)⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),Z4572,(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨(R u90 (R u78 Z1551 78) 90),Z5674,(R u90 (R u78 Z1551 78) 90),(R u90 (R u78 Z1551 78) 90)⟩,⟨(R u45 Z2337 45),(R (R Z7356 u16 16) u40 40),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u127 Z3242 127)⟩,⟨⟨Z750,(R Z5233 u87 87),Z750,Z750⟩,⟨Z1768,Z5780,Z1768,Z1768⟩,⟨(R u113 Z2557 113),(R Z7784 u40 40),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3521⟩,⟨⟨Z1093,(R Z5367 u84 84),Z1093,Z1093⟩,⟨Z1949,(R Z6578 u40 40),Z1949,Z1949⟩,Z2775,Z3793⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4384 u87 87),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1411,(R Z5530 u87 87),Z1411,Z1411⟩,⟨(R u107 Z2232 107),(R Z7159 u40 40),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u127 (R u107 Z3044 107) 127)⟩,⟨⟨(R u107 (R u76 Z547 76) 107),Z4632,(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨Z1575,Z5708,Z1575,Z1575⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7374 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R u127 Z3298 127)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5272,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u107 Z1818 107),Z5825,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2628,(R Z7850 u64 64),Z2628,Z2628⟩,Z3589⟩,⟨⟨(R u24 Z1151 24),(R Z5403 u84 84),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1989,(R Z6771 u16 16),Z1989,Z1989⟩,(R u127 Z2815 127),Z3848⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4475,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 (R u76 Z1455 76) 90),(R Z5552 u87 87),(R u90 (R u76 Z1455 76) 90),(R u90 (R u76 Z1455 76) 90)⟩,⟨(R u107 (R u76 Z2272 76) 107),(R Z7302 u16 16),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,Z3096⟩,⟨⟨(R u76 (R Z614 u74 74) 76),Z4700,(R u76 (R Z614 u74 74) 76),(R u76 (R Z614 u74 74) 76)⟩,⟨(R u127 Z1617 127),Z5730,(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u113 Z2507 113),Z7448,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3325⟩,⟨⟨Z957,(R (R (R Z5313 u22 22) u84 84) u87 87),Z957,Z957⟩,⟨Z1867,(R Z6006 u40 40),Z1867,Z1867⟩,(R Z2676 u84 84),Z3644⟩,⟨⟨(R u24 (R u8 Z1211 8) 24),(R (R Z5427 u22 22) u87 87),(R u24 (R u8 Z1211 8) 24),(R u24 (R u8 Z1211 8) 24)⟩,⟨(R Z2044 u111 111),Z6839,(R Z2044 u111 111),(R Z2044 u111 111)⟩,Z2869,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4200 u87 87),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u24 (R Z1223 u22 22) 24),(R Z5448 u22 22),(R u24 (R Z1223 u22 22) 24),(R u24 (R Z1223 u22 22) 24)⟩,⟨Z2077,(R Z6855 u64 64),Z2077,Z2077⟩,Z2878⟩,⟨⟨(R u78 Z282 78),Z4496,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1471,(R Z5560 u87 87),Z1471,Z1471⟩,⟨(R u107 (R u76 Z2277 76) 107),(R Z7311 u16 16),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,Z3105⟩,⟨⟨(R u45 Z631 45),Z4716,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u24 Z1636 24),Z5739,(R u24 Z1636 24),(R u24 Z1636 24)⟩,⟨(R u113 Z2512 113),Z7531,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3376⟩,⟨⟨(R (R Z984 u84 84) u87 87),(R (R Z5319 u22 22) u84 84),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1875,(R Z6146 u40 40),Z1875,Z1875⟩,Z2681,Z3671⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4254 u22 22) u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u90 Z1340 90),(R Z5467 u22 22),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6991 u64 64),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R Z2970 u26 26)⟩,⟨⟨Z341,Z4540,Z341,Z341⟩,⟨Z1517,Z5659,Z1517,Z1517⟩,⟨(R u109 Z2324 109),(R (R Z7331 u16 16) u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u78 (R Z718 u74 74) 78),(R Z5216 u22 22),(R u78 (R Z718 u74 74) 78),(R u78 (R Z718 u74 74) 78)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5766,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2530 49),(R Z7704 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3488⟩,⟨⟨(R u24 Z1008 24),(R (R Z5337 u84 84) u87 87),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u45 Z1892 45),Z6414,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R Z2759 u22 22),Z3735⟩⟩,⟨⟨⟨Z88,(R (R Z4314 u22 22) u87 87),Z88,Z88⟩,⟨Z1384,(R Z5500 u22 22),Z1384,Z1384⟩,⟨(R u43 Z2214 43),(R Z7094 u64 64),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z2999⟩,⟨⟨(R (R (R Z482 u12 12) u14 14) u26 26),Z4582,(R (R (R Z482 u12 12) u14 14) u26 26),(R (R (R Z482 u12 12) u14 14) u26 26)⟩,⟨(R u90 (R u78 Z1557 78) 90),Z5682,(R u90 (R u78 Z1557 78) 90),(R u90 (R u78 Z1557 78) 90)⟩,⟨(R u109 Z2360 109),(R Z7362 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u127 (R Z3260 u111 111) 127)⟩,⟨⟨(R Z776 u111 111),Z5252,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1774,Z5793,Z1774,Z1774⟩,⟨(R u49 Z2579 49),(R Z7811 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3547⟩,⟨⟨Z1131,(R Z5374 u84 84),Z1131,Z1131⟩,⟨(R Z1967 u40 40),(R Z6730 u64 64),(R Z1967 u40 40),(R Z1967 u40 40)⟩,Z2780,Z3813⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4404 u87 87),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1431,(R Z5538 u87 87),Z1431,Z1431⟩,⟨(R u107 Z2240 107),(R (R Z7180 u16 16) u74 74),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u107 Z557 107),Z4656,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1584,Z5713,Z1584,Z1584⟩,⟨(R Z2483 u111 111),(R (R Z7384 u16 16) u40 40),(R Z2483 u111 111),(R Z2483 u111 111)⟩,Z3303⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5280,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1833,Z5841,Z1833,Z1833⟩,Z2650,Z3614⟩,⟨⟨(R u24 Z1156 24),(R Z5409 u84 84),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨Z1994,(R Z6777 u16 16),Z1994,Z1994⟩,(R u127 Z2827 127),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4214,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1278 u26 26),(R Z5452 u22 22),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2083,(R Z6870 u40 40),Z2083,Z2083⟩,(R Z2889 u88 88)⟩,⟨⟨Z292,Z4506,Z292,Z292⟩,⟨Z1475,(R Z5570 u87 87),Z1475,Z1475⟩,⟨(R u45 Z2301 45),(R Z7315 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z5197 u84 84),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1655,Z5748,Z1655,Z1655⟩,⟨(R u113 Z2516 113),Z7537,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3413⟩,⟨⟨(R u24 Z990 24),(R (R Z5323 u22 22) u84 84),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1879,(R Z6254 u16 16),Z1879,Z1879⟩,(R u49 Z2694 49),Z3682⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4268 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u90 Z1348 90),(R Z5471 u22 22),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2155,(R Z7054 u16 16),Z2155,Z2155⟩,(R u90 Z2976 90)⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z4556,(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨(R (R Z1541 u22 22) u26 26),Z5664,(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,⟨(R (R u109 Z2328 109) u111 111),(R (R Z7347 u16 16) u40 40),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,Z3205⟩,⟨⟨(R u78 (R Z722 u74 74) 78),(R Z5220 u22 22),(R u78 (R Z722 u74 74) 78),(R u78 (R Z722 u74 74) 78)⟩,⟨Z1742,Z5771,Z1742,Z1742⟩,⟨(R u113 Z2550 113),(R Z7735 u40 40),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3495⟩,⟨⟨(R Z1064 u22 22),(R Z5355 u84 84),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨(R u109 Z1918 109),Z6430,(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2764,Z3760⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4332 u22 22),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1391,(R Z5522 u87 87),Z1391,Z1391⟩,⟨(R u43 Z2223 43),(R Z7131 u40 40),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u107 Z3028 107)⟩,⟨⟨Z512,Z4604,Z512,Z512⟩,⟨(R u78 Z1561 78),Z5690,(R u78 Z1561 78),(R u78 Z1561 78)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z7367 u16 16),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u76 Z809 76),Z5258,(R u76 Z809 76),(R u76 Z809 76)⟩,⟨Z1780,Z5802,Z1780,Z1780⟩,⟨(R u113 Z2603 113),(R Z7833 u40 40),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3560⟩,⟨⟨(R Z1142 u88 88),(R Z5378 u84 84),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1979,(R (R Z6758 u40 40) u74 74),Z1979,Z1979⟩,Z2784,Z3823⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4416 u87 87),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u90 (R u76 Z1442 76) 90),(R Z5543 u87 87),(R u90 (R u76 Z1442 76) 90),(R u90 (R u76 Z1442 76) 90)⟩,⟨(R u43 Z2245 43),(R (R Z7286 u64 64) u74 74),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R Z3078 u64 64)⟩,⟨⟨(R u76 Z599 76),Z4676,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u127 Z1602 127),Z5720,(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R u49 Z2491 49),(R Z7388 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3309⟩,⟨⟨(R Z906 u22 22),Z5286,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R Z1858 u40 40),Z5857,(R Z1858 u40 40),(R Z1858 u40 40)⟩,Z2660,Z3619⟩,⟨⟨Z1161,(R (R Z5419 u22 22) u87 87),Z1161,Z1161⟩,⟨(R Z2018 u40 40),Z6784,(R Z2018 u40 40),(R Z2018 u40 40)⟩,Z2841,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4224,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u90 Z1284 90),(R Z5458 u22 22),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2092,(R Z6885 u16 16),Z2092,Z2092⟩,(R u113 Z2924 113)⟩,⟨⟨(R u8 Z302 8),Z4518,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1493,(R Z5579 u87 87),Z1493,Z1493⟩,⟨(R u45 Z2311 45),(R (R Z7319 u16 16) u64 64),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u127 (R u109 Z3147 109) 127)⟩,⟨⟨(R u109 Z659 109),(R Z5203 u84 84),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1673 u88 88),Z5757,(R Z1673 u88 88),(R Z1673 u88 88)⟩,⟨(R u113 Z2521 113),Z7602,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3420⟩,⟨⟨(R u24 Z995 24),(R (R Z5329 u84 84) u87 87),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1883,(R Z6274 u16 16),Z1883,Z1883⟩,(R u113 Z2714 113),Z3708⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4276 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u90 (R Z1358 u74 74) 90),(R Z5483 u22 22),(R u90 (R Z1358 u74 74) 90),(R u90 (R Z1358 u74 74) 90)⟩,⟨Z2178,(R Z7059 u16 16),Z2178,Z2178⟩,Z2984⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z4566,(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨Z1547,Z5668,Z1547,Z1547⟩,⟨(R u45 Z2332 45),(R Z7353 u16 16),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3210⟩,⟨⟨(R Z747 u16 16),(R Z5227 u87 87),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1754,Z5776,Z1754,Z1754⟩,⟨(R u113 Z2554 113),(R Z7776 u40 40),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3501⟩,⟨⟨(R Z1089 u87 87),(R Z5361 u84 84),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u109 Z1931 109),(R Z6446 u64 64),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2772,Z3764⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4364 u22 22),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1401,(R Z5526 u87 87),Z1401,Z1401⟩,⟨(R u107 Z2228 107),(R Z7151 u64 64),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u127 (R u107 Z3037 107) 127)⟩,⟨⟨(R Z533 u12 12),Z4624,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1572,Z5698,Z1572,Z1572⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7371 u16 16) u40 40),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u76 Z822 76),Z5269,(R u76 Z822 76),(R u76 Z822 76)⟩,⟨(R u43 Z1789 43),Z5814,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2616 113),(R Z7845 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3582⟩,⟨⟨Z1146,(R Z5386 u84 84),Z1146,Z1146⟩,⟨Z1985,(R Z6768 u16 16),Z1985,Z1985⟩,Z2797,Z3842⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4472,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u76 Z1449 76),(R Z5547 u87 87),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u107 Z2269 107),(R Z7298 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3089⟩,⟨⟨(R u76 Z611 76),Z4688,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1610,Z5726,Z1610,Z1610⟩,⟨(R u49 Z2499 49),Z7402,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3322⟩,⟨⟨(R Z932 u84 84),Z5303,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1863 u40 40),Z5970,(R Z1863 u40 40),(R Z1863 u40 40)⟩,Z2668,Z3637⟩,⟨⟨(R u24 Z1208 24),(R (R Z5424 u22 22) u87 87),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2028,Z6801,Z2028,Z2028⟩,(R (R Z2861 u40 40) u64 64),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4238,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u90 Z1334 90),(R Z5462 u22 22),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R Z2099 u72 72),(R Z6919 u16 16),(R Z2099 u72 72),(R Z2099 u72 72)⟩,Z2946⟩,⟨⟨(R u8 Z309 8),Z4526,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1513,Z5655,Z1513,Z1513⟩,⟨(R u109 Z2316 109),(R Z7324 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3176⟩,⟨⟨(R u78 Z699 78),(R (R Z5208 u22 22) u87 87),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1678,Z5762,Z1678,Z1678⟩,⟨(R u49 Z2526 49),(R Z7620 u40 40),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3463⟩,⟨⟨(R u24 Z1001 24),(R (R Z5333 u84 84) u87 87),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1887,Z6350,Z1887,Z1887⟩,Z2734,Z3718⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4300 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1362,(R Z5492 u22 22),Z1362,Z1362⟩,⟨(R Z2205 u74 74),(R Z7066 u16 16),(R Z2205 u74 74),(R Z2205 u74 74)⟩,(R u90 Z2990 90)⟩,⟨⟨(R u1 Z414 1),Z4574,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1552 90),Z5675,(R u90 Z1552 90),(R u90 Z1552 90)⟩,⟨(R u109 Z2356 109),(R Z7357 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u127 Z3244 127)⟩,⟨⟨Z758,Z5247,Z758,Z758⟩,⟨Z1769,Z5781,Z1769,Z1769⟩,⟨(R u113 Z2558 113),(R Z7785 u40 40),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3522⟩,⟨⟨(R Z1094 u87 87),(R Z5368 u84 84),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1962,Z6594,Z1962,Z1962⟩,Z2776,Z3794⟩⟩,⟨⟨⟨Z139,(R Z4388 u87 87),Z139,Z139⟩,⟨Z1413,(R Z5532 u87 87),Z1413,Z1413⟩,⟨(R u107 Z2233 107),(R Z7160 u40 40),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u107 Z3045 107)⟩,⟨⟨(R u107 (R u76 Z548 76) 107),Z4636,(R u107 (R u76 Z548 76) 107),(R u107 (R u76 Z548 76) 107)⟩,⟨Z1577,Z5709,Z1577,Z1577⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z7375 u16 16),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5273,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u107 Z1819 107),Z5826,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2645,(R Z7851 u64 64),Z2645,Z2645⟩,Z3598⟩,⟨⟨(R u24 Z1152 24),(R Z5404 u84 84),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z1990,(R (R Z6773 u16 16) u40 40),Z1990,Z1990⟩,Z2816,Z3854⟩⟩,⟨⟨⟨Z244,Z4476,Z244,Z244⟩,⟨(R u76 Z1458 76),(R Z5554 u87 87),(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R u107 Z2273 107),(R (R Z7306 u16 16) u64 64),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3099⟩,⟨⟨(R u76 (R Z615 u74 74) 76),Z4704,(R u76 (R Z615 u74 74) 76),(R u76 (R Z615 u74 74) 76)⟩,⟨(R Z1619 u87 87),Z5732,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u113 Z2508 113),(R Z7455 u40 40),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3326⟩,⟨⟨Z958,(R (R Z5315 u22 22) u84 84),Z958,Z958⟩,⟨Z1869,(R Z6007 u40 40),Z1869,Z1869⟩,(R Z2677 u84 84),Z3653⟩,⟨⟨(R u24 (R u8 Z1218 8) 24),(R (R Z5428 u22 22) u87 87),(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨(R Z2046 u111 111),(R Z6842 u40 40),(R Z2046 u111 111),(R Z2046 u111 111)⟩,Z2871,(R Z4190 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23289 ok23289)
