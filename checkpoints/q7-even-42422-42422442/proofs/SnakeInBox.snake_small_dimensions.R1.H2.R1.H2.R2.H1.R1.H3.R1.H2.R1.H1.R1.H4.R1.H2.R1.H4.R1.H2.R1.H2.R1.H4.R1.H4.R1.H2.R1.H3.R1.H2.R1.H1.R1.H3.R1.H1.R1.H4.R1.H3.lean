import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s36818 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244303) (lf 936830091722686484) (lf 57349)) (node (lf 855771350710796430) (lf 1008913531397734458) (lf 8781587031169715273788) (lf 855771350710796430)) (node (lf 94905178124558541550600218) (lf 1117009263874179100) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778271) (lf 127557509644344) (lf 778271) (lf 778271))) (node (node (lf 84122371432583) (lf 3293511) (lf 882808891795603516) (lf 84122371432583)) (node (lf 128104447402149) (lf 6346436645261274316816) (lf 128104447402149) (lf 128104447402149)) (node (lf 8412670170696942895236) (lf 1116985074618056744) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66528037642281) (lf 7674701293364533772296) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 7600770206283894702214) (lf 878285499884830736) (lf 6936741474914936373286) (lf 7600770206283894702214)) (node (lf 130304007577765) (lf 83567984214040) (lf 130304007577765) (lf 130304007577765)) (node (lf 1071971074416656582) (lf 9150666019036560490540) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 132507192090831) (lf 8707628891700623392780) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 116558434312324) (lf 1080971123556745246) (lf 855780690384846896) (lf 116558434312324)) (node (lf 4094107699) (lf 819741997224149020) (lf 4094107699) (lf 4094107699)) (node (lf 974871) (lf 9150593969139103825978) (lf 974871) (lf 974871)) (node (lf 16712130743) (lf 6936768483318561112078) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 1335443) (lf 3473693) (lf 855774099891798052) (lf 1335443)) (node (lf 1400995) (lf 136352529055820) (lf 1400995) (lf 1400995)) (node (lf 33539064438813) (lf 9150359766565317345310) (lf 33539064438813) (lf 33539064438813)) (node (lf 1876163) (lf 6936642379230459625480) (lf 1876163) (lf 1876163))) (node (node (lf 7379454317793767399558) (lf 3391829) (lf 6567788577942053109796) (lf 7379454317793767399558)) (node (lf 25841543503883) (lf 7822194185559232315408) (lf 25841543503883) (lf 25841543503883)) (node (lf 99135164195684672269221896) (lf 8855392010868080934952) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 136904835899561) (lf 6493920523659648335884) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10035389073414974177288) (lf 1008913528579162128) (lf 7010609516003201613862) (lf 10035389073414974177288)) (node (lf 61026184060967) (lf 7379454317788934766616) (lf 61026184060967) (lf 61026184060967)) (node (lf 53331750395977) (lf 954873077803057198) (lf 53331750395977) (lf 53331750395977)) (node (lf 7584210993) (lf 7674647252368028483596) (lf 7584210993) (lf 7584210993))) (node (node (lf 1253401) (lf 94568939110444) (lf 8781713125362212110384) (lf 1253401)) (node (lf 4093943829) (lf 1008898681950502940) (lf 4093943829) (lf 4093943829)) (node (lf 8120901717) (lf 1008922871206674508) (lf 8120901717) (lf 8120901717)) (node (lf 1121531563521933528) (lf 8560136005003482988558) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 13221568645) (lf 3309863) (lf 792727003643379754) (lf 13221568645)) (node (lf 88859811084653856798556166) (lf 6198790635077291409424) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1564831) (lf 8264979101420431556638) (lf 1564831) (lf 1564831)) (node (lf 7047258149) (lf 738665109437841416) (lf 7047258149) (lf 7047258149))) (node (node (lf 7453250302387237781643) (lf 3539297) (lf 792723698129174564) (lf 7453250302387237781643)) (node (lf 33538393350187) (lf 9150404794865009737744) (lf 33538393350187) (lf 33538393350187)) (node (lf 8560226109437932765320) (lf 819749695282135084) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449960491) (lf 855771899526365196) (lf 7449960491) (lf 7449960491))) (node (node (lf 114909770817677) (lf 1080971123154092056) (lf 8781442906086034505770) (lf 114909770817677)) (node (lf 26941189333009) (lf 900803493190025240) (lf 26941189333009) (lf 26941189333009)) (node (lf 132506252353737) (lf 8264979114614571089974) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507057856721) (lf 8707709956493916209164) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 972865490711134344) (lf 100066497314862) (lf 7231979458684443410482) (lf 972865490711134344)) (node (lf 105015642841255) (lf 5100650524) (lf 105015642841255) (lf 105015642841255)) (node (lf 14564270233) (lf 950362884595482632) (lf 14564270233) (lf 14564270233)) (node (lf 16577847487) (lf 6493992585651732906004) (lf 16577847487) (lf 16577847487)))) (node (node (node (lf 13355786375) (lf 3522869) (lf 1098975076840013872) (lf 13355786375)) (node (lf 31338833174537) (lf 900799095143366672) (lf 31338833174537) (lf 31338833174537)) (node (lf 1614019) (lf 6715389554328785485864) (lf 1614019) (lf 1614019)) (node (lf 1892455) (lf 7674638242969750470664) (lf 1892455) (lf 1892455))) (node (node (lf 774698310208405636) (lf 3211631) (lf 936838887815708708) (lf 774698310208405636)) (node (lf 59927477723173) (lf 1080943082922934288) (lf 59927477723173) (lf 59927477723173)) (node (lf 100344827939109294114947140) (lf 8265042159511796252716) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16175177963) (lf 8781388846397831544844) (lf 16175177963) (lf 16175177963))) (node (node (lf 12013756563) (lf 123158389325852) (lf 7231970447087142141994) (lf 12013756563)) (node (lf 11879653521) (lf 7822320290746845429784) (lf 11879653521) (lf 11879653521)) (node (lf 1744981) (lf 9150593966940080570422) (lf 1744981) (lf 1744981)) (node (lf 8121131123) (lf 936836692953399310) (lf 8121131123) (lf 8121131123))) (node (node (lf 85837127663780156267462668) (lf 954870335600754742) (lf 1062953972912341048) (lf 85837127663780156267462668)) (node (lf 66524279136281) (lf 954865381221548060) (lf 66524279136281) (lf 66524279136281)) (node (lf 1728715) (lf 116010289201200) (lf 1728715) (lf 1728715)) (node (lf 3293443) (lf 6936741465019331723284) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1106053) (lf 3440913) (lf 7674692292762348781588) (lf 1106053)) (node (lf 15100813471) (lf 1116999922454822970) (lf 8781713131959281877052) (lf 15100813471)) (node (lf 103916399583387) (lf 6346436652957855711262) (lf 103916399583387) (lf 103916399583387)) (node (lf 123709622460577) (lf 720652915320127496) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 84122371432581) (lf 3457353) (lf 1098981673909780540) (lf 84122371432581)) (node (lf 97318121808009) (lf 7379454313390888255504) (lf 97318121808009) (lf 97318121808009)) (node (lf 98531217785703672605851654) (lf 8855256902879259574312) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108807456308923179341512744) (lf 8781587002582412951560) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 927828394254614662) (lf 878294295977984016) (lf 792724797640802342) (lf 927828394254614662)) (node (lf 130303739076749) (lf 1080947480969052184) (lf 130303739076749) (lf 130303739076749)) (node (lf 1071970524325265550) (lf 954863182198259758) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16040943823) (lf 792710503989641228) (lf 16040943823) (lf 16040943823))) (node (node (lf 1677910023) (lf 107213658374184) (lf 7010609521500759752752) (lf 1677910023)) (node (lf 4094058533) (lf 927828389891653660) (lf 4094058533) (lf 4094058533)) (node (lf 2023641) (lf 1080973869248512072) (lf 2023641) (lf 2023641)) (node (lf 2023607) (lf 6936777490517815869454) (lf 2023607) (lf 2023607)))) (node (node (node (lf 872488965) (lf 3440927) (lf 1062939682751217700) (lf 872488965)) (node (lf 88255274378863047984037892) (lf 1080977173353726030) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12685107373) (lf 1080950779504082974) (lf 12685107373) (lf 12685107373)) (node (lf 1892547) (lf 765699906710355976) (lf 1892547) (lf 1892547))) (node (node (lf 2885787659) (lf 3539285) (lf 8707610890496253411364) (lf 2885787659)) (node (lf 90068884478223274941366282) (lf 837748699420803088) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128107132035271) (lf 9150666016837537234984) (lf 128107132035271) (lf 128107132035271)) (node (lf 132506789159081) (lf 7231790286609372577804) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 79724190736521) (lf 878288798956634136) (lf 8707709970787567370278) (lf 79724190736521)) (node (lf 34637770743847) (lf 774702701878804504) (lf 34637770743847) (lf 34637770743847)) (node (lf 53331750395921) (lf 136347495530542) (lf 53331750395921) (lf 53331750395921)) (node (lf 7584194641) (lf 846753699786588172) (lf 7584194641) (lf 7584194641))) (node (node (lf 10330573028832560988180) (lf 837764099630121004) (lf 936846584397103154) (lf 10330573028832560988180)) (node (lf 11363716799950966112276) (lf 819749693805658140) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 6510288921) (lf 1117015860944044108) (lf 6510288921) (lf 6510288921)) (node (lf 136905708339416) (lf 738678309751390228) (lf 136905708339416) (lf 136905708339416)))) (node (node (node (lf 11074183301) (lf 3195179) (lf 882798996190953514) (lf 11074183301)) (node (lf 1035927981128999074) (lf 6862873421732043227152) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 12819341489) (lf 7822320294045380313118) (lf 12819341489) (lf 12819341489)) (node (lf 7852564549) (lf 6494001586253917896712) (lf 7852564549) (lf 7852564549))) (node (node (lf 15944059559941) (lf 3178857) (lf 8707655926492527198244) (lf 15944059559941)) (node (lf 24741897609229) (lf 7822257235954015617040) (lf 24741897609229) (lf 24741897609229)) (node (lf 1663051) (lf 8855256905078282829868) (lf 1663051) (lf 1663051)) (node (lf 16040943819) (lf 1062937482385784844) (lf 16040943819) (lf 16040943819))) (node (node (lf 6493974569610265067656) (lf 94568939094044) (lf 7010564482205951082538) (lf 6493974569610265067656)) (node (lf 62125695672337) (lf 1116976278525034520) (lf 62125695672337) (lf 62125695672337)) (node (lf 1080987069898670280) (lf 8855337975369133785142) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 1085498367919587536) (lf 7674728317161321299980) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 3959660571) (lf 109964249595950) (lf 8707800049377184710706) (lf 3959660571)) (node (lf 105015642742935) (lf 131948911902748) (lf 105015642742935) (lf 105015642742935)) (node (lf 1007709) (lf 116009215295500) (lf 1007709) (lf 1007709)) (node (lf 16510730430) (lf 7674584206371291693076) (lf 16510730430) (lf 16510730430)))) (node (node (node (lf 1122313) (lf 3506487) (lf 936846589766008882) (lf 1122313)) (node (lf 26940786647049) (lf 1008885487810871312) (lf 26940786647049) (lf 26940786647049)) (node (lf 46734412161093) (lf 7600833269868454576168) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449927719) (lf 7674647250169005228040) (lf 7449927719) (lf 7449927719))) (node (node (lf 1171471) (lf 3252619) (lf 7010609514903689986084) (lf 1171471)) (node (lf 90673421238059478307651596) (lf 8265096187314162008080) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100344827939109294114897932) (lf 954857684640301100) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16175177901) (lf 6567788564747913576460) (lf 16175177901) (lf 16175177901))) (node (node (lf 5704425491) (lf 774708756708950046) (lf 8781496949281563050026) (lf 5704425491)) (node (lf 1080961228892078224) (lf 1008889885857775640) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 102762974726248130400632852) (lf 8265042167208377647162) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443662549) (lf 6493992582353198022670) (lf 16443662549) (lf 16443662549))) (node (node (lf 10551960982613777399830) (lf 1080963977066709046) (lf 1098992666072973368) (lf 10551960982613777399830)) (node (lf 11511308765289750265880) (lf 954873077803057180) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1810525) (lf 1062965521542905892) (lf 1810525) (lf 1810525)) (node (lf 3547567) (lf 792714902036152340) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597573) (lf 3375385) (lf 7674728321559367811092) (lf 1597573)) (node (lf 15100813457) (lf 1008916280780783688) (lf 15100813457) (lf 15100813457)) (node (lf 102816351084699) (lf 774706000413687838) (lf 102816351084699) (lf 102816351084699)) (node (lf 123709555343520) (lf 630578718380752904) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 92919001391241) (lf 3440973) (lf 1062957274937262148) (lf 92919001391241)) (node (lf 792726454291169416) (lf 8264898028930557345808) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 8486430125394151096454) (lf 9150422822457658785832) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136905372803303) (lf 6493893502061884063756) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 44531361898509) (lf 819744752043212816) (lf 8707655927592038826022) (lf 44531361898509)) (node (lf 8707709974640019669132) (lf 6715326495137909162008) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62127843434573) (lf 900822184887795758) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856946281) (lf 7674638245168773726220) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10671562903) (lf 878304193193394216) (lf 8707709976285125509168) (lf 10671562903)) (node (lf 7852154917) (lf 1116979577059786780) (lf 7852154917) (lf 7852154917)) (node (lf 1728663) (lf 8855365006862502707272) (lf 1728663) (lf 1728663)) (node (lf 8121131065) (lf 846754799298215950) (lf 8121131065) (lf 8121131065)))) (node (node (node (lf 2483134469) (lf 3178789) (lf 792724804620124198) (lf 2483134469)) (node (lf 774711505958748292) (lf 1080980471888609364) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 34638576148511) (lf 7600878300367170224158) (lf 34638576148511) (lf 34638576148511)) (node (lf 1990851) (lf 882793497022201864) (lf 1990851) (lf 1990851))) (node (node (lf 10403029131) (lf 3359067) (lf 6936741473815424745508) (lf 10403029131)) (node (lf 129205167038635) (lf 1008885487811018768) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912455598217) (lf 94563100639276) (lf 114912455598217) (lf 114912455598217)) (node (lf 8855486620552901755048) (lf 9002677717688710758412) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 88520417992841) (lf 819744752580083736) (lf 6567833617236861780010) (lf 88520417992841)) (node (lf 61027123585067) (lf 774702703892070424) (lf 61027123585067) (lf 61027123585067)) (node (lf 62127843385361) (lf 1080980466318344238) (lf 62127843385361) (lf 62127843385361)) (node (lf 7584161841) (lf 1044912086343680012) (lf 7584161841) (lf 7584161841))) (node (node (lf 88520954929289) (lf 954857689941966892) (lf 1098976173398360114) (lf 88520954929289)) (node (lf 31339772796967) (lf 927836086473162780) (lf 31339772796967) (lf 31339772796967)) (node (lf 15101272277) (lf 9150539936938691559502) (lf 15101272277) (lf 15101272277)) (node (lf 16443613373) (lf 801728704534691860) (lf 16443613373) (lf 16443613373)))) (node (node (node (lf 1105927) (lf 3457325) (lf 1098971778305130538) (lf 1105927)) (node (lf 1384489) (lf 8855121781696298680336) (lf 1384489) (lf 1384489)) (node (lf 104466222547104) (lf 1080950779504328734) (lf 104466222547104) (lf 104466222547104)) (node (lf 15638241477) (lf 8560036922513145774088) (lf 15638241477) (lf 15638241477))) (node (node (lf 42334217805837) (lf 3309929) (lf 6936777502612443775012) (lf 42334217805837)) (node (lf 59926403964941) (lf 900799095412162576) (lf 59926403964941) (lf 59926403964941)) (node (lf 1053955576127045770) (lf 7600896322462261133356) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1941613) (lf 6272631652368769122316) (lf 1941613) (lf 1941613))) (node (node (lf 7674638256168252850312) (lf 107214597963804) (lf 9002812842170206535722) (lf 7674638256168252850312)) (node (lf 11216124826914795094032) (lf 8855256894083166552088) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1080987069898621072) (lf 1116992771199696950) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 1085497268139327664) (lf 6936642382528994508814) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 12550660251) (lf 131954482479150) (lf 855787287454646328) (lf 12550660251)) (node (lf 1107989974220161174) (lf 100060658843676) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 679963) (lf 116007872430092) (lf 679963) (lf 679963)) (node (lf 25770721376) (lf 747678905762365460) (lf 25770721376) (lf 25770721376)))) (node (node (node (lf 40134926016521) (lf 3178813) (lf 1098976176351641650) (lf 40134926016521)) (node (lf 57727112224777) (lf 6346391609265000529936) (lf 57727112224777) (lf 57727112224777)) (node (lf 97926681079912863791333380) (lf 9150359772062875484200) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257831) (lf 1062924286098341896) (lf 15638257831) (lf 15638257831))) (node (node (lf 43433863667727) (lf 3506553) (lf 8707709969688055742500) (lf 43433863667727)) (node (lf 103915460059301) (lf 9150666003643397701648) (lf 103915460059301) (lf 103915460059301)) (node (lf 100948774286038799349235726) (lf 7822347323339725979692) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129856700463) (lf 6494019602851450667020) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 5704491029) (lf 878301993499017246) (lf 8707908131370195288106) (lf 5704491029)) (node (lf 7717969971) (lf 8265096191712208519192) (lf 7717969971) (lf 7717969971)) (node (lf 8117540287063797563540) (lf 1116994970222952506) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1117027414004498644) (lf 6936723447322287325198) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 88521357582479) (lf 1116999922186387510) (lf 8707718990081450033212) (lf 88521357582479)) (node (lf 67624193466427) (lf 116553870311452) (lf 67624193466427) (lf 67624193466427)) (node (lf 6241820749) (lf 116009885696042) (lf 6241820749) (lf 6241820749)) (node (lf 3293449) (lf 801722101290909716) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1597575) (lf 3522841) (lf 792723705108496420) (lf 1597575)) (node (lf 352291) (lf 116559171977292) (lf 352291) (lf 352291)) (node (lf 846779546229620890) (lf 774706002426953758) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 106994141370981130044981282) (lf 8707493781512778776584) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 6198790635083801870468) (lf 3440975) (lf 1099005863165591656) (lf 6198790635083801870468)) (node (lf 1044931881915957384) (lf 6715389541134645952528) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 48933166948361) (lf 1080956277062467624) (lf 48933166948361) (lf 48933166948361)) (node (lf 128108608430249) (lf 720657313635139596) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 26939175837705) (lf 900827137522073616) (lf 8560090982201348735014) (lf 26939175837705)) (node (lf 26941189349391) (lf 9150296712871999160344) (lf 26941189349391) (lf 26941189349391)) (node (lf 44535523123217) (lf 1008908577555300398) (lf 44535523123217) (lf 44535523123217)) (node (lf 7584211049) (lf 9002803818478277361676) (lf 7584211049) (lf 7584211049))) (node (node (lf 12282159251) (lf 1080956280485314600) (lf 7674728336952530599984) (lf 12282159251)) (node (lf 7852236857) (lf 837761893560287260) (lf 7852236857) (lf 7852236857)) (node (lf 1108004269683425430) (lf 8855446071655795523656) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 8120901689) (lf 1071934784022183950) (lf 8120901689) (lf 8120901689)))) (node (node (node (lf 4630814725) (lf 3326245) (lf 882796797167697958) (lf 4630814725)) (node (lf 1026915284114751620) (lf 1117015865977405536) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12819325087) (lf 9150404802561591132190) (lf 12819325087) (lf 12819325087)) (node (lf 1876069) (lf 1098966279136378888) (lf 1876069) (lf 1876069))) (node (node (lf 11476787339) (lf 3408225) (lf 8707628904894762926116) (lf 11476787339)) (node (lf 8633913990596238000266) (lf 819734302119346192) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 119311039013001) (lf 1080958476085477420) (lf 119311039013001) (lf 119311039013001)) (node (lf 1925227) (lf 792721504743063564) (lf 1925227) (lf 1925227))) (node (node (lf 88520417976457) (lf 927848735823216664) (lf 7231916403891613597738) (lf 88520417976457)) (node (lf 61026049777679) (lf 8855211858086892765208) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912858284177) (lf 1117024657037197358) (lf 114912858284177) (lf 114912858284177)) (node (lf 132507192107185) (lf 7010609501709550452748) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 720660063086346376) (lf 1080958479508570156) (lf 8560136024794692288562) (lf 720660063086346376)) (node (lf 34638307680279) (lf 1116987273641295900) (lf 34638307680279) (lf 34638307680279)) (node (lf 15101272265) (lf 9150593983432754987092) (lf 15101272265) (lf 15101272265)) (node (lf 16376496316) (lf 1044923084413141012) (lf 16376496316) (lf 16376496316)))) (node (node (node (lf 4765048839) (lf 3244337) (lf 882802294725836848) (lf 4765048839)) (node (lf 57727112241189) (lf 774698303697944592) (lf 57727112241189) (lf 57727112241189)) (node (lf 12752126112) (lf 8855392005370522796062) (lf 12752126112) (lf 12752126112)) (node (lf 15906676901) (lf 6936741458422261956616) (lf 15906676901) (lf 15906676901))) (node (node (lf 81000834017453136398098436) (lf 3244397) (lf 8707664933691781955620) (lf 81000834017453136398098436)) (node (lf 33538393350157) (lf 8855337954478412857360) (lf 33538393350157) (lf 33538393350157)) (node (lf 44535388872717) (lf 9150422824656682041388) (lf 44535388872717) (lf 44535388872717)) (node (lf 110016382146554406048989228) (lf 6936714439023520940044) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 82814444134824463330082835) (lf 13086851100) (lf 1044928579018096682) (lf 82814444134824463330082835)) (node (lf 132503030833321) (lf 7822257240352062128152) (lf 132503030833321) (lf 132503030833321)) (node (lf 1745107) (lf 8265096208204882935862) (lf 1745107) (lf 1745107)) (node (lf 16577880243) (lf 792721504877281294) (lf 16577880243) (lf 16577880243))) (node (node (lf 10478020865789331144716) (lf 878304194132918326) (lf 1062952873400696888) (lf 10478020865789331144716)) (node (lf 3825655833) (lf 1080963973643681820) (lf 3825655833) (lf 3825655833)) (node (lf 104576584825608356753915930) (lf 950356288330924052) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3195139) (lf 8707610881700160389140) (lf 3195139) (lf 3195139)))) (node (node (node (lf 79791760605864921497911300) (lf 3195205) (lf 114359947362360) (lf 79791760605864921497911300)) (node (lf 57728185999369) (lf 711647911062257680) (lf 57728185999369) (lf 57728185999369)) (node (lf 117111478853765) (lf 927833887449923624) (lf 117111478853765) (lf 117111478853765)) (node (lf 16577781927) (lf 8560136001704948105224) (lf 16577781927) (lf 16577781927))) (node (node (lf 113809185431691) (lf 3383707) (lf 8707908128071660404772) (lf 113809185431691)) (node (lf 130304812884139) (lf 83565970948120) (lf 130304812884139) (lf 130304812884139)) (node (lf 114912858300559) (lf 8855392013067104190508) (lf 114912858300559) (lf 114912858300559)) (node (lf 13503521126143666995246) (lf 7010528436916257636364) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 954846693886673028) (lf 927848736225869854) (lf 7010564485504485965872) (lf 954846693886673028)) (node (lf 1089973376620322978) (lf 9150666008041444212760) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 974937) (lf 8265096210403906191418) (lf 974937) (lf 974937)) (node (lf 7986896951) (lf 6494019603950962294798) (lf 7986896951) (lf 7986896951))) (node (node (lf 720663361889681550) (lf 927848738104918074) (lf 8707746011679214305340) (lf 720663361889681550)) (node (lf 34638576115755) (lf 954876376337989660) (lf 34638576115755) (lf 34638576115755)) (node (lf 1843421) (lf 1062965521945559082) (lf 1843421) (lf 1843421)) (node (lf 3244301) (lf 8560090972305744085012) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 90117) (lf 3293455) (lf 1062930883168108564) (lf 90117)) (node (lf 88521357598865) (lf 1080966176089964602) (lf 8707908141265799938108) (lf 88521357598865)) (node (lf 105016045559987) (lf 1080987063388209180) (lf 105016045559987) (lf 105016045559987)) (node (lf 1843297) (lf 129756532932664) (lf 1843297) (lf 1843297))) (node (node (lf 92919001325703) (lf 3375433) (lf 1044938478381236284) (lf 92919001325703)) (node (lf 97318121824393) (lf 756683905322778640) (lf 97318121824393) (lf 97318121824393)) (node (lf 1026937276495052932) (lf 6863008542915004121128) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 62129453998121) (lf 7674728314962298044424) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 927820697673220230) (lf 107212047613968) (lf 7010528451209908797478) (lf 927820697673220230)) (node (lf 130304007577741) (lf 927825091356753944) (lf 130304007577741) (lf 130304007577741)) (node (lf 936862535504150670) (lf 837769590141796398) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16175194343) (lf 8781415867995595816972) (lf 16175194343) (lf 16175194343))) (node (node (lf 1237015) (lf 1116999920575774750) (lf 1044931877552980016) (lf 1237015)) (node (lf 3825623077) (lf 837756396002066460) (lf 3825623077) (lf 3825623077)) (node (lf 103367511432038938879508502) (lf 9150666026733141884986) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2023667) (lf 7674638246268285353998) (lf 2023667) (lf 2023667)))) (node (node (node (lf 1597587) (lf 3522845) (lf 882795697656070180) (lf 1597587)) (node (lf 1466531) (lf 954876381639639118) (lf 1466531) (lf 1466531)) (node (lf 4094009373) (lf 837756396002197534) (lf 4094009373) (lf 4094009373)) (node (lf 1876131) (lf 7674512142180183867400) (lf 1876131) (lf 1876131))) (node (node (lf 7379454317793767399556) (lf 3424597) (lf 747687701855387684) (lf 7379454317793767399556)) (node (lf 58827026571307) (lf 8855211853688846254096) (lf 58827026571307) (lf 58827026571307)) (node (lf 99135754527527676485877768) (lf 9150539916047970631720) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 128108474212521) (lf 6567707499954620760076) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10035389090457605750796) (lf 1080971122617221136) (lf 7231970444888118886438) (lf 10035389090457605750796)) (node (lf 34637904994319) (lf 756688305382555672) (lf 34637904994319) (lf 34637904994319)) (node (lf 62127843418185) (lf 116553870311470) (lf 62127843418185) (lf 62127843418185)) (node (lf 7584194665) (lf 8560090967907697573900) (lf 7584194665) (lf 7584194665))) (node (node (lf 31337759285257) (lf 107213926809644) (lf 9003074054247129382960) (lf 31337759285257)) (node (lf 7852236837) (lf 1080956277062172700) (lf 7852236837) (lf 7852236837)) (node (lf 5973385241) (lf 1080980466318344268) (lf 5973385241) (lf 5973385241)) (node (lf 136905708437736) (lf 8707709957593427836942) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 10000375941) (lf 3326247) (lf 801734202898137130) (lf 10000375941)) (node (lf 88859811120682653817520134) (lf 6346364587667236257808) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 105015911309471) (lf 8855274911780210950174) (lf 105015911309471) (lf 105015911309471)) (node (lf 7852630117) (lf 6936714436824497684488) (lf 7852630117) (lf 7852630117))) (node (node (lf 1155085) (lf 3162467) (lf 6936768495413189017636) (lf 1155085)) (node (lf 26941055131661) (lf 7379535378184181071888) (lf 26941055131661) (lf 26941055131661)) (node (lf 8560262138234951729288) (lf 7600878308063751618604) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040960235) (lf 882793497290637324) (lf 16040960235) (lf 16040960235))) (node (node (lf 114910844559501) (lf 1116999920173121560) (lf 9002803834970951778346) (lf 114910844559501)) (node (lf 62125695688721) (lf 83567984361496) (lf 62125695688721) (lf 62125695688721)) (node (lf 123709085524113) (lf 8855274924974350483510) (lf 123709085524113) (lf 123709085524113)) (node (lf 132507057856689) (lf 8781496932788888633356) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 972865490711117960) (lf 107214597963822) (lf 7674701316454277955634) (lf 972865490711117960)) (node (lf 105015642841239) (lf 113254932529180) (lf 105015642841239) (lf 105015642841239)) (node (lf 16711884953) (lf 950373879711924232) (lf 16711884953) (lf 16711884953)) (node (lf 2015470) (lf 6567779561946705330196) (lf 2015470) (lf 2015470)))) (node (node (node (lf 11208351879) (lf 3359031) (lf 97867272749106) (lf 11208351879)) (node (lf 57728185999399) (lf 79169937702928) (lf 57728185999399) (lf 57728185999399)) (node (lf 1630403) (lf 6862963506918730334248) (lf 1630403) (lf 1630403)) (node (lf 7449944167) (lf 8560081958509419560968) (lf 7449944167) (lf 7449944167))) (node (node (lf 94567664820362) (lf 3285391) (lf 1044925280483213348) (lf 94567664820362)) (node (lf 59926403915789) (lf 1116971880478769168) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344237589254090412032012) (lf 8855337969871575646252) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906726061) (lf 9002749775282748817420) (lf 15906726061) (lf 15906726061))) (node (node (lf 7748434236364146507923) (lf 131954482479132) (lf 7674692304856976687146) (lf 7748434236364146507923)) (node (lf 16174686377) (lf 8265042148516679974936) (lf 16174686377) (lf 16174686377)) (node (lf 64327135043605) (lf 9150666024534118629430) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121131093) (lf 1044923084010487822) (lf 8121131093) (lf 8121131093))) (node (node (lf 10478164998020038557708) (lf 1008906383028650038) (lf 1098982770468175928) (lf 10478164998020038557708)) (node (lf 8120639529) (lf 1008908577555300380) (lf 8120639529) (lf 8120639529)) (node (lf 1728667) (lf 950352990869733412) (lf 1728667) (lf 1728667)) (node (lf 3318163) (lf 8707628896098669903892) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138821) (lf 3457297) (lf 8560136008302017871892) (lf 1138821)) (node (lf 10805780625) (lf 109964249628744) (lf 10805780625) (lf 10805780625)) (node (lf 105015911276715) (lf 756691601904173086) (lf 105015911276715) (lf 105015911276715)) (node (lf 123709823844560) (lf 6051162634893771505672) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 92918464454789) (lf 3539273) (lf 1062953976402378814) (lf 92918464454789)) (node (lf 128104984289445) (lf 756683907336044560) (lf 128104984289445) (lf 128104984289445)) (node (lf 13893181639) (lf 837761894768394280) (lf 13893181639) (lf 13893181639)) (node (lf 108807751456828358694338600) (lf 9002947931467330224136) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1187857) (lf 774708755769425936) (lf 6936768496512700645414) (lf 1187857)) (node (lf 6936768500368374268044) (lf 1116976278524887064) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1712209) (lf 1008906378532012078) (lf 1712209) (lf 1712209)) (node (lf 16040911055) (lf 6936768482219049484300) (lf 16040911055) (lf 16040911055))) (node (node (lf 3691192343) (lf 819747502097350696) (lf 7231970450385677025328) (lf 3691192343)) (node (lf 4094058517) (lf 954849988058529820) (lf 4094058517) (lf 4094058517)) (node (lf 1777815) (lf 1117002666804346952) (lf 1777815) (lf 1777815)) (node (lf 16577781943) (lf 7674647253467540111374) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1409359877) (lf 3473695) (lf 1071946882005975076) (lf 1409359877)) (node (lf 95119098552453) (lf 1117005970372755534) (lf 95119098552453) (lf 95119098552453)) (node (lf 1548461) (lf 1116979577059917854) (lf 1548461) (lf 1548461)) (node (lf 1990891) (lf 792721504474628104) (lf 1990891) (lf 1990891))) (node (node (lf 1812062219) (lf 3424599) (lf 6494019616045590200356) (lf 1812062219)) (node (lf 90068884532266470469812234) (lf 900799095143514128) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 128106595147913) (lf 819749693805674540) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835670185) (lf 7674512144379207122956) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 88520417992845) (lf 774708756306296856) (lf 8781496947082539794470) (lf 88520417992845)) (node (lf 25841409253391) (lf 6715389545532692463640) (lf 25841409253391) (lf 25841409253391)) (node (lf 62127843418129) (lf 954876376337989678) (lf 62127843418129) (lf 62127843418129)) (node (lf 7584194609) (lf 855760899175546892) (lf 7584194609) (lf 7584194609))) (node (node (lf 10330573028832560988168) (lf 900827139401121836) (lf 1044932977064607794) (lf 10330573028832560988168)) (node (lf 11363716799950965997588) (lf 837764092583575580) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 8120901705) (lf 1117024657037197388) (lf 8120901705) (lf 8120901705)) (node (lf 136905574121688) (lf 747685509006147604) (lf 136905574121688) (lf 136905574121688)))) (node (node (node (lf 13221666949) (lf 3244331) (lf 936842191719497770) (lf 13221666949)) (node (lf 1035920284480454790) (lf 7379382255796850196496) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12819341473) (lf 8265042151815214858270) (lf 12819341473) (lf 12819341473)) (node (lf 6778560549) (lf 747672308692598792) (lf 6778560549) (lf 6778560549))) (node (node (lf 24740957921293) (lf 3211625) (lf 8781442902787499622436) (lf 24740957921293)) (node (lf 59926403964965) (lf 8264979093723850162192) (lf 59926403964965) (lf 59926403964965)) (node (lf 5302231115) (lf 9150404810258172526636) (lf 5302231115) (lf 5302231115)) (node (lf 16040943787) (lf 1071944681640542220) (lf 16040943787) (lf 16040943787))) (node (node (lf 7674566190327676371080) (lf 107213926793244) (lf 7674647268860702900266) (lf 7674566190327676371080)) (node (lf 11215841098488869093392) (lf 6863008534118911098904) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1008921229322158224) (lf 954863182198439990) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1085498367919587504) (lf 8707908114877520871436) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 3959676955) (lf 13086851118) (lf 8707908135768241799218) (lf 3959676955)) (node (lf 135802505322663) (lf 136347495284764) (lf 135802505322663) (lf 135802505322663)) (node (lf 761883) (lf 950349690724188172) (lf 761883) (lf 761883)) (node (lf 8121098337) (lf 8707601874500905631764) (lf 8121098337) (lf 8121098337)))) (node (node (node (lf 40133315338247) (lf 3178809) (lf 1044932980823097394) (lf 40133315338247)) (node (lf 57727649128485) (lf 1080943082922541072) (lf 57727649128485) (lf 57727649128485)) (node (lf 55531042086981) (lf 7822194198753371848744) (lf 55531042086981) (lf 55531042086981)) (node (lf 6912794663) (lf 846751500763332616) (lf 6912794663) (lf 6912794663))) (node (node (lf 25840603766799) (lf 3408249) (lf 7231970443788607258660) (lf 25840603766799)) (node (lf 97318390292645) (lf 8855391997673941401616) (lf 97318390292645) (lf 97318390292645)) (node (lf 1695823) (lf 1008900880974053420) (lf 1695823) (lf 1695823)) (node (lf 15906676909) (lf 747674507715854348) (lf 15906676909) (lf 15906676909))) (node (node (lf 1946361877) (lf 878296495940796446) (lf 9002857878166480322602) (lf 1946361877)) (node (lf 1466419) (lf 1080947480969445400) (lf 1466419) (lf 1466419)) (node (lf 134705007206549) (lf 954865381221695546) (lf 134705007206549) (lf 134705007206549)) (node (lf 16712114405) (lf 6567779558648170446862) (lf 16712114405) (lf 16712114405))) (node (node (lf 10551960982613777399822) (lf 1080963973643788342) (lf 1062977062656868408) (lf 10551960982613777399822)) (node (lf 1531963) (lf 1080973869248479260) (lf 1531963) (lf 1531963)) (node (lf 6510321749) (lf 950352991003951142) (lf 6510321749) (lf 6510321749)) (node (lf 3178761) (lf 6936768486617095995412) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1138823) (lf 3408153) (lf 9003074038853966594068) (lf 1138823)) (node (lf 1008894837821472912) (lf 1080973874818842696) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 855787295844221098) (lf 6715389548831227346974) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 843877) (lf 6936606350433440595976) (lf 843877) (lf 843877))) (node (node (lf 110511187435657) (lf 3457357) (lf 1098986071956291652) (lf 110511187435657)) (node (lf 1044931881915957412) (lf 8855193839290336739344) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1646665) (lf 900812289551695912) (lf 1646665) (lf 1646665)) (node (lf 132506789404873) (lf 639588116658765836) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 26939175854089) (lf 878301992559493136) (lf 801731996895559718) (lf 26939175854089)) (node (lf 8707709976289488437388) (lf 6862900447727854010392) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535523155985) (lf 102259682132014) (lf 44535523155985) (lf 44535523155985)) (node (lf 7584211053) (lf 8560081960708442816524) (lf 7584211053) (lf 7584211053))) (node (node (lf 10268893319) (lf 107213658619944) (lf 8781496952580097933360) (lf 10268893319)) (node (lf 7852154901) (lf 774711497837576220) (lf 7852154901) (lf 7852154901)) (node (lf 2023623) (lf 8265096218100487585864) (lf 2023623) (lf 2023623)) (node (lf 66528306077753) (lf 855761998687174670) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 4630618117) (lf 3195173) (lf 801732003874881574) (lf 4630618117)) (node (lf 1026915284316102818) (lf 1117009266760155220) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 34638576082975) (lf 7822239229252087496734) (lf 34638576082975) (lf 34638576082975)) (node (lf 1990819) (lf 936836692550746120) (lf 1990819) (lf 1990819))) (node (node (lf 11476770955) (lf 3391835) (lf 7010528450110397169700) (lf 11476770955)) (node (lf 837764100167843978) (lf 1080943082922688528) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 128107668906181) (lf 927836086473179180) (lf 128107668906181) (lf 128107668906181)) (node (lf 9150634525732254580904) (lf 738678309214519308) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 97316511015049) (lf 878301993096364056) (lf 792726996664057898) (lf 97316511015049)) (node (lf 61026049810447) (lf 7600833261072361553944) (lf 61026049810447) (lf 61026049810447)) (node (lf 62128917192721) (lf 1117009263874179118) (lf 62128917192721) (lf 62128917192721)) (node (lf 7583965233) (lf 1062926485121597452) (lf 7583965233) (lf 7583965233))) (node (node (lf 88520954912905) (lf 954870334929666092) (lf 7010609522600271380530) (lf 88520954912905)) (node (lf 34638441930791) (lf 954857684640038940) (lf 34638441930791) (lf 34638441930791)) (node (lf 14564368585) (lf 8855446074954330406990) (lf 14564368585) (lf 14564368585)) (node (lf 16443482301) (lf 87970862792724) (lf 16443482301) (lf 16443482301)))) (node (node (node (lf 1006706695) (lf 3506477) (lf 801737501433020464) (lf 1006706695)) (node (lf 26940786663461) (lf 9150269686876188377104) (lf 26940786663461) (lf 26940786663461)) (node (lf 12752224432) (lf 1116979577060163614) (lf 12752224432) (lf 12752224432)) (node (lf 15638241445) (lf 8707610875103090622472) (lf 15638241445) (lf 15638241445))) (node (node (lf 81000833945388945089052676) (lf 3342697) (lf 7010564478907416199204) (lf 81000833945388945089052676)) (node (lf 33538393350181) (lf 7600959357463881646096) (lf 33538393350181) (lf 33538393350181)) (node (lf 59928551710789) (lf 7822257251347178405932) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129722466349) (lf 6493992581253686394892) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7674638256168252833928) (lf 107214866432028) (lf 846770192461004842) (lf 7674638256168252833928)) (node (lf 11216124826914660876304) (lf 9150404799263056248856) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 696403) (lf 7822347328837284118582) (lf 696403) (lf 696403)) (node (lf 1990771) (lf 738678309348737038) (lf 1990771) (lf 1990771))) (node (node (lf 12550627467) (lf 136350381572142) (lf 882808885621522488) (lf 12550627467)) (node (lf 1107986125593821334) (lf 927841584031383580) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1007691) (lf 950362884863918092) (lf 1007691) (lf 1007691)) (node (lf 211114286514272) (lf 6936723450620822208532) (lf 211114286514272) (lf 211114286514272)))) (node (node (node (lf 40134926082057) (lf 3350935) (lf 103364830920760) (lf 40134926082057)) (node (lf 31339370061833) (lf 711647909048991760) (lf 31339370061833) (lf 31339370061833)) (node (lf 97926681115941660810297348) (lf 819747494782418984) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577847527) (lf 7010609499510527197192) (lf 16577847527) (lf 16577847527))) (node (node (lf 81604190059559036492267526) (lf 3187075) (lf 8781496945983028166692) (lf 81604190059559036492267526)) (node (lf 95119232770189) (lf 711652306021744664) (lf 95119232770189) (lf 95119232770189)) (node (lf 100949364644900102929465358) (lf 8265069181109560524844) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 61030076637231) (lf 6567806579146423091212) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 117108257235091) (lf 878304192522305566) (lf 9003074050948594499626) (lf 117108257235091)) (node (lf 63225610002451) (lf 8855392002071987912728) (lf 63225610002451) (lf 63225610002451)) (node (lf 9003002018649834406036) (lf 7822347331036307374138) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2023543) (lf 7010510423617259749390) (lf 2023543) (lf 2023543))) (node (node (lf 105014166282383) (lf 900822190994817082) (lf 8781505966376422457404) (lf 105014166282383)) (node (lf 33539064487979) (lf 123151745384476) (lf 33539064487979) (lf 33539064487979)) (node (lf 6241820701) (lf 950362886877184042) (lf 6241820701) (lf 6241820701)) (node (lf 3326217) (lf 6936777493816350752788) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1204363) (lf 3375389) (lf 801730904363253796) (lf 1204363)) (node (lf 417827) (lf 116561319460940) (lf 417827) (lf 417827)) (node (lf 1548349) (lf 7822194193255813709854) (lf 1548349) (lf 1548349)) (node (lf 1892581) (lf 720654014831771656) (lf 1892581) (lf 1892581))) (node (node (lf 7379382255801213173892) (lf 3457359) (lf 1099008062188847212) (lf 7379382255801213173892)) (node (lf 1044931881915941000) (lf 6862963493724590800912) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 57729259970569) (lf 1116985074618302504) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905372803301) (lf 6051198665889813790732) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 44531361882121) (lf 107212048007184) (lf 846767993437749286) (lf 44531361882121)) (node (lf 61026184060971) (lf 6346436649659320827928) (lf 61026184060971) (lf 61026184060971)) (node (lf 62128917192783) (lf 1080966172666970158) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856913489) (lf 801717703244398604) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12282224791) (lf 1080971124227833896) (lf 8707908134668730171440) (lf 12282224791)) (node (lf 3825508373) (lf 900812289282998300) (lf 3825508373) (lf 3825508373)) (node (lf 1777753) (lf 954876376337989708) (lf 1777753) (lf 1777753)) (node (lf 113643491687329514818043960) (lf 7010609502809062080526) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 9463472261) (lf 3162407) (lf 936839992696242214) (lf 9463472261)) (node (lf 30239724216359) (lf 1117024662070427760) (lf 30239724216359) (lf 30239724216359)) (node (lf 1564859) (lf 837756397210255390) (lf 1564859) (lf 1564859)) (node (lf 7315726437) (lf 6125057697579801018376) (lf 7315726437) (lf 7315726437))) (node (node (lf 13624270987) (lf 3440993) (lf 8781415881189735350308) (lf 13624270987)) (node (lf 1053944578863022218) (lf 7822239221555506102288) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 128107132035209) (lf 1116987273641312300) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449976939) (lf 801728703997820940) (lf 7449976939) (lf 7449976939))) (node (node (lf 97316510998665) (lf 954852741401444376) (lf 7674638261661448142890) (lf 97316510998665)) (node (lf 1450033) (lf 9150359763266782461976) (lf 1450033) (lf 1450033)) (node (lf 132506252353743) (lf 837769591349788726) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192074449) (lf 7231970430594467725324) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 7969714099905612644488) (lf 1080971124496269356) (lf 8707709977384637136946) (lf 7969714099905612644488)) (node (lf 93696104730989123407855638) (lf 100059182383132) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16711950553) (lf 9150666041026793046100) (lf 16711950553) (lf 16711950553)) (node (lf 16376365244) (lf 1062937482922655764) (lf 16376365244) (lf 16376365244)))) (node (node (node (lf 9597689991) (lf 3260721) (lf 936845490254381104) (lf 9597689991)) (node (lf 31339370061863) (lf 79167924437008) (lf 31339370061863) (lf 31339370061863)) (node (lf 12617908384) (lf 9150539910550412492830) (lf 12617908384) (lf 12617908384)) (node (lf 16443547845) (lf 7674611221371986198536) (lf 16443547845) (lf 16443547845))) (node (node (lf 95117487743109) (lf 3309933) (lf 9002812838871671652388) (lf 95117487743109)) (node (lf 59927477755949) (lf 9150485859658302554128) (lf 59927477755949) (lf 59927477755949)) (node (lf 59928820162573) (lf 900814488574951468) (lf 59928820162573) (lf 59928820162573)) (node (lf 13429734148749316948012) (lf 7674584201973245181964) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 10403094675) (lf 113262784528412) (lf 1062942977796014122) (lf 10403094675)) (node (lf 11879686289) (lf 8264979098121896673304) (lf 11879686289) (lf 11879686289)) (node (lf 1728707) (lf 8855392018564662329398) (lf 1728707) (lf 1728707)) (node (lf 1108019665060905138) (lf 801728704132038670) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 10478164980977407000588) (lf 900827140072210486) (lf 1071960072789655608) (lf 10478164980977407000588)) (node (lf 8120639543) (lf 1116992771199516700) (lf 8120639543) (lf 8120639543)) (node (lf 1810643) (lf 950362885400789012) (lf 1810643) (lf 1810643)) (node (lf 3219847) (lf 6494019607249497178132) (lf 3219847) (lf 3219847)))) (node (node (node (lf 79791760605869319544422404) (lf 3227973) (lf 127554087092280) (lf 79791760605869319544422404)) (node (lf 89464347826477860678582308) (lf 7822131135164449013776) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1026937276696404162) (lf 954855485616799784) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15503777959) (lf 8707709954294892953608) (lf 15503777959) (lf 15503777959))) (node (node (lf 113809185431687) (lf 3211649) (lf 6494019617145101828134) (lf 113809185431687)) (node (lf 130303739125901) (lf 819738698689249304) (lf 130303739125901) (lf 130303739125901)) (node (lf 131405666967751) (lf 9150539918246993887276) (lf 131405666967751) (lf 131405666967751)) (node (lf 110620845065368920025317422) (lf 7231889365801174908940) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 116558434312338) (lf 954852741804097566) (lf 8707664940288851722288) (lf 116558434312338)) (node (lf 1089971177395601554) (lf 756691601501437980) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 729111) (lf 8855392020763685584954) (lf 729111) (lf 729111)) (node (lf 16712130803) (lf 765690005736996878) (lf 16712130803) (lf 16712130803))) (node (node (lf 855771900802187414) (lf 954865386523361338) (lf 8781532987974186729532) (lf 855771900802187414)) (node (lf 94902964506261946789871642) (lf 1080977167783411740) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1810645) (lf 1098994318964588586) (lf 1810645) (lf 1810645)) (node (lf 3293453) (lf 8707664924895688933396) (lf 3293453) (lf 3293453)))))) (node (node (node (node (node (lf 90119) (lf 3375377) (lf 1098959680723943444) (lf 90119)) (node (lf 10805829785) (lf 1080971125435793466) (lf 8781695117560772362300) (lf 10805829785)) (node (lf 105016045559979) (lf 1117015860944044060) (lf 105016045559979) (lf 105016045559979)) (node (lf 12986944728738600517712) (lf 1099005866588143720) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 110511187370119) (lf 3408201) (lf 1062952876890751036) (lf 110511187370119)) (node (lf 128104984289447) (lf 6715371526736136437776) (lf 128104984289447) (lf 128104984289447)) (node (lf 1630279) (lf 819747496258879528) (lf 1630279) (lf 1630279)) (node (lf 66527500509225) (lf 8560226073697495678984) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 927828394321764490) (lf 878288798419763216) (lf 7231889380094826070054) (lf 927828394321764490)) (node (lf 103915460010125) (lf 954846689523630104) (lf 103915460010125) (lf 103915460010125)) (node (lf 1071971074416656526) (lf 100060658843694) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 132507192058063) (lf 9002776796880513089548) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1677910035) (lf 774711505823563816) (lf 1062946276330897456) (lf 1677910035)) (node (lf 3825623061) (lf 900806791724777500) (lf 3825623061) (lf 3825623061)) (node (lf 1777875) (lf 927851479636213832) (lf 1777875) (lf 1777875)) (node (lf 16577880247) (lf 8707655914397899292686) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 7158066364012550996100) (lf 3359007) (lf 936838893184614436) (lf 7158066364012550996100)) (node (lf 1351717) (lf 954876383787122766) (lf 1351717) (lf 1351717)) (node (lf 1423171021246398492) (lf 86866519244830) (lf 1423171021246398492) (lf 1423171021246398492)) (node (lf 1925351) (lf 738678308946083848) (lf 1925351) (lf 1925351))) (node (node (lf 1138699) (lf 3473749) (lf 6936723459416915230756) (lf 1138699)) (node (lf 90067113590792198824411146) (lf 9150359758868735950864) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 99135754527527676485861384) (lf 8855446054063609479208) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136905372803273) (lf 666609714423037964) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 10035389090457605750792) (lf 1116999919636250640) (lf 7674692302657953431590) (lf 10035389090457605750792)) (node (lf 61027123601455) (lf 7822176175558769311768) (lf 61027123601455) (lf 61027123601455)) (node (lf 44535388905489) (lf 123151745384494) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129722695761) (lf 8707664920497642422284) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10330428896601853558792) (lf 819749701120606252) (lf 846774590507515954) (lf 10330428896601853558792)) (node (lf 7852236821) (lf 1116985074618007580) (lf 7852236821) (lf 7852236821)) (node (lf 6510288969) (lf 1117009263874179148) (lf 6510288969) (lf 6510288969)) (node (lf 136905708437720) (lf 8781496933888400261134) (lf 136905708437720) (lf 136905708437720)))) (node (node (node (lf 11074117765) (lf 3424553) (lf 93469226237994) (lf 11074117765)) (node (lf 127005875298439) (lf 684626311284719632) (lf 127005875298439) (lf 127005875298439)) (node (lf 12819325111) (lf 9150422816960100646942) (lf 12819325111) (lf 12819325111)) (node (lf 7315693637) (lf 8560027915313891016712) (lf 7315693637) (lf 7315693637))) (node (node (lf 15944059559947) (lf 3195235) (lf 7674638258362913259556) (lf 15944059559947)) (node (lf 59926672416811) (lf 837748700628860944) (lf 59926672416811) (lf 59926672416811)) (node (lf 8560262142083443769480) (lf 7822239236948668891180) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906726091) (lf 936836692819181580) (lf 15906726091) (lf 15906726091))) (node (node (lf 114909770817673) (lf 107212987154460) (lf 801734195918815274) (lf 114909770817673)) (node (lf 26941055115281) (lf 954846689523777560) (lf 26941055115281) (lf 26941055115281)) (node (lf 132505178546321) (lf 9150422830154240180278) (lf 132505178546321) (lf 132505178546321)) (node (lf 132507057660081) (lf 9002857861673805905932) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1269787) (lf 102265520603182) (lf 8560145031993947045938) (lf 1269787)) (node (lf 135802505322675) (lf 116553870065692) (lf 135802505322675) (lf 135802505322675)) (node (lf 9150593986187708924056) (lf 639588118470705164) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 2015422) (lf 738671706507608084) (lf 2015422) (lf 2015422)))) (node (node (node (lf 11208417415) (lf 3408183) (lf 846774597218435122) (lf 11208417415)) (node (lf 57727112241161) (lf 927820693310242832) (lf 57727112241161) (lf 57727112241161)) (node (lf 1663171) (lf 7379472340983537303592) (lf 1663171) (lf 1663171)) (node (lf 7047274535) (lf 6936777487219280986120) (lf 7047274535) (lf 7047274535))) (node (node (lf 94567463469188) (lf 3342703) (lf 1062939679261130788) (lf 94567463469188)) (node (lf 59927477723149) (lf 7822347307946563190800) (lf 59927477723149) (lf 59927477723149)) (node (lf 100344827885064449117683724) (lf 9150485875051465343020) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16175177957) (lf 6272640659568023879692) (lf 16175177957) (lf 16175177957))) (node (node (lf 1220629) (lf 136352529055772) (lf 8560136020396645777450) (lf 1220629)) (node (lf 132503030800529) (lf 927825091357147160) (lf 132503030800529) (lf 132503030800529)) (node (lf 102762974726248130400632900) (lf 7600959380553625829434) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16712114419) (lf 1071944681774759950) (lf 16712114419) (lf 16712114419))) (node (node (lf 1302559) (lf 1008913531129298998) (lf 936856480001851448) (lf 1302559)) (node (lf 8120639513) (lf 1080966172666970140) (lf 8120639513) (lf 8120639513)) (node (lf 1663131) (lf 950356289404665892) (lf 1663131) (lf 1663131)) (node (lf 3326211) (lf 9002776801278559600660) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1204357) (lf 3522833) (lf 8707709960891962720276) (lf 1204357)) (node (lf 123705863905425) (lf 927851487487967304) (lf 123705863905425) (lf 123705863905425)) (node (lf 105015911276699) (lf 7600815249972386922526) (lf 105015911276699) (lf 105015911276699)) (node (lf 123709823844512) (lf 6272523563778688778248) (lf 123709823844512) (lf 123709823844512))) (node (node (lf 92919001325701) (lf 3375437) (lf 936856485370658884) (lf 92919001325701)) (node (lf 128104447385737) (lf 7600815242275805528080) (lf 128104447385737) (lf 128104447385737)) (node (lf 13490512007) (lf 8264979106917989695528) (lf 13490512007) (lf 13490512007)) (node (lf 108807751488355205487591464) (lf 720654015100207116) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 9346855575561) (lf 878296495001272336) (lf 7231916401692590342182) (lf 9346855575561)) (node (lf 8707709976289488486564) (lf 6346391613663047041048) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535523156041) (lf 1080963973643681838) (lf 44535523156041) (lf 44535523156041)) (node (lf 1080995317913796814) (lf 7010555458514021908492) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 3691241495) (lf 878301994170105896) (lf 7674692308155511570480) (lf 3691241495)) (node (lf 7852236851) (lf 1008893184392282140) (lf 7852236851) (lf 7852236851)) (node (lf 1728711) (lf 7822347338732888768584) (lf 1728711) (lf 1728711)) (node (lf 2039929) (lf 8560090969007209201678) (lf 2039929) (lf 2039929)))) (node (node (node (lf 2483101701) (lf 3490079) (lf 1098968479770247204) (lf 2483101701)) (node (lf 125905692598437) (lf 1008922875703066708) (lf 125905692598437) (lf 125905692598437)) (node (lf 1564735) (lf 6863008537417445982238) (lf 1564735) (lf 1564735)) (node (lf 1925315) (lf 87970057486344) (lf 1925315) (lf 1925315))) (node (node (lf 2885804043) (lf 3473751) (lf 6567806592340562624548) (lf 2885804043)) (node (lf 90068884532267569981440010) (lf 79169937850384) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 119311039013061) (lf 837764092583591980) (lf 119311039013061) (lf 119311039013061)) (node (lf 9150666052579048063176) (lf 8559955859918876213260) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 97316511015053) (lf 878296495538143256) (lf 9002857875967457067046) (lf 97316511015053)) (node (lf 61026049810471) (lf 6862963498122637312024) (lf 61026049810471) (lf 61026049810471)) (node (lf 62128917192777) (lf 1080977167783411758) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129722499121) (lf 882782497342423052) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10330573028832560971784) (lf 94568939356204) (lf 1062947375842525234) (lf 10330573028832560971784)) (node (lf 1499191) (lf 900814488306286620) (lf 1499191) (lf 1499191)) (node (lf 5973286937) (lf 8265096221399022469198) (lf 5973286937) (lf 5973286937)) (node (lf 8255332411) (lf 765699907515662356) (lf 8255332411) (lf 8255332411)))) (node (node (node (lf 13221798021) (lf 3309867) (lf 1044928582776586282) (lf 13221798021)) (node (lf 8486322021408760414342) (lf 684626313297985552) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12819243169) (lf 954849988058906654) (lf 12819243169) (lf 12819243169)) (node (lf 15906709733) (lf 6936723444023752441864) (lf 15906709733) (lf 15906709733))) (node (node (lf 42333143965709) (lf 3228009) (lf 9002803831672416895012) (lf 42333143965709)) (node (lf 33538124898317) (lf 8855274904083629555728) (lf 33538124898317) (lf 33538124898317)) (node (lf 15772278987) (lf 7379535393577343860780) (lf 15772278987) (lf 15772278987)) (node (lf 15772246187) (lf 1098966279404814348) (lf 15772246187) (lf 15772246187))) (node (node (lf 7674638247921714299016) (lf 13086605340) (lf 8560090984400371990570) (lf 7674638247921714299016)) (node (lf 11216124826914795126824) (lf 819738700165857304) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1080987069898670224) (lf 1008906378532192310) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1085498367919390896) (lf 8781713105571002810380) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10671579283) (lf 116561319460910) (lf 9003056040948131495986) (lf 10671579283)) (node (lf 855784546461073558) (lf 837769590141796380) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 778267) (lf 950352989259120652) (lf 778267) (lf 778267)) (node (lf 25770786928) (lf 9002749779680795328532) (lf 25770786928) (lf 25770786928)))) (node (node (node (lf 22541666230281) (lf 3359035) (lf 1062947379332612146) (lf 22541666230281)) (node (lf 31338833158153) (lf 1116971880478375952) (lf 31338833158153) (lf 31338833158153)) (node (lf 46734412128261) (lf 8264916056523206393896) (lf 46734412128261) (lf 46734412128261)) (node (lf 16040927463) (lf 936823494652919816) (lf 16040927463) (lf 16040927463))) (node (node (lf 43432789811215) (lf 3424633) (lf 7674692301558441803812) (lf 43432789811215)) (node (lf 97318390292621) (lf 9150539902853831098384) (lf 97318390292621) (lf 97318390292621)) (node (lf 61028331806735) (lf 1080958476085723180) (lf 61028331806735) (lf 61028331806735)) (node (lf 1080994218402152620) (lf 6936723446222775697420) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 46731190542357) (lf 107212987285534) (lf 8560145027595900534826) (lf 46731190542357)) (node (lf 3959873587) (lf 1116976278525280280) (lf 3959873587) (lf 3959873587)) (node (lf 134704470204565) (lf 1008908577555447866) (lf 134704470204565) (lf 134704470204565)) (node (lf 16712114389) (lf 6936714440123032567822) (lf 16712114389) (lf 16712114389))) (node (node (lf 10551960982613777367054) (lf 1080971125167358006) (lf 1099008059235991608) (lf 10551960982613777367054)) (node (lf 34638710399027) (lf 1117002666804314140) (lf 34638710399027) (lf 34638710399027)) (node (lf 6510321741) (lf 950356289807319082) (lf 6510321741) (lf 6510321741)) (node (lf 3211529) (lf 8707655917696434176020) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1204359) (lf 3424537) (lf 747687708834709540) (lf 1204359)) (node (lf 303139) (lf 1117002671837872200) (lf 303139) (lf 303139)) (node (lf 855787295844221082) (lf 6862963501421172195358) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 876645) (lf 7231754255613330292744) (lf 876645) (lf 876645))) (node (node (lf 110512261177481) (lf 3490125) (lf 1044949473497514064) (lf 110512261177481)) (node (lf 8560081976655523119240) (lf 9150341744470226436112) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 57729796874309) (lf 7822320299542938452008) (lf 57729796874309) (lf 57729796874309)) (node (lf 132506789404841) (lf 6936615359831718608908) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 44531361898505) (lf 837759150552727568) (lf 6936777503711955402790) (lf 44531361898505)) (node (lf 26941189349415) (lf 7822131139562495524888) (lf 26941189349415) (lf 26941189349415)) (node (lf 53331750412361) (lf 927843783054671918) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856946257) (lf 8707655913298387664908) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12282175639) (lf 1008898686447255592) (lf 9002857881465015205936) (lf 12282175639)) (node (lf 4094107685) (lf 92362064068636) (lf 4094107685) (lf 4094107685)) (node (lf 1630359) (lf 8855392028460266979400) (lf 1630359) (lf 1630359)) (node (lf 8121032793) (lf 936826793187803150) (lf 8121032793) (lf 8121032793)))) (node (node (node (lf 2483200005) (lf 3227941) (lf 91270202982438) (lf 2483200005)) (node (lf 8412490009117514285188) (lf 1117009268907638868) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 34638307647519) (lf 8264961087021922041886) (lf 34638307647519) (lf 34638307647519)) (node (lf 1597603) (lf 1044923083607834632) (lf 1597603) (lf 1597603))) (node (node (lf 13624254603) (lf 3318163) (lf 7674611236765148987428) (lf 13624254603)) (node (lf 1053944578930204834) (lf 1116971880478523408) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 128106595131529) (lf 954857684640055340) (lf 128106595131529) (lf 128106595131529)) (node (lf 9150666052579047833768) (lf 747685508469276684) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 114909770817679) (lf 878304192119652376) (lf 6936768498711723900970) (lf 114909770817679)) (node (lf 34637770711055) (lf 7822194189957278826520) (lf 34637770711055) (lf 34637770711055)) (node (lf 123709085573321) (lf 1080987063388209198) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507192107241) (lf 1071933684510556172) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 119307817394325) (lf 1008900885470511148) (lf 7231970451485188653106) (lf 119307817394325)) (node (lf 31339772698647) (lf 1008900880973791260) (lf 31339772698647) (lf 31339772698647)) (node (lf 16711885013) (lf 9150666037728258162766) (lf 16711885013) (lf 16711885013)) (node (lf 15906611389) (lf 846764700808478740) (lf 15906611389) (lf 15906611389)))) (node (node (node (lf 2617319431) (lf 3178801) (lf 96767761121328) (lf 2617319431)) (node (lf 31338833174565) (lf 711647907975233552) (lf 31338833174565) (lf 31338833174565)) (node (lf 12752224416) (lf 7822347315643144585246) (lf 12752224416) (lf 12752224416)) (node (lf 16443613413) (lf 6494019600652427411464) (lf 16443613413) (lf 16443613413))) (node (node (lf 81000834017446539126980612) (lf 3178861) (lf 7674647265562168016932) (lf 81000834017446539126980612)) (node (lf 26941055082509) (lf 7822320286348798918672) (lf 26941055082509) (lf 26941055082509)) (node (lf 42336231399437) (lf 8264979109117012951084) (lf 42336231399437) (lf 42336231399437)) (node (lf 13429734148749317144652) (lf 6567779557548658819084) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 1204243) (lf 109964249595932) (lf 855777391849963562) (lf 1204243)) (node (lf 11879686313) (lf 7379535382582227583000) (lf 11879686313) (lf 11879686313)) (node (lf 942163) (lf 8855364996966898057270) (lf 942163) (lf 942163)) (node (lf 16577896691) (lf 747685508603494414) (lf 16577896691) (lf 16577896691))) (node (node (lf 837756402512576650) (lf 136352529055790) (lf 936852081955274808) (lf 837756402512576650)) (node (lf 1107989974220062870) (lf 954863182198259740) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 614427) (lf 1044951121422778380) (lf 614427) (lf 614427)) (node (lf 3162371) (lf 7231871355800711905300) (lf 3162371) (lf 3162371)))) (node (node (node (lf 79790579942186610048679940) (lf 3547567) (lf 104464342564920) (lf 79790579942186610048679940)) (node (lf 57728186064937) (lf 6715326490739862650896) (lf 57728186064937) (lf 57728186064937)) (node (lf 97926681115943859833552900) (lf 900812289283047464) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040911047) (lf 7231970428395444469768) (lf 16040911047) (lf 16040911047))) (node (node (lf 81605370723237347941498886) (lf 3219847) (lf 9002857874867945439268) (lf 81605370723237347941498886)) (node (lf 130303739125925) (lf 756688302966538264) (lf 130303739125925) (lf 130303739125925)) (node (lf 100949364644900102929432590) (lf 9150512896649229615148) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 61029808201775) (lf 765688906225369100) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 117108257235077) (lf 900827138461597726) (lf 801737494453698608) (lf 117108257235077)) (node (lf 133603213631667) (lf 9150539907251877609496) (lf 133603213631667) (lf 133603213631667)) (node (lf 9003002017000365523092) (lf 8265069188806141919290) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121147507) (lf 7674593210272011567118) (lf 8121147507) (lf 8121147507))) (node (node (lf 105014032031887) (lf 900827140340645946) (lf 7674728343549600366652) (lf 105014032031887)) (node (lf 33539064487963) (lf 131948912148508) (lf 33539064487963) (lf 33539064487963)) (node (lf 6241755165) (lf 950367284923760682) (lf 6241755165) (lf 6241755165)) (node (lf 3178765) (lf 7010564470111323176980) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1335435) (lf 3391773) (lf 90170691354660) (lf 1335435)) (node (lf 1351843) (lf 123158389325900) (lf 1351843) (lf 1351843)) (node (lf 4094124077) (lf 8264916051025648255006) (lf 4094124077) (lf 4094124077)) (node (lf 1925349) (lf 6936615357632695353352) (lf 1925349) (lf 1925349))) (node (node (lf 7379454313395251101828) (lf 3539279) (lf 6272640672762163413028) (lf 7379454313395251101828)) (node (lf 1400875) (lf 774698305845559312) (lf 1400875) (lf 1400875)) (node (lf 57729796874249) (lf 8855364989270316662824) (lf 57729796874249) (lf 57729796874249)) (node (lf 132506789388489) (lf 6124985642184786214924) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 44533509398541) (lf 954852740864573456) (lf 1044926379994841126) (lf 44533509398541)) (node (lf 34637904994343) (lf 756688303369289752) (lf 34637904994343) (lf 34637904994343)) (node (lf 53331750412305) (lf 1116994970222805038) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129856913457) (lf 6936777489418304241676) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12282159239) (lf 1116985077504344104) (lf 8781695110963702595632) (lf 12282159239)) (node (lf 7852204069) (lf 92364077334556) (lf 7852204069) (lf 7852204069)) (node (lf 6510288981) (lf 1008919572671742028) (lf 6510288981) (lf 6510288981)) (node (lf 136905775554793) (lf 7231970431693979353102) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 10000343173) (lf 3211559) (lf 1062940782262845478) (lf 10000343173)) (node (lf 88858040197222780681601030) (lf 684626310076760080) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12819292319) (lf 7600896314765679738910) (lf 12819292319) (lf 12819292319)) (node (lf 7852597349) (lf 6272631650169745866760) (lf 7852597349) (lf 7852597349))) (node (node (lf 11476885643) (lf 3473761) (lf 9002776810074652622884) (lf 11476885643)) (node (lf 1417261) (lf 8264961079325340647440) (lf 1417261) (lf 1417261)) (node (lf 8560262142083443769540) (lf 6863008545114027376684) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7315742763) (lf 87970325921804) (lf 7315742763) (lf 7315742763))) (node (node (lf 114908697043081) (lf 954870333587488792) (lf 8560081977201117233194) (lf 114908697043081)) (node (lf 26941189365777) (lf 819738698689396760) (lf 26941189365777) (lf 26941189365777)) (node (lf 123709085573265) (lf 7600896327959819272246) (lf 123709085573265) (lf 123709085573265)) (node (lf 132507192074417) (lf 7674692288364302270476) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 972865490711134356) (lf 1116987276527599660) (lf 8781496953679609561138) (lf 972865490711134356)) (node (lf 93696104730989123407757334) (lf 102258474074140) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101272217) (lf 950352988990685192) (lf 15101272217) (lf 15101272217)) (node (lf 15839494332) (lf 1098966279941685268) (lf 15839494332) (lf 15839494332)))) (node (node (node (lf 10134560903) (lf 3309873) (lf 1044931881311469616) (lf 10134560903)) (node (lf 26940786663433) (lf 819734300642738192) (lf 26940786663433) (lf 26940786663433)) (node (lf 565315) (lf 9150666011339979096094) (lf 565315) (lf 565315)) (node (lf 16443547813) (lf 792708304966385672) (lf 16443547813) (lf 16443547813))) (node (node (lf 774698310208405636) (lf 3342701) (lf 846766893926121508) (lf 774698310208405636)) (node (lf 59926672416781) (lf 927820693310636048) (lf 59926672416781) (lf 59926672416781)) (node (lf 51132458639373) (lf 7600959372857044434988) (lf 51132458639373) (lf 51132458639373)) (node (lf 13429720636300764741676) (lf 8560027917512914272268) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 12013707411) (lf 116559171977244) (lf 1098971775351849002) (lf 12013707411)) (node (lf 16174686381) (lf 8855274908481676066840) (lf 16174686381) (lf 16174686381)) (node (lf 1990867) (lf 9150539923744552026166) (lf 1990867) (lf 1990867)) (node (lf 2007157) (lf 846764700405825550) (lf 2007157) (lf 2007157))) (node (node (lf 10478164998020038606868) (lf 107214598144054) (lf 1098981670956531768) (lf 10478164998020038606868)) (node (lf 31339772715033) (lf 900822184887795740) (lf 31339772715033) (lf 31339772715033)) (node (lf 1810635) (lf 116009483894820) (lf 1810635) (lf 1810635)) (node (lf 3227907) (lf 6567806583544469602324) (lf 3227907) (lf 3227907)))) (node (node (node (lf 79791760605869320014209030) (lf 3293509) (lf 129753110380600) (lf 79791760605869320014209030)) (node (lf 97318121824421) (lf 8855148803294062952464) (lf 97318121824421) (lf 97318121824421)) (node (lf 954873085387358340) (lf 1008898681950552104) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1908841) (lf 8781496930589865377800) (lf 1908841) (lf 1908841))) (node (node (lf 113810124972175) (lf 3244417) (lf 6567806593440074252326) (lf 113810124972175)) (node (lf 103915728511141) (lf 837753097467166744) (lf 103915728511141) (lf 103915728511141)) (node (lf 131405666967695) (lf 8855446056262632734764) (lf 131405666967695) (lf 131405666967695)) (node (lf 13503516619794991923246) (lf 7674611223571009454092) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 954846693886673028) (lf 954870333990141982) (lf 9002812845468741419056) (lf 954846693886673028)) (node (lf 1089973376418857106) (lf 774706000279355420) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 974919) (lf 9150539925943575281722) (lf 974919) (lf 974919)) (node (lf 2040055) (lf 6936741461720796839950) (lf 2040055) (lf 2040055))) (node (node (lf 855771900802187406) (lf 954870335869190202) (lf 8560226102284798001212) (lf 855771900802187406)) (node (lf 94905178124558541550665770) (lf 1008922871206674460) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 794719) (lf 116010288349232) (lf 794719) (lf 794719)) (node (lf 3326221) (lf 9002812830075578630164) (lf 3326221) (lf 3326221)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408145) (lf 7231970434992514236436) (lf 77978150488493595035746308)) (node (lf 10805829777) (lf 1116994973108994106) (lf 9003056046445689634876) (lf 10805829777)) (node (lf 103916399648939) (lf 1117024657037197340) (lf 103916399648939) (lf 103916399648939)) (node (lf 123709890896033) (lf 5460866824533992112136) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 110512261111943) (lf 3424585) (lf 1071960076145508412) (lf 110512261111943)) (node (lf 128104447402121) (lf 6862945479326081286160) (lf 128104447402121) (lf 128104447402121)) (node (lf 5302198343) (lf 8264961092519480180776) (lf 5302198343) (lf 5302198343)) (node (lf 108807751488355205487820840) (lf 8707800026287440527368) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 927828394321764486) (lf 756694357259911184) (lf 6567833615037838524454) (lf 927828394321764486)) (node (lf 130304812884133) (lf 1008889885857382424) (lf 130304812884133) (lf 130304812884133)) (node (lf 1071971074416623758) (lf 927841584031383598) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16175194319) (lf 6567833600744187363340) (lf 16175194319) (lf 16175194319))) (node (node (lf 2080579607) (lf 92369915854888) (lf 1098975073886732336) (lf 2080579607)) (node (lf 7852204083) (lf 86866519113756) (lf 7852204083) (lf 7852204083)) (node (lf 1777863) (lf 1008916274136842312) (lf 1777863) (lf 1777863)) (node (lf 2023655) (lf 801718802756026382) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1089541) (lf 3408159) (lf 1044925284241702948) (lf 1089541)) (node (lf 3020234789) (lf 1008919579315667022) (lf 3020234789) (lf 3020234789)) (node (lf 1548475) (lf 954849988058660894) (lf 1548475) (lf 1548475)) (node (lf 1990887) (lf 747685508200841224) (lf 1990887) (lf 1990887))) (node (node (lf 1006739467) (lf 3490133) (lf 8560036937906308562980) (lf 1006739467)) (node (lf 90068884532267570048622626) (lf 819734300642885648) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 128106595147973) (lf 9150593959243499175976) (lf 128106595147973) (lf 128106595147973)) (node (lf 136905372803241) (lf 6936642381429482881036) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10035389090457605734408) (lf 107212584484888) (lf 8560136018197622521894) (lf 10035389090457605734408)) (node (lf 61026184060943) (lf 8855193843688383250456) (lf 61026184060943) (lf 61026184060943)) (node (lf 62128917192781) (lf 131948912148526) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129722695729) (lf 9002812825677532119052) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10330573011789929414664) (lf 878301994438541356) (lf 855781789896474674) (lf 10330573011789929414664)) (node (lf 7852040213) (lf 94561087356956) (lf 7852040213) (lf 7852040213)) (node (lf 8120967257) (lf 1080987063388209228) (lf 8120967257) (lf 8120967257)) (node (lf 1121531563521933528) (lf 7674728318260832927758) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 13221601413) (lf 3162411) (lf 846770199171924010) (lf 13221601413)) (node (lf 819747502366670982) (lf 6715299469142098378768) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 12819325087) (lf 900806791993557022) (lf 12819325087) (lf 12819325087)) (node (lf 7315693605) (lf 8707601867903835865096) (lf 7315693605) (lf 7315693605))) (node (node (lf 42332338626571) (lf 3309923) (lf 8560081973902582349860) (lf 42332338626571)) (node (lf 33538124898341) (lf 7600896307069098344464) (lf 33538124898341) (lf 33538124898341)) (node (lf 8560262142083443753096) (lf 8264961094718503436332) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906726059) (lf 1044923083876270092) (lf 15906726059) (lf 15906726059))) (node (node (lf 114910844559497) (lf 107213658325020) (lf 6936777505910978658346) (lf 114910844559497)) (node (lf 62125695672361) (lf 1080947480969199640) (lf 62125695672361) (lf 62125695672361)) (node (lf 132506252353681) (lf 7822320307239519846454) (lf 132506252353681) (lf 132506252353681)) (node (lf 132506789224625) (lf 8707718963693170966540) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 2080612379) (lf 107214866432046) (lf 8707718984583891894322) (lf 2080612379)) (node (lf 100617327796375) (lf 123151745138716) (lf 100617327796375) (lf 100617327796375)) (node (lf 761931) (lf 87970326142988) (lf 761931) (lf 761931)) (node (lf 1949886) (lf 6936714443421567451156) (lf 1949886) (lf 1949886)))) (node (node (node (lf 13356032135) (lf 3424567) (lf 855781796473192498) (lf 13356032135)) (node (lf 31339370061861) (lf 954842291477118992) (lf 31339370061861) (lf 31339370061861)) (node (lf 1613893) (lf 774711499985092648) (lf 1613893) (lf 1613893)) (node (lf 7986864231) (lf 7010564463514253410312) (lf 7986864231) (lf 7986864231))) (node (node (lf 94567664820356) (lf 3482023) (lf 1098968476816965668) (lf 94567664820356)) (node (lf 90671650296583557193433100) (lf 8855364976076177129488) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 100344827939109294114947084) (lf 927836086473424940) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507057823917) (lf 6494001588452941152268) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 46730922074131) (lf 878294296917508126) (lf 8707709972986590625834) (lf 46730922074131)) (node (lf 16174686353) (lf 954846689524023320) (lf 16174686353) (lf 16174686353)) (node (lf 102762089264516544363790356) (lf 7822320309438543102010) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 136905641320661) (lf 6272631653468280750094) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10551960965571011592206) (lf 1080963973643681827) (lf 1062957271447273528) (lf 10551960965571011592206)) (node (lf 66524279021593) (lf 1116994970222805020) (lf 66524279021593) (lf 66524279021593)) (node (lf 120960373571738) (lf 1044951123033391140) (lf 120960373571738) (lf 120960373571738)) (node (lf 3350935) (lf 6567833605142233874452) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335429) (lf 3358995) (lf 9002857866071852417044) (lf 1335429)) (node (lf 15100813465) (lf 954873085252239432) (lf 15100813465) (lf 15100813465)) (node (lf 105015911211163) (lf 8855193846986918133790) (lf 105015911211163) (lf 105015911211163)) (node (lf 123709823778976) (lf 6493884492663606050824) (lf 123709823778976) (lf 123709823778976))) (node (node (lf 110512261111941) (lf 3391821) (lf 1044942876427747396) (lf 110512261111941)) (node (lf 128104984289417) (lf 7822176171160722800656) (lf 128104984289417) (lf 128104984289417)) (node (lf 13893165191) (lf 8855274917277769089064) (lf 13893165191) (lf 13893165191)) (node (lf 108807751488355205353373736) (lf 6272532573176966791180) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 26939175854093) (lf 107212047761424) (lf 8560081975002093977638) (lf 26939175854093)) (node (lf 8707709976289488486540) (lf 711652307095502872) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 53331750412365) (lf 1116992771199516718) (lf 53331750412365) (lf 53331750412365)) (node (lf 1974385) (lf 7231916387398939181068) (lf 1974385) (lf 1974385))) (node (node (lf 10268893331) (lf 837761900606865448) (lf 8560136023695180660784) (lf 10268893331)) (node (lf 3422855189) (lf 1080950779503951900) (lf 3422855189) (lf 3422855189)) (node (lf 2023635) (lf 8265069196502723313736) (lf 2023635) (lf 2023635)) (node (lf 8121131113) (lf 8781451897892126474254) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 4630585349) (lf 3522847) (lf 765703206855852070) (lf 4630585349)) (node (lf 125905692565637) (lf 1008922877850550356) (lf 125905692565637) (lf 125905692565637)) (node (lf 34638576148527) (lf 819741998700740638) (lf 34638576148527) (lf 34638576148527)) (node (lf 1925283) (lf 846764700003172360) (lf 1925283) (lf 1925283))) (node (node (lf 9597722763) (lf 3539287) (lf 765702100364902436) (lf 9597722763)) (node (lf 102815948431499) (lf 954842291477266448) (lf 102815948431499) (lf 102815948431499)) (node (lf 128107132035269) (lf 900814488306303020) (lf 128107132035269) (lf 128107132035269)) (node (lf 9150666052579048063144) (lf 8707529812508821061644) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 114908697059469) (lf 107212584632344) (lf 7674728331454972461094) (lf 114908697059469)) (node (lf 34637770743823) (lf 7379472332187444281368) (lf 34637770743823) (lf 34637770743823)) (node (lf 53331750363153) (lf 1008922871206674478) (lf 53331750363153) (lf 53331750363153)) (node (lf 7584161873) (lf 936825693676175372) (lf 7584161873) (lf 7584161873))) (node (node (lf 88520954929301) (lf 107213927055404) (lf 1071954575231483954) (lf 88520954929301)) (node (lf 34638441930803) (lf 94563100622876) (lf 34638441930803) (lf 34638441930803)) (node (lf 8120901657) (lf 8855392031758801862734) (lf 8120901657) (lf 8120901657)) (node (lf 16443613405) (lf 792721505279934484) (lf 16443613405) (lf 16443613405)))) (node (node (node (lf 7231862348606289805445) (lf 3375405) (lf 1062942981286101034) (lf 7231862348606289805445)) (node (lf 1035927981061849222) (lf 7822104113566684741648) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12685025441) (lf 1008893184392658974) (lf 12685025441) (lf 12685025441)) (node (lf 16443580645) (lf 7674593206973476683784) (lf 16443580645) (lf 16443580645))) (node (node (lf 42334217707533) (lf 3260777) (lf 801730897383931940) (lf 42334217707533)) (node (lf 59927477723179) (lf 9150422809263519252496) (lf 59927477723179) (lf 59927477723179)) (node (lf 13893197963) (lf 837764093791649836) (lf 13893197963) (lf 13893197963)) (node (lf 1071986469458493610) (lf 6125057699778824273932) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 7674638256168252850316) (lf 100066497314844) (lf 8707664936990316838954) (lf 7674638256168252850316)) (node (lf 91882494582086001678942224) (lf 7822239225953552613400) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 8855446076609906933904) (lf 1080963973643862070) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1085498367650955440) (lf 9003074034455920082956) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10671579275) (lf 123158389325870) (lf 9003074055346641010738) (lf 10671579275)) (node (lf 1107989974220161190) (lf 900819985864507420) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 680011) (lf 950356287794053132) (lf 680011) (lf 680011)) (node (lf 25770786912) (lf 6567788569145960087572) (lf 25770786912) (lf 25770786912)))) (node (node (node (lf 40133852274697) (lf 3391803) (lf 1071954578587369522) (lf 40133852274697)) (node (lf 57728185999397) (lf 6198817656675055681552) (lf 57728185999397) (lf 57728185999397)) (node (lf 97926090784102505085681668) (lf 8855211866882985787432) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16577798375) (lf 1044909887320424456) (lf 16577798375) (lf 16577798375))) (node (node (lf 43433863553039) (lf 3449251) (lf 8560136017098110894116) (lf 43433863553039)) (node (lf 130304007577771) (lf 8855446040869469945872) (lf 130304007577771) (lf 130304007577771)) (node (lf 100949364644900102929465414) (lf 1116987273641558060) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1957999) (lf 8707610877302113878028) (lf 1957999) (lf 1957999))) (node (node (lf 5704458261) (lf 819744752982736926) (lf 8707718980185845383210) (lf 5704458261)) (node (lf 3691405331) (lf 7822347312344609701912) (lf 3691405331) (lf 3691405331)) (node (lf 9003002018649834406084) (lf 1080966172667117626) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16443547861) (lf 8707601871202370748430) (lf 16443547861) (lf 16443547861))) (node (node (lf 86441664369572064459407374) (lf 1116992774085738550) (lf 8560145037491505184828) (lf 86441664369572064459407374)) (node (lf 34638710399019) (lf 113254932774940) (lf 34638710399019) (lf 34638710399019)) (node (lf 6510321693) (lf 950357389318963242) (lf 6510321693) (lf 6510321693)) (node (lf 3227913) (lf 9002803822876323872788) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1335431) (lf 3490073) (lf 765702107344224292) (lf 1335431)) (node (lf 319523) (lf 113262784528460) (lf 319523) (lf 319523)) (node (lf 855787295844155546) (lf 7379472335485979164702) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 876647) (lf 7674476113383164837896) (lf 876647) (lf 876647))) (node (node (lf 110512261243017) (lf 3359055) (lf 1062977066146562152) (lf 110512261243017)) (node (lf 1044928033423917192) (lf 774698303832293392) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 44535120437257) (lf 9150485872852442087464) (lf 44535120437257) (lf 44535120437257)) (node (lf 136904835915945) (lf 7674485122781442850828) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 44533509398543) (lf 878304191582781456) (lf 7010564480006927826982) (lf 44533509398543)) (node (lf 34637904994347) (lf 8855148807692109463576) (lf 34637904994347) (lf 34637904994347)) (node (lf 62127843434569) (lf 954865381221548078) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856946225) (lf 8781442889593360089100) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10671546515) (lf 1008913530189774888) (lf 9002866888664269963312) (lf 10671546515)) (node (lf 4094107669) (lf 819747494782369820) (lf 4094107669) (lf 4094107669)) (node (lf 2023575) (lf 9150539933640156676168) (lf 2023575) (lf 2023575)) (node (lf 8121032761) (lf 1044913185855307790) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 4630683653) (lf 3309861) (lf 846768000148668454) (lf 4630683653)) (node (lf 1026913085091496068) (lf 1080987068958376032) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 12819325111) (lf 8855256897381701435422) (lf 12819325111) (lf 12819325111)) (node (lf 8929278100447367282850) (lf 1062937482117349384) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10403045515) (lf 3375457) (lf 8560054952304818077732) (lf 10403045515)) (node (lf 1053936882281627786) (lf 6863008529720864587792) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 128107668971721) (lf 1008900880973807660) (lf 128107668971721) (lf 128107668971721)) (node (lf 9150666052578913616040) (lf 765699906978791436) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 114910844559503) (lf 107212584878104) (lf 7010555475006696325162) (lf 114910844559503)) (node (lf 61027123585063) (lf 8264916047727113371672) (lf 61027123585063) (lf 61027123585063)) (node (lf 132505178595529) (lf 1117015860944044078) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192107217) (lf 1098955282677432332) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 119307817394313) (lf 1008913530458210348) (lf 7674692309255023198258) (lf 119307817394313)) (node (lf 34638307680295) (lf 1080958476085461020) (lf 34638307680295) (lf 34638307680295)) (node (lf 14564368537) (lf 8855446078252865290324) (lf 14564368537) (lf 14564368537)) (node (lf 16376496348) (lf 882793497827508244) (lf 16376496348) (lf 16376496348)))) (node (node (node (lf 2617368583) (lf 3211569) (lf 846773497706807344) (lf 2617368583)) (node (lf 22542605918217) (lf 756683904920027152) (lf 22542605918217) (lf 22542605918217)) (node (lf 104466222547104) (lf 8265096195010743402526) (lf 104466222547104) (lf 104466222547104)) (node (lf 15906676933) (lf 765686707202113544) (lf 15906676933) (lf 15906676933))) (node (node (lf 81000834017453136196747268) (lf 3195245) (lf 8560090981101837107236) (lf 81000834017453136196747268)) (node (lf 59926672416805) (lf 8265042144118633463824) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928820162629) (lf 8855274919476792344620) (lf 59928820162629) (lf 59928820162629)) (node (lf 13429734148749317144620) (lf 738667308461096972) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 3422724115) (lf 10939367452) (lf 882798990016839722) (lf 3422724115)) (node (lf 97318390276241) (lf 837753098675372056) (lf 97318390276241) (lf 97318390276241)) (node (lf 679955) (lf 9150512902146787754038) (lf 679955) (lf 679955)) (node (lf 16443662515) (lf 765699907113009166) (lf 16443662515) (lf 16443662515))) (node (node (lf 33537050976269) (lf 837769597188259894) (lf 1044938474622779448) (lf 33537050976269)) (node (lf 3825655849) (lf 1008906378532012060) (lf 3825655849) (lf 3825655849)) (node (lf 1007643) (lf 950352989795991572) (lf 1007643) (lf 1007643)) (node (lf 3187075) (lf 8560036929110215540756) (lf 3187075) (lf 3187075)))) (node (node (node (lf 79791760533807327459983364) (lf 3178821) (lf 107762877497400) (lf 79791760533807327459983364)) (node (lf 57727649128457) (lf 6862900443329807499280) (lf 57727649128457) (lf 57727649128457)) (node (lf 125908377215173) (lf 92364077383720) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040911015) (lf 7674692286165279014920) (lf 16040911015) (lf 16040911015))) (node (node (lf 87420906365067) (lf 3416479) (lf 7674728330355460833316) (lf 87420906365067)) (node (lf 103915460059277) (lf 774702701744455704) (lf 103915460059277) (lf 103915460059277)) (node (lf 131405666967755) (lf 8265096202707324796972) (lf 131405666967755) (lf 131405666967755)) (node (lf 13503521126143666995278) (lf 6936741460621285212172) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 83572884127876) (lf 107212987531294) (lf 6936777509209513541680) (lf 83572884127876)) (node (lf 837769598262853778) (lf 9150593950447406153752) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 729159) (lf 9150512904345811009594) (lf 729159) (lf 729159)) (node (lf 8121147447) (lf 8781397854696597929998) (lf 8121147447) (lf 8121147447))) (node (node (lf 105014031999119) (lf 107214866579514) (lf 8560172059089269456956) (lf 105014031999119)) (node (lf 67624059232307) (lf 136347495530524) (lf 67624059232307) (lf 67624059232307)) (node (lf 15101305045) (lf 1044951123436044330) (lf 15101305045) (lf 15101305045)) (node (lf 3195149) (lf 7674647256766074994708) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1597579) (lf 3440925) (lf 846766900637040676) (lf 1597579)) (node (lf 1368227) (lf 131954482479180) (lf 1368227) (lf 1368227)) (node (lf 4094124061) (lf 8855211861385427648542) (lf 4094124061) (lf 4094124061)) (node (lf 1990885) (lf 7674485120582419595272) (lf 1990885) (lf 1990885))) (node (node (lf 7379454317793297612932) (lf 3375445) (lf 6494001601647080685604) (lf 7379454317793297612932)) (node (lf 32438747504683) (lf 7600833256674315042832) (lf 32438747504683) (lf 32438747504683)) (node (lf 99135754527527676485877828) (lf 8265096200508301541416) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 132506789388457) (lf 6272559594774731063308) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 44533509398537) (lf 954870333050617872) (lf 1062940778772758566) (lf 44533509398537)) (node (lf 26941189316623) (lf 6862945483724127797272) (lf 26941189316623) (lf 26941189316623)) (node (lf 62127843434513) (lf 109956263641134) (lf 62127843434513) (lf 62127843434513)) (node (lf 7584211025) (lf 7010564465713276665868) (lf 7584211025) (lf 7584211025))) (node (node (lf 6715326495144419672198) (lf 1116999921246863400) (lf 9003056039848619868208) (lf 6715326495144419672198)) (node (lf 7852204053) (lf 954855485616750620) (lf 7852204053) (lf 7852204053)) (node (lf 5973385289) (lf 1080977167783411788) (lf 5973385289) (lf 5973385289)) (node (lf 136905641238745) (lf 7674692289463813898254) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 11074084997) (lf 3227943) (lf 1098969579281874982) (lf 11074084997)) (node (lf 88859811120685952419553314) (lf 5829855753602429288464) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1564855) (lf 7822257243650597011486) (lf 1564855) (lf 1564855)) (node (lf 7047258181) (lf 6493992579054663139336) (lf 7047258181) (lf 7047258181))) (node (node (lf 13624500363) (lf 3514795) (lf 6567833613938326896676) (lf 13624500363)) (node (lf 26941055131685) (lf 8855256889685120040976) (lf 26941055131685) (lf 26941055131685)) (node (lf 7969930299079227113608) (lf 7379517379178834346028) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 8255299691) (lf 846764700271607820) (lf 8255299691) (lf 8255299691))) (node (node (lf 97317584773261) (lf 1008913529116033048) (lf 8707655929791062081578) (lf 97317584773261)) (node (lf 62125695688749) (lf 837753097467314200) (lf 62125695688749) (lf 62125695688749)) (node (lf 132505178595473) (lf 7822257256844736544822) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507191877809) (lf 8560136003903971360780) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 972861642219094152) (lf 1116999921515298860) (lf 9002857882564526833714) (lf 972861642219094152)) (node (lf 93696104730988573316399126) (lf 109955994992668) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16711885001) (lf 950356287525617672) (lf 16711885001) (lf 16711885001)) (node (lf 134156258083004) (lf 6272631656766815633428) (lf 134156258083004) (lf 134156258083004)))) (node (node (node (lf 11208302727) (lf 3506485) (lf 1062946279820984368) (lf 11208302727)) (node (lf 57727649128487) (lf 837748699420655632) (lf 57727649128487) (lf 57727649128487)) (node (lf 581699) (lf 774711497971826728) (lf 581699) (lf 581699)) (node (lf 15369543845) (lf 6936768480020026228744) (lf 15369543845) (lf 15369543845))) (node (node (lf 79174300680324) (lf 3162479) (lf 855774093315080228) (lf 79174300680324)) (node (lf 33538124849165) (lf 1008885487811264528) (lf 33538124849165) (lf 33538124849165)) (node (lf 59928551661581) (lf 7822320301741961707564) (lf 59928551661581) (lf 59928551661581)) (node (lf 13429734148748914294828) (lf 8707601870102859120652) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 12013723795) (lf 116561319460892) (lf 7010609518202224869418) (lf 12013723795)) (node (lf 132503030833297) (lf 9150422813661565763608) (lf 132503030833297) (lf 132503030833297)) (node (lf 1728659) (lf 8855446061760190873654) (lf 1728659) (lf 1728659)) (node (lf 66528306159701) (lf 882793497424855054) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10478164998020038606860) (lf 927848737836482614) (lf 1044939574134423608) (lf 10478164998020038606860)) (node (lf 66524279136297) (lf 102259682131996) (lf 66524279136297) (lf 66524279136297)) (node (lf 1810587) (lf 116009886548010) (lf 1810587) (lf 1810587)) (node (lf 3252619) (lf 765693304271880212) (lf 3252619) (lf 3252619)))) (node (node (node (lf 79791760605869320014209028) (lf 3342661) (lf 134151156957240) (lf 79791760605869320014209028)) (node (lf 92919941079177) (lf 9150296708473952649232) (lf 92919941079177) (lf 92919941079177)) (node (lf 1026930679425286276) (lf 1080956277062221864) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66528037642313) (lf 9002857859474782650376) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 711647915559436422) (lf 3277185) (lf 765703199876530214) (lf 711647915559436422)) (node (lf 97318390243469) (lf 900803493189877784) (lf 97318390243469) (lf 97318390243469)) (node (lf 131405532717199) (lf 9150593961442522431532) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175194347) (lf 8560054939110678544396) (lf 16175194347) (lf 16175194347))) (node (node (lf 116558232961156) (lf 1008913529518686238) (lf 846773490995888176) (lf 116558232961156)) (node (lf 8929061901273685835922) (lf 86864505847836) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 581655) (lf 8855446063959214129210) (lf 581655) (lf 581655)) (node (lf 16712130791) (lf 792711603501269006) (lf 16712130791) (lf 16712130791))) (node (node (lf 855771900802154638) (lf 1008908582051905594) (lf 8707800054874742849596) (lf 855771900802154638)) (node (lf 94905178124558541550665754) (lf 1080980466318344220) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778319) (lf 116011093688376) (lf 778319) (lf 778319)) (node (lf 3162383) (lf 846758097833099284) (lf 3162383) (lf 3162383)))))))
set_option maxRecDepth 524288 in
private def p36818 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa9c95a82b7221a02e474083231c3d11be16282db24ea396a153c251069a21543eb8847054e396c20383e98ad639da153c6bd054d032673692b72472388c10e80c9241a1d5c7458399085239da064d2af1cb608b415e92391c46057402482510dba39841d692b5054a211c3eb885510d621c443b9269060e0c2473b8e1707323a2c1a6834b01921e341f481a102ed109636285e681931c3c36e8e6115a615842b684251d060334064845d0e621c842378e851d12124c5735269a55e396c36e92b5054a211c3eb8855057a094473092691d0d0a9615e86dd054a398295ace5b256a398295bd2af1cb60af491c8e2302ba1b74730821d25060ddc7458e6d073239dc18283071c2e3a1c05486bd0556211c42487d70fb6215441e8dc3256b1adc18b83c11d01370e0ae821d06fa18c41bb804904a21b747308dc31c9f0a0474287270699370e1d68dc31c9e08f40288057004a387c05d80b70bce17ec0bf52afa472388c0ae821d05e239dc957878ba5061e2a957c2f11cee08b42058411055e0ac495787570f154ace1a692b1907623cc42a52af9cee09143c5ce8b0ad70e647364245843a48340ae80491b86091423285e70ad605fa122c637004a091431b80250f1606741ea5239a472396c939928985e24a22956c3971cd949ce10e9272a523011470b800b0dba398410e82d905ba39dc743840725214a9e1cf8e6ca547087432e8757047200341bd5239a4724a8c73642a5854a0a9c70b86bd06123a1a951c2bd053a1b7473083971cee0c141838e171d0e02a435e82ab108e1f5c42a88d524de0a04742863b0e4e1b5a937c2511cc21adc934c72b069948e67368397073e39dc91c8e8a854b02a416182a4a473087432e8239001a109c94146dd843a1b7473692391c460e149378397073e4a9c7348e5b1cee3a2c128827d05161d5c10c865d1c9e3a1411c8665001a0114941837b1c2e0fac20183ad1d0249a411f92a3255720f4954c8f510914a2e13e821d255208d430d861d25154aa6004800b0496189415b52a78dba4a0693f8e83043a08cc9408230a54b1b1c15b52a381520ab435e87b11d0d49a619492691cb54a8610e800b047149a619b833524d14a7e32e929b843a4a6a94ec21d04714a6e0228238a5330d8c62f5263843a498a94bc461009a197c23f529588c2013432f8480a5271184026865f09054a4636382b8a51f08743298232a51b23cc423523980921b74736821d1b8608e432f865d1d160e1c734815d02fe05dc2db85fb24714a2e12587f580260ada36ec30105fa0bfc1758e871cee385c72d87f50dba3a0c73692891c464a2c0bf856d07323a2a945c15d070239a2944ce6d072e39da943c5fb0ae54a163fc926d91d221ea36ec2ff1c2e00cc1808e8709be191422e82fd1cee0bac72d87f501521af410c82bd043a4a1411b861f0cba3a2c36e88d511b21f5c3ef884710f60aac23a83eb07e6158c734926d1c454a1617f8e1706023a1c26f864505fa0bac72d86bd057a087413e828b1c9e39b47428665250a1f5c46a86dca50b3a1c70b864508ba02a435e82191cee211c46182ab0c320fac1f987531cd20df40ae83971c451fd605486bd04320af410e800d004e01340248e831c46117432284df03ae035c3fa87f90fae1f7c423887b055611d41f583f30ac639a474592838eae0df2940c0491c46011470b80270016117410e861d0c72196432e8e871d16137c2b1847510f61f7c46c82b71cb61af416886dca4ff0874026865f046949f602280e0a4f7236493cc8e9106949de36680bf057149be9378e2324e749cc7365275880e39da939c397070a0e7c73b8e691d16101c938c65d0eae0df40068238a4df012411c861f0cba39b47458399070e39dc734840724db05741be526b8fea21dc06b817108e949a670f8e890172499e36582b6a4cb1b6442388f311a9498e201926186ee0de4006861f0471497e10c80570656090292ec8051b6b23e44124ae78cda487a083c6570f6d04160828013020d2b7662e8af101da36d2569c7570ee1147e28f925d15ba148c2868ae68a3f147c56e8ad90a222b4a28fc51f1b12144c6c8451f8a56147c6c2525d8a62149428c8d9e95bb2b74570851715a1496e02a866504814966638868319c9495e14c82910ca61ab292ac0b90d8e0aea929cb2902de32d2444c8e711111ade7278e61062a396a35ac6b70c361ad2722c25f04a63912928c5bb0c19493e10b821504324272259c0b305da0372253c4b3094e1662910c6cb0e194436111840b06fa18ac15a5105a20a0cac18f9138a20b443418c9104898f488410081cf00491306263858709814936230856d0cb6120a364c6c90bcd492e2e081bea49317040e0524791721a3e47b88a08d1b1a3c309868ca48b17cc2b381db2487228c920c8ef103d48fe2f781db0c0a48f640e88f7117148ee26584e2a473087411c817f0cba15ba91bc5dd0c1548d62458506a467122c918c5350a0548be7248e5d04c6398a916c6cb057548ae41288f9102148a62e181c08387072420f83fe8373070c2c581b8a44f102405e82b8a44b1af436b522380160ada910c197039a080290fc64f0d59487637186eb0c6d486e0e881faa4330db41dd5217812e130a38dc71b0e2a480a90ac18d03d1484e05880b50bcd4846317861d241f012411c520d82ba0dea905c2150451) (ReplayFast.packedGroup 6 0x129625292df91424b7647b8884a5b705c40ee52d991de228a96bc56903524b5645088f710254b3e96792d38efa4b4621d87c4a59f1df45c985f30aa61d7463181c90f8a05c42168441087e112c6048c610c024b2c636859d0ad24854966c8a111ee209a965c5bb25794b262b488a311de207c0ee52c78cda1f0a962c77d0d2218dc37f87c2a58706540de52c18efa1f0c38186ff0f4a4afe3b2876b0c6d20b645f882c903b23dc40e52bd8bf2183295dc1dd2573209447c881aa56f16d43d252b58b521812957c1cf03f508a601c8228a55b133c91952678166499a953c67b0cf21662948c7890f890df631e878f0d0d0586315862f02c20df2944c04301c9205e45f8816a50302cc06e52758c9a1aba939c64f0d5d49c632686ec906b20d447488d90dad49be11080b305ee0ae2935c7190df149a609680dca4cb1b1c05982fb057108e611c8832908f19c44235261817a179a46dc22311b5493632a87ba81cf0d9c071c0e30016039a91cc5c3037d1fd633b86cb0fea093a911c6c70569483e3ac87a4a21b1d0c3268671050a1aba208c22308213a2e39e86ae9d1319c414282a49d0f16243e14e8582ba0dde11183769d0302b419582a89cdb18ac734c22306f939862fb85729cb702e415b4e4fa4260392711c00901fd21f645a887c9c3f09144184e17a51a0aa26e1c04302ed2b9e22e856308e5237611186250c56093c00a837e91b7004c00d824f0c4e0dfa466c6bb0dad1eae39a86b08f471e8c2c487aa90d71a1c425c859109323a4466484780c6093a3fbc8f50fed20ee329929c9033212c41f925e8ff71b0c37647d58faa001a192c32506991fa62ee87bc8fcf21541a547d98fb2001a3f1c6630e3a1a1a3efc8e911b11f6e95883508faf0874907478b8fd2206236ec0670b311ade33686b08907118424144758dae0d341f4c23911ad0a9e10e8045060a08c206bc6bd043202a426f80d6854b018c125423991ea215a119c2470492004c31282ba845f197410dc21d0465035e93282a88193087410d80c907d608e415382bd045e08dc00682a51d16035c94182f5060e39a472d83f31ced0a9611c821d045e08dc0248e23008a385c013800d054e0af44388e8308ba086c06483eb0dba19241c983a51cd239dc1bb82f1060e4ad472d8e870fc602a426f82a9251a49aa117c2a70cba3a2c1178e17060a0fa2117c2a7057a08e432c82a51cb61b7473086531d0a3a1c393865d1d161f8c11786390c3621c4741845d0436087401980a909be1b6446a88d90fae1f7c423887b055211d435b85610ac6092c71182ab802a05fa153d2810473086c06483eb043a0aac73682a71cd215ac745839f047115ae10e92708473388c024815d0472187c1be446f843a4982155ce6d08de39a410d80c907d608741558e87060e39dc1cb83991c463a2c208c15d25050aae2378e690822396c15e821b01920fac36e821d0d7a0aac73b83051c2e02a42b58e8b073e388c0ae8377256a0aa442388490fae1f6c42a883d1b8515ae2088e5b057a11bc73482ab1cee0c1470b80a90d7a094410d80c907d61b74730821d0eae0de495a82a9108e1f5c42a8e4f24dd11be73683871d160e14711821b057a10440648e5b07e639dc1828e1701520c1c74386bd07f23a0411586dd1cc20874435846f05023a1431d87270db223543eb884705520c6418d8e1f1d12018c33b843f049d11be72d86bd0d6e0aa442387d710aa49ba208c2f11cee0aac2b58e68855f1f9c46e42ab855e057415542af843603241f5821d0f150916479883a8437087410c821b1cb639a42378e6d0ff608b41788e77072e0e647118e8b02ba4a0c3ab82af0562102c20882448ff739b410d8e690432396c10e92731c4601240ae82390c3e19741be8e8b080e0e6473b446f8432396c10e846f054a196417a823288df086c73482191cb6087415e929104610a9606b87fb08de3a2a064c6dd1cc2087406482a5057a08cc1188659008a3a1c16e8e16854b032410e82a50cb208cc11b8307009239dc155d2ad1c450a9606488711d06117410e8e8701ae3a2c32187e30ff611bc72d82a5046e009c02280491c2e388c05484df24d64a3415542a58192035c74587fb08de396c3f18e870c8621c474186dd1cc2087430f86531d0a1c9c46d8e17060a39dc1c683a51cd2388c912920d11aa4ad43eb88470549236e05484df24ca0aaa438c21d009a197c11b47fb81ae3a2c10e823100924a9c71147e381ae3a2c743821d0d721af472d846f244608c2237c2f107d1035e74386dd043a19741198237004e011402680491c2e3a0c71187e301ae1af423747e395ce3a1a06bce870c8a137c22e86d911b2236c3ef87e310f61fec23a817101ae02a4237d2891cb5032636e8e6104a2032473488711cda0e0423782a71cee396c15e8307054a3a1c42387d710aa0d3436e8ae78e56398241fc7df107d21c60648e6910e20af473682a7843a0e141c38e23054e3a2a438c0c91cd21b74730821d0ad6396c35b82811cda3a141c08385070e39dc7118e8b0092197411c8305060e385c74380a90c761c9c35e82ab108e1f5c46a86d910d7137c9268e828ad739b4237c21d07020e141c38e771c463a2c17882a78092197411c40c98dba398410e92391c4601240ae80c9242208e430f86530cb21974906837d1d0a3a1c745872708de)) (q (ReplayFast.packedGroup 6 0x922123c21f048d15d62ac85748ae315642b844d188ca134223ec46108f911fe230847e8923118c24842bb84420aea15ac22105690ae611082b8856f088415b437f84460dfa1bdc22306f50de61118378a41b088c906538f832a48a2945c7830eb5499611092649d13087c7445277844249da175c2eb25154e36216936ea717079c2ea84f0a71300540be538783164ad62d485fd03564c4495a5307830e4c1a9c2c5bf0f431a943d052bb8ab21dbc95d52c78f0e4b1a9c1c76f0ed24bca9c0c16f26a14dfe3708a80a6fb19bc359537b891616629bcc39f074e43729bbc86f104d05ce0de81c102e63182255c4ab0b3122fe3be87a890f71b643efc7df10f5225645f8894a5bb121c91d84a125ba223a9bad2df093d4dce475879aa6e3064490d52fda5fa06929b7c601030e07a29b6cb3902da33e29b5c1650379221e4778886a67b4cf43d153698c6e4afc3bd87a0a6cb1b949b248839106127a411c87510454d9e20d87baa6cb1b8431b53638bf226129b0c50d19d54b062e192c0a6bf1e043d4535d819a3b129adc7070f854c06245853926014d66273841b0da21ef29abca810f85220e44b8882a6ab048c13981208acf154c2b3456f819a077a23bc56f08ee1bb29a9c5f326a31d8c96b534f8d862a029a6c6810d0a338a9a5c487094531ae2fa8c6aa50f16d494353498e6a1bb2964c5f325914d1e2e187a4a68b1df43d2534388d2127a9a0c9b313624a421dec82926260ef23f0c007116a1f8299fc187035115ce2ac85fb0ae54cf639a87b8a6772a640668cc0a42b180421a9214a673122c98553378b82024c0a98151015e03940238043097e16540dd53358a7e140a403c81d100d229e45f88a6901b21d440652a5a61e202244bc8f9112d06b611092a4834b06b42bd81a4a6671df494887a10eb64b12998c5d70b920772943c559250d4cbe22392f6a65b154c2d081710ec617cc2b45329819a144c09152e58b16165c3d252bb88ee15ba943c76d250d4a662d19298a48344a426d8eeca45f443c13c922e90c70ef443188f9102205ac0d44c7184760ef2637d2bb035120560d385f5019a205492081da98db072420f816b03b931ae06681da879f05c42f9876325910f361e68597079d31a60c392d698cf177c20a4c6381264922475c68f11d5318604480810049317e1b3845a8147028c604c789087e1f121ffc3bb07fe2194437c8f710dd2e4e47c886296370db48d34a818f061e1c31b45738b6e15ca4c2c541113716e4305486787124072221c8e71135028e6308b9310ce26146048c631502110c636820f1636028c63883e10b5e06340e3860118bd209603781aa8887071c30080a318e2169c2f784430c0a209445b4c63831a071c30080a318e208441058c6d1636169c1f08c5f82d606a4408882591f2209490a843518bd26160518c71040e08245408c6d0bfa169c2f787cb18de11043e386ef0e0e317c634851d01de181445b88f9112e13cc2658c6690cf2e4c63080a318e226146048601038e0634433859b25ca31b42de85b1163631ac1f0816d0be606a496b88110eba23e441285f9242a4c7c2188c62a5cb166c2c481c70bde18040518c710f9631bc3e187c50e0e10b46349215104a23e445b86050a1e319a94cc16d0351219e9948b930bde028c63885a7038e18043e58c6f10ce0d9c94c8a81086a485441288f9116e4b92433c0a318e206340e38601265a318c2189215105223bc43392198eee0f6c90c532d8876109c22b532b8b12228298bc5470c1d2616220931718c631844c287c50b2e1e0c0fd8c5f039a10bc1bf836d20cd4c5e22093170f894ca695e8c6ca64f0db40e153258aba179a991d21300494c863c087a4a63f109c3dd531d88d2423298dc6e10f6d4c662d2852f0c094c5e2cb921b8872486a730c5591cc120be43a882ea62b41cc844839d203d4c4e4778866a62322ec987c8ef10294c363bf877b0c6d4c2e3838500a613062c2189306a5d717f40e58605116e23e40c3843325d54bb69768824a60f16a42fe81cb18ca07a2982c04302ee006c072475b8aba1d6a981c33323254c0607e8502a5ff15642b941cf8ab215ba051c1cf0efa028c3d252718d861cd493840a38b36170c2da85bb0b7e028a97ec1dd257720744095247838e061c95d81e898cb48ac0d440a398da31ac6328b1b0bfa17ac2a98b9318ce05b429084690ace491c95a40a18142002405152f58bf21eea962c69b25891eae336864d0f554b3e03784a0a5231df43b2876b25e9073e3be81cf1812228622087c4839f2e4c94892d318c6107c0e781cb0c024b3c3ae88a118da167497dc17125914be60b692c98aa64b2297bc77d0f894b3e9698c630efa4b3c4c287650f8a10fc630837906da2e4c20f9064a5eb1f0c979c6ff0e0618da978c5c303794bbe2ce8553030e05bc0f492cd0ad14bb647c88b6a5d720940f452c38b864b0a0e7c5f3252103de0e780f703f14b5e2d1855325ad4ba63c092e18b7e1a943d448a38d4a1d42450c1c70be6154c10892e1041e2a0458d85a3030e15a445088a311ee23bc4138813103e079c0d392e7821a076a972c605088714a4633419b8886066c90d52cfa59e4a463b68c6a888b111494852e3819a01bc70452e18b7617cc2a9816502da2c6c10781bd037218442cb80690a16319c3d4867d097631942cf84690aca) (q (ReplayFast.packedGroup 6 0x51dc9ecc75d27b151de5d487bb263e112c5d5837908622c6aa39c5f912962524a34c5bb0efa4bdc3e1844b268a1ea43de876b0eca19b4a3148f9976a23e457b947328d151d63e58cfaa8e72ecc5d685eb0a5a4bdc969844117562e9c4748b7ca8e317aca129402a8df11a48fa4ccd982e32fca018ccca8db36d4a01546b886a03ac0f648f991f216fc5da94698f962ee2a03c43303d523e65da85fd0f962bdc5d98bb925ee1df4969842d08821e945d58b7d0eba072c47c46a3a80e1a6634c86a30c6d519e3de86550f8a4d3c3e354658caa1dc2a31c6c30c6d22b6456887d08e15006076940109e5518635587a8a8bf1754273540780d2068ca03545d81da0482a2dc0ed03cd516625791d4a8af29641038b7ca8ab062c0c38a99040e304aa29d453166a16a467b54538b46167459b4e8180da3a02a28c87f1071513e38587090c6d513697f81cf0f6e05d4a25c65708fd51263bb83db0f35511e29584cb01da079c413882b111e110c273871309e551063e187c50dde10b4a2084f4a88b071c0f44491892216629dec0ed27794f2607693c8a77315949dc84e8a88717c491d93b90ac9510644e882f03d550fe40d8db5112e502ea0581e6a6534ca438b84e6a87b196c23d543b81da3d82a1cc195038150de245850081ef03dc0b954358ba6139aa19c1c703b94dfe372937ea863011c23e542f8b2e06f2a16c0470cb6120297cc48725f150ae2e186a70f5103ee07d8024a853018c12754278f2641f29e3c4950cfa126c9e35425a5da1812a11c091037150863be87c2a83f02440e0437586ea1d6a7a4c0cd1e9150762c38595037d506e3508636a83322e4a0bc68f2659425684a903b04b24092a0ac5970381501ea038566a827110c45e540fa81e15a2a08c567281f1a3ca06c8b90c09502e2bf84f0a813143c97c540788ce130aa02c41b03c54ff62e093fca80710c40e5939aa80317540f353ff891615329fec6ab117d4fee02f8292a7f316e42a08610a7ef20740ed53f5a6224bba9e9c0cd27a54fce0c583e125314c261ec9308894b11a42f884a50acd4fc6023847ea7df391414d48ffa61e23fa9f6c0af01c14fae2cb81faa7d31a9c3d144a3890e03b425188fea7174e2c2b444a3910e128a9f3c5b90c194f96250888711fd4f8e4498820a7c31aac350847ea6f34de40d253df888e1f129eec7c50f8610b437781ed09e64f6e221882aa7b305bc96b53d78f7a1eec2f3865527ab1b143765367a6ce07729e9c5f5103a223c0ed85d509c54f4602180dc811f023c23c84bea79f160c44484a2a79b006c0bb52dfa5be15929e5c89709e923fe414889911fd13fe36484ff09a106ae0c583e103554f2624384f0a78f032414d53c5808211f20cec6550f4d06660ce8198a78716ec30553c1830e071c0f353bf916e36d40f353bd83b64eee95c81e689c311a42b384e12773224c45253758be211a49ba8566a76f16c495e53b590b60d2a9d9c65b08fd40462349010a76317e430753af8b7618429d6d20b04720d4a9d5c5d509e14ea633b824ea74f49e490553a58da21ee21fbc3f70bb148fe2fa816d253211a491f53a38fc222b29d0c65108fd4e7e38884eea7174b540d353878bee16c430553798f2215a299cc6cb05714c66026865f25394bee9c187c2a5f3132c27752ef8bde4e6292dc5b50f46073c97f86a124b54bae35587a2a4d7164c3d4525b809611fa923c5fb039d49163b687a2a47f4b542b352238ca211ea740c3dd270d391601e80410ae1018603085988333066401248ff8bfe4e2a0b9c5b702e511de2ac847691f317ac97748f78be64bea47ac601248d23ce2f992f891df154c92248ed8bfa48fa474c5a925d5239e331926a81af0b4406b48e5874a4de2471c5372671237e2fe93188453192c11448d7843e488a119c2210465234e1109222918f085c74047f584421fd2462c25d1c8921d6132925a83d718040f5423d842e08f2120c217048108fe10b823e8553086415442ad84320ab2238c45d08e111ce22e847289e317fc27845698aa615a22b2c5530ac907be30081ee83cf18040f341ed8c0207b227ac5ff09e913be2ff84ee89e717fc279486190ea21823eec8e90fb91fbe47487ee915723d445547d991ea1f6243cc8f510f120ce47a8832918723d446b489391ce224a428c8e710a1202e473880a8fcb23bc3f2484591de211245ac8ef11d9220647b8880911f23dc44745d991f217620acc8f902b121b647c886c90e721cc47248b390e6234a43fc87310fd122645a8488900722d440147f1916a1fc2458c8e311fd186647986188fab23cc3ea48af91e6237a3ffc8f30ffd18664618618915b231c30c48ab918a18622ecc8b10bb1220645985d88b0722b42c1480f915e160a3f2c8ab0b051226440848882b3203c0ac40078fca001a3eec7dd000d385e16786bd0432489470b88d4a73b1994121c21704854e6e0c681e98c0207a29ccc5a90c0b17f43025397856a18ac1599395803639a295dc5fb25754d7e2e1935ea727084498b4847843e211a72dc2211cb50a9610f82a4a4cf0884933525584424952569c65d15a54a0e1119282a72319dc910522d844248b211bc21d046d11ee230847a8903118424052278442489a0b1c55f02c508d610e823484630874118424d843e0932127c21f049d0ace11082b28497087c1254249843e) (ReplayFast.packedGroup 6 0x24b499e8b3b166206049bf8ce30e0e2ccc28792d7a83251ca671c7c70882113421d8b0d0e9a2cb4285947099874bb4a3941818f8a1f0c2208707161a2ca4599818d0a1e132c07893dc82f70604006817a997f14a406688ec95470f8460948fb902e514c3518aa311f630240b685f3197e331c67f818b25ad32fe0b685f3197e338c9c5857f031611043e38cab26a21bbc383875d198615a428e80ef2796227a9c5c5f302da338c9c68569271622a4347806d104622e4051860506c6110408d940508a54e362f9816d19c611043ae93518be61f1c383935129325204302535188a61ce43dc4ce3840e5154552949b26a132fe0b685f30426042c1b39455197e308496b8c12997f4e3465f8763199532fe2f98cbf0c0a071c0b68ce3292a10b42b392cd03d152560e3816d0be6338c21681e9104e20a440e930f03b64fcc26c8cee99c7114c20d842711ea10d42188cac997f071c45b94991b6a338a47dc8170d46514c5518cbf181223ea65fc9b7136a4cf247dd48f102e514c3518aa30f1a05b4109810b06ce5154676938d0f9a1d7447d87a30fee1a9c35280a3292a069c94c807307ba32faa4ac1c70be62044409930f1b6a207434788bb03ce076c2b38605014e00cc26c80d499db25a44b5933c954705b42f98cfd18123324a4a8d0127e6204c987881d0d1e22ec2b3860519da14a426c8aa303b6081c0e38c1ea92b4bdca479495089a307c3ae938ca94b16fc35284bca9470d9c22954478ce2093a9c6c1c702da17cc2b488f3113e106c6da88eba71a114a351c8170d4623ac59a9447293f302466254478bf2082460d818704222a84a23949d99be16b403785f90412306c4d889b3277a519c67d8cd3035651a69159402a88f071c2dc860b19d214d42fa80cd288e33c2a33c4270876519c98f54498016026a475c6a3102e302447552e7830e071c2d1816d0be64e2c2b4889f115236d441192e703cd4eee3ae93a491d708249dd8b0d165606341088a43125a24ac2fc85f3277a2cec2d09469165e19fc996876311d65122a46c469166151a60e385b90c162cc429a80cd288e2cca9ddc70f19eb05b42f9820919ea25a44b58c1303164ef461092d787c24d4267ac5a302da17e42f98211038e061c67a878d26ce4b5c9dd8cbf00de4e2c3ae87910f76106c97e52d7830e071c0b685f307c24b5c9f9536782da17cca4d949d25af4b5c9b38812a77b17e4a3453bb830e071c2dc860b267614d40ed93bb19854d9e3ae881d26cd33d60c385a302da17e42f9946d291a332c67a8ce500de4e2c0d3875d10224c7c6da940319b133d60e385b90c1633bc29a80cd277a33d29ddc0ed277552360c381c70b4605b42f992f7292a10b43ae947583d24b342b4546d8bf20844485890d28d22a92666c75d26891a8e40b86a319ee51d467b85ef166a3024969948f199a33146698c1b28da206a666d2d318da334a351cc090d45001e43f80068d473334a2988170d462cdc3e58b3a8d47527c103948d293652940b685f30f9614cc4df89bd199611043e2947303160f743e385890b261e0c45c88bb2932028c347930f0ad2069c3ae806f0f72339436186a2a91b05b42f9948d198e33fc0c59350a91b1f2c6658aa5031614cca46549f8426042ca2a949f2946529666383e119fd528e3e594a187b2332aa4fc16d0be606a4408930f1b6a22eca4f8c1d198e071c90a8cb6a93f18143e5852719dd527654c93f31549526645d930f117220740b685f30836109c0ee81c92931526e54c83e11549526666c93f31979333640b945318123332a4bc43708a53336a478ccca8af19343dc4ccd8be6084c08594970eba1dac6668b37198e05b4a2a9456999b333458681c725a623dc20f8b2c999b17cc0b694550ad24e2c96b889f0d1e36d445c86050a5a1ccc3be92d325ee333422685bf0f524b1c35580a30492086c130826d213d525e3879495a5ee112c3d187b90c9a1ee43be87fb0f85524e0b88568a9230d84229548f88824bda9e1c34302492ebe355855097271b2c15b4817902e2e4c108820914b22df457b8bb71766061c2d19363175a01bc5d78bb9278623c29f2c7450c154f0e9b18bad00de061c0d588111b6a51ac5d34bafa6c62eb42fc93c30a1614ec5d78bb108d203b424393e4a90f4f6c27a545787b24b5a5c9c817176e30245c953d9a90e1ee25c9cbb517662bdca298ba90316523c5dc83e12922515c5be93d9175611043e38ba70e0e10bc5d8851d28e622dc5c99218a7b317ac9ec549197522bdca298bb3176a523c5dc83e1031617ac4a5894903ca084c1b393d91756500c6da88b728e6142c5d7850f17621c1c3e1937f0e994f664a58949084e10ec3e2937f27b21ee2a47c94b12924cf2a46c1a9262251ca99ed2910efa4bdc3e1844b2679522e1ec81a8a91302cc15b54878e861e8aa42c3d9260d520e29488e8a90314a428e8ce6a8ff1ce4229547d88ca179aa3dc9b5252151e61b18452a8ef03c40f34ce383d210b42294cdd99c61c1c66e4cd18e0e3342a39c5eb0c0923e66da88b711bd205e47c8211041229645be8af71766168c2fc9473177251dc5d6806f0cfe205c478cc091751205e1f087770356204440b8db511e2500c3cd8bab0eba4c7aa3bd473177217e41048b7d042229642dc860b0a1614d45d880ed18122ea41f08baf099617c40c393dd0f06)))) (q (q (ReplayFast.packedGroup 6 0x109ca7f9063181254aaaa4c7c50b124af4604842729fe10acaa49062a20f553c18b8329220d553e8bc8315222d547e2c495252a622a0400c951eaa9b484ca7780dcaa970ca4197911328523e1aaa4c45906c6410caa483db1a1a1f2c685554987b6551414f95479a861f2c6a05545998e1f2c6645543aa5655061f283db16560a7c5a5552b87b60f9459e54579812109ca2b94ff2085515e3d887c70d861f14604842729fe10ac3c3859725ee116439c94572a5249d48e683692a5654d4a4c8d451922089c1eb90cea8af1f1c22c87390f6a1ec43e28589257a302421394ff0856165c97b836128ae07040de828f012e02340b291cd289a05fc0cb953f293254d2a9fcd7d17ce35145678d81188a34746b881c7031a5374a355499853e30aca4c8d0ea8af1e1c3e386c30e1a53fc2c985970b124bdca7d817b28ae549494e953daa7a54fc86d839f1f8554fe1ce839b1ff954f68d88ff1074e433aa2bc6570c9a196407191cd2a7a07fc27e84bd28ae406ca9f82c916762ee466c8cff1996062c1ec8c6eaa7f3c6c1ce8f26aa7b54d475d82c920354736a9e91cd0f2246aaa9ec7970f1e46c2a9dcf1b0f2e3c8aa7dc58929f6073c32b9530aa6754cc76a82bf1e0d54e666a95378f96335aa9accd919965264610553385920b0c85f552baa5607faa98c02100462a02a97cef322620b54856552d8d024dcaa95c0fd0e1954a632c821aaa4f010c0bf5525801e00445405523aa4a3bcc78382bf058a3b54a918f24aa4b549416482c305a242fca91917aaa4b44c416e82d5229e42b4a91c6592a0e4a72432c86510de0feaa90c5f501a20782a14c6772851078e66a80cb159507660ec85cb03c5547e0bb802508c215c2a8ec04b0049546e2fd86e50ede1edaa8cc4f32a2f171c30255158f8e1bfc54088a08b9f173c3f25513808e544605780deaa1f02cc06f550d91a21a22a85c75109fa1d2aa84c0490ae9541e024804d0ae15416314862d0e194e0e12787870cee1f2297dd38325f61d32a81c7bd25f61eeaa80c413082a074c15b53f7904e03342fa93f6a9f7073ca7d92fea9ff0de43ac87c4a9fb079410954fb809605daa7cc5df082d53de42a8350a9eb4a9c12754f3899e0092a78c5b3098953be02180470ae14bee9bf92faa71b01149c654ed815e040a9fad3f5253153ae29b87070e9d53a630f8378a9cf081c21c8456912311a424385eb11215396354874ea97352e43de45958b16165426154b18c561dc20e6c0952961065e0e6819703f551461b68c4490d35144238482d8862063463281cb10d220b40f754e3887207f2a70cd59296a35e2a6fc37b00360adaa6ec59d0bde209c6da881d0d1e22dc0ed856709b218129ddc59d0be614a4066860511da22e42ea888f0d1e139c9dd8568a9b717cc99688a90f16208c63693f318590ea69968171083e0db41d454d98d1201e4a6bc7f111a14e9e1a98647274e2162637c16b0bde31bc63654d589fa1532a69c0b329a300ec06f54cf899613caa66c6e90f7952d663294b52805532e2fc9464a67b062c99e54658f8a1e0c3dd94650f794e7e9cf8c0102de2c2a9cfc16b02e22dd2270c52309964e7c27054c982da168c0e3885ea98f14f430754c5831a121c21a9486a98716842d58b60a6574fac995860ca7d7177c22093eb1141224691d94431122221c3c7849ea98316e42a18610a79f17fc24393cea6e716849b98568a97f071c9b754bd8dd21ee2a5dc5af00de06aa632c18d18c952e632a8771296f18ac37654b5905a21a2a43c0f12773521c0f752198be211a49dc4c658862486242fc18d18ca4e6a1d4c85f075152ce217829f229152c63548545098152be3748312a95352a4a5894af226a0b7c77854b1857e0b541698ef6a95f0b1c1648f0aa95352a48618ed3059a42aaa54d4a91da20b6485854ad857e0b5c1699166a9570b1c1659190a9530b0c1608ed8a94f189c3b8549fa32a3c641669142a71300249c4549d8092526e32e929ca93310c48334c698bd631a2a4ac7631ab152062d39480a9271ba4186548d830e31949b7548b831a062c58c54818b4216bc5b854718be215a2254c4b709521662a36c5eb0ad1515ea2a94530b4e16bc2d58b62a8ab16742d1859f16c5514e5ba85a91b71506632e8770a80b193ca2b53cb8dd203829c6c65906124a729c5c18b24314d9e2348566a6a3002c15b533d830e30e2453c53b0c1d0bee17d81ac90bf229c42f4cf5863611d2550c34d11f74aa442b48178b4e23b2351d23d2865060640b86a303022cd467c88fb293e08445509363293923ee59a945319ee23ec60d8c09040e2a84662818b0bde159498788bb0c0a14a467448fba8a62cd447d949e99db109ca4b48fb830e071c2b288111b6a485465a456582d6522a0c0c6a3102e17cc0c088fb167208245868211148624b44958c09267a2cac59d87630eee16840c686010aa633b441388290d1e22d43f28565090a119ca468b2f0b72150425e867d0d521e6c1ef80a299db0634a358b28999b20740ef48fb8302205c47d8c0926c617e42d18209042233346768c131842305c0c583e1247e3062676c16d0be6071c0c3936725ce1d7498f87631996336421887bb083623d2666c2090f1a16ec676946d199a4b9a47dcc0919e9060640b86a328a623ec59b8b39030230245954ce3904e1a3ca4941819256) (ReplayFast.packedGroup 6 0x269c66389a519924bcc107951b03013196213842b08361f143c187c71812333483a85a71a0e2ea465e89a7134a33240e48c649a0f41d42d38ccd084e106c3e38c0912620cf45dd80cb1a1a17bc3838d071a0614740e48605247a077a498c083084e10ac3e287830f8e3024498895117b2253c5e68a5d25e6082c2a78bbb2a362bec0bd829f17aa0f940b78fde9263169c213841b0f8a1e0c3e38c0912622afc4898ab712224bcc0e4951b079e2aea498c083084e10ac20d87c50f061f1c604820b040e4abc49891e3216641e459e85a723914abe6a18861185a2d2ca8d83e502d6061c9a98d3ea1671f1c2a785a729fe072414f893123c641e4219914922aa0e0c1c383e5216623dca9b8b4ea3c7169c49991c912e124c62d3893112de47261f2818718dd41e661b8b110dfe536ca7d8c32a0eb3334041844f084e10ac20d87c70f8a4bdc6048bdb199627bc6a289f11ac617bc383937f1aae343c2a7833d03762b041038c38999b10ac97b8c090f96332c19f8d0e900f2074a0641bb853e072421980f103d644dc8b7882705ba3332041d53529664abc40380830f8a162495e842708561f1c604854f2392089c1f190752a8e41e41fc90af0376086c32e95372aaa457283cd0df0436437c0dd865d2a6e55548f15075900e30243e387c50f0e10ac2138589257a020c95794b32a6a11648e483e3044e153c38383670e7a1cfc124955b20f20fe483a50799a8234f455b851d20f1556e21590af21fe4564118803f04ca395a8e4c54f19064724639555993ca1f2c4f649d793d21f2c4f1486193ae276497943aba65a05c44548861075555563b194950f96356aaa5d2770d96489c2f355378bf6162410e9507253a187431094faaa6b30243e28589257a201ca599535255e020c213842b0f8e153ca9b87cb1a86472468655378a9e35048e48d0aaa6b0d8c22c54b3a966201c1ed808306da1f142c492bd084e165c3e38c0920ea0edc68c9035086a50a40ff8c40aa2b1f2c5f254fb8bf62a043b794fb0f6d52ce40383db01061f143c38c09296641d41db8249206952ce4038083084e1f142cb87c7181211641ed836d06c641d43e583b71a3640d421a942903fe310a957c8070f8a162495e842708561e1c60492af19aa52cc051845906c654daa59ccbd04a232b412494b2a8af099484f52af900e10ac60487c50b124af43e3808306da331c2d38ba9039226944d3841b0f0635de3e58cc918cb4bcca8d83cf1989201e041842708564bdc604880719b20db46654807a5ee109c60487c70f8a16242cb842b01064af435a933d18ca515c95781ff285203a40fd81c50bde106c68e8459067635dc4e994b319220d8456780cb0a66077c4038122a9670f5c11d90349aef4bdc5048a070f8e30243e2859703fe50a49f587072a2a4dfc1b183670e7a1cfc6bb87b719222b3c28e865d2129515e1b692af9a8a4abc1598d0f23930a7c8228383070e0e1480b9051293a3eb2632cc0925ee109c04187c50b124af435a842b10ca4724632533d97ce0db45ed4c658836219499e907518ca2d4c5ed83850bde23d2632d075070a319299ec86528ae4cf4a4cc431086a347299ecb5317b6351499e9548a8af0ebca288d44a393106c2cb858908b207040de8165007a31946a28d83239251462198d0ea39341d41c190209b070a241184c6586da2f9c2f781c72866206c6da92151a39274e6b1836d1b052196a288c388d6b36041b68d608107109c21587c70106153e36582b4811b072c632843110c9020e604842729fe10ac3e392f70d6a020c04680a319960f5c8d391452a9632ea046cc09084e53fca2b80830119065eaad819705960b247924197a1b20b4476a408da0da410c16582d120360a9c75d408388b21ad4a2b87c50b124af4604842729fe10ac2cb87c725ee0d841b19555038206f404b808d01060a24a9a9559032e05fc2a78a0713de52cc4e941978036065c06e91c92932556e8a790ad05c63bca8e4cd451a3a311421a90668a9f1e0c2fd87b70ede513c2a7851f2392452c16590d4aab328244f894b313a954d64df89bd2a6a065c9578024aaab418caaa94a1a9422ceaaaad5552aaf2d245a994b316bd55561ec8d451a1e0a7c821555396762ee466c8cff1996553e0c595498b5231ba8e6d1cd2a9245ec15f90d8aa930b1416590beaa83006c0bf51cda29e44c416b90ac8d6b1f143c38c092a92092435a51cb99ae52d460f41bb8b2e1624118803f009206ea745c17126e51ad68e6954928ae1f142c492bd1812109ca7f842b0f0e165c3e392f708b207040de8e8b007a08c483186b50e7a494caa0879723951ad635a87970f22472c93991ce8d6b00f411886b524a6550616580a304de095488c52538f2e435a35ac03d04621ad43578093257605fc00d80dd24a60b441658ed4a4a7028c1ef9544a39b5524a2b8c09084e53fc21587c50f0e1e0c3e392f708b2553c0bd8e8b2a8255548d691131fe2554c9299557239a194ca9e55578c9e19748d590cf0e460964165936d1745494e39e9253239a0b2c32e90ceaaa71dc4aa9873d2399555660487c70856109ca7f95412a55554e3b886af23993a2e8a287970f2245348a8864f1d15553eaa492f718121164a2b842729fe10ac3e287870f8e17ec3db876f2a9e55048a287971d164532aa0d5412aa3552c8d3554f9812)) (q (ReplayFast.packedGroup 6 0x33641ec836d167645e4102843118410ebe18b81a90376020c213842b0f8e4bdc60483af040a153c19194ff25ee0f64aab43af862e06a40dd8083089e302421394ff08564bdc1d79179122227061ec8b5f08622c62488c20b01c63c1c431c86308622e440658a7e90c72f9c0658ace875f0c5c0d481bb0106109c20d92f718124cf41d78865038e4e6c413881d10c6083c35a85ef070a50ca431c1bb062e4bdc21381a906470db41ec8b5e862f06a40dd8083089e302421394ff08561f142cb87c725ee0c8c18b917523024cf41db91092852218ca4c886490c7113c7bf91750836082410382050a9e080435a8911038a17bc5af8acf0b5205ac97e80cb022a23b2191ccd906da469c2188c2104120814aa943178376020c604842729fe10ac3e2858f0f8e0c8c4f18317040e08142a789c101c6218a4e0c3f91659218e77a82d505ba42bc5a989c0862f1f143e3842b084e020c4f1858f181253fc19181a903764bdc43283170416218a4f1c9e322aa342c58dc6cb24dd0c5e218831690c74bdc07194991a1506a60dd8083089e302421394ff08561f142c787c703520814105820f01c60f6c4318b1b06460db46378d0b9e560b5416e8d0a98df31bc2a78ef5057e0b1476b8b531e65342e86f8b5323c12c6e6858b1b085e10c46084d0b9756305454d8cd5031a071c2d385ef1a0e3cac21a8cac9a0f043c08e8cd1a84a079a431d4ff1e1245d48c083b7221250a47bf836d10c631bc0f18c1515361f2c0768cd119ad31be43180cb14ee10d45544863970610d45de4861858a0b0ca998b531e4906a60dd83db035206ec0418c09084e53fc21587c50f8e4bdc430831710c527062a7915a86470ee48a286cb24de552c78d87b513810c5e1918317165a0ee46564b2d862e0edc5968cad057e0b141618c6f21ca1b0c3d8893121ce05ec1c98fc498df54dc0bd8b531e66400c0228393253a19748f64b538d861964a92929c965b087c10e89a9057e428a191c323043e088487f83b722890c8e3c1854f228a0edc87f94291ef60c8c6568b2d2a6e24c485786c305ae456a596c17b1fbe0e4c1c7915d283242ba4e0c2dd2359218e431915504422702431c77313c62cb45d58cad0b5e062c18a886290c306ec604842729fe218458d49e3857e0b1416190df23c24e3479549c18b1e1f1c365926f2a9624c479587b503020b748f04861835206ec0418c09084e53fc2158431085e0d241b68860926316242fd8107138121868a283b918222e9c59482090b5e062c6378cb687730afc16282c3219e46b49c68f1a8693153c3e341a98376020c2278c09084e53fc215841b0f8e1f140d483490a9e24421a4cc090f8a106c21584270106113c0dd81a90b1e1f1caa18349226e1e44aa587b3232d0d26217952a83530f6ca7f87c722ea46041db83b9221250a47bf81a90a9e44ca0d4c32f195a2ef459f85af02d606a47f4881302f62074a9b81d9059243020ddc083089e109c215841b0f8a163c3e392f718120d244f181bb041e08242fc82112a9621844988bcd156e2d2c06583e502d63c247f4921327a124c697b886129fe24441f287990f222bec1f28a470b1e16240e488f701962d3caa695431de121865ed8d4516a630e456081c902d6032c0ec881b1b6a51449b741bb93c60d24041844f1812109ca7f842b08361f143c1858f0b121f1c97b886117b635844f78d4513e207242f789311ac631946ae85fb020e552ca278a811aae1b0c687829f037644cc8988c3907060814a9b90aa98cb17bc2ce817103ba207445c86050a4e3542498cd45039227c44f792f30a9e343ca8d829f1aba44cc898859d02e20e1c964486193c60d24041844f1812109ca7f842b0f8e1f144308d071a812186604842713c61f143c187c70b4e1f2c6328931179a350c43087072a3634f469f851d25ad341e20d858f0b122f5c0e48d070bf6552c0838d771a160a7c89983852261041e2fd876f020e073a6bbcd0b053e44cc8988fdb07061f5c8554d07a92a35642d088f698cb278c1a48083089e302421394ff08561f142c785890f8e24c46328bd917761c1c14f8bd30a9e44cc28e879722761cec89e4c658216169c20d81c90bde032c0ef881f103a4b6445c932d0c0a147455e85fb2a9a552ca918ef107f23c3255ecd5b0e0e354a4f1cc09084e10ac20d87c50f061f1c97b8ccb175232f44d389a50392278c66385a71aed278e213842b181232f497b8ccb0692020c22794ff0f8a163c3e3820f0bf22cacaa583e5122345d48c083f922650d26041842b181231944888349198e084454c834319550d266048349067e342c6048211154d2446632808308561f143c187c7181233344888bd71776084419e8a5c92231f1c3e287830856020c6328ccd08364bdc60489111ac6357c107820904222d4461b8abf07ca16bc0b5933f0196204c40e81d892231f1c3e287830856020c6328ccd0b12302437f8abd1222278c68387b526fe1cdc30589e493c717eca8d89c1a9f6007ca8f49119382278c19e821112212af6105820f157a0cf46854d0798ca109c20d92f71812341c6b08d411ab25204a4a81c911ed341e3e3842b084e153c38387c50f06020c6328ccd089e106c97b8c09041217e410887b70eba341c2f990751a8a355c68781bb187141d60b892af039216849644d079a120cf455d4ccd9812) (q (ReplayFast.packedGroup 6 0xdb466a4c6f98de33bc60c8ccf296a3302648ca9b06da2a62637c52921292d4e5a9836d1756333c54d8cd518e6334a5a9cc09199a2ea454c8cc118e633124e9c08328f10fb6041836b0376319c2fc85fb0bbe078c3e2859725ee30241f6845508a60d541b0818119ca31945a989d317522a646608cc518e6331a4e9c36d2a711ad63cb8f28898f4cec5d443ed898e020c1b581bb18ce1f143c392f718122ae435a8c6f06da0fb420f933d17b21a045cb43ed87da1ad404184c725ee1f143c38ab918de0db41b581bb18ce078c3c18c0913a61e5c8e849d393a627c46658723243a47c21f6c6b50106131c97b87c50f0e2ae4637836d06d606ec63381e30f0630241fc83ed1922274c4f88ccb0e4648748b34c918106320e3cb915298df31bc1fc83ed22c931be8f783f322d91ad6041836b0376319c2fc85fb03c61ad46418c6f1407020c6488ac519ad1ad6041836b0376319c2fc85fb03c64bdc60486b5267a33645628a0299074bdc3e2878701060dac0dd8c670bf217ec2f487731812330c1ed83e31905330e55c8cc323ad339610281fa9987330c3b1838b26e5330e6bc87cb1af5131e04184c708a53196648836d1a9e2f6455f8d5f18e6356a5a9c6b510ca4cf40e38a0306da107c6328d5c940735c45678c731af927be2ce8cc2898f020c1b581bb18ce1f1c3e287870b2e153c1ad835505de0d7491692210f72004c005801f017213ac3ae84c725ee1f143c3808315723024124836b0376319c2fc85fb13de0db46488a0307b631bc3e58f9723be447419a8d18940754fc99e81711af927be1b58c670bf217ec3e392f7157a280c4f78c2f14ea30d45c08c731865280e55b8bcd1a7e34ec6398d4093df072c4f78a02957b17e42fd8d4f17b22afc6af8c731579280e6ae86b5267a16744eb49ef83961f2ca708bd70b42275e20f88f68757033409341bb86d6020c3e387bd0756270417781bb0a9d0eae1b5808308261f143e387bd0d86162497b9465020e54c42c783ab062e24c400f84650bce0754102845487570dac04184130f8a1ef42c492f703c6302459686e913ae21441d549d781064bdca3287c50b121f1c3de86c3020e54c4a9281770ae230240f1836b08262cb4374821d003a005c50187870b26037c23f830b06aa49d404c870d098a14d41d5c3ab075f275c4f743ab81061ef460481e3165a1ba497b836d140e0ebc1d54b2d934a0db44d44a038106280c562c35b08a5280e3e287c701061ef4361858925ee51940838a871383020c22941e386d6020c3e2858f0b121f1c97b82bd0376078ca3287bd020e1b0c5a995251382280c543c7390dd9280e15e8e4f295127063e380830f7a1b0c11082b9003e0c5a1d7c7cb075d214610792bc875f27fc50083168757280c502831683c7020c0f1845285cf214406880cb1589078e15e8b2d01c627041d785f90bf60b9c1b581bb01061f143c185930b1230241d5836319221f2c6a08be307b6078c79443ab857a1f1c97b83690e0e1ce439e873f0f721d743b8865b097a2a1c1d58ce5019e35d46b485191e790eae5ef8d3b19160eac6b54a8794be2adc5648a8707570f6c11383aa99cb033c2948f3c99232f946bf8d7b159a35bc639c17127752cb64e083af0bf217ec173836b057a06ec04187c50f0e4bdc604845306c20d9c1248ab9165a31bc6a18be5191e35ec1ed82270ec60eaa637c6810f963232596d12723de0edcaa34ab9a80a1aba4e0c3af0bf617a4173836b057a06ec04187c50ee62704229836106ce108c1c6838b07022f845cc952d17c927061d785fb06d60af40dd87c50f064bdc07189c1071a0e241c08f3728323b5a4f1ceb7058e3aca4e0c42310a3297c0678bde875f020c229836b057a06ec04187c71812153c1d780e3083a0db44288ef7122229740678bd0922303440658ab890a30fe414f8f391776034468243af8f8e0af41b581bb0a9e0b9c04187c50f0e1e0c3b992f718120d841b3824906da17e42fd85e9083a214414f83af2aaa45ac3d787710cba459c430c2e3216121466398d091a1a0f8c340876326e605c45dd43af853e457c77b9101025a0cd47be42e786d60af40dd808325ee30241d789ef1a8a27c420e8317267a17a42fd85f9039235746b08d5102e216740689521103e208422992d910a20cec2b48d0f07220a7c17343af86d60af40dd80830f8a1e1c97b8c0906da281c5048be708460c5c2fd85f91afa1ad46b8817101a24eec567845306c232441248d1d044e08ec8528eed06470114118431781061f142c487c725ee51943de8107269d06ee04187c7082a104c0e98b92835308ec217829f2205020e97b842b084e06ec0d4886110c60c5c1d7808306460db41058acf067a3472431c36d19b1218618b81a9037610ac97b886310c20f6459d486190c60ebc18b81a90376020c2278c09084e53fc21587c50f8e4bdc48889c1040e153c4f180e310c1278e0718ef305aa0b748568b53229d24462c7891113c64524059933892230afc16290d316a6471a431c3af062e06a40dd8083089e302421394ff08561f142c787c725ee0814105820f01c6244443089e310c6153c77949e39e3e452416e954b0f6a471a488ccd9177230845528cff07ae07240c684310bde028c78f81191a0e399c2d2809719c90ebe18b81a90376020c2278c09084e53fc21592f7075e) (ReplayFast.packedGroup 6 0x30244c5898f11224bdc4ce822303761e5c8d34891885e261a341c3ef043e088c12c8d3c87df08841118413043e44648dc91c5229a0fbc19489c48063020c018845287c7148444841fb83f609ac12f82771c7507ee0fd827104b239220fdd4571c7d065e71180de81cf039c8b290ef057e463a073c0e705820b4c85b40e7a18e0b1c89e40d78e0e152c3a84031992206ec04187c50f0e1e0c3b985890f8e4bdc6048f210c3a18e4a028107032e039c06b81fb243a0d541ad87bd0f721c342f485f90eba196c32e84eb062200c434183e3165a33346858171157a2f1c64d8c8507b64dca5e3c0cd15221f2c54a4abd9e4648347564683a232449c853920d07423f5a1f1c5f90bd20f8c341823b15791a0e5598bc91a62349c6398d3487c71a0c1f18da9178e34a411d8d50978f2f1c11d8d6118e62b025e3cab518e634da1f1c3e304760f7c3e58e8b1a5d0f8e3e58d5907c63a2a341ce170d06280e3e58bd68d0708ec20ac7cb178d00c604187b90eba1ef42fc85e90bbe1f143c185930b2e16243e392f7181200c420a837b241a00540068d771b461a0c3408a0304b2355c6d481711c2f2f6c11d8bca9b53357411d8d329407385c74e8a0315da05c43918fd8940703346d48da50a66280a74ecbdb14da2fb45e584c3097a026427e8ce51d3a2e426d1c4eb01061ef42ef87c50b26165c2c487c725ee302455e8da314d62f24603823b0d0a2fac26184bd013213f46728b8f1d3b10d40758f729b470f5c74e8ee904763d1c6d181711fa13d1e0668aeb02e23f6426f8fd49dd32acc0668d269d3b385c12c823b1d3605c46984e179d9e3a741d08eec9aef2cb46668d0b02e2355c391900d072a400a6abc7231f95342e5d287cb1741333665187cb193d2cb65498ba3194a328464c8529140705c40f1403181061ef42fc85dd03761f1c3e28593181253fc916800b003602e40bf85030aa2124c5018b2d0cca00c486c90d11daa3f0c0eb8723174500c6018920b107222cc3448ccd07421c8c8dd4ccd8e463fea596d0a1222a0e847e74a03940634f48504a0384b2098c86741fb83f63c840cb87c50b12041c0418d7708a9131e051934d24b2340218bd01b2066096483541fb9e42065c07381fb062e020c20987c50b12041ca0281bb0f8e4bdc60494cb08aa06041028a032a762a6c26394b507b63044aa8914494072ee46778cff154a31cc67d431783f6020c3e2878318120c5ca7c837883f73c843e280830c3a41d206bc7c50106501431c861d03761e0c3e38c090e1e274c39c835d06ce028c3de87b90cb6197459694f929fe035c0fd8ed51a3a2a6a06bd147237646cc78e9115236a0ca406b41fb872a07ec12c91aa83f7445c87e8d0b1dd1039e0fd835d01cd07ee0cb87c50b123c840838083280a18e430e8c9103761e1c2c987c7181233343de87b90bba17e432d865d1e8e0d541ad82ed0e1a53e4a7f8d5703f613f42a884c30076399c00d80a502fe385c50183a11fe9280e60480830f7a53e4a7f81bb14060e847fc4a039812020c3de94f929fe06ec50183a11fb9280e60494ff01061ef42fc81bb07de280c39183a11ff5385e85690d91ed6434c86b832f0e46385a0fdc083037630243de94f929fe355c2ef85dd0f8a164c2cb92f70a0602bc7338009008603fc0fd820520f2433c7e19253273d41e61d083951fe1333630e86eb0caa038c3dd812d02861774281870c832f3c8430e80830f8a1e1c2c987c7057a065c9bf86550f76177483c8ccd01c541e604181970caa1eec30e865920f253e40dd8c0929fe437e86f9103228e0b7c7795103858e0b2478e50dfa15a43441668ed49db73b6c87682c91e793b6e16682c71db542ce8b18efd05be42d284ac15d06fd41e604182bd0f8a41d63c187c718122cb20cbc2bd0c3a06ec04187c50f061f1c60487bd0f72177432e8f47032e2cb6a6f8b2c832f53e4a7f81969e8f1f143c385930f8e038c1b38ccd999a1c32790c0830f8a1e0c3e392f715021b0c786c7bd0f7217ec3b848619e1a218477b82cb1db1218616888609e1b3d0487882c922cd3be677c82cd05be42e277ccf01058e3b7a733c36901be0c426bbc35b041606026abd1b3228e46e486891bb222a0ca4391825918fd34f613791129a3b434c1f790ac9a0f471c1f7914e992306ec04187c50b2616243e38c091a0e1bfc38486c30d9632443de94f9270623742fc80090026017ca48836b01ca114c2a6828504fa13140cb851f236e3c848e1914b1a170fbc54d4d078f8a2a043e28589020e1f1c60494290f0e2704124938306c20a0c0048015010611543e285970b124bdc18b94cb02fe177c0df82010425333e07183692951333609681430a05330e005801b02f132463c3824898df096412f90c298cf1cd493a4c65aa8e351254dca9b175603346674b5396a631948b782cd1e8d319616782e51df12d4e8f8915f05a23ce2596d5010a9d281e0ea85e693ff005c00c8a8087db1964a928234875f196411a4031806a00e40188ea886d70d5422941e38b3a503a0ddc36b01061f143c192f71812078c0dd85fb0bf2319c1f686230ee21ee459686e908a60d6c63283af06da281c3e589fe87db020c1b581bb18ce17e42fd81e30f8a1e1c3c187c725ee30241f6870f13a609244e0835d06ce1ce439e873f01461ee43b8865d16a64fac6488c6f198e))))) (q (q (q (ReplayFast.packedGroup 6 0x24fc2308011004624c4517817d0b46258420f81c923be23cc225875d07a2162c3d251df82de107c0e48ff31ffe0e1c8da51d18c6e0c5c9698a38a3930bbc37651c5a38a471e9698a00a38b08144bf8961038e170c230855b08c6107c4988a2f02e217cc0ee881b1b6a500c4f291c38f0245260ca8598a25f16fca304a078b864d124e7ca070c6e0c5c51c92d3139e112497b49cf804639a422a89cf087e27924e7ca010022008c00f801906da44bc8a489b7083a451c14f89cea25f0eb400c8355132e09344e783d70476444a882d29d06aa08da503c63708b60c5c51c8a07139d43de19f913e940f11840088023003e0064498842b084e28bc4b09149136e05fc500829f067e05c47ed4317803e1f2c0188441087625fc15d89cf062e43dc89743178f9600c44e780191812093c220897f0e1e1e3423284632a0a44bc07480eb0a06248429c8a1d0d5a28445038361062d281e018843b139e110423084650ab6008c00f910508d228bc2fd8a06a25f1f2c018843b140211044bf870f181220b4aac50f788ca118c07480f10a12289a267c0f9099e140a741d199225e09741298e8321c243da270c4870bea16b4234816d0ace4dd444f889709c1175e2fb857087fb15b424043fb87fa175c1fd51c18d2e506a8dac5a311e546ce2de92bc953f46cc65980eb153d46ce07880ed152d46a605c8b92a32f002400980e0a303011c8bcc657090545be004800b021145b6338827d0ca608d48aac009049544de15982b5001644da17dc0b305f5453611182210831326e02b8c9a90eb085c43a514b8c4a0ada8a4c221057218b401243af808a0eba89bc61d0469446605982b2a22f194c883c0450469440e3388248a1fb072c9b743e38b560f8a870c653051a00fc11a5067850e419a86bc8af119143563f88836a1a718943764d078586341a850c4bb013941e61ee94c8a0eb19c412650678ce2017c12650018d7a0aa27fcc67704913fde02f824a9feb017c1234fd980be3f5e338824a9fab043c1a94fc980a601e2606c1450e9d0fde07780eb18190fd61fa83f69ed7092c00c86369e8f015474e4f238cee092a790c05504853c7e38e8f0d8cc61a22756c05706723a7633482409d1704e414d4e498c26185c23a4e3b82720a42711c0b92459385e0e385ef03b536a645b8da38b3a51ca6cfc6891b2322cc4214d85951a35de2878a8a99cb02b418c8ce50695358633b82a49aaf170c3d44d3d872e0e6c87a40d3806611c494280d29a6f00b49054d1d8d8e0bbc72d4d078152341a685d29708fe010414d4d078d820c6c1a78ce591f60aa2666c0570cca326e18f834f25620902648c6130c2e1b62639c079178f21fc3f94ac5890e14542784abd8de2146c27949d39436286401249c18b2e1f0c3e286770792093a4cec75706f507de4ce900121c20e3c8d441f183ee07c422c49b9807604a4a8849899312362428a8d9e935b0e6c1c290be933b26747fb839b21a926761c183851f9126664cc839b070a43624ccd0e5071e46b24c7c527131d265628885171b0d263e28d852d1b09262628785211b2124c62da85fb0eda073a341c51328b91a062b4924318d512d62cf9218833b19340ce44578aee15fc30292ed03d1104e78590c305c646421f7c2b5057602cc189436b8082194425a847e83771b1c32c82f50dd9020e179804501c900c697b87c50f06020c1f780310c4206ec7864317946e28e44f28997139e1a041ef823b223906ee1f780310c5a188404184570dda0dac97b87c70f8a1e1c633831707de00c4310862d08ae1bb42cb85df082633943d785f908c2119400f80190376020c3c185930b123024386845306b603fc2818551098611540d9868288270c5c2fd83ef00620044316801f0c42020c3e3841312621bb407281810e72274c15b8235295124c618b85fb07de00c4011801102f21ebc0dd80830f8a1e0c60484530d07008c177830129f20dfca9e44138106115218bc68307de00c423287c50b1e179c3168023003e188400c81bb01061e1c3c187c725ee30241bd89c10e721bb41aa82ef06020934633841303aa08148339033062e410c19489888d07020c97b946507de00c43e2862d1261115e041947f0f8d0fbe0dd80830f8e088c311800f043a088431783ef0d0626e44c590df12161ef4376873908ae2682485c5fb09051a0e110821d001e0074041890b131e020c3e2878725ee0d541ae8ab90d05242e0418ac488af088410f8223220e452487e831d22610fbe110821d043e188c0dd80830f8a1e1c2c9858925ee242c4d689b906b60c2c22b82110272050425f86ad052a0fbc0fd899d132a1f2c4cc49b9935a020c55e949113724bdc4de81bb01061f143c38ab901461a041f74abd8442020c111821d0376437c4e2c00f003a03924d6c0832945242e04187c50f0e1f1c97b890b135a2ae439e8452935b242c11080830446104c317821d0c4606ec3e389c51316437c4d48abd238246cc78f89ad09be4d246834abd810608841118413135230244d2842f1341242e341890b138b088410e800f003a020c1aa898f81be0c2a485c221043a003c00e82230376020c97b80e121be242c4de89ad12920334a9d498b801e007406e489181ba437a341c08303760fbc11082230826087410f88910d0642b486890d321420ca468e89c49123088404182230826) (ReplayFast.packedGroup 6 0x195e179928088f7195c23d557d891614e496f47f9907e1fe29a1c523268555ee2dc9564aaf31b3426855778a2648eaabad1f509be3cf29e4c52509964f22ab9c58f0f8555c630d870c9cc316c4730556f8b72122c29a84beaadb201409252cf8a4a4b3aab5d25d024555a6383853b1d0e182aab3c7890f85559629a860aaac7193435647e18fc22102ab0c51101e207bc9ed9490aabf0114a7d555da3ba0e84873555b815e555aaacc19507a9555e02d80feaaab2c940388a4eaaa70d5422d5551896212bc949829a88fb1b1c15d404188fa11ec94b80410ca20a6aaa1c7370f8554fe9638ab8aa77012411b5539812a0a62a9ac04901f543de14f86d321ed54c605780feaa5b0574734462f8c4618bc376552b848e092403292a688ff12c4722847eaa4b02fc15d54b78c3e52da2e3c6c7057113a610e82210615139627285c709d1548e8bf838b22e94e8625793a0aa3f197c3eb551b8cb208da246c35d08b5021e246808709855406a80907caa1b197417f9106aa033eec0d18e36a8b7061ca2d43c587063fea1e1c3c50786166207dc659253903e607c80faa9ff0d9c22c54fb8cba08daa75cdb50aad238e38388e288bf117ca8648e391c653ac266869d26ad53ce21d87c6a7f74fec14d54e1886643f2a6fc35d08a5536e21f8452a7f74fec04d40d781ae1d2aa65c0eb067a048aa61c42d006152ce21d8452a7ff130c9ff84c0899f122c26754b18a0a14242458550a9571874a5854a58a422b62a51c29f080111de2d98476a9332d74a5a8b50a92b0f941ed8b50a9231bc4a67547f8012002c07f52a5899603b40f393db09e1049e9528126a86b1724a1a53818be24e02a3ac0b3004951ce864941b227d51be231855b0b3151ae2ac85fb2425519693a864d21a5517678c85631d41515e30e86250d65514e2c28591037950be2c4942ea8a339a41e95353a31646542b18feaa167024c9a990b2a5bf131425f86510905253e4ae895f0049127e4a8894f004901fe96f849e80fb01f4000807ea867148c33f84a492e30654a0f496f92de25c401253678be24d9a7b5c21f1ed5333612f8ccc95370b9c54d408d86da02322b7c5f50add15960c58564894b167c25253758b3e4dd23cdc5af0f35472636391c89313263c4c449958a3626520f1c5eb03c534f61cf8d3ca8370afca555419a902514a2abc18d28d5023e2d9808e835716bc0d544898bde50ca0acc55702b1117e22f848887fb196c1fe4c678cda319a4e0c0651381020e05980829b0700fc6c148d78b5e530a114c0b90565085610a822885df0bbc46b541185de234aa07c16f0b5217ac2b4889f1b6a4dbaa06c59d0bd650422ebc5b10bad21462de8850a657082499552bb8b664aea9ded3bd25954fae2838505091e53ca27fc78325e61f1a277c515090e13ba05dc5e7017613fa3cdc77707c21e6a0fcc1d103f14f0e03793c2a73f156c23185c30efa16629c1d1d91e52137c8e949c3886210cc4e153538c52188435988c50d5d4d3e04886b0a69b16c42fb81cea693118423186290c4216e42a184bd097e0254357533f8efa355a99ed53d200a0e0c7e6533b851208d299cc7450c1d333e2e28598918b15148e141fb83f6333c46290a704d23942859c46108c617042614edb9db642ca985c3630d4e0a6297ec42b06b6116a96bc36308b54ac6112886105c23be2207c40f0bcd4abe92c915b05ae44ca92cc2bf05964612929c82303c148f61f7830ca42f170423084630d52485a4e7c5f3139d48662ad846322931e248a451e1a3163e7418c9160a3bf142c4e98a0da3be143c2908a0ca3bf285c28a8a0aa387118423180930b8212fa882c53f1ccd41a6286946e9eb73c2479982c51de9399e23284632615333e0fd8e63218e095c88749d388c2118ca5248f38516445a42fc1cb13dd07de4798637062e217c0fb49cd8b86156c23191c283ef1c3c00884650ab6008c00f8c0900620dec21d844103aa0aec2f385e90bf605fc4e68953128a25944ac894d0efa5084293950511d2249c2e181b91aae1e943d987af08b6441414781f70d6214e473349cd8bf600646048031049e10ec3878ccf146a5084a8285fb0022008c00f8019199e27844fe89d3139a0db42939069208640cc27e832b1eb5333e0b88fb1199e0e1c7d94ccf8bd23ef40f187af0e523eea42fc6370046007c00c885f041608146678983124a30244b2803113e20dec21d844b1412275407f841f06da03ac7c44ccf840a082c387877d0b86355c3d2875d0ab61df423185990306007c01192d303aa11840088465003224c497b842d08961134a1085e7057603fca8285e90f5e140c06f8551061e1aac94e8ccf12d6252c4d9859d139d217e42f91d1888200c27e8d2ef247a31b242fc02310be4b4c734801f00464b4c008817708c200644988c0925ee112c22682bb049e3f4449b893d124e24a449a893302e2071ca6e94029fa347147e883d913c227648ef89509fa33fc47ef8fff1fa20fcc4ec51c582de05ac4af4fd19fe23fa47e88fdf06da0c544e3485f9306250c6048965006216a44f8816b038e10b41ec885e93df27bc0f449cf82e2071ca3a48f38c6e273c18b8a390046471449f91d1140239a447989e506da0f648f091e388c224c28f0c93f0022008c517817d02de3fc2479c637139e008c8e88e6914020c5c51c91c50f02)) (q (ReplayFast.packedGroup 6 0xd8407148199032231aaaac67105492b5656a8fb521120e7c8394ad595aa3ecc1cc8fbc95ab0e5c1d2907e951f5554547807300da2b52aaad55516c1586e26b8611892e11c22dec5bd0c2146fe15e86eca1eb3d4c810832f202d436e0a180e29ffb0e3c1c9902c9f87004c005809c9df33f0c77c91bf07460e247fe4fc39f86436c87a839321a1436e1c583a521b53f0e7e18fc7071a3f328dfcef91fe60e448074ef9874e0e841c791be90c3218477c82e5059e3b4201ad61b006a00e4803561b9f8e00dc87550d5805e435403c484d81ea200c42656198482001415453578e0e4d5a99bc3670416582499b489b8a86226a412c5ad1049585e7d98e8520c556ce44b8db5038e56ca05dc0bb0f855856b089613a7fe154232dc65b27e158462df85bb0aa113362668508a4a7127456c48a9a4a622a20adc15b03a9583e18b8a36ac1b10ac3dc560b843a087c148495192a625442188944a1ab435410a53e38e1a1f0a0f0c4e727c60782668c1c70b4e17bc66848078b4e17bc4038488ac13082c97e560785360a4c02f824e978f18fc24d807d178e11c2b02c03f2c07194c11b560190de0feaaffd42301221f5c1484e058abe15640bf4e019c021e4470255fd8eae0de2afdc1cb031a10c40f755f98c76199424e87250d11325631f887508e221e441e4823a65a05c4454882303b1104e2098c94995b32b465d51b1abf2436c8df8395236157e6afc90f507064772afcc3810712439a42fc18d10bd57de1b683d7222557d61eb823b06da444a34dc77f0ef618dc95f869aabe71c1ca10448f8a02141424780feabe3004c125440585e21012af7c0a701a957b602b831f0481027e02f827f013d57ae86090e304be428a7e2cfc50726439a209d5eb08260b4c16a8f40882757ac78a82df082557ae17082e305ae3c2a64ad5eb192a3b4c1728412992b0b6c64a55eba1923b7c16c90f09e6b3a4c1938f3489234a9c24848f582d623d2a05c8971b6a502aaf4c5fb0f6d579e0ad8176a78714c49e155e58a5250942ab45d18ba207baac2c51d2ba213d40f6c8b703d94ca6265851301da17d406681c703ce5614413882b111e202c9944405880a0aca063c45d107a210443c87d90fe211c406380789cdb0034005840705e239b415c55e3805218ec26f95e1893611c2aefc40b245957761bb8379002a189c12755db9ffe40141d18fc4abb317ec3b6931e93af07244eb55d78b5e32c498b8a970bf24af49b185b1195e229c65a8469196617c403792dda5ba03345d34883997232c48d992bd0bf24edca6088d70b12183c65a8caf0f86142c29e867f08d21bbc65992f9090e220aadac547275d54963be942a8d9b1b3415b551982da5232a48c20b12e132b68e88c11292232b4a5a8c09195552468e88c11174e524465a85fb13462684a335491981232ac0c687630b4200c421689cea8db05b447a5401885a07aa0f6c1ed03d615ecada4577912e36d4a0044f590565464221857709e9005e00b801d01fd4d9e2889490862f188418b47858b3a51b21bac78506e923762cf936691b71b34a9243c18782102c46d88dd05751a062f98680aa9b1564aa6544d8bf6513291fc5a3247d4b7628692dc862f18a418b44e18a221382ae9c5a50a5e03b4ae955d58b6a1db4990526b8b0e49aa6d4c51d2ba236a2ac2c0ed2b0a13ca2eac7c5085a03b428e85cb0af615dc9ee85d52771574e2439516aba3147434e55cf81e2172aae6c16f03c53b66187951b0615325616e8ed8951f2a3c0378c94ab97194c3eb43d588060f527c1ce9702323e0aae4cd5501e23432a75d4eb1b45571e28d80f10de254640f653ab8032007c23180ff0a051a6e34d87a28d3b225c6da80ed03da07ac2bf93aa8b2b025c2ca44cf8a72133a349c69d0d25571602286568b2b17042ca81be8d271a4c31b547d8ab651f2ae1c6210c621dc2ae0c6a9097956fe43c88caa80303b4a0055bd887e2cf2a00d4010afe13d2addc0eb2785501e0e59406ab7317b44745517905636d422188b72a2e13c2a72c36329c953aea7588b68b971f0c3e286ef085a54640f585cb0baa1814a0984f2ab6f14742f68605116e36d444b95b2a64b4c9431b55b58b961812ad9c4cb281703b4a0555b1912e22dc9cc5519905636d422188b72a31501e0759406ab5f050409f8750ab5b1ef43dd86e50ee131a60b78c68a7030f949c04c8587ce0f8464253238b22064c991552188465482ad5c435038e4e6aad4c5fb25fe1eec0b2841b091150562c49414ab4f05b42b455a5801e00840bb55a38842560aad0d2ff0aea16cc94b44ff89fe1f12acfc2cb208d5676024817eab374b1caccd563243e1edaacbc46916e10ff602583fcab2b0b8c82f559385320a4434f929cab2321cc42153b38ae24ecc97f48e1809208c20bac8c311c1013e2e08175009d4c5e2fc9316ab1f071c0b5948cab1b09747a3558b809253ea250c4870a1a1282638c18d086a31c21dec18d086a485411d83bcab0b227441781e68a2f145c24380f12b09562628780f1299d561e21f94fea44f1b1c913558588661bc49dc53778da23d6c16882dd226510069bb8400ab0717d406881deaad755ac0f555818a6a3552a77c06301fd11e6a7780de809f11e472294ef2a0e013aab4d5690e0e14ec2ee85010b261f0a97cc50d25f155fe2a28750a87f03b4265943f03bd) (q (ReplayFast.packedGroup 6 0x17bc2d492ef11722afc066888f103a132447681d90da2106c3de8bd90b962d446af92ef117216a42f781db0d1e569c2fd8d5a8993172c5a8816b17b1121601d809b03bf004c06f41db97b2172c5a88abf0eba474461b8187038e58640ef806f1a9212146af85ef25de22dc45c8db5103a079c086964703b6356c0b285b30bf64bfa242cabf0b962d440ef806f1a9201a4b0c91d1186e1d746a78bd9038e172c5a880cd0756356c0b685a311de591c233881b2ade56cc6aa43ab97b203342fa81c70b962d440c3934d1cc2119c0b293d318d6209c410957703ce224c6aa80e909c6132491941dfac322f648e88c37038e172c5a881870eba2afc9678d5b1a9e17d406681df269a3984233816527a631ac413888510262084abb81e7034e224c6aa80e90b5a138c2428d49099248c20efcabf17b2353c06685f52c32474461b81c70b962d446af821325de22dc45c88c11b6a2074406936f03be0eac216841b06761142967cbd9038e172c5a8818702da168c0d38813103a4b3ab0ccbd923a230dc0e385cb16a2061c3ae8abf2c7658646ad816d0b46069c40888131b6a20740f381112c8d586655f850b2c324e1c6af563b97b2071c2e58b51030e046c08a81e7104e2074b238d5b2c3258ec6af56478be605b40ed44c58d561312b22c5bf2689590eb0c8d5ea77703340ec841b2775590603485b3097d58fe10492bc9577074455d563d84124edab1dce6102ca4b3e6358d4e890b172c5a88485091635242d692ceaaef20844498bd91a9e17d40669576ac731e446b156378bf6179aa71c1d129c507e60c8820303f116f610685bca863124c23485251d8a50c48465635807e06e22e5d1d10b95575e2ed8598a87f071c0668513287d5726ad9881a8b97172c4288d5e8b9730dcaeb85ca91d7501c29494248b971f0c4758bd9038e27a44f692d12c6a358c2d383cf1ab616dc0839637289e3554ae488810b9558de2fd87690eb63a1497f56359a1a4b446a1843311d62f640e38a0728c21d74b1a8d5b0b3a23dab1ac6ef17b2071c4f489ed0ece513c6aa95c903d6220427a48eb97b2107c4755633a57e4d12b18c2dd1cf5575e61b9631157e2f642f781c7155e575c6a18827083e20740ef80cd1a9d58c6b1881650efa358c2c98bd9038e00c4557842d0f82350c20f8489100e206c2858db503d603a428395c8ac63082ca1756198a52353aaebcaaf2bad57860b7948cabb316fc3d455d79a86501c68648818a1e353a26ac35b083613544138881186e081c22d44d58ac620748e88c37030e385c26a88eb955e350a440c1c711d5135640e8489038e17ac2a985fd1a9e135426c888107e227ba262c5bf098956d631f95e0a8bf19a4360832d2c31231e122928d24be185c46353afa2ca449c1958fa0a64709046c88686a5bb14846d148ed819a517c4764d03961a2df46818cbb1839340e5be8d03276d46ce93b86c724c20ae2681c1810bf62c340188c09155e112c60987bb182a1da420f836d07b20de48d24cbb82d617bc2d48031197630846818c1518da207c98785651812304a681c1a1086e5764609817b03020f647d94cbb87ca05ac0d08d031f6632ec0bd4d0387ca06840c08cbb8bf625ac4b4946718123054aa78c12996f1db42da9344816302c406f4cb38aba39a2658cc4306da30da657c87f0fe601da069c49b01a501860c980609107220c80c498585a242aa441d04105923ae21dbc3f906520edc68146c9831e4c8a268c6c909ee1342252ccb711061294594460b8bf2182a252c20f0949220e65b81a1094a08441048181152e30445d393870bee061c4418985094a2e9c1048c11038e061c1088a970b5a01bc40a8cb0930b05ac5d34883995e261429a8cb919664ca465844a5894a32c48d98b29276e4fe465a8caf0b4617c42348883197656d49d78a970a7601bc96e8cb2910712948d995d71651129665891b3165232e49658cbb11062a5c29585f9276e4f9c65a8caf0cfe01bc252816d174d58be222854f0f85180697c85a50bda180238dd62f0e3647f438891feac5f480490287252411506eb1794ad283644d2b17d0c321e20b14858562d8b46061c0e3817111ea52341cc89ceac5717ec3dd5629a5724b6a903c797240d576e13682612149557633686c303ed2396aed88e52ab9589e1d190ceab7f0e348d85549aa920e1c1ce90d0aa9343741c891a4a9bf0a2c94752078f22481aa51c15d241a10dc7344d1d9a3a1ee2a43c4870a3203b49dc54619aae193c50352db8be64b6a9b8c20326e14f3e2e1946098e300ac31e849b0ac611cc576d5bf0d152ba617e8d8295930c8437d4abb8412538a407c4870b5e4f3c40787970f16209248ec91d155f10ec0184a7b87ae31c2533c487290d293e0bf81be923f10aca6f491d981224748e88a7a923b2aec564891d296a2abc576491d95762b2448f891d149e0f640c594a314f6299caa494b515d24ef457654a39576293c5648a6703160f64aa4932b15d1504e0e4842129452bae9bf87390f851806a0986048ba3180444c889d0fca20bc2e84ae58aba1662557caaf18122aea557d48f14f64cfc503864f25a62b2448f891d0efa1f0c948876510a21bbca278aeb155e2ba4572851b01e213d4afd4085832602149245625883a0232b11c4290f79588632687a2915b1174456561f869a216441f8eacac3b) (ReplayFast.packedGroup 6 0x13543c6806903120af47d681b903461bcc3d8889b20a11bce9499049209e204c32294df045e094413e88a483af1a0415e95351002411c0348fad0372075a26ac7dd00d2062415e86f30fca27a482389eb20a252747d681b91002075e0eb81a309a927ae3f29045057a062437987e513da41343c986f493d34a4c82489ed209a196403487d70f623eb40dc904520a2158c0d1879316e91f9615e81890de627b432c87dd252601a416687e513d2424c84787d71f6e06e483b81a30f2627aa3f2c2bd031227b43d886f50fca420a4f4c2bd0de61f74a9a89e8947b364434549e993d23ef47d987910de927b63a1828b28c927ae5b680cf14a527a603485f7037241fc4f3c1a311bb237406780d11479237652680cb1601226e2b1891d019e2d9a409c0690372413c7d69051208a41240d184df0ac62d9a379c1890fba204c15e94df113618e432f86f30ebf0af4a6f802900921d7c118825104fa229416890972122220481e866500aa1a2c46588d110f21fc423880cf00f12296827904d209240bcaf1849b0cca2bb2379c0690de5226e15e94df00d21f5c94e804d0de71bcc16888899f5a414440ac39f20891bce0dc86f3213654048488fbb0ac62dd2409c2bd293a2b4c40982d120fa3eec1c2906c90273eb4822838520851f760c482bd0fba1db437a881329be2054168904d0f2e411240ad0970f2e41f2409c7b1057a537c40987e58f2e200237ac6f50196033c5fb47dd8fba1f9440a86f49103425c24d9090902b0af42da85fb10291f9615e80cf0fc92056ad0951f039d1f962fd95a10fae197c95d81cf1262362c2db806f16d91f763ee875f857a1d7c3f24813a09a0b348414801a08a0b3483947e58fae194c32c86f28ebf0af416890510fae194c3af47dd8bf656823c2c79320891bce84d9427212d1a06340904f059a4212340c2e505a2411a333c66720fe1e5c84c46678f221e3c83d4189857a14f42a985fd0d021afc32c86670fae013401f86f305863eb48248e2902321ec48288563031224723afd0450f26413237acae301a229b2379c5530bfa1a0429e86f30f623b32379c5530bfa1afc15e853d0cb21f5c74c839f1d7906263da81888d7f1afc75b82bf1d651afe16a82c3202d1a0634082d90586411a340cebf05823ada333c2bd01f614f22fec5530a7a410475c82cd20ae1ed475c82c920320b3482b87b1057a19643eb8faf01f641840c4804d20b217de2b1891d0196033c5f84553857a038a29ec2bd09e2038c25044f189e20b74168904089e3413c161905e89ab28f40678b0089433ae476482c51d6d11b6048922883fb16e429a9237286d06260269508830b10aca66415186c202440a440fd8b864cca055c16d0acd023e2e58b5117b205ac0478bd90156357c2fc821103b6226c95e93b70c1e358c6a4859b1ab6142c29e8d4f0be6355446e84690996121c44f88a526ea225c44488930d0a13c4250923b191203a403480c306c20522055c0ab1ab6054440d8db501fa350c2e58b5123a21a020a8c5cb16a22f642f781510156356c07ec5fb13da27a4a3340ab8b962d442d48bd90bde02ac409930f103a1a3c45d856725de03f461b8e1709b2353a07ec0ab10261a3c3c2875d011e081c07e8d43263e109c21c94e703a207f468e94f881fb2f642f785cb16a216a405588130d1e159c3c2881d011e07240ee842109a902ae2e58b5117b217bc04780ab103e03f40c18187186e081c90d815198da350a07ec5cb16a22f6405588bb25de03f44408d5481fb02ac45d80fd1a924b746a740fd8b962d445ec85a9034e01a405588bb25de142c0478185186e03f498085dd0bc2179410381fd02a24bf422493d6830b122c2e58b5117b222ec977850b103e20a404781c703d2079c244842d01d2106c229850306b617742f085e527ad02ae2e58b510b522f642f7808f25b21e142b38467015635540c29299034e01a42fb8d49091614e425f85bf2c7106162e58b51030e474461b40ab8bfa352496c878517b217bc2e58b510b52159c35f88b9103a22dc44b86670c92353c287846d0de64fd42bf81850312502427880ab0aa51bce3ae87912c8a358a35fcbd90b962d4444092ee8ccf132c6a745fda5b217de46e8d4e8157029c05596468aa71bbc2a98bd9011e042c2e58b5113d6279c3ee88010bee17f49d1875f2842358a2fec5ef0bfa1afc37985d9038e03ca2fbc5a90bfa1bd433380f3030e1f9226ac4d51991076e1089250811f023c55f81db2c85138e2f995a683b717e4047850b03b62afc2e58b5117b24e1c3078d5b04124b9c61b408f97b2023c6a181c909c6076c2e58b51157e353c2648d5b0bee206c6da963d0d0330dca708d0c8bef2f642fa85cb18da2d42264c16d0b461a02047cbd9157e172c5a88e61186e071c0c38d4f011e35242d6806f09922052047ce61186e2afc6a78bd90b962d440ed92e71ab6138c2fb85b1011e0eacab28d5487570334ad988050d05023e7308c371e5e13242e58b51157e01b464480691a9e2f640ed92e71ab6138c1d580cd038e31ac40d95b31aaa14d4956956f0916023c06f856d1d553cbe55f8bd91a9e03342fa85cb16a2076c9738d5b038e061c27180e903ce209c415881d111e202c635812102ca068c2eb84672a2648ecac08f2e9cc3138c476c2092436162cb1f44e39a9e172c5a88bd91abe)))) (q (q (ReplayFast.packedGroup 6 0x40c410e8045015e018ca4d905520c20e7c1c3929b1f5e414c310815d0049117e12886450a7a0b441628225057a173422f90191d7213cc022816729364154830879318e21a2c68e8fae88bf173422f853d05a20af42fe815984fa3ad40ac8f548bfb08942e6845f04a2191429e82d10d7a3acc7a99015025a018c44094ed0bfa11c443e88d10f2e1a2a2fec4eb1ea6191426b86d3204a1a2427e88c9205622bc37b45cd84a2134c29e82d1044a0af492f85cd11a21fc42fe858300a601e4085877504fa038c759477581c63ad22fec2510a7a0b141129019206217f413f810b1f9238aa2e6c2510c8a1c8c34445838aaa389c13e8e248aab0a0c144901489a7191441e89eb1085117e12884d30fca14f416882c5044a0af40b3845f09e70af480c8eb91eb200fc61b44d384a2191429e82d10d7a0b1410c8225057a0a84195832d0652048c0b387230d12232c43c847109ae117c2fe8eb9027a416a22fc2891d663d4c01d813b27d9059e15e8e251c56382470d8159808a2d42091c64508ba01543ba88c91196234412286190faa21e43f88f210aaa586cada847300f601e40c583730ef21b4c26985a302ce048c402880b112e056427985cd08be160a3bac0550c8a117434586892bf21b4cada88ad10ee21fc3ba82450faa1fcc790807b00f2062c1b983e102460eec98988088c7314f416282cf044a1b4415e89e90d02415c022863904a20a24145827d1c5e420c81b87e506562d447ae47e58cca126c0178645192a21d43698d9e8c731b44112863913d11c9e15e82308a7b411411290170da20af429e87e520a208c4024839f1f5918e615e83230d0114f611290170da21f949d28251102a412432286390926089480b86d1057a14f43f294df15d209f4828904d1c5240bc3c98665114a1a2c6388eb711963eb40228d0c8a7b089480b88152092191431c849304a21b4415e84f120821284022949b20a24a6c329904d0e4e1e4c34688cb10f200dc7d68c891c52025429e4037806e2b9a40ac225202e1f7615e93188f0b1fac03d4639844a405c4f686d1044a405c3ee878511120944145904d0c7609f481786651c52126c2339045057a1f9482888150f26012431c868b1d6e34764658d0d90f23222444c225202e0af44708225202e0af411788889077015433282650485205640a8fac8f0b089480b86d1057a13c4250804504620af411290170da213c425080452082526c82886430fba38a4128883b0fae194c32f904d2092126c3938c8910fa23443c2868c991300bc24d84730ac205fc00d92889077089480b87dd1c523eb441d89eda52e412241dc02b04a20af411290170da213c42508045107621fc3f99045034627b424d904d17b3194c94d483b80560af411290170da213c42508045293641443218ae7093620ec82647dd844a405c36882bd007e4384826863b0fba13c482084a10e4e526c8288bd904a209fc81790450cca1e4c34388c9048a57b47ab8c3782524fb25ecc2bd15db00fc1184801827a14f23eec225202e0af46c1422585ae0b2c82082e31d6e0894714856d8276154a112c2cb05c63adc16b90410c8e1b4411282bd005a15b4400888104da436c82584970fba038a44dc1430aa51f7e3ef86d48fbb042c09681431eae412c0298c732c3515b616582e31d6e01a43688aed1f5a0ff43ee889a87fb011c2b683fd02fe05ec0c7924896a302bc9344aed844a0e6c44049ed80f601f4029810b27da3d5a32dc4930cb5200640090229103407416590448fcb0af4117949d0cba526c94d8251004e013401f89ed09e21f94a6f827d15da413c7dd90911102425ca80903d043202a422e866500aa01ec3f582450faa3c840ab83ad254641b2576c2d11f5a41248269045205e126caf181a300aa2afe43f87f300f527b612882bd1d3212847648ec31c12537c13e86451d8e3ad475e849b0cca01540d1807b0fda1fcc4f5c879116611c436986888d031a0475f8eb7059e3b224f4d01720520b3c80f489ba0a20b2c84d4801a1220b2c824475f8ebe0b84acf475fa09e0b1c84241d78cca4c8a0b0c1d702c20b2426a82e3209e1ec43ee905083af075c0c482bd0ebe360c3f2ce3705a238a23afc1d703120af432c83f90bee0a2c3af82bd031219641fc81d71c520b343d88e2e8ebf38b471a87970ebd17de15e821a87f300fc99d416183120af426a90171bba0b4481485f7204e1d0c32686ed0f6a1094213844902c20b9c81083f9203517de33e82d1100240a20ebc18903ae13543f282d1059240a42fb902710031ec4400902c8bef0af403487430c9a1bb480e87b10d8640b481587910bee1bd4972889b204a1c7c08d89e795c20344535489ba5961d0cb088551038212bc498817a8bef407403485f71f511f960eb901705c6413c26a87b10fc9204e26c811b15a120063c7875e8fcb41440eb90170fbb0e74822475f8f461bd226ac4d5202e0b7c82344d5859a0b2480f41d7857a1354340953503ae0b3426a80691f6a20042fbc1b913cd13560eb84d50fba4a4c0c482bd0c7217dc3d894df0f4517de168878d252600a403482bd212217dca6f822f2a02425c440825104fa18fc81e866500aa1bce34594d700f517de1688fbb252642442fb909a8c730af431c41d78fba4a4c0c482bd03ae18e6a4e87d70c7219643af41d7a08a075c3ee92932092) (q (ReplayFast.packedGroup 6 0x1eec2258c09195a123c2c185b7289a4bfc4568e85251616cc61089690d26199a2d9c1c72b52206c6da939b03d603ac54c4583806210b48e88c091a06071c2c1936f27362caa2c1d1d11a0617bc38788271b6a207445b95a90b12166c2d987c326b6160c30245fd8aaa173667d8c0923a22abc6628c1b296a334a2aac48f0efa508437785cd256e4d1c9a28b350b7e337c2fe8cf926b633a42c1855519e117f63be85cd256e4d142df8cdf268e2cd4296948f155e306c65a8cd3176617bc47445cda8424bdc21685fd0ed61d943b68cf9136626c4a278cb519e23024a478aaf198a306c669818d03965584674448fa3a22abc2e68cff1812123a4dac7c3235e1e0c1bc45cd955e335460e81cb136e26d43be92f7284210b459b876b0eca1294a278cf301e233ac2e68cfd0aff5584288857f28812ed601795b4966f4bdc216877d183a4adc9a38cf7166e30246638bb519bb0f64a644cdb86c254e2657c20b283d32561a180cd2ad5304696992f70882304460f8c1518261a9c96280a30eae27b2644c0190046067ca374c37a23a09ac8844bd9849e0a625a8d5db1c9927b61d6823b07ae0db44f6911295cf079c45b857b8af6181255fc20b2b0d2a1e02182aa947b442c7c0832b226927b67fc94208aab17b42aa45838b0633742908ce693d7071c2d19518937f16a42b248e78eda58aa456c545266d2296aa28cca8f0f09247fc87870f85226e0ff85971141222600f802303aa51f2440c41f079d213666594c9184120562948e80901354a411787b890030844a6347e58be651b23efc5f5287d1de64de89bf0c851dd65da87cb176d1d1e0b58d030e4b071ca4646438bf6540a1ffc57907fd18e60b7816b176517f63b693408b9b26dca3d45838b0614549b0458399c2143c66d456d8bda18122aad5b125f114f621287b6891f331c60e94b519a90ff6249847b20d10896029849b00f2535c34640f38656015c92f80f3100621020fac6c3150d048e0fa80b7091e0412003c2250a7a0b440918eb3000e408c02382c520321b444f482bd08922d4487a90db204a1ca41fe890b0f66038c328866706ce1e8c69c43fd808e377490987b701ba04ec1b383fd17923ea40dc816b168d134e32893f088bf02b419984ed109a0ab20b3c66504c6015c19593228247001c29e82d1058a059c3ee90591d86048c44d908c82470af4162905905a23b0c479908f008a526c84986430e4a2d441538ae91ebe09f47189039093a048a0b3c0070a7a0b3c36882bd0d02420432f929a8247199413286891b22497a003c167024614f416882c5044a0af422f90191d66220481380071f52068c2699015050a3a247a984f3204a1d1c0a1836889e7014c0178645092e586c08a8cae89a73ea40d182d11d660b1480c802f0c8a0154130889b204a125c55f961a800f089422f853d05a23acc162901902ce0af40218b511ea6014c003802f260a06840bf85b709a621fc3f985fb2a9a042c0a18077092e4092269c02f0c8a1dd2003c02f0c8a117410c801b02aa037409681431ea640940568053000e586a22fc16700d2048c31c853d05a20b1415e845f20ba3b1c022949b09a61f5c30f82a704fa13cc83d906b070e4262279c15d241a54b40bb8403282a5562269c2bd008a526c84c907b073e3ee222fc53d05a21b4415e845f29be128222fc2bd17b1059e091853d05a20b1415e816708be38ac70488f31c69117e15e90e120ba15b47634167844a389411282bd0a7a0b1480c82d108be3aca0acc5b7039d048e112853d05a20564091849b092a0b1415e901902ce3aca0acc123092a126c31c853d05a20b1436882bd02b22ba4704816781c604ec0a18e3282b33ae4715880120b5048e31c853d05a20b141128159024640641538eb88247056431c853d02460b4415e8167054e08c4574821b0012382430d824b1d6a0f1e13287e482cf0b44153816708923b020b3c32906620cbc75a8ecb1ac23a32091c1590c7214f41688225057a3acc0919015078e059c22490f482cf19f4269824b0cee059a269c4670012004c02f80e10286409426084d71a3d059e0b3902b09a6135c2fe44d38c8a11c435e8877115e239a1e3c12d01c5048e29e82d10d7a0b1410c82250cca0f1c2798e2504ca134c3f2925f05420cb4194812289e70f1c112853d05a23acc09d901d05a23acc01d8665057a098c269925f27da3d4a1e3c2250a7a0b4475982bd02cf00bc27941598a7a0b4411282bd02b2009c01783c702ce3acc279ce2508bf04ec0714167878e160c33282510c8a0b4416282bd0512526c71681671c72497c3c98a3c878f094432282d1058a0af480c8e2b293609fc2799061206241543c98665147a497a0acc53d05a20b1411282bd08be19940ac90191d7240c4022827f29364154830839f070e4a6c7d790530c3e057490683c702fe05dc2db81c082b3117c332853d05a2089415e855502b209f481a8eb5008a526c81f839f070e4a6c7d590330c3e0574906817f02ee16dca1c4159844a14f416286bd05a2117c0ac86650b06014c05682510c8a086415e8eb3110217343bad61b0bfb436c81245cd88ba21dc43f87d50fe6055403d81a10346370c7d441598cc6199432285cd0b0605647598f53202a40ac096806329da13f4812872509ae1f7cb0d41598cca0af40ac45cd8cca0af480c8eb91eb2) (ReplayFast.packedGroup 6 0x28c34987032c0e526c004803f17b11a4e478808f19f2532459c453581564af42c487c30bf24bd43de845b0caa07d2263c8fd125a02ac2fc88510c1e4cac5578889006210b43ba93b70b62041c681844b089a4bd43de88d3121a131c32186930e8e24aa263c0ab0b6214d426393ef27f52436a83949a8a6b02ac30184a50a6a1fec0828a9f1f323dfc18d8f7a91fb24b43ba80ab121a1e5c47e492d815617e4428860f00624cac5578775258e24b4225860903024bd43de85590e82487c25793d70ae2579c005815a925b4b1c2fc92bd27ce16243e1873b2b3124364288c09294123f605585f910a2183c0188c092656243429d88fd089618240c0844d0f7a156408393d70ff61bb43e186250b2654dc2669607016e555c051878703f523f605585f910a2183c486853b0eea4cac60488fd006210b430184a5276e4af42c487c309fa229420d8f6301d6296452187e5123924363ba80ab2656214460488fd020a2a7c7b18031181202ac557844b25ea3e84afe83811f19183e05593870302183a47ecc2115462c32478cc1f184219fc60b48a58bf252e497a4867982e2cbc3f28cde8b3f07cc08244918dba124203fc59f08d21434243807e8ef3071c0758c948eeb02ac965885107ba0602244c3d706da57dc867825322e907a60e38489257207a23b7c59d13ad199e0518019136626bc48689ab20ea14a42348e828c7312ec2a8461187a616ce1438fd88b0706541e98437082115563ab920c8a7b06547fb81c083db03b4ae995d103d9123e3bf86910f510f762fd855912621db494387a3256e1184328804b2b4a1dfc3bd95e70a7a18da1e8c3d92a9d0776831886720e5070e73483d0834f49749e140fd90da070a055c48f03ba17ac60491d1155e00c421680fd0156106c0d3855528da0f74595455599762c321eec1c72c524e6a0d3caf70aaa2eac5be9485175102ae0ee856101fa06040558aaf23a2302424785eb0b3a116c62f836301461e1c0d3858307ba2c3460c881514e1160e0ee856101fa060422d80ab13462684656929127b10f7611d858314860f7481a45838476579481a83dd1661069e65e8cab18262cac6609483153103f60558aaf23a230240ee848f01fa32b40d38ccb197a304c5d481cb0bd616742c1841b079d160e2be8cc111d62a620d3c48f03ba069c055457d8416317a0d3c0fd155e47440d38c21182a2df41d4c76307b60ea20d3c0fd006210b40d381c72736209c347932d02e2537467741a797722abca5a8baa81fb1c3c018842d155e4744604877d140e355c3ae85832bfa03f40d3896912d630420d3c59d031a273a07ec9a5134e03f2055caaf1812123c0ee859d01561f2c308857d199632f450381a7175115f624781dd0156184431c87cb006210b4557818d0cce16cc3be9421140e51843778ba71756252c4a487650396513c5d8851b01e2299c0f793b9175a20a42be93cf262629ec05145b3891e077405587cb0c2218e42d98667831a00c4216859d038e27bc293866719dd02160498c63010a06e40c7951c8ccf00c42168649940e1d744e746398f962abc8e8859d1842305450381a716f9184655791d1181207742b081810c22304c60a8b0d06da05bc1ec96168c2307742b08181091e02ac018842d181217ac31c86112c5a2caa308cc09006210b432487cb0bd616740c685fd2b8e149c29685330cce24b44958b3b16662cbc30894208ccf5324a3683dd0836028c22d8361153919260e385eb19562ca40c694c928da27bc1ee841b0a66028c22d8361152d18e64788ba703ba02ac018842d155e123c2f5859d031a16cc5d5894b12922bdca1088e92b8e14b45d88bad0c231c2c38485bf2c6502ae24781dd0156340455791d11812199a055caaf19ae16743c687cd11fa49b40558a07176e069e3ae89d68157474460f8aaf19ae072c604808f031a32e42f58b3911d253845db8829261e209c347881d167217ac2ce856126da591cad380ab034e537432480330c2117360b881e28b07252c4a492908aab158431c43bf87b2418a0eec5550b06173424785fb0ede30248e88aaf006232b4afe842d077e16cc2f787751996308466c8d01083e23d443181c71676500c413881d03ba1de4105844b089a2a941a191768ef305942db906303720e6c722929d20351dd63e586678cce33221dfcc09155e57f4656848f077e2ee40188aaf23a2302404686928ee717b4af246938bf622244a48642811b106c2248b7d17522eac1b683db105a023418c9174877f302455795fd23a21da43b785fb11120efc3b986930c851dce4d48969296a2692349c031089611243d8841b0bf6474455788890bde3024afe87690ede4bcc97d87c30e96142c2c485970d2632f460988e9100e4dac59546938f86165c2c48031089611242d38aaf23a230242fe8c151a060db40e083db20ce26d48ba8321222517f62f781c7284a48521dfc5fb23a22abc4448031085a30244de8ccb18421de49798863038e063490a844908961f0c837882920a61dcc1909313077d160e2aa85fd0bf61eec20d848f181247445578031195a10b42c188a50b6617bc3338c21038e23d490a8b3b104e16dc40e95a88ccf1f2c8e545b38eea2ee22c1c5fb23a22abc4448c09195a57a42c18b7d175225245d58bb926fe20b49ad80f11761160e2fd931b23a22abc4448031085a))) (q (ReplayFast.packedGroup 6 0x3f3a2f5c02301ba00440bb8693181247142f5802307d618c47348011003e006424f886187b20db47f846938efa16d43e288a1087e32222f5c56513d217ac6368fd1103e146c98789bf23be30240474667946226cc50741a9a3a22404490862d0c6218d43148621120a06a43be85a925c2243c48c94e101e2121c28a95168b972694a9e838707223f122c1c8b70ad907b67c78f9907623dda06ec9b701b906a60fb892283071ba43a540dd830607b41f581a901b912260fb896283530044316801f28420aeca82952506ba037c76c40dda67e07b41f580230c6206a41d6837f030627a423080110c5a007c314862100320ae406e893128424a7412795052a4a1a9439e873b091252a43334451811a4ac443041ed803e008c1f581d503da281a101c44b006107b6232855b0f66179a0e1d1b10386589caa441c3a3620e64aa441a98b8627a42ad84630352452431686310c6a18a43109525040506a60c183eb0c62008c0d48451038618a400c898d049a07b2228c01f003208140c8810303fd07b648989e913ca15940088023003e0064080896f138603b428e8f931ee65744130825b2ad906a60d4818313d215940088023003e0064216845113ca244c28e939f0b2e0644970896f03da276a228c5c3002218a400c81950f024ba4990809d0496160c0df41a993d20fac31686310c6a18a431081a9040707dc2e541a98c62008c3148019032a1e041259450830727a41f58565144a17ac51381a9040611440c189cd011d060e216820b0022008c00f86290032231429e89db093e169428a8693030606444b789b1a84a5112349c20b08c2004497889310d25114610594ff0c62008c04781c3832a1e040e142038b8652444d885ca8353289c512820b0b8628a40d48caf0406508c1b089b1030626040b2845112c610c420d81e8835311641d68629003209341f5862d003e0d9c1ad899b057627440d489ba9453289c1058a1706ce26c40088621046e116c20d836d085a0fac0118631075a0dfca47939f030628a4515894713da2532515c1e920360e6c8314a2987d6008c31883ad06fe259c4f6896c937b11844de4a2793d2289410583eb0c62008c3148019146e0d9c22c89b10a7a0dfc4f2824d0913265c0088621046e122229ec5c30f024b0c29e8583264126c62e1942b0b2e32ba2f5c5eb12c217cc4d84a2593d2269a2f5c5ef0bd626aa50bc77d0c5a18a49f149f9839607244a249e990a216ec23689a913d258fc4be49e98aca11b44f489f9002226a4011817907d6007c96582090422251406f890502da144c0668eab0c0e22224fcc5bb2c7e24a24f4c46d0b7658fc4bb49df8dde5082236c5f903ca0fac4444203840611b24dec93112f926de0c8939e936b17e4444456d8a1e15b24d9c54513a526c62308931145d26ae23080110046007c00c8931129d26a62308011004605dc2eb497980de38522b2caaf0ac9256e99588888acb27e44ad8565145652d48e88978934b54f499e8385071e439a2b2c56512b730244ef4939a3c600443494811851a58122b2c9a9144e159442889388acb478c51289a9144e256c2dd85a30aca2044b1f8db5134a25e24d4c0230c620eb41bd91e3144a004496989f906da26a449c817d02de0f647f849a9a5a627e48f18a25291e4e7c4bc8183039610c44f791df1452149c50b475f8ebe27a24d3c6310c6a1884316862903ed26969698c0913f2500c4ef49a38a16470c50649a18bf615c24b4c1c727ee51124a4c6bb0c8e1b5c93d8d36925b3b5c77a82cb1e6524ae2ef87bc91ff17bc7e848fd85fa08ba478d1830f22467a477c14101c522963cb91869117195431b40378c7a126c01b488588a6116c098886783e6555a431c72d023a0d4a426c0490469209620f932702e24cc23cacbbf178211a45e2478b9e123b5c15f8ef48b5b03440678a5a80e307242d68469019a05b4477406d80da2c740378c7480db01b40388b408eeb1a9c3a54747a9f61e8a349c02302fd1a16a7482368c1f390c12e90a48b57266480145798522511c14d446d832211b22a1c365098f1a9c3a844a384aa460a1d5c5130755069e03785ab030e128c3cb81a6894b17e49c941a582da17cc2d584a526961e5c3c781a525aa569a252c88511161a3c3c5937887771db449887a3095e496a0f7c1c72b9231aa0d3c0ed0a32121c0c388ff104902ae0c380eb034e07ba046c7750156180c2fc8aaf265621446048031094a10b4307892d011a150c108939310024edc95e85890f86153c45284490a6a0eec26385790e621cac84b4579a92a3402263d05f20ba1e5c3918d0087770eec26387310e46461229ac6c32ae21fea263c693176d0eee8ac84c72305023649680ab0bf221443078603094a00c46048aaf11fa02341dd8181257a16243e1854f22b2131c8c184490e7e4bd43de86550ff5131e18a8319223a50a47cb43bb811a23f4496803118122abc05585f9276e16c422592f523ae57f448691ab0712438a046c8fd006210b40558603094a3024428932b155e1dd40468bb916762a946108ccb291621342ab8cfb1052131c98988630af20eea046c8fd125a02ac2fc88510c1e180c252803126561dd43ca878f098e060495e93e70b121f0c29a844902f602343db9187200a550c398936d176d02360188449083610b46048aaf2bfa023443386850cfe) (q (ReplayFast.packedGroup 6 0x27c412783cf01d2538a1e7c461158a2af450a8a3b0a8a073481d823b133d0ef60c381c728ed08064a18a210aca03740e88a390a1e259497788b71b6a081c4c18187038e079c07889d483a3259451081d11476080428683ce84030ef42a38201079f4d8c50a43bd8a8e4e1a100c94308c200440118a3502f205b480841d1928628843879349142a13844d48a3481bb074400c801f01ba040403888ed141103762b28071141224940e8820101ba250c4b28abb1306061c0e381e71056110c1de8925102a28849e48a14877b28ec9948a20840303a40768abb130507460e88565124a03bc4ea41d1803e0064081807114120ef44c181d1079e10e410085970f910f3e51c896501ba250c2b289250a3a4bbc45b88970dde533c51043bd924a03744a18a390aca1474076818712ca071c9df92ee81bb01c4504856501ba21444c1892512ca28e40d286ef29e506962f781c70a3a03b427a857715cd03760388a090322074400f8019088e040c100407181ba01c40d28a3b0c5a18c431a86290c420ef40fb41a580e203742b283e3034a250c1f581ff040a288451c85e9079d06964288a39034a0fc460489f087e3214451c81cb07d610c40c689ef146a17ec10243e380e203748e88982879f143c47489d4878708449db41a58a3a145449288c5142901c62b28071034a169c301862d0c6218d4314862103ee258c8e88c091302274404785fd0a1e287a0d2c1a5077b0fac0ffc5f912b50696038862d2c1d01c60d2807103fe24fc1f5896123a200c4604897f085a279444483e10bf627ac51741ff834a0fac2b285a703fe0f0c8e88031181210b444485fb077a43f44148db5261e22dc2b689dd27e6286a1ded1d10b4e25dc1de93110ad90f0e0e485a7126e15b445b8db523a23024494892f242a24ca1dec0110046007c00c91d1181225f49f9896e840b474444441ff83fe17b44ac41ff8aca06940ff8903124e14749cc88b71b6a17ac1f141ff8022008c00f801903fe1ddc10241ff929a249c23081ff12aa07344a391d1124e0f9c0088023003e00644fc8945077a0816604849e83ff14548e8894511d225320d2c565034a08140ff88c512aa169c0088023003e006455f849f0eee47440088023003e006424f83eb128a25441e180f112990f0e0c684870bfe57ec2e888290b9e2b120ffc205034a159455f81ff041623141f5863100460dfc1e1836d07b6418a1e1c1c90b4e0044011801f003225bc4ed8515083e0f3c40389e102ca16dc4804205834a01c410281ff12fe52d44f24205957e06920ffc3670416110422c41a580e207fc0d28a1c83ff06942b283c303fe530c28e85a712b217bc30288b70d3a25da0ffc20503fd0f0e0d2891a83ff007c00c8860834b01c42b2801f003206942e0921703fe07940e581010786169cadb856d116e48644a743c38396004400f80df099625844908997019a144c076940b100a4d5474941ff8ae201c40ff91d112fd07fe0ff81a50b82004400f80df0aca132c2ff86310ab6008c23185a70bda15b445b88b9103a0f0c1f1d1d112890f0e1f581c9019a15bc6e383f50bb23aec1f8837f07863b020ffc5650a26004400f80df099601c41f5862d040a27e44a2897f0bde03342d3856d11722074447856f09ce106c21086d112d60d7415d830e834b01c42b2801f0032152c0ff820513f204042368945120a25d44bf80cd07c606944be446d8022007c06f84cb08c211b428980ed28163a5c7d388b709ba03344aa88df12c111b626589211232169c2b688b71b6a225ca0184ef12261bbcab341ff80e2152c2b28461003e006423681ff03ca040440b89211232143c98e41ff88da1584038854b0ae207fc4a28975019a50c20ffc01f00320644081844103fd21862208103113515c68e8890488db01c42a5856508da15c42b2801f003207940808817120624842f785a70a1e181445b8861129f36d4a018912902f144ca1d45718aca01c42a581a508db004400f80df145e257c48e850f26b90696038856508c216dc2fd857102ca4744482851313f225144bf80cd102d01c642884a508da01c4995892880e32054008801f01be11b42b281a5129e08244a2890512ea01c44d4897c929f004400c809b08c2008c00f93b702f226344aa894f120611a40378e30931b263448e92e3141d2636230816d1f6e3a6423480cd123106964ac89771416246c104806f0a324edc0d28a1a92e345a48a082d3217525b68b1913b05a642d23afc75f0119259e077896c8de31bc47b2490f8b8225c4859490188c2268240ac4610022118c00c85b90352150440a48618ab6118c2db9148902b026425f45d58bae52749a645178396145a0d4c46108c616e42a095c081bb1df40d480dd13d2159497b9421085a1bbc2ea893f1812523c4f2897f1912062c0e585bf290e28422ead4210dde1df40d4810b01ba15940088629003221842f68c09291e54141278c890b3616fc04d930b0baa24cc49795e5125117562f680110046007c00c85d512de20544b348618aca14743be8c09291e32242cd89770d27573c4e545eb8396516a0d4c56513d203740d483eb002218c40118e6902ee1a4c6048901238a17ac43089e49203008c1f586311cd200440bb8693181218b431a801f0c52188400c8933127a249c1b6817103ee25041b382bb049e24bc7f38fdd062a) (ReplayFast.packedGroup 6 0x24de32082590cca1a2249ac64d0e821ac2499c3212b19156e336855a925f176c2c293e4924324846f8455b8aba156c32694629253014c0898078924f126c64b4921872a0e6c1ce83831be6375c6fd8def124a37342ae89212a5924960218e04924310a43d8808d05c637e20cbc1f3032d06ce2ac855f007a06ca258c4b12789246e08c8ddf089a37b20d9c1b302f124666ed81a31b81245e6ec81a31b7d244e2c285e6921f19a47568905ab221bea480c49709b22a2c3548ad091e70b047a048ed857a0b143eb8e9e91cb23944768ef1059e3c2a476c2e505a244d2472cf15227e0b348c848c5a6ee3d6c161915a91834ddc8c2489b91360b5416e82c32171226e4478edf057e3c02447c2c505ae3b42444c2d505ba37a2441d2972b16073a434c52f0a663622430c019003e03fa201c7c90806172a40bd2ed280d205640a852b0a4e2b5a40acad10a66361a409c5930f8214023bcc52b0ef1203624b88128f9323943e48d3d1f8e0e7480741c3838655248d84807802a006c07f41c3ab7e070a3e4c8e51a7a0e541cc8fcc8f1708541e791f88e7f1b041968f4725560aa21f8c28307e11bc67a190f305c6482236ed45d1e1d1b363c586cd21820b0c85746cd85aa0b2489946bf8d7e220a34ec69d233a1c8c8d0469d8e261c648cd4683a89e5082300d1d100e21804341853f08ca118c349c01f003203fc38385088d07151c300c6010ccf17e41024601934e2742239c49b08e517c639f94d48bd717ccb1645d9805e2f1a1fac03907e90816557820480ff17c403f4151841605422e8c7892c5d173e322961a8b931df4a3045b981da56121dbc2c5076d160e09795128aef04a4aad44e38b46138a04fc03f013d15c62fc88a689c31194270456d85fe23ca2b2c2f9244d0ebe18483ae817f02fcabc4561817e1b322a3ce6700e11466882807089df0a943128e5a89cf16dca264041aaa20102270d3ab00e113762fc94cc894b01240bb44a382ca07a224fc24f00ca1b72243c5ef136111b60c681e8888f104c189808c87ff068c03d43f58c9621a410a43f180be3c8a1f1c047230253c4a2543cf8c8e482a1dbc319015a400219dc2271c82438c13290a2862f0b5c16e8eb28403439416e8ed683ff07fc100922f04ea09cc728420183fe392c8848277223907fe0ff820104ba097c737420183fe3974132918283ff096c13182611cc507e60ff81f92bd6096c13190c683ff07fc61b826704de443a0ffd0a3213e09d485341f984a6096425141ed9f823a6c7e582dd011907967528eb1070e3a8a0d4c6471a6d069e0d382d705c63b9c78b83391d21069e0d3911123420ce47c241a785aa3bbc1908f4c834b06940d481a7011906a684f90cb06723da20d3c2dd1d9e0c8477041a5a19242a418f8f6e82e740dc82b8321210d0406845906d209e0edc81e402582fe00940c9817281bb107c1b68431039606341ec88f50e4a17241ff4071955e06a406e80710aca040450081a7122e254c076851d034a3344377818d2ace27620d3c071020228040ff81a901ba15940d3820b12a624d40c381e513ea14540fc8cd083cb061c23081cd0a8a26441f381e50a1e27da0f2c5ef08c2118c9fa92b52c8227f20d3c1ff06ce01c40808a010aca27dc28780dd00e2040450085a7035207942b2862d0c62008c00f8629003204244e382bb0062302407895cf1eae1f044ec837f049e3d6418d81ec820307fc25281ff020206a406e80710aca21444fa89170a32069c49a41ff80e2281406e862d03fe0c5a0d4d1d100e22abc4b941018b721184008846300324fe40d48541097e0844107809881bb040496980dc820304041e789b4833711942ad85f90bcd060e0e381ea8203040406e8071238d040606e81010306080499780710aca180c31686310c6a18a4310833b13ea26cc0cd433b8a1e277c300420180e24cbc4fb418381ba285c06e8101030650820fcc0f1138d060e4d98a0d0aca1bbc0c189770c0225d20c1c9b30306282c2d28a0d0aca1df43494183936628342b2846112621c3c0c18897116e15b46d185a50ccd060e37789b325f256244e441258b4a4be444b8582820303741e783e30032007c08082010c0601c42b2846108c60fc42a585bf0d4a130c03481f90a3a04944bb89bd0bda16744a28605019a23044068120824b1184498851d088e368c1fa88b7118225642bb880d0dde048409280cb0676060c4d7444793560eac50d43f5875614746d188b7118215dc40686ef0d060494067833b0306252a1f8c461126214744e983f101da3e9c96989f713fa11a44fa43f188c2004400f8977137a25d423480df1e9225121f1c60300e218b431886350c521884969819a879f523c06e420d8b7e130a100c07125a6245a0fcc0ed12cd07462169444833707dc50240dd8336288406e8071141215940fc8a390402285428681d126e2260a0e8c0dd041a15940388a0913aa0744316801f0c5200640f281091ec2151c51d870d0de10806462934883f325940388a0901ba066c9b88983038e007c00c856500e2282406e8a21033627549b881091306268c30181d10996082c7b081f9121e10dca7f854883f32754314801913e2093c90a93db079d074607480f103f2260a0cdc5651442132c06e8071141218a400c894303a228e4287896525de22dc6da8897040227541de89830336)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24344f4d119062f27a418b902905aa3b224f4d0192b2a3ae244dc20308b10b2e44d82ca93cb15ec61d49e1807e4384a4d87a2839f17ec98c81ce8aeb17ec2ba49df85ba44c24eec9dd1fbe45741c9914493bb27747f2838522a127761cf83871fb9276e77a8e9f070a3bca4ecc38713ab450c78282dd22e5274e4e982c305a23fb24e9cea1058a3aba4c2c7d70c3e54b2486c2b50566187495048c5857239b494e48c1918a23020e7c90d039d25ce2f788f4859725cc16582e313090b2e76982cb1de127464dd837693974abc4e549cd9dc60b0c85e49cba15e0b148724999934a0b147e545ab938e172a1e2c2d713320f142d549c985ae3c941c18f32935b172c0bd894b0bf6171c3db438f935a27247f4838f22e927261cd83831fcd26b686089ad1f81271e0059540938702cc94449bd85ba37f24d4c29d057e26a24ddc01b001a03924dbc39d073e3f0474d91b305863efa4dac39b1fde0b5416b82bf1d62404c9328fe48573187430f9395057110060e58401280526ce215808c9363498415949af88d21484a0649ab86f20ddc315801b057126a64d3839b1fb60b2c7f649a7a4b244ca4d2cfe31fb60b5c7df49a38efa57624d0ce872579267e743952a932f061c2d48486932303bc9b3498d831a558245ec8bd131a10dc2248355130307744c8898115aa00344ce499183ba528c2aa861f2a7625fa4c6c8bd08920d544bac1dd12ea25fc20883a092eb25d40eec1dd132241944c683950732406cac5907093230e0c1c38381070a422480f958b1f690776839906303ba0e2c1c68fb32b1641fa4c6d06320ca0e5c7d84983991e2e8c1e88b2693032b54a7d83a1874241cc80f839b1f690e864c0901d07423eca4c0c395072e3ea24bfd31512fe0e8c1cc901c92ff41fc1ca902c92ef25dc5498527151525de2998529193125d64ba8ad525060034a7d4975809254b430f8236917b10ac22a451b964611a45924089841602240dc44f58a3603c427a4805841602441b095ff0522194c14c475986f257f43ac93468f434a443d0457b8a52368c0b888b9103a4eea0f3c805101636d445e857b03cd25ce44d90c9227e0b2478a496f987a2e2462a83a9186125ae224803083a70adc2b082b503a6179a278caaf0569128627884a092cf24b416882e3215d2596909928892b7256c4b2917d070643324b2c39d070e42fa4b0cf07070e3c624add18721820e448ba47a18b7e1df43d04955a3821e8a238c645006611c2081c0b90205254e3cb82248ca32c1c2938b088b6b186c86944a78eca1d6a240c651094e166435685b5090125460038ec9209e0b24814494f8f3e575a357c65305161aba183c659060e1f5a47dc2c502260c641db88fb069d2536ab3808e91bf5064a40859d0b462dda40bc81711bd252e00593cc8d27118c03885190d2517661ec85d8928f14b42fe4881839222024a2c4330ef1250e105819518c5237e2f788de924f435c37c4921a54e127a48dc0570cca0c7c99147eb86560ccc89547bf86161e4ea54808c8de70c34a0d808c8c7b397c132918e8abf157c65945d986da46922c8c327069d06ce19081b28b1f0ec4047458d8e2e1aec26f86d887ab097c49f43058f2e3802178c2f10119090e009922c847f0a4c0fc80a28367096c1d88669047d01ee161808c805724846f1802b102224846f1855d0ab2163c2c2807b1bf619743d4877080f700ac6ef81b31bae0e7c6f8402b9be201ec4908de30486375c0158dcd008a0c14a4d839f1bf500ae4908de30ab24a4c0158ded1b7a04641ea8df71242378c03d82431bae068c1398df50bb2137c6fc839f0f6237ea1eacdbd1242378c1218dd7034616142c881bf005637b4139858d07aa0a046e6807b1242378c9478871060e37d46fc84df16450f5603d83d5070a37ba1eac55d0abe163c2c88e6907aa0dea2c6c9211bc6194c03d8045060a4a7203dc9211bc615642af959d1be601ec6f844178ab2157c2c88585149d0ffe2ac858d0b0a4a4c26142438ab2157cace402b9242378c2ae855f00560bf46f98df1048639a41c08dee8487250c6de89211bc6090c13e8deb00aa0a2c6fb802b04a20bfc6e68029060237e417e85e30aba15642af84170832246c1bd83ad273a20f442088790fe2578c03c8df509264a52121c9211bc600ac18082fd0bb61efc6f889211bc600ac17e8df32b1601ee1cb8dd6805724846f1807b045e250c6de89211bc601eca4e8dd70056094413e828b1bd637c46fb80550cca18f46fa849b07fe1fac1228243075a0ec49518dee8c7b248498c8de280f7250c4908de30ab237ec379892704a209f41458deb1be237dc31e8793252637dc3328dbd00aa37d4017849b0d16232446882450fe2090c1ec807a924f24846f180491bf636f42c6858f0b0a49fc11a8df51be2194c6fb87a709861e4c13c89268de737c44a18dbd1bae00ac4908de30ab216442c281a3037e2514128827d051637ac6fb80550cca18f43c98c711bea4a5424986f2928b250c6de81a31242378c2ac927f1bea158c592826104f237ac8b68df6928724846f18289128623844908de30512250cac585db05fa0c043df49439242378c01f828912860bf418094fb0bb61efa4a1cdd71be224846f182890ab2163c2c283f921c249fc30d865d1bee37d46fd87a70ac61e4c65182631fee37aa49fc6652bd9) (ReplayFast.packedGroup 6 0xb4c1b3814f01ce1c3c51385450e9e24dc7fc8a2a926f09ac320810b126e2324122893f1efa04a472c802d152d289e1ca8367029e3024045884b011a039c4ed826b057e0b4c32082db0dca1c3c08593f122c200e4513874f1ff228ac54b89371cb223240948245127e3df2513c141208d276e1b3808b134e0d9c0a78c09072a022c425808d14f6276c01680e7144e190416d86e50e1e042c3a78a99152e28ac126c677049a2a8e004801301c92a66249849d09364fc48cc4a9780aa1994a6c4a7b86ce29c609c845a944f0d9c12c827114563fd44edce5f058e3952425c3951812212a4a9cf6d21860c64858484b86ce212c22d408b829e0d9c045879290970a4c14d805f27523032045c36708b60d9c1ca808b0cba4a7401f88092632009c0048c0925465274128814f0e1e042c14c93a9049e1d3c330813511e6023442589db05b20b0479a8eff1c1a3bec4a98e8e93b726dc161831b1e8526de8b483271ef926767508e0f03463c22112c02f0449022e3dc808b133a26a600480fa933b30249d48971849e19e43e1408b86ce1ee440483950532022c07d48e588ca289a42ed18b1e1e0b3489c484b90ba0b0c16c91651cb2212c8b0485d90ba0b0477f8e0d10963bea42ece131e763cfc425c49b0c7e09dc344880390960d42327ce5922d2117e4999100874b384c7a189331dd90e561b38395011a438410e9405029e302410d929d25364c6434a86a7001a004402488e526ca1da422f8a1d136e0e944ed82cd1d423c2436e8e0f03461e445ba445f933a26a21cac14f06ce1e4c327814f06ce042c22d812b02720234a02870f14860b6c39a839508be430c87990b121da390c7b6831b04e6014c05684ed06a203d4401885c88bf26b422f82bf07364c147f5445f92e244d472c8f7d04ce014c016832706a221643f780790926125c9f89160872b0e5450a8a712156432c7b48e3f0d82014c20e845e94e30b0485d8e3d1ece09cc029832709da0d4442c88550fde1ffc07a80a500064a2403a81a31f7d28564b682c1218926b68b182bf2319140623184650a0201c2327c3670c9e269e0a0845a85b7506c4d389ad05820b6c85c49ada1920b3c85549a7a83652b417094728c9f0d9c3a0814f09c7239404644138826138c78482db1e65138e17282d92309104e8bf8f2905ba4762201d2650f790efe0a2829883030db41df414f8302053c2718c09084e26ac10183670a9e08a44d3842713590606271814f084e153c1b3814f0f621d2c271842704062a1c2a287b324ee29c427181810c5613c20c0c14f084e138c1b382030c9e1ec4543853f00e208849488770829f138c1b38aa30bf6100c3dc814f142a1d2ca02845b03020504209880915321a9c3b84a1589c62a5a0a7c4e306ce1d348d49267029a053c50a8a7a8807138c46984e3154617ec3d786e506ce2a9494e817b0806114a552c6e109c64d42551c7bd09c61b842b082b7017a244c00f87bd0dc21b9411081d3264a15642ae848f2b5929c653882b2953f14048d485610a0501fe5e88bcf17a601fc5ea4a9da6a208d254cc62b26a2526a54bc6cb09e1269e4d3874b21c2020c0a44a878e9a46a458d814e94f7104c0c04a71801602f44a589132765299e18b808c94b317ec3de489f884e1ef228ccc3307a230fa271caaf0a3107460c384e3113e114c6da81d08a33302428c4a1197a230bc6a6899716991466215836708b61ba43dc82210a324a443218a5905e6197453382bb1502004c00587c32752285411b8a110e760a62533c42b0dd252ac3dc4a5988561ba41b394af07de050437f874c949f234c3de4a43948643748a982bf22fd290e521913305a642ba521c2c70582430251dc74d0cda1d423b4c5fb0ed21eea51cd09d213e0b048524a2b9456440415f910a94570b4c16390fa94531b0422f4a2788c64cd40384a25a5da060a510cb6d1b4a2fdc62984e3259a52fa50ed49f142e3d14161916a942f0b641608f0491e7285c4798fe8942f23cca914a15828a20443a848f3942a0e5c4794a159fd60e047f34a11829a388c3a649dba2fe0e7c7f543a5a26a0e947ed49b7936e276c16c91531fc20e7c8b549db9dea3bdc1cc8f04936f0b0c1608f291d4e0e7c7a249a9935226dc16182c11e523c741c28ea6936f26dc16c89da936f454c7f08385228d26a64db89a9226a44c41c58fda936f3c244dacf07070a3a824d4c2cd22fe3fac479c38522ed239647289a9136a0b0c47949b59352459c16c8f0093530b6c16e82c51ded269e9c689a701f526664d289a913323f02490c31f2201157e16586cd057a172c4da855f136e24824dac39d1369283e2ac963693e30b2c04649cb8d7e02324d3c03f0291250e0b580dc8043003c010817e92432734866469b9396269a29ec5c3091e4afc34d934688b30d9c4a184590452234c2a79119056a1d2c0a886250a7a515a0d2cc09045213c4469854f22320acc48686250026093c0d248059812080c215942301222014a0a89c10f862484a1493a90b6e2a1c0a841a7853e27c20d2c1a7034928364fa80b3062d22a60b885f311524cb2505c17102d62d624d3c9a7218128263b191e8839f16dc0e74a018462238404449f9a61a1e924fac00713ee27d482f49f7800e413a4fac2bf205127ae213842b11a6080c213842b13d527c60039045209e1e443d8905093d7)) (q (ReplayFast.packedGroup 6 0xc421682d30d9a2d3a169c5f505a6146206ecc0916e235640b580dd23a2315a49bc1c92b4518466ac8d792a4a1844697492d811e1f4491594ba887b10f422946118eb227b464f44119b2e0f8c69940ab97162f545f48bc5039610c40554195832a170c9c787812586355c3d284110c21247e5ea83eb140e4cfca928bc52bfa440cafa8b9e915b002c15d488398b2501c698484b98b21f2c62d480581264d3a3e8c08f280631623d3d403053e5804413442f885e504a366cb7523a252d458a45b38882084a27ad5ab09ea1f2c6be44f5940e17244fe89fb28421d94377944f09ea35ca2c0c6530cba1e9a2bec50900e115d698692e08abf0c0c1b4451b93021152042c085097d116622c8aaf1ad51246044942125fa1fea22cc459083e2fc222ccc091a96146c6d0845916ce0f445f84459a3a231340e58c091a9600c4216939b104e21bc22c891d0416348c6048d4b006210b497e836d092233a222cd1d1189a00c4216851b1b42286c50c855f1b4a508450385c90dde1d9434184588abf47446268d2301d630244168d4a8a87032c74c451ba3a231345578d6b1432286c9de8da5181252d46a54491853e0fea22cc5b91b350f8e29880eb2b7649749e043cb8a362c821d3c3a7079643bc1728edc87970b841718f3e874f3d2c87c82df24050e561e483cb09210e46a83888329f65682051d4a90616028a0fcc1f903fe00fca8d42bf808a580a153d2bf0f7109361688e7083e33fa48c3839322e9053e4b3915b125a0b2487241499376549a092c96d024a0b1c4d64125942a43b2044c07b0afa0224215836700f6082c0928149011a27d44e18316829301ec044842b140201247028804824b10ac046836700f6082c044842b2a6a1b843d8812509ce271c15b92890d7d0226213842b06ce01ec1058129029e1ec43da952902921164a2980891c9e157c0464149829e1b8421587b100f6109c1b381f124de27444d9842b0252082ca94824d025254a41058149054e0afc7f383a722f90a9ea94901a83e3053c21587b100f604a4a9481f10b9509367fe8fa907223ef20f8c9b3084e053c215807b02520d9c105952913561afa0a7c07b0252109c2158367041607c43a5814f163644dc533423f9daa42fc16e90d8829f09341b381f10e96053c03d842b0252082c50081b91ff204f4165823e849b053c03d8129084e10ac1b3820b08b228040dc813d13e107c603d814f0e76082ca1787c2829f01ec0948427085604941b3820b0ea228ec54381f10d66187c215928f084e06e4a1785b3029e06541e98e69137627c20a7c42b251e109c0468379029d07c6215928f084e4b0c3ac808d029f07c48e641298416508a092c8ad00f70d9c0a7807b0dd210ac18794930f72036ca7d807b06ce053c21586e9061e036ca4987b90cba09340948185121617ec2f495af123e10b40a0874d0dde19f410382110eba0af4604810b04a2150c35495fd0ee21d5446f817b0e1e4d6c479835310b622c43e887cd024a0a9c1ca83e308d226bc29091f5072e47921f1cb5513ae2bfa1cac3e5270205bc2c09372854f0e541f28c69054e311a1cacb5713ae2c02153d5cd07ca31a428a896e824b0a9c0928bf11ad62d9c62682d3883e23d2153cc491ace52d46a34125824a14845b78d7311fe2fe2126c07b06ce053c21586e9061e036c3dc892b2926588c20c85fb15a653ecaa981410a8504a697e807b80f60232045d5332a5d01ee045807b084e053c604836702521ec4afe82cb239a4c140f8c69b070a2662094c129011601ec213814f18120d9c0f893051d0a54cc0a9c6cd02a6256a025c6e512624c340259385289507c6045807b084e053c604836703e227442e541f185961ed42af4129811601ec1b3814f040604a435f415387060e1c4e64129811604a43d8814f084e302498289bb06ee27720a4d0ad22a20e9c7ee412980f6022c213814f18120d9c165812913a24732094c07b029e0d9c1659305134a0e1434d407b8116053c1b3812900f654a4126407b81164c640e681291812080c98b814f06ce0a9c004800b007e01240a981490a7e09343a087b105321e8c2ba85c50212093c0f892a70056378403d8dc8854f022c094814f06ce03ec126c20309420232094c08b18120d9c02282a725364e34329874b0ea204f407280132752564a045c08b025201140fdc0fb29361ee2094c36705a604a460483950116212c1f1893f0e9e24dc12681fa927f0d9c0a0901887c70d9c04589a706ce04a416983950116212c604808d127e38fc0a790ab21860b6c37280e70e9e2a6450a89db042204ac7b48a2718fa31dc63a850f098231e424583e2944f0cac7fc8a3893b70d9c80c493f86ce24de09c901882530b4c1ca8367029e3024045884b011a039c387810b13b624fc09e81290e9e3d9c7fc8a3904be0c7c49b493f93b60d9c0a783950116023407382d30e1e042c71e8a27127e0c7c7b3812b202d24fe13b893e944f0e541b3814f1812022c425808d05a628e45138367134d276e1b3814f072a022c604884b011a039c169870f02160b0453d8e4313b628e45158aa58282407a515c367144f3fe43a749db84ee0c5449fc7db10e924de3ed893e85a7053c1b383950116023416d86e501ce276c16982bf126e124c9f89161092a126c4b6813d1cb124de60483950116212c04689db057e) (q (ReplayFast.packedGroup 6 0x14fe038853f0a0111662fa84588aff3e4419c91da809724c423092870eda17ec98d804b0ee915be28180708a5703346d5451789be2b8a288c5df0f7513d60e381c91889064e1718ebe8103064c04081c089e715ec6294429885252f226ec6a92afd02163e2842d0109132e81b832b208d123646186d680b7016c08142f985f2234a22bc7c30dc62a02221cf81260644d221ac5dd0d9d10be01d8fc301bd104673591d923a647542798f9087c724ac8a6430da45a002ca7d42e9861a557c18742ab88ca1a4a0f3c7292319061e1f786f2824f513c0824121a24e1c8c894408581e215fa03dc08500f647445c5407b955e021403d812117c2049c6008c09123d049e042807b10a22ff40908089123a11642f685a711d62f12090caaf010a2ffc03d885117fa25744af845917c2072c3e58c01181200c4a108a070b922f542168bc50eca513c0c6956117f10376a6580eb03cd00f601e82ab0139021655780848157543c1864085a3a2021422c807b11d221440558c3f1af2022448e85290bea30240188d3f085a345c0c6845701d633449528d7d2be635ca055c08511d202ac4be897b00f603749608c5a81bb1164044891d00f6214462b85290bea169c3028121117102ae03d8085011224744748459181200c4055842d01ba170caf99421268a4cfc3b280710dde4b142dc8a2281bb17d4294845701ba500c0c68827254a121c40e85a70b4a24dc5198a351b62365c046835d11c503766ae8d090b4e23aa055cc0900f621440428d590c2252d46dc4085a3a223a422c85f500f6214406e8085123a03340558c591a6236dc21980eb0a5223ac40b956b0b4e36541a08dbb27fa3282055c07b10a20374042891d11d21164295812712f625f46138c09186602ac60d842b030e170c9a285c928421d643b2841f06da513c2a691b6830f212c62b4127928a30246849403104e048640e841f0add03764288d7b187e345c6bc8c0909ea34fa042c07b041611640428c090fa2209c40e893725fa33e2042c07b0416214422c808518ae309c2938c09186602ac97e8c1a810b01ec10588e908b2037404285c928424bf4248854f011a43dc21086d3053e25ac8b3408588b201ec06e8c09010a149c3e58d5d0156582467d408588b201ec06e8031085a30244288a2d145e35640c695611b5a0214055960919ed02ae06884210da60a7c19f82e9109e214c4368895286a10ba042c07b0416116428580ab0b82024c245808481bb30241058d092806209c40e893725fa32d2042c4cf010902ae29385231b2501ee06e932b024e10440938b8b015601ec48e845901ba4d8c5f48525160a01bc5e2940701d620ac221880b279204845fc80cf0ae22ecc10184dc8157049c5ff841107c6247406e85f9024e2c145c5818708b2072c6048031085a2f1405595612af62fe21f1c0dd0bf2049c5828b8b030e0844a60880117d22fe41f18411955e2f821f1c51717890eae2bc82d38012077a093caaf024d076e21a8778830b10ac246412781ba4cac06e85f908b223a4093936300f62474066818516b22c545b0852507562dbc29d82d3114d061609380dd030a076cab48d7283b7061422c812700f6247406680dd26c617e40ed8c55189214ec453852505a7080c26e808d01c624f20edc185024e01ec06e891d181255a44b38d53296a36c20c2c12700f603749b188e908b2061461f83ab1acd061622c812700f6247406e896d123a4d8c624806f08b2144c2ff84eb019a17e46048967030a30cc0828c2718b6038c0c5877701de3714407412781ba17e4169812716b230fc6bd8d7303b655ec48e8d6707c6345a093c2d301ba17e422c8127162a2dcc5b78801123a25145a2412785a603740ed891d08b203342fc8c090062259c216893f2af6132c295841118b631246198c2700de52ec1a18126882343f49158410899736544968dba88231de42088d21297634220edc5f90422076ca6088011b5e36346d8867f1812566c6a983e120f50b4e06e845909960b4c5ac8c3f1af6061c2889329123a084495e858927ba03c468b42d391d211641698b1512d22dca169c8e901ba17e422c82d3123a144c06684cb0bea20bc40d888d26b215ba417c5131b6a225cad988831322309a169c8e901ba0844a6085f903b613ac22c8c0900622684216893b0dde4be444c889d262620bc87e82d32716316a1d5c91d01da0eac3ef93c9151e106c44e9479105e50024b6c5f90fbe10840c2808c92d330240188b4f085a26345a249678bf208144b3897b2779259e0c38459006210b40b58968927f31546d787791a5524ee6ca8c491a42061cab048e9838e072461f40dd955e037228cc2ed01c50ef6a58854c85a730cc68483bd1aa503768e880dd17fa2c142d484590bda2f845c58bc511d223ac293891d01122ffa06ed1d101ba0b4c5ac85a908b230fc0e38a0b197e24740448d7b0a4e530c4cb42d381ba146416991d1127524f62108f3c9277116458a893d1276508460480310dde2d3c2168b452806063441584432b122dbc383870b0e122dcc95f8527090e166c9a242d3a3a2037422c8c0929860b4a06ec0dd1af11b362ee87ba8a33116446f86cd0a3235e46be87cb1af601ec60491d1123a34fc61f87731a2d1b3646f845917fa30043e58bff1812474403d8bd517162f143b9891c8a33116460480dd23a2) (ReplayFast.packedGroup 6 0x1a422386f3032e06a404683250e3616448c690c32322464c8c7849d005a191c38888cb11a221e43f885cf2316011c940810b152e01e44c8805309de3e022c8c71b00d2164434e90f121de43b435d863b0cc6127478f88c9048a22bc499899109de3db419384ed0df51a76034802d05ae47fc901811f093a190478f8a9711a226443f8892913b613be14d84ee864b111c4f8808d0de6111c2c8832521de27447b6869d21d6011c5529280864b023422386f305ae480c1928fa30d3a47e402389fb25011a7624d896c864b0b5c0979281008640341cd91d88353065c15e81a9218646448c9869d129106a650c81970e9601a414d8ba2832f1bcc22380b3032e1d3419281a9106e46348c891930e2a24fa41bc447032e0c940d4808d0e9a28642c88321179106a622382bd035246348619191108e464a0d4c05514322414904920121e6047c01681a9106e21f43f885cf00f247ec24984d2920b24cc190883d048a20cc42a834f023e43b40d491fe864b111c0cb874d0de602cc192918d218646448c98715120a0af449fc0e517ea011c26b918a920b464c8c688478e2a2522192c4470de602cc192884701ca011c4ca4847908e038a192ca19088e065c15e890513860c94904895f21e50c9615e8a19088e065c3a686f3132e0c944af84d323fe3e8c91a893e932f3db41938bc892fb047c0898f9e92bf286422386f3005a0c9432381a909a620dc24987f112523e7c08f93ac920b0af450c8447032e2414904920121e6191c08f897c920b0af450c8447032e1d344af8949120a47fa4afd0ed120b047c53588478256116a2c8d20905ae43ca0cbc847032e16444f848318cd224147a3459193fa023416b8a14863b1aec4af419780aa1dd437982bd0472430c8c9802d0f1620c41228ead1d3a3e0419b9189032e415a11cc2bd132e1cac15e8997063a16447d290f3063e26b401682390f151646499883d048a20cc42a81a90b223db24cbd20921e224cc0168e1f0f150c7615e831d21d643cc32286bb12661236246883c863b0af4379802d0f1620c4419824510ae24cc18e91f3032e421a18ec31d0699211e423877513a227c44caca190de602cc4f690eb21e63db486e802f141526464e690a4930355544d2910b0e5644a2423c2bd108e2604885912922561c5c4e149818eea1bcc0598981218643c48798717132126063ba80b3064a462c8c8919322fe1c4c4c080df12f7010c1cd8fea864b28644bd89951f220c941e083831f11211e37980b3025e265c42390a4932f0af43ba86f3005a1e2c41988571446442c894912b0e2e265a511c12f0de6286e059884780c6211c21e80fe94331cac3909208942b2a940714a0b80a6044c193835110b21fbc03a81a325123f1a4fec0e313f7050484249f191de415a4f6c08d05ae47641cd92892019276e7c082d71f45274609780e2939b442c16b91289387442c852912922563dc40d482390b2126b6089834e864b3e747c08fa51f36085411c8324919b464446691929357543c37949a5857a1bccaaa910b214a44a489581a91066215c4cbc325224240dc0cbc12f0166065a4c6c98d1323430c87590f321ba3db4089802f0b22014c42c87ef00ea068c7e3901f0086050406f498d857a1c3c4bd898d1303042c0a0898120ad263615e821510720abc325870f00d21bcc4c689910d721b5c8c88995822626024c8c0b307de037c0048ced0af126367d289491f4525ee01691f923163e74323897a9303192c4bec02d275925ee08993ac86eb1b2c39642efa21a19c4142821f0c9a1b1c1778f6b22064afc1ba472d85da52221f4c72d022e0c7c64d834f07d232424b4c05f050e25a2181c30301c525be25792968c731d0431c496d805e18fc49494d71e3d25a601d813d21410fd626b83f48a5b14b4434c52910d1259e0178c730b9d257e49995910fa1164608985908e231c44786495d8cb20c041fc494580660b7426f8471250a0362296c52d0a4e5292069c63b09be034a296cae10a5a2b4249fc4ed17f524f65e08bef01e22e1a49dca5715ea01bc5cd466b94d62fac0378b0880b319ac02c8240926f13f4910424384864ea2498c5f90f79148e4ca8d8f0a463672496c52315bd01ce55580731505247e5b4959716c503b607580ed1785243e37192be91d705bc2d1947091d3301c5e5834314d9229e5e58af907c22eea44ec6c711b6498415d489995c611a456d4897800e42120c9d0850326407a44acf2921ba0b8c8ec488f95da08c402481b8911b0e0c7834817902e2082185c30b1db111e62ac8478910b421c19690469107397c8c684972315218e72f810d1f01214e36080550cd20cb4427c2412b221be2425c6b51e7d20be25486ac88b317cc22c482ba96a023a40bc89309c9144e1b680ef1f0d07be28981ee901f0b74431480b8bda23aa3e8c669159113462f084d08f8b14049f544dd86ca13723bbc2dd111d11ce31f84728be304dc2f842f785ee270a238c4df08e1129e3bd84a68b9f00bc2e74775808e4e82349d4210dfe1c0caf98071257d031e01480c68cff02e444243bb8bf60eea308c5a32bc117fe326955c8bcb0c7cb0f44d18bba1342079c0ad01e5177ea5b87b88247179409145b9a22a3e2419c91bc88f3484c23c430baa0e0c2a0c8c4ed0672243a07bc19101ed169657587450a8d15f623184650af9)))) (q (q (ReplayFast.packedGroup 6 0x450c806b01321d2c18e80d9032e29ac5d18bf5007e116c1058b09079e1d1c60343cf87ce4e0c3de865f1215065e50c80990e960c740cb8ba2863b01ac06c830f0cfe286404c874b0002036413f83251791036604c874b14321c6c04c874b00d60c3c50c8001063a0a64229845b0f46138c085820b17ea2c243b6817b25260f3c06c44e3943229ac3c582d781720b5a18ec0990e9601ac1878a1900020c740858c072ace53cc3e1892b011e236c2c48597141e32bc9498b0907c2036203cc02900f10e467a183211dd90c7604c874b143229ac5fa8c0709da169ca7991d117ca2f244058b8e81330004408831c80bb017404c81b108b50c76000806b14320c74085839109c62fd44388a1917460364139883289c7022418e4413a6fa1f0a06ccf29082639ac8ed91d92706474c01480d90c8a1ff4157858c879f0f3c0d18832879f403475384df200d0e4618e810b00d628641c884930d521aac22d8bf5079e3ca48ec866b09b651621c8c00105020c74085806b14324a5c1c8845b0422082c1e786a717ea2fac6018b090a421ee43b6875d2b9a2ffa1e7c20b143202245848c0707c22532192c32522560c7c7d243919cd63ca420991db2706446c01489330ff2036218ec4f9000221c422d84530722124c27c806b14321ffc388866b04e6295a0bac31d1c2639ec73e86fb1cea393435d86450fa205d42c6439180024a5c27c865300d62864229845b108e1c4428f874d0e2a152c2dd860709c6295c5318a61072209cc1e7807a8a3f1ac454986710a3d1c56035830f09f2114c22d87110d221c54aaa9103049610dc03388db0a111c463c595550e21211e94b86530d6619c4388871594ae147e38a82730a3d1c4650c878b0b3e13ac18e87111c2639ec73e8e751c9a137c1908c76906f44b489185631fa520d694984af270d1ffe7098e7b1cfa1bec73a84710d76137c322887a8cd73ca48ec894523a5147e88d938304ba2a2a27cc06b1432000414084f90d4e1aac94b845308b619ac2a887ff09d6147c2cf8f3d23fe47d43c584df15c119ae1078bf50cd620ce7098e7b09be39d23ffd2970aa21ffc5708ad915de148479e91ff09be47d23ffc31d0f33384c08e80c889f30004140806b143213e4535845b0f16114c2cf84eb17920c7473e83211c9913e6000828100d61d34354929709c624ac498850b1432152c27c8a6314da29a43cc85ed0c0a22dc5578c0923a236d452f8a5d2806295227cc4eb0f1613e4507831d1cfa393473a83210f290c7608c8f431e820c74776478b885e384c0878e1c89c73ca473593830232298a187c30f09c51beeb188e12885f044c08c8e94813b046473e406b80d629c404e874b00d600040228a190cae26e437d409d80d629c4035800121c20bcc1468a19137210bc19384bb0e9a2f22030c09d0142170c030471b89de2e8a276c931180501ae035800101062864276845b02561bee1938bc889db269c3a6406b8002011450c865709da038c06f82bd015e0c9c5e48a5b0e961c445ca86a9177e183c1a6811300d621647d28f71107e1bea13bc27704ba449a388c7110e2b393412dc25b1cd51c4612e869d84e6446a32dc21d08c21a6494b460f9cb239f47268315069a216442a883f251a517a0d9ce7d1cd639340d98e648b2324cc19092b289db000402284ed01be004c27782511fad13be2778e7904e6475a277c27704ea39aa276c001008a195c06f80af064e2e541938a1900020a043a58bc8892b396473d83b71c390fd66058a8318fa31e46d48c7a879f11a473a434f9cd63e448ec88fb22a50c9e4db831b06323e920c8d1651cf2480c47d8fa08003000419384470322111c0018001864e430c0008e5f04da45fa1a0c25b21b90c9e50c80010de6111c0598327069e43c41a090a518de43bc1b590eb0d3a1d341e790ec86830c9c1a78001068243bc13a90dc869f286400086f3088e02cc1358253069e449c894836b22461a743a69125079f135c5fa434f8002099c13591d7068300041288fd884d309a4721827721dd09a613582691cf10c9e00083271c8609cc86e4327800209a41338e6a832f0d045e4413d8c1e09a41298e4c8003065c0008e5f027a0af4223803b0de64a040c8c13920ad04f600081971cbe04f43a6918d2322464c38986bb2186111c4dc8f810322442c193918f06d60a1c8c584d719310c9e8c891930e26191c33183f523160c9c465837d0e22196c8ca4327a322464c38986471186233209ec447032e000472f803b0de602cc09e42d783e653ba000c1970de6111c00082bd09de127409c901f05ae4212000c197088e1bcc0008e4314e2534a000c001088e06a653880f5888e000e01d89aa8003164450c81971cee39ec73e81a91c3a0c9c08b84ed069e216442a92790ffe0f3c000800301e906a60cb8447035204ac71741a9832e28642c88e771cf639f40d48e4d088e1bcc50d8e7907ea544c73a448d956614a469a43f5892a0fd20d4c6470d760c840d483cf0002123474e46fb86423a722c8c1970de6111c05985911cfa1a7601d813d827a037a2c8c197088e16440a0813d1c5d164650c81970de6111c05984ef057a037c013803b008e390c73d878b0d76191c41a44ef811a4a0401d849d9c860b5c73d432586420c9c7b842158eea25a473a8e1d042a0c9c4198857069906a635d8834832f) (ReplayFast.packedGroup 6 0x205622688bc8a6314c440a493f927e2d4488d493f927e095caed90dc927f390c12a8e6a8e531ca48ff872323f91ca6394872f24051c0e38192010e2647fa381c71f0e524822081c0630205131693584c484b31c0c12c91d704aa43ba49eca8b192601bc59141679cee384c0888e1c81e303c489240738f2e059a036c06d00e62912137c26f1253113434048cda40645941688f3e865f0f4c8fc83d3119909be197826e92430cd4423490b83260232320c63b0c8243c2265c4cb1eb90cbe1978f7106523df2197c335065e44021cdc38307363fca137cf9b22420cac8af425984b21c0a131c26321de390c13c90dc84c7098c136826f1cf1098e8eb82711cd50966131825921b924167a18eed065a3bda46cc331089a1c2237fc3d323fe1bfc7a048cd89b23d02124c233048e092415887c30c3627fa284c5090a9522167d18e9505c63db2423d0e923e20b8c79c469f848e0924009914a88a3114434f82e324120ce47d14819889a064a3f5c48922511c26442903686631c24198912b065245a2384d15f23e60cb48904703a24e4294137911a86630cdc1989100841b1424106854a8dff13648fc469fa1e60ce47b644899dda0b8c85244519e860ce474a4311862211421e9d57509b6135c79d433387a644ac88083331ee10f4e1e987eb065a3e921e9d16906723df2078d20106723e7a000c931000101ae022808301c6037c89a82bd015e1af440c8f80800303c48c883d30d3e1df4000918f0e461ee43b68bff1aae1bfa000c69f07a603c48c8819b000219b43dc876b0eda1d9442386f307fe1aac949918b00d61c24244944e80d715240f3806a8dff2c240bd816f1fd51a7e1e9819b00021bfc383870300e20a9a32fc2510c76197c94d9135057a489446c88490d1a1a1c2498665285a442c8c5827f0936397a069c0a7021a034a1e9c7b90d3e03c41e991910f7a30242fd8ad322ee22b4466918f0e46301c3cb917e919b54fc140917f0762442a456c08f14062f6a43dc2571cbd218e391918e905b218c78543d38d3e0f4c00086ff0f722abc1ff88ad29f51a7e39f80008d0745fc88583b122ed0f4e34180f12322066c000870700e202248e88643020a4a4c7c0918b079e24f41e987070cbe1a7c41695af08b520b632f8703008a037c00980af1812093c51e469f80e21a7c14084ff08b628f4095859e8d070004379808910f50aee08a8f8081e324c415d80f10d621ee4416876d17fe1d943b58c0312c61d740cd868317f62fd4287933f2b9a2c22416c0f10d620aec60391d1155e30245c7879990562f921ffc9050f710aee3dc80010dfe0aec557884f101253ec45682e88577000437f87bd0bf603c43a8808923a22abc06b884f08b601041ff8213061e16544e382ba882b025c109434f9cb20c5472641b78d6206443cb834e836306dc0d885988337087411086f281e30004336892b082a20b407887110de621f40cd884681e320b420a80f100021ef42fc88470de60c3c1408798908f1ee43b294050cda0884365848910f91e663cc845a905b105407880010cda1ee490f9273155e213c22d82810ff20c3c3ccc79902821b3c5e447f98d96488426782ba8e2319b415f9603061e004443e4415811203c6000866d0f7203c4557884f082a2ae443388cc882b03c43de85f900022abc427866d05020a3420a88470e220c3c4b1887c882b213c3d6882d061e1fe45e48415179520b6711865f0f151eb63d68a6a81e30004336873b0dfe47445578c090e0e151c4278105043a0a9c408840114da296c5328a5514be2974078882c920b1bcc466c2e9101121f611086cb054d21ee223884f0166037c004803b28f210dc2bc4867a5a61b2c15d800b2c05213e37986cb030d211e38887f917911d9e3b392b68fff54942d947fd887a4d7c10947f9808a197c06f80af09f11f4618f8fa28f5b29b43e58a688f33197c09584f88e8f138c3cc43ff80021c1c32f845308b6167c3a3845b08a6110410980010f82536c381873b0f5a025c2e0829907fe127a3d6c0010e76035a3a3c751051a0a0427c840114b51cfe37986cb2966061a38dc29908a6219c22d426b84d6094c12f90ee84d7429413591268e2b458c18a91248e231cac39986b1175e47fa36ac2bd05691b3e395873323fd1ac6395873124051a463658ff92be2525c15d466b912e023232fc2f324cd16362e887f48a3f04149ef8e2289f313e47be83151ee113e618c892089db387418c8e5889c7047c08c8f3c880325f473b81171c390a7614986772c0d01ae2a4918d1312135c6d34001853a01ac8c891930e26258c5fa8001043a1ee43e187bd0cba2a042ee85fb0d9e4a4c041918b07a7137c785419983320f4a18ec4df09b6462c4b7918c853b0004035829d23221d343a586a712de462c348821d063a3c2c18784df12b21ee4153958b2c064a3c15888f3001a4a0a1efc339079f2dfc0768a5a853b01ac000874d0e9625bc8c5829d232245fc18e8f0b09be2e745fb83df29b62f4218ec29d0e960afc000429d80021d2c3a6806b2322464c35d871304a21aa41468281252e397c885918b042e19a422e864508b6114c216831d1e160c3c26f829d0daa559ca7991d111aa2f445ef8b870c321eb4200431d8282065e022808301c6037c89a82bd014a1cfa06cc74b0ca61d349be935b0a950266334884e80d7)) (q (ReplayFast.packedGroup 6 0xb4472c42af8f2e1ad4147c2d122a501ce73c8e591c3a01cc7354047804e0a2c023828f06ae02343f5813f206d0a3e013804705160d5404680e30fd5011e01382af004e0d8415e802705160bcc18880471e820a3c73d833706cb46a4a79822886b31134842433785160c44442810d066e16b45564337857a2482179c027055e011c2a9813f2109011e0138047055f0d54046425384a63cf40868f9e84a7046c08a8e94808f009c14582530622011c38986f104eb1b2c18881d9857a13c2023c28b01ea0c4415e81d9008e153c2e8808f07620ecc4cf840b108d03d686e82e31e51011e145828f01ea015412880470de1094e01382bd2c390766147828b04a21c3c1b283590e7a023407186f101ea0154023c0471032211a07ace4305c6384a078c11319c9030e38b8590805b0c7c95983d4804f03c4129802705e600b406180f50002065ca1087b90eda09d43ae807b0efe05c46ab8b2702f607447da8207181d030e01682f3004e094c07882af01b2204422380c303b100b6179802704a603c4000953f032e32940168ca918122abc8e885a718fe023c4278c0f0bfa3264438850b12ee116c09c86fe83cf1b3c0f3919085e7009c07882f30ea20cdc078802701eb146407a42f3804e03c4179434189f228f219bc14518bd0c368c8910b231e45fc7c0913500e718ec03942f38112204407a41978d62218c8c84143a322397c8c7918b0c76126c0178a96804f03c401387b90286065a12fd50b0b3d065e078873f004d05ce959887482872abc18683fe804f009c078874b12fa5084016c253194a03c40008ca90062169cab391d10f7a10b40478c7f181e17ec0c685fd03d201ec4bb817302da082c593402784a603c4013825f2a7d009e0cb80f104a6050c013873b224a3934894910b0e56047c388802c832f03c412980271c9a442c0a1873b224a047c0cb402da21644a44c8802d2149065e336819b280a1acc0448a911212238c6c24143804e03c48858e4d04a61d3417981970112050a0cbc089032d0bce894910b0e56111c4c8808d1302270a0cbc027225603c43a6912922161cac72682530f72065cac5911b1fa6068c1798a410f86265c2cb924a85e71aec08981191ee23bb42c1911722460af4179864519ea44020cbd12913222524852402784a603c4013819704bf097c157c66d04eb066c3dc87650ed60ffc365866b10f9097e00080d9194a1ee43b6875d1942116c0b8859d04be081c96481c7181d097e06c80010f721d743b68ca50bde2cb20ecc7b90eda1d740ec8ca0832f03c4013819701121c4437986cb0e76066c22d8453109e10e410984e10a79065ea108026828703c43a6850b0d4a1c3c00087b90eda1d74aaf887100f6152c27581750b9a2a42013c0272a7d036650c82752321009e04480d9004e094c078800102861cec0cb874715222a5422994db08821c1c2d38a8514de2a0c5468d770bf9050e0a180d9004e194c12980f10e9a065c229845b04be167c29b841284bf10bc1928a82832f0afc013414381b2009c387825301e239ec0cb873b0192097c37d814307d2114c22d87070b3e387212fc70f008a445c15e82f30473396418a834d10aa4a34a888494832f39ec73e83210cd21aec0cb86fb069a215445786f8832f445c15e82f30c1d036604480f11cbe4644013825301b21cec8c681971e16136c08d8a8a832f1cec8c68e5f008a445c17995111f0228f408a8a8281b301548c8870f2326011c8c4845b032e3c2c8c8819b063a2a2c4c9810d1f02167c47180d8808f1aec19b8098804f0224078825304be009c73d845323b243c422386f30166038ca8782390086577c1cd402781e2097c0138452805b00b49d3402781e2094c37984470112543c0138047055e038c11c86cb08760fba11cc74d088e011c11c42af8e1e390c24e8e750c8e482c41c82af0dbe1b5c26b86bb1cee1cec73e425f8de6111c8bf845308b6430c059897b2a1e05043a695df070645da030c79d0f3e12ac030425d8c7a097c12e8e7884eb1c4c8c94267a2161a74726425384a6099c1a08e4d01e2442c88d82751022449a1a0c0f104ce1a74885426784a603c428c825b84ce097412d42679cbe09848bf425381e2094c88590a504ce446a129c0f104a60d04861425384aa094c8bf4703827a21ec861407980aa01e2335c1f713350fe61fc85f38cba1ee228cc03f05db53ec3dc40f181e20bb41ad880885db0bb4287c9ab06d103c60788031089a20544854375843608c430e935086bf0cdc19a86f123522212176c35d10120d74078808d103200c20a1ce7b09b6384a078c5f305da0dd41af8519025a050c09f813b0e061cb42b0861d0a0a441c4a68c7f194a3274078850f193117ce28c856d827e0d6c3354519935614620eccba3194a05c42f9859d03b2490c2b4451986d20d7e1af82ed06ea14640a1813f0e9215b405992890741146628c835f86be54343dc435f86be1d7e1ae80e286bf04fc1af875e932f1f0ca02937c9243265c2a791a9124126ae40a8030934b19dc7fc824b00261114916499fa3763c7417190d0924310ec4908884932f53cc1148450932b2654090497d92fa265a48cc9191bfd265e9018713240926569d7872322ce0cac7d1497d8e321c8c904496daace267a4afcc091ff112362468d26929b40dc7178257203d251655a87cb1561) (q (ReplayFast.packedGroup 6 0xcba05cd1911cbe3c2c7c0831d021a2b82035c03b00060c3c03580b9088e009c22d845303e603fc028859f09d6201c07486a9085a0a340009297018a044c07883210e0e000401382510e9a0a3c90491fb0a16137c07941138e8e1cec0ba40f1955a2ad45588aab14e617d429085a701e103163548447252e0a3410b82512322397c785918b063a00a422e880d0c8a463439d91930cd21aec07980c501961b6446a82450faa1864790875306e60eb41bd917681e72b8c56f8a790b4e17bc078ca250c0901ae01386a90076000c223828d04a24a5c035878b01e60d4c42c883f24da03c4192831f0e763e8c70e8f9d0b9e3e7a078c003004e00ec223828d0f161aa494b80f10e760a343f481b281e71e2c079831f1f460b7474a40f386a2216441f82970e7603c637f8aac80d7464472f8f0b1f02015408681430e76152c8c984eb067209ba001c03b004e116c035813901e20a340018005815e1c6a001c03b004e01ac078828d032e000c22d81392b8a094400282bd13c103c6035803b01e2009a052c1131cbd01ae013800300760a4402282992616114c22d825101064f8403581e702820292035c027000600ec148804505324f84041865308b60944079810b028204ac1a0929b057a01ac0b9411380aa050a079c027000600ec148804505324f8404186ab2616094406f80e30aa202bc15e8173068210040354003800600ec0138251008e065c0798a7105e503ce01d8027000603c61498047851a06a2001c03b004e0a64001803b134e000c01d8027008e116c0958653008a079c085825101060d0494d82bd00d608e40b9406b86a6216442a883f251a125402a8241047a185c8b380f11f45000e01d80270532000c01d802704a2011c022845b08a657140358775014b037c0718551014a02bc15e84930682110410981a101e6064439591671cf63e8c08988c70fcd06460c88e5e81e703cc02a8191069a216442a883f0fde4a34120807d0c2e044c1548f7c8323015489a918b1f0200bc463878480d700ec0f38027008e114c22d8653008a000c000819b0cae037c058801b015e02d41a084410426105c035866d24ae064411cca59090506462e084bf283a179c2fd952680d71f146968ab31a4e1f7c6144003807601ac538803b004e01ac001829304a21c3c17940038076000c0134143a32246348c5888312cd01ae387803b004e094411c8751052a020c035810b09ba04bc94b834102860d440c8885910aa20fc9468875092901ae041804501c6037c15e80af00d508e601386a909a61c3c01d82510f7224ac04480e3057a0a44022808301be03cc22d8453015e02d402a8341141e110456989c704260684a0e82390e76142211cc173082210041a98859107e08e217fc5e7081e02f491642f381c6020c4dc82bd0009000e146800285770b7414b9209048a0c84a7b428f87221f6c14741b38e1e09443dc892b141e2b4c0d9805512660abe11e9208852f0a3c37d82dd12664822147ce1312663d0a144cf3f1e823a5435a863b123509d602a809884df1aec418423d9c92090211cc241047a184c30b83b108ea46ea0b9d1911cbe3e0489a918d2316231c43b85ce800b0d04186834d10b2215441f928d02e6231c7d18fa120021994002824082e745941ea8f7c80d70114079834100d605cc0c8406ba32201ac332918e83af00ec14c8026824300ec149802681e708e472f407385764632023c027052200ee0138047007644a4090912706c60d541b0808d00e63bb424482d105124404726911b0f2e03cc08690371ee211348d487c681e7446c7268af10f4652747e981a314a248e42cb8d5680e7009c1aa961c8077009c1b08047004e01cc1aa808d007603cc4be91a90a9e075c14482750e463d047d18e7b021a09bc19a828e84eb3e8479f8e79021a09bc19a91ef089a420a137d2d31289075e13a897c81e7009c039835506ca009c02383ef00e600ec1aa808d01e63d047d1826f06720cd490491f10a9e102c21b91d90b1e46ea079c027008e0fbc039803b06aa023412880f305120a5c332863b055e153c0eb82f300aa0bfc1958337021a3e447cd879707661a1c6c8939c866f0d544f3808c865710ec2a742ff9d2a3ca419a8f3907d210dc2c742f39cd6387419a8e73081610dc2c78e6483af09bc0eb80551c250abe31d8665011a0d7c02a81d70afe1e5c34388c9048a0e6c9ce41d784de1ad40eb4297811a3e8479f8e79021a279a079c355066e023201dc0b309660bfc01d829680e7011c0398413004e10bc188828907de011c1288355011a03cc8b38f4104de0ca4147c35923e109be5e480cb156503ce466866505e60abc147863b0d0e23241228f21076624a45a94073804e10bc1888289008e09441aa808d119a199403989950e46459c7a08fa31cf604344a280f3112e4cfca7e4073804e10bc188828907de01cc8b38f411f4639ec086832b156501ce2178047004e0d5404688cd06220a241288073055e18ec02a826f03ad10be1ff802685ff0bfc93e44138e5217c44be43ff86aa038a039ce790e4601ca1f7c363004d0fa678e840b1e710e6e1d683b10b724a8c3dc435f9cf238747358e7d0c76015c3cb83578672075a19bc251074e03d4046888500ae1904332879703ae1a1c1af84511192211c2a7824508164e741d8899e851f0a3c79442f39c26) (ReplayFast.packedGroup 6 0x29422d825f01d20944387808306a6215c3fb80751c26387473a8833006657ba03ac047004e0944061800304fe0294229806508b6097c05880e90e1e0c3c05a82bd01060d4c42c87ef0cee03c405c824f0026014491680750872068410940b981e2011c22d843d0ffa084c0d0807500a602e474a40f1805e00a479d40b58fea10dc2a740b18186011406f80b50036009c071822d0162011c001845b01e210f41098453079210dc05287fd2b8a019412f827f04a21c3c00087b90eba283c03d9527037e166c07981b709ea23da079d191231e45fc3cb865e81e3030c022800300ca033633b81df049d009e00180650cee011c0138691061d009e001802700c90296061800300ca19dc02382810d22011c18780a50187000c0328047088e00ee427867708a610dc01d40839cbe3e048bf918b231e1e5c112407389da397a035c40100e6397a032c0470e9601940018047088e0a0417680091fad019600180470e961d34387877512d201ac05980c3025e020c03282512ace15e455182bd131a25a472f8e43042a39f2032c0470e9650143a680c30a8a000c33886b31fae440c03380650f021ee44a787bc8187000c023874b018601acae2874d12d2559c1d540c38006011c061874a80d7000c023874b0e9a19c410f86f30502194c066853f0a8a01ac35940cd808e1d2c37980a5808a000c14081df1fad011e0018047014a03341aa858c819b03341b080a4819b000c02382eb019a43c48ec838323760f043e340cd8006011c17580a506aa023414280cd01c61bc41d386630c8225f412880f50d761e5c34388c9115e03c444294210f8e110437b84eb15b903c608184eb0ded035e1298166819b0d8c052c003008e269405295670006092402340c3aace440a052c003008e174434f40998cee57c45c940479356011c001831104fa0264125800904610266188861b043501ae3de8435054d01363e187890f0d011e2b689ab01c500ee169824e804f19dc169824a800b000c169956712e1000e00191290076442c395802704a2001418784471dda0b7402391270c7601ac88d867f0f2e3dc47ea885910ae2124461868d0d0e124c0268c9080d7000c013803b000a0a64023d12922163bb416e84470e5609441468e4d02320d4c42b88c3014a490426f804d224a12bc8914005800644a401d910b0e56009c1288099008e030c22d81392b8a001403540c38242011e04c803b008e009a04cc003225200ec885872b004e0944148845b013204ac041806a81330114894910b0e565714a88806ba21644041628f7106822a841db404d89be4a5c89140038076000c2238027009a0a34035845b028a1d440cb8453012a10b410380c2809b009c01d8003088e01ac026845b040e4c2c14c8099026a114c0f386ab085a030e1058001252e1bfc5b58da712e6314204cc04d004e00ec14c86ab2616114c035845b040e042c001830f0002094406680d901860262066c69725a648b400f887c81330534285842d088e464472f917f1e1610fc4b7831d011e462c6d38c511b120ed424c8486809b01ac01d8003088e0c3c0138251009a0a3433f8095032e116c229814501e61d441448099063e3e847d18f911f3e19943cb863b10d6203a04cd2970dfe349a026c03b004e0a6401d8003061e114c04c804d0876388a026c0270076000c035810b088e116c04c8135009a079c128828f05760d4c42b88c3019a39ec2c89208819b02341158653014a08e41e940a58db6185436f404d888e194c12880a5009a08e204cc0cd0076000c013806b061e053406b80d9004e00ec001830f00d603340a680d70216094404c80c3851e0c9415d835110b220fc06180570bca0aba04cd1911cbe3e0404c919281af19b492b85392441026602a825106721aec04c40cd811201aa061cfa31c3a030c7d2406b8076000c223830f0336009c035845b08a6033438780d9032e079c33686cb051a1a8449b81f701d21dec3b3843f25a6110491682130016006c3ac817f11e61cac8ec8fa323760c7c1d88aa6819b00ec013806b08a6116c0018447061e094406b828d0cfe1ff43d180f3051203c404780cd021e3e441d88f89081657f2066c0270076000c035844701e20334013803b01ae114c22d8097812e16ca078c45b0ffe114a06bc03b004e01ac001844726160a643558551252e033437f874711063622066c55115c24a5c37f406b8076000c223830f0336009c035870f01b2065c0f3866d0d960a34329893703ee03a422d84530aba1ee44a287570eaa11044178213035e23cc39587d080d700ec001830f00d619fc078406b81ae01ac01d8003004e094406640f384a246448bf918f1f0203cc3cb863b00ae0d5c8c940cd88a6111c00080c501fe0a2408780cd1f423e443cb8daa81ff45fc8c78f0b0f2e14aa079c30f04a246448bf918f1f0219943cb863b00ae1a1c4648245273a0eb41d891772bbe102c00d837681e301ac0eb40d780d600ec013829908a6116c2208213012e035a05ccfa11f463e447ce87970a2d01ae01d8003088e0004013828d08b6114c03580b881d31e2c41640b9888e031405c859f03e613ac074874712de53540ba40e9888e03148c88e5f1e160c74774811b1b56369c628843f0b4e17f404740b98f1602e2062caf115de2b842d3843f23a21ef40478a7d156617ec2fe92930a16))))) (q (q (q (ReplayFast.packedGroup 6 0x3c2a08ec46308ca15ba08bc1171d29000e000800329e6495400180010d8e53cc15a82210afa009a088cf810222463208cc6c703a5045e78581171e79043e0099448821300341bb40f1823a043c7cf40d9886e0ad205ac0b501b246342718e7681b3046c08e8e5e816b3c2c2718e12816702240594003a842000a04ec25d016a442a01cd18b09b24632001c003043a000401c809d007e036422d81310afa009c0fd40d98072000c09b8453088209440aa956701b2068410e80010242042408980f1011a04646938d39019e212a09bc1550072000c04e803f0002196410e823502134744090818681e3442c89a9193231e45fc3608719026e023c8ca83b1254645da06cc09d1022000a04ec0390006000404e8175016a046406c810b032203c4084419185320eba06cc09d00720a6406c41878c02009a06cc039013a05d405a81a10006087400083af00620364220812082eb442c89a91931cbe463c12e871910a5046639087312409042605a8191021102d612e81a8813b068401c80030002027408580b502ea54fc08c80f1011a4b1c92b821d004e06fc29c80708233000c9c6800081e3061c390916905863d0a05ac09d0216068401c80012216464c05a8e5f01e23c2ca9f82511e8e21043f880790926558c33787c281e3027401c800300020ebc12880f10232269c8c641439cea38842b18e7e813b06dc00181b30072114c220956702aa09440d0821d00024b1c92b81bf0a160484089809d0e42050c0eb808e82430d040908861004e02320ebcab3185234e469a810f031a33445e441b7807206cc12881a1036d06fe3e185930b12087428084bf004e4c620dbd10b226a464c05a8e5f01e219a47a386c10232210c8c688730a9a13ac37e409d813a3d0a0d9c1a12a7d06be0a2845a835309dc72641a18002000c10e819ba3a20aac07f419186a6183c42c883f032244ac8b49205062a21d20cbcea71e76158c7a241919a0e117a0c3c12106a2216441f83a50586193a0bac25b04cd05ce37481fa82cf1d1c72f8f0b023646320aac0010006052e18480e282873d0c7768ef710a6384a078c0f1221504de8859193231e19a4493837c824302d448282c302410426785828f1dd900e600080030cb20c0401c8367028604dc1b082350012002c3e3844102124f540aa41438002000c01c836712ba0c041b083af24fe54fc3e387c31d0e11342c983ed0986052c09ec4cd0a9100e601c80ad889a1f1a01cc003007204f41458001015a115422081051d0e050a0aac8130f85050e4ae83010cb21bb43e186c52632164c40984c30aa102b60018039015a00044ae83010666044c05c80d6827b00e4000800306020da2056c00100060c04071403986c6000c00083012a51000e00180ad0f7e00e4095ce3b08b50486880832122d1044e4a28ab281e344d48c988531cbd00e605687bf0006094400080f105220a4c2298113088215dc1b586390072123408cc71f0e66464a089c341066211042bb829081e303c4056c00306c2000c1aa80ad011a1f1c07ac44d018502b6181800080730ccc927912521da458c9008f9f23ea475433486c11d5a015c056845d0072192c41e92a911561f641c182ad0ea605548db83eb1cd102e61de80b90bba4932062c7650bbd02e637686c50779000e00180c50f7e03d408980b901b1044e04480f5818a1efc001800101ea03641a0833108822184a988017004e465a081cca5011e323c607897711ce06340e589ef194103fe9bf87c281e303c400040f58002031407840f38caa5882078c0b30f7d031600180c506ce236406ccc7d18fe1f2ca108c80818b031428740cda1de3cfc1649164818b0d7404680010e8a000c46c8c7d15061d7c76d852918ed030e26a8ebe8007508412c953f00021ba4044800301c61efa05cc34102561c2205ad10b226a0cb48c940b38dd2038a058c26b221631bc8c740478e0604f488540278dd6115a002d2bf0f75000e3a182588003000c0238027000a02c400080d9032e079c14086530d6e14e415f9391061d000602380030002114c21d843f048650840588001008e114c21d88db0f7224ac3e18a0f0cba1e0c3b840018162001408580470002000c18780b50efa02e4128828104fe44bc99f87a308b604ac05940b9816a000c4af9420816b02c4023830f000a042c0138003016a0944140827f08b6082c103812b08a610ec187804500021ee43de875d0cba08e42fd808300f606dc27a91b516f102d6023800308a610fc3c340b38eda01ec0bd929502e2020c7f0900d1c4223ec7a840b1808e111c37980b301624b4c91694208163011c22386f3000a000c05a80b10006011c0138005088e1bcc05a80b30ce20a1c22d8453028210ec21f8187245a44642bc861d01b6019c35687c30b1208e425f40b19d16116a002c027008e00040018005061e111c05880b5050209fc22d845305ae11040748213267e031205ac9a529e6559c11940b181b2065c14089a480772bbc2ce88f713ae071c566843914f900160238003000a00ec0228453087e033201dc005008e00ec00140a5864e110a03ac4ef231e45fc13c8e5e80cb09a48618e5f04e2463a013c0890186009c0018065008e114c058830f016a08b405287510cee01d46858041095a156460487c1093d01d60018065008e030c013845301620c3c05a82bd04fe) (ReplayFast.packedGroup 6 0x19643fd403380660004023800300ae319c0c8803923a2302404780590162075c5498ca9194a326460785a70ee50166019803923a2000402380570cb20ebc0dd805928fe08da02bc0031812015c14e8001000619b4023956300ae00e48e8845b082a0a4202bc00300621f04019803923a213846048aaf008e000410e865903764e3402b8059020a201ca2783770aba4a2c3d780bb016e1c6a02cc34101e2044a02bc003000219643fd822b057a1b0c9c681bb043a00cc01c91d109c230245578251008e19b4ab18699051a1c34249848b0ed202d402c92df0226201c2e0806106ee05f44794039808e00cc00180010072319c0c88057016200c46548441087610fc607882b191d015e0008c67075e06ec8e88aaf1812023c22d820b00ae04c404e89831949015e1a0814d1a72346c5a38c2900d251a40d54039807200cc0238191052600040dd91d1155e30240478111068234e468d94b5185100e60238001000619b4ab180950522000400186c3155e19b438680472ac6133c9168c0924e2582415e8095092609440858033271a08ac0a6805700c2442c89a8e5f1e1601e405480290fda1fdc06a803925261da432d4061869e0484030808f06a6216442d87ef116201e403e87cd07c2446a030c7330e29015e000938d043a025424982510216180434c80f90ed24a4c46f957d00f605ec2c580570eba2b4c0b181c500ba3ffc96488a680bb05c40b78af880af4d4c41b8197069621643f780790285011e019800300021df4969804700ba015c030933f032202c463f8ca5164e323c64c8a930b52202c4508c0e80c31df4361866d0f561c348e884e10b7e122c326845b0f4a06dc3b6800f002e018496f405d808e1df4019800100061b0c89780f308a6116c3fd844109c2017414982910cda06cc27481b680bb00cc02384530882138421f800100061b0c079845b25a608749c681b711ce19b4385859f037d011e01980010006011c02b805d032202c46528c990bda4cfc59392f723a210b460788f51745017696986c30cda49c43d5870d0b7e1fe43df80db196e29c4abe4057a5a619641d781bb0ff64744604805d0322015c76c810318fe45bc1a0405d98124b4c361866d02061c32023d2d30d8603cc22987fb008e04ac14987bf052213a4336855b0cfe236c38682ff0a061ebc2c39344808f03cc3fd82bd0d86116c1058453087e11043be912f04a2042c969878d043a06ec94b8cb700f6011c0c887a30222023c3e695fd06821a0c45893b4808f05ec336804700ba1e7c64492be80bb4d4c41b831522c23f842b1916a808f05ec3c68601257e4d4c1a5885b11621f340e9873302e21e548fa4033800600cc2a684fb09ee1c2ca6a8551012e0004023812f0d86114c22d84410f8210ec02e80b103ce075c1a082b5245a002c00f80bd0f821bac90e8a0f0aba120c10985c103624ffa02ec0030066153427d870b29aa154404b80470002087432c83af03761fec1a081130c0203a490e803f00ba12e45724097806600040018047025e1544229845b012e0a62019c0010006011c09786c3028a1c342a4867325a2336c09a80b10146000400186c3028a1c3430d867325a2011c09785490a6a582466d81350162075c1a0922d001602fc05e8a0f09063024313801b06fe0bec8e886610a1601ec0bc87710352065c9a98731006504d600081bb035e0d0409a845a835f00040018145008e04bc2a48cdb035d05160008003008e04bc361870b09fa13dc27d8539028a077c058803103ce075c22087c1087610fc1a0922d056a004c00d801f017a116c105819f03e74874507855d199d077e0008003008e04bc0a284fd03760d040d7c1d7035e02720ebcc8118fe1f2c63e4145852619643fd83bf2aa504be361866d24ea558c38684bb09fa14e4148805983764e341a080e90225011e023805913461522051c12f1c46028a02cc059008e000c27e80030e164b4c00086c31812040c05881e70f461ebc10292be82071c2c361865903bd0166023933f08a6116c14c8441028a084a023d2d30002000c361864d0cda1c3427e805903ae24d425d84b71812077c02381e725ee10b460491d125a64d143b285ff0205079e1108341130d077e10e8237001a00441bb944f257e4a2a0ebc0590efa44bc2a8405980060004361866d0e1a13f433e92d30f1a142c08585390f5649c412882bd25fa4bdc8e88c09077601ec1058145085a0104a2a82912c160bd41a0817b0c024afc9a988370696216442d883f116201643e787cd1b4622ec44381d703be4d0c50841df83ae4d0c5a18bc119ba30920ebcd11168223fc5df415f82be0dda0e9cfeb0e6640220dfc453085a0004079811d01e20644986891d15de2b3453e808f225e14b442f41b78c6e4c343b29347042506ce07984850b86534400e80a7a57e27e201dc03b14d500ce8c78fa1014e00cc7d041a9994a303c64c8b27174617b42d4860502d61a8a0c8c1910e661cbc8c741a18eb648720c8d18d0e6247f20c3c98f0a45055e00080e900d65854922918080c318e408e85030bba178400287bb001e017403041179cb20b24721411188b604c414c40f1822e03c408840578162027401f82368067449c8fb91b92016085c02b95ed08ba00cc0ab87e082eb1ce439a829282ab45941618f3e826f022407141219dda0c5477b40398072)) (q (ReplayFast.packedGroup 6 0x2c2c0bd93e70dea05bc5f6806f08d2381c2588ea880832bfc23484b528861b4c5818571161100ee1f2816f1d4900d652f94b514b900ce3ae876d13ae2472016c3db17010016708824d1cad000e0298a28800300040168003043e1694002800300663024016835500060014000806300b100ce6b0804c805b000c002806308a600b421f8970805b10fca14400580060014016828307e20132016c003000a00b47fb8677009900b60168005000609fc14387c32ace19e4b03402d800a000c13f828718120a72002c001000a000c10f85a5005a000400286e9006a000c01991971812091a019c02d00020014374808d0006013404c9529295100b60028003043e00042d28001000a000c10f819b0002001437480030e6a0a6c60489a92751001600280870005001601a8001005a0c0c016803300020bec00280350006087c2be80a5012e044a019c001005a0bec00280350006302401889c1275200cc8cb8309053500ce9d4806700121b0c33b87c1043e1934ab182810ab612a424086ed00d60af4089805123c100b6001802d04fa015a016c005006a000c10f800101d2044c557802d0afa029401388d2805b00040018005006a03a46048aaf005a27040188113043e1b0c33b870d0f824ea412180090032019c3df8659289e116c2ae87690b3200cc01d9179032213048f093c715b100ee8e885510b82084a019c05d231d00b63388281049e1efc009847c800b00d4000802d0dd2038c0028001005a1ba4001821f11ce1b8401a80330e861ce43a2880901ae24742be826324d601d45458a890a0e0ff45464033800a000401680030066092c33b807280671ba4004801302e606b43df4005800200b4374803501c60004001802d043e169401686a70002000c10f8005023a1d3c33b8082800b00b435380010dd2000c10f88e70e1e00d439b80050cf603a4128808d008208342b08060805b00d4000802d0066157c0008003006a00b4019803b008e0ebc032815703222a4a023d6152c2246042ac95d52a5500ce016803500024e3401983ff053500ce00080f3006a000c10f8671050a1aac229845b0aa2047422080950d8606da016c001006600d4001803b008e012c1b486eb043e0474371930d0f5200b42c2867712d9012e06b81910095011e00180350066011c01dcc09220500ce01a8003000200cc01d835504fa0234023811d01ae131403e80cd1db6016c3979252808f268c2a8403b8002000c01a80330f461db43ae845301d2247402381910075011e3d1876d00825852019c0f3043e19c414282810d56114c3df86c70782154408e8047006501d6079857480e715f4039404b80ea2a4a002c74f0afa1b94370804b000a4da42c385bf08f6083204bc06b004e02e204ac57d000600043268671006a087c0db86e301c5021e4af804c81071b840164035810600d4026800280fb087c36382ef035a158405e807c8107000c01a895e80fb03cc3d1930d0f5e244c3d4403586c200d202dc1171c2500d602d803511ca01ce001821f01fe0002030c083014a055403080730f2e200c31f868d0d0e126c3318e7c80c3018479d4073a3b63ca4683915280c347ec683916080bf00bc239405b800200d402d800280bb3e8418c916480b71c1c39b87350cee1b0c472821f0dca1ba43219365005a13fc046858d0aba016c9c69181053a0a6c0e683950122171202dd4a904fe053201ac001000600d43e18679043e15f4013808d0b261624ab394f311a6093c004801301ca017ca54814d0cb20a0498c86ed010e04f2028c9530cee09449d4829d00a2017cab1849300b900d600180010d8619dc01887c118124ea4004801900ce016c02f821f0e1a00540288013155e090c8e889c104a2042c22d820b03aa01849c68aa302820a7415e921d0ab6558c2408769092601ec9c4803512a6478402ed0d500e500d601a805d03a63fac8038fc71a4e11ac9d640618f7e053432c853909ee07cc3fd405b955e302410f802d257e4704aee928a80b316d41274047a61a4afc0d04033818a4afc4aa402da57e1e8a001c00300661c1c023802d00020164a7680af00124f2a016c003000200cc39a873900b602c402382fb00b21c1c39b870f068201845418c7d18f214748c68f9f23fa0494016912480c3016c001800102ea00ca02dc001008e01640a5404780b2000c019870700021ce403e80610f7e016c000800300661ce403087bf0e6a02c439b80f10526011a030c001006601f401f806080fb0164019800100061cdc2a387070e6a1ce436180b5013a01f414a87bf120e011c28f91a90dce2a02023c003006601643838a8d1522000439b87350e721b0c278870f057a35dc023407d8002000c019873700b2151c383821d0cb213fc03e8441020901f60008659000600cc39c8735013a1cdc05a80590d8601f4541834105ea2a7203ec0330002000c39a87390531018637480fa80b302240194047a31a3e7c8fe8ccd224900162ee8004807326246cc8da70a1a36ca019c047006600c42268039117a0da201cc033008e0d5407180390066015e1aa808d000200c4557941101e900e60198355000200e400140478002000c019804706b60d84361803109e2113402b812d027624fc02c84cb03ad0166000835b01e61fea02bc033006211340008003008e0d6c04686c309e2030a023c35b0073) (q (ReplayFast.packedGroup 6 0x19620f8d1480c701bc01980cb00ae071c010807b0bde018c07580dd00ca02aa037c03300de01ea032c433083a0192055c5291ae1015e557803300f647444f2807b0066015c301806f011a10ac05b406f8196108c4114057804200cc02b807a80c715ec6944057a3a213ca01ec02100f62abc6048031085a00f43e5808f00ae071c9cd9417104d015e8e880db017500f6018842d18122abc010803300f6015c06a803d0a6601bc047403d8b3a368c24388b7031a36d401e4057955e008403d91d1017603e462e40218066042c03d860301ae0084213805702e203c4374842906ba0f8c3ae8063016a078a031c6e905d20ac429e801129f602aa02bc60323a2035c019810b00f6084c0bd8171030a015a010c07b02e2180c8e880d70066042c010800101e2107c374835d0f721d740f1850b0a5e147427088a30e9a27cc0578d648043035c05c85c3091e01ec0b880330216080c215819501621d6444784a700c602344e3802112720acc9e8936512a103c607a800081af2abc03d81710066167460492f7085a035c05c8a070eba078c4e78533031a023a06bc07b0066035c3ae8a070171035e0b8859d23a2275c0f18533188502e603d81710066042c8e88603042605ec031842b2aa625d2031c10b00ad00f6a038d0e80672abc03d859d00c600cc01e8c09017202240188acf156e10b406b40b980c647441558c0900f600cc01e859d0efa4d6c044891515522adc56385fd0a2a1e84561403da3a2022453b403380c601ec2ce8033007a02246048031085a2204560806f82e2044201ec03300c601ec2ce91d10112220453f403380de170c031807b0b3a180c044841f006602e4000934727d2080ca0a803d285d01be0bd806300f616748e886030112084c044818502e200cc4eb8fb327d21e8c1ce928f1f51018e03d859d23a2180c604806f00c600c421680bb01aa551c06bc18d0ec6273a06ac1c7006210b46048d4502e2035c9cd40bb98861f2c622406380de302403d859d25ee10b406a8063011e17ac0c6864916b9018e0e392f7085a1df4604859d00c6281c3ae88f7139e108c0c6808d2c122ada031c1c70b3a47440b885eb1696018c59f818d273644bc2fe81e9139e20a458f87330e5e0e641d1884501750356a10806f181201ec8e88603188629dc61680f1140e170c2e4933f01aa582407ac423011903c68e88b1303160f649fa8527187501be604807b23a201bc04780f101b6500c21880f481b70ea462e406f81b6302403d86030f9603c407c8031085a05c420f800103d225ac215818d011a2b04687829f067e01ba07cc7cb18124744301886502e2107c0008c2b12d610ac0468087053e0cfc7ed8e85226103c606d8a070eba1dbc03d40db981201ec0bd80db01e205c404780ff031a10c408140f198121f2c089803101e210b407c4113a3a22c641e88c3881b705ec604807b25ee10b406d8171011e03fc088c18d0207107c0f440ffa3a20f4458b40dba5ee10b406d80f101f3500c07ac827103a21bc41240f18c0602dc216841b12d610ac10187e5011a56f40b8833f1f5d036e30180db016e47444b5842b040602340b883d11f5e0cfc58740db981247443018b1102e2107c47f80010e6625ac1018fae81af53746b840d5a58e082c40292fd037200040e0854f2b9625ac3d8818f011a549c16540bb847609ea05cc41f0d4a07242f7859d13ae05c496d875d103e20749c292d91172164c2b38da308ce142c25e40ab81560c4a012c363031100560048015004902de20f8000816b142c26340b1a7d21a9c1b196070cba4a744f08009049e4c2a057c7050e020a9a051c423000101f616e807c813b11fc2584003822a000a01cc187007102660858530812f20d494b409580764bd2012c02502ed021e55781a4810b172424840838236240203ec8ed0eed01d612881f880df082c820806f045244640a8913680e70af435f85c7062d01be15e904111a627a2035c6511601019e225844913e9018e57e8b5516ba2cfc5898947169501765ae87cb16bd00ee031805d0076019c10883c300f617e4213842b10a225ac4d989a1100214d40bd854f0f6e05c44cc94ab0cba529c38640678bf2109c215820312d626cc30689a10b0a552c0c4405d80ba26ca032c1c725b64ae40c1405d80ba018e2dd92f708964af202ec03b00ba034401d82bd084e214410193b1011225ac9db89a10e6e038c03d817b0a9e05c44e98e9e80bb00ec604805d00c6354421388511ae2250c5b6406380763024ab4841b10a2080c9d8808900624d8c9db89a10a1610b422c807b0dde018c47a8b6480c7071c45481c70196244455694c515a10176604932b057a314c6178c2507b6109c10193b1011225ac4d0873701c60694460403b807608441e185f9085602244d092cb100214d43db94ab0e1a186ca5340478396021201dc9b3007617e410193b724a2011c536403b80ba0af4071932b18122abc10193b700f61d8c01d8a9b019e16b452a8a5d00830a7cb12403b90a2080c9db817b0bf24f9c46b807b2762142c01d804080c3002401f93a9053101764ab895900ba4ef45fb405da65630245c38bd1155e52d45ef40518bea03440284059a70e01ea02bc0e30a860232028c6d303c10136a1e92230f45012e2d7816b07ca1c92023c85117ee042c21585f904064ec40718bb900f6) (ReplayFast.packedGroup 6 0x113c4a84075802e02343dc929f05b501be65b802080d701cc50682f90d7d01a603482e105be3b22034ceb305ca40a2033c017089227a4033405d8112009202bc2c11d3e158c77d404d85b20b347ed8563227100d62b085e6804f13544f180c2802f005c044801725fa081cb048057006a009c215835b009a33b4081806b00ae017400b960907ba01bc03d404d809a01a2037c35b085601ba026c05700ba005cb0483dd00f60d6c2158453085a4bf41038035004e2abc3be912f009a01d42f58c35189e312c1ec818b247d01d60bd8b5b123e05c420f900680d3005c1ad806919da4bf41038057006a009c215806b00ae017403495d500f610ac00b9609004e00d41ad8ced020601be229842d0bd501a6557806880d702dc6204069802e0d6c215805d08a610b497e82072c12015c01a802707ba01ec05b80cb19190176604801708564bf41039609006a000402b8027155e107c06f80d480af00d4013842b002e0d6c55780012c124bf4229820717c62c1c2168b8d039643f4413868f00ae02c4308839911d62fca02bcc09016900d600b821125f9009e01a91d10042180c215801706b6009c557845307ba10b4000841f181202ec63281c700ba4e6a01acc09004e00d4058842b11ce05ec00b835b08a610b497e820700ae01a40b7806b011e2e3c9848be480d705bc301842b0002005c1ad8453085a4bf4103806f00ea01ac5c385bf135e2e12037c16f002e10ac1ad806b0b7e01ba03ac16f03964c1c1cc940e80df2f7c4d78bdc80d74d14078875d11e61cccae640698c062bcc57d8afd031a072c03589ee80af4b4c01ac02718124744557803500ae2c2a01ac603006a1f2c3cc405797222f9c5e58bf700ae56e2013d609002d008e006802302ba066200bc027002e0d740574017a3a2005a016c0990a5a2b5c4968aee802f005c01392cb0062113408840179356009c6048cb700f61df4a108aaf0856000422d806f0426170c3ac85c9140e4cfc25380170eba19f4963810b0bb61ebc24f802d00d21aac2a8809909c2513c055807f00ea0f3c07680ef171101d67ca8f8b07623dd2034c02728422abc21582e910ce1b2c91e402d822a240c52a944f005901965378a5703a22902025c8f10f1e2292023d17f0f2e463a01acb8f0f962e32016ca5f14d6296c531804714c9009e4d5804b006a10ac229842d005a116c10485f910a201a43ae8aaf1812533410287bd09ea57f4037802700ca23cc03a809d00f628840e885a30992042204ec06f004e1bac2fc85590b624e1c3b485d7113a11e490e809d0f7e4b1c33b829910e101d65a48b790686294a025c42b005a17e4a66802d006a01a4557842b08a610b422d82090bf2214460482050f7a57f4037802700ca01d4479804b017205ac1f28ff11ffe32c420f8343184502e658b8343161d012e0259499068603fca5a8b3e80eb3024229842d00ea28fc53b80f914e901d60258a47296a292201ac42b005a116c10485f910a201a43ae8aaf1812533410287bd2bfa01bc013806511e623a401a88f300ea035c3cc882906861cc445a8af90f362eea032c17b1296056c9c384d1141d00b64d5842b00ca01bc374800100d21d748e88aaf1812533415586432bfa17a403d94ab247a1974540935b005a02ae0108115083e05c46208d6d03de35d2016c105005a29b45c88c050b3a02aa016c1050b4200d40558b8116fe2e0c0168513171102ae06b80ed104e1a3c2b4839707163e1a01ac03514a90196215845b000201a43ae91d1155e302410995fd0156045c03d800100ca008420f8c651afe03746204065816a01940f18da302ca22dc4798db501ae01d65bf8343171d01a621592f5085600043dc86e30dd61ba403a806f155e01a4314863103ee258c20f8a0480eb302421587b906022abc0754069981210ac28886cd141e474421587b90dd20004557811700de116c10984530f76176c08985e90dd61b8c5408027085a03ac949830900d21d6c0d08017289e19d433b854d036201d4260829907ea02641fb8f83019101a6949811700f63a14aee80b90b2a0a642a8809900d2036c05a841f02e236046bf8d6d286635a205acc05115a02d45f140db80f6008445680db07b6282208bc7ad022b008420f8aca82271bac3718a81004e1ba496386ad03421c342e0815f26f504462dd85f90856508404a87bd040a22fc037866d121d042e21587bd040a4872084ca7713ae2952081cb07016e2d6a07fca4715f62d343bc8b3c815700c42268aaf085602aa06ecd1903b635b2055c5590bf616dc3b481070f7a081405584790dc613a45408637004e4b1c06e409990d2026200bc01710c2049a04cc0991b3214946d340f9883e1762078c3792bfa483a075c1c31d0a1f2206fcd4107b6360206ec6770cea06c414c40db97222fb447c80d781ae155ca018bbc81af2f34a038bba81ab31046c08b5b0b5e530cac7405d90524c3c4df805c81973504620907916b502e60848684816b52d45c640b18856239c03d40af88561ba403786932c1902ae21585590bf616dc23c87bd113a0c2a037c01d001e037c27440658a5214cc5fa40638c3e0dea02bcc070a4e2fda019cca7174a00865578057038e00f4010803300f616742f7860300c6023421586e906ba00043dc875d2b8652ac91e821d0cba00c49ab842d1b5201940758ce303d5)))) (q (q (ReplayFast.packedGroup 6 0xb840498e7104aa394a049c26d04ae447a022c0110132011413090e500fa0b3c04990ae808b004485482e5059e0114049909c8133004472382e5059e011471e8093844251d2045c581109901a602282e11c3209b479940459c163b3c1308ed6802b01140118091011221446048017011a000420e8251155e54fc3c3801518c9011604882510416005c0468069008a54a41ba868080d3005c1288091046a19642f94039802e023416682df216e379c08c4023811604ec048820b002e023401183f900d1008e00880910112005c31794b70b6a008c362888b0d99008e128808b002e02242da8ff7296e18bc4ae81470b7a082c04884550266024c09d80990caa008ca08840b0385008e00880910a22022c0a385bd0416115409980930276022400b808d1db6030401c8c610a06063c2c38593037a008c21d90950385026600b808d03ea472428280391db5024604480068117082c22d8251002e2804044802080ff005c4e5407d85c20b9476b406980d2064a039c8c100e20b141688960803f007c038838500fa3f6a038c9df1de5007e4e982c505a20e1478340078406008400f8427002e02344868006803f109c1018021002e01c4a4e822f253e007c2b58073089209f41e6890d020101ce00b808d121a0142038c021003e01c42138017009e30242374071884e005c00f8021009201c40728985242202344b582b700dd01c64e381cf129501be03888c080a32304037838500a1013e0278073235a0e4c8f64073809e0e7c1c291ce80e301bc1c391a31e9e0b0c8b9406fa2f63c94161914e80a3274c7f1404fa0263fec1c390028043109c0278021002e26ec6048376809f008400b9397003e005c028808c8043007c00b808d0042013c028c07f0595013e010801f002e02344b591cd0d360e144cc814928d64a22010c0170692008400b801f011a11243d9806f00e2013c88c8017011a08fc02881ec809f005c046844900de49dc17b804f136101c600b92771bca26c2037c06f05ee01c403982e3111a3c22039d17b07064612038c2d5139101be1e2838e80a30e14100404f9bca22246e54021803e57a400b85cb138e0aca00fc017084e1ed43d8801f0d8e06ec2b292770b8e1bb448982b9020e16aa00fc017084e52dc00f8203002e1ec43da8c0912d60de401083072c6a03ea010c017011a172c028892512c9007e00b8427296e007c6048378803f30248e88021003e005c04687b10f6a109c03880d100de25ac02740718076005c0468b8d17c62c1c5eb836d08620f648d3914508920ee48ba406fa71a0c1c037807b02e20792027c017011a172c98280508043005c21380210cb203ec37687fb001600348e887b503aa55cc21240218042109c00b94b718120de43d8804f0b56171a027c04f084e005ca5b8c0906f202343d88070809f00842138017296e30241bc87b10292172a010c011002e080c3d887b5001e0084273804f00e6038c3648c6280e7005c3da87b10042139c23b86c700de109ca5b8c0906f2005c046807192d601460a9808a8043005c0108427296e30241bc8203007601443e583dd115a2c2c0c08be680a330245f2808f03022c22010cc09003e005c04687b10f6a109c368841b01a200848e88051011e149c0388c2d039223fc588857302b2059423388172a4101c606885ed038e560c410881d112622e4272860508ce166c9234051802e1ed43d8802100de007c21394b718120de403880310a4e474400b808d083610b4224895b0b960cfc0b2846d184607241b6952100a2206c2e980fc80e3474420d8031085a172c0b2807108da310a038d1d1002e02340e4836d2a42206c6da886d28060fec14f8c2880df0c1cad0401f92d601c4213803b003e01bc6048d4c80df080c3da8017011a30240108d3b0ab201bc8d98d05034e354200fc071002e1ec421394b70076106c1d68379003e369c6b7802123a20f44628807316d5007e00f836d007635b41018017011a01bc6898d71067e0f6c82a401f84061ec43da8017011a00ec00f8d6d0042414c1a387cb191635c4975925a803f00ec0488017011a234c00f8d248123005c04687b50042156403791b30f96007c6944073831a10c4251857280e3005c21394b717ea2f7c604837917a20db44b58bdf002e02344698bc1003f0cfc14f9130803b1d141884019844208742748792801f003c1018427002e02344b5821d003a2714039401587ae0cea007c031043a088c007844d0386007c00b808d0002005400c898a802b088410e8223002a437a00fc6330c464b2c9db8770802b088410e80148033003c226822306c2077200ac381071242bc1668ed6801f003c00b808d0442087431782da801f00540008089002e0234110821d001e007400c8381071242bc16682cf1dae4f2c87240198112005c0468221043a003c00e8223112100560448017011a088410e85f913160c44a54844d2671004e048960b0416005c1b081290122004c00c8579049e186c3eb40138022004c00a40198532572c1484011802217ec10240118022474415540118022287c31686310c6a18a431080188023188431486350c6218b400880198cce07da008c09900e21184008801f003228dc51885f92af6284c2348963002e0234400885101c20344491809b12f2250204cc62d0c6218d431486210c0607dc01e896280ff) (q (ReplayFast.packedGroup 6 0x47641688f28807300f4013402b80da225200ec0170062113400e89a0803f1134018401d81aa195404a4019807624c2001c0030076116c1b1803d0006005c01d93172762154c00c801d0f7d006695e85710bf200ec07580bf0192032c05e8912802b3bd478482c11e51000e01c8015002e0064001801f017e03dc05e85f91226182a001c01900b24e1c01c80150422005c2a98209041e00ec3df929300421cd405a8003007e2374020918d22fe462c0158e5e80830b0c8a9916122c639641398082807f1efc00b8021016a059c7948f0b1e763d0c77b8f3d1c261e441398497063601943548aaa8007084400b8553007600e43df8021016a005439a8019270e4a4c02c84530412083c022803f00060b0477a8efb1dfa1e44139811f142e019405586a900ae0142001c03b0f7e02d402292930f1a3bc442e8f091e2e3c4424b8791143a2b4c082806b07e6000c748859f024655bc20c8b54807f0b6416688dd227244ec899802b87ce020a010c02100b60b64166804d0f2e44ca010c04710960b0c6419164803300e400a803b08a6084400b85530412083c30385410a761d0439b859f00321efc94b80e500f60084015875d015600fc052884b05ce02142d681cb184900fe2a9805b00fa237404f80568057036402582d900b5008601d80390422005c2a9820f08a6005430385410a761d0400c87bf086e00842f1802b083203f40498304804300ec01c8453086e083c3c68211002e154c00a86070a8214ec3a080190f7e4a5c072807b0b3e1cdc3048209004200fc04f809b271201043ae80930832071403e80a51096021646e85ad236a2f0203ec55300b60b6416688dd21f63f6c7bc914102da0f7a02dc05b1e120b0477a405b80b61e5c021c2c11e25008600b855300761efc2298437252e039403d802100120034024819f008253d43ae829903fe010a010c03b01861efa00cc553007602fc07b80bb021e103c2ac8cc3003200846e887971ba9008616c88dd122e37f200cc5531ba6246446e40158076084400b8553061e00543a587510d96181c44f86d4802b084400b85530076111c187801f017e006403e86070042194c00b808501ea02f434a801480fb005c3a694b3016100e6070803880db01f479982df21c9016e3cb8efe80730d8c10880170aa6083c01d85f926c600f4075831100b600e403687971dba0b1c77f406d9dea0b1c76b4039802e00e416f82cd0f2e42ba02dc0a10aa6098c066805b00da1ad2075c5f9002e00ec076889f125e03e2070c03b0e8624c206cd20723ae1e3c8ee40cb8d8e0212031c7270bee003403140c9913e100c22340218c4a18ac010407580ea0c3a060c0d9002d023604682f0810f076400b4085810a005a028c91d149a11a4525402180421ef201ac30f018252a200fc53b002e032c07585870c15002e00f80c90016038405587b1010e00d4028408781321114049401f803e03240058035880a226a00fc6d1006a0384055865d003e109c04c403581c21ec44608107010e00d2083cdd1137a380a01ac7b30069021e3d880c90016041c2048086820f03844604105815602d44ce40f18f6e17ec0784103a2b247ac1688f30820318ec33282650d1103fe4ea91a305a23c6207ecdff058237f207dc0fb23a22c5a07dcc09011e005c557803116ba2d1c216841d06da1e9a019c2bd0065023615e88c4806b0af401a4017802e023207cc2bd0231036615e80d8818b0af406240f7857a06b207ac2bd153903c615e814881df0af455140ed857a293a075c2bd153d03a615e85b481cb0af42ea40e3857a572a070c2bd253d037e15e898481bb0af44dd40db857a238206bc2bd11dd035615e87fa81a30af494d40cb857a1582064c2bd2935030e15e80fa81830af4a9a40bb857a234a05cc2bd296d02de15e9464816b0af487040b1857a153a057c2bd2a5102ae15e949c814f0af43eb409d857a498a04cc2bd0ad5024e15e92a281230af494e408b85fa0232043c2bd0565021615e82b68103005c07a406d9276034449e406b80d63c1c1608ef280d70b64166913080af015c022c04505b20b04706405780d60b64166805680d726741608ef503463a7a034c7971951015e89981a31fb5013678982cd2279011670782cd1ca9010e03d8017011a0194074804305b20b3437a88dd019e3214899404380860cf4160806d1c19010e4ce83cb1e1d00f601e80171011010650e804126a6065c1618fe10ac64582020c04d00ae1b7201ec427040625ac01e8017011a54a41919137094100f61018017011a109c011806a8067234c3db4023802e04dc00340118022029a010c01126c9005600893248027302400a83610025005600a8851004600846048c868043005c0468015011221440118ca518fa0cfc5d0802100f60eb45578c8d08420a7c1b68001075225ac01980870b8603c489840238112008401e801518122e5c5d188510416005c4478023084e2e643e5836d0066170c0788017011a25ac5038b95010e1ec48e64023802e082c4478c0903ba25fc2aa83a0804321440448023002e073c00b808d0846008400040238022082c00780f7002a005c0468b7b18122e5c5578cb717322e540208ba4802b005c0468023002a082c2e1808103724e3c12882470382063ca0a808b012224fc0428093008a010c03482e521ca42a41308e468127) (ReplayFast.packedGroup 5 0x3400291e7093600a422e863f001247b447e80ab04a209f4801911f00aa006c41e80c710f205a402f401b80aa199410c883b10ea0eb41518093235a00661b783712745002616691d9001a479c31f875d0032036c2fb87272006013c30d8009006e018c43b83ad048a20ec125911e8033126c22e821904a209f488f8665002a1a2c3b1876100be21dc1228619054621d200ac49b1196234443c87f1176a033c03c4011807617e400187bc801f006400785bb0efa1ea40ce9421258e1b0c008400d8fba022a001c01b003e006c10180210006007402080170f7e00d432c8091001a0054012802711ba05bc03d876918120dec47982c3228e0e148a940278036083c00040259fc20b0c7f540218036000c00e80410422005c10180350002005616c82cd002a0e5c7ed401585b20b348994003802e009c01080030e721cd401e8c0900c2030a001c01b0406302400b8041003a00940018027002a005c0268093070201aa001c0250082007400b801b005a0944010870f004e3c2c7a180010c06084400180330e82150401892971e7618fc3f188cf11621f4a019c003002e1d3ca7280590d4e02d404b816711323cea018ceff00863cfa016c03d004d00960128021802e011c013802d002e03a401e80d5237e001c00e801b008200c422687dd0072000402280210066028c603404584a21ae405a8281008a012c02882c11e063b94190827480a33bc478b88531dcd012e00a804b009b0e6450e404b809a373c00a87af015626d4212840d013100e600b844d002a0844104820f012a03943ae80ab00f62b4c01c956303fa012c4da804d8e423c0c39082c11e85012e00b80b50156113400a80fb2ace041402b808f0b3e0c9c1f08d388073005c010803301f6301c0e88c5c806700cc01c82c11e7e1c747a140399e061c7477f40339e261c6478b402d8cb2009e00e801b0082080c00f87be804b006c39c80ac803b1b1c043401b802e00743638025237e001c0dd80b908aa195436380c10196006c1bd8027263e17ec4e38ef8804f02ec00b4025803a005c01287b10f6a109c0194025803a4b5c22d84552822102c0ee401d803a022400b8025004e010401c8016804f25ac013804100fd009e00b801d00ba02ba00ec027000e007422d4027802e03a40038041004e196401e80d50fba50843e1845b0d5e16244ae83612c264ffc01681611d89009e0038017004e010600b80410aa604e409d802308b501069c68c0905f6005c026804b0166008c077845b01ae290c0748579049602dc073804103fe01a2026c0170aa6008c1b0813f0a35012e00b80b3008f03cc06a94208083049439780e6807f))) (q (ReplayFast.packedGroup 4 0x3141bc8bcd15fa05ec0b783d91ffe3fc41c68c6923a22e0a003c007001b00349f4801d001a0d8c353801700061d2c0588074801b2e646048bcd002e022452f8345007a005c11383d72182000c006401d86c6005c101889b00161ec40334015809e005416e801b803a07c2004c00b1182002400d4015802a079200ec01d073e0e148be401d9fde0e1c7f3401b81fe0e7c4e98fda803323040378961058a27640384015802a3c9c1c28f36802b0e7c1c98f1a8013002c004801913a60b1400a8f4e8033002c00489d51d3e00561cf88c080130b0c16e9173002a3f8c071917100120e1c8a7815d13ee01243ee84a502fe06d49234015873e456a006c36712d6154c0154005829e040c4608009001a001457480151dea0b3c794401585a20b948a9400d80120034460814f005e126c00a801905a211c487f887f04fa1fcc06d85f71fbe186c1528f7b021a014c069816b00ed0066775827d0bee1c9c30d9154802b0024006802f08ba18ec0a782170cca01541e3801b10760eb400a8ef5059e1af419482a11e523cac04e80191e350056004800d04ca126c00a872302010036460814f003a0b441729157001a454a00ec8c1029e3cb477a800d059e00fa00dc843116620f443c849b176a1b4c08040099182053c8ad8f3304320b3405491d915d2) (q (ReplayFast.packedGroup 3 0x2abc0018001000a020400340058006000420e80168007000c00b896b0026002c0078009014e038c30f800d000a037c222920c801b25ac0098009001603c2004c96b0026002c0078009001a302400980d10c3e03741bd4013802e008c4b582030d7e003e00b896b13d50036007804e8013002c00a800d001100160378073000a00641c382dd01fd003e00d82c513b90036203808c800f003452f8bbd000e2f9c0088be30b4e30245e691d117061dcc5ef400d800e2f9c0088be301125452003c007001a2f940078be318122f34473807b003a004c8e88a5f170614cca758bbc803b001c473807b001e2f8c604800d002e) (ReplayFast.packedGroup 0 0x22)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36818 : (runProg 6 (evenMask 217) (s36818,get4 s36818 0) p36818).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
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
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [40] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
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
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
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
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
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
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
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
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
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
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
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
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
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
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  intro h16 h26 h64 h78 h87 h90 h92 h96 h102 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u32 := (R u96 Z1625 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u126 (R u109 Z3134 109) 126) 127)
  have u62 := (R u126 Z3158 126)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s36818 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3385,(R Z7251 u92 92),(R u1 Z3 1)⟩,⟨(R Z776 u111 111),Z4536,Z7784,(R Z776 u111 111)⟩,⟨Z1490,(R Z5180 u78 78),Z1490,Z1490⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6550 u92 92),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z172,Z3649,(R Z7363 u16 16),Z172⟩,⟨Z1019,Z4784,Z1019,Z1019⟩,⟨Z1781,(R Z5337 u87 87),Z1781,Z1781⟩,⟨Z2646,Z6857,Z2646,Z2646⟩⟩,⟨⟨Z348,Z3976,Z7492,Z348⟩,⟨Z1134,(R (R Z4913 u78 78) u102 102),Z1134,Z1134⟩,⟨(R Z2043 u111 111),Z5503,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2816,Z6967,Z2816,Z2816⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),Z4240,(R Z7644 u92 92),(R (R Z511 u78 78) u90 90)⟩,⟨(R u26 Z1308 26),(R Z5061 u78 78),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u43 Z2224 43),Z5744,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u107 Z3035 107),Z7109,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3455,(R Z7299 u16 16),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4640 u102 102),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1527,Z5219,Z1527,Z1527⟩,⟨(R u113 Z2509 113),Z6755,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z192,Z3708,Z7400,Z192⟩,⟨Z1045,Z4807,Z1045,Z1045⟩,⟨Z1859,Z5404,Z1859,Z1859⟩,⟨Z2669,Z6905,Z2669,Z2669⟩⟩,⟨⟨(R Z375 u16 16),Z4032,Z7531,(R Z375 u16 16)⟩,⟨Z1155,Z4943,Z1155,Z1155⟩,⟨Z2060,(R Z5553 u87 87),Z2060,Z2060⟩,⟨(R u64 Z2849 64),Z6986,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z565,(R Z4314 u87 87),Z7682,Z565⟩,⟨(R u26 Z1324 26),(R Z5083 u78 78),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u43 Z2245 43),(R Z5823 u102 102),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R Z3099 u128 128),Z7140,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3505,(R Z7320 u16 16),(R u65 Z65 65)⟩,⟨Z959,Z4735,Z959,Z959⟩,⟨(R u127 (R u96 Z1608 96) 127),Z5263,(R u127 (R u96 Z1608 96) 127),(R u127 (R u96 Z1608 96) 127)⟩,⟨(R u49 Z2526 49),(R Z6783 u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z244,Z3764,(R Z7424 u92 92),Z244⟩,⟨Z1097,Z4846,Z1097,Z1097⟩,⟨Z1886,(R Z5446 u102 102),Z1886,Z1886⟩,⟨(R u49 Z2694 49),(R Z6924 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z394,Z4108,Z7575,Z394⟩,⟨Z1207,(R Z4970 u87 87),Z1207,Z1207⟩,⟨Z2092,Z5658,Z2092,Z2092⟩,⟨Z2878,Z7005,Z2878,Z2878⟩⟩,⟨⟨(R Z616 u92 92),(R Z4374 u87 87),Z7705,(R Z616 u92 92)⟩,⟨Z1397,(R (R (R Z5107 u78 78) u87 87) u102 102),Z1397,Z1397⟩,⟨(R u107 Z2277 107),Z5994,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u127 Z3255 127),Z7190,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3570,(R Z7341 u16 16),(R u65 Z118 65)⟩,⟨Z997,(R Z4759 u78 78),Z997,Z997⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5315,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2575,Z6823,Z2575,Z2575⟩⟩,⟨⟨(R Z296 u102 102),Z3820,(R Z7447 u92 92),(R Z296 u102 102)⟩,⟨Z1113,(R Z4879 u102 102),Z1113,Z1113⟩,⟨Z1964,Z5476,Z1964,Z1964⟩,⟨(R u126 Z2762 126),Z6943,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4172 u78 78),Z7598,(R u65 Z449 65)⟩,⟨(R u96 Z1244 96),Z5023,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2155,Z5699,Z2155,Z2155⟩,⟨(R u26 Z2950 26),(R Z7062 u16 16),(R u26 Z2950 26),(R u26 Z2950 26)⟩⟩,⟨⟨Z696,Z4492,(R Z7744 u92 92),Z696⟩,⟨Z1423,(R Z5142 u78 78),Z1423,Z1423⟩,⟨(R u109 Z2322 109),(R Z6246 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3325,Z7218,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3394,Z7259,(R u65 Z19 65)⟩,⟨(R u96 Z813 96),Z4544,Z7791,(R u96 Z813 96)⟩,⟨Z1500,Z5193,Z1500,Z1500⟩,⟨Z2479,(R Z6715 u16 16),Z2479,Z2479⟩⟩,⟨⟨Z178,Z3656,(R Z7368 u16 16),Z178⟩,⟨Z1027,Z4790,Z1027,Z1027⟩,⟨Z1807,Z5359,Z1807,Z1807⟩,⟨Z2651,Z6871,Z2651,Z2651⟩⟩,⟨⟨(R Z352 u87 87),Z3988,(R Z7502 u92 92),(R Z352 u87 87)⟩,⟨Z1140,(R Z4917 u78 78),Z1140,Z1140⟩,⟨(R Z2048 u111 111),(R Z5526 u87 87),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u127 Z2827 127),(R Z6972 u92 92),(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨(R u43 Z521 43),(R Z4260 u87 87),Z7652,(R u43 Z521 43)⟩,⟨(R u26 Z1312 26),(R Z5066 u78 78),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u107 Z2229 107),(R Z5792 u102 102),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u127 (R u107 Z3044 107) 127),Z7119,(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3463,(R Z7303 u16 16),(R u1 Z36 1)⟩,⟨Z906,Z4660,Z906,Z906⟩,⟨(R u126 Z1554 126),(R Z5231 u87 87),(R u126 Z1554 126),(R u126 Z1554 126)⟩,⟨(R u113 Z2513 113),(R Z6766 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3715,Z7407,(R u1 Z200 1)⟩,⟨Z1065,(R Z4815 u87 87),Z1065,Z1065⟩,⟨Z1869,Z5412,Z1869,Z1869⟩,⟨Z2673,Z6910,Z2673,Z2673⟩⟩,⟨⟨Z380,Z4056,Z7535,Z380⟩,⟨Z1159,(R Z4952 u87 87),Z1159,Z1159⟩,⟨Z2064,(R (R Z5563 u87 87) u102 102),Z2064,Z2064⟩,⟨(R u64 Z2854 64),(R Z6992 u92 92),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R Z588 u16 16),Z4326,(R Z7691 u92 92),(R Z588 u16 16)⟩,⟨(R u26 Z1330 26),(R Z5090 u78 78),(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨(R u43 Z2249 43),(R Z5829 u102 102),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R (R Z3103 u92 92) u128 128),(R Z7173 u16 16),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3519,(R Z7325 u16 16),(R u65 Z69 65)⟩,⟨(R Z984 u87 87),Z4740,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u96 Z1653 96),Z5279,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u49 Z2530 49),Z6794,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z258,Z3793,Z7430,Z258⟩,⟨Z1101,Z4853,Z1101,Z1101⟩,⟨Z1890,Z5450,Z1890,Z1890⟩,⟨(R u113 Z2719 113),(R Z6928 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z400,(R Z4130 u78 78),Z7580,Z400⟩,⟨Z1217,(R Z4976 u87 87),Z1217,Z1217⟩,⟨(R Z2096 u102 102),Z5676,(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨(R Z2887 u128 128),Z7016,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u45 Z628 45),(R Z4388 u87 87),Z7719,(R u45 Z628 45)⟩,⟨Z1403,(R (R Z5111 u78 78) u87 87),Z1403,Z1403⟩,⟨(R u45 Z2300 45),(R Z6038 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u127 (R (R Z3263 u111 111) u125 125) 127),Z7196,(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩⟩,⟨⟨⟨Z141,Z3578,(R Z7347 u16 16),Z141⟩,⟨Z1001,(R Z4763 u78 78),Z1001,Z1001⟩,⟨Z1742,Z5320,Z1742,Z1742⟩,⟨(R u49 Z2588 49),Z6833,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z300,Z3854,Z7453,Z300⟩,⟨Z1119,Z4889,Z1119,Z1119⟩,⟨Z1969,(R Z5482 u102 102),Z1969,Z1969⟩,⟨(R u126 Z2775 126),Z6948,(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨(R u26 Z469 26),Z4194,Z7602,(R u26 Z469 26)⟩,⟨(R Z1250 u87 87),(R Z5031 u102 102),(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨Z2178,Z5720,Z2178,Z2178⟩,⟨(R u126 Z2978 126),Z7070,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R Z747 u16 16),Z4498,(R Z7757 u92 92),(R Z747 u16 16)⟩,⟨(R Z1438 u32 32),(R Z5159 u78 78),(R Z1438 u32 32),(R Z1438 u32 32)⟩,⟨Z2329,Z6334,Z2329,Z2329⟩,⟨Z3339,(R Z7228 u92 92),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3432,Z7272,(R u65 Z23 65)⟩,⟨(R u96 Z823 96),Z4604,(R u96 Z823 96),(R u96 Z823 96)⟩,⟨Z1509,(R Z5208 u87 87),Z1509,Z1509⟩,⟨(R (R Z2486 u111 111) u128 128),(R Z6721 u92 92),(R (R Z2486 u111 111) u128 128),(R (R Z2486 u111 111) u128 128)⟩⟩,⟨⟨Z184,Z3674,(R Z7379 u16 16),Z184⟩,⟨(R Z1036 u92 92),Z4794,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1833,Z5370,Z1833,Z1833⟩,⟨Z2659,Z6889,Z2659,Z2659⟩⟩,⟨⟨Z357,Z4002,Z7508,Z357⟩,⟨Z1146,Z4925,Z1146,Z1146⟩,⟨Z2052,(R Z5533 u87 87),Z2052,Z2052⟩,⟨Z2841,Z6976,Z2841,Z2841⟩⟩,⟨⟨(R u107 Z545 107),Z4272,Z7656,(R u107 Z545 107)⟩,⟨(R u26 Z1316 26),(R Z5070 u78 78),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u107 Z2234 107),Z5798,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u64 Z3065 64),(R Z7128 u92 92),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3488,(R Z7308 u16 16),(R u1 Z41 1)⟩,⟨(R Z930 u90 90),Z4680,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1584,Z5251,Z1584,Z1584⟩,⟨(R u113 Z2518 113),(R Z6772 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3733,Z7414,(R u65 Z225 65)⟩,⟨Z1077,(R Z4821 u87 87),Z1077,Z1077⟩,⟨Z1876,(R (R Z5423 u87 87) u102 102),Z1876,Z1876⟩,⟨Z2677,Z6915,Z2677,Z2677⟩⟩,⟨⟨Z384,Z4074,Z7567,Z384⟩,⟨Z1163,(R Z4958 u102 102),Z1163,Z1163⟩,⟨Z2068,(R Z5573 u87 87),Z2068,Z2068⟩,⟨(R u64 Z2858 64),(R Z6996 u92 92),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z596,Z4346,(R Z7695 u92 92),Z596⟩,⟨Z1362,(R Z5095 u78 78),Z1362,Z1362⟩,⟨(R u107 Z2269 107),Z5840,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u126 Z3202 126),(R Z7177 u16 16),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨Z88,Z3531,(R Z7330 u16 16),Z88⟩,⟨Z989,Z4747,Z989,Z989⟩,⟨(R u96 (R Z1672 u92 92) 96),(R Z5288 u102 102),(R u96 (R Z1672 u92 92) 96),(R u96 (R Z1672 u92 92) 96)⟩,⟨(R u113 Z2551 113),Z6801,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z267,Z3799,Z7435,Z267⟩,⟨Z1105,(R Z4868 u102 102),Z1105,Z1105⟩,⟨(R Z1939 u102 102),Z5457,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2734,Z6933,Z2734,Z2734⟩⟩,⟨⟨Z404,(R Z4144 u78 78),Z7586,Z404⟩,⟨(R Z1226 u32 32),Z4998,(R Z1226 u32 32),(R Z1226 u32 32)⟩,⟨(R Z2101 u102 102),(R Z5684 u102 102),(R Z2101 u102 102),(R Z2101 u102 102)⟩,⟨(R Z2892 u128 128),Z7044,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u109 Z660 109),(R Z4408 u87 87),(R Z7733 u92 92),(R u109 Z660 109)⟩,⟨(R Z1409 u92 92),(R (R Z5130 u78 78) u102 102),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2308 45),(R Z6062 u92 92),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u64 (R (R (R Z3288 u32 32) u62 62) u63 63) 64),(R Z7205 u92 92),(R u64 (R (R (R Z3288 u32 32) u62 62) u63 63) 64),(R u64 (R (R (R Z3288 u32 32) u62 62) u63 63) 64)⟩⟩⟩,⟨⟨⟨Z160,Z3598,(R Z7351 u16 16),Z160⟩,⟨Z1005,Z4769,Z1005,Z1005⟩,⟨Z1754,Z5324,Z1754,Z1754⟩,⟨(R u113 Z2605 113),(R Z6844 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z320,Z3863,Z7457,Z320⟩,⟨Z1126,Z4898,Z1126,Z1126⟩,⟨Z2018,Z5488,Z2018,Z2018⟩,⟨Z2797,Z6959,Z2797,Z2797⟩⟩,⟨⟨(R u26 Z478 26),Z4208,Z7623,(R u26 Z478 26)⟩,⟨(R u26 Z1258 26),Z5042,(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2203,(R Z5729 u102 102),Z2203,Z2203⟩,⟨(R Z2996 u90 90),Z7086,(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨Z755,Z4504,Z7772,Z755⟩,⟨Z1470,(R (R Z5166 u78 78) u102 102),Z1470,Z1470⟩,⟨(R u45 Z2334 45),(R Z6410 u92 92),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3357,(R Z7238 u92 92),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3439,(R Z7295 u16 16),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4626 u102 102),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1517 u125 125),(R Z5214 u102 102),(R Z1517 u125 125),(R Z1517 u125 125)⟩,⟨(R u49 Z2505 49),Z6727,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z188,Z3683,(R Z7390 u16 16),Z188⟩,⟨(R Z1040 u92 92),Z4801,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1852,(R Z5393 u102 102),Z1852,Z1852⟩,⟨Z2664,(R Z6901 u16 16),Z2664,Z2664⟩⟩,⟨⟨Z365,Z4016,Z7517,Z365⟩,⟨Z1151,Z4934,Z1151,Z1151⟩,⟨Z2056,(R Z5537 u87 87),Z2056,Z2056⟩,⟨(R u64 Z2845 64),Z6980,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u107 Z554 107),Z4298,Z7667,(R u107 Z554 107)⟩,⟨(R u26 Z1320 26),(R Z5077 u78 78),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R (R u107 Z2241 107) u111 111),Z5807,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨(R u64 Z3071 64),(R Z7134 u92 92),(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3496,(R Z7313 u16 16),(R u1 Z45 1)⟩,⟨(R Z934 u90 90),Z4700,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u96 Z1601 96),Z5255,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2522,(R Z6777 u16 16),Z2522,Z2522⟩⟩,⟨⟨(R u65 Z232 65),Z3759,Z7419,(R u65 Z232 65)⟩,⟨Z1093,(R Z4841 u102 102),Z1093,Z1093⟩,⟨Z1881,(R Z5427 u87 87),Z1881,Z1881⟩,⟨Z2681,(R Z6920 u16 16),Z2681,Z2681⟩⟩,⟨⟨Z390,Z4096,Z7571,Z390⟩,⟨Z1167,Z4962,Z1167,Z1167⟩,⟨Z2082,(R Z5581 u87 87),Z2082,Z2082⟩,⟨Z2870,Z7001,Z2870,Z2870⟩⟩,⟨⟨(R Z612 u92 92),Z4354,Z7700,(R Z612 u92 92)⟩,⟨Z1372,(R Z5099 u78 78),Z1372,Z1372⟩,⟨(R u107 Z2273 107),Z5854,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R (R u126 (R Z3206 u125 125) 126) u128 128),(R Z7183 u16 16),(R (R u126 (R Z3206 u125 125) 126) u128 128),(R (R u126 (R Z3206 u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3547,(R Z7336 u16 16),(R u1 Z104 1)⟩,⟨Z993,(R Z4753 u78 78),Z993,Z993⟩,⟨(R (R u96 (R Z1676 u92 92) 96) u128 128),Z5299,(R (R u96 (R Z1676 u92 92) 96) u128 128),(R (R u96 (R Z1676 u92 92) 96) u128 128)⟩,⟨(R u113 Z2555 113),Z6809,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z273,Z3813,Z7440,Z273⟩,⟨Z1109,Z4872,Z1109,Z1109⟩,⟨Z1956,Z5461,Z1956,Z1956⟩,⟨Z2757,Z6937,Z2757,Z2757⟩⟩,⟨⟨Z429,(R (R Z4160 u78 78) u102 102),(R Z7592 u92 92),Z429⟩,⟨Z1240,Z5006,Z1240,Z1240⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5693,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u113 Z2934 113),(R Z7056 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z692 u16 16),Z4472,(R Z7737 u92 92),(R Z692 u16 16)⟩,⟨(R u26 Z1416 26),(R Z5134 u78 78),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u45 Z2312 45),Z6186,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3319,Z7211,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z164,Z3633,(R (R Z7356 u16 16) u92 92),Z164⟩,⟨Z1009,(R Z4776 u102 102),Z1009,Z1009⟩,⟨Z1772,(R Z5333 u87 87),Z1772,Z1772⟩,⟨(R u113 Z2616 113),Z6851,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z330,Z3881,Z7479,Z330⟩,⟨Z1130,(R (R Z4907 u78 78) u87 87),Z1130,Z1130⟩,⟨Z2026,Z5495,Z2026,Z2026⟩,⟨(R Z2809 u63 63),Z6963,(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨(R Z507 u78 78),Z4228,Z7635,(R Z507 u78 78)⟩,⟨(R Z1302 u90 90),Z5051,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u43 Z2213 43),Z5738,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u43 Z3015 43),Z7095,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R Z772 u111 111),Z4528,Z7778,(R Z772 u111 111)⟩,⟨Z1477,(R Z5172 u78 78),Z1477,Z1477⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6434,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,⟨Z3375,Z7243,Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3388,(R Z7253 u92 92),(R u1 Z4 1)⟩,⟨Z808,Z4538,Z7787,Z808⟩,⟨Z1493,(R Z5183 u78 78),Z1493,Z1493⟩,⟨Z2435,(R Z6554 u92 92),Z2435,Z2435⟩⟩,⟨⟨Z175,Z3652,(R Z7365 u16 16),Z175⟩,⟨Z1021,(R Z4785 u87 87),Z1021,Z1021⟩,⟨(R Z1782 u102 102),Z5352,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨Z2647,Z6863,Z2647,Z2647⟩⟩,⟨⟨(R Z349 u87 87),(R Z3980 u78 78),Z7493,(R Z349 u87 87)⟩,⟨Z1137,(R Z4914 u78 78),Z1137,Z1137⟩,⟨(R Z2044 u111 111),(R Z5521 u87 87),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R u127 Z2818 127),Z6968,(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨Z512,Z4244,(R Z7647 u92 92),Z512⟩,⟨(R u26 Z1309 26),(R Z5062 u78 78),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u43 Z2225 43),Z5747,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u127 (R u107 Z3037 107) 127),Z7112,(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3458,(R Z7300 u16 16),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4650,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u26 Z1536 26),(R Z5224 u87 87),(R u26 Z1536 26),(R u26 Z1536 26)⟩,⟨(R u113 Z2510 113),Z6758,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z193,Z3710,(R Z7401 u92 92),Z193⟩,⟨Z1046,Z4809,Z1046,Z1046⟩,⟨Z1862,Z5405,Z1862,Z1862⟩,⟨Z2670,Z6906,Z2670,Z2670⟩⟩,⟨⟨(R Z377 u16 16),Z4036,Z7532,(R Z377 u16 16)⟩,⟨Z1156,(R Z4944 u102 102),Z1156,Z1156⟩,⟨Z2061,(R (R Z5560 u87 87) u102 102),Z2061,Z2061⟩,⟨(R u64 Z2851 64),Z6987,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z579,(R Z4316 u87 87),Z7683,Z579⟩,⟨(R u26 Z1325 26),(R Z5084 u78 78),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u43 Z2246 43),(R Z5824 u102 102),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R (R Z3100 u92 92) u128 128),Z7141,(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3506,(R Z7321 u16 16),(R u65 Z66 65)⟩,⟨Z960,Z4736,Z960,Z960⟩,⟨Z1610,Z5264,Z1610,Z1610⟩,⟨(R u49 Z2527 49),Z6784,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z247,Z3765,Z7425,Z247⟩,⟨Z1098,Z4850,Z1098,Z1098⟩,⟨Z1887,Z5447,Z1887,Z1887⟩,⟨(R u113 Z2708 113),(R Z6925 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z395,Z4112,Z7576,Z395⟩,⟨Z1211,(R (R Z4971 u87 87) u102 102),Z1211,Z1211⟩,⟨Z2093,Z5659,Z2093,Z2093⟩,⟨Z2879,Z7006,Z2879,Z2879⟩⟩,⟨⟨(R Z617 u92 92),(R Z4376 u87 87),Z7706,(R Z617 u92 92)⟩,⟨Z1398,(R (R Z5108 u78 78) u87 87),Z1398,Z1398⟩,⟨(R u107 Z2278 107),Z6006,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),Z7191,(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3572,(R (R Z7343 u16 16) u92 92),(R u65 Z126 65)⟩,⟨Z998,(R (R Z4760 u78 78) u102 102),Z998,Z998⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5316,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2576 49),Z6824,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z3823,(R Z7448 u92 92),(R (R Z297 u78 78) u102 102)⟩,⟨Z1114,(R Z4880 u102 102),Z1114,Z1114⟩,⟨Z1965,Z5477,Z1965,Z1965⟩,⟨(R u126 Z2769 126),Z6944,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z455,(R Z4176 u78 78),Z7599,Z455⟩,⟨(R u96 Z1245 96),Z5024,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2175,Z5702,Z2175,Z2175⟩,⟨(R u26 Z2962 26),(R Z7063 u16 16),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R Z697 u16 16),Z4494,(R Z7746 u92 92),(R Z697 u16 16)⟩,⟨(R u26 Z1428 26),(R Z5143 u78 78),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u109 Z2324 109),Z6298,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3326,Z7223,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3395,Z7260,(R u65 Z20 65)⟩,⟨(R u96 Z820 96),(R Z4592 u102 102),(R u96 Z820 96),(R u96 Z820 96)⟩,⟨Z1503,(R Z5194 u87 87),Z1503,Z1503⟩,⟨(R (R Z2482 u111 111) u128 128),Z6716,(R (R Z2482 u111 111) u128 128),(R (R Z2482 u111 111) u128 128)⟩⟩,⟨⟨Z179,Z3660,(R Z7373 u16 16),Z179⟩,⟨Z1028,(R Z4791 u102 102),Z1028,Z1028⟩,⟨(R u107 Z1815 107),(R Z5365 u102 102),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2652,Z6872,Z2652,Z2652⟩⟩,⟨⟨Z353,Z3990,Z7503,Z353⟩,⟨Z1142,(R Z4918 u78 78),Z1142,Z1142⟩,⟨Z2049,(R Z5527 u87 87),Z2049,Z2049⟩,⟨(R u127 Z2830 127),Z6973,(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨(R u43 Z522 43),Z4266,Z7653,(R u43 Z522 43)⟩,⟨(R u26 Z1313 26),(R Z5067 u78 78),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u107 Z2230 107),(R Z5793 u102 102),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 Z3045 107),Z7122,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3464,(R Z7304 u16 16),(R u1 Z37 1)⟩,⟨Z921,Z4664,Z921,Z921⟩,⟨(R u126 (R u96 Z1560 96) 126),(R Z5232 u87 87),(R u126 (R u96 Z1560 96) 126),(R u126 (R u96 Z1560 96) 126)⟩,⟨(R u113 Z2515 113),(R Z6767 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u1 Z205 1),Z3719,Z7411,(R u1 Z205 1)⟩,⟨Z1067,(R Z4817 u87 87),Z1067,Z1067⟩,⟨Z1873,(R Z5419 u87 87),Z1873,Z1873⟩,⟨Z2674,Z6911,Z2674,Z2674⟩⟩,⟨⟨Z381,Z4062,Z7536,Z381⟩,⟨Z1160,Z4954,Z1160,Z1160⟩,⟨Z2065,(R Z5566 u87 87),Z2065,Z2065⟩,⟨(R u64 Z2855 64),(R Z6993 u92 92),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R Z590 u16 16),Z4336,(R Z7692 u92 92),(R Z590 u16 16)⟩,⟨(R u26 Z1333 26),(R Z5091 u78 78),(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨(R u43 Z2250 43),(R Z5832 u102 102),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R (R Z3104 u92 92) u128 128),(R Z7174 u16 16),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3521,(R Z7326 u16 16),(R u65 Z70 65)⟩,⟨(R Z985 u87 87),Z4742,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u96 Z1654 96),Z5280,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u49 Z2532 49),(R Z6796 u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z261,Z3794,Z7431,Z261⟩,⟨Z1102,Z4854,Z1102,Z1102⟩,⟨(R u45 Z1892 45),Z5451,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2720 113),(R Z6929 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z401,(R Z4132 u78 78),Z7582,Z401⟩,⟨(R Z1222 u32 32),Z4991,(R Z1222 u32 32),(R Z1222 u32 32)⟩,⟨(R Z2097 u102 102),(R Z5681 u102 102),(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨(R Z2888 u128 128),Z7027,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4392 u87 87) u102 102),Z7723,(R u45 Z634 45)⟩,⟨Z1404,(R (R Z5112 u78 78) u87 87),Z1404,Z1404⟩,⟨(R u45 Z2301 45),Z6042,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u64 Z3281 64),Z7198,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩⟩,⟨⟨⟨Z148,Z3581,(R Z7348 u16 16),Z148⟩,⟨Z1002,(R Z4764 u78 78),Z1002,Z1002⟩,⟨Z1748,Z5321,Z1748,Z1748⟩,⟨(R u49 Z2591 49),(R Z6839 u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z308,Z3859,Z7454,Z308⟩,⟨Z1122,Z4890,Z1122,Z1122⟩,⟨Z1996,(R Z5483 u102 102),Z1996,Z1996⟩,⟨(R u126 Z2778 126),(R Z6949 u92 92),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u26 Z471 26),Z4196,Z7603,(R u26 Z471 26)⟩,⟨Z1254,(R Z5032 u102 102),Z1254,Z1254⟩,⟨Z2200,(R Z5726 u102 102),Z2200,Z2200⟩,⟨(R u126 Z2983 126),Z7071,(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R Z748 u16 16),Z4499,(R Z7759 u92 92),(R Z748 u16 16)⟩,⟨Z1466,(R Z5161 u78 78),Z1466,Z1466⟩,⟨(R u45 Z2330 45),Z6350,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3351,Z7229,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3433,Z7288,(R u65 Z24 65)⟩,⟨(R Z825 u78 78),Z4608,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R Z1514 u125 125),Z5210,(R Z1514 u125 125),(R Z1514 u125 125)⟩,⟨(R u49 Z2490 49),Z6722,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z185,Z3675,(R Z7381 u16 16),Z185⟩,⟨(R Z1037 u92 92),Z4795,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1837,(R Z5382 u102 102),Z1837,Z1837⟩,⟨Z2660,(R Z6891 u92 92),Z2660,Z2660⟩⟩,⟨⟨Z359,Z4004,(R Z7512 u92 92),Z359⟩,⟨Z1147,Z4926,Z1147,Z1147⟩,⟨Z2053,(R (R Z5534 u87 87) u102 102),Z2053,Z2053⟩,⟨(R u64 Z2842 64),Z6977,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4284 u102 102),Z7657,(R u107 Z547 107)⟩,⟨(R u26 Z1317 26),(R Z5073 u78 78),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u107 Z2238 107),Z5802,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3067,(R Z7129 u92 92),Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3489,(R Z7309 u16 16),(R u1 Z42 1)⟩,⟨(R Z931 u90 90),Z4682,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1586,Z5252,Z1586,Z1586⟩,⟨(R u113 Z2519 113),(R Z6773 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3735,Z7415,(R u65 Z226 65)⟩,⟨(R Z1089 u87 87),(R Z4822 u87 87),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1877,(R Z5424 u87 87),Z1877,Z1877⟩,⟨Z2678,(R Z6917 u16 16),Z2678,Z2678⟩⟩,⟨⟨Z385,Z4076,(R Z7568 u92 92),Z385⟩,⟨Z1164,Z4959,Z1164,Z1164⟩,⟨Z2069,(R Z5574 u87 87),Z2069,Z2069⟩,⟨(R u64 Z2860 64),(R Z6997 u92 92),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨Z602,Z4348,Z7697,Z602⟩,⟨Z1365,(R Z5096 u78 78),Z1365,Z1365⟩,⟨(R u107 Z2270 107),Z5843,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u126 Z3203 126),(R (R Z7178 u16 16) u92 92),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3533,(R Z7332 u16 16),(R u1 Z89 1)⟩,⟨Z990,Z4748,Z990,Z990⟩,⟨(R (R u96 (R Z1673 u92 92) 96) u128 128),(R Z5289 u102 102),(R (R u96 (R Z1673 u92 92) 96) u128 128),(R (R u96 (R Z1673 u92 92) 96) u128 128)⟩,⟨(R u113 Z2552 113),Z6802,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z269,Z3800,Z7436,Z269⟩,⟨Z1106,Z4869,Z1106,Z1106⟩,⟨Z1949,Z5458,Z1949,Z1949⟩,⟨Z2750,Z6934,Z2750,Z2750⟩⟩,⟨⟨Z405,(R Z4148 u78 78),(R Z7588 u92 92),Z405⟩,⟨(R Z1227 u32 32),Z4999,(R Z1227 u32 32),(R Z1227 u32 32)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5687,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2893,(R Z7053 u16 16),Z2893,Z2893⟩⟩,⟨⟨(R u109 Z664 109),(R Z4410 u87 87),(R Z7734 u92 92),(R u109 Z664 109)⟩,⟨(R Z1410 u92 92),(R Z5131 u78 78),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2309 45),Z6066,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u64 (R (R Z3290 u32 32) u62 62) 64),Z7206,(R u64 (R (R Z3290 u32 32) u62 62) 64),(R u64 (R (R Z3290 u32 32) u62 62) 64)⟩⟩⟩,⟨⟨⟨Z161,Z3613,(R (R Z7353 u16 16) u92 92),Z161⟩,⟨Z1006,(R Z4770 u87 87),Z1006,Z1006⟩,⟨Z1755,(R Z5328 u87 87),Z1755,Z1755⟩,⟨(R u113 Z2612 113),Z6848,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z321,Z3866,Z7458,Z321⟩,⟨Z1127,(R Z4904 u78 78),Z1127,Z1127⟩,⟨Z2020,Z5489,Z2020,Z2020⟩,⟨Z2803,Z6960,Z2803,Z2803⟩⟩,⟨⟨Z489,Z4212,Z7628,Z489⟩,⟨Z1270,Z5043,Z1270,Z1270⟩,⟨Z2204,Z5732,Z2204,Z2204⟩,⟨Z2999,Z7087,Z2999,Z2999⟩⟩,⟨⟨Z758,Z4518,Z7773,Z758⟩,⟨Z1471,(R (R Z5167 u78 78) u102 102),Z1471,Z1471⟩,⟨(R u45 Z2336 45),Z6414,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3359,Z7239,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3451,(R Z7296 u16 16),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4628 u102 102),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1519,Z5216,Z1519,Z1519⟩,⟨(R u113 Z2506 113),(R Z6732 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z189,Z3684,(R Z7393 u16 16),Z189⟩,⟨(R Z1041 u92 92),Z4802,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1853,(R Z5394 u102 102),Z1853,Z1853⟩,⟨Z2665,Z6902,Z2665,Z2665⟩⟩,⟨⟨Z366,(R Z4020 u102 102),(R Z7522 u92 92),Z366⟩,⟨Z1152,Z4937,Z1152,Z1152⟩,⟨Z2057,(R Z5538 u87 87),Z2057,Z2057⟩,⟨Z2846,(R Z6982 u92 92),Z2846,Z2846⟩⟩,⟨⟨(R u107 Z557 107),Z4300,Z7678,(R u107 Z557 107)⟩,⟨(R u26 Z1321 26),(R Z5079 u78 78),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2242,(R Z5817 u102 102),Z2242,Z2242⟩,⟨Z3076,Z7137,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3498,(R Z7314 u16 16),(R u65 Z62 65)⟩,⟨Z941,Z4712,Z941,Z941⟩,⟨(R u127 (R u96 Z1602 96) 127),(R Z5260 u102 102),(R u127 (R u96 Z1602 96) 127),(R u127 (R u96 Z1602 96) 127)⟩,⟨(R u49 Z2523 49),Z6779,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3760,Z7420,(R u65 Z233 65)⟩,⟨(R Z1094 u87 87),Z4843,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1882,(R Z5428 u87 87),Z1882,Z1882⟩,⟨(R u49 Z2682 49),(R Z6921 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z391,Z4098,Z7572,Z391⟩,⟨Z1201,Z4963,Z1201,Z1201⟩,⟨Z2083,(R Z5655 u102 102),Z2083,Z2083⟩,⟨Z2872,Z7002,Z2872,Z2872⟩⟩,⟨⟨Z613,Z4356,Z7701,Z613⟩,⟨Z1383,(R (R Z5103 u78 78) u87 87),Z1383,Z1383⟩,⟨(R u107 Z2274 107),Z5857,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R (R u126 (R Z3207 u125 125) 126) u128 128),(R Z7184 u16 16),(R (R u126 (R Z3207 u125 125) 126) u128 128),(R (R u126 (R Z3207 u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3548,(R Z7337 u16 16),(R u65 Z115 65)⟩,⟨Z994,(R (R Z4754 u78 78) u87 87),Z994,Z994⟩,⟨(R (R u96 (R Z1677 u92 92) 96) u128 128),Z5300,(R (R u96 (R Z1677 u92 92) 96) u128 128),(R (R u96 (R Z1677 u92 92) 96) u128 128)⟩,⟨(R u113 Z2556 113),Z6812,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z285,Z3816,Z7442,Z285⟩,⟨Z1110,Z4873,Z1110,Z1110⟩,⟨Z1959,(R Z5473 u102 102),Z1959,Z1959⟩,⟨(R Z2758 u62 62),Z6940,(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4164 u78 78),(R Z7593 u92 92),(R u65 Z437 65)⟩,⟨(R u96 Z1241 96),Z5007,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5694,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2942 u125 125),(R Z7057 u16 16),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R Z693 u16 16),Z4480,(R Z7738 u92 92),(R Z693 u16 16)⟩,⟨(R u26 Z1417 26),(R Z5135 u78 78),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u109 Z2314 109),Z6198,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3320,Z7215,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z165,Z3635,(R (R Z7357 u16 16) u92 92),Z165⟩,⟨Z1011,Z4778,Z1011,Z1011⟩,⟨(R Z1778 u102 102),(R Z5334 u87 87),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2617 113),Z6852,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z333,Z3888,Z7489,Z333⟩,⟨Z1131,(R Z4909 u78 78),Z1131,Z1131⟩,⟨Z2028,Z5496,Z2028,Z2028⟩,⟨Z2810,Z6964,Z2810,Z2810⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),Z4230,Z7639,(R (R Z508 u78 78) u90 90)⟩,⟨(R Z1304 u90 90),(R Z5057 u78 78),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u43 Z2214 43),Z5739,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u107 Z3028 107),(R Z7097 u92 92),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R Z773 u111 111),Z4530,Z7779,(R Z773 u111 111)⟩,⟨Z1487,(R Z5174 u78 78),Z1487,Z1487⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6442,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,⟨Z3378,Z7244,Z3378,Z3378⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3392,(R Z7255 u92 92),(R u1 Z8 1)⟩,⟨(R u96 Z809 96),Z4540,Z7788,(R u96 Z809 96)⟩,⟨Z1494,(R Z5184 u78 78),Z1494,Z1494⟩,⟨(R Z2457 u16 16),Z6682,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z176,Z3653,(R Z7366 u16 16),Z176⟩,⟨Z1022,Z4787,Z1022,Z1022⟩,⟨Z1784,(R Z5355 u102 102),Z1784,Z1784⟩,⟨Z2648,Z6869,Z2648,Z2648⟩⟩,⟨⟨(R Z350 u87 87),Z3984,Z7494,(R Z350 u87 87)⟩,⟨Z1138,(R Z4915 u78 78),Z1138,Z1138⟩,⟨(R Z2046 u111 111),(R (R Z5524 u87 87) u102 102),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2819,Z6969,Z2819,Z2819⟩⟩,⟨⟨(R u43 Z516 43),Z4254,(R Z7648 u92 92),(R u43 Z516 43)⟩,⟨(R u26 Z1310 26),(R Z5064 u78 78),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u107 Z2226 107),(R Z5789 u102 102),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u107 Z3041 107),Z7114,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3460,(R Z7301 u16 16),(R u65 Z34 65)⟩,⟨Z883,Z4652,Z883,Z883⟩,⟨(R (R Z1543 u32 32) u62 62),(R (R Z5227 u87 87) u102 102),(R (R Z1543 u32 32) u62 62),(R (R Z1543 u32 32) u62 62)⟩,⟨(R u113 Z2511 113),(R Z6764 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z194,Z3712,Z7402,Z194⟩,⟨Z1063,Z4810,Z1063,Z1063⟩,⟨Z1863,Z5408,Z1863,Z1863⟩,⟨Z2671,(R Z6907 u92 92),Z2671,Z2671⟩⟩,⟨⟨(R Z378 u16 16),Z4040,Z7533,(R Z378 u16 16)⟩,⟨Z1157,Z4946,Z1157,Z1157⟩,⟨Z2062,(R (R Z5561 u87 87) u102 102),Z2062,Z2062⟩,⟨Z2852,Z6988,Z2852,Z2852⟩⟩,⟨⟨(R Z586 u16 16),Z4322,(R Z7688 u92 92),(R Z586 u16 16)⟩,⟨(R u26 Z1326 26),(R Z5085 u78 78),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u43 Z2247 43),(R Z5825 u102 102),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R (R Z3101 u92 92) u128 128),Z7142,(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3510,(R (R Z7322 u16 16) u92 92),(R u65 Z67 65)⟩,⟨Z982,(R Z4737 u87 87),Z982,Z982⟩,⟨(R u127 Z1611 127),Z5265,(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u49 Z2528 49),Z6788,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z249,Z3767,Z7428,Z249⟩,⟨Z1099,(R Z4851 u102 102),Z1099,Z1099⟩,⟨Z1888,Z5448,Z1888,Z1888⟩,⟨(R u113 Z2713 113),(R Z6926 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z397,(R Z4124 u78 78),(R Z7578 u92 92),Z397⟩,⟨Z1213,(R Z4973 u87 87),Z1213,Z1213⟩,⟨Z2094,Z5660,Z2094,Z2094⟩,⟨Z2882,Z7007,Z2882,Z2882⟩⟩,⟨⟨Z618,(R Z4378 u87 87),Z7707,Z618⟩,⟨Z1399,(R (R Z5109 u78 78) u87 87),Z1399,Z1399⟩,⟨Z2294,Z6029,Z2294,Z2294⟩,⟨(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),(R Z7192 u92 92),(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3574,(R Z7344 u16 16),(R u65 Z128 65)⟩,⟨Z999,(R Z4761 u78 78),Z999,Z999⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5318,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2579 49),Z6830,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z3825,(R Z7449 u92 92),(R (R Z298 u78 78) u102 102)⟩,⟨Z1115,Z4883,Z1115,Z1115⟩,⟨Z1966,Z5478,Z1966,Z1966⟩,⟨(R u126 Z2771 126),Z6946,(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z459,(R Z4180 u78 78),Z7600,Z459⟩,⟨Z1246,(R Z5029 u102 102),Z1246,Z1246⟩,⟨Z2176,Z5718,Z2176,Z2176⟩,⟨(R u126 Z2973 126),(R Z7065 u16 16),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨Z724,Z4496,(R Z7748 u92 92),Z724⟩,⟨(R u26 Z1429 26),(R Z5144 u78 78),(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨(R u109 Z2326 109),Z6302,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3327,Z7225,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3399,Z7261,(R u65 Z21 65)⟩,⟨Z821,Z4596,Z821,Z821⟩,⟨Z1504,Z5201,Z1504,Z1504⟩,⟨(R (R Z2484 u111 111) u128 128),Z6718,(R (R Z2484 u111 111) u128 128),(R (R Z2484 u111 111) u128 128)⟩⟩,⟨⟨Z181,Z3671,(R Z7377 u16 16),Z181⟩,⟨Z1031,Z4792,Z1031,Z1031⟩,⟨(R u107 Z1819 107),Z5368,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2653,(R Z6885 u16 16),Z2653,Z2653⟩⟩,⟨⟨Z354,Z3992,Z7505,Z354⟩,⟨Z1143,Z4922,Z1143,Z1143⟩,⟨Z2050,(R Z5528 u87 87),Z2050,Z2050⟩,⟨(R Z2836 u87 87),Z6974,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u43 Z531 43),Z4268,Z7654,(R u43 Z531 43)⟩,⟨(R u26 Z1314 26),(R Z5068 u78 78),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u107 Z2232 107),Z5796,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3052,Z7123,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3465,(R Z7305 u16 16),(R u1 Z38 1)⟩,⟨Z922,Z4674,Z922,Z922⟩,⟨Z1572,Z5247,Z1572,Z1572⟩,⟨(R u113 Z2516 113),(R (R Z6769 u16 16) u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3721,Z7412,(R u1 Z206 1)⟩,⟨Z1068,(R (R Z4818 u87 87) u102 102),Z1068,Z1068⟩,⟨Z1874,(R Z5420 u87 87),Z1874,Z1874⟩,⟨Z2675,Z6912,Z2675,Z2675⟩⟩,⟨⟨Z382,Z4064,Z7537,Z382⟩,⟨Z1161,Z4955,Z1161,Z1161⟩,⟨Z2066,(R Z5568 u87 87),Z2066,Z2066⟩,⟨Z2856,(R Z6994 u92 92),Z2856,Z2856⟩⟩,⟨⟨(R Z591 u16 16),(R Z4338 u102 102),(R Z7693 u92 92),(R Z591 u16 16)⟩,⟨Z1360,(R Z5093 u78 78),Z1360,Z1360⟩,⟨(R u43 Z2251 43),Z5838,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u45 Z3124 45),(R Z7175 u16 16),(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3524,(R Z7327 u16 16),(R u65 Z71 65)⟩,⟨Z986,(R Z4743 u102 102),Z986,Z986⟩,⟨(R u96 Z1659 96),(R Z5286 u102 102),(R u96 Z1659 96),(R u96 Z1659 96)⟩,⟨(R u113 Z2549 113),Z6797,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z262,Z3795,Z7432,Z262⟩,⟨Z1103,Z4855,Z1103,Z1103⟩,⟨(R u109 Z1930 109),Z5455,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2726 113),(R Z6930 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z402,(R (R Z4136 u78 78) u87 87),Z7583,Z402⟩,⟨(R Z1223 u32 32),(R Z4994 u102 102),(R Z1223 u32 32),(R Z1223 u32 32)⟩,⟨(R Z2099 u102 102),(R Z5682 u102 102),(R Z2099 u102 102),(R Z2099 u102 102)⟩,⟨(R Z2890 u128 128),Z7031,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4400 u87 87),Z7725,(R u109 Z657 109)⟩,⟨(R Z1407 u92 92),(R Z5127 u78 78),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2305 45),Z6050,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u64 (R (R (R Z3286 u32 32) u62 62) u63 63) 64),Z7200,(R u64 (R (R (R Z3286 u32 32) u62 62) u63 63) 64),(R u64 (R (R (R Z3286 u32 32) u62 62) u63 63) 64)⟩⟩⟩,⟨⟨⟨Z158,Z3589,(R Z7349 u16 16),Z158⟩,⟨Z1003,(R Z4765 u78 78),Z1003,Z1003⟩,⟨Z1749,Z5322,Z1749,Z1749⟩,⟨(R u113 Z2602 113),(R Z6842 u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z309,Z3860,Z7455,Z309⟩,⟨Z1124,Z4891,Z1124,Z1124⟩,⟨Z2006,(R Z5484 u102 102),Z2006,Z2006⟩,⟨(R Z2783 u102 102),Z6950,(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z472,(R Z4200 u87 87),Z7607,Z472⟩,⟨(R u26 Z1255 26),(R Z5033 u102 102),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2201,(R Z5727 u102 102),Z2201,Z2201⟩,⟨(R u126 Z2984 126),Z7073,(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R Z749 u16 16),Z4500,(R Z7764 u92 92),(R Z749 u16 16)⟩,⟨Z1467,(R Z5162 u78 78),Z1467,Z1467⟩,⟨(R u45 Z2331 45),Z6402,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3352,Z7234,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3434,(R Z7293 u16 16),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4612,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1515 u125 125),Z5211,(R Z1515 u125 125),(R Z1515 u125 125)⟩,⟨(R u49 Z2491 49),Z6724,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z186,Z3677,(R Z7383 u16 16),Z186⟩,⟨Z1038,Z4796,Z1038,Z1038⟩,⟨Z1849,Z5384,Z1849,Z1849⟩,⟨Z2661,Z6892,Z2661,Z2661⟩⟩,⟨⟨Z360,Z4006,Z7513,Z360⟩,⟨Z1149,Z4931,Z1149,Z1149⟩,⟨Z2054,(R Z5535 u87 87),Z2054,Z2054⟩,⟨Z2843,Z6978,Z2843,Z2843⟩⟩,⟨⟨(R u107 Z548 107),Z4294,Z7658,(R u107 Z548 107)⟩,⟨(R u26 Z1318 26),(R (R Z5074 u78 78) u87 87),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R u107 Z2239 107),Z5803,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u64 Z3069 64),(R Z7131 u92 92),(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3491,(R (R Z7310 u16 16) u92 92),(R u1 Z43 1)⟩,⟨Z932,Z4684,Z932,Z932⟩,⟨Z1589,Z5253,Z1589,Z1589⟩,⟨(R u113 Z2520 113),(R Z6774 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3756,Z7417,(R u65 Z227 65)⟩,⟨(R Z1090 u87 87),(R Z4823 u87 87),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1879,(R Z5425 u87 87),Z1879,Z1879⟩,⟨Z2679,(R Z6918 u16 16),Z2679,Z2679⟩⟩,⟨⟨Z388,Z4080,Z7569,Z388⟩,⟨Z1165,Z4960,Z1165,Z1165⟩,⟨Z2080,(R Z5577 u87 87),Z2080,Z2080⟩,⟨Z2867,(R Z6998 u92 92),Z2867,Z2867⟩⟩,⟨⟨Z604,Z4350,Z7698,Z604⟩,⟨Z1368,(R Z5097 u78 78),Z1368,Z1368⟩,⟨(R u107 Z2271 107),Z5847,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u126 Z3204 126),(R Z7179 u16 16),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3545,(R (R Z7333 u16 16) u92 92),(R u1 Z91 1)⟩,⟨Z991,(R Z4751 u78 78),Z991,Z991⟩,⟨(R (R u96 (R Z1674 u92 92) 96) u128 128),Z5292,(R (R u96 (R Z1674 u92 92) 96) u128 128),(R (R u96 (R Z1674 u92 92) 96) u128 128)⟩,⟨(R u113 Z2553 113),Z6806,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z270,Z3810,Z7438,Z270⟩,⟨Z1107,Z4870,Z1107,Z1107⟩,⟨Z1950,Z5459,Z1950,Z1950⟩,⟨(R Z2755 u62 62),Z6935,(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨Z406,(R Z4156 u78 78),(R Z7589 u92 92),Z406⟩,⟨(R u96 Z1238 96),Z5003,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5689,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u113 Z2921 113),(R Z7054 u16 16),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z665 u78 78),(R Z4412 u87 87),(R Z7735 u92 92),(R Z665 u78 78)⟩,⟨(R Z1411 u92 92),(R Z5132 u78 78),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2310 45),Z6082,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3317,Z7208,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z162,Z3620,(R (R Z7354 u16 16) u92 92),Z162⟩,⟨Z1007,Z4772,Z1007,Z1007⟩,⟨Z1756,(R Z5331 u87 87),Z1756,Z1756⟩,⟨(R u113 Z2613 113),Z6849,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z323,Z3868,Z7459,Z323⟩,⟨Z1128,(R Z4905 u78 78),Z1128,Z1128⟩,⟨Z2021,Z5491,Z2021,Z2021⟩,⟨Z2806,(R Z6961 u92 92),Z2806,Z2806⟩⟩,⟨⟨Z500,Z4220,(R Z7633 u92 92),Z500⟩,⟨Z1293,Z5044,Z1293,Z1293⟩,⟨Z2206,Z5733,Z2206,Z2206⟩,⟨(R u43 Z3002 43),Z7089,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z764,Z4520,Z7776,Z764⟩,⟨Z1472,(R (R Z5168 u78 78) u102 102),Z1472,Z1472⟩,⟨(R u45 Z2338 45),Z6422,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3372,Z7240,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3452,(R (R Z7297 u16 16) u92 92),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4632 u102 102),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u26 Z1524 26),Z5217,(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u113 Z2507 113),Z6739,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z190,Z3688,Z7398,Z190⟩,⟨Z1042,(R Z4805 u102 102),Z1042,Z1042⟩,⟨Z1856,Z5399,Z1856,Z1856⟩,⟨Z2666,Z6903,Z2666,Z2666⟩⟩,⟨⟨Z369,Z4026,(R Z7526 u92 92),Z369⟩,⟨Z1153,(R Z4938 u87 87),Z1153,Z1153⟩,⟨Z2058,(R Z5539 u87 87),Z2058,Z2058⟩,⟨Z2847,Z6983,Z2847,Z2847⟩⟩,⟨⟨(R u107 Z558 107),Z4302,Z7679,(R u107 Z558 107)⟩,⟨(R u26 Z1322 26),(R (R Z5080 u78 78) u102 102),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u43 Z2243 43),(R Z5818 u102 102),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3080,Z7138,Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3500,(R Z7316 u16 16),(R u65 Z63 65)⟩,⟨Z957,(R Z4733 u78 78),Z957,Z957⟩,⟨(R u96 Z1604 96),Z5261,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u49 Z2524 49),Z6780,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3761,Z7421,(R u65 Z237 65)⟩,⟨Z1095,Z4844,Z1095,Z1095⟩,⟨Z1884,Z5443,Z1884,Z1884⟩,⟨(R u49 Z2688 49),(R (R Z6922 u16 16) u92 92),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z392,Z4100,Z7573,Z392⟩,⟨Z1204,(R Z4967 u87 87),Z1204,Z1204⟩,⟨Z2084,Z5656,Z2084,Z2084⟩,⟨Z2873,Z7003,Z2873,Z2873⟩⟩,⟨⟨(R Z614 u92 92),Z4358,Z7702,(R Z614 u92 92)⟩,⟨Z1385,(R (R Z5104 u78 78) u87 87),Z1385,Z1385⟩,⟨(R u107 Z2275 107),Z5978,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R (R u126 (R Z3208 u125 125) 126) u128 128),(R Z7186 u16 16),(R (R u126 (R Z3208 u125 125) 126) u128 128),(R (R u126 (R Z3208 u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3550,(R Z7338 u16 16),(R u65 Z116 65)⟩,⟨Z995,(R Z4756 u78 78),Z995,Z995⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5307,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2557 113),(R Z6819 u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3817,(R Z7444 u92 92),(R Z294 u78 78)⟩,⟨Z1111,(R Z4876 u102 102),Z1111,Z1111⟩,⟨Z1961,Z5474,Z1961,Z1961⟩,⟨(R Z2759 u62 62),Z6941,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4166 u78 78),(R Z7595 u92 92),(R u65 Z440 65)⟩,⟨(R u96 Z1242 96),Z5008,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5695,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2946,(R Z7059 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R Z694 u16 16),(R Z4484 u102 102),(R Z7739 u92 92),(R Z694 u16 16)⟩,⟨Z1421,(R Z5139 u78 78),Z1421,Z1421⟩,⟨(R u109 Z2315 109),(R Z6234 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3321,Z7216,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z166,Z3639,(R (R Z7358 u16 16) u92 92),Z166⟩,⟨Z1016,Z4780,Z1016,Z1016⟩,⟨(R Z1779 u102 102),(R Z5335 u87 87),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨Z2628,Z6853,Z2628,Z2628⟩⟩,⟨⟨Z335,Z3889,Z7490,Z335⟩,⟨Z1132,(R Z4910 u78 78),Z1132,Z1132⟩,⟨Z2032,Z5499,Z2032,Z2032⟩,⟨(R Z2813 u63 63),Z6965,(R Z2813 u63 63),(R Z2813 u63 63)⟩⟩,⟨⟨(R Z509 u90 90),Z4232,Z7641,(R Z509 u90 90)⟩,⟨(R Z1305 u90 90),(R Z5058 u78 78),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u43 Z2222 43),Z5740,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u127 (R u107 Z3031 107) 127),Z7098,(R u127 (R u107 Z3031 107) 127),(R u127 (R u107 Z3031 107) 127)⟩⟩,⟨⟨(R Z774 u111 111),Z4532,Z7782,(R Z774 u111 111)⟩,⟨Z1488,(R Z5178 u78 78),Z1488,Z1488⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6454 u92 92),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3380,Z7246,Z3380,Z3380⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3393,Z7258,(R u1 Z18 1)⟩,⟨(R u96 Z811 96),Z4542,Z7789,(R u96 Z811 96)⟩,⟨Z1497,(R Z5187 u78 78),Z1497,Z1497⟩,⟨Z2476,Z6714,Z2476,Z2476⟩⟩,⟨⟨Z177,Z3654,(R Z7367 u16 16),Z177⟩,⟨Z1025,Z4788,Z1025,Z1025⟩,⟨(R u43 Z1789 43),Z5358,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2650,Z6870,Z2650,Z2650⟩⟩,⟨⟨(R Z351 u87 87),Z3986,Z7501,(R Z351 u87 87)⟩,⟨Z1139,(R Z4916 u78 78),Z1139,Z1139⟩,⟨(R Z2047 u111 111),(R Z5525 u87 87),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u127 Z2821 127),Z6971,(R u127 Z2821 127),(R u127 Z2821 127)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4258 u87 87),(R Z7650 u92 92),(R u43 Z519 43)⟩,⟨(R u26 Z1311 26),(R (R Z5065 u78 78) u102 102),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u107 Z2228 107),(R Z5791 u102 102),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u127 (R u107 Z3042 107) 127),(R Z7118 u92 92),(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩⟩,⟨⟨⟨Z35,Z3462,(R Z7302 u16 16),Z35⟩,⟨(R u26 Z894 26),Z4656,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u126 (R u96 Z1549 96) 126),(R Z5229 u87 87),(R u126 (R u96 Z1549 96) 126),(R u126 (R u96 Z1549 96) 126)⟩,⟨(R u113 Z2512 113),(R Z6765 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3713,Z7406,(R u1 Z195 1)⟩,⟨Z1064,(R Z4814 u87 87),Z1064,Z1064⟩,⟨Z1866,Z5409,Z1866,Z1866⟩,⟨Z2672,Z6908,Z2672,Z2672⟩⟩,⟨⟨(R Z379 u16 16),(R Z4052 u78 78),Z7534,(R Z379 u16 16)⟩,⟨Z1158,Z4948,Z1158,Z1158⟩,⟨Z2063,(R (R Z5562 u87 87) u102 102),Z2063,Z2063⟩,⟨Z2853,Z6990,Z2853,Z2853⟩⟩,⟨⟨(R Z587 u16 16),Z4324,(R Z7689 u92 92),(R Z587 u16 16)⟩,⟨(R u26 Z1327 26),(R (R Z5088 u78 78) u87 87),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u43 Z2248 43),(R Z5828 u102 102),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R Z3102 u92 92),Z7152,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3517,(R Z7323 u16 16),(R u65 Z68 65)⟩,⟨(R Z983 u87 87),Z4739,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u127 Z1614 127),(R Z5277 u102 102),(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R u49 Z2529 49),Z6789,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z251,Z3773,Z7429,Z251⟩,⟨Z1100,Z4852,Z1100,Z1100⟩,⟨Z1889,Z5449,Z1889,Z1889⟩,⟨(R u113 Z2714 113),(R Z6927 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z398,(R Z4128 u78 78),Z7579,Z398⟩,⟨Z1214,(R Z4975 u87 87),Z1214,Z1214⟩,⟨Z2095,Z5674,Z2095,Z2095⟩,⟨Z2885,Z7012,Z2885,Z2885⟩⟩,⟨⟨(R u45 Z622 45),(R Z4380 u87 87),Z7708,(R u45 Z622 45)⟩,⟨Z1400,(R (R Z5110 u78 78) u87 87),Z1400,Z1400⟩,⟨(R u45 Z2299 45),(R Z6037 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),Z7193,(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3575,(R Z7345 u16 16),(R u65 Z130 65)⟩,⟨Z1000,(R Z4762 u78 78),Z1000,Z1000⟩,⟨Z1731,(R Z5319 u102 102),Z1731,Z1731⟩,⟨(R u49 Z2586 49),Z6831,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z3830,(R Z7451 u92 92),(R (R Z299 u78 78) u102 102)⟩,⟨Z1116,Z4885,Z1116,Z1116⟩,⟨Z1967,(R Z5481 u102 102),Z1967,Z1967⟩,⟨Z2773,Z6947,Z2773,Z2773⟩⟩,⟨⟨Z463,Z4192,Z7601,Z463⟩,⟨(R u96 Z1247 96),(R Z5030 u102 102),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2177,Z5719,Z2177,Z2177⟩,⟨Z2975,Z7069,Z2975,Z2975⟩⟩,⟨⟨(R Z746 u16 16),Z4497,(R Z7750 u92 92),(R Z746 u16 16)⟩,⟨Z1433,(R Z5145 u78 78),Z1433,Z1433⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),Z6330,(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩,⟨Z3328,Z7227,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3401,Z7263,(R u65 Z22 65)⟩,⟨(R u96 Z822 96),Z4600,(R u96 Z822 96),(R u96 Z822 96)⟩,⟨Z1506,Z5204,Z1506,Z1506⟩,⟨(R (R Z2485 u111 111) u128 128),Z6719,(R (R Z2485 u111 111) u128 128),(R (R Z2485 u111 111) u128 128)⟩⟩,⟨⟨Z183,Z3672,(R Z7378 u16 16),Z183⟩,⟨Z1034,Z4793,Z1034,Z1034⟩,⟨(R u107 Z1828 107),Z5369,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2654,Z6888,Z2654,Z2654⟩⟩,⟨⟨Z356,(R Z3996 u87 87),Z7507,Z356⟩,⟨Z1145,(R Z4923 u87 87),Z1145,Z1145⟩,⟨Z2051,(R Z5529 u87 87),Z2051,Z2051⟩,⟨Z2840,Z6975,Z2840,Z2840⟩⟩,⟨⟨(R u107 Z542 107),Z4270,Z7655,(R u107 Z542 107)⟩,⟨(R u26 Z1315 26),(R Z5069 u78 78),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u107 Z2233 107),Z5797,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u64 Z3063 64),Z7125,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3467,(R Z7307 u16 16),(R u1 Z39 1)⟩,⟨Z928,Z4676,Z928,Z928⟩,⟨Z1583,(R Z5250 u102 102),Z1583,Z1583⟩,⟨(R u113 Z2517 113),(R Z6770 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3724,(R Z7413 u92 92),(R u65 Z221 65)⟩,⟨Z1076,(R Z4820 u87 87),Z1076,Z1076⟩,⟨Z1875,(R Z5422 u87 87),Z1875,Z1875⟩,⟨Z2676,Z6913,Z2676,Z2676⟩⟩,⟨⟨Z383,(R Z4068 u87 87),Z7546,Z383⟩,⟨Z1162,Z4957,Z1162,Z1162⟩,⟨Z2067,(R Z5572 u87 87),Z2067,Z2067⟩,⟨(R u64 Z2857 64),(R Z6995 u92 92),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z592,(R Z4340 u102 102),(R Z7694 u92 92),Z592⟩,⟨Z1361,(R (R Z5094 u78 78) u102 102),Z1361,Z1361⟩,⟨(R u43 Z2252 43),Z5839,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u126 Z3201 126),(R Z7176 u16 16),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨Z87,Z3527,(R Z7328 u16 16),Z87⟩,⟨(R Z988 u87 87),Z4745,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u96 Z1665 96),(R Z5287 u102 102),(R u96 Z1665 96),(R u96 Z1665 96)⟩,⟨(R u113 Z2550 113),Z6800,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z263,Z3797,(R Z7434 u92 92),Z263⟩,⟨Z1104,Z4856,Z1104,Z1104⟩,⟨(R u109 Z1931 109),(R Z5456 u102 102),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2731 u125 125),Z6932,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z403,(R Z4142 u78 78),Z7584,Z403⟩,⟨Z1224,Z4996,Z1224,Z1224⟩,⟨Z2100,(R Z5683 u102 102),Z2100,Z2100⟩,⟨(R Z2891 u128 128),Z7032,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4404 u87 87),Z7728,(R u109 Z659 109)⟩,⟨(R Z1408 u92 92),(R Z5129 u78 78),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2306 45),Z6054,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u64 (R (R (R Z3287 u32 32) u62 62) u63 63) 64),Z7204,(R u64 (R (R (R Z3287 u32 32) u62 62) u63 63) 64),(R u64 (R (R (R Z3287 u32 32) u62 62) u63 63) 64)⟩⟩⟩,⟨⟨⟨Z159,Z3591,(R Z7350 u16 16),Z159⟩,⟨Z1004,Z4768,Z1004,Z1004⟩,⟨Z1753,Z5323,Z1753,Z1753⟩,⟨(R u113 Z2603 113),(R Z6843 u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z310,Z3861,Z7456,Z310⟩,⟨Z1125,Z4894,Z1125,Z1125⟩,⟨Z2017,(R Z5485 u102 102),Z2017,Z2017⟩,⟨Z2787,Z6955,Z2787,Z2787⟩⟩,⟨⟨(R u26 Z475 26),Z4206,Z7608,(R u26 Z475 26)⟩,⟨(R u26 Z1257 26),Z5036,(R u26 Z1257 26),(R u26 Z1257 26)⟩,⟨Z2202,(R Z5728 u102 102),Z2202,Z2202⟩,⟨(R u126 Z2989 126),Z7078,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z750,Z4502,Z7771,Z750⟩,⟨Z1468,(R (R Z5165 u78 78) u102 102),Z1468,Z1468⟩,⟨(R u45 Z2333 45),Z6406,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3353,Z7236,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3437,(R Z7294 u16 16),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4624 u102 102),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1516 u125 125),Z5213,(R Z1516 u125 125),(R Z1516 u125 125)⟩,⟨(R u49 Z2495 49),Z6725,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z187,Z3680,(R Z7388 u16 16),Z187⟩,⟨(R Z1039 u92 92),(R Z4799 u87 87),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1850,Z5387,Z1850,Z1850⟩,⟨Z2663,Z6895,Z2663,Z2663⟩⟩,⟨⟨Z363,Z4008,Z7514,Z363⟩,⟨Z1150,Z4933,Z1150,Z1150⟩,⟨Z2055,(R Z5536 u87 87),Z2055,Z2055⟩,⟨Z2844,Z6979,Z2844,Z2844⟩⟩,⟨⟨(R u107 Z551 107),Z4296,Z7665,(R u107 Z551 107)⟩,⟨(R u26 Z1319 26),(R Z5076 u78 78),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R u107 Z2240 107),Z5804,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u64 Z3070 64),(R Z7132 u92 92),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3495,(R Z7311 u16 16),(R u1 Z44 1)⟩,⟨(R Z933 u90 90),Z4696,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u96 Z1599 96),Z5254,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u113 Z2521 113),(R Z6775 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3758,Z7418,(R u65 Z231 65)⟩,⟨(R Z1091 u87 87),Z4838,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1880,(R Z5426 u87 87),Z1880,Z1880⟩,⟨Z2680,(R Z6919 u16 16),Z2680,Z2680⟩⟩,⟨⟨Z389,(R Z4092 u102 102),Z7570,Z389⟩,⟨Z1166,Z4961,Z1166,Z1166⟩,⟨Z2081,(R Z5578 u87 87),Z2081,Z2081⟩,⟨Z2869,(R Z6999 u92 92),Z2869,Z2869⟩⟩,⟨⟨Z609,Z4352,Z7699,Z609⟩,⟨Z1371,(R Z5098 u78 78),Z1371,Z1371⟩,⟨(R u107 Z2272 107),Z5853,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R (R u126 (R Z3205 u125 125) 126) u128 128),(R Z7181 u16 16),(R (R u126 (R Z3205 u125 125) 126) u128 128),(R (R u126 (R Z3205 u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3546,(R Z7334 u16 16),(R u1 Z100 1)⟩,⟨Z992,(R Z4752 u78 78),Z992,Z992⟩,⟨(R (R u96 Z1675 96) u128 128),Z5298,(R (R u96 Z1675 96) u128 128),(R (R u96 Z1675 96) u128 128)⟩,⟨(R u113 Z2554 113),(R Z6808 u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z272,Z3811,Z7439,Z272⟩,⟨Z1108,Z4871,Z1108,Z1108⟩,⟨Z1955,Z5460,Z1955,Z1955⟩,⟨(R Z2756 u62 62),(R Z6936 u92 92),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4158 u78 78) u102 102),(R Z7590 u92 92),(R u1 Z414 1)⟩,⟨Z1239,(R Z5004 u102 102),Z1239,Z1239⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5690,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u113 Z2928 113),(R Z7055 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z688,Z4470,(R Z7736 u92 92),Z688⟩,⟨(R u26 Z1415 26),(R Z5133 u78 78),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u45 Z2311 45),Z6182,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3318,Z7210,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z163,Z3632,(R (R Z7355 u16 16) u92 92),Z163⟩,⟨Z1008,Z4773,Z1008,Z1008⟩,⟨Z1771,(R (R Z5332 u87 87) u102 102),Z1771,Z1771⟩,⟨(R u113 Z2614 113),Z6850,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z328,Z3875,Z7468,Z328⟩,⟨Z1129,(R Z4906 u78 78),Z1129,Z1129⟩,⟨Z2025,Z5494,Z2025,Z2025⟩,⟨(R Z2808 u63 63),Z6962,(R Z2808 u63 63),(R Z2808 u63 63)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R Z4224 u102 102),Z7634,(R (R Z506 u78 78) u90 90)⟩,⟨(R Z1301 u90 90),Z5048,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u43 Z2212 43),Z5735,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u43 Z3009 43),Z7092,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z767,(R Z4524 u102 102),Z7777,Z767⟩,⟨Z1473,(R (R Z5169 u78 78) u102 102),Z1473,Z1473⟩,⟨(R u109 Z2356 109),Z6430,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3373,Z7242,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3454,(R Z7298 u16 16),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4636 u102 102),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u26 Z1525 26),Z5218,(R u26 Z1525 26),(R u26 Z1525 26)⟩,⟨(R u113 Z2508 113),Z6742,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z191,Z3707,Z7399,Z191⟩,⟨Z1044,Z4806,Z1044,Z1044⟩,⟨Z1858,Z5403,Z1858,Z1858⟩,⟨Z2667,Z6904,Z2667,Z2667⟩⟩,⟨⟨Z372,Z4028,(R Z7527 u92 92),Z372⟩,⟨Z1154,Z4941,Z1154,Z1154⟩,⟨Z2059,(R (R Z5551 u87 87) u102 102),Z2059,Z2059⟩,⟨(R u64 Z2848 64),Z6984,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z559,Z4304,Z7680,Z559⟩,⟨(R u26 Z1323 26),(R Z5082 u78 78),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u43 Z2244 43),(R Z5819 u102 102),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3092,Z7139,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3501,(R Z7318 u16 16),(R u65 Z64 65)⟩,⟨Z958,Z4734,Z958,Z958⟩,⟨(R u127 (R u96 Z1605 96) 127),Z5262,(R u127 (R u96 Z1605 96) 127),(R u127 (R u96 Z1605 96) 127)⟩,⟨(R u49 Z2525 49),Z6781,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3763,Z7423,(R u65 Z239 65)⟩,⟨Z1096,Z4845,Z1096,Z1096⟩,⟨Z1885,Z5445,Z1885,Z1885⟩,⟨(R u49 Z2692 49),(R Z6923 u16 16),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z393,Z4104,Z7574,Z393⟩,⟨Z1205,(R Z4968 u87 87),Z1205,Z1205⟩,⟨Z2085,Z5657,Z2085,Z2085⟩,⟨Z2876,Z7004,Z2876,Z2876⟩⟩,⟨⟨(R Z615 u92 92),Z4360,Z7703,(R Z615 u92 92)⟩,⟨Z1386,(R (R Z5106 u78 78) u87 87),Z1386,Z1386⟩,⟨(R u107 Z2276 107),Z5982,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u126 (R Z3209 u125 125) 126),Z7189,(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3569,(R Z7339 u16 16),(R u65 Z117 65)⟩,⟨Z996,(R Z4757 u78 78),Z996,Z996⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5313 u87 87),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2558 113),Z6820,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z3818,(R Z7445 u92 92),(R (R Z295 u78 78) u102 102)⟩,⟨Z1112,(R Z4878 u102 102),Z1112,Z1112⟩,⟨Z1962,Z5475,Z1962,Z1962⟩,⟨(R Z2760 u62 62),Z6942,(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4168 u78 78),Z7597,(R u65 Z446 65)⟩,⟨Z1243,Z5009,Z1243,Z1243⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5698,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2949,(R Z7061 u16 16),Z2949,Z2949⟩⟩,⟨⟨(R Z695 u16 16),Z4488,(R Z7743 u92 92),(R Z695 u16 16)⟩,⟨Z1422,(R (R Z5140 u78 78) u102 102),Z1422,Z1422⟩,⟨(R u109 Z2317 109),(R Z6242 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3322,(R Z7217 u92 92),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z167,Z3641,(R (R Z7360 u16 16) u92 92),Z167⟩,⟨Z1018,Z4781,Z1018,Z1018⟩,⟨(R Z1780 u102 102),(R Z5336 u87 87),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2645,Z6854,Z2645,Z2645⟩⟩,⟨⟨(R Z347 u87 87),Z3890,(R Z7491 u92 92),(R Z347 u87 87)⟩,⟨Z1133,(R Z4912 u78 78),Z1133,Z1133⟩,⟨Z2038,Z5500,Z2038,Z2038⟩,⟨(R u127 Z2815 127),Z6966,(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4236,(R Z7643 u92 92),(R (R Z510 u78 78) u90 90)⟩,⟨Z1306,(R (R Z5059 u78 78) u87 87),Z1306,Z1306⟩,⟨(R u43 Z2223 43),Z5743,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u107 Z3033 107),(R Z7108 u92 92),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R Z775 u111 111),Z4534,Z7783,(R Z775 u111 111)⟩,⟨Z1489,(R Z5179 u78 78),Z1489,Z1489⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6534 u92 92),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3382,(R Z7248 u92 92),Z3382,Z3382⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36818 ok36818)
