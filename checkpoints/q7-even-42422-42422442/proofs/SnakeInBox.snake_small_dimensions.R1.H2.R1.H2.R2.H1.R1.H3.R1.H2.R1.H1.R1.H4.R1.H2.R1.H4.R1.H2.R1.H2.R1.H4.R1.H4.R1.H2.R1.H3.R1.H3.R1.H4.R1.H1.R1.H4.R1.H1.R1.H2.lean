import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
private def s15688 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8855337962174994251806) (lf 57349) (lf 57349)) (node (lf 7583686697) (lf 1062957276816310340) (lf 7583686697) (lf 7583686697)) (lf 8389369885) (lf 3326251)) (node (node (lf 1138699) (lf 950357388916310052) (lf 1138699) (lf 1138699)) (lf 103916399583387) (lf 13282160193960348811304) (lf 3506559)) (node (node (lf 117108257235091) (lf 8781397851398063046664) (lf 117108257235091) (lf 117108257235091)) (lf 8560262138234951729288) (lf 7584211025) (lf 918844288233209928)) (node (node (lf 1368227) (lf 1044938478649671716) (lf 1368227) (lf 1368227)) (lf 1745107) (lf 17114816747) (lf 819738701508034584))) (node (node (node (lf 1335443) (lf 1144027563506122792) (lf 1335443) (lf 1335443)) (node (lf 8929061901273753084066) (lf 9003074065242245660740) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 1925349) (lf 3227973)) (node (node (lf 13758734481) (lf 116011094589482) (lf 13758734481) (lf 13758734481)) (lf 140200551866527) (lf 15906726059) (lf 1144021517937393688)) (node (node (lf 12282224791) (lf 846767998940528654) (lf 12282224791) (lf 12282224791)) (lf 14832771277) (lf 1153054011731837160) (lf 684626310882066448)) (node (node (lf 88859811084653856798556166) (lf 9003074047650059616292) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 729111) (lf 9445872513899808129212) (lf 102258474024988))) (node (node (node (lf 11074183301) (lf 139646433230894) (lf 11074183301) (lf 11074183301)) (lf 12685058213) (lf 7047258149) (lf 3408225)) (node (node (lf 113809185431687) (lf 122608701374532) (lf 113809185431687) (lf 113809185431687)) (lf 8412670172896167502018) (lf 139104127393965) (lf 131952334995484)) (node (node (lf 837756402512576650) (lf 855781795667787796) (lf 837756402512576650) (lf 837756402512576650)) (lf 8781650092566125297806) (lf 16980549845) (lf 918813493921382416)) (node (node (lf 90068884478223274941366282) (lf 8781695105466144456742) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 5973385241) (lf 17249067249) (lf 113254932529180))) (node (node (node (lf 1122313) (lf 1144026463994642508) (lf 1122313) (lf 1122313)) (lf 12819292327) (lf 1892455) (lf 3342703)) (node (node (lf 114908697059465) (lf 1099008066416705644) (lf 114908697059465) (lf 114908697059465)) (lf 99135164195684672269221896) (lf 132507192058063) (lf 10939531310)) (node (node (lf 6509813777) (lf 8707610890496253411364) (lf 6509813777) (lf 6509813777)) (lf 62128917192721) (lf 2023657) (lf 83565568294936)) (node (node (lf 15906349229) (lf 1098981675117740082) (lf 15906349229) (lf 15906349229)) (lf 1810587) (lf 3490077) (lf 1144026463994478620)))) (node (node (node (node (lf 1106053) (lf 1144001175227203614) (lf 1106053) (lf 1106053)) (node (lf 368681) (lf 140751448539216) (lf 368681) (lf 368681)) (lf 138553297895628) (lf 3326257)) (node (node (lf 1171595) (lf 1044957720103157796) (lf 1171595) (lf 1171595)) (lf 9224227823600260169882) (lf 16175145189) (lf 878304191582781456)) (node (node (lf 954846693886673028) (lf 104466222219272) (lf 954846693886673028) (lf 954846693886673028)) (lf 5167996939) (lf 7584161873) (lf 1080976073842098252)) (node (node (lf 29140078370853) (lf 140750106165284) (lf 29140078370853) (lf 29140078370853)) (lf 1744981) (lf 68727732084845) (lf 810734797835190300))) (node (node (node (lf 2483101701) (lf 138546787385384) (lf 2483101701) (lf 2483101701)) (node (lf 29140480991253) (lf 9003074071839315427408) (lf 29140480991253) (lf 29140480991253)) (lf 1925351) (lf 3408201)) (node (node (lf 918828891648376964) (lf 950373881993625642) (lf 918828891648376964) (lf 918828891648376964)) (lf 1144019321196298398) (lf 16846250155) (lf 10939121692)) (node (node (lf 10268893321) (lf 1044938477173276686) (lf 10268893321) (lf 10268893321)) (lf 8707854109071898132676) (lf 7852679219) (lf 79167924437008)) (node (node (lf 1035927981061849222) (lf 846770199574429734) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 1777875) (lf 1720444884832075870) (lf 116553870016540))) (node (node (node (lf 1006706695) (lf 1135006070466150452) (lf 1006706695) (lf 1006706695)) (lf 16443154597) (lf 7852564549) (lf 3178857)) (node (node (lf 927820697673220230) (lf 129756533588076) (lf 927820697673220230) (lf 927820697673220230)) (lf 8412670172895966150788) (lf 9298240007368015970476) (lf 89620801650718)) (node (node (lf 999886538786652302) (lf 1098981673104474132) (lf 999886538786652302) (lf 999886538786652302)) (lf 44535523156041) (lf 139104664461525) (lf 79171280027664)) (node (node (lf 8633913990596238000266) (lf 846774597889441834) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 1777877) (lf 3260675) (lf 138546786975772))) (node (node (node (lf 79791760605869320014209030) (lf 122608164077576) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (lf 1499317) (lf 7986798631) (lf 3449251)) (node (node (lf 10134659219) (lf 6125057697579801018376) (lf 10134659219) (lf 10134659219)) (lf 114912455614601) (lf 9372026984762366017742) (lf 138551552344110)) (node (node (lf 237585) (lf 846770199440212004) (lf 237585) (lf 237585)) (lf 114912858284177) (lf 2105577) (lf 819738698689249304)) (node (node (lf 7449468971) (lf 140750240497714) (lf 7449468971) (lf 7449468971)) (lf 1728667) (lf 3260709) (lf 116554675683356)))) (node (node (node (node (lf 1597573) (lf 6442827816) (lf 1597573) (lf 1597573)) (node (lf 925737) (lf 1071986466303623276) (lf 925737) (lf 925737)) (lf 1827023) (lf 3359031)) (node (node (lf 11476787339) (lf 1098994318561935396) (lf 11476787339) (lf 11476787339)) (lf 139100905971885) (lf 1925227) (lf 107212584484888)) (node (node (lf 3691192343) (lf 1062952875280138248) (lf 3691192343) (lf 3691192343)) (lf 1679437) (lf 141303419363561) (lf 116561319559252)) (node (node (lf 125906229502117) (lf 1098982773689843748) (lf 125906229502117) (lf 125906229502117)) (lf 134704470204565) (lf 141304224719037) (lf 918821190502694940))) (node (node (node (lf 4630814725) (lf 8855355984270085161004) (lf 4630814725) (lf 4630814725)) (node (lf 1387172460461703188) (lf 1153055660595642472) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 1925315) (lf 3375445)) (node (node (lf 1171471) (lf 1098994318964588586) (lf 1171471) (lf 1171471)) (lf 1614019) (lf 110016382146554406048989228) (lf 107214597963804)) (node (node (lf 972861642219094152) (lf 6272631656766815633428) (lf 972861642219094152) (lf 972861642219094152)) (lf 100948774286038799349235726) (lf 9224480056519836713138) (lf 918813493921284112)) (node (node (lf 57727112241189) (lf 1153019372282200102) (lf 57727112241189) (lf 57727112241189)) (lf 1728663) (lf 141304358985919) (lf 139646432772124))) (node (node (node (lf 9597689991) (lf 1135009369001033786) (lf 9597689991) (lf 9597689991)) (lf 30239992635415) (lf 15638241477) (lf 3342697)) (node (node (lf 139279) (lf 17181409363) (lf 139279) (lf 139279)) (lf 13490512007) (lf 69826572574799) (lf 102265520603176)) (node (node (lf 8191210140077751713934) (lf 140750240251924) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 44535523123217) (lf 2023667) (lf 7527172381168909221904)) (node (node (lf 7315234859) (lf 1062952877561839658) (lf 7315234859) (lf 7315234859)) (lf 1777817) (lf 3227913) (lf 100062001020956))) (node (node (node (lf 110511187370119) (lf 122608298344462) (lf 110511187370119) (lf 110511187370119)) (lf 1531963) (lf 15638257831) (lf 3416479)) (node (node (lf 12013756563) (lf 8560027915313891016712) (lf 12013756563) (lf 12013756563)) (lf 128107668906181) (lf 1144046262788341966) (lf 918841538581725238)) (node (node (lf 6509764625) (lf 846774597486788644) (lf 6509764625) (lf 6509764625)) (lf 132505178579089) (lf 8523849851) (lf 927825091356753944)) (node (node (lf 25841409253391) (lf 9003074055346641010738) (lf 25841409253391) (lf 25841409253391)) (lf 1810525) (lf 3211559) (lf 86867861372958)))) (node (node (node (node (lf 1597575) (lf 102261024309288) (lf 1597575) (lf 1597575)) (node (lf 92487031301390908245950482) (lf 140753864458356) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 843877) (lf 3506491)) (node (node (lf 13758505099) (lf 950352991003951142) (lf 13758505099) (lf 13758505099)) (lf 138551150198956) (lf 7449960491) (lf 954870333587488792)) (node (node (lf 12282175639) (lf 9003074032256896827400) (lf 12282175639) (lf 12282175639)) (lf 14027432139) (lf 132507057856721) (lf 139651063988320)) (node (node (lf 1026919682161262724) (lf 1153035864822644772) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 9002984002601856041108) (lf 139104664395965) (lf 94560953106460))) (node (node (node (lf 13221568645) (lf 102261024309294) (lf 13221568645) (lf 13221568645)) (lf 12148170901) (lf 1876069) (lf 3359063)) (node (node (lf 81605370723245044590043146) (lf 140751649783858) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (lf 97926681079912863791333380) (lf 139104396091621) (lf 113262784528412)) (node (node (lf 10671579275) (lf 1153011674492731412) (lf 10671579275) (lf 10671579275)) (lf 131405532717199) (lf 16980549875) (lf 1080943082922541072)) (node (node (lf 2751766537) (lf 1071960076548161574) (lf 2751766537) (lf 2751766537)) (lf 2023575) (lf 9445881521099733975230) (lf 98959536537628))) (node (node (node (lf 11208351879) (lf 8855365006862502707272) (lf 11208351879) (lf 11208351879)) (lf 1396180759362191382) (lf 15906676901) (lf 3309933)) (node (node (lf 5435957257) (lf 129757338910828) (lf 5435957257) (lf 5435957257)) (lf 57729796874309) (lf 110620845065368920025317422) (lf 810742501865848876)) (node (node (lf 2080579601) (lf 6567788577942053109796) (lf 2080579601) (lf 2080579601)) (lf 62128917192781) (lf 16577880247) (lf 1134986279256850448)) (node (node (lf 12684992683) (lf 9003074050948594499626) (lf 12684992683) (lf 12684992683)) (lf 104576584825608356753915930) (lf 3244303) (lf 927851479636181020))) (node (node (node (lf 900799099506311300) (lf 116011094409236) (lf 900799099506311300) (lf 900799099506311300)) (lf 105016045559963) (lf 1908841) (lf 3383707)) (node (node (lf 46732801187861) (lf 6567788562548890320904) (lf 46732801187861) (lf 46732801187861)) (lf 128107668906121) (lf 62129856946257) (lf 1144021519950659638)) (node (node (lf 319523) (lf 8707664933691781955620) (lf 319523) (lf 319523)) (lf 1080978823360118928) (lf 16980599027) (lf 711652310450946072)) (node (node (lf 385069) (lf 129755124301932) (lf 385069) (lf 385069)) (lf 6510321693) (lf 3162411) (lf 819742000042917918))))) (node (node (node (node (node (lf 90117) (lf 927828391100006430) (lf 90117) (lf 90117)) (node (lf 385041) (lf 140750643232836) (lf 385041) (lf 385041)) (lf 14832804045) (lf 3178801)) (node (node (lf 1812062219) (lf 1004400584444756004) (lf 1812062219) (lf 1812062219)) (lf 105015911276715) (lf 13282160193960214593576) (lf 878285499884830736)) (node (node (lf 117108257235077) (lf 1153012773199069192) (lf 117108257235077) (lf 117108257235077)) (lf 8560262142083443769480) (lf 62129722695761) (lf 927851487487967304)) (node (node (lf 1400995) (lf 1062952877159186468) (lf 1400995) (lf 1400995)) (lf 1728707) (lf 17114816699) (lf 86864103194652))) (node (node (node (lf 1597587) (lf 116554675683368) (lf 1597587) (lf 1597587)) (node (lf 8929043885775664726162) (lf 8707908152260916215888) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 1990885) (lf 3293509)) (node (node (lf 13758734469) (lf 116011228807210) (lf 13758734469) (lf 13758734469)) (lf 140200551833759) (lf 16846282987) (lf 107212987154460)) (node (node (lf 12282159239) (lf 846770197963816974) (lf 12282159239) (lf 12282159239)) (lf 15906513101) (lf 1085498367919587536) (lf 684626314640162832)) (node (node (lf 100066766635142) (lf 1153051257985663012) (lf 100066766635142) (lf 100066766635142)) (lf 974919) (lf 9445872510601273245884) (lf 109955994943516))) (node (node (node (lf 13221666949) (lf 7822338320538517733428) (lf 13221666949) (lf 13221666949)) (lf 12685058197) (lf 7852630117) (lf 3473761)) (node (node (lf 113810124972175) (lf 116012436914256) (lf 113810124972175) (lf 113810124972175)) (lf 7822338331541218279556) (lf 9298240007368016167116) (lf 131954482479132)) (node (node (lf 1279072873654468628) (lf 8707664924895688933396) (lf 1279072873654468628) (lf 1279072873654468628)) (lf 8781650092566125265038) (lf 16443547861) (lf 79171279978512)) (node (node (lf 837764100167843978) (lf 1153049059096592422) (lf 837764100167843978) (lf 837764100167843978)) (lf 6510288969) (lf 17249050865) (lf 116553870065692))) (node (node (node (lf 40134926082057) (lf 1135020364117311566) (lf 40134926082057) (lf 40134926082057)) (lf 12282290327) (lf 7449944167) (lf 3482023)) (node (node (lf 14026940553) (lf 140753462091886) (lf 14026940553) (lf 14026940553)) (lf 99135754527527676485877768) (lf 140203907735759) (lf 13087014958)) (node (node (lf 794655) (lf 8781397866791225835556) (lf 794655) (lf 794655)) (lf 114912858317001) (lf 2105589) (lf 774702701744455704)) (node (node (lf 1062952877763674276) (lf 140750106279986) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 2056415) (lf 3178789) (lf 113256140750876)))) (node (node (node (node (lf 1138821) (lf 94564442800168) (lf 1138821) (lf 1138821)) (node (lf 368657) (lf 1062977068025610344) (lf 368657) (lf 368657)) (lf 794719) (lf 3162419)) (node (node (lf 1269899) (lf 1062965521542905892) (lf 1269899) (lf 1269899)) (lf 103916399665325) (lf 132506789388489) (lf 89619862126608)) (node (node (lf 954862087250813074) (lf 882808890184990728) (lf 954862087250813074) (lf 954862087250813074)) (lf 13893214411) (lf 132507192107241) (lf 1135019269370642508)) (node (node (lf 88255274378863047984037892) (lf 882809991575666724) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 64327135043605) (lf 1711436586065756252) (lf 819741997224149020))) (node (node (node (lf 4630585349) (lf 139646433230888) (lf 4630585349) (lf 4630585349)) (node (lf 64324987412517) (lf 1153055658985029712) (lf 64324987412517) (lf 64324987412517)) (lf 1990887) (lf 3391821)) (node (node (lf 112161729937546) (lf 1044951123436044330) (lf 112161729937546) (lf 112161729937546)) (lf 139650796044446) (lf 15772246187) (lf 13086605340)) (node (node (lf 10268876937) (lf 1062952875682791438) (lf 10268876937) (lf 10268876937)) (lf 1695823) (lf 16443662515) (lf 810727101253779472)) (node (node (lf 1035927981061849222) (lf 846774597621006374) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 1777863) (lf 1720444884563640414) (lf 6442778652))) (node (node (node (lf 2617319431) (lf 1144013269855109172) (lf 2617319431) (lf 2617319431)) (lf 134702322458773) (lf 7852564517) (lf 3211625)) (node (node (lf 927828394254614662) (lf 129757338894444) (lf 927828394254614662) (lf 927828394254614662)) (lf 5302198343) (lf 9298226494919463764140) (lf 107212987695134)) (node (node (lf 999903581552459926) (lf 140750106034196) (lf 999903581552459926) (lf 999903581552459926)) (lf 53331750412365) (lf 9298262528114529304756) (lf 810727104206766096)) (node (node (lf 1053944578863022218) (lf 7674647268860702900266) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 14564368537) (lf 3350935) (lf 139646432821276))) (node (node (node (lf 79791760605869320014209028) (lf 950352989393338382) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (lf 1499289) (lf 6912794663) (lf 3187075)) (node (node (lf 10403094675) (lf 6567779555349635563528) (lf 10403094675) (lf 10403094675)) (lf 128106595147913) (lf 1144046262788374758) (lf 139651063988270)) (node (node (lf 6509797393) (lf 855777398694952996) (lf 6509797393) (lf 6509797393)) (lf 132505178595473) (lf 2105561) (lf 837753097467166744)) (node (node (lf 3154436111) (lf 8707746006181656166450) (lf 3154436111) (lf 3154436111)) (lf 1663131) (lf 3309861) (lf 131948912312348)))) (node (node (node (node (lf 1138823) (lf 131948911902760) (lf 1138823) (lf 1138823)) (node (lf 925713) (lf 1099008064067895404) (lf 925713) (lf 925713)) (lf 2089183) (lf 3408183)) (node (node (lf 13624270987) (lf 1099000915631702052) (lf 13624270987) (lf 13624270987)) (lf 103916332548268) (lf 7449976939) (lf 107212584632344)) (node (node (lf 10268893331) (lf 140750105935880) (lf 10268893331) (lf 10268893331)) (lf 59928820162629) (lf 132507192074449) (lf 138549404860512)) (node (node (lf 810742502000967812) (lf 140750240383012) (lf 810742502000967812) (lf 810742502000967812)) (lf 9003002018649834406084) (lf 141304224653501) (lf 954849988058529820))) (node (node (node (lf 1122437) (lf 8855364991469339918380) (lf 1122437) (lf 1122437)) (node (lf 1387172460461588500) (lf 1153052362329145452) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 1990851) (lf 3391829)) (node (node (lf 81604190059559036492267526) (lf 140751649718314) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (lf 1630403) (lf 110016824868412175078228012) (lf 107214866432028)) (node (node (lf 1269787) (lf 846766899831537684) (lf 1269787) (lf 1269787)) (lf 100949364644900102929465358) (lf 2007157) (lf 927820693310242832)) (node (node (lf 2751782921) (lf 104466222465062) (lf 2751782921) (lf 2751782921)) (lf 2023647) (lf 141304358887615) (lf 94561087356956))) (node (node (node (lf 10134560903) (lf 1144016568389992506) (lf 10134560903) (lf 10134560903)) (lf 1396146124410372118) (lf 15638241445) (lf 3178861)) (node (node (lf 5435957263) (lf 17181597884) (lf 5435957263) (lf 5435957263)) (lf 13893165191) (lf 69826572574767) (lf 10939531304)) (node (node (lf 2080612377) (lf 1153035863748902932) (lf 2080612377) (lf 2080612377)) (lf 62128917192783) (lf 2089207) (lf 8855337954478412857360)) (node (node (lf 59926403964965) (lf 1071960076816597034) (lf 59926403964965) (lf 59926403964965)) (lf 1007709) (lf 3293449) (lf 1144014369366392860))) (node (node (node (lf 84122371432581) (lf 950349691261059092) (lf 84122371432581) (lf 84122371432581)) (lf 1414197357163462682) (lf 16040911047) (lf 3441021)) (node (node (lf 7748434236364146507923) (lf 8707601867903835865096) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 128106595131529) (lf 1144045712696983758) (lf 100066497658934)) (node (node (lf 794649) (lf 855781796741529636) (lf 794649) (lf 794649)) (lf 132505178546321) (lf 8389615675) (lf 83569326391320)) (node (node (lf 61026049810471) (lf 1153052358436831282) (lf 61026049810471) (lf 61026049810471)) (lf 6510321749) (lf 3227943) (lf 774706003769131038)))) (node (node (node (node (lf 1204363) (lf 109957605818408) (lf 1204363) (lf 1204363)) (node (lf 92487031319405306755432466) (lf 1099005865178857576) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 876645) (lf 3350935)) (node (node (lf 13758734475) (lf 116011094556710) (lf 13758734475) (lf 13758734475)) (lf 138551150149804) (lf 7181262891) (lf 107212585041944)) (node (node (lf 10671546515) (lf 1153052355618258952) (lf 10671546515) (lf 10671546515)) (lf 13758980293) (lf 141303419347153) (lf 1144046259834699888)) (node (node (lf 1368103) (lf 8707908128071660404772) (lf 1368103) (lf 1368103)) (lf 9003002017000365523092) (lf 9445872513900345131228) (lf 3087335452))) (node (node (node (lf 1220741) (lf 116554675683374) (lf 1220741) (lf 1220741)) (lf 16443154611) (lf 7315726437) (lf 3359067)) (node (node (lf 87420906365067) (lf 140752455090226) (lf 87420906365067) (lf 87420906365067)) (lf 97926681115941660810297348) (lf 139104396091597) (lf 116559171977244)) (node (node (lf 12550660251) (lf 855775198597922836) (lf 12550660251) (lf 12550660251)) (lf 131405532684431) (lf 16443662549) (lf 711647908646338576)) (node (node (lf 7046766629) (lf 140750106181670) (lf 7046766629) (lf 7046766629)) (lf 9076798002143725928598) (lf 9408965512754617893054) (lf 100059182383132))) (node (node (node (lf 13355835527) (lf 1135017065582428232) (lf 13355835527) (lf 13355835527)) (lf 12819292339) (lf 16443547845) (lf 3342701)) (node (node (lf 663569) (lf 130856850538606) (lf 663569) (lf 663569)) (lf 44535120437257) (lf 140203907735787) (lf 107214597963822)) (node (node (lf 253977) (lf 846768000416923684) (lf 253977) (lf 253977)) (lf 53331750395921) (lf 17114783927) (lf 1143993478645809168)) (node (node (lf 15906218155) (lf 104466222563378) (lf 15906218155) (lf 15906218155)) (lf 1827037) (lf 3293455) (lf 109957605818396))) (node (node (node (lf 900803497552822404) (lf 122608298393620) (lf 900803497552822404) (lf 900803497552822404)) (lf 138001528627387) (lf 62129453998121) (lf 3408255)) (node (node (lf 83417800140907063963435012) (lf 846767998537875464) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 8560262142083443769540) (lf 7584211053) (lf 918841538850160698)) (node (node (lf 352291) (lf 1153019372147982372) (lf 352291) (lf 352291)) (lf 1080978823360086160) (lf 16980599019) (lf 83569326489624)) (node (node (lf 7583686701) (lf 17181425852) (lf 7583686701) (lf 7583686701)) (lf 6241820749) (lf 3195179) (lf 837756398552432670))))) (node (node (node (node (node (lf 90119) (lf 8855364983772758523934) (lf 90119) (lf 90119)) (node (lf 925743) (lf 1044949475376562256) (lf 925743) (lf 925743)) (lf 16980353237) (lf 3211569)) (node (node (lf 2885804043) (lf 116011228758052) (lf 2885804043) (lf 2885804043)) (lf 105015911211163) (lf 16175145191) (lf 107212047613968)) (node (node (lf 117110136316053) (lf 8560090965708674318344) (lf 117110136316053) (lf 117110136316053)) (lf 8560262142083443753096) (lf 7584194665) (lf 1135017070347386952)) (node (node (lf 1466531) (lf 1071960076413943844) (lf 1466531) (lf 1466531)) (lf 1990867) (lf 16846250171) (lf 774706000279355420))) (node (node (node (lf 7158066364012550996100) (lf 1080980466318344232) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8929061900174174208146) (lf 8781695128555888640080) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 1876163) (lf 3342661)) (node (node (lf 94567664795780) (lf 122608298573866) (lf 94567664795780) (lf 94567664795780)) (lf 105015844192414) (lf 16040943819) (lf 10939072540)) (node (node (lf 1253401) (lf 846774596010393614) (lf 1253401) (lf 1253401)) (lf 15906480325) (lf 1153054011731837136) (lf 711647907975233552)) (node (node (lf 126456052375714) (lf 1153052357497307172) (lf 126456052375714) (lf 126456052375714)) (lf 974871) (lf 2089087) (lf 112155286634524))) (node (node (node (lf 13221798021) (lf 918833286473154612) (lf 13221798021) (lf 13221798021)) (lf 16443220149) (lf 7315693637) (lf 3490145)) (node (node (lf 711647915559436422) (lf 127557510332520) (lf 711647915559436422) (lf 711647915559436422)) (lf 8412634141899923931268) (lf 9298240007368016167084) (lf 138551552344092)) (node (node (lf 1302559) (lf 1153019371074240532) (lf 1302559) (lf 1302559)) (lf 8781650092016033906830) (lf 16443547829) (lf 1080943082922639376)) (node (node (lf 1053944578930204834) (lf 1153052357631524902) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 6510288921) (lf 3187075) (lf 6442827804))) (node (node (node (lf 79790579942186610048679940) (lf 1144052852273938528) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 16577388711) (lf 7047274535) (lf 3277173)) (node (node (lf 114358941237384) (lf 140753864646772) (lf 114358941237384) (lf 114358941237384)) (lf 128106595147973) (lf 140203773485263) (lf 131954482479150)) (node (node (lf 237593) (lf 1153012775078117412) (lf 237593) (lf 237593)) (lf 114912858316945) (lf 2007273) (lf 83565970948120)) (node (node (lf 3154468903) (lf 1044939579100823602) (lf 3154468903) (lf 3154468903)) (lf 1728715) (lf 3195173) (lf 1080977167783411740)))) (node (node (node (node (lf 1204357) (lf 112155286683688) (lf 1204357) (lf 1204357)) (node (lf 925741) (lf 1071984267280367720) (lf 925741) (lf 925741)) (lf 778319) (lf 3375413)) (node (node (lf 1400971) (lf 1062972118612672548) (lf 1400971) (lf 1400971)) (lf 139100906021045) (lf 16175145161) (lf 107212048171024)) (node (node (lf 954862087049461892) (lf 936852085713534984) (lf 954862087049461892) (lf 954862087049461892)) (lf 13893197963) (lf 141303419363565) (lf 1144026468625399884)) (node (node (lf 88255274414891845003001860) (lf 1044939578161299492) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 102762089264516544363790356) (lf 141304224768189) (lf 837756396002066460))) (node (node (node (lf 2483200005) (lf 1144046255204073512) (lf 2483200005) (lf 2483200005)) (node (lf 64324987412501) (lf 8781713156148537688168) (lf 64324987412501) (lf 64324987412501)) (lf 1892547) (lf 3359055)) (node (node (lf 112161729888388) (lf 1062965521945559082) (lf 112161729888388) (lf 112161729888388)) (lf 139650796011678) (lf 9224444023324234301610) (lf 107214463729692)) (node (node (lf 14563877013) (lf 1071960074937548814) (lf 14563877013) (lf 14563877013)) (lf 61028331806735) (lf 16577880243) (lf 819734300642738192)) (node (node (lf 2751782949) (lf 855781796875747366) (lf 2751782949) (lf 2751782949)) (lf 2023641) (lf 14093884496544902529118) (lf 131948911853596))) (node (node (node (lf 2617368583) (lf 1135007169977778230) (lf 2617368583) (lf 2617368583)) (lf 9002857884217955877012) (lf 6778560549) (lf 3228009)) (node (node (lf 1187857) (lf 130856850522222) (lf 1187857) (lf 1187857)) (lf 13893181639) (lf 9298240007367613317292) (lf 98966985670696)) (node (node (lf 999903581552459918) (lf 1044939577087557652) (lf 999903581552459918) (lf 999903581552459918)) (lf 53331750412361) (lf 2023543) (lf 819734303461523472)) (node (node (lf 1417261) (lf 8707664936990316838954) (lf 1417261) (lf 1417261)) (lf 1777865) (lf 3178761) (lf 98962489376796))) (node (node (node (lf 84122371432583) (lf 116011094360078) (lf 84122371432583) (lf 84122371432583)) (lf 1482905) (lf 16040927463) (lf 3219847)) (node (node (lf 12013707411) (lf 846766899026231304) (lf 12013707411) (lf 12013707411)) (lf 128107132035269) (lf 1080995317913796814) (lf 98966986031156)) (node (node (lf 794653) (lf 9002776810074652622884) (lf 794653) (lf 794653)) (lf 132505178579145) (lf 1908953) (lf 900803493189877784)) (node (node (lf 7449468967) (lf 8707800049377184710706) (lf 7449468967) (lf 7449468967)) (lf 2056347) (lf 3326245) (lf 139646433230876)))) (node (node (node (node (lf 1204359) (lf 139646432821288) (lf 1204359) (lf 1204359)) (node (lf 11216124825265393434640) (lf 140753327587436) (lf 11216124825265393434640) (lf 11216124825265393434640)) (lf 1826975) (lf 3424567)) (node (node (lf 13624500363) (lf 140751649669156) (lf 13624500363) (lf 13624500363)) (lf 1135011022429913260) (lf 8255283307) (lf 878304192119652376)) (node (node (lf 10671562903) (lf 140750240153608) (lf 10671562903) (lf 10671562903)) (lf 12249052440094493458500) (lf 141303419363537) (lf 138551552344160)) (node (node (lf 1026919682631049378) (lf 8707745998485074772004) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 8117540287063797563540) (lf 141304224522429) (lf 86867861291036))) (node (node (node (lf 10000343173) (lf 98962489376814) (lf 10000343173) (lf 10000343173)) (node (lf 12685058227) (lf 1153055660998295662) (lf 12685058227) (lf 12685058227)) (lf 1990819) (lf 3424597)) (node (node (lf 81605370651179753903570950) (lf 122608298639410) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 1663171) (lf 139104396091627) (lf 109964249595932)) (node (node (lf 3959660571) (lf 855774099086278676) (lf 3959660571) (lf 3959660571)) (lf 100949364644900102929432590) (lf 68727329169461) (lf 954842291477118992)) (node (node (lf 7046766631) (lf 1044938478783889446) (lf 7046766631) (lf 7046766631)) (lf 2023623) (lf 140204578824383) (lf 94564442800156))) (node (node (node (lf 11208302727) (lf 7600977402648716738632) (lf 11208302727) (lf 11208302727)) (lf 1396180759362289702) (lf 16443613413) (lf 3195245)) (node (node (lf 5435957263) (lf 17181409375) (lf 5435957263) (lf 5435957263)) (lf 8486430125394151096454) (lf 62129856700463) (lf 13087014952)) (node (node (lf 253981) (lf 9003074038853966594068) (lf 253981) (lf 253981)) (lf 53331750412305) (lf 2023655) (lf 8855355968876922372112)) (node (node (lf 7315234853) (lf 140750106214442) (lf 7315234853) (lf 7315234853)) (lf 1007699) (lf 3326217) (lf 102261024309276))) (node (node (node (lf 110511187435657) (lf 1004392886789505044) (lf 110511187435657) (lf 110511187435657)) (lf 105016045559987) (lf 16040911015) (lf 3506557)) (node (node (lf 1220629) (lf 8781388844198808289288) (lf 1220629) (lf 1220629)) (lf 119311039013001) (lf 1974385) (lf 107214598307894)) (node (node (lf 794641) (lf 7674647265562168016932) (lf 794641) (lf 794641)) (lf 1080978823360118984) (lf 8523833403) (lf 1143997876691763224)) (node (node (lf 61026049810447) (lf 1153055656971763762) (lf 61026049810447) (lf 61026049810447)) (lf 6510321741) (lf 3309863) (lf 86867861422110)))) (node (node (node (node (lf 1335435) (lf 1080976068271767592) (lf 1335435) (lf 1335435)) (node (lf 100617462112403) (lf 140753059168360) (lf 100617462112403) (lf 100617462112403)) (lf 876647) (lf 3178821)) (node (node (lf 11611021445) (lf 122608298541094) (lf 11611021445) (lf 11611021445)) (lf 105015911309471) (lf 16040960235) (lf 1080971123154092056)) (node (node (lf 12282159251) (lf 1153055654153191432) (lf 12282159251) (lf 12282159251)) (lf 15906480331) (lf 141303419314385) (lf 1144052856904466556)) (node (node (lf 30239724216359) (lf 8781695104366632828964) (lf 30239724216359) (lf 30239724216359)) (lf 729159) (lf 9445872513900345131196) (lf 98959536488476))) (node (node (node (lf 1351813) (lf 131948912312366) (lf 1351813) (lf 1351813)) (lf 134702859460787) (lf 7852597349) (lf 3318163)) (node (node (lf 113809185431691) (lf 14966833340) (lf 113809185431691) (lf 113809185431691)) (lf 97926681115943859833552900) (lf 139104396091565) (lf 116561319460892)) (node (node (lf 12550627475) (lf 8707628896098669903892) (lf 12550627475) (lf 12550627475)) (lf 8781650092566125297862) (lf 16443662517) (lf 6641539514444890226704)) (node (node (lf 57727112224777) (lf 882809991709884454) (lf 57727112224777) (lf 57727112224777)) (lf 6510288981) (lf 17249067261) (lf 102258474074140))) (node (node (node (lf 11208417415) (lf 8855365009061525962828) (lf 11208417415) (lf 11208417415)) (lf 12282388631) (lf 16443547813) (lf 3162479)) (node (node (lf 9731956873) (lf 134155385421940) (lf 9731956873) (lf 9731956873)) (lf 57729259970569) (lf 132507192090831) (lf 109964249595950)) (node (node (lf 6509813785) (lf 855775199671664676) (lf 6509813785) (lf 6509813785)) (lf 62128917192777) (lf 2023669) (lf 9298239956233342550032)) (node (node (lf 12684992677) (lf 1062952878098710578) (lf 12684992677) (lf 12684992677)) (lf 1810643) (lf 3227925) (lf 927853678659469340))) (node (node (node (lf 900803498022609030) (lf 950352990869733412) (lf 900803498022609030) (lf 900803498022609030)) (lf 103916399648939) (lf 13282160193960349040680) (lf 3441023)) (node (node (lf 83418980840616371454885892) (lf 855775197792616456) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 7969930299079227113608) (lf 62129856913489) (lf 102265520914490)) (node (node (lf 417827) (lf 104466222448676) (lf 417827) (lf 417827)) (lf 1080978823225868432) (lf 16980598971) (lf 83569326538776)) (node (node (lf 385065) (lf 936856487249707076) (lf 385065) (lf 385065)) (lf 8389369941) (lf 3244331) (lf 7600959365160463040542))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1134993975838244894) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7583686673) (lf 1062963873886077008) (lf 7583686673) (lf 7583686673)) (lf 16980353229) (lf 3244337)) (node (node (lf 5033287691) (lf 122608298524708) (lf 5033287691) (lf 5033287691)) (lf 138001528610987) (lf 132506789404873) (lf 878288798419763216)) (node (node (lf 810731505810817156) (lf 8707664918298619166728) (lf 810731505810817156) (lf 810731505810817156)) (lf 5302231115) (lf 7584194641) (lf 927853686511222860)) (node (node (lf 1351717) (lf 1098981674178215972) (lf 1351717) (lf 1351717)) (lf 1728659) (lf 2072701) (lf 86864505847836))) (node (node (node (lf 1409359877) (lf 131948912312360) (lf 1409359877) (lf 1409359877)) (node (lf 1482805) (lf 8781713142954398154832) (lf 1482805) (lf 1482805)) (lf 1876131) (lf 3375433)) (node (node (lf 112159850840196) (lf 950367284923760682) (lf 112159850840196) (lf 112159850840196)) (lf 139650796044470) (lf 16040943787) (lf 13086556188)) (node (node (lf 10268893333) (lf 104466222268430) (lf 10268893333) (lf 10268893333)) (lf 15906611405) (lf 1153054011597586640) (lf 79167521783824)) (node (node (lf 126455045701766) (lf 1153055656032239652) (lf 126455045701766) (lf 126455045701766)) (lf 103367511432038938879508502) (lf 1720444884832141406) (lf 113254932480028))) (node (node (node (lf 1105927) (lf 9298113875234985246772) (lf 1105927) (lf 1105927)) (lf 12148056213) (lf 7315693605) (lf 3514795)) (node (node (lf 7600770206283894702214) (lf 127558315638888) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 8412670170696942895236) (lf 8855504637150434525356) (lf 139651063988252)) (node (node (lf 105014032031887) (lf 1062952876085444628) (lf 105014032031887) (lf 105014032031887)) (lf 1712209) (lf 16443416757) (lf 8855211853688846254096)) (node (node (lf 1053936882281627786) (lf 1153055656166457382) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 14564368585) (lf 3252619) (lf 131948911902748))) (node (node (node (lf 79791760605864921497911300) (lf 950352988990685192) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12282405017) (lf 7449927719) (lf 3252619)) (node (node (lf 3422724115) (lf 140753864745076) (lf 3422724115) (lf 3422724115)) (lf 128107132035271) (lf 140203773452495) (lf 138549404860462)) (node (node (lf 6509797401) (lf 6567806592340562624548) (lf 6509797401) (lf 6509797401)) (lf 132505178595529) (lf 17248887001) (lf 810731499300290584)) (node (node (lf 3154468879) (lf 1098982774629367858) (lf 3154468879) (lf 3154468879)) (lf 2056403) (lf 3227941) (lf 1144027563506122780)))) (node (node (node (node (lf 1335429) (lf 113254932529192) (lf 1335429) (lf 1335429)) (node (lf 335889) (lf 140753059151976) (lf 335889) (lf 335889)) (lf 1040479) (lf 3506485)) (node (node (lf 1663115) (lf 1071979317867429924) (lf 1663115) (lf 1663115)) (lf 139100906021037) (lf 1080992019110461640) (lf 89620398440472)) (node (node (lf 954862087250813060) (lf 1044938476770623496) (lf 954862087250813060) (lf 954862087250813060)) (lf 8634004080183119200394) (lf 132507192107217) (lf 113262784675918)) (node (node (lf 88255274414894044026257412) (lf 1062953976670814244) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 102762974726248130400632852) (lf 139105067245757) (lf 900806791724777500))) (node (node (node (lf 4630683653) (lf 94564442816556) (lf 4630683653) (lf 4630683653)) (node (lf 64324987297813) (lf 9003074085033454960744) (lf 64324987297813) (lf 64324987297813)) (lf 1990891) (lf 3457359)) (node (node (lf 112161729937540) (lf 1071972721200316458) (lf 112161729937540) (lf 112161729937540)) (lf 565315) (lf 1941613) (lf 100066497314844)) (node (node (lf 14563877001) (lf 140750105985038) (lf 14563877001) (lf 14563877001)) (lf 100949364644900102929465414) (lf 16846315699) (lf 900799095143366672)) (node (node (lf 22542605918217) (lf 8560090982201348735014) (lf 22542605918217) (lf 22542605918217)) (lf 1728711) (lf 141304358985967) (lf 138546786926620))) (node (node (node (lf 4765048839) (lf 1144014369366736950) (lf 4765048839) (lf 4765048839)) (lf 1499191) (lf 15906709733) (lf 3309929)) (node (node (lf 1140973577) (lf 134154580099188) (lf 1140973577) (lf 1140973577)) (lf 15503794375) (lf 1957999) (lf 100066497314856)) (node (node (lf 999903581552427150) (lf 1098982772616101908) (lf 999903581552427150) (lf 999903581552427150)) (lf 62127843434569) (lf 8523800631) (lf 837748701971038224)) (node (node (lf 3020251173) (lf 1044938479052324906) (lf 3020251173) (lf 3020251173)) (lf 14564270233) (lf 3211529) (lf 837769590141796380))) (node (node (node (lf 110510650499207) (lf 122608164126734) (lf 110510650499207) (lf 110510650499207)) (lf 12215287960) (lf 16577798375) (lf 3391869)) (node (node (lf 12013723795) (lf 855774098280972296) (lf 12013723795) (lf 12013723795)) (lf 114912455598217) (lf 1144046262788374734) (lf 107214464090164)) (node (node (lf 204817) (lf 1153014974101405732) (lf 204817) (lf 204817)) (lf 114912724066449) (lf 1153056760913527000) (lf 918817891967795224)) (node (node (lf 7449468943) (lf 8707908135768241799218) (lf 7449468943) (lf 7449468943)) (lf 9224371956932425629850) (lf 3162407) (lf 1144046255204073500)))) (node (node (node (node (lf 1335431) (lf 98962489376808) (lf 1335431) (lf 1335431)) (node (lf 32439284441139) (lf 140753461805166) (lf 32439284441139) (lf 32439284441139)) (lf 12986944728738600517712) (lf 3391803)) (node (node (lf 11611021451) (lf 140752454975524) (lf 11611021451) (lf 11611021451)) (lf 138551150198964) (lf 7315742763) (lf 918841536568459288)) (node (node (lf 10268893319) (lf 8781695088973470040072) (lf 10268893319) (lf 10268893319)) (lf 12249124504285802504266) (lf 141303419347177) (lf 139648916504672)) (node (node (lf 1026915284114751620) (lf 8707800041680603316260) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 9003002018649834406036) (lf 139104664527037) (lf 1144001175226662940))) (node (node (node (lf 11074084997) (lf 100062001020974) (lf 11074084997) (lf 11074084997)) (lf 12148170917) (lf 8929278100447367282850) (lf 3490133)) (node (node (lf 81605370723237347941498886) (lf 1062972119552196658) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 46734412161093) (lf 132507057873101) (lf 112163272884252)) (node (node (lf 10671579283) (lf 8707601874500905631764) (lf 10671579283) (lf 10671579283)) (lf 131405666967695) (lf 112434676543674628493180980) (lf 79171279880208)) (node (node (lf 57727112241161) (lf 1062952877293404198) (lf 57727112241161) (lf 57727112241161)) (lf 1630359) (lf 9445881521099734106334) (lf 1080958476085461020))) (node (node (node (lf 13355786375) (lf 8855355999663247949896) (lf 13355786375) (lf 13355786375)) (lf 1396180759362289686) (lf 15906676933) (lf 3244397)) (node (node (lf 139273) (lf 17181696188) (lf 139273) (lf 139273)) (lf 1646665) (lf 69826438094895) (lf 139651063988264)) (node (node (lf 6509813789) (lf 1153055654958497812) (lf 6509813789) (lf 6509813789)) (lf 53331750395977) (lf 2023607) (lf 954842292282884112)) (node (node (lf 11611234469) (lf 1062953977073467434) (lf 11611234469) (lf 11611234469)) (lf 1007691) (lf 3162383) (lf 1144016568389681180))) (node (node (node (lf 684626317392527492) (lf 950352989795991572) (lf 684626317392527492) (lf 684626317392527492)) (lf 105016045559979) (lf 15503777959) (lf 3359103)) (node (node (lf 46732801155093) (lf 1153011673687425032) (lf 46732801155093) (lf 46732801155093)) (lf 128107132035209) (lf 62129856946281) (lf 1135014320695902262)) (node (node (lf 303139) (lf 8560090981101837107236) (lf 303139) (lf 303139)) (lf 941365585509941392) (lf 17114833147) (lf 711652306692849688)) (node (node (lf 61026049777679) (lf 127556101046376) (lf 61026049777679) (lf 61026049777679)) (lf 8389402717) (lf 3326247) (lf 810734800788160542)))) (node (node (node (node (lf 1597579) (lf 1080977167783411752) (lf 1597579) (lf 1597579)) (node (lf 6863008549520194945170) (lf 140753864474740) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1892581) (lf 3195205)) (node (node (lf 13758505093) (lf 950357389318963242) (lf 13758505093) (lf 13758505093)) (lf 140200551866551) (lf 15906726091) (lf 1135014318682636312)) (node (node (lf 10671546503) (lf 846766899428884494) (lf 10671546503) (lf 10671546503)) (lf 14027432133) (lf 9445818464107210014928) (lf 684626310076760080)) (node (node (lf 88858040197222780681601030) (lf 1153049058962374692) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 974937) (lf 9445872513900345000124) (lf 100059182333980))) (node (node (node (lf 1613957) (lf 138546787385390) (lf 1613957) (lf 1613957)) (lf 134702322573461) (lf 7047258181) (lf 3375457)) (node (node (lf 87420906365063) (lf 116011631607876) (lf 87420906365063) (lf 87420906365063)) (lf 117111747322053) (lf 132507057627309) (lf 13087014940)) (node (node (lf 12550627467) (lf 846774596413046804) (lf 12550627467) (lf 12550627467)) (lf 8191291231262545068174) (lf 16980549861) (lf 711647912404434960)) (node (node (lf 7046766601) (lf 1098982773824061478) (lf 7046766601) (lf 7046766601)) (lf 5973385289) (lf 141304359002353) (lf 109955994992668))) (node (node (node (lf 13356032135) (lf 1135019264605683788) (lf 13356032135) (lf 13356032135)) (lf 16577388723) (lf 15369543845) (lf 3285391)) (node (node (lf 14026940559) (lf 17181696190) (lf 14026940559) (lf 14026940559)) (lf 57729796874249) (lf 140203907735783) (lf 112163272884270)) (node (node (lf 253969) (lf 8560036937906308562980) (lf 253969) (lf 253969)) (lf 53331750363153) (lf 2105591) (lf 711652306021744664)) (node (node (lf 15906218149) (lf 1071960077353467954) (lf 15906218149) (lf 15906218149)) (lf 2056413) (lf 3277077) (lf 112156629106716))) (node (node (node (lf 900803498022609028) (lf 1004396186398179364) (lf 900803498022609028) (lf 900803498022609028)) (lf 103916399648923) (lf 108807456308923179341512744) (lf 3473791)) (node (node (lf 99516071190675) (lf 8560036922513145774088) (lf 99516071190675) (lf 99516071190675)) (lf 8560226109437932765320) (lf 7584211049) (lf 1144021520219095098)) (node (node (lf 1351843) (lf 936852087592583204) (lf 1351843) (lf 1351843)) (lf 696403) (lf 17114816755) (lf 810731502253277208)) (node (node (lf 3154452497) (lf 1044942878306795588) (lf 3154452497) (lf 3154452497)) (lf 6241820701) (lf 3309867) (lf 900806793335734302))))))
set_option maxRecDepth 524288 in
private def p15688 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x67a0bec17d0431086e0be821a834305e40d041c182f6070215cc2af05710aee15782ba857b0abc15e418f82ee063a198c40d06610dfe1bf838e8817102c20b440f881e169a2d4c40f0b5116b620785ac866b103419a432f881a0cba199c40d066506360bb818c8bc3191c2f045dd8cce17722e8c6670ba1187e336861e8bcb19b42f2463d8cda1952315c6710c550f6633c83d88c37186c330463b8c361942312c61b0c49176e31e85da8ba718f42e945df8cbe177a2ebc66b0cb9172633585d687b318ec1ec40078b92001a11dc23b0a5603bc12e822287270f1c201839295b704540a545ab881e16aa569c3cf15a501fe0c2807e8b4700bc2d14a8982f62a22541c183150529b60c08a6c94ab060c52a4225830a0892278c18309e106660bf819885830ac416042c785620b1a298c3850a6103ce1c380f2832b05fc0ca419782fe065a0c9c17f032506ae0c081aa8387060c0e141a78302069a0d2c1810349068e0c081a287370e041cd439587020e521ccc38107310c3e15a830e85870ac41614a37811628da162c2b105890cfe208833e85ab0acc16a41cb8306072a0e2c1830389071e0c181c6868310441a0433d88220cf21a1c41106850d1620883448b6f104c2db4223830a088a10fc185043d08860c282209477061451d414f882a053a0a4c4150291052e20a814a8b73104c2dc4ac18aee2b020e4c18303912a1e0c08a8695b3044c0984151882a0542554c29d04dd19d61e685c30c5312342b7414d882a0532310c4151551162e29a858a8c1712c430586208b170dfc200858a862b18dc33a42e185960c5417086290c5519ce229848e8b17162c07c867295af06744dd40bb817602fc0124ad5848609ba2bdc57b0af210da569c11500ea04c23f9c1550fe52a8e12182928cef19e420786770b4d2a7e2ba8aa28c2f2a7c30b4ad18aea2922559c415059a0da45594477882a0a8c23b4acf813e00921c6c37f07190e5e1e48396853f104c14f4901876e04c231bc6470c6d23d648b88f503622402316c6790c591d1e108820f0e8d2a9e0c18aa6956b15bc55a8a78959b05b43cc81fd105d0e5e1c0839687270e041c94a9587022a52565c4070976166a564c555090a15ba563c3bb0ade123416a4ac5880e166a561c57d05422b0620985bd0aa616e254bc2a108262a5a3f9c16d0fe50e5e2a08396957f170c2924a4b882a2a5a12cc19d04b10d9e1b38a4a8ab70c2c1f7429d882a0a7214fc29f0ab5198e039806d0049184e13986130c7319c430b46118cf218421d3c6790c720e9a317c6630c5d292610b8a48957b28f40124abb86d60d0a55cc489086e12d625a857b0b350e5e20283968cd3095c30ac6690c292ade2aa8551086d2ad61c2857f0a6116ee2098583054216ea559c0c3067d2ac61c08403072d2abe1c0839687270afc1c94a9d87020e4a322c6470c8929ae24e850b14d501fe076821e80fb01f4004807e94f3122454e454588da113c53c453d8a7a151421b4aad8b82154c20985390a7e15dc55649db842e276a556c5b71557136c26f8436955304e405d8148954f12840e34aa58c7e202e33c86768f33202c3cc4aa3881e153c2d34aa18a9e19ba521c2cd060519ce3398a43071d18d631a858b0cd219ca314c6710c51290e3348634853b0a740908a42901705b4405466f881e15c454c85a70cde2a7e338867a953b154c2098485086e160426d85b6953714e429f8436953315c42c54a97822a290a0c5c03103152a5620182bf072929560468a549527129c275455b8b0611de2ad85b88353060423b81a8950b06045498265077611dc5424a938302069453bc55514ed2a4601d80ac951f00ec51e80a4951b16742f14a6b889e131a0e4c4a1011a076c0e440af94d61792055c0ab001602ba545c3cd07752a2624c81f5010a0702543c47114d92a1602f81a6950702440e3431b87de28f418d80ac8c4718f43114a81863a0c9c1f74a7f81da00ec083446f88de10da168c2d1004929f6157838b057529ee1e383ba94f3142c24741a980be06a253bc47707750e4602183908c9b199c326413d827e04f4012460b8cce195a164c2b1064a0b222d1c2af08920e2c15e459d8cd6182a1efc59d07be168a53ac2b1059129ce02f83ba8ccb197c3324a7194d61952537c24102fe00f40ee819294db01640d34a6b8cda181232dc1a3034a004c21481ca8b97172c32d45ef8cd617ba533c17f039a299a534c17f008a117c0cc4a67807a064a2f9c17f08ba00f40cc45c58b8a17ba2e3c5c70be52996159805b067611cc16a4a638bde19ac3014a618b8e193423e45fb8cda17ea52fc2b1008a117c1624a5d8562011422f82c68bf319ac2fc4a5b8cce1882112c52b044929660bf804508be065a52bc03d0149179e33385e68b8b1714324847c94ab129c0e344cd8bf219ac32944c9899210842664a5382f601340f881a094a3115c2cd4a4f809611940d048f1836a06b44784a4b8822292a526c2f105ca0eea319c4a709d90c1609c802485ff0c141d582fe87230ac41c8845b0591128e25284a307dd120e33886328903120c20c8480862b0c1c18a4a4b859a0d0a278c4a7039513be278842909dd292609a8272948f12ac1f74a4588c6126426c4a438276052a520c21704ad28fe10b8230947b022c04783ee947703b41114a3982ee062a51bc03b014d) (q (ReplayFast.packedGroup 6 0x46e08d8148933b06e459d48b7882622da4b1c3f316c1062e04689ae8243048453c40f7878203da0bbc17703150b4e1a1834105a62c4a197c38114f5048e1a682cb065d024e1f78093024523d609d84150afa101c1f748e182760522198c307066122de1c182b307a2154c1dd488d916e223411588e08c6b14d431a837e835f06bc47a81b7037a258a4afc36f16d1245e51184fb144923fe275834491d3135426886ea835f245c4e081af13391c1e1b98b68871f23a41c7895f037223fa0abc1570d090a1614283ee8e0729440f1410f868e2bd408787018e020d2c1ab87028e031c1c1a68700821f0ac415a810e96d30ac41598075079e0bf2578c36b056a0acc5784af585620acc57a4b6787a20e0c159855702320eea5b2c1550d7d0c360b286be817b02f4186833e96c7170455d4b61877a102a19cc09106711ba600980a4859300fc22b82c88dcf1b9c3748436954f02345534a63895a10da10cc04d14c505f60bc821882a7054c104817c96bf038c0524b53801e02b222cc03d08b1065e21081968f0b114c01e8196838702340e140fb82e603ea3bcc16502da1de20bec17d082a1fcc3c281630f692d461308b4f88e2069210dc529043523762298037032d236e2f585d300c922f603388b58ba617aa452c5c9016d227617b807890f7056c3ca487188e206aa333c5e30bf22a2220bc47100aa06aa120c497038105f645e828b02a607341138241048608d4122817d16a5093e12782ab96a21fd2127c155169d05f620a8413055605f4127888711ba21ec45a844b005a14a40738667031d05f620a84130556221c46e887b116a112c016852901ce063c2f1859d02fa067444e8b5d0346105c46d8059114a07d44384b5d88ea06925adc05903452d3e0b187c4917b2d3c45e4b59892612c25abc32d14892d4e20a8b5316ab1fd40aa87c496a710540b18b5182da1e1a5a7c413082a09a4156482d80aa069a410c0550345207e02a881588e2069a407c4110826203c40a84110826203c26a8820901f134c268880e90271044209882d1026135c40f473f82da05a439f47258f2a05d4392415f82be05540b1873696972d2c3c18b4d82da1fc25a5c1551693058c3d54b4780961c825a2c475034d2d0e2f28b418c0a085259fc49903812cf627f877788c611fa39dc04d03ee1c8623381a0874b021459b417180ce174430341618c7617da0a9c26d02c2054c1d287aa82c3105459f878282b305643f8877702e21cea0acc15902ba058439041598ef605643a1415382a62cf259fc4150fe2059c3bb4b3d82ae1dea1d2c15d0ec1095623a8a6c8197024402c80ca84a709541d282529677073c59cc02914712cde24c81e9042a2be40e04b35809a1194531c1eb042a298c0d04419883210742584b3380ce2cc631285d4965f135c2d4433185960d341984b1d8a56088a42ec03301ba2c7242cc85910ae0d3442e485586b20d4c1ae885490b30d2c1ab8858898712742614b2d879210142a08a9c85e70bcc2288039058d2cae1e1834d08152ca633f86810c5e1914197839d0815040e1e58073020604c2528c08d039527b601c845105e60b124d7c1d7007a02b2482c405080e29d222dc45708b60f7a474c1bb036a06fc47448f9920a06f40d888f8920b26bc0d78904939700dc22cc459032d25d622e81948a9310142a48a51153925b64b681d11341255e115895683a727b44e581d312e9259e4b381d1039e25e24e6c01b0219259e4e681d512cd2c9e01d810c964b11d456f4b2387ea102a590c3f506b2102a58fc3f506ae102a58ec089014d2c6e020804507292c66216843109d92c5e1b684bb0a4d2c5653b81aa96270c340124a95878e2a52182c3c70605053601d803f072902ee58680bb023f2c340a7814d023e0c12588c08901912c3e211822081830b4c060833e92d707544b54b0d826e046c0a54b0b89ce0ae2336c1370cd92c2623f8067160f174c327461795a2185c54f4b05826e0fba581c33706f12c0601980a68e8f047c3a34afb897a0f7a118c37f15f608c257fc1cf03aa2742552c5ab154a102a57ec3f306fd2a6610b874c82f705ec0e7818a8cef19dc205438d856e0e3218ac31515312a9e0ed8aa695f718dc3074669953e044410b854f0cd219f257cc5fb0c092bde2e584b08cef19dc31f410f880e12ec194410b821e00340854af5879a123417d458b8ae2162a579c2b507dd2bc6271833c95df1154576c49d086d139e31285ec89cb139c272843695d72abc54e859b02062ba622b82c485ab0b541dd42c188b60b02573c08901490ed61da830295cb0b3419e4ae3822e04c21dcc3ad077204c2161c03f05852b86165865c95bf01640d54add8b7a15dc55dc5530b6d2ae622f8a748c8718bc3214391891a0c0c17f83b5072219d2546c49d098d29e6151814a949f00fc16240f787fa03dc29a837e91e30a842c185b88b5b00ec05243d787ae16b231ec493087611fc258863d0c950ce625381c68247128c19c830e823b048c08e47478236009233cc14902760a9a338c441147119b608d80f28cd711d40d54667951a05f2330c4510589197e04680ac8cbb0c1c197465b80860b1202bc0570775047608e80248cab121455c42598a9e0962328c5c114f1191e10487468b4f104455d418b889a062a20bc1830cb50e3e0d988f0843306dc527419f82f2) (ReplayFast.packedGroup 6 0xd4c087869c8d5f1ae420a8b670022008c00f80190d5e05b403546af85622cb40088023003e00645eb816d0d5d2f5e1de83f302da28743638575170a0d1c1a68b690d692f560b686c695eb22dc388c16d0d21043e35c834d068e043c57a87048aaf0dcc57a454d85621c42207c54d0aae103c37c47118e2a2cb43884bd385620044011801f00321abc59686c495e7059c38a430d82e60c32387c57d15e51ae635c870e916f045445b46b982da1ae2579c41502762bca082c3cb02092f462508a828c37186c3004aeb8a6a2baa587cb0f03312f3e203855a86670d4c26883328f671e640fe87b284af085c54f86810c8a19f430a854f14f60e8412b4ab382920fac5594b8787d60ca2082c10507312c1608a82a7029529ce5398b8695fb0e1c5824a4785ee0df2144ca47051108fe295823e9483184452042e180562bf215bc2b705c12f362098b5d101e0f9c55d49ad833a26b25e5c26116b9184e3098252979306945ad81a3085a002408f4141803e008c0a08af2978f14ec55544c5889e142c2624a5384ea08d4110427b84f209ec54041f183e2013452980b30bb617d2176c31f05d90c6e01f831a978b11445274bc38776099458a416188ca11fc0b08a529783175c26c4bbf87962a7253ec02f14f904a6029812900ed086e073821a977b11942e24bbb80722ba215dc44d0576139e27381768c6305943e6438d8c620e32570c747077516a62ba85a886670ccc4b14ab58aa62ad21ebc54f02472cac26b863f0c5a202c1eb81228c6318c43168ae09773154c4784bb78a8e2cd215fc1150c420afc33144a5894a0c3a3abc3f506961d5a22ec3cd0605010622e804095fb10fc57e45c58b8a06822d0c4bd0b8616825daca1713aa07cc4dd408b8116029a5d9c115029111ce1dd84a308e52ec608c811505492abe0898aae9517123c2ab8a8a95ff2bfc4c181d112d129461b9848d14a20e3a5d7c06d00ea04a416a4a85901e098c5424bad83da13625d5c11511c12ca601a810c84e7085c1398a9e8eaf135c1838b29165d1cd63ab816d0e690cce199863e8b4315f414785a08147026c051802494c70e0c1c283e507ce298a5d4c451058d278618982db0571261e30d84d892e306a40d5805d077519e633c82ac9293119c0d68218814b029439fc08b0291057e0af873f0e4924fe009800b00f124ce49f8933130e08b44b8493f93c224fc115894893c308bc11489e0974f13ec5ac44f989f22d625d2c265082d01f609782f900f922d601588b500cd2e8e0428a89016e176c2ff4a958bee18040d080050381100e061836b171d0afe07081370291053608b80bf0291040603a83cf08060afc54a836f029a0bf4080809905a11c8e0b681690e452e860b4816d0e952a663a78a990e9528ee48982dd140508fe11f8a3a973f002400a810d00e12e7610f807f01de04c25cdc0eb028122d645a8176973306642298300967702440e5482f967607f4104882e966310fc16e806916620ae25cbc037172b114c0cc4b93870e0e040864b918a5608825c7c1150c42052407281370cc5010612580409173088c45c43338c5a202c1994b8d89c615dc5b14b8b849228925c4c04d03d60682421c38b045e210a5c3ca7705a912a625481c4970b153c33b410781d6041a5c1c381070a152a199c33506660e8c1eb43b7876e05222dbc5830b6d2bf616e82b88cdf0a0c27846358a6a18d428fc39f0cdd12ae25581c686db0db424684bb0a3d21660b2885895d70ef457e438d877e0e3233dc0dd0cf501c61e78070823704dc08d4ac795922b1a32ac40515d50e462e1865486930f341c842e186920b82111c387070a088a59ac3c9156102f61b480bc8917122c59a4b81807a2db259ac487086d2bce1c18af288e711cc2764b138a362cd255ec30b0681156e208855a8c3f187c325436386160d8c5724aaf8762045c55e43c787ea2c4a1cdcaaf07360f1c52f4b7f8c3617da0a6c3cf02992df60b187da968f06cc5a34b7b818204f25bcc9af0049288e15285b88c8f014401242c3863e0b0a0cbc03d011a075c0cb81c68417191c1058a230e892dde0fe87ac95c30d245704b7582b6058c0aa877296e7186c2f64b7186e6149a5b7c79b041e1ca25b6c1d714f12dae4f489510452264a41eca5f107a0b125b0c4ab061d0b4615982d0907b115c0f14827839e2622408c827107a0844408482783fa08144134b3b902207e43cc48ff885a0acc21882b511fd2ae60448051018901160228ab8966b143c2db48e3848e01060208198901f068c0d2805d14ed198640788e285db0bb4330423981da08e41114b2380a201da589c3070696135c56ccb290b5529ee1a58b2294f302340544a5194d20bfa512c45d033102f616680bc8ea70d5c3a9420b8c8e082c3cc4a23842208343cc496d85660e0c1dd47d992da0d2c3ec4a1d8d0a05d435f49d98d46058c35f49c1812e027401249af8796040456c496d86920d5c3f1472582be1c924a6c9e5129a08b450d491587520ec4098490192da1cf60ea81cf13b103ce08980f28d77245450e81bd13250eae1d589008d630c0c17e845114e919ee028803300f118e63a581630e7909ce33d863904e51abe35d86bd004901ae35886af004901a6034800100d501c608b807102610e361fd838c90b305bc0b98736902706d459a480f901e204a42ac85510b1))) (q (ReplayFast.packedGroup 6 0x6c40698b8910d5034e10d8039006a22ac1c0805100f20b5c17784591152140c16488ac8137086c01c818100aa01e417788a90136034c161409b87060e1c10d803903020154012818d0702112404d8a75083e086c02a83e9076206ac130807702a2099c31c4459888206c4232847e82b306340e6802d006a22ac220822f031e17ac3118159043500d610d818d039a0e0417988a70062113422c803510ee1594458822f031e17ac31181598b460f4c18882d7127e2c0201ac45904360fa41d8812b006a01dc5918055113205240d6815882130e041c3812b006a042222cc21b031a028407188a908b20784450446f8716168c1e983570fd1116610d838105e6229c2268031031a07340c388ad03c60c4c22c887708de089c122818f116217ac31185a288df086c1c082f3114e159442188b085871124435421b90ce00a40dc84c50bc617b42f7863b058622a410d88af0a6e22644518b511156110416f8b3c8437219c16188a9005206e426285ed0c76086c29488aa88a305cc034421b90ce0b0c45480d9005206e426285eb0ba60e04236821b09b2060400788990096019c16b82db1752229a10dc867058622a401481b9098a17ac2e98623031a0e041c383af075222b41fa88a708a200fc23782c70d620494050810904350b0e4338557058613922abc8670aae13922b1c5131605139627288aa8aaf06e401484c50bd6174c255886b0bda18ec2f185ef08822cf4457840d1132012c232817d00ce081c23f453783da2d1a294c1b90a120b7c24044c5831a073451c844b088222c42b288aa85870e04161445987020e1c1218b28852b090c22c421b87620ea40988430831b06344588563116506362db81d5115a16ac0c68227045e116443b418d898a112c4508385031a178c2f4859d0cca14a42c3853708b20a5443b82710436227c1eb88a28a6f08d4121889f0aae21da294c3810592229c2dd82350486227c43b8529071614da2ddc3810592229c22c88770716211c2c988b28b6f1e642d5c1bb035a06e4455889910ce105c13088a28aaf086c2a6c271053113962b488b289b30e141c1844f15d913161c080310592229a161c2d705ba0b7c45382c3115112ae02480cf00cd11be1c0803f17520bb416b88a901b201a222cc03b172511260198383070e0224323435f88ce1cec5bf84d8850f297c0208a9c818b0d7c1b08856803f271c51881b71239006600c801f01890a16143828488671564237443190b21c8c3b981750e3d10b616c83048853139456e44258dc605b4355440d8112037c19b80590191102e0fa8ba2880300ac598430580620c1215dc03105750fd622289e086db170c1b642bd889a0af2112c1d10449086e116821a87e3127426243d784b6294a1eac0dd15710f4e2248a7c879723fc00843c7806e2e2a1d1c1df08b1025604a8b60873b0254255439595e200421c9ca6d08522a0a1aac011158d0cd61e58654857b00c415e4331822a040c05d430d80662b9a183c033011a2d7a182c44d161605da165c0551689092e01f82c9064a0c14574423d888e28e2112c1e7010a09020b3c23d04fe03c41124111845208b44d3410f888e2ce2082cb750ef21d7c0b9879480d72a74125839480470ff41c9401180221b8c0fe86d48023043c008802300d61a0c5ea406b8046109401186b9086210b438d84e911d21bac216841500320a7437c81ab02e61a841e8811512da1b5c0ce855f1389008e08286ff116e05cc34a4011820a01ac0088123021e059c35c834b07ea0c1c186854f15b2153c0b5834b07ea10342688331078a044420586770c7e0f541d382cb00450cc60b5833507860d2c1fa840b0c7e18b419880b117561a4a19ac6930dca1c1c36e430d82d60a7436d402380461b720b5c4d7078e0d2c1fa839f0746102c321865c82cf041435c86fb02d60a7437884250dbe1c3426b854f02ce16ac33f86810c5e1914205839d078a0cd434b80b1175505ae35c83530e02155c384416787e20f4c1fb870f0801055e2a985c10b6d048e0ba816d0d0900460ba80110246055c34341238246004400f80190a9a059a091c011020a1acc0b5868880230044082806b82da1aca011c5570dc9004608786b9084a0a7418682b5070623d40088023003e00641eb816d06aa1b1c03586ab0a9e15c40918b850d6a0f144af8690884b154c3418b190b750f5e1868431086610b421286c50dee1b9c579869f116e257c38e83d70e091a0e2a985c111e1185e1c589468a9b03245d5440f8c8229ea200c7150e161d5c38e43f993aa074450a4355869a0d4c35a85570d85059e34181670d090c3618686bf08020ffc2a6430d87ee0d5212bc3ed0b350416082830d16ca095a186c105061a1a6c45b8719082a2d9c37a86bf0c2e09b437743938a6a2a8212bc6cb020b0414087c16302da1a8a082c30d15ea0c3435c810f0e2215cc20a83d1022a25b4082863f1016103c54f8bd4820b0fdc595810512c605b41a386b516d22872082c3f7165610545b3816d07ee0ac40088023003e006436386bd00d61ad45508533020a0e4c35682570d6d043e20a830d0d321c7434f8b670dee2a7c3408645021e0d561fc83f317a5043e35c8b2b0e0a1a741a3835506a6043c5b4875c8d3b258c0b68bd28d330c3435c82b1165a1abc35086990aea1a744b1863f10162cbc349469d8d72) (q (ReplayFast.packedGroup 6 0x4845b185c10b0209ac271801109be0f442a98389012a288c190856f155a0a5c5d88bcb09c6004426f84db0242104c005810916260eec0ab84bf0812024c5c7808f07de022c51b80330755023e047830e8127051c049415788aa2ec42658157064e0294547813082af00445c781471501002e29381c502ae1c0c278800b144907160e289750b4e0afc052432184d600441e885c10aa6104c24685650ca22ad41c2819585aa087a04ac1550c7a059413685c10aa60f440ca856f0be618f40b2826d0b82154c478812116c6138c1e881950ade2d342c08bcb09be104c1c78095021204bc0af40958c7a17042a988f102ca09b40908b6309c600441e881950ade2ab42c084db0712196404a82790a4e0484209815f00220dc4071809d012e10241878aaf07de2e4c098409591e2055c2938413012a057a18cc31906420fba04ac37101c6027420480951726245232cc29b12ea295457f87f2832b04845b185c10b022f2c2718011091215942858ab504ea0a0c32a819515fe1e644c481ad1375195631881e285ab005408982d482af17cc0f140198b82154c0ab88f109b6006421b816d0d910ad607c823080330ad400c428585460a12323c16d105d05960b2816d0efa07f43bd46438b82154c47881048c7b05b4408439f87d20522118c217147e08c430683a1073e2902260c4c11589024e204809282fb17bc0be42cf859e13ca31cc12116c518be55385c4850f026456742858b8209a42c0406b80d60a1a04ac095050901ae52f806a873709941318a72850f2c6c1438a250735139e27382bc849b10740e0418582fe0614126862f0db118c601e8b948c5f06140bf89328b4f0e3c57f8798876f00cc072434189c6030c1b583410b4e0fac1db462d80362c9a097c12f175d18a60468a90897321cc440822d112110464418875045a224a021c4b909762cb455b80430cea2ba20a0c0110b62104406181408497092c17f40138012004c05646138096119458445e993a607bc49145b1856a16c22e2c82713a90cf615982b5067a00422dbc08d0b6d16ee2908b5d071d16c615985b1002116e600e8b528037006c00680ac8b6f00cc05645b583d626a22d5c5ab12dd16c61b5833e8043003c010810c8b5f0054004810c814b00cc18680a48b57073c0e889a28b47161c0e889368b3b002c4e643e387c6263c0e789d687c707444b543db87b60f8c2cd4587927a0754498436186c21d141ac874086c30d841ad881c8b07154c2dc45818aa604842dc439d858a0e6209fc1c7073a071409f83ee851b03ac5cd828d021915fe51e8a908aaf0f342a985c10c510386028833701c20242298c4f716b1032627b863c812302440644245879a09bc122856e8a5311040de8a388a071f7c0b9876e89cb104c20884ee89b314e4298434583a2033c0f3822515f20852164c85d12250b0e10b81b1833a184a00cc2b300220e5400c84e3068904860d88121043720d40b687b882430b240908583036215dc14b82c3043605b40aa87f684370fb456d81150b06086c2c083ed0b6205245d08b3b029a068c5da42c38aee160c14b81b10242086c164858107da1f3426c8115058616c40a48b3b16b62ed2161c2c903621f3416184d982c61e22164c1b105921d9c0b6877e859306c40b9863082430fb4090826b0209072e026846503d617120d8c5770b060a5c2bf82c90362072c08284d904d608844ed87d102c61e2a26cc1050b0609ac15241cb8b061e340b187d483630b242bb8583052e0fb41f38413024206c43e787d502e61dac56d83d10b621e844078ad70f7906c62c1857f07da048411082c90aee0a5c0d8817302ea086c0e589db15b61da20e5c3ed024216042c183e7082616c44f182170f761da40e5872c8363160c2bf83ed024208841648577052e16043e889db042e16d44ef87c5036226ac0d18b5b04de045c0a442c989ca051416484d889cb160c0b6815505921fea26cc58302da131640c81fd10710b262bb8583052e15fc1f682c9024208840b2816d098a276c56d8780898b05940b4816d0b0615fc1f68121044216c44f185b50b62160c1f681210b020f9c209821715321e0441b81cb87a20454407862103962ed21c1c66302610b262bb8583052e04140b6826b0afe160c11087f9054a276a163cb2513750b0e1f68ada843716d42d789fa83e705b40aa8806836307dc0f98925167627220c7c9b3035a06d40d9897d13ee2e5c484418d83de0852069c1b501a505663e481fd0f5d05461308b5a82130e141c18aee807307a459f40358c461964327841908fd00b6016887d14de2282016c02d10ee042410d402d806a22ac220821b031a0e0c1c3802d007221ac0dd8033098a178c2f685ef0c76034c44c818100aa00944e0893f05ae2cf44518bcb115d034e2328b888073086c06e8051006a22ac0698039036201dc44c826b104100e610d8449007222c40c2889f04521b3412288a081a700cc10d409b80a201e201cc09b031a0734016803511561104117818f0bd6188c10d8039114e0f4c16c80e3115100e610d818d07060e1c01c8899030201544e0409b831a0734016803511561104117818f0bda18ec2f185ef02b2229c04d80d3113100e601a88ab08ca06c410d80390bda18ec2f185ef07022e244358151058e0b5c17784590a1222a20a8c4270891034e01a88ab08ca) (ReplayFast.packedGroup 6 0x244c0dc802906fa143c50b8303140628ec59e864b0c9e17942e98177095607342e282bf97a224ba15ac989089e146415a81cd05a10ad60a78a03089a14641be82d7068e06e401484af16720aec18285e30bd60fcc4b185f90ba61904255862b125e0c5c18a8309142e00e455389d484cb09941dd41a1857200bc4a540d18066234c46b80e316da27540688a0f036a26ec02a812900f20ba417a8bc281a3125c07182f7061a0df41bb867b00aa13d4289832b125e26ec50b82250c3606c204dc09b141200cc5b689d501a2149c1b040d1941228544f68a0306c20c4c29282bf1019026e0198a1501c62db44ea83f901360b5c17b8379141e24bc282808501a20cc204dc03301c62db44ea8a1506fa0ddc195809b125e06841128a0f0a4217f427085c7105a0ad20d0c4f511ba0c3428981d700aa285c5da81a0861b00cc071889c818b0c341ad80c48707297c1768a0300562ccc0aa437f90620d2c4194379942a283c21d8505007a022406f80a903ae275424b837f1376103450b8521167a118c0f483790c920cac5e0437f83ca119423f863b15290636067818c8677282417680d908a10cde27b877686632cdc50b82bf042a181c301864d0bf2070420d841d08fd0afe0f381e5057e24ba18ac50f1605026e01b809a861f11b4339430d861a0d643a9430d8eaa0d743a8430388ae293a176c2df05b6283c5e28a0285a70cb43f242d1898e12842e242c983ce2752163c56112e10b0e50b82bf84aa26ea0d0c9bb09260d7a027c46b009e068215ac0d313750a1619b863284e700cc591425983661c9a103c2110e4d080610082130e51080610382010e4d08ce11984d109a61f02121c7c503fa1eaa0fac0d501b207d2119c7ef0f9613543f341c583ca079c0f481c4843b08443d541f5859224ba0f9c76509a61dd20e7c5a3039e161a0f8c1b312c907661b2830b16f6156a076c0ed164d071650b82c7125d004600880c30b620f2a07fc0ff043a19b2081c10316f106c62338bac832b15d41394187867a0b4a0c2c43b0a61032627e80c882db07643144169805214a20b2c55109b1055e06e830c82ab00ac1fa414f807e0bb20a3cadd09b6137c5c680111535050e2e08ab4828306045e44135810a07c2064c1f516ad024e23180c881230b4418140178cda04543108382801718f40058165002e05b40aa8090808715041cb84050b8612d42be80430b3502463f881fd0fe9005e0b6814302da05a40a380170b4a09b408a816d0c42040c1358091054e2b6c586814f07c204cc1f680bf0282009437686f30dfa1b8436985750585024608a8621020605b409d808f029a004404880250dc207f43694091975603744d7401784da0e0420a83d102da05a400b875b0d161a342a98683050a18e4048818709c6137c0ca401784da04541e8816d020609ac0ab8093030a22dc00b81870dda1c4c37e86e10da604d42b982c30de5061e2e081091569061638b82a70e320cc20abc16d152e055a0a1c82303fa20ea084c5c10aa6022c2a3853b155618e207cc2a70175024e13683d104422e445ce807f084601d459a839c802f2b0c00b40918aa6170431c8557178e022e1e48543091215ba010c48d0211005e00b802080b7138c5b1402380b60cec04840218b7a15dc2a9841507020f242028541072e2cb42a4859f0ade196c1218a4d022a0076090847704dd005e1cb8541080e16f42bb84c11546167a005c08b0016008c00e863d02aa09ac00b8b4d02da1fdc3fd87f9026a15d410b81b116a9005e1358b4d00420ffc0f985c302da1fdc3fc80f9002e14cc2b280930466183430786110c6e0dfc1d0825916a9024e0c381890fe612f4049812b0b75005e2e1801704122b32084c07506e61172010c16d00421fda045c26d0045002e0aa800b003a05b44044023820a007631e800b02ca00740b4826d02860424011826b02da0ffc3a6874b0e9e03e456881350115008e084811507a2105413582a715b6053c1f083e907da191c2e18022821304240b681478e9207f43a14109822a0f4420a8bab02da0424417414382da055a011c4bd0046166a084c5c3097a168400b83dd004715742b28b7107762994290401d82ca002c011810902da0ffc00e886510a2212409a857501f209ac4268a49011718642f08142803b022c135801c8117022c420410984da0592011c29d02ca002c011813b02ca18f4005808f029a068c084814702da09b40ab801d109220a4431883f01f2135c1c6885b00ea294200ec021003a07f440b4157905607f4420414782da2184136885f00422112084c16d014220ba04ac481160e01a2049c28f1295023e0618baa811709ac429884b082a0f44153884f042e2b6c58683e9043e203c4d6882a8047008c0b4816d0eb1008e0b4816d0eb609b43a580230e9900861ff85350a3e162a00ec837004609b441a4019862a0dfa00bc28f15f5002e31e816507a217042a98413071209b4090858116c6138c1358bcb0016008400c8bb10116159421a8389084e152c007801d011e10d41c484270a9614cc010817f001e007400b83ff0a4e024c0538b1700f20e3c36686cf056a1b42049c0e30261022e0c180170ade0d5428583dd0b360a5c32a808a803309b400c408f897612f4056401982422d8c21a842709be055400c408b830605fc14d8aff0309002e31e816504da)))) (q (q (ReplayFast.packedGroup 6 0xc7c501844506222e9c32986570bde17e452d853705c226ec50784710f0a075c4ea822514da24ba01fc913000a00fc4c481b900520c4419183251412280c22682db060a0ae40e685c50c4a175425582be807f00141888a151312111c0ea8913005206e411e85ed0b962e9c50b803f1412141c06c84b1092e275452a80a10e4d00fe50a8913007e26240ea891303721e6201fc005062228544c4844703aa00a40dc823d0bda172c5d38a170bd6188c18f8a0305c2283c236803905720b5c15e85d303c602840c184a7050a24bc067804900ca1cdc3428005062217b42e58ba7142e11b401c834711a223541f9896306f618fc320832b090600fc043808307b2125425980f70b121cac29e8a18807f178c2e4815d016900e627a85130962124c50b4005807e02a450481f513120014040824310ba00cc497807b141e110428481bb014e0b5c05c80ab015a02f401c40b9839a076c4ea81e7010a085430386030c9a17e4126847e814f2824507800510ba24bc0408bbb14060b6455382c90f7d01ee002885d015228244c48081048602e403d82eb014e03145358081089e26240548a09000a217412180b900f6029c17580c5098611b424e82f900ea01bc46988d701f60d6428140fb8d861b0421b857b13822adc0b280ef077503164978a09142e0d0c28082d2814f001403a892f0102090c2858367142e0cb40b9877080f70014121808101522824227885d125e00cc0fa80c510aa0cac03d85b9151a006c0c3407b814e140403d40c5800a21744978033015228240fa8081048613d42858a17065a01ec2dc801b030e1f643ee407b806626240e681db13aa05ec20581ad008e01ec4dd826b10e102e606280aa8153001404080a9048502ce52c8a02814f151450b4005800a00fe1d18080800b244c05380b301720b5c4c48243000a283c17f803f01f6073432f85c481f703340dc81690bd603462e98450800b02e404082430c5e001201cc7a506961e9a002c2d7019a26240dc802906f2076c4ea80051672112c2b28a18800b03342f185eb0bf2174c2558067125e00140258039058502e616b8081131206e401480df125e12ac2e785d50bca18ec05c8a0f088205a459e81cd0662171205cc9890372053c18a8a03039a05da059c913016628244c481b90f4606e412183570f4902ce0538081019a244c4c481b90606037c501892f009202cc5078a3b06c2073445a40b380920c0c50189890372146418a8375039a076c195817713aa178c04281e71149029e4c489130102090c05581cd014e0b5c0598a0903ea1cc41a583590e661ce41668171049502ce4c482b5141e0c240b440a79226020412180a7141207d4176872e814f244c15a82d1141d026e289830e81032854121808110ba24bc04d80cd01c6282428380a71312062c4ea83f9092e089404281e70bfe18042ed85cb02c60f1c05c8a190696110c25840a7814e06ec0d68a0f103e26ea053ca151412141c05385270f59029e4f68a0306261e9204dc08110ba24bc0198a15048602ac053808d13aa078c0f3809b01a228240fa872881032854121891302aa062c01e89d5010202cc504850701f6283c29381bf0f5903ee50a8243122605540c589d5007a0204059845305de06cc5ca89bb044e08dc47189e31296039c0138145125e08942fe85dd01f5051612a814485df2854121891302aa062c4ea83f9007a02040598a090a0e03341a2892f028a09544dd804b03ca0e0c10a82d70c0e180c2e885f900ce000c1204145942a28242838a170a4a07a43e340b3819a037c4978049044a02140f385ff0bb6058c0594081814e0204044892f019e012411281e70bfe176c05981450e4905564898a150486262401481b903aa043c2f585d302aa033417780cd06760b5c22842ef81be24bc024817300c905564898a15131207540dc810f0bda18ec2f585d30c4600a405581e3011a029c01f8a0302aa28241778a17062e283c2828a3b08b212ac4dd840d125d0c5e289856306fa24bc16b84aa85df244c0ea81b9021e179430285ed0c76178c2f7844709f614dc0c689bb125e2a1c5078a3b066d05ee4ea85c5074903160ed89d5039a00cc46988d713da280c0bd8a170a16031417582f90ac20c5a0bdc03311a6235c28081e905de0b5c17582f902f606b44dd8ba5062f04a41dd417b82f60c142f2835b16810bbe01982bb035a01e402a89ba857705ec2f185f9151219ec49740a9931200cc257834701c60e2450781bb05de29e405489d50b8a02040448377125e285c0f3850f151a0df4264845b05ae0aea177c0e30712283c0dd8347095e07340ed89d506ee285c2878b0306fa24bc16b82ef03ce021415dca0302f60aec18285e307e6258c2fc8641038218ac24d831686ef0e24507844103760ddc16b82ef167a280c32585e502f50dde0f48389141e13fc0dd837717760cac5018a4516e605ea1c4c519148d0d7e196835e86ff00ac21f84ab160e2cf21bcc44f141205c42638a8d093e285c572850106fd0d864c48441122601240dc8029140628ec25588b50baa171431d8b3d0663295450b43159312113c28c814f098e2a3450184a1142e11344ea85c50cce26720b8c2d7037200a427a850b142e1e640ed89d503d22cdc10a800502e10c2622081b9005217ac2f685d30c7612ac59e892f062a285a168c9890882) (q (ReplayFast.packedGroup 6 0x2c12140f980161e5a007c26d001e0a2c005817301171d8c0fc8764801f09b4007800b02e61daa007c26d020a10c42a68271001e09a400581730d1e1a4404e80f880c705cc3ba400f828a003c031800b0faa09b43214063801605140078063041a02a2031c7d505161ed2007c145001609b43b9887b001605140a7826d0ee609c42e0855304d2003c3f483c10f56022c3ed816f00c61cdc1a081190fc603ec3ef414f90220516136800b02e604a63b281fd0ec1022e2468244801f17042a985470792022c2ab8ad5046a2edc1cc82b1058a003c0a1411981420a62087c00b0f2503fe005878e81f70fec15b401987fa0062070c2df117a05a2049c09301c103de131826481df03bc10f40e1940a243416e89fc81b7003410f40d988ea2a4a064c61b0191035e00486e8819f07b45de40c7811a075c52b40c58052236c08740bd80161f1a02bc05300ad02e601b8a24816b03cc33140b387c22e1a057c00b0f5902b613681048153002c3f540a7879a117452182ce8137002c3e2400180160002049c09313fe0b7c485409385b20b6c487408787a209ba041cb770f8d0016100800481032dbc10181fd0e4d01f606f852680f71054570407983ae295203bc07712460794490407783ce16d2032c2dd095501860da88fa80a3233c45f838b10f1013e238856d058d00fe2f481e903ce24b201ac03511da06fc4c04035837606e44874031839a055a011c2dd06fd001639c82030f8d000e057818c8003000c1d180008007000431789890046283c0dd80031412000400283110061008e4c4800100461274001800508da142c01a81cd0b8a0fc419c831d064e07240c1857d09da167c19f82b3153500d600280350002008c01f89bb035a0c441928a03060a0b5c2a2403f88da20b2011c001006a008c0e689cb0c5d008e00083a3004500e60ef88dc8047000c5048001000a0c444c48023141e06ec018c325085a280a011c9890006282450b8501004624bc06a807b129226ea011ca17000200d40028311004626ec0d683250062280c4ea830505ae0aea018c1db0f31008e001833d000200d400288d311ae105c2388181089e00cc044867b023a0bac17c8a8b077612dc2ac848a80070194000c031141228540018a0f087614140008035000a0c4401182cb137606d42328039039a0fe419c892f01a617dc31d847f05b202ca01cc08100c224bc4ea81d70671008e00180310a4e282450a8a0f0a0a00d450b8493004607341fc8039137606d40f6835f02ae24ba01cca17141200141c9803e8047285450b849300620cf400185271412283c2828035000200dc0bf80050622013c0c2808901ba014432985cb004a175c3048023137606d40f681b101260d4410a402380a2285c01b831111a6235c03c8b2305ae0d8c1e781130046031c58a8a0301fe29a2018c003000200d40028a15141e0c4418f803100fa038c21d8505062200e44dd81b508ca01844ea81d70f3100e601b88d311ae0154335807900ee046417482f504c900c65018a15141e285c2908031137600e403ec1cd060e0fe201cc1b508c610ec282818514c2195a018c0e3006e285402a807900ee0b5c01181cd0415008e21d81850cae296c09581a0800700d400088dd039a114c50a8005062202840eb89d5092e000c0118a090a0e0f1c471807d14322ac44a5844305e612c4501865714b611ba011c2f70135000e000803511ba075c4ea80050142207c4dd81e5039a285450b84fb0006282429280228007285c27d89d5006a001418882f7063e19ec501892f0f8e111454484cd007100064c48001141e06ec0188527142a282428381d5006a001418880031376020449780dd0045018624b81e515ee2a52011c0db0e71000e4c480010062149c50a8a090a0e00d401981d500aa000c0308475094e295438181ab053e13aa001c03500aa283c0dd8a090a0e07540028311142e013c04980dd05ae01e2000ca15006228242838035000a00cc4c481d5088e0c4403d89bb035a000450b8081125e008c4ea849703ca12c432986570bf2179c12080030479008e01183388103141c06a81eb0432085453884188047001405084a7011a060c0d6803511a6235c028802307aa04a403e86a70f5a19ec59183bb004a122c095852d0cd900060d681d5088e13e40f686530cae17bc2f38721000208f203dc81f006901860f187b6809f285c5048005007f24bc55e82d2806328544c481d5088e00d40028311063e280c018803f141e14140dd823d0bda172c31d841908f900fe4c48031142a07542238479007e26ec0d6823d060a139c2f185ed077e17bc2e58ba7142e013c0f18798809f0d1c03088d111aa0234070892f03d601345c4804f033e11a41718627074e09444fd866f13c500fe02a830c806b00fc1d1803480cb0c8c0024035942a00fc01a81cd07f2295450b8a5914061114489800506221e1450781bf14760b8430f8336806b285401a8a090a0e01943db85270f0a00fa032c913006a282406c8a150a0e00fc00280a103ae1ce44ea852500ca24bc0f3872880cb244c12a8259137500d650a803f12260014188831f140611140328785141e14140df8a3b006a0b82032c005063e280c222803f12260c440eb89d5092e019450785050c160b82032c03f000a02844898065142e144c03d82070e7101ee06b891280cb) (ReplayFast.packedGroup 6 0x60e0078a6682ff2d2c0bdc00b02c606720b0c21b02721e7c3d087a907e608c2074c015070e03a458a413980161eaa07fc1c302f6035613b827d050204e2063c17f0306078a048c3cf012102960058727001608ea051c99f12ca06dc47b4071832a098c16a406f8772021a028c961133606dc479403980162df407f4005800a29a41368381000a02940224005800a091c00282490072001400788ce8073001400788bf000a003c16b83e9076221e402883d30c3a17e401c806f01c6028a037c17f070e0ebc1d482fd05f60a3c0374039800a003c0bf8381075e0ea439a803905fa230c22480d510d900e61c0873500720014007807107460bd2038c02d000a003c0bf8381075e0ea40ef81911192031c112807110da112418040398072062a037c06f0495028e06f89150145031e10782131049028e0a481048107084404140718a26121c5314005807a0ebc1d48b99075e0ea45cb82fb01c600e401e80ab170200b40bf844905ae066420f882d03ba00f40cc8439000a13d4436889b118a06d40b0403980e2299c01c8323001e01c41b780c705e90016005800480e305fc1c08387014602940388247173d00e61f283af07ba0ea419482fd00720bea052c3e907ce0f941d883dd086204140a480bf046902261f483b102be10c40a480a5122a022415b40ef8ada0eec12e80ee827f002c09f420b8056082a0e4c25f039106c62bb85bf0b06051c0a18abb0aa615bc28583df04ea003c12d81b104dd05560ca8154846708cc01242f980b2039217bc5710c690bd601681d111910566005815885e704ec0b241e9853e101415840b984d60f440ae85410aca02e40f48b4b03ba0e3a0f4c00f0346045c0f440b984d60a94095800f017205742c8826b17222dac10d40c58096031216ac26b010f021c2b742d3871e04ac137423b82ea1eaa040c00b0101059e16a82d2829708ec295816707ae052a090c12108ed0bbe02c8b1485c7086c00782e311710bb601284ef046626944f9822b14690ba6272866085c7225411588e4859322ec44b822b11cd03c6007827f01e2087a088c11112f60b244fa42e18552287c4c9822b13d10b664f2822b14350b5616a8991045a25ca16ac22f0452279a169c941126a08ac4a742d1943e264c1178950859f2664515822f12a50b261178944857b002c00782bc8153058c16480a910020d3440242c9859e0b241a787fe859f0d741a987fc8593058c40142c7801e2aa4082416382c603ea10ec00b04390b0e4e38965045626c215fc885110e203c4ae421b8016003c09fc21b03fa1e7209cc139027d07d622f88e283e307c428281f4857b1dcc3f687d10f9a19a43ea42bb814202641b8817f057600f41268149074609cc059405382360394470805304710aee15d80bf02fe083411c42bb94ce0282031c0630fd9026e3b28173013508d620a8afd02fe08e2106c247046e19b2105c43f05ba05120e6c23502c6082a03fc26b00fd05ee0e6817a8147028c10642b9839a16da06bc1cd01ad0ade0e685ac856b195410642b389820832158c1cd0c59006e0e6801a80270734009429f839a15fa14dc1cd151d04fe0e6813e814b073405241c3839a070a14cc1cd07250a5e0e6831a852707344ba4291907a0832125c24b04190a3e0e688dc851707343c24289839a0ce2143c1cd15210a160e68a5484e7073452c41df83be08320f0c1e1041907760ee820c84e30a3c10641d783ae08320edc1db0419064e0e68192838f07340e34191832208320b7c1cd02dd05960e68164812f025c106409d813a0832050c0a10419099649785b3124d00960058082802f1cfc01240118022005a051c0110145030600880c083b300440ec407b802201ea081c0110205010e008804282130044084426380222ada12cc01108650956008842884a30044201424d80221d1a0a1c0110285092e00889c0823b004408e413d802204f205dc0110175047e008811e848b00441c842418022198a11ec011086d009600880248473004414340b5802204ac05a423580161e4210cc1730ec108565a48782832b002c35481fd040504ce0ca81331609044608889571271078e0f18aff041905ee2be84a88247073c4b3822d12010046008800b0d860844353401182460e54008817a83ff0f0c58f405b8242016a091c123084a1a340ff86d4834306840dc420d80161eca0f8c1f103e9082e00587de840f0d4c1ac800b0fb9080e00586a48403002c3cd41f5922e14042838a2c83e313fc2848a2683db06ec47741cb878a0f0c3b640db81b62c3a0cec78b033a1e1a0dcc1cb037207c20f4c5af026107960d28b4f101e107c2aa8b830add072e47b81ad120507262968238814f135c55240218276105403a8ad3004207241d780a68157073405541c986e60d22053c48d080e0dbc1b684a3014d06c61e881470aa62e340aa856e834315a41c7419f8abe15a41dd81a911f225dc4ac81b711d5030e0618ab2831b10545ad839f101d061e2468b70830b0dac55f418196ba2d3c2904023837e008a0bdc00b13b105c606e827282df003c14d4165801e0a4a0aec00f052d055e2bc816482ab1214190414f870e0b520a2c1b70c2504e62c28288811706d40e5400f801e022c148882e81830c2c1b280c10ab604e409b8ace811709b40b9800f0522002c045411980161f42007c00f01f7))) (q (q (ReplayFast.packedGroup 6 0x65413c827704e20a4c4b3802d07de11cc51e8117022608e4252402d843600b414a81cf045202a200fc00902ca02e2004c0091696007c004826b02f5007e00f803714de09ac00c821b05c60b2402782c280130064004815d177204ec08a8415003e00dc537826b07a2086c040808f029a0b8c005856106aa0bb200fc3d1003209ac0048a6f006e003c04385550aa600e41d9821b022204ac0f2801f014900e60ae80190436044407a812b008604e45a5803900a2002c1fb87a905ee1ec2021c1a5003d00de537800902ba0064135800f04ea010c04381c9006d010e004815d003209d4007826b044603c4537804302562b6c46f8b4b0032013c0dc4043843629bc004815d04ea0064168403780320b4410d400994de0064135821b001e00dc2be827105c600240c48897008609d413b81110b5609ec0f44043843600dc1388009031200644c94009801201ba01bc165006d007e00c821b0146007c11588f8806f00640f0803707b609ac171800907a2086c0218111024e04ac03781a114ee006413582e307a22b7c4b881490aa601aa037c0af040a0802021c01903c20f6c13582e300120f4410d800f044214bc03f8423085610bc2a882b300e203bc4b8848f059a0bac17381b9059e04e410380ae801309ac1e881950362010c0b28008808700642be8acb001e0654021827114de086c158811104ea0b42035c01904d60aa410d800f05c201fc1684009854e006400481e115b600de1f082568013057c00c81e107b609c4007819507a206c4564826b030e02840048423070a055c2a8857912e203c406d807f043e166c19a8b05001a24141548b4b006e06b408789bd137e0e2c49d40379322262c05589348013003c0ca80a1003207840c3827107a206c4135821b0442002401b806d00de16bc19a840500d60fb458282a91696027416c898c813b06fc0f6406f806e01b400c800904d6003c037403780320784004827104d6003c110819507a206c4564821b035602742cd83ed160a0aa405a803702cd02d60078b4b14de0b4a04ec01904d60f4456481ab001209c40078221032a06c410d83e1160a0aa4537816705a62d2a01bc271001e06541e881b1003209ac58282a9159206ac0f080090a4e0dac290822104362534279800f084206645a58037036a06fc47e400984e20064135800f044207840c383db032a0f440d88ac90ac2091424483e1080a08f458282a9013a053c125821b001e00242d78b9502cd027626e81848113022407240758a0e14145024063941613fc508403980161eba00cc03902ba0b1c005801902c608540fe82aa803303ec01c815d00320204028c13b022a06540a686211496040c13a80b480330f4401c816f02ba065410d8081152e023c52582750142004407a80190f5207f43e14019877a056457585350032120c3f0840f0fcd00e601c84310072030403a800b00a209c40ca8097013a028408e85c3004a04140318503043a002c0b9876b0eca07cc2d4816b0d021dc432280c303962c82060c07500a20654218809d020a0a8c05d4075886201440b18271013a16f415e80750016032a03ac19501ad00e62de803904d6002c0b180f90102014413887d704361f4c10b8115082a07740ca8b05012e0fa4078813704821ec41e8819e8073058c005805104e200e43c6826b01d100e613580d502c6002c02881dd0ad2086c074878b042e2a7c0af867d0d02028430a8645039a094c0ff819b007201d406040e980a209c40ca8081013a035e15380ba81ab058c005805104e2086c26287ed0f2a09ac0998118819705cc3af40b182c6002c10287868153074444540898512148a028c00f14ce059404480ed00a2164c2c685950b2215a40588105015200ec14a819501aa0a040b681d9019604ac072828506320dc4447888909ee0092065c0310196030206ac0a9020a0a5407f812b01d203061c78b4a816315a42c885950b1a164c076808902ca02a401d8295001e065420a82f3053a02ec0f48a3d052e0a84060824d001619e459680b1021604b417782d30f561ec43d487a70b860ccc01240ab8716043a054c21b0152048c25c841101a902a613e827507c502262c68165015209e404480ab01ae057c2188bcf16222eca07fc1d110fd03b60ea805081d304b454240a982be292c21840518306164c2c8805101d2086c054816504ea263a074c5910b26060c10d8051015203a4117816504fa073a074c5910b26086c02881830152059413e873c815302a407489f104522552074c22f0456250a054c9a1126e08b44bc40518306164c2c685950b22086c14a80ed111a03fc0c185690b2216542c6859301da0a5410d888d0536033414f8311147a059401d800f032a02a40748319165a042c0928051016a0624080822b13de06444f54101945e067451040e9801e04ec0838bbf051901464ca899b019a0594007819503b20c4410d888d06520fac596810b021a049409680b511e60bfc2008051073603a2054c1650b2a0a542c6821b0b26060c2c880ed111a0a6c01d800f032a0a7c0ec8a3d052e0c7c09d8107051a04040db80a9132d06de10d8593030616440db80a98b8602a20dbc1d3045628a2076c165052a03b413f827511b20a5a076c00f01da2efc53f417d80960b74015820b00ce07ec0be85cc833b100448c41918802241a087c163021d) (ReplayFast.packedGroup 6 0x17042b280270086065400e81b1021201dc31c84df00b6154c20984f503ca09bc0118125025e06d401082010416025403781eb00a20b5c014807105820a24050407784d601da00ec3d10b820074082407782420412004c009012501d6004807480e7002406340718012099201ac009006900fe004803e80df00240e2406b80120ad2034c009031d019e004807680cb002414840638012256a030c009118d017e00488c480bb00244da405980122602029c00913ed01460048a02809f0024506404d801224b2025c009137101260048984808f00244b440438012234a020c009140900ee004890e807300244bf403780122482017c009125100b6004891e805700244e7402980122752013c009141d008e00489ba80430024489401f8012231c466886910de008c46040138012078a000c00900010036004800d037e0182006c009001a06cc4dd85111369003600489130a22243a003c009036a06b44c0400381020024006892b000e28440f780030076018c05e400f8516075a003c03b0012282c0048007136e11d441680090026000c03c89d112220034072801f001e13ba00fc009037e00344958049010a079c066832b06d20d9405b8a5f0bb228042e8802b00c9004e0048007136e078c00180d9001f27e42d98a14800f00ec004800d125607ac0268a0b01a617d42ed80cd001e274404280b7065606d4232813503c600f42e985f10bf6000c4fc801301c6244450a85b3000e02840e0815b092201a4274841f006d001e00480e31222282c0da80cd02fa001a009c0090006004a007c0091416000c007891101c6004e50385090049003e00484a7001a24ac06985f10bca02340e3807902d2260a006c0df00120104503800d0a1215a4505400d80060092003c2731401000e001800d000e205400740038012000c5008027122203341b98039142a282c28a82dd087e28440df881b167a0344327400d8012000c50080271222001c02c892b005e00e450a8a0b0a2a00b2001c043000e000c006800f968a148a006c003000e007c1b98a4f083e069a001c009004e24440218a0b037e001c00f84f5019a011c02c805f00ba24ac0068373142a297c28a8983142200a400980030ce100360048911141606fc4658a07001a260c0f18021001d003652f8045001a0cba021c009000e2324465805105e20b9402180f710e1010e01c802f804e0be4003402781c6001c02a8027102a148a013c2cb000f002400f84f5019a26dc0138911000e28044f68a0b01c6148c06e892b102609cc14281e2800f00244db80070012282c0138911005e0374495402f887e13d40454007801226dc0138911003e13d406680071306078c0d680dd12560ae40f58b4302ed001e00489b7004e24440bc828f172e03740eb892b13a202140268009044e0abc11b8247008627744a380e7005e001c2ef800b01f9010e00483c7048e185c509402783660024025801f09ea009c02182d7009e280452f898300a2282c16f8441140e285428a80cf1421014600f8bc4809f002427a80cd04160b6c5058039140d009e004802b0052009c500898303ea251a021c009009613d406680670baa18ec01d8a0b041611640a28a01130610f45348249142501060048a14807700242b48a148073002428e8a14806f002416b82dd058a2802016c0231421007e0168037001202841b881e3003e022201bc009005a02841b880370062031c0f18053038500de004802d0142260c0828b4b037606b40c48a0b136e04fc1338416805b028415d80ad14cd00861428522803f15a4004828b142a07544c44019849a2382008c0c915110026005800902e6090a004c00b001204a2007c02901c100361d683b4801309ac0088009001e2e4458e827d04ea003451280190b2e0f8c13840198012003c0088b1d022608fc00f83d100421594098801902de07840718527005900860af801f8022052c0044011810229bc1e881950042004413580190436013c0108039003e0f44571401f803e05bc01b800f00321604010827901e606541254039806e0654010801f00e601b409e80f302de092a01bc01f02b9008600f812b001201042b2855d04d60f4400c815d00422f344788b4b003205fc0518903037a270a010c16f03c20574093812b001201042b2826b07a200640078021169600b40c082d2805b02c4012402183c2033409280191756023c0c6807d09de002c11989a5138a246c51981af0189007e004856504d614cc00781950a8200b40a38021054e00e407a8041003e0504169803680730f440ca80390043003c0ca8009005a051c13583d104e20a4c01d80110042086c0c482ad02f60afa01dc00f001209c414985650a8209ac2d781a305a600860ca8009040204e40a3854104d62d2c047802100161e8c3d8879f0f521e9c1e1854f07e60d34053402d8012163c2cb85990a82159413583d1001e065400c802d004a010c138829300a216bc2ce81a3052a2c9c01d828705a603ac0ec82e909de0c640f84051832a004400c821b009f0ab45b5404380120f440ca8043008200e2021c00904d600b415385410aca14cc00c804301ea04ac35d803680870f440ca80398022007a016c0090a7214fc2a085650aba09ac29983d1032a104c56e8ac104aa2f2c01682a5002203d4020812b071e00de0058160805b163c2cb8599001e)) (q (ReplayFast.packedGroup 5 0x2c127800d001e14445a28007032e019a007c523009a2054025400d899e148c01f8815001e010c0d681ef006d002e08a8016801302040138025002201cc00280030016065c2b4800d002a044c4d780130142011400480df0a2a008c00b824e802709cc00d8371001100360408027004a000c0058005001a09b40c9400d8102009c01280110006002c2b4819700e6001405080970496045c00680650012037c28a801f0b820f44136826b0cf204c45c9880f00d100361b98090801700d428e8028800b10c400280030056062c00680df0a2a00fc005400d804e0094009801100e6000c00c81050a4602ec00e800d02a2039200ec55f0ad6008200cc02b0026004403986310032039408280bf041a092a00cc027004a004c04b801100e600641268104803300140158003004e0094009801100e604140b884530a22062c04b8019023e052400e82a707d60fb425682590ace0082015c003005a1474015402d804e00940098097002201cc01a8007020a05c402a824d002d00ae0138011002600a42b38073020a157c010402983422a1c0724025800600cc01e80350342147454383b68027082401340058006004421880a10132027c1b8810500a202cc15d802700e6004c126814900620a640d040038102004400180250ad200bc01380050a0a00ac01d40058022000c01c8027005e15ac2af807501be00d401e8073005a001401440398a0a017a014c0270052098408f8104805309bc0d48153060225c4014847508f613ec0274005807a09cc5348005012e09a408281a900f500b60088003005e1414016402f81c601d2016c3d1007609ac2af803504da00f4030805f0332107c4b8802b83660172010c0dd023600cc20a8097049609341cf8056800f001c010805c8023009c00882110049004601385170a1a0e8c01a801100560202008c517074600d428d850d0072012402c808101ba00b410481db0022011a015c3a3004e001c27a80dd01c606ec0278041005e0174196805503de08240ed8053005609845448499035618042308986802f046c00b4051864a0c7c13980510a4615a42924051850a004a002c381000a2972004c00905fe00a2025c1eb0095010e01681f700c500760218027003a07f4005c00b0135010e0058083004d00a600587bf03fa009e5a582010052002c09c81750e4e009c3d8820100861e9c0b587a503f20282021c00b027205d439381730ec2080c12840278402009c014c205015d009e005813904320076136801c8047037c01f4021800e06ec031401d8b82160431c805b003a154c0ca80210ade050c285825b04de0554141801314ce01aa010c081019a) (ReplayFast.packedGroup 0 0x40408005000600440398027004a002406e80e300da)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15688 : (runProg 6 (evenMask 217) (s15688,get4 s15688 0) p15688).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h24 h32 h70 h78 h84 h87 h92 h96 h112 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u80 := (R u16 Z777 16)
  have u88 := (R u24 Z1201 24)
  have u28 := (R u92 Z1413 92)
  have u31 := (R u32 (R u24 (R u16 Z1633 16) 24) 32)
  have u30 := (R u32 (R u24 (R u16 Z1639 16) 24) 32)
  have u64 := (R u32 (R u24 (R u16 Z1645 16) 24) 32)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s15688 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5281,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 Z1208 24),(R Z7778 u30 30),(R u24 Z1208 24),(R u24 Z1208 24)⟩,(R u45 Z2339 45),Z3525⟩,⟨⟨Z194,Z6306,Z194,Z194⟩,Z1500,(R Z2653 u60 60),Z3885⟩,⟨⟨Z489,Z6803,Z489,Z489⟩,Z1887,(R u24 Z2850 24),Z4592⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z7456 u30 30),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u109 (R u107 Z2129 107) 109),(R u109 Z3145 109),(R Z4997 u112 112)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5402 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1302,Z7828,Z1302,Z1302⟩,(R u113 Z2507 113),Z3635⟩,⟨⟨(R u70 Z289 70),(R Z6414 u30 30),(R u70 Z289 70),(R u70 Z289 70)⟩,Z1614,(R u113 Z2714 113),Z4120⟩,⟨⟨(R u107 Z557 107),(R Z7086 u30 30),(R u107 Z557 107),(R u107 Z557 107)⟩,(R u70 Z1984 70),(R Z2888 u88 88),(R Z4735 u84 84)⟩,⟨⟨Z959,Z7484,Z959,Z959⟩,(R u43 Z2214 43),Z3208,(R (R Z5077 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5580 u87 87) u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u92 Z1344 92),(R u49 Z2526 49),Z3759⟩,⟨⟨Z333,(R Z6576 u30 30),Z333,Z333⟩,Z1778,Z2780,(R Z4174 u78 78)⟩,⟨⟨(R Z665 u78 78),(R Z7240 u31 31),(R Z665 u78 78),(R Z665 u78 78)⟩,Z2046,(R u124 Z2984 124),(R Z4791 u84 84)⟩,⟨⟨Z1065,Z7558,Z1065,Z1065⟩,(R u43 Z2246 43),(R u124 Z3295 124),(R (R Z5108 u78 78) u87 87)⟩⟩,⟨⟨⟨Z141,(R Z5831 u112 112),Z141,Z141⟩,(R u92 Z1391 92),Z2575,Z3825⟩,⟨⟨Z386,Z6696,Z386,Z386⟩,Z1859,Z2819,(R (R Z4402 u87 87) u112 112)⟩,⟨⟨(R u16 Z786 16),Z7407,(R u16 Z786 16),(R u16 Z786 16)⟩,Z2069,(R u124 (R u92 Z3087 92) 124),(R (R Z4905 u78 78) u84 84)⟩,⟨⟨(R u70 Z1141 70),(R Z7703 u30 30),(R u70 Z1141 70),(R u70 Z1141 70)⟩,(R u109 Z2317 109),Z3456,(R Z5171 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5306 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u32 (R u24 Z1212 24) 32),(R (R Z7786 u30 30) u64 64),(R u32 (R u24 Z1212 24) 32),(R u32 (R u24 Z1212 24) 32)⟩,(R (R Z2381 u78 78) u112 112),Z3551⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z6332,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,Z1518,(R u124 Z2665 124),Z4008⟩,⟨⟨(R Z507 u78 78),(R (R Z6848 u30 30) u31 31),(R Z507 u78 78),(R Z507 u78 78)⟩,(R u45 Z1899 45),(R u24 Z2859 24),Z4636⟩,⟨⟨Z894,(R (R Z7460 u30 30) u64 64),Z894,Z894⟩,Z2155,Z3163,(R Z5060 u78 78)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5410 u84 84) u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1315,Z7838,Z1315,Z1315⟩,(R u113 Z2511 113),Z3653⟩,⟨⟨(R u70 Z296 70),Z6426,(R u70 Z296 70),(R u70 Z296 70)⟩,(R Z1621 u96 96),(R u113 Z2725 113),(R (R Z4134 u78 78) u87 87)⟩,⟨⟨(R u92 Z599 92),(R Z7140 u30 30),(R u92 Z599 92),(R u92 Z599 92)⟩,Z1990,(R u49 Z2902 49),(R (R Z4754 u78 78) u87 87)⟩,⟨⟨(R Z986 u84 84),(R Z7492 u30 30),(R Z986 u84 84),(R Z986 u84 84)⟩,(R u107 Z2226 107),(R (R Z3235 u31 31) u64 64),(R (R Z5082 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5645 u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u92 Z1348 92),(R u49 Z2530 49),Z3793⟩,⟨⟨(R Z349 u87 87),(R Z6586 u30 30),(R Z349 u87 87),(R Z349 u87 87)⟩,Z1782,Z2784,(R Z4234 u112 112)⟩,⟨⟨(R Z772 u80 80),(R Z7263 u30 30),(R Z772 u80 80),(R Z772 u80 80)⟩,Z2050,Z2989,(R (R Z4821 u87 87) u112 112)⟩,⟨⟨Z1093,(R Z7579 u30 30),Z1093,Z1093⟩,(R u124 (R u107 Z2271 107) 124),Z3323,(R (R Z5113 u78 78) u87 87)⟩⟩,⟨⟨⟨Z166,(R Z5996 u30 30),Z166,Z166⟩,(R u124 (R u92 Z1443 92) 124),(R u49 Z2590 49),Z3861⟩,⟨⟨(R u65 Z434 65),Z6779,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1870,Z2834,(R Z4416 u87 87)⟩,⟨⟨(R u32 (R u16 Z791 16) 32),(R Z7414 u30 30),(R u32 (R u16 Z791 16) 32),(R u32 (R u16 Z791 16) 32)⟩,Z2082,(R u124 (R u92 Z3096 92) 124),(R Z4909 u78 78)⟩,⟨⟨(R u24 Z1152 24),(R (R Z7711 u31 31) u64 64),(R u24 Z1152 24),(R u24 Z1152 24)⟩,(R u109 Z2324 109),Z3493,(R (R Z5178 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5335 u84 84) u87 87) u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u32 (R u24 Z1219 24) 32),(R Z7791 u30 30),(R u32 (R u24 Z1219 24) 32),(R u32 (R u24 Z1219 24) 32)⟩,(R u109 (R u107 Z2419 107) 109),Z3572⟩,⟨⟨(R u65 Z232 65),Z6342,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1563,Z2681,(R Z4052 u78 78)⟩,⟨⟨(R u43 Z522 43),(R Z6852 u30 30),(R u43 Z522 43),(R u43 Z522 43)⟩,Z1943,Z2871,(R Z4676 u112 112)⟩,⟨⟨Z927,(R Z7466 u31 31),Z927,Z927⟩,Z2201,Z3197,(R Z5065 u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5484,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1330 u28 28) u30 30),(R Z7848 u64 64),(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,(R u113 Z2516 113),Z3707⟩,⟨⟨Z300,Z6442,Z300,Z300⟩,(R u113 (R u65 Z1714 65) 113),Z2757,(R Z4144 u78 78)⟩,⟨⟨(R Z613 u80 80),Z7189,(R Z613 u80 80),(R Z613 u80 80)⟩,Z2018,Z2942,(R Z4760 u78 78)⟩,⟨⟨Z993,(R Z7521 u64 64),Z993,Z993⟩,(R u107 Z2234 107),Z3241,(R (R Z5087 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5745 u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1374,(R u113 Z2551 113),Z3800⟩,⟨⟨(R u24 (R u16 Z361 16) 24),(R (R Z6597 u30 30) u64 64),(R u24 (R u16 Z361 16) 24),(R u24 (R u16 Z361 16) 24)⟩,(R u107 Z1819 107),Z2795,(R Z4270 u84 84)⟩,⟨⟨Z776,(R (R Z7271 u31 31) u64 64),Z776,Z776⟩,Z2056,(R u124 (R u107 Z3028 107) 124),Z4868⟩,⟨⟨(R u24 Z1099 24),(R Z7601 u30 30),(R u24 Z1099 24),(R u24 Z1099 24)⟩,(R u124 (R u107 Z2278 107) 124),Z3353,(R (R Z5133 u78 78) u112 112)⟩⟩,⟨⟨⟨Z176,(R Z6140 u31 31),Z176,Z176⟩,Z1466,(R u113 Z2605 113),Z3875⟩,⟨⟨(R u65 Z449 65),Z6788,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1877,(R Z2838 u87 87),Z4484⟩,⟨⟨(R u16 Z795 16),(R Z7435 u30 30),(R u16 Z795 16),(R u16 Z795 16)⟩,Z2091,(R u45 Z3108 45),(R Z4914 u78 78)⟩,⟨⟨Z1160,Z7728,Z1160,Z1160⟩,Z2329,Z3500,(R (R Z5203 u84 84) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5368 u84 84) u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1278,(R (R Z7796 u30 30) u64 64),Z1278,Z1278⟩,(R u49 Z2490 49),Z3595⟩,⟨⟨(R u70 Z277 70),Z6350,(R u70 Z277 70),(R u70 Z277 70)⟩,(R (R Z1569 u78 78) u96 96),(R u49 Z2694 49),Z4100⟩,⟨⟨(R u107 Z548 107),Z6879,(R u107 Z548 107),(R u107 Z548 107)⟩,(R u70 Z1973 70),Z2878,(R Z4708 u112 112)⟩,⟨⟨(R Z933 u84 84),(R Z7478 u64 64),(R Z933 u84 84),(R Z933 u84 84)⟩,Z2205,Z3203,(R (R Z5073 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5537 u87 87) u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u92 Z1336 92),Z2522,Z3716⟩,⟨⟨Z324,(R Z6530 u64 64),Z324,Z324⟩,Z1754,Z2771,(R Z4164 u78 78)⟩,⟨⟨(R u109 Z659 109),(R Z7201 u64 64),(R u109 Z659 109),(R u109 Z659 109)⟩,Z2038,(R u124 Z2973 124),(R Z4764 u78 78)⟩,⟨⟨(R u24 Z1001 24),(R Z7536 u30 30),(R u24 Z1001 24),(R u24 Z1001 24)⟩,(R u107 Z2240 107),Z3260,(R (R Z5102 u78 78) u87 87)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5798,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1385 u28 28) u31 31),(R u113 Z2555 113),Z3816⟩,⟨⟨(R u24 Z372 24),(R Z6616 u31 31),(R u24 Z372 24),(R u24 Z372 24)⟩,Z1849,Z2810,Z4318⟩,⟨⟨(R u16 Z782 16),Z7400,(R u16 Z782 16),(R u16 Z782 16)⟩,Z2063,(R u107 Z3041 107),(R Z4896 u112 112)⟩,⟨⟨(R u70 Z1129 70),Z7628,(R u70 Z1129 70),(R u70 Z1129 70)⟩,(R u45 Z2312 45),Z3385,(R Z5158 u78 78)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z6198 u30 30),(R Z190 u84 84),(R Z190 u84 84)⟩,Z1495,Z2628,Z3881⟩,⟨⟨Z478,Z6795,Z478,Z478⟩,Z1883,Z2843,Z4512⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z7440,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R Z2099 u112 112),(R u109 Z3137 109),(R Z4932 u112 112)⟩,⟨⟨(R u32 (R u24 Z1203 24) 32),(R (R Z7772 u30 30) u31 31),(R u32 (R u24 Z1203 24) 32),(R u32 (R u24 Z1203 24) 32)⟩,(R u45 Z2333 45),Z3517,(R Z5253 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5293 u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u32 (R u24 Z1209 24) 32),(R (R Z7781 u30 30) u64 64),(R u32 (R u24 Z1209 24) 32),(R u32 (R u24 Z1209 24) 32)⟩,(R u109 Z2360 109),Z3545⟩,⟨⟨(R u1 Z205 1),Z6308,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1503,(R Z2654 u60 60),Z3976⟩,⟨⟨Z500,(R Z6805 u64 64),Z500,Z500⟩,Z1888,Z2852,Z4596⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z7457 u30 30),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u109 (R u107 Z2139 107) 109),(R u109 Z3147 109),(R (R Z5057 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5403 u84 84) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1304,Z7833,Z1304,Z1304⟩,(R u113 Z2508 113),Z3639⟩,⟨⟨(R u70 Z292 70),(R Z6418 u31 31),(R u70 Z292 70),(R u70 Z292 70)⟩,Z1617,(R u113 Z2718 113),(R Z4124 u78 78)⟩,⟨⟨(R u107 Z558 107),(R Z7098 u30 30),(R u107 Z558 107),(R u107 Z558 107)⟩,(R u70 Z1985 70),(R Z2889 u88 88),(R Z4746 u112 112)⟩,⟨⟨(R (R Z983 u84 84) u87 87),(R Z7485 u64 64),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,(R u43 Z2222 43),Z3210,(R (R Z5079 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5626,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u92 Z1345 92),(R u49 Z2527 49),Z3761⟩,⟨⟨Z335,(R Z6578 u30 30),Z335,Z335⟩,Z1779,Z2781,(R Z4176 u78 78)⟩,⟨⟨(R (R Z696 u6 6) u30 30),Z7244,(R (R Z696 u6 6) u30 30),(R (R Z696 u6 6) u30 30)⟩,Z2047,(R u124 Z2986 124),(R (R Z4794 u84 84) u112 112)⟩,⟨⟨(R Z1089 u87 87),(R Z7560 u64 64),(R Z1089 u87 87),(R Z1089 u87 87)⟩,(R u43 Z2247 43),(R u124 Z3301 124),(R (R Z5109 u78 78) u87 87)⟩⟩,⟨⟨⟨Z161,(R Z5845 u112 112),Z161,Z161⟩,(R u92 Z1394 92),(R u49 Z2576 49),Z3830⟩,⟨⟨(R u70 Z392 70),(R Z6708 u64 64),(R u70 Z392 70),(R u70 Z392 70)⟩,Z1862,Z2821,(R (R Z4404 u87 87) u112 112)⟩,⟨⟨(R u32 (R u16 Z787 16) 32),Z7408,(R u32 (R u16 Z787 16) 32),(R u32 (R u16 Z787 16) 32)⟩,Z2076,(R u124 (R u92 Z3091 92) 124),(R Z4906 u78 78)⟩,⟨⟨(R Z1143 u88 88),(R (R Z7704 u30 30) u64 64),(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R u109 Z2320 109),Z3488,(R (R Z5173 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5322 u84 84) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u32 (R u24 Z1215 24) 32),(R Z7787 u30 30),(R u32 (R u24 Z1215 24) 32),(R u32 (R u24 Z1215 24) 32)⟩,(R u45 (R u43 Z2383 43) 45),Z3553⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z6334,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,Z1550,Z2666,(R Z4030 u112 112)⟩,⟨⟨(R Z508 u78 78),(R Z6849 u30 30),(R Z508 u78 78),(R Z508 u78 78)⟩,(R u109 Z1918 109),Z2867,Z4644⟩,⟨⟨Z906,(R Z7461 u31 31),Z906,Z906⟩,Z2175,(R (R Z3181 u30 30) u64 64),(R Z5061 u78 78)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5411 u84 84) u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1316,(R Z7842 u64 64),Z1316,Z1316⟩,(R u113 Z2512 113),Z3672⟩,⟨⟨(R (R u70 Z297 70) u78 78),Z6430,(R (R u70 Z297 70) u78 78),(R (R u70 Z297 70) u78 78)⟩,(R (R Z1622 u87 87) u96 96),(R u113 Z2726 113),(R (R Z4136 u78 78) u87 87)⟩,⟨⟨(R u92 Z605 92),(R Z7141 u30 30),(R u92 Z605 92),(R u92 Z605 92)⟩,Z1996,(R u113 Z2928 113),(R Z4755 u78 78)⟩,⟨⟨(R Z988 u87 87),(R Z7513 u30 30),(R Z988 u87 87),(R Z988 u87 87)⟩,(R u107 Z2228 107),(R (R Z3236 u31 31) u64 64),(R (R (R Z5083 u78 78) u84 84) u112 112)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5646 u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1353,(R u49 Z2531 49),Z3794⟩,⟨⟨(R Z352 u87 87),(R Z6588 u30 30),(R Z352 u87 87),(R Z352 u87 87)⟩,(R u43 Z1789 43),Z2785,(R Z4236 u112 112)⟩,⟨⟨(R Z773 u80 80),(R (R Z7264 u30 30) u64 64),(R Z773 u80 80),(R Z773 u80 80)⟩,Z2051,Z2997,(R Z4833 u112 112)⟩,⟨⟨(R Z1094 u87 87),Z7582,(R Z1094 u87 87),(R Z1094 u87 87)⟩,(R u107 Z2272 107),Z3328,(R (R Z5114 u78 78) u87 87)⟩⟩,⟨⟨⟨Z167,Z6118,Z167,Z167⟩,(R u124 (R u92 Z1449 92) 124),(R u49 Z2591 49),Z3866⟩,⟨⟨(R u65 Z437 65),Z6782,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1873,(R Z2835 u87 87),(R Z4420 u87 87)⟩,⟨⟨(R u16 Z792 16),(R Z7415 u31 31),(R u16 Z792 16),(R u16 Z792 16)⟩,Z2085,(R u124 (R u92 Z3097 92) 124),(R Z4910 u78 78)⟩,⟨⟨(R u24 Z1154 24),Z7714,(R u24 Z1154 24),(R u24 Z1154 24)⟩,(R u109 Z2326 109),Z3495,(R (R Z5183 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5336 u84 84) u87 87),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u32 (R u24 Z1221 24) 32),(R Z7792 u30 30),(R u32 (R u24 Z1221 24) 32),(R u32 (R u24 Z1221 24) 32)⟩,(R u109 (R u107 Z2420 107) 109),Z3574⟩,⟨⟨(R u65 Z233 65),Z6344,(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1566 u78 78) u96 96),(R u49 Z2682 49),(R Z4068 u87 87)⟩,⟨⟨(R u107 Z542 107),(R (R Z6855 u30 30) u64 64),(R u107 Z542 107),(R u107 Z542 107)⟩,Z1955,Z2872,(R Z4702 u112 112)⟩,⟨⟨(R Z930 u84 84),(R (R Z7467 u31 31) u64 64),(R Z930 u84 84),(R Z930 u84 84)⟩,Z2202,Z3199,(R Z5067 u78 78)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z5490,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R (R Z1333 u28 28) u30 30),(R Z7850 u64 64),(R (R Z1333 u28 28) u30 30),(R (R Z1333 u28 28) u30 30)⟩,(R u113 Z2518 113),Z3708⟩,⟨⟨Z321,(R Z6446 u64 64),Z321,Z321⟩,(R u113 (R u65 Z1720 65) 113),Z2759,(R Z4148 u78 78)⟩,⟨⟨Z618,(R Z7193 u30 30),Z618,Z618⟩,Z2020,Z2946,(R Z4761 u78 78)⟩,⟨⟨(R u24 Z995 24),(R (R Z7531 u30 30) u31 31),(R u24 Z995 24),(R u24 Z995 24)⟩,(R u107 Z2236 107),Z3246,(R (R Z5088 u78 78) u87 87)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5746 u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z1381 u28 28) u31 31),(R u113 Z2552 113),Z3810⟩,⟨⟨(R u16 Z362 16),(R (R Z6598 u30 30) u64 64),(R u16 Z362 16),(R u16 Z362 16)⟩,(R u107 Z1828 107),Z2796,(R (R Z4294 u84 84) u112 112)⟩,⟨⟨(R u16 Z778 16),(R Z7282 u64 64),(R u16 Z778 16),(R u16 Z778 16)⟩,Z2057,(R u124 (R u107 Z3031 107) 124),Z4872⟩,⟨⟨Z1102,(R Z7602 u30 30),Z1102,Z1102⟩,(R u45 Z2300 45),Z3357,(R Z5137 u78 78)⟩⟩,⟨⟨⟨Z178,Z6174,Z178,Z178⟩,(R (R Z1489 u30 30) u31 31),(R u113 Z2613 113),Z3876⟩,⟨⟨Z455,Z6789,Z455,Z455⟩,Z1879,(R Z2839 u87 87),(R Z4494 u112 112)⟩,⟨⟨(R u32 (R u16 Z796 16) 32),(R Z7436 u31 31),(R u32 (R u16 Z796 16) 32),(R u32 (R u16 Z796 16) 32)⟩,Z2094,(R u45 Z3115 45),(R (R Z4916 u78 78) u112 112)⟩,⟨⟨Z1161,(R Z7731 u64 64),Z1161,Z1161⟩,(R u45 Z2330 45),Z3501,(R Z5217 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5385 u84 84) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1279,(R Z7810 u31 31),Z1279,Z1279⟩,(R u49 Z2491 49),Z3613⟩,⟨⟨(R u70 Z283 70),(R Z6366 u30 30),(R u70 Z283 70),(R u70 Z283 70)⟩,(R (R Z1571 u78 78) u96 96),(R u49 Z2700 49),(R Z4104 u112 112)⟩,⟨⟨(R u107 Z551 107),(R Z6882 u64 64),(R u107 Z551 107),(R u107 Z551 107)⟩,(R u70 Z1976 70),Z2880,Z4720⟩,⟨⟨Z936,Z7479,Z936,Z936⟩,Z2206,Z3205,(R (R (R Z5074 u78 78) u84 84) u87 87)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z5572 u87 87) u112 112),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u92 Z1337 92),(R u49 Z2523 49),Z3733⟩,⟨⟨Z328,(R Z6532 u64 64),Z328,Z328⟩,Z1755,Z2774,(R Z4166 u78 78)⟩,⟨⟨(R u109 Z660 109),(R Z7207 u31 31),(R u109 Z660 109),(R u109 Z660 109)⟩,Z2041,(R u124 Z2975 124),(R Z4768 u84 84)⟩,⟨⟨(R u24 Z1002 24),(R (R Z7538 u30 30) u64 64),(R u24 Z1002 24),(R u24 Z1002 24)⟩,(R u107 Z2241 107),Z3263,(R (R Z5103 u78 78) u87 87)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5809 u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u92 Z1387 92),(R u113 Z2556 113),Z3817⟩,⟨⟨(R u24 (R u16 Z373 16) 24),(R Z6620 u31 31),(R u24 (R u16 Z373 16) 24),(R u24 (R u16 Z373 16) 24)⟩,Z1850,Z2815,(R Z4376 u87 87)⟩,⟨⟨(R u32 (R u16 Z783 16) 32),(R Z7402 u30 30),(R u32 (R u16 Z783 16) 32),(R u32 (R u16 Z783 16) 32)⟩,Z2064,(R u107 Z3044 107),(R Z4897 u112 112)⟩,⟨⟨(R u70 Z1131 70),(R (R Z7697 u30 30) u31 31),(R u70 Z1131 70),(R u70 Z1131 70)⟩,(R u109 Z2313 109),Z3388,(R (R Z5160 u78 78) u112 112)⟩⟩,⟨⟨⟨(R Z191 u84 84),(R Z6204 u31 31),(R Z191 u84 84),(R Z191 u84 84)⟩,Z1496,Z2647,Z3882⟩,⟨⟨Z480,(R Z6797 u30 30),Z480,Z480⟩,Z1884,(R u24 Z2844 24),Z4524⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z7443 u64 64),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R Z2100 u112 112),(R u109 Z3139 109),(R (R Z4947 u84 84) u112 112)⟩,⟨⟨(R u24 Z1205 24),(R (R (R Z7775 u30 30) u31 31) u64 64),(R u24 Z1205 24),(R u24 Z1205 24)⟩,(R u45 Z2334 45),Z3519,(R Z5263 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5294,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u32 (R u24 Z1210 24) 32),(R Z7782 u30 30),(R u32 (R u24 Z1210 24) 32),(R u32 (R u24 Z1210 24) 32)⟩,(R u109 Z2361 109),Z3546⟩,⟨⟨(R u1 Z206 1),(R Z6318 u31 31),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1506,(R u124 Z2659 124),(R Z3980 u78 78)⟩,⟨⟨Z501,Z6834,Z501,Z501⟩,Z1889,(R u24 Z2853 24),Z4616⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z7458 u30 30),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u109 (R u107 Z2140 107) 109),(R u109 Z3151 109),(R Z5058 u78 78)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5404 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1305,Z7834,Z1305,Z1305⟩,(R u113 Z2509 113),Z3641⟩,⟨⟨(R (R u70 Z294 70) u78 78),(R Z6420 u31 31),(R (R u70 Z294 70) u78 78),(R (R u70 Z294 70) u78 78)⟩,(R (R Z1619 u87 87) u96 96),(R u113 Z2719 113),(R (R Z4126 u78 78) u84 84)⟩,⟨⟨Z565,(R Z7119 u30 30),Z565,Z565⟩,(R u70 Z1988 70),(R Z2890 u88 88),(R Z4751 u78 78)⟩,⟨⟨(R (R Z984 u84 84) u87 87),(R Z7487 u64 64),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,(R u43 Z2224 43),Z3211,(R (R Z5080 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5627 u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u92 Z1346 92),(R u49 Z2528 49),Z3762⟩,⟨⟨(R Z347 u87 87),(R Z6582 u30 30),(R Z347 u87 87),(R Z347 u87 87)⟩,Z1780,Z2782,(R Z4184 u78 78)⟩,⟨⟨Z724,(R Z7247 u64 64),Z724,Z724⟩,Z2048,(R u124 Z2987 124),(R Z4795 u84 84)⟩,⟨⟨(R Z1090 u87 87),(R Z7565 u64 64),(R Z1090 u87 87),(R Z1090 u87 87)⟩,(R u43 Z2249 43),Z3318,(R (R (R Z5110 u78 78) u87 87) u112 112)⟩⟩,⟨⟨⟨Z162,(R Z5868 u112 112),Z162,Z162⟩,(R u92 Z1395 92),(R u49 Z2579 49),Z3847⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R Z6710 u64 64),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,Z1866,Z2827,(R Z4408 u87 87)⟩,⟨⟨(R u32 (R u16 Z789 16) 32),(R Z7410 u64 64),(R u32 (R u16 Z789 16) 32),(R u32 (R u16 Z789 16) 32)⟩,Z2079,(R u124 (R u92 Z3093 92) 124),(R (R Z4907 u78 78) u87 87)⟩,⟨⟨(R u24 Z1149 24),(R Z7707 u31 31),(R u24 Z1149 24),(R u24 Z1149 24)⟩,(R u109 Z2322 109),Z3489,(R Z5174 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5332 u84 84) u87 87),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u32 (R u24 Z1216 24) 32),(R Z7788 u30 30),(R u32 (R u24 Z1216 24) 32),(R u32 (R u24 Z1216 24) 32)⟩,(R u45 (R u43 Z2393 43) 45),Z3563⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z6336,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,Z1552,(R u124 Z2671 124),(R Z4032 u112 112)⟩,⟨⟨(R Z510 u78 78),(R Z6850 u30 30),(R Z510 u78 78),(R Z510 u78 78)⟩,(R u109 Z1931 109),Z2868,Z4648⟩,⟨⟨Z907,(R Z7463 u31 31),Z907,Z907⟩,Z2177,Z3188,(R Z5062 u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5414 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1317,Z7843,Z1317,Z1317⟩,(R u113 Z2513 113),Z3680⟩,⟨⟨(R (R u70 Z298 70) u78 78),Z6434,(R (R u70 Z298 70) u78 78),(R (R u70 Z298 70) u78 78)⟩,(R (R Z1623 u87 87) u96 96),Z2731,(R Z4140 u78 78)⟩,⟨⟨(R u92 Z607 92),(R Z7142 u30 30),(R u92 Z607 92),(R u92 Z607 92)⟩,Z2006,(R u113 Z2934 113),(R Z4756 u78 78)⟩,⟨⟨(R u24 Z990 24),(R Z7514 u31 31),(R u24 Z990 24),(R u24 Z990 24)⟩,(R u107 Z2229 107),(R Z3237 u31 31),(R (R Z5084 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5700 u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1358,(R u49 Z2532 49),Z3795⟩,⟨⟨Z353,(R Z6592 u30 30),Z353,Z353⟩,(R u107 Z1815 107),Z2786,(R Z4262 u84 84)⟩,⟨⟨(R Z774 u80 80),(R Z7267 u31 31),(R Z774 u80 80),(R Z774 u80 80)⟩,Z2054,Z2999,(R Z4844 u112 112)⟩,⟨⟨Z1095,Z7584,Z1095,Z1095⟩,(R u124 (R u107 Z2276 107) 124),Z3351,(R (R Z5122 u78 78) u112 112)⟩⟩,⟨⟨⟨Z172,(R Z6134 u30 30),Z172,Z172⟩,(R u124 (R u92 Z1455 92) 124),(R u113 Z2602 113),Z3868⟩,⟨⟨(R u65 Z440 65),(R Z6784 u30 30),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1875,(R Z2836 u87 87),(R Z4450 u112 112)⟩,⟨⟨(R u32 (R u16 Z793 16) 32),Z7421,(R u32 (R u16 Z793 16) 32),(R u32 (R u16 Z793 16) 32)⟩,Z2087,(R u124 (R u92 Z3098 92) 124),(R Z4912 u78 78)⟩,⟨⟨(R u24 Z1155 24),Z7719,(R u24 Z1155 24),(R u24 Z1155 24)⟩,(R u109 Z2327 109),Z3496,(R (R Z5186 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5339 u84 84) u87 87),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z1224 24),(R (R Z7793 u30 30) u64 64),(R u24 Z1224 24),(R u24 Z1224 24)⟩,(R u109 (R u107 Z2421 107) 109),Z3575⟩,⟨⟨(R u65 Z239 65),(R Z6346 u64 64),(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1567 u96 96),(R u49 Z2686 49),Z4080⟩,⟨⟨(R u107 Z545 107),(R (R Z6862 u31 31) u64 64),(R u107 Z545 107),(R u107 Z545 107)⟩,(R Z1965 u6 6),Z2874,(R Z4704 u112 112)⟩,⟨⟨(R Z931 u84 84),Z7470,(R Z931 u84 84),(R Z931 u84 84)⟩,Z2203,Z3200,(R (R Z5068 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5516 u87 87) u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u92 Z1334 92),(R Z7852 u64 64),(R u92 Z1334 92),(R u92 Z1334 92)⟩,(R u113 Z2519 113),Z3710⟩,⟨⟨Z322,(R Z6504 u31 31),Z322,Z322⟩,(R u113 (R u65 Z1723 65) 113),Z2762,(R Z4156 u78 78)⟩,⟨⟨(R u45 Z628 45),(R Z7194 u31 31),(R u45 Z628 45),(R u45 Z628 45)⟩,Z2021,Z2965,(R Z4762 u78 78)⟩,⟨⟨(R u24 Z996 24),(R Z7534 u30 30),(R u24 Z996 24),(R u24 Z996 24)⟩,(R u107 Z2238 107),Z3252,(R (R Z5097 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5789,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1382 u28 28) u31 31),(R u113 Z2553 113),Z3811⟩,⟨⟨(R u24 Z363 24),(R (R Z6599 u30 30) u64 64),(R u24 Z363 24),(R u24 Z363 24)⟩,Z1833,Z2797,(R (R Z4296 u84 84) u112 112)⟩,⟨⟨(R u32 (R u16 Z780 16) 32),Z7288,(R u32 (R u16 Z780 16) 32),(R u32 (R u16 Z780 16) 32)⟩,Z2058,(R u124 (R u107 Z3033 107) 124),Z4879⟩,⟨⟨(R u24 Z1108 24),(R (R Z7604 u30 30) u64 64),(R u24 Z1108 24),(R u24 Z1108 24)⟩,(R u45 Z2307 45),Z3359,(R (R Z5143 u78 78) u112 112)⟩⟩,⟨⟨⟨Z185,Z6176,Z185,Z185⟩,Z1493,(R u113 Z2614 113),Z3878⟩,⟨⟨Z459,Z6790,Z459,Z459⟩,Z1881,Z2840,(R Z4496 u112 112)⟩,⟨⟨(R u32 (R u16 Z797 16) 32),Z7438,(R u32 (R u16 Z797 16) 32),(R u32 (R u16 Z797 16) 32)⟩,(R Z2096 u112 112),(R u45 Z3121 45),(R Z4920 u78 78)⟩,⟨⟨Z1164,(R Z7732 u64 64),Z1164,Z1164⟩,(R u45 Z2331 45),Z3505,(R (R Z5230 u87 87) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5393 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1283,(R (R Z7811 u31 31) u64 64),Z1283,Z1283⟩,(R u49 Z2495 49),Z3632⟩,⟨⟨(R u70 Z285 70),(R Z6372 u31 31),(R u70 Z285 70),(R u70 Z285 70)⟩,Z1610,(R u113 Z2708 113),Z4108⟩,⟨⟨(R u107 Z554 107),(R Z6883 u64 64),(R u107 Z554 107),(R u107 Z554 107)⟩,(R u70 Z1979 70),Z2883,Z4732⟩,⟨⟨Z941,Z7480,Z941,Z941⟩,(R u43 Z2212 43),Z3206,(R (R Z5075 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z5577 u87 87) u112 112),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1340,(R u49 Z2524 49),Z3756⟩,⟨⟨Z330,(R (R Z6572 u30 30) u31 31),Z330,Z330⟩,Z1756,Z2775,(R Z4168 u78 78)⟩,⟨⟨(R u109 Z663 109),Z7223,(R u109 Z663 109),(R u109 Z663 109)⟩,Z2043,(R u124 Z2976 124),Z4771⟩,⟨⟨Z1005,(R Z7539 u31 31),Z1005,Z1005⟩,(R u43 Z2243 43),(R u124 Z3291 124),(R (R Z5104 u78 78) u87 87)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5819,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u92 Z1389 92),(R u113 Z2557 113),Z3818⟩,⟨⟨(R u70 Z380 70),(R Z6624 u31 31),(R u70 Z380 70),(R u70 Z380 70)⟩,Z1853,Z2816,(R Z4388 u87 87)⟩,⟨⟨(R u16 Z784 16),(R Z7403 u31 31),(R u16 Z784 16),(R u16 Z784 16)⟩,Z2066,(R u124 (R u92 Z3082 92) 124),Z4899⟩,⟨⟨(R u70 Z1138 70),(R Z7701 u30 30),(R u70 Z1138 70),(R u70 Z1138 70)⟩,(R u109 Z2314 109),Z3415,(R Z5165 u78 78)⟩⟩,⟨⟨⟨(R Z192 u84 84),Z6298,(R Z192 u84 84),(R Z192 u84 84)⟩,Z1497,(R Z2650 u60 60),Z3883⟩,⟨⟨Z484,(R Z6798 u31 31),Z484,Z484⟩,Z1885,Z2846,(R Z4534 u112 112)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z7453 u30 30) u31 31),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R Z2101 u112 112),(R u109 Z3141 109),(R (R Z4974 u87 87) u112 112)⟩,⟨⟨(R u32 (R u24 Z1206 24) 32),(R Z7776 u30 30),(R u32 (R u24 Z1206 24) 32),(R u32 (R u24 Z1206 24) 32)⟩,(R u45 Z2335 45),Z3521,Z5278⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5305 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 Z1211 24),(R Z7783 u30 30),(R u24 Z1211 24),(R u24 Z1211 24)⟩,(R u109 Z2363 109),Z3547⟩,⟨⟨(R u1 Z207 1),(R Z6320 u31 31),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1507,Z2660,Z3984⟩,⟨⟨(R Z506 u78 78),Z6835,(R Z506 u78 78),(R Z506 u78 78)⟩,(R u45 Z1892 45),(R u24 Z2856 24),Z4624⟩,⟨⟨Z883,(R Z7459 u30 30),Z883,Z883⟩,(R u109 (R u107 Z2141 107) 109),Z3158,(R (R Z5059 u78 78) u87 87)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5408 u84 84) u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1307,Z7837,Z1307,Z1307⟩,(R u113 Z2510 113),Z3652⟩,⟨⟨(R (R u70 Z295 70) u78 78),Z6422,(R (R u70 Z295 70) u78 78),(R (R u70 Z295 70) u78 78)⟩,(R (R Z1620 u87 87) u96 96),(R u113 Z2720 113),(R (R Z4128 u78 78) u84 84)⟩,⟨⟨(R u92 Z594 92),(R (R Z7137 u30 30) u31 31),(R u92 Z594 92),(R u92 Z594 92)⟩,(R u70 Z1989 70),(R Z2892 u88 88),(R (R Z4752 u78 78) u84 84)⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R Z7488 u64 64),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,(R u43 Z2225 43),(R (R Z3234 u31 31) u64 64),(R (R Z5081 u78 78) u84 84)⟩⟩,⟨⟨⟨Z88,Z5641,Z88,Z88⟩,(R u92 Z1347 92),(R u49 Z2529 49),Z3763⟩,⟨⟨Z348,(R Z6584 u30 30),Z348,Z348⟩,Z1781,Z2783,(R Z4188 u78 78)⟩,⟨⟨Z764,(R Z7261 u30 30),Z764,Z764⟩,Z2049,(R u124 Z2988 124),Z4809⟩,⟨⟨(R Z1091 u87 87),(R Z7566 u64 64),(R Z1091 u87 87),(R Z1091 u87 87)⟩,(R u107 Z2270 107),Z3322,(R (R Z5111 u78 78) u87 87)⟩⟩,⟨⟨⟨Z164,Z5978,Z164,Z164⟩,(R u92 Z1442 92),(R u49 Z2588 49),Z3854⟩,⟨⟨(R u1 Z414 1),(R Z6712 u64 64),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1869,Z2830,(R Z4414 u87 87)⟩,⟨⟨(R u16 Z790 16),Z7412,(R u16 Z790 16),(R u16 Z790 16)⟩,Z2081,(R u124 Z3095 124),(R Z4908 u78 78)⟩,⟨⟨(R u24 Z1151 24),(R Z7710 u31 31),(R u24 Z1151 24),(R u24 Z1151 24)⟩,(R u109 Z2323 109),Z3491,(R Z5177 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5333 u84 84) u87 87),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u32 (R u24 Z1218 24) 32),(R (R Z7790 u30 30) u64 64),(R u32 (R u24 Z1218 24) 32),(R u32 (R u24 Z1218 24) 32)⟩,(R u45 (R u43 Z2394 43) 45),Z3569⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z6340,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,Z1554,(R Z2677 u84 84),(R Z4050 u78 78)⟩,⟨⟨(R Z511 u78 78),(R Z6851 u30 30),(R Z511 u78 78),(R Z511 u78 78)⟩,Z1939,Z2869,(R Z4656 u112 112)⟩,⟨⟨Z908,(R Z7464 u31 31),Z908,Z908⟩,Z2178,Z3191,(R Z5064 u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5426 u87 87) u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1327,Z7844,Z1327,Z1327⟩,(R u113 Z2515 113),Z3684⟩,⟨⟨(R (R u70 Z299 70) u78 78),Z6438,(R (R u70 Z299 70) u78 78),(R (R u70 Z299 70) u78 78)⟩,(R u49 (R u1 Z1688 1) 49),Z2734,(R Z4142 u78 78)⟩,⟨⟨(R u92 Z611 92),(R (R Z7144 u30 30) u64 64),(R u92 Z611 92),(R u92 Z611 92)⟩,Z2017,(R u113 Z2937 113),(R Z4759 u78 78)⟩,⟨⟨Z992,Z7517,Z992,Z992⟩,(R u107 Z2232 107),Z3239,(R (R Z5086 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5701 u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1360,(R u113 Z2549 113),Z3799⟩,⟨⟨(R u24 Z359 24),(R Z6594 u30 30),(R u24 Z359 24),(R u24 Z359 24)⟩,(R u107 Z1818 107),Z2787,(R Z4266 u84 84)⟩,⟨⟨(R Z775 u80 80),(R Z7270 u31 31),(R Z775 u80 80),(R Z775 u80 80)⟩,Z2055,(R u43 Z3018 43),(R Z4854 u112 112)⟩,⟨⟨(R u24 Z1096 24),(R Z7600 u30 30),(R u24 Z1096 24),(R u24 Z1096 24)⟩,(R u107 Z2277 107),Z3352,(R Z5127 u78 78)⟩⟩,⟨⟨⟨Z174,(R Z6136 u30 30),Z174,Z174⟩,(R (R u92 (R Z1460 u84 84) 92) u96 96),(R u113 Z2603 113),Z3874⟩,⟨⟨(R u65 Z446 65),(R Z6785 u31 31),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1876,(R Z2837 u87 87),(R Z4452 u112 112)⟩,⟨⟨(R u32 (R u16 Z794 16) 32),(R Z7422 u64 64),(R u32 (R u16 Z794 16) 32),(R u32 (R u16 Z794 16) 32)⟩,Z2088,(R u124 Z3099 124),(R Z4913 u78 78)⟩,⟨⟨(R u24 Z1158 24),Z7723,(R u24 Z1158 24),(R u24 Z1158 24)⟩,(R u109 Z2328 109),Z3498,(R Z5189 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5347 u84 84) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1255,(R (R Z7795 u30 30) u64 64),Z1255,Z1255⟩,(R Z2456 u64 64),Z3591⟩,⟨⟨(R u70 Z276 70),(R Z6348 u64 64),(R u70 Z276 70),(R u70 Z276 70)⟩,(R (R Z1568 u78 78) u96 96),(R u49 Z2688 49),Z4092⟩,⟨⟨(R u107 Z547 107),Z6875,(R u107 Z547 107),(R u107 Z547 107)⟩,(R Z1967 u6 6),Z2877,(R Z4706 u112 112)⟩,⟨⟨(R Z932 u84 84),Z7475,(R Z932 u84 84),(R Z932 u84 84)⟩,Z2204,Z3202,(R Z5072 u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5527 u87 87) u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u92 Z1335 92),(R u113 Z2521 113),Z3713⟩,⟨⟨Z323,Z6520,Z323,Z323⟩,Z1742,Z2763,(R Z4160 u78 78)⟩,⟨⟨(R u109 Z657 109),Z7198,(R u109 Z657 109),(R u109 Z657 109)⟩,Z2032,Z2971,(R (R Z4763 u78 78) u112 112)⟩,⟨⟨Z999,(R Z7535 u30 30),Z999,Z999⟩,(R u107 Z2239 107),Z3258,(R Z5098 u78 78)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5792,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1383 u28 28) u31 31),(R u113 Z2554 113),Z3813⟩,⟨⟨(R u24 (R u16 Z370 16) 24),(R (R Z6600 u30 30) u64 64),(R u24 (R u16 Z370 16) 24),(R u24 (R u16 Z370 16) 24)⟩,Z1837,Z2807,(R Z4312 u84 84)⟩,⟨⟨(R u16 Z781 16),(R Z7292 u64 64),(R u16 Z781 16),(R u16 Z781 16)⟩,Z2060,(R u124 (R u107 Z3035 107) 124),(R Z4889 u112 112)⟩,⟨⟨(R u70 Z1127 70),(R Z7608 u31 31),(R u70 Z1127 70),(R u70 Z1127 70)⟩,(R u45 Z2309 45),Z3382,(R Z5147 u78 78)⟩⟩,⟨⟨⟨(R Z188 u84 84),Z6182,(R Z188 u84 84),(R Z188 u84 84)⟩,Z1494,(R u113 Z2617 113),Z3880⟩,⟨⟨Z475,(R Z6792 u64 64),Z475,Z475⟩,Z1882,Z2841,Z4508⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z7439,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R Z2097 u112 112),(R u109 Z3134 109),(R Z4921 u84 84)⟩,⟨⟨Z1167,(R (R Z7771 u30 30) u31 31),Z1167,Z1167⟩,(R u45 Z2332 45),Z3506,(R Z5242 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5399 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1301,(R (R Z7817 u31 31) u64 64),Z1301,Z1301⟩,(R u113 Z2506 113),Z3633⟩,⟨⟨(R u70 Z286 70),Z6406,(R u70 Z286 70),(R u70 Z286 70)⟩,Z1611,(R u113 Z2713 113),Z4116⟩,⟨⟨(R u107 Z556 107),(R Z7073 u30 30),(R u107 Z556 107),(R u107 Z556 107)⟩,(R u70 Z1982 70),Z2887,(R Z4733 u78 78)⟩,⟨⟨Z957,(R Z7482 u64 64),Z957,Z957⟩,(R u43 Z2213 43),Z3207,(R (R Z5076 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z5579 u87 87) u112 112),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1343,(R u49 Z2525 49),Z3758⟩,⟨⟨Z331,(R Z6574 u30 30),Z331,Z331⟩,Z1768,Z2776,(R (R Z4172 u78 78) u112 112)⟩,⟨⟨(R u109 Z664 109),(R Z7239 u30 30),(R u109 Z664 109),(R u109 Z664 109)⟩,Z2044,(R u124 Z2983 124),(R Z4779 u112 112)⟩,⟨⟨(R u24 Z1008 24),(R Z7544 u31 31),(R u24 Z1008 24),(R u24 Z1008 24)⟩,(R u43 Z2244 43),Z3292,(R (R Z5106 u78 78) u87 87)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5830 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u92 Z1390 92),(R u113 Z2558 113),Z3823⟩,⟨⟨(R u70 Z383 70),(R (R Z6628 u31 31) u64 64),(R u70 Z383 70),(R u70 Z383 70)⟩,Z1856,Z2818,(R Z4392 u87 87)⟩,⟨⟨(R u32 (R u16 Z785 16) 32),Z7406,(R u32 (R u16 Z785 16) 32),(R u32 (R u16 Z785 16) 32)⟩,Z2067,(R u124 (R u92 Z3085 92) 124),(R Z4904 u78 78)⟩,⟨⟨(R u70 Z1140 70),(R Z7702 u30 30),(R u70 Z1140 70),(R u70 Z1140 70)⟩,(R u109 Z2316 109),Z3417,(R (R Z5167 u78 78) u112 112)⟩⟩,⟨⟨⟨(R Z193 u84 84),Z6300,(R Z193 u84 84),(R Z193 u84 84)⟩,Z1498,Z2651,Z3884⟩,⟨⟨Z488,Z6801,Z488,Z488⟩,Z1886,(R u24 Z2847 24),Z4552⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z7455 u30 30),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u45 (R u43 Z2103 43) 45),(R u109 Z3143 109),(R Z4986 u112 112)⟩,⟨⟨(R u24 Z1207 24),(R Z7777 u30 30),(R u24 Z1207 24),(R u24 Z1207 24)⟩,(R u45 Z2336 45),Z3524,(R Z5280 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15688 ok15688)
