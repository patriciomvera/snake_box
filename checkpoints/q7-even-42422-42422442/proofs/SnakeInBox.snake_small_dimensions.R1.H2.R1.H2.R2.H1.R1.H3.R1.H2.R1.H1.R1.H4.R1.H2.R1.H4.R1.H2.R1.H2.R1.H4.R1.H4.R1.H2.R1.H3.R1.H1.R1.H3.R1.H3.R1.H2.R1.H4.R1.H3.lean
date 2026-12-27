import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1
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
private def s38046 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195187) (lf 765702107344224292) (lf 57349)) (node (lf 105014166282383) (lf 1008916280780783688) (lf 105014166282383) (lf 105014166282383)) (node (lf 4362559533) (lf 7084360459103108497438) (lf 4362559533) (lf 4362559533)) (node (lf 1826971) (lf 1044957718626762766) (lf 1826971) (lf 1826971))) (node (node (lf 79791760605869319544422404) (lf 3228009) (lf 9002839860469435924516) (lf 79791760605869319544422404)) (node (lf 26940786647049) (lf 6862999522521609830416) (lf 26940786647049) (lf 26940786647049)) (node (lf 9445602264933327044768) (lf 927851479636181032) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 7449927719) (lf 1004417077924724784) (lf 7449927719) (lf 7449927719))) (node (node (lf 44533509398543) (lf 954870333587488792) (lf 44533509398543) (lf 44533509398543)) (node (lf 1466419) (lf 810731500911099928) (lf 1466419) (lf 1466419)) (node (lf 5167996939) (lf 7822257255745224917044) (lf 5167996939) (lf 5167996939)) (node (lf 13724904574675183108148) (lf 7674611221371986198536) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1237015) (lf 102258474057763) (lf 1237015) (lf 1237015)) (node (lf 135802102669491) (lf 900818886352863260) (lf 135802102669491) (lf 135802102669491)) (node (lf 9003002018649834406036) (lf 9371900858127027437632) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17248821441) (lf 6789167508031340363788) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1597579) (lf 3522881) (lf 936845490254381104) (lf 1597579)) (node (lf 864779649745617040) (lf 684626311150501904) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 35738356244511) (lf 8264979101420431556638) (lf 35738356244511) (lf 35738356244511)) (node (lf 1843421) (lf 122607895838776) (lf 1843421) (lf 1843421))) (node (node (lf 2885804043) (lf 3506553) (lf 7674674288259443916838) (lf 2885804043)) (node (lf 3288703019) (lf 7379562399781945344016) (lf 3288703019) (lf 3288703019)) (node (lf 116561655931074) (lf 954862082686615596) (lf 116561655931074) (lf 116561655931074)) (node (lf 13282128667113555558440) (lf 140752455188542) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 114909770817679) (lf 100066497314844) (lf 114909770817679) (lf 114909770817679)) (node (lf 8929061900174174208146) (lf 7379562404179991855128) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 100948774286038799349235726) (lf 7084387493895012302902) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7986913385) (lf 1153029265873731592) (lf 7986913385) (lf 7986913385))) (node (node (lf 6715326495144419672198) (lf 139651063988268) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 31339772813337) (lf 102259682131996) (lf 31339772813337) (lf 31339772813337)) (node (lf 2023641) (lf 1004392885984198664) (lf 2023641) (lf 2023641)) (node (lf 3293449) (lf 7674674273965792755724) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10000343173) (lf 3359055) (lf 1044949473497514064) (lf 10000343173)) (node (lf 88253503491431971867082756) (lf 900799095143366672) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953575583) (lf 102258474057768) (lf 12953575583) (lf 12953575583)) (node (lf 141302345474209) (lf 1044957720103157796) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 80999653353768227677749252) (lf 107212047712272) (lf 1153029268155433002) (lf 80999653353768227677749252)) (node (lf 12819243151) (lf 864774695634042904) (lf 12819243151) (lf 12819243151)) (node (lf 8486430125394151096454) (lf 1008908577555300396) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1958095) (lf 8559919828922833928200) (lf 1958095) (lf 1958095))) (node (node (lf 3422724115) (lf 86864371671070) (lf 3422724115) (lf 3422724115)) (node (lf 7852171301) (lf 837756396002066460) (lf 7852171301) (lf 7852171301)) (node (lf 44535523123217) (lf 954863182198439990) (lf 44535523123217) (lf 44535523123217)) (node (lf 2056379) (lf 6272559594774731063308) (lf 2056379) (lf 2056379))) (node (node (lf 101715631349897) (lf 107214598144054) (lf 101715631349897) (lf 101715631349897)) (node (lf 106115288719541) (lf 113254932774940) (lf 106115288719541) (lf 106115288719541)) (node (lf 5973385241) (lf 140752454746120) (lf 5973385241) (lf 5973385241)) (node (lf 3490073) (lf 140748226936846) (lf 3490073) (lf 3490073)))) (node (node (node (lf 9597689991) (lf 3490139) (lf 7674611236765148987428) (lf 9597689991)) (node (lf 12282290311) (lf 864770297587630096) (lf 12282290311) (lf 12282290311)) (node (lf 4362592305) (lf 864791188308672552) (lf 4362592305) (lf 4362592305)) (node (lf 1990887) (lf 950360687853895722) (lf 1990887) (lf 1990887))) (node (node (lf 113809185431691) (lf 107212584484888) (lf 1153055656971763762) (lf 113809185431691)) (node (lf 1071961176731336846) (lf 954846689523728408) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 114912455614601) (lf 139646433067052) (lf 114912455614601) (lf 114912455614601)) (node (lf 17248886993) (lf 140748226887688) (lf 17248886993) (lf 17248886993))) (node (node (lf 46732801187861) (lf 10939105320) (lf 46732801187861) (lf 46732801187861)) (node (lf 1098977826827436180) (lf 116553870016540) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1008921229322158224) (lf 8265096210403906191418) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 14093884494345342271550) (lf 6272631652368769122316) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 3959676955) (lf 900827140743299136) (lf 3959676955) (lf 3959676955)) (node (lf 8254873651) (lf 927828389891735582) (lf 8254873651) (lf 8254873651)) (node (lf 1007709) (lf 1044957718492545036) (lf 1007709) (lf 1007709)) (node (lf 3309861) (lf 7674584206371291693076) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359031) (lf 936838893184614436) (lf 77978150488493595035746308)) (node (lf 8191210140627843072142) (lf 116561319460940) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 3959791645) (lf 7822230222052832739358) (lf 3959791645) (lf 3959791645)) (node (lf 2056395) (lf 1004392886789505044) (lf 2056395) (lf 2056395))) (node (node (lf 84122371432581) (lf 3285391) (lf 1153029267752779812) (lf 84122371432581)) (node (lf 57727112224777) (lf 7822230214356251344912) (lf 57727112224777) (lf 57727112224777)) (node (lf 581699) (lf 116553870311464) (lf 581699) (lf 581699)) (node (lf 15638257863) (lf 140751649767472) (lf 15638257863) (lf 15638257863))) (node (node (lf 44533509398537) (lf 89620801110044) (lf 44533509398537) (lf 44533509398537)) (node (lf 92487031319405306755432466) (lf 9371756720948718764056) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 42336231399437) (lf 864790089602433076) (lf 42336231399437) (lf 42336231399437)) (node (lf 16443416757) (lf 7231916385199915925512) (lf 16443416757) (lf 16443416757))) (node (node (lf 3691175955) (lf 107215269134380) (lf 3691175955) (lf 3691175955)) (node (lf 105015642841255) (lf 1008905279020367900) (lf 105015642841255) (lf 105015642841255)) (node (lf 974937) (lf 9371900862525073948744) (lf 974937) (lf 974937)) (node (lf 3260675) (lf 8781415867995595816972) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1089541) (lf 3293509) (lf 855781796473192498) (lf 1089541)) (node (lf 8265006124671624741008) (lf 7084234350616960499728) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 69823350956063) (lf 7600923336363444011038) (lf 69823350956063) (lf 69823350956063)) (node (lf 1040479) (lf 17181597856) (lf 1040479) (lf 1040479))) (node (node (lf 13624254603) (lf 3416479) (lf 8560226090190170095654) (lf 13624254603)) (node (lf 3020251149) (lf 8265006115321614434320) (lf 3020251149) (lf 3020251149)) (node (lf 116561454579844) (lf 864791188308672556) (lf 116561454579844) (lf 116561454579844)) (node (lf 7449960523) (lf 140751447679056) (lf 7449960523) (lf 7449960523))) (node (node (lf 114909770817677) (lf 105564055535644) (lf 114909770817677) (lf 114909770817677)) (node (lf 31339638579237) (lf 8265006119719660945432) (lf 31339638579237) (lf 31339638579237)) (node (lf 131405666967695) (lf 7822257256844736544822) (lf 131405666967695) (lf 131405666967695)) (node (lf 1693418338862825560) (lf 1153035862943596552) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 10330428896601853558792) (lf 864790095440904244) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 31339772715033) (lf 1144016568389681180) (lf 31339772715033) (lf 31339772715033)) (node (lf 1728663) (lf 1004399483054063624) (lf 1728663) (lf 1728663)) (node (lf 3375377) (lf 1153025967607234572) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11074117765) (lf 3375445) (lf 140753864228980) (lf 11074117765)) (node (lf 88255274414894044026257412) (lf 1008885487810871312) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 105015911309471) (lf 113254932512808) (lf 105015911309471) (lf 105015911309471)) (node (lf 9445746397716005191888) (lf 140751649669156) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 79174300680324) (lf 878300893047848976) (lf 7674674293757002055728) (lf 79174300680324)) (node (lf 16040419495) (lf 954846689523630104) (lf 16040419495) (lf 16040419495)) (node (lf 57729796874311) (lf 927847081589604396) (lf 57729796874311) (lf 57729796874311)) (node (lf 1958097) (lf 7674485120582419595272) (lf 1958097) (lf 1958097))) (node (node (lf 12013707411) (lf 878300893987373086) (lf 12013707411) (lf 12013707411)) (node (lf 101716973740181) (lf 927828389891653660) (lf 101716973740181) (lf 101716973740181)) (node (lf 53331750395921) (lf 7379562422871689527354) (lf 53331750395921) (lf 53331750395921)) (node (lf 2105595) (lf 1153002877862707212) (lf 2105595) (lf 2105595))) (node (node (lf 7969714099905612644488) (lf 1144021519950659638) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 864792845495992472) (lf 954876376337989660) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 729161) (lf 87970326142988) (lf 729161) (lf 729161)) (node (lf 3440925) (lf 7674638246268285353998) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11208417415) (lf 3408225) (lf 6789194542823244169252) (lf 11208417415)) (node (lf 1035927981061849222) (lf 1008885487810969616) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 106115691389105) (lf 900822184887795752) (lf 106115691389105) (lf 106115691389105)) (node (lf 1597603) (lf 950373881993625642) (lf 1597603) (lf 1597603))) (node (node (lf 113810124972175) (lf 107212584615960) (lf 8560226100085774745656) (lf 113810124972175)) (node (lf 26941055115281) (lf 837753097467297816) (lf 26941055115281) (lf 26941055115281)) (node (lf 128106595131529) (lf 1008922871206674476) (lf 128106595131529) (lf 128106595131529)) (node (lf 1990771) (lf 6789140484234552836104) (lf 1990771) (lf 1990771))) (node (node (lf 83418980840616371656237060) (lf 107214597963816) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 31339772796967) (lf 100059182366748) (lf 31339772796967) (lf 31339772796967)) (node (lf 1990867) (lf 7600959383852160712768) (lf 1990867) (lf 1990867)) (node (lf 9445881521099197104318) (lf 7231862344203410636812) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 12550627475) (lf 927848738507571264) (lf 12550627475) (lf 12550627475)) (node (lf 105015911276715) (lf 810734797835304990) (lf 105015911276715) (lf 105015911276715)) (node (lf 1007699) (lf 140752454778892) (lf 1007699) (lf 1007699)) (node (lf 3227943) (lf 6494001592850987663380) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1335429) (lf 3178813) (lf 140748629737510) (lf 1335429)) (node (lf 123705863954585) (lf 1008919579315667022) (lf 123705863954585) (lf 123705863954585)) (node (lf 3557138461) (lf 7084369466302363254814) (lf 3557138461) (lf 3557138461)) (node (lf 1810525) (lf 1004407180440879124) (lf 1810525) (lf 1810525))) (node (node (lf 684626317392527492) (lf 3277173) (lf 1153052357497307172) (lf 684626317392527492)) (node (lf 57728185999369) (lf 7084369458605781860368) (lf 57728185999369) (lf 57728185999369)) (node (lf 1663171) (lf 1008922871206674472) (lf 1663171) (lf 1663171)) (node (lf 15503777959) (lf 1004417078461595704) (lf 15503777959) (lf 15503777959))) (node (node (lf 10035389090457605750792) (lf 4496621596) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 133602945179827) (lf 819738700165857304) (lf 133602945179827) (lf 133602945179827)) (node (lf 100344237589254090412032012) (lf 9371810779537410097204) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 974903) (lf 7674647250169005228040) (lf 974903) (lf 974903))) (node (node (lf 10671562903) (lf 113262784528428) (lf 10671562903) (lf 10671562903)) (node (lf 9076653869361651925158) (lf 900819985864507420) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778263) (lf 1144030862041055308) (lf 778263) (lf 778263)) (node (lf 3350935) (lf 7010555458514021908492) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630585349) (lf 3408201) (lf 882806692772347960) (lf 4630585349)) (node (lf 352291) (lf 9371630615761105649680) (lf 352291) (lf 352291)) (node (lf 69823216672799) (lf 7822320294045380313118) (lf 69823216672799) (lf 69823216672799)) (node (lf 2089183) (lf 950352990869733412) (lf 2089183) (lf 2089183))) (node (node (lf 11476885643) (lf 3441023) (lf 7231916403891613597738) (lf 11476885643)) (node (lf 3020201997) (lf 8265096187314162008080) (lf 3020201997) (lf 3020201997)) (node (lf 4899528711) (lf 954863182198259756) (lf 4899528711) (lf 4899528711)) (node (lf 69826438324303) (lf 5239505895649074839560) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 114910844690577) (lf 109964249595932) (lf 114910844690577) (lf 114910844690577)) (node (lf 64324987412517) (lf 9371846792941266337816) (lf 64324987412517) (lf 64324987412517)) (node (lf 8781650092566125297806) (lf 864791189114060854) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1693418338057388088) (lf 6051171644292049518604) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 10330573028832560988168) (lf 927848737702264884) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 35737953542169) (lf 954868679756480540) (lf 35737953542169) (lf 35737953542169)) (node (lf 2023623) (lf 1004407179635572744) (lf 2023623) (lf 2023623)) (node (lf 3178773) (lf 8560226075896518934540) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13221798021) (lf 3539285) (lf 7674593222366639472676) (lf 13221798021)) (node (lf 98967120789636) (lf 6715326490739862650896) (lf 98967120789636) (lf 98967120789636)) (node (lf 140200551866527) (lf 819754091852234792) (lf 140200551866527) (lf 140200551866527)) (node (lf 9445746397715736690848) (lf 1004399485067329574) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 1171471) (lf 878307490117713936) (lf 8560172052492199690288) (lf 1171471)) (node (lf 12819161231) (lf 6641539518842936737816) (lf 12819161231) (lf 12819161231)) (node (lf 57729259970569) (lf 109956263641132) (lf 57729259970569) (lf 57729259970569)) (node (lf 17248936145) (lf 1153002877594271752) (lf 17248936145) (lf 17248936145))) (node (node (lf 15944596496403) (lf 878307491057238046) (lf 15944596496403) (lf 15944596496403)) (node (lf 134702322573461) (lf 2953117724) (lf 134702322573461) (lf 134702322573461)) (node (lf 114912858284177) (lf 8265006138411358617658) (lf 114912858284177) (lf 114912858284177)) (node (lf 2105565) (lf 801728703997820940) (lf 2105565) (lf 2105565))) (node (node (lf 7969822190145161560200) (lf 878307492936286266) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 105565532897432) (lf 1144030862041055260) (lf 105565532897432) (lf 105565532897432)) (node (lf 14564368585) (lf 950352989259120652) (lf 14564368585) (lf 14564368585)) (node (lf 3440927) (lf 1153035863346249742) (lf 3440927) (lf 3440927)))) (node (node (node (lf 40133315338247) (lf 3514795) (lf 9002803831672416895012) (lf 40133315338247)) (node (lf 57727112241189) (lf 864770297587662864) (lf 57727112241189) (lf 57727112241189)) (node (lf 141300197744817) (lf 1144016568389681192) (lf 141300197744817) (lf 141300197744817)) (node (lf 7047258149) (lf 1071979318270083114) (lf 7047258149) (lf 7047258149))) (node (node (lf 13892837519) (lf 864774695634100248) (lf 1153029269497610302) (lf 13892837519)) (node (lf 1369129474381414440) (lf 927825091356885016) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 7969930299079227113608) (lf 7084369478396991160372) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16443662515) (lf 8560027915313891016712) (lf 16443662515) (lf 16443662515))) (node (node (lf 117108257235077) (lf 13086851112) (lf 117108257235077) (lf 117108257235077)) (node (lf 93694038668630720082395158) (lf 5100634140) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 64327135043605) (lf 927847081589702720) (lf 64327135043605) (lf 64327135043605)) (node (lf 17249067233) (lf 9002749775282748817420) (lf 17249067233) (lf 17249067233))) (node (node (lf 10478164980977407000588) (lf 1008911880586788928) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 138001260109995) (lf 900806791724892190) (lf 138001260109995) (lf 138001260109995)) (node (lf 1007643) (lf 1004393985898496014) (lf 1007643) (lf 1007643)) (node (lf 3195179) (lf 9002812830075578630164) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1335431) (lf 3350935) (lf 1098971778305130538) (lf 1335431)) (node (lf 106113677861009) (lf 1144030866671910996) (lf 106113677861009) (lf 106113677861009)) (node (lf 1423169371576303644) (lf 9371765731446508404766) (lf 1423169371576303644) (lf 1423169371576303644)) (node (lf 6241820749) (lf 116009886548010) (lf 6241820749) (lf 6241820749))) (node (node (lf 900803498022609030) (lf 3408249) (lf 6789194543922755797030) (lf 900803498022609030)) (node (lf 10994736873683535806474) (lf 7379535378184181071888) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 97926681079912863791333380) (lf 864790088797028396) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047274537) (lf 140752455139384) (lf 7047274537) (lf 7047274537))) (node (node (lf 114908697059469) (lf 4496654364) (lf 114908697059469) (lf 114908697059469)) (node (lf 133603213631667) (lf 7379535382582227583000) (lf 133603213631667) (lf 133603213631667)) (node (lf 12249052440094493409292) (lf 1144013269854945332) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 17114783975) (lf 1153022668803866632) (lf 17114783975) (lf 17114783975))) (node (node (lf 12282159251) (lf 116561319460908) (lf 12282159251) (lf 12282159251)) (node (lf 9076653868811560468630) (lf 1008906378532012060) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511432038938879508502) (lf 630578720192692232) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 3178761) (lf 9002803818478277361676) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483200005) (lf 3375437) (lf 1071961175657136190) (lf 2483200005)) (node (lf 1400995) (lf 810727101253779472) (lf 1400995) (lf 1400995)) (node (lf 140200686117051) (lf 9371900839435329765406) (lf 140200686117051) (lf 140200686117051)) (node (lf 12986944728738600517712) (lf 1004403882979688484) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 24740957921293) (lf 878285499884830736) (lf 1153018273038991402) (lf 24740957921293)) (node (lf 16040468651) (lf 83565836730392) (lf 16040468651) (lf 16040468651)) (node (lf 15503794375) (lf 900822184887795756) (lf 15503794375) (lf 15503794375)) (node (lf 16040911055) (lf 6272523563778688778248) (lf 16040911055) (lf 16040911055))) (node (node (lf 7674638256168252850312) (lf 116561319460892) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 7852204085) (lf 86864103194652) (lf 7852204085) (lf 7852204085)) (node (lf 44535523156041) (lf 9371810780636921724982) (lf 44535523156041) (lf 44535523156041)) (node (lf 8523833451) (lf 7674485122781442850828) (lf 8523833451) (lf 8523833451))) (node (node (lf 88520954912905) (lf 837769597188259894) (lf 88520954912905) (lf 88520954912905)) (node (lf 3825639449) (lf 927851479636181020) (lf 3825639449) (lf 3825639449)) (node (lf 1777753) (lf 936823495659749384) (lf 1777753) (lf 1777753)) (node (lf 3375385) (lf 1153052355886694412) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4764803079) (lf 3473751) (lf 6567806592340562624548) (lf 4764803079)) (node (lf 10847144912192706764834) (lf 9371657637358869921808) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 17114325151) (lf 927840484519739432) (lf 17114325151) (lf 17114325151)) (node (lf 876647) (lf 140752454991910) (lf 876647) (lf 876647))) (node (node (lf 43432789794827) (lf 954852740864573456) (lf 1153049059767681072) (lf 43432789794827)) (node (lf 855780697633505422) (lf 819738698689347608) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 99135754527523827993837576) (lf 1144024264971190316) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1908913) (lf 855771899257929736) (lf 1908913) (lf 1908913))) (node (node (lf 29139004497941) (lf 954870333990141982) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702322458773) (lf 105557411561500) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101206729) (lf 9371846811632964010042) (lf 15101206729) (lf 15101206729)) (node (lf 69826975227967) (lf 936836692819181580) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1946378251) (lf 954870335869190202) (lf 1946378251) (lf 1946378251)) (node (lf 4228341803) (lf 819741997224230942) (lf 4228341803) (lf 4228341803)) (node (lf 14564270233) (lf 1004403881369075724) (lf 14564270233) (lf 14564270233)) (node (lf 3178789) (lf 936836693356052500) (lf 3178789) (lf 3178789)))) (node (node (node (lf 40134926016521) (lf 3260771) (lf 1153019372147982372) (lf 40134926016521)) (node (lf 31338833174537) (lf 954842291477250064) (lf 31338833174537) (lf 31338833174537)) (node (lf 869299194036617376) (lf 954868679756480552) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1892455) (lf 950357389721616432) (lf 1892455) (lf 1892455))) (node (node (lf 26939175854093) (lf 900803493190197272) (lf 1153049061109858372) (lf 26939175854093)) (node (lf 12953460881) (lf 6715425574329711493144) (lf 12953460881) (lf 12953460881)) (node (lf 8560262142083443753096) (lf 9371765743541136310324) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 2007157) (lf 7674593206973476683784) (lf 2007157) (lf 2007157))) (node (node (lf 954846693886673028) (lf 98966985670700) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 93696104730989123407757334) (lf 139646432804892) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134704738771093) (lf 7822347334334842257472) (lf 134704738771093) (lf 134704738771093)) (node (lf 141304358772929) (lf 8560036924712169029644) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 10551960982613777399822) (lf 1144021520621748288) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1126004372998013082) (lf 1008893184392396830) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1810635) (lf 1004400582968360974) (lf 1810635) (lf 1810635)) (node (lf 3244337) (lf 1153029266679037972) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 155653) (lf 3227955) (lf 792723705108496420) (lf 155653)) (node (lf 8191075032088930599054) (lf 1144024269602144328) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4362559517) (lf 7379508364282998194206) (lf 4362559517) (lf 4362559517)) (node (lf 1728715) (lf 1099000914155307022) (lf 1728715) (lf 1728715))) (node (node (lf 84122371432583) (lf 3309929) (lf 1153022670682914852) (lf 84122371432583)) (node (lf 57727649128485) (lf 7084360451406527102992) (lf 57727649128485) (lf 57727649128485)) (node (lf 1153027619828400288) (lf 954873077803057192) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 6912794663) (lf 1044957720908464176) (lf 6912794663) (lf 6912794663))) (node (node (lf 26939175837705) (lf 1008913529116033048) (lf 26939175837705) (lf 26939175837705)) (node (lf 32439284441139) (lf 7600869289869380583448) (lf 32439284441139) (lf 32439284441139)) (node (lf 5302214667) (lf 8264979113515059462196) (lf 5302214667) (lf 5302214667)) (node (lf 16443662549) (lf 1153014972222357512) (lf 16443662549) (lf 16443662549))) (node (node (lf 2080579607) (lf 102265520603180) (lf 2080579607) (lf 2080579607)) (node (lf 105015777091751) (lf 98961147199516) (lf 105015777091751) (lf 105015777091751)) (node (lf 9002984002601856041108) (lf 9371954901322555981888) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3187075) (lf 7231889365801174908940) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335443) (lf 3547567) (lf 1044931881311469616) (lf 1335443)) (node (lf 1008894837821472912) (lf 6641512492847125954576) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 69823350956091) (lf 9371783745845017919518) (lf 69823350956091) (lf 69823350956091)) (node (lf 1810645) (lf 122608298491966) (lf 1810645) (lf 1810645))) (node (node (lf 9597722763) (lf 3539321) (lf 8560118003799113007142) (lf 9597722763)) (node (lf 26941055131661) (lf 864770298393133072) (lf 26941055131661) (lf 26941055131661)) (node (lf 954873085387358340) (lf 1008905279020367916) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15638257865) (lf 1099000917779185732) (lf 15638257865) (lf 15638257865))) (node (node (lf 88520417976457) (lf 107214597963804) (lf 88520417976457) (lf 88520417976457)) (node (lf 8929061901273685835922) (lf 864774696439644184) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 100949364644900102929465358) (lf 7379535399074901999670) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7986913337) (lf 8560226073697495678984) (lf 7986913337) (lf 7986913337))) (node (node (lf 1253401) (lf 878301994975412276) (lf 1253401) (lf 1253401)) (node (lf 3825655861) (lf 927843783054671900) (lf 3825655861) (lf 3825655861)) (node (lf 1777815) (lf 1004393985495842824) (lf 1777815) (lf 1777815)) (node (lf 3326217) (lf 8560117989505461846028) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11074084997) (lf 3440975) (lf 140751448309840) (lf 11074084997)) (node (lf 88255274414894044227608610) (lf 79169937702928) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 17114341567) (lf 105557411594280) (lf 17114341567) (lf 17114341567)) (node (lf 123709622460577) (lf 1071979317867429924) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 81000833945388945089052676) (lf 89619861700624) (lf 1153035865225297962) (lf 81000833945388945089052676)) (node (lf 16040583345) (lf 900803493189877784) (lf 16040583345) (lf 16040583345)) (node (lf 1646665) (lf 1144016568389681196) (lf 1646665) (lf 1646665)) (node (lf 17114718415) (lf 1152998479547695112) (lf 17114718415) (lf 17114718415))) (node (node (lf 3422740499) (lf 89620801224734) (lf 3422740499) (lf 3422740499)) (node (lf 7852171285) (lf 864777994168942620) (lf 7852171285) (lf 7852171285)) (node (lf 53331750412305) (lf 8265096208204882935862) (lf 53331750412305) (lf 53331750412305)) (node (lf 17114816755) (lf 6493920523659648335884) (lf 17114816755) (lf 17114816755))) (node (node (lf 119309428072601) (lf 927848737836482614) (lf 119309428072601) (lf 119309428072601)) (node (lf 101717107974297) (lf 116553870311452) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510288969) (lf 1004380791624548364) (lf 6510288969) (lf 6510288969)) (node (lf 3522841) (lf 6272631653468280750094) (lf 3522841) (lf 3522841)))) (node (node (node (lf 10134560903) (lf 3539291) (lf 8560054952304818077732) (lf 10134560903)) (node (lf 15503646887) (lf 900799095143464976) (lf 15503646887) (lf 15503646887)) (node (lf 35738356228145) (lf 900819985864507432) (lf 35738356228145) (lf 35738356228145)) (node (lf 1892547) (lf 950363986388828202) (lf 1892547) (lf 1892547))) (node (node (lf 87420906365063) (lf 878288798956634136) (lf 7674701319752812838968) (lf 87420906365063)) (node (lf 1071961176328683662) (lf 1008889885857480728) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 128106595147913) (lf 954876376337989676) (lf 128106595147913) (lf 128106595147913)) (node (lf 17248886961) (lf 6125057697579801018376) (lf 17248886961) (lf 17248886961))) (node (node (lf 83417800140907063963435012) (lf 4496654376) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1098979476296204436) (lf 123151745089564) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 696403) (lf 9371900854828492554298) (lf 696403) (lf 696403)) (node (lf 115457101795695841518534718) (lf 6493992581253686394892) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10671579283) (lf 105558217064483) (lf 10671579283) (lf 10671579283)) (node (lf 3959775259) (lf 954849988058611742) (lf 3959775259) (lf 3959775259)) (node (lf 761883) (lf 1071979316256817164) (lf 761883) (lf 761883)) (node (lf 3326245) (lf 8560027921910960783380) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1106053) (lf 3408183) (lf 1044925284241702948) (lf 1106053)) (node (lf 8191210140077751713934) (lf 123158389325900) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362510381) (lf 8264952079822667284510) (lf 4362510381) (lf 4362510381)) (node (lf 1663131) (lf 950352989795991572) (lf 1663131) (lf 1663131))) (node (node (lf 110510650499205) (lf 3482023) (lf 8560226089090658467876) (lf 110510650499205)) (node (lf 31339370061833) (lf 8264952072126085890064) (lf 31339370061833) (lf 31339370061833)) (node (lf 614467) (lf 123151745384488) (lf 614467) (lf 614467)) (node (lf 15638257831) (lf 140752455073840) (lf 15638257831) (lf 15638257831))) (node (node (lf 10035244958226898321416) (lf 107212987154460) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 92487031319406406267060242) (lf 6863008534118911098904) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 44535388872717) (lf 7600923348458071916596) (lf 44535388872717) (lf 44535388872717)) (node (lf 134706416484532) (lf 7674638242969750470664) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 3691241495) (lf 109964249595948) (lf 3691241495) (lf 3691241495)) (node (lf 105015642841239) (lf 1144013269854748700) (lf 105015642841239) (lf 105015642841239)) (node (lf 729111) (lf 9371954905720602493000) (lf 729111) (lf 729111)) (node (lf 3285391) (lf 9002776796880513089548) (lf 3285391) (lf 3285391)))) (node (node (node (lf 872488965) (lf 3342661) (lf 936846589766008882) (lf 872488965)) (node (lf 1008911880453030032) (lf 684626313297985552) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 34638576148511) (lf 7822284265248361283614) (lf 34638576148511) (lf 34638576148511)) (node (lf 778271) (lf 17181179999) (lf 778271) (lf 778271))) (node (node (lf 10403045515) (lf 3359103) (lf 1153035864956862502) (lf 10403045515)) (node (lf 3288703013) (lf 9371810759746200797200) (lf 3288703013) (lf 3288703013)) (node (lf 1630279) (lf 900819985864507436) (lf 1630279) (lf 1630279)) (node (lf 7449960491) (lf 140752455336016) (lf 7449960491) (lf 7449960491))) (node (node (lf 114910844559501) (lf 107215269134364) (lf 114910844559501) (lf 114910844559501)) (node (lf 3557187621) (lf 9371810764144247308312) (lf 3557187621) (lf 3557187621)) (node (lf 131405532717199) (lf 8264979114614571089974) (lf 131405532717199) (lf 131405532717199)) (node (lf 1693418338862825528) (lf 1153049057083326472) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 10330573011789929414664) (lf 878307492533633076) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 3825655849) (lf 900825483422728220) (lf 3825655849) (lf 3825655849)) (node (lf 1827015) (lf 828737103797354504) (lf 1827015) (lf 1827015)) (node (lf 3440913) (lf 7674728317161321299980) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13221601413) (lf 3391829) (lf 6272640672762163413028) (lf 13221601413)) (node (lf 98967120789636) (lf 1143993478645252112) (lf 98967120789636) (lf 98967120789636)) (node (lf 140200551866551) (lf 116553870049320) (lf 140200551866551) (lf 140200551866551)) (node (lf 8302034753247350751392) (lf 140752454975524) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 9664831626) (lf 878301992559493136) (lf 8560118009296671146032) (lf 9664831626)) (node (lf 12819193999) (lf 1008889885857382424) (lf 12819193999) (lf 12819193999)) (node (lf 57729259986953) (lf 954868679756480556) (lf 57729259986953) (lf 57729259986953)) (node (lf 1958065) (lf 1152999579059339272) (lf 1958065) (lf 1958065))) (node (node (lf 12013723795) (lf 819744752982736926) (lf 12013723795) (lf 12013723795)) (node (lf 134702591025331) (lf 954849988058529820) (lf 134702591025331) (lf 134702591025331)) (node (lf 53331750363153) (lf 864793388137316410) (lf 53331750363153) (lf 53331750363153)) (node (lf 2056437) (lf 738678309214519308) (lf 2056437) (lf 2056437))) (node (node (lf 7969822190145161576596) (lf 864793387331960867) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 105565532897460) (lf 1008919572671741980) (lf 105565532897460) (lf 105565532897460)) (node (lf 5973286937) (lf 122606285062156) (lf 5973286937) (lf 5973286937)) (node (lf 3522845) (lf 1153018271159943182) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13356032135) (lf 3440993) (lf 7231916400593078714404) (lf 13356032135)) (node (lf 26940786663461) (lf 810727101253910544) (lf 26940786663461) (lf 26940786663461)) (node (lf 106115691389089) (lf 927843783054671912) (lf 106115691389089) (lf 106115691389089)) (node (lf 133056343589026) (lf 1004417077522071594) (lf 133056343589026) (lf 133056343589026))) (node (node (lf 13892722831) (lf 878300893584719896) (lf 8781587028970692018232) (lf 13892722831)) (node (lf 35737416605713) (lf 864774695634173976) (lf 35737416605713) (lf 35737416605713)) (node (lf 119311039013001) (lf 1144030862041055276) (lf 119311039013001) (lf 119311039013001)) (node (lf 8255348851) (lf 7010501413119470108680) (lf 8255348851) (lf 8255348851))) (node (node (lf 99516071190675) (lf 107214866432040) (lf 99516071190675) (lf 99516071190675)) (node (lf 34638441930791) (lf 102258474057756) (lf 34638441930791) (lf 34638441930791)) (node (lf 1728659) (lf 7822320312737077985344) (lf 1728659) (lf 1728659)) (node (lf 9445881518900173848766) (lf 7674584201973245181964) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 12550627467) (lf 954868685058244672) (lf 12550627467) (lf 12550627467)) (node (lf 105015911211163) (lf 819741997224263710) (lf 105015911211163) (lf 105015911211163)) (node (lf 679963) (lf 1004384090293698574) (lf 679963) (lf 679963)) (node (lf 3260711) (lf 6494019607249497178132) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1597573) (lf 3195197) (lf 792727003643379754) (lf 1597573)) (node (lf 106113677910161) (lf 1144027568137027662) (lf 106113677910161) (lf 106113677910161)) (node (lf 11658630516849915559964) (lf 819741998700740638) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 6510321749) (lf 140752454844436) (lf 6510321749) (lf 6510321749))) (node (node (lf 7379382255801213173892) (lf 3309941) (lf 1153055656032239652) (lf 7379382255801213173892)) (node (lf 1400875) (lf 7822239221555506102288) (lf 1400875) (lf 1400875)) (node (lf 1613893) (lf 1144030862041055272) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266164902) (lf 1044957721445335096) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10035389090457605734408) (lf 13086556188) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 102816485367955) (lf 7822239225953552613400) (lf 102816485367955) (lf 102816485367955)) (node (lf 12248998395249496195084) (lf 8265042163909842763828) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 8523800631) (lf 7010591485112017682440) (lf 8523800631) (lf 8523800631))) (node (node (lf 10268893319) (lf 116553870049315) (lf 10268893319) (lf 10268893319)) (node (lf 9076653869361651925142) (lf 100060658843676) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 974919) (lf 8265096221399022469198) (lf 974919) (lf 974919)) (node (lf 3482023) (lf 7231916387398939181068) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1409392645) (lf 3424585) (lf 936849888300892216) (lf 1409392645)) (node (lf 417827) (lf 711647907975233552) (lf 417827) (lf 417827)) (node (lf 106115691405495) (lf 954849988058906654) (lf 106115691405495) (lf 106115691405495)) (node (lf 1826975) (lf 1004396186398179364) (lf 1826975) (lf 1826975))) (node (node (lf 13624500363) (lf 3506559) (lf 7674638261661448142890) (lf 13624500363)) (node (lf 11879669927) (lf 9371900831738748370960) (lf 11879669927) (lf 11879669927)) (node (lf 5302181895) (lf 1008906378532012076) (lf 5302181895) (lf 5302181895)) (node (lf 69826438291535) (lf 720652915320127496) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 6493974569610265067656) (lf 13086851100) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 64324987412501) (lf 954846689524023320) (lf 64324987412501) (lf 64324987412501)) (node (lf 8781650092566125265038) (lf 7600923349557583544374) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1693417238545760312) (lf 6272532573176966791180) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 10330573028832560971784) (lf 954870335466537012) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4362543157) (lf 1008911876090232860) (lf 4362543157) (lf 4362543157)) (node (lf 1630359) (lf 1004410478170505224) (lf 1630359) (lf 1630359)) (node (lf 3227925) (lf 9002947933666353479692) (lf 3227925) (lf 3227925)))) (node (node (node (lf 7231862348606289805445) (lf 3359063) (lf 8560036937906308562980) (lf 7231862348606289805445)) (node (lf 98967120789636) (lf 6862900443329807499280) (lf 98967120789636) (lf 98967120789636)) (node (lf 12819292319) (lf 864790088797028392) (lf 12819292319) (lf 12819292319)) (node (lf 843877) (lf 1004403883113906214) (lf 843877) (lf 843877))) (node (node (lf 17043571204107) (lf 900827137522073616) (lf 1153029268558086192) (lf 17043571204107)) (node (lf 16040583335) (lf 7084261376612771282968) (lf 16040583335) (lf 16040583335)) (node (lf 57729796874249) (lf 927851479636181036) (lf 57729796874249) (lf 57729796874249)) (node (lf 17248936113) (lf 738678308946083848) (lf 17248936113) (lf 17248936113))) (node (node (lf 46730922074131) (lf 900827138461597726) (lf 46730922074131) (lf 46730922074131)) (node (lf 101716973625493) (lf 98959536488476) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101206735) (lf 9371810782835944980538) (lf 15101206735) (lf 15101206735)) (node (lf 2007261) (lf 828750301762093068) (lf 2007261) (lf 2007261))) (node (node (lf 1269787) (lf 900827140340645946) (lf 1269787) (lf 1269787)) (node (lf 105565532881048) (lf 1144037459110920220) (lf 105565532881048) (lf 105565532881048)) (node (lf 14564368537) (lf 1004396184787566604) (lf 14564368537) (lf 14564368537)) (node (lf 3473695) (lf 765699907515662356) (lf 3473695) (lf 3473695)))) (node (node (node (lf 40133315338245) (lf 3539297) (lf 1153018272636338212) (lf 40133315338245)) (node (lf 31339370061863) (lf 900799095143497744) (lf 31339370061863) (lf 31339370061863)) (node (lf 106115288670369) (lf 900825483422728232) (lf 106115288670369) (lf 106115288670369)) (node (lf 7852564549) (lf 1098994318964588586) (lf 7852564549) (lf 7852564549))) (node (node (lf 7600770206283894702214) (lf 864774695835664408) (lf 1153035866567475262) (lf 7600770206283894702214)) (node (lf 1369121227708629008) (lf 954846689523761176) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 8560226109437932765320) (lf 7379517383576880857140) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577880243) (lf 1153011673687425032) (lf 16577880243) (lf 16577880243))) (node (node (lf 117110136316053) (lf 113262784528424) (lf 117110136316053) (lf 117110136316053)) (node (lf 93696104730989123407855654) (lf 113254932512796) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 102762974726248130400632900) (lf 954868679756578880) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17249067201) (lf 1153011673955860492) (lf 17249067201) (lf 17249067201))) (node (node (lf 1302559) (lf 1008911876090257472) (lf 1302559) (lf 1302559)) (node (lf 855786745484361882) (lf 86866519228446) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 104576584825608356753915930) (lf 950352989393338382) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3244331) (lf 1153019371074240532) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1597575) (lf 3375425) (lf 140748898172970) (lf 1597575)) (node (lf 123705863905425) (lf 1144037463741677664) (lf 123705863905425) (lf 123705863905425)) (node (lf 1423172670111186972) (lf 7084387480700872769566) (lf 1423172670111186972) (lf 1423172670111186972)) (node (lf 6241820701) (lf 122606956314666) (lf 6241820701) (lf 6241820701))) (node (node (lf 900803498022609028) (lf 3424633) (lf 7674638259462424887334) (lf 900803498022609028)) (node (lf 12550758539) (lf 837748700628860944) (lf 12550758539) (lf 12550758539)) (node (lf 97926681115941660810297348) (lf 900818886352863276) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258185) (lf 1004417078864248894) (lf 7047258185) (lf 7047258185))) (node (node (lf 88520417992841) (lf 13086588956) (lf 88520417992841) (lf 88520417992841)) (node (lf 6863008549520194945170) (lf 7822257240352062128152) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1695823) (lf 8265096207105371308084) (lf 1695823) (lf 1695823)) (node (lf 17114783927) (lf 7674701293364533772296) (lf 17114783927) (lf 17114783927))) (node (node (lf 10671546503) (lf 123156241842220) (lf 10671546503) (lf 10671546503)) (node (lf 1515577) (lf 1144014369366392860) (lf 1515577) (lf 1515577)) (node (lf 1777875) (lf 1004379691844468744) (lf 1777875) (lf 1777875)) (node (lf 3211529) (lf 1153018271025725452) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630683653) (lf 3391821) (lf 140750240350270) (lf 4630683653)) (node (lf 1466531) (lf 819734300642738192) (lf 1466531) (lf 1466531)) (node (lf 12953575607) (lf 9371954882630858309662) (lf 12953575607) (lf 12953575607)) (node (lf 1585320401457348696) (lf 1004407181514620964) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 42333143965709) (lf 89619861569552) (lf 7674674290458467172394) (lf 42333143965709)) (node (lf 12819243175) (lf 810731499300290584) (lf 12819243175) (lf 12819243175)) (node (lf 15503843527) (lf 102259682132012) (lf 15503843527) (lf 15503843527)) (node (lf 1958119) (lf 6493884492663606050824) (lf 1958119) (lf 1958119))) (node (node (lf 7674638256168252833928) (lf 123158389325852) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 31339638464533) (lf 86864371630108) (lf 31339638464533) (lf 31339638464533)) (node (lf 53331750412365) (lf 900819986133090358) (lf 53331750412365) (lf 53331750412365)) (node (lf 8523833403) (lf 1152999579327774732) (lf 8523833403) (lf 8523833403))) (node (node (lf 101715631349909) (lf 878304194132918326) (lf 101715631349909) (lf 101715631349909)) (node (lf 4362543145) (lf 954873077803057180) (lf 4362543145) (lf 4362543145)) (node (lf 6510288981) (lf 1004417075240370184) (lf 6510288981) (lf 6510288981)) (node (lf 3408153) (lf 1153055654421626892) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2617368583) (lf 3490135) (lf 6789167521225479897124) (lf 2617368583)) (node (lf 10847144904496058220550) (lf 79167790317584) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 9371810785588751548574) (lf 954862082686615592) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 942183) (lf 950356289807319082) (lf 942183) (lf 942183))) (node (node (lf 43432789794823) (lf 954870333050617872) (lf 1153052358302613552) (lf 43432789794823)) (node (lf 1071961176731369638) (lf 837753097467265048) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 99135754527527676485877768) (lf 113254932774956) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 2105553) (lf 882793497022201864) (lf 2105553) (lf 2105553))) (node (node (lf 46731190542357) (lf 1008913529518686238) (lf 46731190542357) (lf 46731190542357)) (node (lf 828761849185206420) (lf 109955994943516) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 123709085524113) (lf 954865381221695546) (lf 123709085524113) (lf 123709085524113)) (node (lf 14093884496544902529118) (lf 1098966279404814348) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 3959660571) (lf 1008913531397734458) (lf 3959660571) (lf 3959660571)) (node (lf 8254906427) (lf 837756396002148382) (lf 8254906427) (lf 8254906427)) (node (lf 1008925627771322520) (lf 950363984375562252) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3195173) (lf 140748226986004) (lf 3195173) (lf 3195173)))) (node (node (node (lf 40134926082057) (lf 3309923) (lf 7010591500505180471332) (lf 40134926082057)) (node (lf 57728185999399) (lf 1008885487811002384) (lf 57728185999399) (lf 57728185999399)) (node (lf 1153027620231119024) (lf 1008911876090232872) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7449944167) (lf 950360688256548912) (lf 7449944167) (lf 7449944167))) (node (node (lf 44531361898509) (lf 900827138058944536) (lf 1153049061915164752) (lf 44531361898509)) (node (lf 1581233) (lf 6862999526919656341528) (lf 1581233) (lf 1581233)) (node (lf 1663051) (lf 7084387492795500675124) (lf 1663051) (lf 1663051)) (node (lf 7852679253) (lf 8560036922513145774088) (lf 7852679253) (lf 7852679253))) (node (node (lf 954862087250813074) (lf 107214463729708) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 105015777091763) (lf 819754091852234780) (lf 105015777091763) (lf 105015777091763)) (node (lf 134704470204565) (lf 8265069192104676802624) (lf 134704470204565) (lf 134704470204565)) (node (lf 2105569) (lf 1153012773467504652) (lf 2105569) (lf 2105569))) (node (node (lf 10551960982613777367054) (lf 109964249628744) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1126002723126591642) (lf 1144001175226777630) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 2056413) (lf 1004403881503293454) (lf 2056413) (lf 2056413)) (node (lf 3309873) (lf 1153035863748902932) (lf 3309873) (lf 3309873)))))) (node (node (node (node (node (lf 548869) (lf 3277107) (lf 801730904363253796) (lf 548869)) (node (lf 8191210140627843104918) (lf 113262784528460) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 3959857197) (lf 810734799445983262) (lf 3959857197) (lf 3959857197)) (node (lf 2056403) (lf 140752454795278) (lf 2056403) (lf 2056403))) (node (node (lf 110510650499207) (lf 3342697) (lf 7674728330355460833316) (lf 110510650499207)) (node (lf 31338833158153) (lf 7379508356586416799760) (lf 31338833158153) (lf 31338833158153)) (node (lf 1597507) (lf 1008916274136809512) (lf 1597507) (lf 1597507)) (node (lf 16040927463) (lf 1071979318672736304) (lf 16040927463) (lf 16040927463))) (node (node (lf 44531361882121) (lf 1144021517937393688) (lf 44531361882121) (lf 44531361882121)) (node (lf 92484965266054652776169490) (lf 7822230218754297856024) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 13893197963) (lf 9371783757939645825076) (lf 13893197963) (lf 13893197963)) (node (lf 16443662517) (lf 6789194527430081380360) (lf 16443662517) (lf 16443662517))) (node (node (lf 3691192343) (lf 102259078152236) (lf 3691192343) (lf 3691192343)) (node (lf 101717107859607) (lf 927840484519739420) (lf 101717107859607) (lf 101717107859607)) (node (lf 9003002017000365523092) (lf 954873077803089992) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3195139) (lf 7674611223571009454092) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597587) (lf 3195205) (lf 140749300826160) (lf 1597587)) (node (lf 1008911880453079192) (lf 6715299469142098378768) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 35738356211743) (lf 7379562407478526738462) (lf 35738356211743) (lf 35738356211743)) (node (lf 794719) (lf 127558315409512) (lf 794719) (lf 794719))) (node (node (lf 10403029131) (lf 3187075) (lf 1153022670817132582) (lf 10403029131)) (node (lf 3020251173) (lf 7600923328666862616592) (lf 3020251173) (lf 3020251173)) (node (lf 109964384813188) (lf 1144013269854748716) (lf 109964384813188) (lf 109964384813188)) (node (lf 15638249672) (lf 140751649931332) (lf 15638249672) (lf 15638249672))) (node (node (lf 114908697043081) (lf 102265520603164) (lf 114908697043081) (lf 114908697043081)) (node (lf 1482805) (lf 7600923333064909127704) (lf 1482805) (lf 1482805)) (node (lf 100949364644900102929432590) (lf 837769591349788726) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7986815033) (lf 8781587002582412951560) (lf 7986815033) (lf 7986815033))) (node (node (lf 13745439023113) (lf 837768497676632116) (lf 13745439023113) (lf 13745439023113)) (node (lf 35737953558553) (lf 954865381221548060) (lf 35737953558553) (lf 35737953558553)) (node (lf 1728711) (lf 950352988990685192) (lf 1728711) (lf 1728711)) (node (lf 3244301) (lf 1153022669072302092) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221568645) (lf 3457359) (lf 140753058922600) (lf 13221568645)) (node (lf 88255274378863047984037892) (lf 927820693310242832) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 140200686117023) (lf 109955994976296) (lf 140200686117023) (lf 140200686117023)) (node (lf 141302345441441) (lf 1099000915631702052) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 79174300680324) (lf 107212047745040) (lf 7010591507102250238000) (lf 79174300680324)) (node (lf 12819194023) (lf 83567984214040) (lf 12819194023) (lf 12819194023)) (node (lf 57729259987013) (lf 900825483422728236) (lf 57729259987013) (lf 57729259987013)) (node (lf 1958121) (lf 720654014831771656) (lf 1958121) (lf 1958121))) (node (node (lf 10134659219) (lf 86865915248670) (lf 10134659219) (lf 10134659219)) (node (lf 64324987297813) (lf 900806791724777500) (lf 64324987297813) (lf 64324987297813)) (node (lf 53331750395977) (lf 9371900852629469298742) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114816699) (lf 7231790286609372577804) (lf 17114816699) (lf 17114816699))) (node (node (lf 119309428007049) (lf 954870335600754742) (lf 119309428007049) (lf 119309428007049)) (node (lf 106115288719513) (lf 123151745384476) (lf 106115288719513) (lf 106115288719513)) (node (lf 794713) (lf 950340894631034892) (lf 794713) (lf 794713)) (node (lf 3375389) (lf 6493992582353198022670) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11208302727) (lf 3318163) (lf 8781415881189735350308) (lf 11208302727)) (node (lf 15503515783) (lf 79169937801232) (lf 15503515783) (lf 15503515783)) (node (lf 4362543153) (lf 1144014369366392872) (lf 4362543153) (lf 4362543153)) (node (lf 1892515) (lf 1004407181917274154) (lf 1892515) (lf 1892515))) (node (node (lf 9731956871) (lf 107212584583192) (lf 1153025970560024632) (lf 9731956871)) (node (lf 1450033) (lf 810731499300421656) (lf 1450033) (lf 1450033)) (node (lf 114912455598217) (lf 1008919572671741996) (lf 114912455598217) (lf 114912455598217)) (node (lf 17248690353) (lf 6272631650169745866760) (lf 17248690353) (lf 17248690353))) (node (node (lf 83418980840614172431630340) (lf 13086588968) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1499191) (lf 139646432772124) (lf 1499191) (lf 1499191)) (node (lf 1745107) (lf 9371954898024021098554) (lf 1745107) (lf 1745107)) (node (lf 9445881521099734106334) (lf 6567779557548658819084) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10671579275) (lf 105564055633984) (lf 10671579275) (lf 10671579275)) (node (lf 8254873643) (lf 1008893184392364062) (lf 8254873643) (lf 8254873643)) (node (lf 778315) (lf 1099000914021089292) (lf 778315) (lf 778315)) (node (lf 3162407) (lf 9002749779680795328532) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1138821) (lf 3424567) (lf 140748495519780) (lf 1138821)) (node (lf 88521357598865) (lf 139651063988300) (lf 88521357598865) (lf 88521357598865)) (node (lf 4362510365) (lf 9371756724247253647390) (lf 4362510365) (lf 4362510365)) (node (lf 2056347) (lf 950356288330924052) (lf 2056347) (lf 2056347))) (node (node (lf 110511187370117) (lf 3195253) (lf 1153035864822644772) (lf 110511187370117)) (node (lf 57728186064937) (lf 9371756716550672252944) (lf 57728186064937) (lf 57728186064937)) (node (lf 1614019) (lf 1008919572671741992) (lf 1614019) (lf 1614019)) (node (lf 16040911015) (lf 1004407182856798264) (lf 16040911015) (lf 16040911015))) (node (node (lf 10035389073414974177288) (lf 2684641308) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 102816619602099) (lf 7084369463003828371480) (lf 102816619602099) (lf 102816619602099)) (node (lf 51132458639373) (lf 7822284277342989189172) (lf 51132458639373) (lf 51132458639373)) (node (lf 2023543) (lf 8560081958509419560968) (lf 2023543) (lf 2023543))) (node (node (lf 3691175943) (lf 10939367468) (lf 3691175943) (lf 3691175943)) (node (lf 135802505322675) (lf 837769590141796380) (lf 135802505322675) (lf 135802505322675)) (node (lf 680007) (lf 954876376337989708) (lf 680007) (lf 680007)) (node (lf 3293443) (lf 1153014972490792972) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1409359877) (lf 3293511) (lf 140749435043890) (lf 1409359877)) (node (lf 303139) (lf 7822104113566684741648) (lf 303139) (lf 303139)) (node (lf 69823216705591) (lf 8265006123018195828766) (lf 69823216705591) (lf 69823216705591)) (node (lf 1843423) (lf 17181696160) (lf 1843423) (lf 1843423))) (node (node (lf 11476787339) (lf 3383707) (lf 1153049059096592422) (lf 11476787339)) (node (lf 26941055082509) (lf 900799095412162576) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302198343) (lf 100060658843692) (lf 5302198343) (lf 5302198343)) (node (lf 7181262891) (lf 140753059438696) (lf 7181262891) (lf 7181262891))) (node (node (lf 97317584773257) (lf 109955994902556) (lf 97317584773257) (lf 97317584773257)) (node (lf 3557187605) (lf 7822320290746845429784) (lf 3557187605) (lf 3557187605)) (node (lf 8781650092566125297862) (lf 9371783759039157452854) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1693418338862694456) (lf 1153055654153191432) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 10330573028832560988180) (lf 900827139937992756) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 3825655833) (lf 105558217064476) (lf 3825655833) (lf 3825655833)) (node (lf 2023647) (lf 828737104602660872) (lf 2023647) (lf 2023647)) (node (lf 3457297) (lf 8560172032700990390284) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11074183301) (lf 3424597) (lf 6494001601647080685604) (lf 11074183301)) (node (lf 12080947362) (lf 711647908914774032) (lf 12080947362) (lf 12080947362)) (node (lf 12819325087) (lf 123151745122344) (lf 12819325087) (lf 12819325087)) (node (lf 9445746397716005191840) (lf 950352991003951142) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 9463480452) (lf 878304191582781456) (lf 1153022671488221232) (lf 9463480452)) (node (lf 16040583339) (lf 1143997876691763224) (lf 16040583339) (lf 16040583339)) (node (lf 57729796874309) (lf 1008911876090232876) (lf 57729796874309) (lf 57729796874309)) (node (lf 17248936169) (lf 7674512142180183867400) (lf 17248936169) (lf 17248936169))) (node (node (lf 7748434236364146507923) (lf 878301993499017246) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 99517816152213) (lf 1008893184392282140) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709085573321) (lf 7600923351756606799930) (lf 123709085573321) (lf 123709085573321)) (node (lf 2105589) (lf 765699906978791436) (lf 2105589) (lf 2105589))) (node (node (lf 7969822186296669536392) (lf 864793393975787578) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 864792845495992472) (lf 1144027563506122780) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 729113) (lf 950349690724188172) (lf 729113) (lf 729113)) (node (lf 3359007) (lf 7674674275065304383502) (lf 3359007) (lf 3359007)))) (node (node (node (lf 7305658333200028598407) (lf 3473761) (lf 7674638258362913259556) (lf 7305658333200028598407)) (node (lf 31338833174565) (lf 819734300642869264) (lf 31338833174565) (lf 31338833174565)) (node (lf 141300197744825) (lf 954865381221548072) (lf 141300197744825) (lf 141300197744825)) (node (lf 7852597349) (lf 1044951123436044330) (lf 7852597349) (lf 7852597349))) (node (node (lf 10671480971) (lf 878301993096364056) (lf 1153035866164822072) (lf 10671480971)) (node (lf 35737416572945) (lf 900803493190008856) (lf 35737416572945) (lf 35737416572945)) (node (lf 128107668906121) (lf 1144037459110920236) (lf 128107668906121) (lf 128107668906121)) (node (lf 7852679219) (lf 7231862342004387381256) (lf 7852679219) (lf 7852679219))) (node (node (lf 117108257235091) (lf 105564055535656) (lf 117108257235091) (lf 117108257235091)) (node (lf 34638441930775) (lf 105557411594268) (lf 34638441930775) (lf 34638441930775)) (node (lf 1744981) (lf 8265042170506912530496) (lf 1744981) (lf 1744981)) (node (lf 9408965512754617893054) (lf 8560027917512914272268) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 837756402512576650) (lf 954870336271843392) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 138001528610987) (lf 837756396002181150) (lf 138001528610987) (lf 138001528610987)) (node (lf 1007691) (lf 122606285078542) (lf 1007691) (lf 1007691)) (node (lf 3326247) (lf 1153018271562596372) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1138823) (lf 3244349) (lf 828755800662409258) (lf 1138823)) (node (lf 123705863954577) (lf 1008922875703066708) (lf 123705863954577) (lf 123705863954577)) (node (lf 1423172670513905708) (lf 7822239229252087496734) (lf 1423172670513905708) (lf 1423172670513905708)) (node (lf 6510321741) (lf 122606553661476) (lf 6510321741) (lf 6510321741))) (node (node (lf 900799099506311300) (lf 3252619) (lf 6494019617145101828134) (lf 900799099506311300)) (node (lf 10994520700901422022666) (lf 9371765723749927010320) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 46734412161093) (lf 819754091852234796) (lf 46734412161093) (lf 46734412161093)) (node (lf 1908841) (lf 1071979319209607224) (lf 1908841) (lf 1908841))) (node (node (lf 79724190736521) (lf 2953076764) (lf 79724190736521) (lf 79724190736521)) (node (lf 133603213615283) (lf 9371765728147973521432) (lf 133603213615283) (lf 133603213615283)) (node (lf 12249052440094493458444) (lf 9371846808334429126708) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 17114783987) (lf 7674674271766769500168) (lf 17114783987) (lf 17114783987))) (node (node (lf 12282175639) (lf 116559171977260) (lf 12282175639) (lf 12282175639)) (node (lf 9076626847213796245654) (lf 927841584031383580) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 581655) (lf 9371954912317672259668) (lf 581655) (lf 581655)) (node (lf 3514795) (lf 7674638245168773726220) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483134469) (lf 3457353) (lf 1044936279357980728) (lf 2483134469)) (node (lf 1351843) (lf 79167521783824) (lf 1351843) (lf 1351843)) (node (lf 12953575611) (lf 7822347315643144585246) (lf 12953575611) (lf 12953575611)) (node (lf 1843297) (lf 950356289404665892) (lf 1843297) (lf 1843297))) (node (node (lf 7453250302387237781643) (lf 3539327) (lf 8560081977201117233194) (lf 7453250302387237781643)) (node (lf 12819243179) (lf 711652306021744664) (lf 12819243179) (lf 12819243179)) (node (lf 98531217785703672605851654) (lf 1144014369366392876) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1648378493627318350) (lf 6051162634893771505672) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 7674638247921714299016) (lf 113262784528412) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 3825639461) (lf 8265096191712208519192) (lf 3825639461) (lf 3825639461)) (node (lf 8781650092016033906830) (lf 7822284278442500816950) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2056315) (lf 6493893502061884063756) (lf 2056315) (lf 2056315))) (node (node (lf 101715631349911) (lf 1008913530995081268) (lf 101715631349911) (lf 101715631349911)) (node (lf 31339638497305) (lf 1144019866924613660) (lf 31339638497305) (lf 31339638497305)) (node (lf 2023575) (lf 936823494854443016) (lf 2023575) (lf 2023575)) (node (lf 3277077) (lf 1153035863212032012) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1006706695) (lf 3408215) (lf 1153012775078117412) (lf 1006706695)) (node (lf 1368103) (lf 7084261372214724771856) (lf 1368103) (lf 1368103)) (node (lf 17114325175) (lf 900818886352863272) (lf 17114325175) (lf 17114325175)) (node (lf 876645) (lf 1004407181648838694) (lf 876645) (lf 876645))) (node (node (lf 17043571204103) (lf 107212048007184) (lf 8560226095687728234544) (lf 17043571204103)) (node (lf 16040386703) (lf 83565836828696) (lf 16040386703) (lf 16040386703)) (node (lf 99135754527527676485877828) (lf 954873077803057196) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 2105577) (lf 792721504474628104) (lf 2105577) (lf 2105577))) (node (node (lf 46731190509587) (lf 107212987531294) (lf 46731190509587) (lf 46731190509587)) (node (lf 134702591025317) (lf 100059182333980) (lf 134702591025317) (lf 134702591025317)) (node (lf 123709085573265) (lf 7822320309438543102010) (lf 123709085573265) (lf 123709085573265)) (node (lf 140754267570396) (lf 855771899526365196) (lf 140754267570396) (lf 140754267570396))) (node (node (lf 2080612379) (lf 107214866579514) (lf 2080612379) (lf 2080612379)) (node (lf 1531963) (lf 86864371712030) (lf 1531963) (lf 1531963)) (node (lf 15101272265) (lf 950356287794053132) (lf 15101272265) (lf 15101272265)) (node (lf 3490079) (lf 855771900063236116) (lf 3490079) (lf 3490079)))) (node (node (node (lf 22541666230281) (lf 3195235) (lf 6789203550022498926628) (lf 22541666230281)) (node (lf 26940786663433) (lf 79169937834000) (lf 26940786663433) (lf 26940786663433)) (node (lf 141300197695649) (lf 105558217064488) (lf 141300197695649) (lf 141300197695649)) (node (lf 7852564517) (lf 140751649718314) (lf 7852564517) (lf 7852564517))) (node (node (lf 1187857) (lf 878307490654584856) (lf 8560226106682844512324) (lf 1187857)) (node (lf 1369129474381414416) (lf 1008889885857513496) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 8560262138234951729288) (lf 819754093328646196) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16846315699) (lf 6494001586253917896712) (lf 16846315699) (lf 16846315699))) (node (node (lf 117110136283269) (lf 116561319460904) (lf 117110136283269) (lf 117110136283269)) (node (lf 93696104730989123407855638) (lf 116553870049308) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762089264516544363790356) (lf 1008911876090331200) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17249067233) (lf 6494001588452941152268) (lf 17249067233) (lf 17249067233))) (node (node (lf 10551960965571011592206) (lf 1008913531800387648) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1126004372998078634) (lf 927828389891768350) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1827037) (lf 1004396184921784334) (lf 1827037) (lf 1827037)) (node (lf 3178801) (lf 8560117993903508357140) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1204363) (lf 3440961) (lf 828759099197292592) (lf 1204363)) (node (lf 123708011454617) (lf 684626310076760080) (lf 123708011454617) (lf 123708011454617)) (node (lf 1564735) (lf 837756397210255390) (lf 1564735) (lf 1564735)) (node (lf 6241755165) (lf 122607358967856) (lf 6241755165) (lf 6241755165))) (node (node (lf 1006739467) (lf 3449251) (lf 8560081975002093977638) (lf 1006739467)) (node (lf 102266058326154) (lf 7822257235954015617040) (lf 102266058326154) (lf 102266058326154)) (node (lf 97926681115943859833552900) (lf 98961147199532) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258153) (lf 1044957721847988286) (lf 7047258153) (lf 7047258153))) (node (node (lf 114908697059465) (lf 98966985670684) (lf 114908697059465) (lf 114908697059465)) (node (lf 8929061901273753084066) (lf 8264979098121896673304) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 61028331806735) (lf 9371900851529957670964) (lf 61028331806735) (lf 61028331806735)) (node (lf 16577781943) (lf 1153025967338799112) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282224791) (lf 123158389325868) (lf 12282224791) (lf 12282224791)) (node (lf 35737953558581) (lf 864793387331960860) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827033) (lf 1004380791356112904) (lf 1827033) (lf 1827033)) (node (lf 3227913) (lf 7010591487311040937996) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630814725) (lf 3440973) (lf 936856485370658884) (lf 4630814725)) (node (lf 1351717) (lf 837748699420655632) (lf 1351717) (lf 1351717)) (node (lf 106115691372703) (lf 98959536521256) (lf 106115691372703) (lf 106115691372703)) (node (lf 1585320401457348688) (lf 1004410480049553444) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 42334217707533) (lf 107212047613968) (lf 8560118005998136262698) (lf 42334217707533)) (node (lf 11879637135) (lf 819738698689249304) (lf 11879637135) (lf 11879637135)) (node (lf 13893165191) (lf 927843783054671916) (lf 13893165191) (lf 13893165191)) (node (lf 17114718415) (lf 6789032397843495747592) (lf 17114718415) (lf 17114718415))) (node (node (lf 1543675923) (lf 139651063988252) (lf 1543675923) (lf 1543675923)) (node (lf 64325255864357) (lf 810734797835190300) (lf 64325255864357) (lf 64325255864357)) (node (lf 44535523155985) (lf 8265042165009354391606) (lf 44535523155985) (lf 44535523155985)) (node (lf 2089211) (lf 720657313635139596) (lf 2089211) (lf 2089211))) (node (node (lf 119307817394325) (lf 864791194952532022) (lf 119307817394325) (lf 119307817394325)) (node (lf 4362543129) (lf 1008916274136809500) (lf 4362543129) (lf 4362543129)) (node (lf 5973385289) (lf 1044957718224109576) (lf 5973385289) (lf 5973385289)) (node (lf 3424537) (lf 792721504877281294) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4764852231) (lf 3359067) (lf 7010528450110397169700) (lf 4764852231)) (node (lf 88859811120682653817520134) (lf 810727101253877776) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1581121) (lf 1008905279020367912) (lf 1581121) (lf 1581121)) (node (lf 942187) (lf 1004399485335765034) (lf 942187) (lf 942187))) (node (node (lf 87420906365067) (lf 1008913528579162128) (lf 1153055656837546032) (lf 87420906365067)) (node (lf 1071953479747289230) (lf 864774695634141208) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 99135754527527676485861384) (lf 116553870311468) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 2105521) (lf 936836692550746120) (lf 2105521) (lf 2105521))) (node (node (lf 46732801155093) (lf 1144021518340046878) (lf 46732801155093) (lf 46732801155093)) (node (lf 1098979476296319140) (lf 5100601372) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14027399313) (lf 7822347331036307374138) (lf 14027399313) (lf 14027399313)) (node (lf 14093884496544902398014) (lf 140748226920460) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 2080595987) (lf 1144021520219095098) (lf 2080595987) (lf 2080595987)) (node (lf 3959840811) (lf 864777994169024542) (lf 3959840811) (lf 3959840811)) (node (lf 761939) (lf 1004407179904008204) (lf 761939) (lf 761939)) (node (lf 3227941) (lf 6567779561946705330196) (lf 3227941) (lf 3227941)))) (node (node (node (lf 79790579942186610048679940) (lf 3342691) (lf 7674674287159932289060) (lf 79790579942186610048679940)) (node (lf 57727112241161) (lf 1143993478645383184) (lf 57727112241161) (lf 57727112241161)) (node (lf 1153027620231119008) (lf 1144019866924613672) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7047274567) (lf 1004403883784994864) (lf 7047274567) (lf 7047274567))) (node (node (lf 26939175854089) (lf 107212584878104) (lf 1153055658985029712) (lf 26939175854089)) (node (lf 1450129) (lf 7084360455804573614104) (lf 1450129) (lf 1450129)) (node (lf 5302231115) (lf 7379535397975390371892) (lf 5302231115) (lf 5302231115)) (node (lf 7852564565) (lf 1153012773199069192) (lf 7852564565) (lf 7852564565))) (node (node (lf 954862087049461892) (lf 100066497314860) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 101717107957927) (lf 837768490630152220) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002018649834406084) (lf 9371873836529263165504) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2105537) (lf 6494019602851450667020) (lf 2105537) (lf 2105537))) (node (node (lf 86441664369572064459407374) (lf 927851487487967304) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 9224227823600260169882) (lf 6715425577628246376478) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1810587) (lf 1004407180038225934) (lf 1810587) (lf 1810587)) (node (lf 3326257) (lf 1153055654958497812) (lf 3326257) (lf 3326257)))))) (node (node (node (node (node (lf 90119) (lf 3326259) (lf 855774099891798052) (lf 90119)) (node (lf 8191210140627843104910) (lf 116559171977292) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 3959857181) (lf 7600869293167915466782) (lf 3959857181) (lf 3959857181)) (node (lf 1728667) (lf 122606285127700) (lf 1728667) (lf 1728667))) (node (node (lf 110511187370119) (lf 3211631) (lf 8560172045895129923620) (lf 110511187370119)) (node (lf 57728185999397) (lf 810727102864588816) (lf 57728185999397) (lf 57728185999397)) (node (lf 565315) (lf 1144024264971190312) (lf 565315) (lf 565315)) (node (lf 16577798375) (lf 1099000916437008432) (lf 16577798375) (lf 16577798375))) (node (node (lf 44533509398541) (lf 86863767650332) (lf 44533509398541) (lf 44533509398541)) (node (lf 92487031319406406334308386) (lf 8264952076524132401176) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 113263322349706) (lf 7379562419573154644020) (lf 113263322349706) (lf 113263322349706)) (node (lf 134706483601589) (lf 7010555456314998652936) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 2080563219) (lf 105564055535660) (lf 2080563219) (lf 2080563219)) (node (lf 135802102669479) (lf 954862082686615580) (lf 135802102669479) (lf 135802102669479)) (node (lf 729159) (lf 8265096218100487585864) (lf 729159) (lf 729159)) (node (lf 3252619) (lf 8560054939110678544396) (lf 3252619) (lf 3252619)))) (node (node (node (lf 7158066364012550996100) (lf 3227973) (lf 828760198708920370) (lf 7158066364012550996100)) (node (lf 1008911880453079184) (lf 6862873421732043227152) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 69823350956087) (lf 864777994974527518) (lf 69823350956087) (lf 69823350956087)) (node (lf 778319) (lf 17181179987) (lf 778319) (lf 778319))) (node (node (lf 11476770955) (lf 3219847) (lf 1153029267886997542) (lf 11476770955)) (node (lf 24741897609229) (lf 7822284257551779889168) (lf 24741897609229) (lf 24741897609229)) (node (lf 954873085387358340) (lf 837769590141796396) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 8255299691) (lf 140752455237700) (lf 8255299691) (lf 8255299691))) (node (node (lf 97317584773261) (lf 107214866432028) (lf 97317584773261) (lf 97317584773261)) (node (lf 3825639475) (lf 7822284261949826400280) (lf 3825639475) (lf 3825639475)) (node (lf 114912858300559) (lf 7600896327959819272246) (lf 114912858300559) (lf 114912858300559)) (node (lf 7852597305) (lf 9002947931467330224136) (lf 7852597305) (lf 7852597305))) (node (node (lf 31337759285257) (lf 878304193998700596) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362543159) (lf 1008908577555300380) (lf 4362543159) (lf 4362543159)) (node (lf 2023635) (lf 950356287525617672) (lf 2023635) (lf 2023635)) (node (lf 3260685) (lf 7674701295563557027852) (lf 3260685) (lf 3260685)))) (node (node (node (lf 10000375941) (lf 3539279) (lf 140753461575790) (lf 10000375941)) (node (lf 88255274414891845003001860) (lf 954842291477118992) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12819325111) (lf 5100634152) (lf 12819325111) (lf 12819325111)) (node (lf 141302345375905) (lf 140748494888996) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 79174300680324) (lf 810727101253836816) (lf 7231952435987167510576) (lf 79174300680324)) (node (lf 11476983951) (lf 927825091356753944) (lf 11476983951) (lf 11476983951)) (node (lf 40136939708425) (lf 105558217064492) (lf 40136939708425) (lf 40136939708425)) (node (lf 2105583) (lf 6493893499862860808200) (lf 2105583) (lf 2105583))) (node (node (lf 10403094675) (lf 107212987269150) (lf 10403094675) (lf 10403094675)) (node (lf 101716973740197) (lf 86866519113756) (lf 101716973740197) (lf 101716973740197)) (node (lf 44535388905489) (lf 9371954895824997842998) (lf 44535388905489) (lf 44535388905489)) (node (lf 16846315707) (lf 9002677717688710758412) (lf 16846315707) (lf 16846315707))) (node (node (lf 6789122479188201341064) (lf 1008913531129298998) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 106115288703129) (lf 139646433067036) (lf 106115288703129) (lf 106115288703129)) (node (lf 6510288921) (lf 1004384090159480844) (lf 6510288921) (lf 6510288921)) (node (lf 3391773) (lf 1153011674090078222) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11208351879) (lf 3375457) (lf 1153014974101405732) (lf 11208351879)) (node (lf 127005875298439) (lf 954842291477217296) (lf 127005875298439) (lf 127005875298439)) (node (lf 1441187619047669808) (lf 864793387331960872) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1990851) (lf 950367284923760682) (lf 1990851) (lf 1990851))) (node (node (lf 10671497359) (lf 89620398571544) (lf 8560172056890246201400) (lf 10671497359)) (node (lf 35737416605737) (lf 819738698689380376) (lf 35737416605737) (lf 35737416605737)) (node (lf 128107668906181) (lf 1144027563506122796) (lf 128107668906181) (lf 128107668906181)) (node (lf 1153052362061512880) (lf 6493992579054663139336) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 83418980840616371454885892) (lf 98966985670696) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 34638441930803) (lf 98959536521244) (lf 34638441930803) (lf 34638441930803)) (node (lf 1728707) (lf 900825483691229248) (lf 1728707) (lf 1728707)) (node (lf 9445881521099733975230) (lf 6789140486433576091660) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 12550660251) (lf 107215269232704) (lf 12550660251) (lf 12550660251)) (node (lf 34638576115755) (lf 1144001175226744862) (lf 34638576115755) (lf 34638576115755)) (node (lf 680011) (lf 140746884276236) (lf 680011) (lf 680011)) (node (lf 3211559) (lf 1153011674492731412) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1204357) (lf 3506487) (lf 855775199403425830) (lf 1204357)) (node (lf 106113677910169) (lf 954876383787122766) (lf 106113677910169) (lf 106113677910169)) (node (lf 4362444829) (lf 6863008537417445982238) (lf 4362444829) (lf 4362444829)) (node (lf 9224371956932425629850) (lf 1004399483859370004) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 110511187435657) (lf 3228021) (lf 1153049058962374692) (lf 110511187435657)) (node (lf 57727649128457) (lf 6863008529720864587792) (lf 57727649128457) (lf 57727649128457)) (node (lf 1630403) (lf 1144027563506122792) (lf 1630403) (lf 1630403)) (node (lf 16577781927) (lf 882806687604965432) (lf 16577781927) (lf 16577781927))) (node (node (lf 10035389090457605750796) (lf 10939072540) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 100617462112403) (lf 7379517368183718068248) (lf 100617462112403) (lf 100617462112403)) (node (lf 12249052440094493458500) (lf 8265006135112823734324) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 1040503) (lf 1153018270757289992) (lf 1040503) (lf 1040503))) (node (node (lf 10268893331) (lf 13086851116) (lf 10268893331) (lf 10268893331)) (node (lf 7010591510958326464662) (lf 864791188308672540) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 679959) (lf 1008922871206674508) (lf 679959) (lf 679959)) (node (lf 3318163) (lf 6789194529629104635916) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483101701) (lf 3375433) (lf 855785095008075832) (lf 2483101701)) (node (lf 319523) (lf 8264825971336519286800) (lf 319523) (lf 319523)) (node (lf 69823216705567) (lf 9371810767442782191646) (lf 69823216705567) (lf 69823216705567)) (node (lf 1827023) (lf 1004393987374891044) (lf 1827023) (lf 1827023))) (node (node (lf 13624270987) (lf 3408255) (lf 6789194546121779052586) (lf 13624270987)) (node (lf 3288702989) (lf 7822320286348798918672) (lf 3288702989) (lf 3288702989)) (node (lf 6912811079) (lf 927841584031383596) (lf 6912811079) (lf 6912811079)) (node (lf 1957999) (lf 140753864745076) (lf 1957999) (lf 1957999))) (node (node (lf 114909770817673) (lf 109962102112284) (lf 114909770817673) (lf 114909770817673)) (node (lf 7852171315) (lf 8265042148516679974936) (lf 7852171315) (lf 7852171315)) (node (lf 8191291231262545068174) (lf 7379562420672666271798) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13872483031964266987576) (lf 720654015100207116) (lf 13872483031964266987576) (lf 13872483031964266987576))) (node (node (lf 84628054252196339615170568) (lf 107214463926324) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 35737953542185) (lf 927847081589604380) (lf 35737953542185) (lf 35737953542185)) (node (lf 1826967) (lf 1004403881100640264) (lf 1826967) (lf 1826967)) (node (lf 3522833) (lf 1153029266142167052) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13221666949) (lf 3473749) (lf 6789149506826970382372) (lf 13221666949)) (node (lf 11074289796) (lf 6641539514444890226704) (lf 11074289796) (lf 11074289796)) (node (lf 17114325179) (lf 139646432804904) (lf 17114325179) (lf 17114325179)) (node (lf 9445746397716005126304) (lf 950356289538883622) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 9664831620) (lf 864780748316999696) (lf 7674728336952530599984) (lf 9664831620)) (node (lf 16040419471) (lf 711652306961285144) (lf 16040419471) (lf 16040419471)) (node (lf 44535120437257) (lf 1144019866924613676) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040927441) (lf 8559955857719852957704) (lf 16040927441) (lf 16040927441))) (node (node (lf 1220629) (lf 878304192522305566) (lf 1220629) (lf 1220629)) (node (lf 134702322573477) (lf 1144001175226662940) (lf 134702322573477) (lf 134702322573477)) (node (lf 14027448521) (lf 7822284280641524072506) (lf 14027448521) (lf 14027448521)) (node (lf 17248985309) (lf 792721504743063564) (lf 17248985309) (lf 17248985309))) (node (node (lf 7969822190145161576584) (lf 864793387533336634) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 101717040857240) (lf 1008922871206674460) (lf 101717040857240) (lf 101717040857240)) (node (lf 15101272277) (lf 1004392886252634124) (lf 15101272277) (lf 15101272277)) (node (lf 3408159) (lf 7674728318260832927758) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1122313) (lf 3490145) (lf 8560081973902582349860) (lf 1122313)) (node (lf 22542605918217) (lf 837748699420786704) (lf 22542605918217) (lf 22542605918217)) (node (lf 106115691323553) (lf 1008908577555300392) (lf 106115691323553) (lf 106115691323553)) (node (lf 7047258181) (lf 1071972721200316458) (lf 7047258181) (lf 7047258181))) (node (node (lf 10671480967) (lf 878304192119652376) (lf 1153049060304551992) (lf 10671480967)) (node (lf 11215908654132547092496) (lf 83567984345112) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 8560262142083443769540) (lf 6863008549512073887796) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16577896691) (lf 7674584199774221926408) (lf 16577896691) (lf 16577896691))) (node (node (lf 99516071190661) (lf 109964249595944) (lf 99516071190661) (lf 99516071190661)) (node (lf 34638307680295) (lf 109955994976284) (lf 34638307680295) (lf 34638307680295)) (node (lf 64327672045589) (lf 9371846814931498893376) (lf 64327672045589) (lf 64327672045589)) (node (lf 2105599) (lf 8781388846397831544844) (lf 2105599) (lf 2105599))) (node (node (lf 1946329101) (lf 1008911876090232867) (lf 1946329101) (lf 1946329101)) (node (lf 102816351084699) (lf 864777994169057310) (lf 102816351084699) (lf 102816351084699)) (node (lf 614427) (lf 1004392886386851854) (lf 614427) (lf 614427)) (node (lf 3162411) (lf 6789203541226405904404) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1204359) (lf 3277117) (lf 882798996190953514) (lf 1204359)) (node (lf 123708011454623) (lf 1008922877850550356) (lf 123708011454623) (lf 123708011454623)) (node (lf 1423172670513905692) (lf 8264961087021922041886) (lf 1423172670513905692) (lf 1423172670513905692)) (node (lf 6510321693) (lf 122606687879206) (lf 6510321693) (lf 6510321693))) (node (node (lf 900803497552822404) (lf 3375481) (lf 8560054953404329705510) (lf 900803497552822404)) (node (lf 10994736881380184383522) (lf 7084387473004291375120) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 46734412128261) (lf 837768490630152236) (lf 46734412128261) (lf 46734412128261)) (node (lf 7047274569) (lf 140749837066296) (lf 7047274569) (lf 7047274569))) (node (node (lf 88520417992845) (lf 10939105308) (lf 88520417992845) (lf 88520417992845)) (node (lf 102816619585683) (lf 7084387477402337886232) (lf 102816619585683) (lf 102816619585683)) (node (lf 12249052438445024641036) (lf 954862082686812212) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16577880247) (lf 8560117987306438590472) (lf 16577880247) (lf 16577880247))) (node (node (lf 10671546515) (lf 116553870237740) (lf 10671546515) (lf 10671546515)) (node (lf 9076653869361651826838) (lf 954863182198259740) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 974871) (lf 17181696083) (lf 974871) (lf 974871)) (node (lf 3547567) (lf 8560081960708442816524) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630618117) (lf 3539273) (lf 140749837697080) (lf 4630618117)) (node (lf 1368227) (lf 79167790219280) (lf 1368227) (lf 1368227)) (node (lf 106115691405471) (lf 8265096195010743402526) (lf 106115691405471) (lf 106115691405471)) (node (lf 12986944728738600517712) (lf 1004399484933111844) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1155085) (lf 107214866432035) (lf 9002803834970951778346) (lf 1155085)) (node (lf 11879669903) (lf 83565568294936) (lf 11879669903) (lf 11879669903)) (node (lf 13893181639) (lf 864793387331960876) (lf 13893181639) (lf 13893181639)) (node (lf 17114718439) (lf 6124949611188743929864) (lf 17114718439) (lf 17114718439))) (node (node (lf 7674638256168252850316) (lf 116559171977244) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3825639445) (lf 9371900836136794882072) (lf 3825639445) (lf 3825639445)) (node (lf 1712209) (lf 8265006136212335362102) (lf 1712209) (lf 1712209)) (node (lf 8523833459) (lf 6789041407241773760524) (lf 8523833459) (lf 8523833459))) (node (node (lf 101715094462601) (lf 1144021519816441908) (lf 101715094462601) (lf 101715094462601)) (node (lf 3825639465) (lf 109956263641116) (lf 3825639465) (lf 3825639465)) (node (lf 9076798002143725928598) (lf 950373879711924232) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3293461) (lf 1153049057351761932) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2617319431) (lf 3424599) (lf 6494019616045590200356) (lf 2617319431)) (node (lf 10846928731713944436742) (lf 7822131135164449013776) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 140200551833759) (lf 98961147199528) (lf 140200551833759) (lf 140200551833759)) (node (lf 942181) (lf 1044957720237375526) (lf 942181) (lf 942181))) (node (node (lf 43432789811215) (lf 927848735286345744) (lf 1153035865627951152) (lf 43432789811215)) (node (lf 16040583311) (lf 810731499300388888) (lf 16040583311) (lf 16040583311)) (node (lf 99135164195684672269221896) (lf 1008916274136809516) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1908945) (lf 828750301493657608) (lf 1908945) (lf 1908945))) (node (node (lf 15944596496389) (lf 927848736225869854) (lf 15944596496389) (lf 15944596496389)) (node (lf 134702591025301) (lf 102258474024988) (lf 134702591025301) (lf 134702591025301)) (node (lf 14027448465) (lf 8265042167208377647162) (lf 14027448465) (lf 14027448465)) (node (lf 2089087) (lf 882793497290637324) (lf 2089087) (lf 2089087))) (node (node (lf 1946378259) (lf 927848738104918074) (lf 1946378259) (lf 1946378259)) (node (lf 4228341811) (lf 810734797835272222) (lf 4228341811) (lf 4228341811)) (node (lf 15101272217) (lf 1004399483322499084) (lf 15101272217) (lf 15101272217)) (node (lf 3522847) (lf 882793497827508244) (lf 3522847) (lf 3522847)))) (node (node (node (lf 40133852274697) (lf 3228003) (lf 9002812838871671652388) (lf 40133852274697)) (node (lf 57727649128487) (lf 927820693310373904) (lf 57727649128487) (lf 57727649128487)) (node (lf 141300197630113) (lf 927847081589604392) (lf 141300197630113) (lf 141300197630113)) (node (lf 6778560549) (lf 140752455024682) (lf 6778560549) (lf 6778560549))) (node (node (lf 9346855575561) (lf 900803493189935128) (lf 1153035866970128452) (lf 9346855575561)) (node (lf 1369129474381381648) (lf 1143997876691894296) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 8560262142083443769480) (lf 7822239241346715402292) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 9224480056519836713138) (lf 6789149491433807593480) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 810731505810817156) (lf 123158389325864) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93696104703966975552176150) (lf 123151745122332) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 102762974726248130400632852) (lf 1144019866924712000) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17249067201) (lf 6789149493632830849036) (lf 17249067201) (lf 17249067201))) (node (node (lf 10551960982613777399830) (lf 1144019869408149568) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1126004372998078618) (lf 954849988058644510) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1810643) (lf 1004399483456716814) (lf 1810643) (lf 1810643)) (node (lf 3211569) (lf 9002839851673342902292) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1335435) (lf 3506497) (lf 855780696961564720) (lf 1335435)) (node (lf 123708011454609) (lf 5829855753602429288464) (lf 123708011454609) (lf 123708011454609)) (node (lf 35738356244535) (lf 7822257243650597011486) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101305045) (lf 101165807951928) (lf 15101305045) (lf 15101305045))) (node (node (lf 2885787659) (lf 3473785) (lf 1153018272770555942) (lf 2885787659)) (node (lf 26941055131685) (lf 9371783738148436525072) (lf 26941055131685) (lf 26941055131685)) (node (lf 117111478853765) (lf 927840484519739436) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047028777) (lf 1071979319612260414) (lf 7047028777) (lf 7047028777))) (node (node (lf 97317584773263) (lf 107214463729692) (lf 97317584773263) (lf 97317584773263)) (node (lf 8929043885775664726162) (lf 9371783742546483036184) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 100949364644900102929465414) (lf 9371954894725486215220) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1144050111280365750) (lf 7674728314962298044424) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 12282159239) (lf 139648916504620) (lf 12282159239) (lf 12282159239)) (node (lf 31339772813353) (lf 900822184887795740) (lf 31339772813353) (lf 31339772813353)) (node (lf 1777863) (lf 122606285029384) (lf 1777863) (lf 1777863)) (node (lf 3260681) (lf 7231952416195958210572) (lf 3260681) (lf 3260681)))) (node (node (node (lf 9463472261) (lf 3457357) (lf 140750643003460) (lf 9463472261)) (node (lf 55528894308389) (lf 864770297587531792) (lf 55528894308389) (lf 55528894308389)) (node (lf 140200686117047) (lf 100059182366760) (lf 140200686117047) (lf 140200686117047)) (node (lf 1585320401457315920) (lf 1004417077119418404) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 42334217805837) (lf 878288798419763216) (lf 1153022671085568042) (lf 42334217805837)) (node (lf 16040468647) (lf 837753097467166744) (lf 16040468647) (lf 16040468647)) (node (lf 15503777927) (lf 954865381221548076) (lf 15503777927) (lf 15503777927)) (node (lf 2089199) (lf 7674476113383164837896) (lf 2089199) (lf 2089199))) (node (node (lf 1812111379) (lf 107212987236382) (lf 1812111379) (lf 1812111379)) (node (lf 3557072917) (lf 819741997224149020) (lf 3557072917) (lf 3557072917)) (node (lf 53331750412361) (lf 927841584031563830) (lf 53331750412361) (lf 53331750412361)) (node (lf 2056435) (lf 6051198665889813790732) (lf 2056435) (lf 2056435))) (node (node (lf 101715094446217) (lf 878307492667850806) (lf 101715094446217) (lf 101715094446217)) (node (lf 3825541145) (lf 1144024264971190300) (lf 3825541145) (lf 3825541145)) (node (lf 729173) (lf 140746615840776) (lf 729173) (lf 729173)) (node (lf 3473689) (lf 936836692953399310) (lf 3473689) (lf 3473689)))) (node (node (node (lf 2617434119) (lf 3391835) (lf 7231889378995314442276) (lf 2617434119)) (node (lf 10847144912192639614982) (lf 837748699420753936) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 4362592313) (lf 1144013269854748712) (lf 4362592313) (lf 4362592313)) (node (lf 106994141370981130044981282) (lf 950357389318963242) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9731956875) (lf 1144021517400522768) (lf 9002839868166017318962) (lf 9731956875)) (node (lf 1071961176731369614) (lf 900803493189976088) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 128106595147973) (lf 123151745384492) (lf 128106595147973) (lf 128106595147973)) (node (lf 1712305) (lf 1044923083607834632) (lf 1712305) (lf 1712305))) (node (node (lf 46731190509573) (lf 2953117731) (lf 46731190509573) (lf 46731190509573)) (node (lf 1098979476296319124) (lf 113254932480028) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 15101206673) (lf 9371873833230728282170) (lf 15101206673) (lf 15101206673)) (node (lf 14093884496544365527102) (lf 6125057699778824273932) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 2080595979) (lf 900825489529700416) (lf 2080595979) (lf 2080595979)) (node (lf 3959840795) (lf 900806791724859422) (lf 3959840795) (lf 3959840795)) (node (lf 761931) (lf 1004410478438940684) (lf 761931) (lf 761931)) (node (lf 3260709) (lf 6789140490831622602772) (lf 3260709) (lf 3260709)))) (node (node (node (lf 79791760605864921497911300) (lf 3211625) (lf 8560118002699601379364) (lf 79791760605864921497911300)) (node (lf 31339370061861) (lf 6715425569931664982032) (lf 31339370061861) (lf 31339370061861)) (node (lf 1153027620231053472) (lf 109956263641128) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 7047274535) (lf 1004407182319927344) (lf 7047274535) (lf 7047274535))) (node (node (lf 44531361898505) (lf 927848735823216664) (lf 1153055660595642472) (lf 44531361898505)) (node (lf 12953460881) (lf 7379508360984463310872) (lf 12953460881) (lf 12953460881)) (node (lf 7181279307) (lf 837768491838160948) (lf 7181279307) (lf 7181279307)) (node (lf 7852433461) (lf 6494019600652427411464) (lf 7852433461) (lf 7852433461))) (node (node (lf 954862087250813060) (lf 107214597963820) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 101717107957911) (lf 864790088797028380) (lf 101717107957911) (lf 101717107957911)) (node (lf 8117540287063797563540) (lf 8265096213702441074752) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17248821441) (lf 6567806579146423091212) (lf 17248821441) (lf 17248821441))) (node (node (lf 105014166282391) (lf 954873085252239432) (lf 105014166282391) (lf 105014166282391)) (node (lf 4362559541) (lf 6862999530218191224862) (lf 4362559541) (lf 4362559541)) (node (lf 2056415) (lf 1004417075643023374) (lf 2056415) (lf 2056415)) (node (lf 3162419) (lf 747687708834709540) (lf 3162419) (lf 3162419)))))))
set_option maxRecDepth 524288 in
private def p38046 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17e77c8f0b07360c0411d813d1dde08b43f287ef06fe104c192834906963b3479382ab0ffe1e94780829507ca0f641f1805e849b3c9404fc6810d56218a02fc13d1dde08b401c82410fbe222444886751b7236d404f82990cb21974356825904b61c0402f87110ade0dd42f9880b1152217a04fc13d1dde19d41168007013e096c75f865b0e0215c478f804b04991e9609e8eef045a3c2c155803904821f7444a87a523463afc0f791991d9202b414e51a3814e0a728ccc09d01f203023ffc13d1dde08b478582ab1d9a00e412087dd112a205477c83d5052a1ffc780437f8fde1f9409e8eef045a0d941bf82570cb21a04003805b1e4a3b248d182992331468e09e8eef053e46661678f0088273be4785823b027a3bbc209831b063e1bc479382ab027a3bbc33a83d5045a0a5478083e91e3611841a0919f04850a563f787e5052e0a5432c800704b51ffe1ea83e91e36118420a44138fde3be4785823b003a003c0a491990826468414e813d1dde08b43f78f0110c60a5c14c868101423c943ff8ec8a34304f4777829f053a3c02209c13d1dde0aac1ea813d1dde3b3401c822d052e3c041f48f1b22b6118412087db0fba229c44a87f7102a0bbc20980f503de031475f5199827a3bbc0a48ecd00721fbc3f28ef91e1608b432a865904b6001c02d8ec923320f548cd8f0107d23c6c8ad82ab08c2091c8cfc7dd112a467640a8414a33708b414f8294a3330074785823b027a3bbc116829d1e021aac14f8f250ffe0a521bfc13d1dde08b41b2837d1df209ac12c414b86960dfc0a5831ea32f17442db5191827a0cac777516780d609a2449c325046e04f4777915b06560d047888f2706fa1bc488048818ff22254440488f83d607a4013488d886a0fca431c2310fca1fbc12d8827800e0a623ffc3d905ae3c6a3fac8ad112d1ece3558f248f0f07a41fb46e9893a016c78d86e904b51e163c280088dd708bc12c825b06de016c78d82cb1d911ba63408892893b08bc1b5825904ae1a0402d8f25059e3b2220dc88d114e21fa128c26705ed09362b6857109523c7a0b4c4870ce615c424e41678ba2160209ed1671e1608d409e87f5049d04f61268f27232245a40078029009201440268ebf1e3e04f4766413f914a1ffa09ec5710ce607bc78a825122ce3c2c11a8db91b6a04f420d841908c20f5478d813f0f1e0504788834706f60c6a09fc2350dd21bb4788834706f60c7a09ec5710ce6121c40a87870f66209c447816702d2126c24e8701027a04fc2e5850d0a121bac2f98863232b06c43cbc7970f85224e1668f248f1f1c040b3878f1125204620a88110ffd464e0d18220895312342545191849a3c9c3938f23231f1b54794518380d616da408c8a510211e0e1698f1a86cf229c3fb424da30609448b38f0b046a0934127835906aa0d3c006802900923b3478a8f111d7e07bc2328367046a0f5414e4367846605042098811102a1e0c3c387ff0f660c140b1836707523c6c62084351885460e12891671e1608d47808231049a093c1ac8355069e01247668f151e223afc23283dd2305463679282d71d91462e45287e4a2fb08d41264251864a08d4128804d1d9a0d0c8be5189846a014412851878f0e1fa23c8c65f0f2221f23fac049055e3afa133c7e5114a1fd20cfc66b004e099c33580270e3a067c1cb4253846a1bc4129800f063d461604f82a3052920161598f00860b0504182478b8f1620128c0c2352301460e0f7809f0552104c14a917910214606024824ea2ff1b747945167a2ce45f6793874d1e5145ee246805109491ede11782588f1f1e3c3db5179914a1fba8b3d1671e2a1c9c79186e31e5120063f388a7100145de0269168a2eb0134125c235049545ce0938edca2e317448b7c6230b0145b63d28895104d45ae3788320a2cf08d48b28f1f22d200a4024804d1d7e3b341268325068e0d547888f2704660504376857103de059c8b387b0a2d308d412751678f061ffc18483dd07ae3c0415a8f1aa2cb08d4028824ea2c702cc14e51618462016c12d515f915a1f328aec6f1069e1c2a8adceef067e3b328acc3bb074e0ef456c515787560efc5864fe386820d0c7f1515580ae19fc12d51538d7219aa055c59d0b3602ac057860ea2a31c3c398914f88ce226c44e881c8f2b18b432286430eca18242964793913e22843c98795106a1f0426d8595035d45364458834a29718b42ea855b0c95452613b826b1de1451e317912a89cf029c06244df89ce137c2db4ddb9bb637742db5145a232082c8a1c1e5004d13e627c859f09e54506246857b095144fe2ec81cca27b17640e7513b90d244e6454884aa26f186c2ba913583e2213444e87c8a267185c0f8863922631f1c4548868a25f13f4288512d889a116463845918b2e16443ae512b896e14ca894c7450ed1449e318871b0e8a1db4892c2cf07f1448e77a8f0504f63c32890c62b0b9a060c1de81fb223f06c488ec7cd115a1ee288dc62b03c21cec0fc83f58eba1f5443888b283a307442d181c687e70fd430683f2a233065c0f1820aa22b445488bcba708022dda88ac403081e3302889c62b03aa4432888c1e704090c0e1818374a21f17341d6872ca21b1094884510b8c4a16ec309863aa213062c0fb51078c2a152428851058b8e18da054c0a50152183a881c23107b20a5a880c149063d) (ReplayFast.packedGroup 6 0x72a24ec8710fa90f9620e81f687c722a43e343dd8e5a0e06437887111410dfe3e68367915a206a19ec1950e360e4a17ac043049d0bbe3e688ad0f890b560c89110852b0794102425f877a17340d8425980fe1f944528798849b1a4434785b6848b1d1411fc71b0ecd033e11b869122cd000e09e8eef22fe3c2c15580028143011c0664003a2fe3c2c0018f1b027a3bbc050918f1e460a0c1f2837e813f228402fc8710f8100168bf8f0b00063c6c230809f22fe3c2c0018f1b00be3c4409e8eef045a033c76480051df20b541638f251e021aac14b87f1114e1fdc17a400586de09ac17787f9112a001412240cfa2fe3c2c0018f1b00be3c4409e8eef045a033c77c836f04d6016c177826704ad033e0678f151e52093444a8893047d09368bf8f0b0ff20bd211fd17f1e1604f477787dd06fe0a0c36a8f22819f45fc785805f1e2204f4777832904fe0bbc1b3837e8143017c8c88f10813f000c78d805f07ae3c42002c6570ca608b43f4880304b208fc1834003827a3bbc0028f01054a000a002c09f027a3bbc15a82c51e1609ac77c4003813e04f4777822d000622543f980a11e1609ac77c82d305a236da001c09f00be3c4409e8eef045a1f743f48877019e000c15d82c105863be47648f2504da016c35586811e2a097c2348365000a3c9c1e5832507c60922002c22d06621bb400282488007033c40187dd013e04f47778f0b04fe09ac78a8ef900be3c4409e8eef045a0a5479383310dda0924001824c852b04f4777822d07c6224c12440cf9006027c02f8f11027a3bbc1168657047e033c7668141049b0f7418440cf827a3bbc33a8f270cee3c7c0279140813f017c788813d1dde08b40678ef905760b1416982d11e163c047928ec9053e36d43f988950fba027a122c22d0fba1fa4122800104ad033e0678f0100be3c4409e8eef06560a940678f01027a3bbc1bf86550fb23b2445282d704990016002865e819f017c788813d1dde0ad41668f0b1e4a1a0437587e5114a1f64155805f1e2204f4777809f86560dfa02fc13d1dde08b402f8f15019e3c2c13f84a709be1f6445287e507023be424e8f1b013e3c0416586e91d91027e24e8f1b07023be414a833d094e137c3ec88a500be3c5409e8eef019e3c2c13f809f0caa463224ec3811df2129c26f87d9114a1fbc3f2805f1e2a04f477780cf1e1609fc116836b093a096412b8f010cb2209a1c0c3811e36129c26f87d9114a1fbc09e8eef045a0b1416982d11b6e3c02253c0cf1e1604f41558eee8703017c78a80cf1e16118c14a823b07023c041638ec9094e468c75f44a780be3c5409e8eef019e3c2c13f856e8703033c785813d1dde0a7c26f87d9114a1fbc25382d50701129e785813d1dde0a7c2538f248adf0ab407c84df05de0d9e1b387da852b04f477780cf1e160aac26f805f1e2a0a5478d846307aa0cd48cf44df80be3c5409e8eef019e3c2c13f833506fd0a561ea805f1e2a04f477780cf1e1609fc11683e91e020a7c19a837f0fb222943f784df00be3c5409e8eef019e3c2c13f83351e020a7c1bf87d9114a08b416982951df1052e058860e819f08ec2b7814b019e15bc15a8f01067a1ab409e8eef05760b0477c86551d91028616187b3027a3bbc11682c1014115be35680cf00be3c5409e8eef07aa0fa47808335054a15bc1bf46ad819e017c78a813d1dde09b415d8ef8819f20143568ebf027a3bbc1528f0122e620143568ebf00be3c5409e8eef045a029c06483350052012c78f867705661ffc77c87e504da1e92065c0cb001a033a402c8291e36017c78a880508be32a41d58c42900b201478d805f1e2a0c346dd845f193136ee02f8f151b7304f419a8eee900b2014414cedd08ee3ca2402cf1b00be3c5411d8805029704f40a58eee900b117c09e8eef188632dc13683d9100a3be2050c0a11d910cf602f8f15027a3bbc19d833d1d9a3c9c11d88289b6f3c947648db58d5602821bfc13d1dde08b41bf465580b608b432a825b0ca6196412187830141195611687e50fce229445387d90fe2090c32a80a086ff0dfc12083e31e4d22462cf85a10f29205e444881690c71cf43aa482982920d448b540a181420a62405c61f0b011ffe09e8eef05660ad477c8f1b04da12723d2c8a50fb2091a3c1d1790fb11ab609e82b11ddd19768c587d88adf1f6445287ef027a3bbc11682c309bf1ecc14b4413897213da0a5c2b1054a3afc8d18f0080d71a1c335405fa2fe08ec09e8eef045a36dc6dd8f0b00be09ac1418ef91e460df43458269002a005c034806b06360c8c192834906961bcc7668f27234200e433a82490fc21a9443284c309be20a478f84870ae2126a035cf0b027a3bbc02f826b1df20df411d82831e461a2c134806900d6006c6db8dbb0cd61bcc18a85b7079e1764352405f9e16017c0a58f0b00be04f477782c51e360aac20943819d9202841c0414b9e0204f4777829f02961f6445287ef0702028476482d505a23c9478d84a78d56440a209c14b07cb11843ed836705e10e0609e8eef055608b414c919b0d560f643c18f2480bf3c2c02f88a50fb2052e09e8eef05560dfc793823b0de2052c1a5813d1dde08b46db8dbb07c60904122915b0cee19c48808f1f1e460e04246804f0af6137c25343e3827a3bbc014803d00723c7c8a08ecc86ff08b433a83410485)) (q (ReplayFast.packedGroup 6 0x1ff470f8a5b0d6a313432285d50bae311404c8ad507a201dc78c46b596a2310c8ef8bd512be258c31a86b50456313c0e1876f1b75387e14a87fd187e2d4462191df17aa16e41d38711041a085456a83d1189a06143128887237a219c437886b029e05640ad88ad10e2227461e8c4b10a622843de85d10e621cb412f8c450df2132c26885991c3e3a3a3fecc3f18860e9c5a887110ffa2f5431591130f9a22b444b8867110e3134316840318821d04310877b0eaa192437c85590e5a172462251f9829e1be41af47fd987e0a545a887fd189a08441e8877b1b77310c6dd8c43074e18cc3a0844d21ca109c62791f18d7e1da23fecc3f18862d444b1895f0d6a313c3b787fc9c3f45941b147fd96a2310c4b1895f187e1ad462786330806310422886bf22510a565a88c3f052a2f5431581d503161ff42dc91df1886387c62685d70b9e2b5462583ad02b6186c0d686850f721be445687cd0c421dfc88491b30856310270fd1df188616e40c581d50c56387a8efc5b9031618ac1d391130f9a22b43dc8867110e31342eb85cf15aa312c8b7c15b03591ff65a887fd188645bc62691d78c5a47ea8c7c0cb01763d728b7cb510ffa310c0c581d50c56171470fc6170c76219c45687cd221207d420e84310856313c62086310ee6387c89482f90d86296c06b8c4886071c441d18302a24b0f1c2414e1f887211fa3fec62b22261f3445688670ffa313c318916f110f171430b863a8ffb257c4b186b5189a131631691f0852b2d4461f8711052a16842d185b90ffa31342ea85d70b9e311456a8c4b030a0eb42b1861b02b606b434287b90f761be445688a91156212c3108575098a47543bf8c4123421d5462787350c52477a262cc3f15aa06141d681ad0f8221c445087b9115a214c38883d11c3e166426287308ffb30fc2dc85a30b42185c3fe91d5188221d46278773234121d631287110e7610b43ae88770c751ff661f895f12c6310c35a8c4f110e36ea1f3c55f0c9d0a565a888750ffa313c2228961224a31043b9873d207618cc3b385b50e2a081414a829d03c6406c19183e72059449622286330e8a079c8eb8207224a463a43acb510ffa313c319887522df47dc6264887a3f216d435f918e90eb310c6dd8c3f18860e9c38885c50c4a185c31d886f10e2228439686f910d622743de87fd189e18cc22891f905aa06042d48ad5035a056c0a7916f18951ff63198c3f0ffa21d48fd8c4c90eb18a4319871112c225942e286170c76219c437886b115a21c444e8809115622843de8875083a10b462081e723aa0b5410381810b52066c0cb8ad501ce03b41d691bd221e06c452d8027029e056c37c80771896311424f858290eb18a4388875d0e6a1cec62081e723aa10dc0c0819107ee2b5418083ad06e91ff63198c3f1886109c2018c4103ce1ff422682048ffb30fc62183a703220f44226902e8d6b0e9c20184270c521c442e286170c76219c43788ad10e2202442088ab103e2284402876108ce1cb439885ed0e6e1ce433d840d0cda197c43e88751032229c3f687fd100e21fc44386a102860bcc12d86b50a9612c402d852082870dcc1bc8143061147ee3bf91f4a3f318cc2289110a3ef1dc48fac6210c9947ce0b98580a3e318848f7c77b0c9947b6186835e8caf10bc0f08656a3d702a401351e9887611f28f3c5570a6547962298204a3c710748f0c2f908f5477e216875ca3bb125481e51d58c6647528edc633087a476c0308208a3b718cc21e8edd052a078c01351d98b86152c31c51d78b5a16d48eac4372221474e30b87dca3a3039c1154f1f9036207c45688710f9a21bc78f81f6a353310c5a891a91b75202e2b2880aa39f1f740c1887303ee1f5e41187d6a39b111c1c951cb8c66471e0ce91c71b7547268d98c40a38f112488851c58c1a1d528e1c34120f147061ba91bf913a20328dec6170b8e1f740d691bb90d646e644e87bca36f22b432b51b58c4246ce3a08754a3630c041fb51af9036207c45688710f9a21bc0fb85e30c750d9e1b388aaa35b18cc2269110a35736ec62151a98c66469e22682d4a34b1af429651a18c621114102860d0ecd466e0c2842b2335467e31c8eef9dde1f328cdc5c70c4a078488181f6a323011c0bb801d01991d0e2b487430ded463e318874508a21db28c6c0e90a5d45fe2b28580a2e7062c3d2501fa05e119480f51678aca15f28adc87110dd0c6e0a4831aa2830f8c3dd5103a23a06b2793c63108b2026e35f876a81330264005809a9e4b18843aa4f1f8b1618ea78dc4550ecd3c5635f87649e230c341f94f01861a0fda77cc6b70cd53b263148ec89ddf22b443346578c52195a76ec633087a3b360ce82049d9318ec43388ad0caf1f3445586569b77100c6204db7880e30f2452c1e501ba080a342c5c10ac61a12449c86f10e2207a43bc867109b22b44554831861a0e4a414c0f703e1209e2068c3c900b18a438984270eb91ffe0f3863322220fdc0cb819d063d1a3e0b0868e8ff3219c88547f18c521c4c218875c8fdf098c33547e98892067488847e584c60e623eec5c70c751ece89d85768f4b18ac21081e103ed1e6605d80771d651bae26e86e990961ab645488308d232274426468f8c36158c2dd85772276442a342c577035a196642588a90f75195e0fb85970eb915be433863a89bf1a143b244a7832a) (q (ReplayFast.packedGroup 6 0x18a452d81730c421d046db83f703ce2f542148c4712c22b542e683bd030643946228645238d258614a830d071e1d041fb860714b618b44b08965032a175c1c9824d0e2e19aa623ca5b0c421c3c314829507360f0c56a85cd188e060c6258c450b9e471e45691c70f7206b2916c40d188547ee37c875494b7296c8fd8c4ea4570c341f982c9071d47ee14a91e523f53136319819d03ce082a52dcc4d23f617143128b510c2e18ec43388ad11561c3c14a8a5b18821cec3ae841d080e48b252dd1fb16a21c3c14a843324562b5452d922d987a48761e0922494b71d0462685c50c4a185c31d886b113a1ef41dc8159243206b462581830aca188c5ea863303ce487452d522ba3f60a54914c433078a4892913c0bb03e148963be8c4985f611ea52dd1fb052a10cc62685c50c4a185c31d886b113a1ef443388ad108205cc109819d041e079c1058a5b15aa0fdc06880f1061a312461e85430a420ee40ac85950359488e0b68026a4431f3406b81f8a43f100c5a851fb96a247ec8d5521d89f6183a90dd217044d48662e2910b0dfe0f728fdc74118862d448fd8173052a25844b2840d187a0c341fb81e903d6079c1138225242f06541e1838f072616849058261039a05bc01351fb852a47ec22a8c4ea3f7107462686250e1e36dc620873b0eba22ac4568867110e2d426dbc447052931163e688ab03ee17c43ae4657835a027c39641738cae05cc6db8c450efe11f26dbcb5123f631040b98295078236da909cc3d061a0e461f982b3071f0e3c2da8390a3f70a543f48bd502e610cc32b862d23f61dfc31085cf0bae46cc23e8c4b15aa1be41cd91cb8c36056c0c186848caf195c5a843f587ea07da622c17308760a5232bc173189a171431282950c2e18ec43388ad188a31048e58bd50cae313c8f2c71b087e026e31887730135195e39d8656a3970a540b9843d0efa101c23e83c1187946a62fd85fd07ed311614a87e917aa05cc2198c4d188a2b540c191a9239605648e38c3d0b42168c1e08830a39705cc2e286250c2e18ec43388ad0f9a0a543f48bd503aa060c0fa843310d622743de886911521f1c8de81ab03e20e6c07b847905f2296a8e3c14f02b605646258c3d0aca1c242c051a98e82189414a85fd0c460fdc625830d02b630f41dc91bc988b05cc14a8433078a209e3be847c8fd318cc3f441c7889609120b9cc43038e2b540b9862d16a231144138bd5188e312c2e791ee86ff07dc1bf8466988f060c0ea862b077a173430d815b035a1a143dc86f9115a1f343d281f7188210a48da8771189d209e62181730c5a2d448e38294838f05cc3168c450bae47ba0b9cb51188a310c14a8c4d0c4a1714443886710d622b444e87cd0f7a05cc56a83bd038e2f540c181ad0f4a053c0ad81591882312c61e830d0aca1c241b091650b09071e8e5829482e72d446268c43052a06548d48bd503aa05cc52d8c47104e071c2068c3d052a25842018c4123ca0c34021835a904f0a541e18826a0631afc318871b0e7a1db2623c625110e21a445487c70c2e053c0f880bb188d05ce621817320614796186824f06b540c614a819512c2100c2068c41187a0f0c18681c706b6022412741739886185c0a7840d187a05cc6259213188d31163108b511886313431285c5110e21ac44e87bd206231145a88c4d0c4a310c443886911521f1c14a819523ca2f540ea8a5b16a2184414a8c47019602ec7ae81f1080610343a7814f188230f490ac30d07860d7a622cb51189a1894621888710d622743de85c5188a40c656a83bd206206b40ad862318953b362fe85f51d9940c60c0818323ca2f52622cb51189a310c3128887052a0654435889d106621a4454884b0b8a18444b28623188e312c2b19213029e058461e83c3039607442ec806f011231142518545092a40c426e87270ae5484e2b18295032a189444388691152212c2e28575081a125461e8c4507864846047913ca3cb17f42fa91e50529483e316878107cd483689c8898a41702240418026a4131df417f8482a40f0ecc902c6ff0e59480e01f80c88feb1fd41ba5201915a20223d9c5630c26442c37f87b28feb1fd440451ff909a225a8fec4ad23bf22b44298598a3931c5438c866aa2e3224c2334e8f8be21fc270fc5d30b0130fe37c872c9043227441048458c5a15642ea8648904321ac31d47d59046208235ac88b10890a5661f8b51052a1ad470f8bd51d1e296c8b88c4d043a2b543bf83ad0b9a062c0ea862b0e2218843ea8c4f0e7a258c0d687b90f8222b443887cd11424424887842b0df247223eac3ad0b9a062c0ea862b086244243e687d5115a21c43dc88b3035a1fc439a8962a2e3062c0ea862b0b8a185c31d8867115a1f3488481f5083a10c421580d7189e310462486310d861dcc8944e8f9c3e2f540c581d50c561c444b08965043e08646268ad50b8a185c31d83ad10ce21bc8de88ad10e2053c0ac815b0f9a228461e8c4b22121cb420e843108561be46278c410c621d1474785a10eee1d9a747c7450c6215942c085830bfa45941fb8363062a11d477c91289c3f1c441098217041e296c6268ad50c4a171430b863b030a0eb4437886b237a21c444e814f02b622843de8c4b0e5a06c42b286f900ee45c46224dbb80ee06c24b1c15902b630f4625895f8e121ff631187548d6b0a5461f8c43074e) (ReplayFast.packedGroup 6 0x46ac5678bef02e60eec2e686210c5a1d04422855f17e2192403d85cf17ee158c30d815b03521eec454884b23f615da8e3c62d07cd46ae5f7862d02e6175c32686490436293441bc2ed0a6e21142a98bf117ea2fcc03c8c4f017620dc08991a790461eba8b8c1a922df46e43d550e590821482625c8ad108109161228173077609140f386210e823c4c22687c3042a312c88883d322de1dec8728172a2df44441e986210ef621145108173013229cc03d8f18a2231d047804c4b8ef6312c1e881730c42439642280990a523c62625ca6d1442188431681730ef6312c4228a7d013229cc213807b1e391f0e310862d2222168c8f7452980ea01e457641b388923c020d4c1b30b1606a2122c1e70c4218b43a081731e262bac2e683bf089a439466787710ece1da412285a10b6a169c3578ca90c92082c30781850a6e14a406884fb17aa33243e186270a46208c42351278c421a7c66291238ef62112872c44d1e262bac1df85cd03ce18b43a083f71fd2228443887c117aa06040c29111195208541868a71193201d40ac81b29fd31c3c310872d0df21dec3aa4f138c5a08448d34f078c62312a775d1b9103936de2b185bf02c21bfc30d8576989f1a7c2e48079095a150426d4c4b8ede47c24cfd07b03823baa4a1c1852379037606e899f1285311e225876f04892d461e8876f206d0a5618682949287251c4a186310e82113c3b791c90ecd067e312819e933f1d0422881e707f21144318874116a2267c2da876f0ecd2d460f384510c622d4261fcbd50f7a227443591d297ab06b40d8814f02b2056c03d8c99199633140b3c5650c461c240b34b518322082c167876f22512b56224819d133f079c319911123a2082a4a2c5c122dd25062b2862323e50b5684e8291224503763a0817301ba333c6768bfb03ce11341fb83f905aa0c3434cc40d19490b562e28625110e219c456880910de21c445083010776113443988230f5e21ac44e87bd03ce18cc4cf89a1196a1c44398837705362bdc0c882d50416083406882c701de03c415b8a7d19ce0bb45ea854306260444087802704fa07bc0b78fe881bb1d041ea81730c521c3c06e83bb15aa2d444a0894517f21714443886710de22b443888091156207c450872d0e621be4336869f17e2050c5f58699187e0894230840d17d20c348d483f70eaa180436e86db0d8e40845f9853b0a922fd452680eb225530fe4a38943032a10345f4830d078621f61c987170e3a19aa34cc3d50e1e25044a2862917f2221c43388ad101222ac4378871103e0eec2e288a10e621cb4336814317d61a644a389430eba103423387370e722fa4176865f061a293443e83f307ee206414d81e9100e485c18382252051050e34c83bb0e1e109c402840d08ce1cdc39c814296a305cc38786290e82079c1fb83f904760c045a88c4d0fd20c5c18691d1015a0eec1068c3f17aa10346514bd585da03441dd85c5110e21bc4398871104622843d78731081a0b1c07882b717aa327a61fca7b118a29ac2e2888701de4864437802714f221c40b885650c46174c4508c3f0b01310e1dd840d08ce0bb45354b5183ce18cc0b983bb0e1e18a45a8842719661714443886f10d621cc438889d104622843de87af0e621a5434f8cab18860f445738c47189608ac073855d0416168c0c085b3036201bc27b4c4b8c66407415b8206988f18cc176828f14da097c07381810415310e0f3863303220b54105820d01a20b1c07882b714da32bc1768bd58a860444087827d03de42640dd8fe896a305cc1dd870f0c522d441e88bd519662bd42e6818506ea2024620c8ad1036225c3dc84670e620a3c0d84bd587761714443886f10e2207c45084670e620a3c1418f1305ea41ea5a8c1e70c660eec387862903220b54105820d16a229ec65982ed08ce206c456880906e60dd42c59151056e09f486281c11e0d2d461dd85c5110e219c43788ad10e2202440f88a108ce1cc4176827706e629b256ac447083a05cc38783bb0c520f542268941128a2fe45f585c5110e219c43788ad10e22024455881f11421d7420684670e5a1cc439b87390cda1a640a1c2770cbe050c43e8819100d296e2a79146833f45c444340dd8e1e18a43a08989199a261c5f785c503ce067c57583bf23a6219c437886b089a22b4438889d07ee202445087bd06021cc434a869f198a0ddc65487e9189a0c5c186822b0236048406e8c9901c613e490c8027093e332a1bbc18506ee09f40d8419f83ce18cc30b85c5130e262438786290e82064431d886710de21cc45688711046202442088a10f5e11341fb82d507f2082c180820d015a29c452d8ca906320c5c1868c99076e48643968ccb0df2159431185d30b0206ec0b8819e94b703442e2870f0c520eac3988a5b06ee16540788cc90a86148427e8cc694b7034413e82770222150c0788cc8867b44740fb429587860cf20b9c29502e6313c8f28b5123560a540b98c4f14b6258e316844b0ee20912322c44b03ce449c626417394b605cc3878645043a085c5a88ad517aa060c0ea8963188230f639d8965885e0fd631483f492c7191414a843314b605cc5a8821717aa087456a81830e1e1dfc31087410eaa258c37c865707360ee4909847a8caf173432b46459886191490f8c408c8b2d44621922d0c8a30f24b0d20d0e59191614a830d0e1e)))) (q (q (ReplayFast.packedGroup 6 0x228443388ad0f9a05cc1dd85c503aa1c3c2148731033e07dc34f82ed051e0a0c0c18aed14423b64803808b049d40d61e9902f08522bdc652818302b206b24bec62b15ce32d40c1870f085231123fec76f01ba18ac443886911521f1c0b983bb0c2e07543fe819512fa0f0c90f90350d3e33642ec913d0396023c0a7921303e140d636a9034a43f0eec2148c43888e40ba4bec1730d3218ac443886f10e2228440f83bb0b8a1c3c2148731081a067c621869f051e326c223808f1db11ff6315888710ce22b43e6911310de21c445083bb0b8a075465a870f08521cc40fc819f0d3e034417282ed195629b404787218aba04e22c0c0dd0e9e18ac443886f10e2228443388ad0f9a05cc1dd85c503aa07cc3a08581044a089c390921f12fa490c3fe497d832a18ac3a083c3061a1d5437c872d07cb1c342cb83e507251ff6315888710de21c445083bb0b8a25f43fe86f90e5a1c3c34c521f8c56221c43388ad0f9a444c4378871114222ac2e28741247a32d461fc44f1e0d1c86315888710de21c445088691152212c43388ad11561f342e286170bea17f43118721038e492c4bec62b110e21bc43888a110d222a44258867115a22ac1dd85c50c2e25f438784290ec21cc4206819f0d5e1a5434f8c9b05ca1574373497d994a487c67547218c4617dc88983bb0e8225f44bf8cb10ac6487c64a923d196a30fc34a869f1956023c2ae85d909f2492424987210ae530fe31185f50e621c3461f87650d8a43ba91ec3bb0c561c3c21487610e621abc34a869f05fa1b9c2ae8caa8b030374315888710d622743de886f10e2228440f88691152212c43388ad0f9a05cc1dd85c50c2e38b481b858107a2071c223903b0852118457b902503060bf453e923980ea06c22c0c0dd02e60eec8898581077640dc71680cb1eba38a41e18c430852071c909ca7d221302ec6704e2994da02ec6564581a06e38b406e81d50e8205cc88485810d2a1a7c3fe86f90e121cb41e5870f038e3364047855d247215ec27c45818ba6188c81b8e290c56411439887330b2e1be40fa858101a21b5c36c81bf0271442681b8e2d02e630fc39886950d3e4424047855d1dc213e41449165201944266558cd50786487c64d4c3f83aa18ac38685970e1e07dc20e8767196a33ac1e1921f19491d3e06e81f3199a30fc1128227242603742e286170c5618ec4378871114221a4454884b10ce22b43e681d502e61dbc667870f0e9e48f434a869f198a023c2ae85d909ee13e42d284b722ca332441b8ca922120a34143829105fa3b9a884c5c50e5a1be48848c9907860c341ae51098df217642e28617243e332c2c08cc7037614ec1a0907c906f18ac21891088e9f1dbc667870f01ba171430b862b0c7621bc43888a110d222a44258867115a214c0ea81730bea17e4311874f198e332c2b18837243e331464c808f0aba176492687310d2a13dc27c84ab092645942cc85750316053c65483c306c549364c3817307360eac6548195061a44fc1ae816f049d490e31881c6a427171430b80dd0c5605cc9099243199e1c3c31d886f10e2228492686950d3e3314047855d09f24594927828705223bca927c74123f61cb2926c74123f61ca2921c17301ba484c2e2861703aa18ac3a08631038e490c65487cd07561c44456889710ce18e429b922f198a023c2ec92370e5e1a5427b85b11e2948de3a091faa427171430b89871312075431585f50bee17e42fe8623198e332c41b8cc5011e15742ec921310ce21a443788ad115221c43e6884b1142487c64c923724920eac654924b888e4442924c7410e621cb434a86f909ee16c425c866b062a1bda921c741038e49046544c3f999a30fc9229242a48f158c0a78576a48b29c436d8cc7019602ec2a48f58a48729c48c78cc6a48318ac884923f883a3c1a61fcccd0b8a185c06e862b02e630fc31d886910de21ac4548871113a1f1c45087bd23e62bac91f808f0bb203740ea923d0aba1a5427b85b30392053c0f880b70dba04ea91fc17301ba33342e286170c5630fc31d886f10e22284662869f247b261c0b9876f199e1c3c398872907360edc1d586f9193232a4186923b86ba0d7c026824ea46f18ac2cb871103ee32a4919c41d222147ce0c183bf17a930fe06e85c50c5605cc8f98c3f15d547ce8f99237246548e604785d90aba07242d984f70db247c291bc08f0bb2157466391f10a76332425b86d909ed48ce2ae9042a3e703748f985c50c2e07543158173198a1a7c91a8aeb246614dc2ab86391992331c433886910d612b427e88ad1152227442087c71066148426d84d501a201bc249849519960bf42b285d30afe04cc0a780b703e148d62e2862b187f060c1df8c3ea467410c918ccc5245f151466351f381ba05cc2fa85f90c46332c8f98aeb198e185c0ea8837245a33128f9c5c5077e47ca916c55d05fa47c290fc56302c21bfc2bb52138b8a18ea8d2c4b7234947ce3118ccb0ac6331c30b81d50c56060c0ad8bd50f761ef4454889d0f8e212c43581f10aea142c88251f18bb2023c09d813901460334025804709e247be2d981c8906f1714315869f0a8a125431c886710d622b444e87cd106613542558595095a07d466480d10aae14ba122cfed0376433206ec0dd0ef603741228bef0c4218b40b991ab23de088452688370c9d47be06e82450c42) (ReplayFast.packedGroup 6 0x331a928c6bd0a9e44aa918c6250e7a261c4c491d910d622744198c4f199248be35e91c90ec9210634f8079092a137217ac73d047e064410682f51082176404781cf03920f2c1ab875490831cf44108cc905ea083411f8ca90e2205cc1d585c50c4a06443198cc50d3e48bc2568cc709fa48c445688410a42034422c8208a463225c8fd872e8b03174c2c0423f8c66115c11f4c9988b21da2410c6330d7a03a43b285b123cd0bd610681910c6617f422c8204838f001465b817305ea1dec387873b0c52076c66686170b8a20841cd83b71932071c538863b10ce21ac456889d10ba22ac419875b0d5e48c466285d924a217cc2b185811995494692c86af2256495a922c10f05160432895c633225548c62e2869f00f2152c26d92530b1a13ec2f948218e1e171441086170c521cc434a869f198a4944538863b10d222a441d92450a6e153c9188cc6a48b491436e9254a25703c4895525594e2331c06580bb0a923e52922ca71051e491466380cb0176152475f81c11f4149462ec873b0c5203742ae808f0eba13dc45584b7115a332431bc8670c6e14ec6634dbf8ac615d217ac56f05ea3332410c6170c52208444d456f8c6618842eb82110c990bd63878005196e1cec31481730c2e171417a856f073636fc31d8867115a22ac3ad86af24aa1b7c928525b8176331a928c5c50c2e18ec43488a910764944723c6d721b136fe2e2870f038f1cec314820d01ba1d7445588ad10ce071c31b456f8e1e171430b873b0c5215bc45688ab0eba1d6c06e86af0c7621a443788a910e220ec450873124a21b7c92a456f8b8a185c314856e85eb171430b870f000a32dc39d862903b6261c0b982e50c76219c434886f10d622b44548871113a2174455883b114220cc3ae875b0d5e4944398828b04fe0374538925524b617cc72382f51b7d496e27d9253198a49662a79257998e13f4664525594e2331c06580bb0a923ed2929c5c50c66152c62784db199212ac078853481bb064410680dca4a31a5434f86e7198a14dc2ae854f198e29c4918ccc9244302ec76cc4fd0a29071e0e385d92461071e0c881cf011e48c206ec633083a039c104400582e63b640e380dd000a18840f9877b2492173c91083bb0e821d5437c899f15ee472c675524f82b2186c926c6ff0d09488600280dd03e618840e3877b249205cc76c83bb24414926316864d0c9248f62af8220a44300142e785b90ef6188442281c701ba3b643a081730eaa1be43878c410e5a2bb45798aef1132158c30d84951152212c2b9521f8c36486e0ad8684a42f01e408941c7800a1dec0e3437f8c560dfa89ec62b08ce206c40e88ad113a1f3444d81f714eb165c39841c7800a175c310862d01ba075476c864d0436071c53a85c9227929d62c5862b02e610a40fb87cd115a206c53a51278776119a53ac429108a0eec2e4846705da29ca0e3c0050bae18b4310864d0436192453a81c6a06b070478641c78a6e00142a980050c42211406e8ed90c5a05cc81a912705da01e487288ad0f9a444c0e380d7239f313c0888833113a1eaa89ec0050c422114893c99f19b1071e67381c7195d439603c882f0f52313c08980bb19b540d64cf8a7c94eb037476c800502e61884316864903aa21142a9840d085218ac1dd8a7505da4544233869f1036334c456922094eb1d045358a75118a29cc34f87550e121b5c2508a79092a43e276cc00501ba1d040b98ed91fd32bac0c181d50c5607cc89385cd077e47cc3dc87bf0f8222b444588710f9a20d445081f7083a3fa43b887310e1e333a7f4caeb077e173489386210c5a40d42d087671fd2333a81acaeb0c5a193432482210a6e156c2aa8cc5199201ec25684da9db305cc06e80050ef6311a70fc61d244d311e2eb86210c5a1934324821b14e214dc31588450aa631146628cc9198e20bc06b84ad09fa22b48724c45908a154c6628c4f199130fe11a835c9283125426a474f809a05e2002c0dd0e8205cc3a78005187e48fc31881d5081a328c4a08c47196525063888940987f05cc06e81d50e9e00141dd899d133607cc676870f0852103465189411966310457a830d088e44440f481eb187d3106214870f077618ac0c185cd1882311261fc3c3243640ba4a0c3bb0c5644340c587cd0fa222b444e881b112e1ee4406846706f209dc13a87310e56097c2dc85bf0df22bd44a08ce88f1b0024432878c852b112c14a499f8e8230fa4bec61703aa1ff631591ce8d330c34223911103d207ac90b45818e1225021f2c1830359093e2b286231c3d00162c080dd0e9e18ac443886f10e2228443388ad0f9a05cc1dd85c503aa07cc3b7824f044a089c002819512fa1a641e1830d07ca1cc439686950d3e1be466c835d011e15743fe43e58c560f924bec62b110e21bc43888a102e60eec2e2870f08521cc4396840d033e1a5434f86f9051e0a0c4be83c3061a0d7c1ae816f22d125f664d8447011e15744cf87fda2ca13e2002c0f50c56221c43388ad0f9a444c4378871114222ac1dd85c503aa32d438784290ec21cc40fc819f0d5e1a7c068828f1956023c2ae8005228e1474657424f8ede0374315888710ce22b43e6911310d622743de8173077617140ea87fd12fa111c81a830d07e608e41278af7030606c40fa806f00ea01ec0688a7d19b21c8617e8720849f18ac443886f10e2)) (q (ReplayFast.packedGroup 6 0x1a7c40487310b2a227c450888b10e220d43e084d90352124c0a7857e901317341df807b0d3e06c404f87308f9b08443f447cb8c56060c0fb47af829e06a21b3c36708cd1a760a7917e89e71cfc33541c7913a20ca0a1d1bb035100160e3800502e6050c2ce85a109e61cf43b78f1489e716e42cf869d0baa17642e8840309e515d641187ca89e70eec6618ae9198232fc38786170ac6056c885886910de21ac4548871113a212c45087bd0aea1cc40d484930d2a01bc03a84f30aba29ba34ec69d08062bac1dd85b919862ba465c8cc10e1e01ec34f85cf0e6232fc450815b10e21f040d4469d8bae2bac65b4143838e00140b9880d130e18dc88a81431b321f320a1c6370286445231bc6212245050e1dd86250c6a100c4c0898519862ba476b8cbd0b8a221c387863310ce21bc4358873115a21c444e8823101222ac40f88a10f7a1ebc398869d0286329c0ce84530c6e08ac537820905da01d406881a903de042a31bc9830d8e18da65ec6330c6a18941dd8981130a330c2e288870e1e219c43788ad10e22024455881f11421cc4396869d0df2050c653819d08a632f41158ecd238a081265ec453033a18cc073820b193317f48e2498782e6071c40683bb000a261c64c876f0f9a3ba466b8cc117f22bd42e5807b030606c488e87a499332bac65e8aeb1dae3264774c62124913b5e6618ae918822fb24c3cd99130d333e31083e6999701ec5394987838e00140b98aeb130e32f63bd8cb7999e335a4c3c005038e203420189869933332c66b498782e62bac5748cb9198201ec31083e7013229bc065898719752f5653a81b0901b071c002880d17aa1dbc64c87cd196e44523e6c6250ede1cf44438867115a1f34201863117da444c78d8ca6993300140e3880d1b322f560b98c990ef62f5488a8173077618942e2888710ce21bc45688710f9a22842018cc317da10a438781d5081a20dc0cf8731192e329c1768695051e0a0c1e18a6f011e157427c91651dd12f563bd911507761894443886f10e2207c5ea8467080610346618c97084e329c1e18a7714de1b6c7648cbd0a861b748644ec98d8244aa53bc2fd14ed326664c8cb78c42211264ccc99222a0eec31285c5110e219c43788ad10e222ac450840319862fb4214819f07760b941768a6f0aba330c5f684290e1e1d8439886af0d2a1b9a64cd11507761894443886f10e2207c5ea8467080610346618c97084e329c1e190cd05fa1b7c65d8a6f0a9243b25eac2e505da333453bc20d011e15740738138901b071c0028bd5196e1dbc31881c7000a05cc64c862123ee19242b7821b0aa646ac0ea862b0a6e0eec34f85c917de1c3438d8dad101a29dc88687cd115a4394666c40314dd29de6578ccd14d920361768a6f14ee29b4256917303161f343e888ad113a20bc40684db04ea0de26d6c73d247d2fbe3b7873d17dd32660b98005038e326488a4dab8a72337a6ccc73d08b23c1a65bc173000a071c64c8bd5038e00140b98cb70ef6333e6658cc0996f05cc00281c7080632da666c0d7131132de6618cc1196e0eec34f85c90c5a1884324842922a2157c1768a6e999733b434f85c907761c3c39d842319931cc444b8cc7915a18a4455875c998b18b48fa4cb799822fb4654c77b0add3266575873d0ede2f5431285c317de1c341dd88870d3e29c2622c6310d7e32625f7c6311e292bae5758bd5880632e2575c40315d5200e44a880295d7170c3128cc30776221c34f870f14e30e04398498781763b0a429c73b0c5210b4389875c9043185c39d81db085e3b243e3c58b0b120fd23cac0bb1eb1163e10681910c660bf407381390406020c04481e322850cf610681910c6603a42ab82030c161b0429841c782e600140e3858f199a18843168aeb077e17343bd8845198a01ec19e8ccf0e7a3fa45f7823f07ce32a41e88a7101321c440c28dad1b562f5476b87b90f7e22b44458853106a16646228c4f0956192466485a10d7a1e5219ec173000a071c2c78ccd0ef6188457585cd196e076c314873b0f8e0f9c5f791f3030610bc19e47c795d605cc4228cc500f60efc53880990f8e31142a9882f1992331c06588ad0c3a13f405d885d1b3217ca3e3c62d0c92173c665861b02b606a43dd88a90f8e496c0f843e78c5a08541f3458f95d60efc2e6858f199e208491a8bee90431cf430b86250ede08fc654818517aa1ef444e886b0c72331c2a4853b14e22084664458f95d6185c31a8625077e173465b81db130e1cec387887505ea474c6548bef10ce21ac0ce8633115a227442e88ab0f7a1d743ad8bd5083a1abc2c785f30c6e08ac10480f124ad18de31982fd01ce082c16f81e50539071e31b81c70ef633320e3c637038e2fbc0028cb703b6185c17a876f199d311e38d86310d5e11543b64637838e2fbc00281730c6e311c666498980f2473a31bccb703b6185c65b8bef05ea333c39e85c50c56261c4c4863714e248bc6648543233e4902917c631245d18de39e8bef0c56494c66492410f9a22b431b52418e7a18c49208ca91e371c6c78d52538c621af43b285b101d6479a17ac5c50e7610bc76441c7838e333c17a8ccd0ee215ba17ac1c7199e1dbc17a518d8c6612dc2a8918ca4a30eac918c7110e610bd60e38ccf02e6171430b86250c660bd45389231198a494466485430c7221a4454883b2442) (q (ReplayFast.packedGroup 6 0x13fc8ec52d78d3e05ca96ac6c110e14b4e7778638a5a30c6437b52cf830207d2966c5b5039d4b2e2ca8520a59314ec8a452c7892613d2962c42b03c244aa961c5ef03e94b0624986f922cd4afe1f181f0a28b46ec8a252bd8b6214d295dc0bb25294ae639e876f25014ade037810aa56b06141d689448dd7125430c86eb1b7d4ace06b887a92c325842bb52b1885e1f2a957c6f90aed4ab602584a4a5571b0429652a9a37222b2953c5b504094a9625680d7254a22b28d5d1ab0aed4a960e384daa54716540d847fb85e21e343fd523583c248d2950c5cb092a056c92e85ef1111005e049801702ed4a7e22c929d8e8a1d9a94dc6b50fa5491e37c9246a5330ee40d692978b2e1cb294ac61d07c620ec0f885ef0a214a4e6db86598cb206a2948cdb70dfe2582947c71706221bda946c5ed0eb54a2e2f8875ca5130a6c1fc5287a2be2134747ce8f106d4a163b892838e7a4a0638d84550ecd49fe1dc86ff02ba195a65bc5cf196d49f61f8860e813f49cc04f9230a4f7079c1055241803a05da374c6e90ae506660cc9240915b1f4442188aca4f349cc04f910ea4ef1cec93ac70f0eb91a7637c869c8a5714ac2835231875a48c2939c185075a06c2938c4ad0a4149be02284a2a4db03ac298526b81d604e2934c18303aa07d2933c6c10a61499689d8572a4c7185c31d81d510ce457c0fa42ef85de07d2930c8770c75497e89c88690c75497624a8dbf0a1e496e41f884ea4b336fc89c925790d218e22f9c5f3116549560cb8026a49b182c29a5241861e053291fd20d0ae548d639d842b07e9483e25684fd0a4147de2f78520a3eb065c0a651f38e12459a8f3c58522f60d8a8edc3e110b11e6e30e815b128a12543cd51d98f1a216a8e9c73b0eb946563b89194a39f1c6c3b351c58996477a8dec5d122fd46be8dc885d0b9a29d44a251ab8cb206aa8d2c0a70199468e37c910ea33f1be42c251958e36461639e8766a2e7457c4338498a2af1cf43b2515592861d928a4c4fd0a3d451630b9128a26f0c341c75133809e129288dc0e70e851e6e32c8dbe8f0b454c3734153805a054c03f87850f352db60028b6c95d70ea45754f1f808201142bf4cb78c3e19224c4c50f0a3e312c41c437787520dda456c627196d20362e9880c915315044c448a7833a476a44ec6252379226e31291ae912b189478f47938b961e4a445c633228922262b19136910f189489942f583c20bd2420c5bd108122162e2887490f710bc88d48798a9e4692438c62f23cd219631291d890c31894443485f8776455a31fc27522910c161198304893709f48aa4231846246120fcc62b03f1095e11782568933189431f430b84660c2a183c233060d0c26119830884b708bc12d429984620a6214bc231052d121e24384988487121c24d422d845a090a124c22d0491148631385208aef158c2bb45738ac615ca31ec6250c791d76314875c83fb18ac0fe41f58c5607d20fdc62b03f51d7e314875e8eb718a43ad47638c521d8a292c6270a49147e313851e8a47189c2914247845a091a120c22d048117ce43885f2905b21c4416479d912a1e723c2c8a70f09209645388249027229c40947db914e1f6a41fc88b107d1eb644587ac90ab227442a485d913a226a42bc8a910ad20ee454883a90b322b442c481990322212415c819105512d643284b48f4321943d047b591121ed232fc8790cbd216e43d865e8be721842f9485990ba17ca42bc85f0be5166642c859890ab215c2cc482d90b616623c4c8550b3112d641684b480131e24004516b8e1e259639d81e112c9458e33f825d845e0972895c18b03ef18ac0fb51298b8e18e63128638a247007419047618c521d82887c711221d4436315910c89bf18c426f4ccf8ef6333a764c54f1d913c1e39e8f06a233087c907431b84760c6a882c63123ed05a601d81689b6b08c46da5101847645aa129c34f04a5439631891288943123425046f78ad21bda0a6c56b029909a611b82688c9f18b4327464d8c5a1932325c62d0c95192631686488b0b15942c2457f8aca15fa2c1c5650b05141e24885068947123425144a5891a1292297c62f0a5d194631686508983123c260429d84720a72298c62f0a6114b6317852c8a6718bc29945358c5e14d23b6c6310ed91d9631887648ed318c43b4432184760c82191c23b06450c7e11d831e863b08ec18e4c4d84764402104c6330411080e3198202840b18cc10242078c66081a3b3c6310ecd1dae318876a8e87112462647158e2a1d0a7f4c23923453c6e11c91629e2b18cc88c4ee9831e0722420c54710813b5e0ce8453041718cc1054ecd883a1f2a65ec4b90b6d32de0fa85ef0a412f5625b855109ed2bae0c289878b8e18940d891bb220926162e3910b232a21ca4c1c2630d25260609780988e3306141bc44df8e32137a4a1c7031df122960ae924c89b31a7c26c486f8d0e1a9241ac62f096e16da406c1cb039e05b490547dd8c6622923e0c6250752250a356c4ad225e135c356883a8f7f18cc0c881e701a2113410547bd8c4a1f74437886b10e2227445087bd113d15f631291d289b3159403d85cd077e20342cb859303621efc3e0888b10e220d445084d90e66124c37c857c91570c348d4489f8b9a0efc03d869f17a918ee312863a90970724419c5b309ed208e1d587110e5920362b285cd077e) (ReplayFast.packedGroup 6 0x474a996c7572669467603a8ccaa2a72fcc9588cba8e4718a40ad861b0ac62db4391899d133632cc0c28713075a4ad434287b90f761be437f915f23be0f8c41d8ca3261a12ac5fc821314f6337c05d81f103a617bc0ed8515198214dc29e8741236610dc1fb8ce50bf20c548a9852c8e472db43918213233a4cb40c2931d019638a47d2532da63a484a98ac5490176221a8cec15b0736484c98a910b1d9b21ac8dc919c8e472db411180f505fe4c54909839b0e463b341d68beaa427056c44e48c3830a0eb444e409b80be44749898b6d0136479467688c3042610f453e929323ca29f423d86df02e64dec1df9213019615247d0529382b60e6c1e08173194a01d494948c399da088c5fd82ff265d026e0ad861b118626744cd8cb319da06141d68711256a1cf434287b90df248048e4809b0eca107477c837506021c52461d37d2706230c9bf932d088a4dbc8dc886b22154cb69968cb5075a4e02996c73d0ed21b2c23d48c38426230c4628a7d088a4cb29bfc213073611ac9bf9381270706146cc8cb4a703186c4a291b910d618e42a4937aa6ff11ac46188c5265a29f29bec15b0c36088c07a82ff262a4cbc5fd8beb0c621cf41d692b50d0a1eec8dc86f9227221ac6df863917e6125429d875517e22fd42fc8878a6f733844c6898f265931261e08c48a3c310cc9b591e104453b360ea815b0c3615dc424915f1d9a11ea9bcc1f3265e0bfc111532f8306056c4be889d255f10741cd847aa23b1df45b64439842e2fdc4ca8999087232fc939911d2589468e8d191b2872310cc1e083909053060c0ea85c102b6186c8d58577109221448af8575105207d292ec8590f8947ee2de925c995f060c0ad861b075a4ad434287b90df2457c8d992c510c6330a3cec15b0c361e7453e93790d0920de2e0815b0efe188430d81d5030620dc8fd8caf195601dc8d581ab0df246e48d987d1265d47ee0c181d50b82056c30d8713261a10c43e783f522721cd48fd8576906f29b43898837187a1f3c5379139255e46ca9bbd1b317d932be0c181d50baa1924714854d03e24ddc65753798e7a47ea9bbc0d705dd0e3e4ca899915e6060c1c78ca126eb05641dc889c871f10cc1e0830d028e0e3c38287ee8a5314a40b9537382b6442c44e886b0b2e46e40d48075243229aa9b8c18303aa056c30d89450d0a1ee437c915f0f964ac420e814719814cd61cd83c126e22fe46768ca303064cd29b8c15b221622744348183227236dc5f45327875605ca8ced32703511e761d68a6c8e47442c43591b902b606ac43491390c3636fc018889d10ce457c3128563075a2fac6db83bf0e4607540fa91df00aa131c03f879d05ea46729b7d2b519694db60788534a6d710f41e08743245f0c341c782c707e51d8e411817280bf2db4917821f042e28dc59d8ab916ea060c3c085c10c4218dc5b7807700be2da48f28b790e1e1d8c5b591b326d21be45b38b7102ba18648d547638b82158c0c1862b0e764ac40f0842f0f9e1f4424e8855116612ac256876316e61abc2a9852d09f6215c30c8b70a6d30f043108781086620c423d93678dbe192202fc63716de01dc310878125ae017a9b2c4ad16e64d8e2a986c10dcd4d4635f8768a4ff17e4324522f96da2ae45ba8b770efa48bc8f28b790e1e49fc59d931916ce4cae1dc9218a63310f490e527f96ee442c433915f0e1e2ae40c1935124fe2d9a917cb7716ea2ae45b48185245e4c643098b710a924c940b9522f96d24c4c5ba8b770efa246c48b81f3044603d4995873d26c62dac962915f10ce4d045b8853b245e2dca9b1c91b122e10e621c932ca6c30c54335535f87824d7621d9224a6b70e840d65239877e48e29acc39b264e06c29abd28710cd4d561ba92010f714d4e248860ea6a30f0455c81f32562088c5b582ff269f10cc23d534d8eee10e49a5c6bf21c94d261c0910aa68f01e4088534585f64d0e21a847aa683184c31c533f8d7a14b291bceef2215017e1d6871124e61ee402f915f11424b14397923716d54cf68af92c4a67716d41055339a21610ac0f0886722be44aa99bc443013520c62d185a1086620c299ac70f24fd4cce40791bf093a3a3e4588e8e8e9f079c8884147861a44441af835d028e1d3a998c70f0e594cbe9588ca6a6572dd499587f8a65b472404d532b909a457c98c8b691d1e2de2994c381221d4c9e03a8172a64b01d41df898687230c341c8847aa6471d141fb52c381ae4b0c291532181ae043298fc0d703e94c761df8172a5630784958531b801609a298cca3704262cea98bc28121994c560c2818314da084c5f55313a6262bcc2e38ce8a62717042dd8af495d701d45755311a1a615c47f6530fa2fe459c0b884a4a61b075441b530b83aa07da984c4c10b6d48d60c59234a60f035c938525b8ae6496c28c520d8ae64834394530590b220e2977c39b25dd20b641688a0a607215445852cba59607d2980c30d23994bfe2e292faa5fb1f5c4515131a26218ea97dc8a125f3456c31d52f7832602527dfc0d71f7d4bd61d1872ca5e71d143b652f18b6213da977c06f039d4bb60ca81cea5d712dc29652e98bda1452973c4fd10b14b962d085b503914b8e02584a2a5c316d40e552df81ae07e296ec4ad22914b6e30985bb0a8a125492c525fa4be15da077c20b01db03b40778026a5b31a7c92845018a02))))) (q (q (q (ReplayFast.packedGroup 6 0x4b4c0fa4997932e1cc29ecc27d209929c6538863aa7af09ac0b953d5a2ce05f29e9c97b123e02e446453d18022004c8e453cf8c3e173c32646878d0e1c7a4c9c75713254f362e2863aa797185431c53c98bce21529e3c5c70a9601dc24c91bb24e54f161558f72a7870134028857ea7832c2421cc18b0e221714218843926af4d5c31d539fa73e1d529dfd0d702523e6a9dec41d12f91a7642e91b90d394eee7de8868a773107489553b78fa61ad43e8862b01ae12b442a85e70a414ed636190e4a57f1f3c05d861d257d4ece2e681ac8d3b1734887869d03594eb68b393ad22fd4ec60f38222a75f45fc8b38149275b013c0bb53ab8bf617f41fc51ff8e5a47fc3ad53a98a0a009a9d3c5330a6216cc305820aa74b174427b53a383de3e429d0c047009615fa9cfc73d239245528a1d3890412081c0cd9142a73b47243b5514581be039401344ff8092092a25ad145128901662f384fd09fe477c42d805909694e6e2e3863aa733091c9cbc6a110321f8a997c213265d4a8610992a0a4af1254309912f1076495a9cac73b1e5d4e4e21b81e707ed4e460f38206a46f48dc8954381a21e0e042be538f8306484a9a4d349221d4e36602853b180d3b363878ecca7170b3c105538983c6065c10253878c26497a8fac1e323e94e160cb91d4a7070f7431d5381830626529bfc5bb0c36152405d8639110e21a42f78fbca6fb1a8403f937b8f42220a9bcc18513294dce0c2889ca52316fc94851e18606478496253718e820fda9b7c6090ed149560cd9254a6b7039c103535982b617040ea9102a54f10d423f47798ef24a9a99bc18503062cfa99ac7110e1e2e6a997c441265b039c10452a7a54e19348d0c5a10b464682416c82d0e614c4e1cd81ac8ab717542ad84f6a54f17f42fd8445254e11143b351fd8c4e47f290dc61b030a486a950c43708fd4a4e0ea87caa4b717542ac8650a44f173403b9272a43b03c4103430383160c0a8f0c49d101d470e30c849524b50c0e2158302a207062c881912a9efb157427c4f619ec20aac15282b11ef93d867b08f630552415a7b0c2a1055e3d820a2c1450341454e330870aa16f3e6415490b6966b171459a513b8306440c3e5511d8bc218ea59ac5bf0b9a2cd2870c6190aed3f8634486870b6d3ef641d85149f670a9415590b8871f0e3c19791c2871f0e3c8494f2fa27618e2766c61312c13b160c281ac99c734742188cf699971bfc30c8960995f12546df4c3d8e1e1c446a24b158e5a265e1c0863893271c3c3888b149157173442e91b90e62165c0d647fb81ae03523d6c5530c9d10e62f185e107e90e3e19590e082af175432640d59e5e3b140818fbc81a712dc2a784f681371714443405f96da017c04d8af3071e087c10b878114f22fdc0ea81830c4218dc66a85cb00ee10e465880d3194205640d587b922be07d406880d719c6154c36085330b3e1922069cb6d23ca33ac31b8cd500ee172c0c181d5132e264c9b48cbf256233743e787d10fa6187405d854707c646e43d6810d03e248e408980d301aa055c0a887fa8873087c53c863719aa01dc2e5821717ee10e4675930d0fa246e4939438f95e64c4c6748617071e2fdc1098a790efa22ac98c8ca102b20ee4766863a9157084c4558cb0932b056444e48ab875a061453c86170c7621ac8dc8cdd01964d64431c0bb1f4920de8e48766871f33a430b8af3106e32c48f28ceb05ea0e3c65f4837906e33ac218897c906f26544cc87228a1305649ad409b80be2db404d821f0a121e0431b8aed14422bbc06584a10f3b02ec24a8fae8ec710cc455450996da026c10b821f00be18dc3b18509149a2fc430d8bf30176151c95045098c6e18843c0879d106e14240b94837830607542e0815b0c361be48d9882914de32e403b81ab0f721eec8af83e3244e454a414c70f0306075461e479da3ca29f4949935c8ec718dc2e08217043e1d8c41b879c8ec718dc31087810b82085c10f87630f3b2fac5f88185075a1e6c5f9476383061e7441486f9195e218c65a45098b82056c30d81831052332c8d5409b80be2db488e809b26262bd43b18ae70c36142437c8fb326323f8289dccc710cd3ece28486f926262bd43b18ae70c362b3c7d98fe195ca058492f4fb3a3ca2bdc89d8af48a134c4c57a861b15de442c434883b0a12084c51080cb0a9202ec28c8515092a17bc27e8aed1f66221a284c61b26262bd43b18ae723ca2bdc577910b10d244e41f188670c4a158c1118acf03aa47842bb8dbf03e21254285850915da21642ae87350e761d5457485fd08664444572817b22fa0d047f051e195ea186c0b08ae522770f048f088e785ea2ba23b1c8e70df2442c435885d0ec5239e4738af70c362bbc885886710d2457c1f1883b261a2b3c1098a210196152405d85190a2a12542f784fd15da07c47d9caf10ae2153c7d948e791ce23a4391d1c9266d05fe89d8db681374474989805f16da026c0bf8722a3a70efc342c075035105fe8e9815b0c36337c0bf8213087a29ec05d8173077e01d40d487bb07c644e40f88db703a6076c6519111198105fe8e9870f04462fe417f81d5030605fc1cd847b086630f4660417f8306056c30d86850dfe328c1e0937082f705fc007817aa3a7474c21e8213263a05cc90e9372a3a74cb411182ff08f61074219870f22164de44338bed109a) (ReplayFast.packedGroup 6 0xaec72c541988ba18b4319822508ba3a846f486010bfe18cc1e181bb1b6a384c1fb81ef068e51dc1588e4aa81b18b431981c1025a08a2756c249281a37a42fa859d055e05cc7568e4b06a60d548b28e1322fe3abca368ea69d5b09ac14082831cb237047568e9987065132124c249287251a4124845d28ca504474c8de91c960ac40b954118c0217fca07812d0d9a0d34a3e4e9988ba50e4a07812d0d9a3a6477ac23506b20d3491d4e99a8223a62743c1e10f9539f62e48ef4849351a436e80d108ba0924a418373281d1b3631685af0c661674a0c43738db604d2124c6dd1bb2092473e82af0daa0dca124d4650dba376406884651c6e0ac4a40824906e70dcc0b94249864a1b343a68e87058a09226eccdd908ca375aa41c04322d15206a278172a8ff36bc0b9547da85a0ad41fd542d8b5a18c42d7863328595196a32943f28ca3a3673f84651d1951eea3d87e0a8cb1b74a32547b8f4201f2a32d4651d4151ce1428172a8e351c422f8e22a8d351a417e9472a8e30aa4a38547985623852a3bcb3b084a2da2a3ac45d0c6218cc1e18173000a2ae459d8c4116f151ce71680d128d21b6c09b5471856a386aa34cdcb28d20abca37d46b1c3951a66e5946b28d151b60f7857116e951ae36e8e2ca8d3117470e80f928cf001451b546588be3a62a25d44b1b7a0a04720544b8506512aa31cb97174a10b45e854618bfe17d43aa4e259c2a09ac1418e17289a3892a2fc6c505b536be6d7945f1c6e0a146d4545f851609fc6d04daf9cfa38e41408daea8bb1c14335545ba8b60e0c711545b9c2e09ac70a545987865102a2bc11b281d51563318265004d514e71b8da905123a0a5a1c68b04d12b4e3198b4318562b4c0ad8e06a8a318c431989d113f210bc4a8543b98561254612542f81ae37b26dac6310c6650ec6da94311d0b50bc6174db5a87618c43198c111a721e0e2178d20849338dc72e8df71d0a00d433a8db50f060922a27d44f1cfa38dc1368e50a89f513c717827f1ca5513e139826b1c715136345806504d1512e1478da0a89311bc2388e2ca88f51147288da904de38daa22d44504d609d46d054459b460a0471754439d4211dc71154418c5a18cc1124f018c0217fc780542980820252a08cdc1050a392a91ad235282238bc1418e56a82309dc1358e40a46b38dc74182711ca1323e21c8b38991b03dc02a807c98d71c4c91a4be18c5e18c43168633191a2f846359411191d197632e9428a87f118422f8e7ca87b117c71051db87be476a179c7db05e550ee319943b181f10a42138423181d50ee3188633287634b42108c18a87718c4319841f084a308aa1cce9908ca3a2aa1bce1d08ca388274ace8508ca3a525f3c61305e92f6e318863317b618c43198be717ba50d62178c7c97cf18c4319842108462f9aa19c5ad0c6216bc319845b05a20e52a18c431085a306aa11c057284550be2158d52a85b116c15d8394a84b18b4319812d044d4e5e376830685e71fdc17947a38c5e18cc05187a29bcb18b43198e231b623a340e082289bc313c436b84f48f4704543d1422d8ce219ec9cb822c9bbf19ec3504d9b848208b433a8de50ce2378433b8ddf005e00e46cd94251b8d50aea1582c1057637c2a15cdfd0cab0af472a429985323a1416982d71ca219546fb42998d5636d414c8df7000e0b44a118e50a853016ca114bdb98ce2f6ca13c42918e150962bd93fc839f0f0c0e754238d02096aa10c62d0c66089470a541f87860892a0ec05b0cfe096aa0dc1d50c2e07c2a0cc1cd0449505631e84990bbe5052a0bc867268150562c3852090f71c3c43d54138b8a12629a0c5bb268150464108b5ea81f18b43198226a81b1184750516d98f631dc29d8c7490571a843f6c8190fd91e8e03080f28c9b00d4120437386e63a4c73e82831c71121e2eb864c86e70dcc74182871c6d0dce13f828d1c810dc61b9859706e1030e14182891e0900de01b848722da030a133c05b0cfe0bcc133825a82d300b4267816900fe20ac3d14fefa81a3fbc19f9074a81b0cb41958fdea6b711049ad540b82b20ed444e517381ae150c8b981f8a81312b429f8520a80f175c10e81caa6b7084c9ad540581e21d0aa01c2f9043211e2a00c6f1063d4ffe35c84bb0a594ff6274926ea64314f499053fb895213c28e1c5bd23854fe62e193f78a7e18e29fac5c309314fce2c385950c723bbc0fb53d98ba602240b881c8a3ff012406649758e1e47fa454c7730e7a4d42428c97512b2236c4ff88a9141d15d62e6861b02b615dc42887970aea4ad40f880b91195495e47288e311fe23ec45c88a981ae22a2062c011003e031277ac54524ad3b8e77a828304ee0a3c7714ef5a7b20a241388ef4a0c7418c9f953d9a7b23b9a9f9d07305623e6a9f8d07105623e62831c2ab055e3dca82cd05905420aac8315059a0de0a9485a4f6da0b23e5c1558f6ca0b30ac4157906e9eff010404b4f659eca0a941588f7e9ecb41641548f64a7df4fb483382b11f194fb615482a51ee54fae15482a51ed53e167c282b120c14fa61b1814906454f9e7ae82b12019425e82982a5212d26e64dc89bb23914f96010801301994f8e5378b6b017632ea8cdc3ad23354f469e891689c5338a45b453e1a34e21ca9efc20f0409044e05d8112a7bb08748eb4a9ba7ba02fc05c8a9aa7bb28f405e8ba0a7b7)) (q (ReplayFast.packedGroup 6 0xfea24dce1d0556385214cc22f093508c6118812d08ba18b4319829928d608c2188c2970dc63964725826f1b810a5e14b8e2f1c8209f46d04297852e368c1388dbc852f09bc1448e5684630c446cf8297046211745f0834b061a0f446d981c11c4a38726d9c5ff0bea36a436a87549b53512ca294be18c0217fc5f04d9f846218042ff834717c30fdc16283fa852f05cc1888231025a0c942d585f50b3a36745f0800b00524e8401f804b008e1b543a686db09ee0d8418682690cf2367c14b82470fc620646d98da905563a0a6d4cda90d4136ce1558e809b53134c2668db29b3f39147208e091c7a38fc2b884cd19050c46118812d0b5616b41888011002600fc0248047288e05cc6ce86c70daa1d34349936106c1367674582ab1c950c461888be1825a0d345f0812d05420aac8d28e3297c30d3471b82a5234a3972188c17306220d3436a9234869b0d1c1a9835517c10c460b98e591d1609ac13a8e4b29063702118c45d0c6218b4319834d08b608c41e1822506212f868b48360862351ac22e86330c620d3422d82311c5a0e0c09685ff0b5616b4188928f1fd21b1c36a82dd0d264f94051866b0713004406643118e9a38b2118c12d04623fa41c44231862250dc11886330c6211741a6845b025a16b42d7839528660b4c1798e95281e04a45f0851d1b373a042328e9087130c44a1b845d281e0d34319863108ba116c1c48311286e50e409681170d8e0b723f9c11705b90c4636c86330c6211741a6845b285a0c4416182b5057608c42d585ad0d261fcc11d8173025a11742ff862d0b5e18cc2fa859d0dba1d541a88d9b024e08a40e6803f019200843354d9b88ba16bc2ce81cb28420a9470d47f3a30204b2118c34d08ba1fcca1b942d083a04b48c082308fe711740968463230236bc091940e88c71174231812c8d571b648b486ab0fe639041368e568fe709ec1438e2e8d57394c74982711c710d361a6946488c7049ca07434d869a04b422e84631c4651040e08db1230238ec14082891cfe3a743718ea08cab3fa473282a5230238ea231c46128de11746da83c308c204b431686330452045c0938e8b1fd21b1c16f434d82e6103c2008b568533049c11342978cee19d47518249809612a2118c6310c66388c70a8e2108b609b41c48e16825b0924118834d05e6118c1a68297025a08c4124845d053250fc1578e7e853318042ff941928ae0a643664463869a08c46ec434d852e04b4118824908ba503c08f8dc31bf6117c1588dfd282237ba14bc12d046209246f68dcb1c4251c47108e1d08c60a8c71182cb1c3504b61188249052e04b46f68e23058250da096c2970462092422e812d05e6515c3668e8d0c0217fc32a8299869a0a64a194655a8ae51fa179cdfb08ca37da096c45d281e0a5c1188249023e04b46fe8dfb1b3a5044a398dee852f08c4124845d05e650fc14b940e85e708c4a1e4297823e117c6fd4231849208c414b82f31bfa37bc6e18ded0caa0ac422e8633000a51da32ac45d28b10bce14b823108ba18c431982f30786195478086ab0fe62fec2108cc28fe710a42118bec8d57117414b82f3078618b4319822528f2372a32ac5ab0b5a18b42d786330b3a388c6ed8e3b28da08a46d8811f0caa384c73f4655850209bc32a8e7e85e70a5c11886010bfe18cc17983f907ee0b1c1a486ab1b9638547038e2305621fca355c34908ba18cca07811f0d5611846eb8e0f1d561fce0f794768d5716ac2d685af0b3a376c71d8e551cfe3aac9eb42f3852e08c422e83250b5616b42d7859d1b6a388c6ed8e3b28da503c01a82b11b6203d408f8e7f05020bcc12042978462117430085ff068e0d4c1fb82971b6a3844750429788ba092411885ff0c020d1c1fb86ab0b5a16bc1cc82bd052d1aae31686331bfa37b4a0f8db48463092422e83250c6218b43198231068e0d4c1aa86ab1b8637b46fc8deb1c06089401981ef02821bb40d183c302c6116c3d883d5027e0c22355c231068e117430085ff0c6218cc160829708b60a6616583fa852f11743168633078608946e58e1d055e51d2118c24908ba08c414b82c11bdd0a5e22e82490462107414b8dc31bda50346ce829902e609bca154299854e0ad46fa429788ba09241608231864a18c431994190462372c6e18dd71b9e51a43f9845b1b360b2c16b83d50fb2374c6f191790d560a5a118d419046200d46cf8e1d1bee51b46d4829904de0b447284299864a09043ec918b22f20b2c14c8e5c9b3f367c0b98283050209ac7008d9d1d3237c26cfc41d02e60a043f9945b1c4a367a3f9d46d05a25112118c6310c6638546f78e3728d2116c16582d705a20f547198e431c5e08c43f9918728da3684a229422a8db18b431981c1023608a2a34c62d0c660e0c1e181730452046ca225419a83251a46f78e3705460b2c7195469855a0a9c6fb82cb1cb950666e18dd71b9e0a7c1658dd29d5f48d40b98ead9d56375c1558dce9d570ac41578e369d4f0a0c709c2ad02e50926709824928d2117406883729c2316ac2d685af0b3a36d46ed8e1103de3a9c15786dd1cfd3a9e318863316d62cec5bc8c6b16d10dce3168633281e08940e082fd06e5384e124946908ba3ab47459419281a37046f485f50b3a503c0988eab28da392c1a9835522ca384c757917f1d4e07bc2b8850b178551b6158817304de) (q (ReplayFast.packedGroup 6 0x3ba272ac5390a8a2f2a711c5bf1c45391e36d8e469ca70afc15d876c9ca3420c86690ef1d4e3e92722c313029938ee35f8bef0ede38ea0c7cf990ae23d0a0a6c18f0299390e2d092e09c07380c134406d832601b2720c2fd0aae49aa71fc23b046e0e5271ec59f23dd30662108c189c7721bc373406180c200fc04a4e398b7e481271bc5630c32215a719c9371272009a490c9231242009a374c6e909a938be37e86fb0612197e3c5865e839f06540e7472b8e5616243994e258d824baa711d23f0e6525361b1835b0de20c8a4a5c94b129a009a710c44d2721387636091469c371d041fc829b0191385e211841f173538560ce84530411384e314884d23be17a493a464b8aaa192c2cf85a30a5e182c1014e118c3232ba60cc41f08463062116c283045926e638d89b884cf09dc1334e0f8c2e4d5a54dca9b27c538262e28ecc8a1306142844e078b9a48e2702c5cd24f1027e2e6809e8dd716f43754e03846e5152700c4272861030e14380c29bff17349184dfd8b9a49ca6fdc19127bd37e605391fe9bef010c1254831878220c23a7c4490e9d21e631888789bcb06446f245ad8b9e16b26fac5d727b91de610b877886b30d648ba4df18e76108c93a4def8e82257a6f6c3c5032a501a6f5c5330a6212f49d44de5841e4752295c565232d147e29f84ad0a3d02be30780af0a55262627e8988907f152428c883f2681378e27e94089bbb407c22f84612039376e22188a89bb3173c30f91669ba702fc46a4dcf917a24e44998931017a470a6e1c44309012f6e2ae8c1a8c7f3b8c5ed863f20a60a0477d4dc1891a123c2ec84f49b7b4fac7c24db5885e1d763ae8db38b2e07da6d8c075130d0fae1f5860e9b5f1a9404b869f00f63b3a6d1c6310ace123c569c71b15a536863a0860e9b3f10bc96f4d9b891a053c0ac857f0ba623d2617cc2f0a7615144fe4c2f940a14fc4fd486d8c2a14ec27e93bb268120fe41f886c98371234247808f0bb213c25f0c491091e4cfa5edcee31e1a41bc137909c95a706542db47fd82f20d7a3d1c9e7092a27b2366ca0d1406125450c46ab877a4eca32ac70f265516be07085050a5d16b630f857e8af702e405d8bf2893715ec251445b8afa21dc42943d98bc217c43fe4373886210bc653431186220a841558e32862338dc1528e5c852f10d47f4423186260fda096c229025a2db41188ead06e60a5c6cf83d90622126c09194471b522f84345831504d2006c33543d9825a0dcc630862d18f618cc5ee8631087231f21b9c229025a2db41188ead07b238dc15283731cb90f66114812d16da08c475683d905420dcc71943d9825a0aac5b643739fd2111c780434d955235d42a38d6c852f18c4319845b1b6a0a5a188c231025a2db4114940f09350a5e71d82ab1cfd0a4e35d866a846345a42ce91650bea0a5c1a9857f06aa0d1c118812d16da08a431686330092010c149822507860c443168633044a0f0c1cd812d16da18042ff86310bea0f641a68bb508120dcc6a943d98c5a04b45b686010bfe17d45d984091aa20dce1fb875505960dca1a6c5bf0e1e16ac319859d221621ac42e87310d2a13d41a6843918c21a7c697434d97ba1a7c61243118c6218b431982f39b0235fc61584391a690a5e0968b6d045245a4024804d00861b34149ce1d055e372a118d169046204b45b6804d00861b341494231846a04b45b686010bfe16b42d7834706aa0fec37b823105e651446da87ef073108c62d685ff06aa0d1c37b860107f608d42d586310c66116c1c19461069a1b543638013046108a617e8229289208a415a812d16da503c149ce1b05520a5a114c293025a0c445b682290c5e0bcc15b8dfd07b20bf436f8aa51d3603fc6f243d9845204b41888b6d05e60adc6fe82b91d3e147436f8e9a852704b41888b6d045218cc17e82f307b20adc1598dfd1caa0a4c5ee80d714c10f66096831116da08a431782f318ee0acc1498e54862308a4a2142f38c0217fc73283f90caa0aa46ee42979c360a9414b429384da09e471d94831b6108a6096863105f618bc1148d7d0c6630bc14982fd1556503c1ec422985f60a4c20e812d0c5e18042ff863304520afc15e82b307f237d47388c1b085e39dc61486e50a3a39aa114c2fb083a04b430085ff0c660c443d18db518220fdc56986ab05fa18cc316822905e51aae096863317b605bc3558bdc97b716bc2ce81cd284a072a569c5ff0bea0d2c36e87548f470bec20e812d0b5a18b42d786330bea16741cb839907860d241a5917f044a2b4a188c2fb083a04b42d6862d0b5e17d42ce842f0f463c041cb83991aa20e6c5ed83c3068e0d241a58b1722fe060c6a7898500de0c423d1c431083a18bc30085ff0c5a36d46998d3707f20adc17e8a9101ae150c6ff86e51c090f66a1782b71c350bce710836b1c2d0a4e17d8292852f38548c08dca852718042ff841d05260fe409685ad0b5e2db46da8bdb05e60e5c1cc83470d960b8c15282a91b9e1b643d1829685e704b45b686010bfe107414983f9057a0bcc1ec8c1b8c5e18cc231cc1b1a9a035c17e8a9685e70a941548def2302370a118c6930cd504b6118812d1c5a1b74a1b412d88ba18b43198227025a048c09484630462366c08b82f31b423a5428e8da3230236ba6d1c62f02e6103c5af4da18462118c36394389b3f18042ff823b0472) (ReplayFast.packedGroup 6 0x4ba60c192e8a97317142e68b2e9b0f537ca5c8b2d1b0e526c6c4876f206e0f445dd944108063552a5cd4df29722cbc6428c411b161dbc6f794e199ae10046ab54df87760ef456f54d9973e10045b754b9a9b2100c430886710d6457c8dc94b9029e0f94a6ec40f15d952e631187090b0a45eca5c83d127c552e6a6d8b19030606c403794b8a9b70c341b054b983aa52e2a6ccbb71586526c5df876f0e7a494c72a9042a5ab03ac96a54d788222db2a6ac69f16b1534e1cd873081bf037c09c54d1895a14e426b40e181c2499a033c06704d1533e1e59036a99b341c62992d919e1532e2ab85aea9932c347078b2aa98f09a417052cf81a24b3aa62c04702f1530e42387d703e953062048b6ca97f18740ea87bb07c607c4a5ec0bf16d952ee35792dca97307d406882fd027152de1d68c60a96b0efc5ac54998df2160a9c7cb21271e35aaa40cc670f7a2c5a341c43f0d05507e1db9498a23f060c88f81f48e0f1c1c9474e239a5e4b146a44caf8c3216fc2b1818b0e2218ac34f8e2325b2507c4168897113212bc900884d22720dd493a8caf0e725202a59c3bb074e2d5296cc5c925b14a2688e92749c8b07a47224801884a062c1bf4701a512009a20dc70108361a8212dc3091002096aa58cb9f0d3e2d5aa57c0bf15cd522e0c1948aa5d307d40d880d125d152b63dc825e9157053c45554ab87a240da253c3c3094d367e0f08d9ea9530b9409c54a78152141aa52cd650fa115ce24a857325b9528e9d080c6a943127c78f93a12786014aa4fc8910d7a154c2fc85fb0a5a16c43b252dd8a724b72a4ecef928a5526e2e284290e1e060c74183d92927219ca4983f4a9331a7c39554958e22062c1ba880f22b61274a4a5497a88a225c450915f22b6525688694938bc618ea58ac5c516294a5e2c59296a9231b0ca2942678e220e9c212818b06f21cc4233826703f5523e8128ee105024032963c4ab258d52361d383b3077a2be2a45c711084a3592a44c3bb05da119aa43c4ad28d91e0e2188782a90b34441d18d38a873341c1db8c728ae750e42b95481828238baa3fc4950ae551f669783ab18e5519627e94648ae716fc30c8572a8f33e6c78780f71f9551de0c58cc6997b1c7465e546d81ae13f4a3652f39e3e0732225c71b08964bcaa3ac5c90c3212542b9872709a94ace38792b2a8e71dec2a98cb6a41b16fc906547186721ca2a37c63f02e551b60fd929b28c9453e8a7872ca8d714f4897546987661cb2a32c53d0a414c1e2a384fd260d51863ba934b889e4d2a405c5cf1015516e6b28e8ea8b3132c42a54578b9e4e8428c52c1a50a348a399c85d038e1ccc96084d4a8ab207423354538e3611543b65411877a17343878429282122463ba86bd0aa61eb444886488b1b18ac27e80d70a7a3a4c0fa858d10ae1f3aa28c71b08aa1daaa25ccfb22d63442a24c6f907360d7aa22c711074e1cb2a21c4fd1c6d35961de885d237246fc6ff910f0d56097c1ba83790dda0504a214c6f9aca310463754438612200414c539ba3922fba3fac4250e22060c3fa8343065e4d549d947f58e22060c88787f527353a068af884d1d0151063b79242a87f1c442e6881b103a480442e91b906ea443c19981aca87b45ac6c154398d6a213aa1bd4371aa210a46b25437884210bc6c15433867e4202a18c24d04d150be33186670e3e39624b0c5bf12c11b4629a86d10a5d1fd619687f4a85b2b8403c8a2ca8570144254542580ee3b82a10c0991dc1507e387873b085e33228bac35322e95066999843106e95046396889722be213494587caa4d7154493553e9a7d20d72a07c1490641503684182a5217d501e1dc939a8a3312942d645138a26177c28c4d2b9a5610bc2158d469a5735942188d2aa7d7443c97e92c4a7c71c2476653df8b42168c1ca53dd8e1e060c40453a98b42168c1c9539b8306195a9c1c18327054e5606b8520a7071c3c32b438d83064c7a1c5c38d071616da9b0c59d0c1d4cae17d8482a5eb16fc2e48d86a1c31be48704dc38eee370a974c06f02714b8629d93ca8fe310c43f8468385fe1ddc240465f86ea0de418486830cbd4b7e1e793449d1f1f447475067a1720aac833527986861cb2939c70f1d3149b62ab86c124d949962a3923f895a3a4a711c69f0c32125471152398e1e2022918c0ad05c1481629d912ea3ff0cfc84651ef8b8a185437f8f84a3cf348c03b8a8e87bb1c3c1ee4e1d8a9e38728cbc39b0e59461e3be895ea30b10bc93b517985f611fa712c54f1c49454639d85491e5d451e2e2863b10d621748dc9298a20712dc2d7501f81d60b8280ec71125e93e6624a90f69f0b151424a92650c713ba638793829d9f0fcc1be82da9d9b45fc2e891e69d5715249e54ea38e220e8c90c4ea18c2a4e6a74fc42f27293a7678f81c89d370ecc1de8afe9d33060c4b24c19884a10846964c0f981e30646114e958852331c2c591509d2713f406b81f525361482745c1830e1e3a2c741d15f109a3a0a3f8c185035a440c3dc85f1109a1fc2748c5e125d13a3630c88a49d170ef42e688970f721cb41a186aa998f1c3c214846706fe206c2f88cc69d0710a4740d2750be21f2a1b3c42306ce37c273fd15f109a07e42f892749cef111c89b4e718b9a0ef43984e6b8ee24612732c7110e1e34e272cc48f0ace16da72ace550a762ee272bc5d302da)))) (q (q (ReplayFast.packedGroup 6 0x1f44689885d237e16041bc92f50e6209dc6424295852a1034689419f814620d40cf8b0f1125311e447924a91272eec5df8b5b221610a44498c6e833f16047178c471a2a10340cf8c5505ce326a68ac429081a3452717c5c5177e2d6c2148c6f1ab3206c40f8d47909a456c9444c6fa24e0b9c5b74c4787660eec62a4c198c7618545db4b0b8b42473241ac99f04591ece099813b01a214dc290422da22a028c11687b3106a100c58585c518de18546238581183131be31d82f510ce4cf45cd4b0b8bb2023c0e784031616185460cc3ff17052c2e17a83ff171520d641a8b0b10c2023c433915f222634b42148e7f01a21c82585cba908722e3241ac08f161610345d48b57106a18545d048358852171431d886710e639fc3ea855d01a252a489347b381461ecc41a8c1907fe17146378617197318545c14c6f8c76219c8af92c508062dea60cc5811832311e2018b9326722f0a60cc42103c2171430a863b112a219c8af87a5030248441cd8c18906b028c2ec808f032a073c908839b0fd51ece05187b3188e2e8441a8d24988f028c3d985c50c2a18ec433915f188e0e6c1d39211171a06040ea845f03ed311e2e286150c7621cc3ea8dad1833119c1728b518aba47c241ad1131dde21823d9c5c50bb2023c0ca81c9029e2c2c20688350f662e9241ac5d90e36065439e86310aca14ac41a84ab17422e8c30a863b10ce312c62392c89617023c2ec81cf16fa103c64b48f9885230623fac81f0bc64be2116c22d0fea100c1ff8b808feb33f42068b9e8fd74ae43b794ce845b028c116858108aa23e42018bbf17ce2eea22acb9f081e32e2116c22d07760e9c1cd873d18c6065422a422d85fa1afc5f78e3b0a6e5384386876f208e409419285c5093221ac42e873127a24034155822c86ff18843bd91c68147028c1bf862122965374561437f814618848a5837f0fd62c3c3fa48f78e12202a3facbbf18822d6a3f5c44f0f1744142d08e6a86ff0ef42e68183014618848a5837f0f161fac0ea8403227635640a7815b2822355437c880a8fd72e7c8b58bbe8f17028c1de8771250a52aa1bfc421084a10a49608d58860b07540ac913a82bf057c8ec41eb8e064b42051c0a303d62c3c5c4840b16ed07ae05181eb1596103c57a41eb91ee028c58583d5030617341de8b5118de0c140f58d4717323a0c0ea87b9227625140a781671a8507ae0c184472222074c0f5837e860b1fd47178e8f03aa2f4a0f5c183064a0f541b2830d088e44440f583f32052074c3e8913b23720c140d8878b00de1fac39082cf058e40e480793c184ea508a637c42917a6103c6764b51933e2c2a598c40f13392c2e0518b0b163a100c5654b0b961631bc0c1916b08062f4a585c3bd15f34ae45a840a396622c2c051899f27822be4223948a95f32be4818840d15794f062148acd081a2c2257cd3c115f1522e1e9902f07660eec56b4b319616028c47b8b3110ce457c4cf94b922be522c0f5949ca973444c21c8acca93b2af42078ae683d70bf42ae830d088e44441f981d303d207ac11c81f901a21c8409b808501164f94013548b88522b342078af69617028c5855031876617142129497065e5252585cb3110ce21345859031080637c45665031957e103c5744b0b96162cc62e288610c7618545624b0b90ce457c5858403258a4ae455e4b0b90ce457c55f911325722c2a22ac71b08aa514c1cb82bf1bb9028e47b8b312062526c0518ea110c22f1a051c5c5077a526c0c1886b23720f9405193e3132a484c68e53e3971605745e840a38b8a0ef4051503ba076118481240a390d646e41f2814f0c4617442bf849f030606c4037855d05fa04e409d80a3019946f611d823907e52cc647b8b31237a17141de949b27c652742ae82fd29155276430910b17a1522e2e283bd29360c941ea886710d6457c8dc948b25d2074c0ea924b17354f8e0c18167029e0f9444e91b9178e21ac75051bd877a1dbca2094aa96632cc48de83ff0802100c5b351bd9662526c1de8183237a34144ca8ba8a37b2cc4818c3bd1d371dbc1e990369c5f44343fa87d09b0f1c0ca4e47f5877a1fd4a454d578c4646f2679c62327c52cc6a4d855d166233cc200840316f133cea4d83bd0b8a2ea40ea886110ce21ac8af91b9165d2cc60c1876f0e7a494c8218b3108061e948af895f10ce3a848858bc2966353945d1853b17412cbe17e92e8961f103c00248f7a972355c47b8b2f177a0ef40c181d5128a056c3dc913b1d0610747838d8a91f3100c5de48f7a21621ac8dc88f71d3633cc56183e502ba2e0247bd10b10ce457c3098d872062537c1ea8d8711f223dc192910b10d62174433884d22be2b0c0ea9113161e0c34a208b310e1e10a493a87610e5a1cc40fb87390cf6061c7178447205140c658c92c505ea2c3c95c8b309b0f442c43591b910ce457c0c183bd293625143d28b9f133e2efa6abcd871d3640c45978d1307fe1fd47458d571a7a51046c55031a9ce33ce74d88610806219c8af9113206233cc2068afe99e72184433915f2226060ca4d89951a2a510467954e79d362e04a6c8ac30fea3a2c5c89441177d361e6c38d89977a103c66b4d879b0e2cb4a4d8d89177653966d6897c9b0f52e46c385370932219c8af94e329b2444c20190319632348ca4d897d1ab2107481854e38db637ba6c3d4b91b0d) (q (ReplayFast.packedGroup 6 0x35b46b789e113be17144108e0f1a9234bc0e780890106311a0e7c5c51c1e34bc1e188211a920c340ca8b0b039d388e7508e228e03223c3804ea1882e023c2c0855d17de17642d892e502de4fea711c4170b02028c6b68d6b2216219c8af899f2572388a74dc0a3082e48b45d54e83a8e21cc2722c4470fc938be4048c788aef056c2bb4e25877e31e26acc1831ab1362e2048d508f6702dc3d94d598772493a594cd4f085634d253ac011004605da20bc37f082d1c861d6869d1d1d105e0518721164629d4051841716522cac4108b170b8a1c3ca64861d0c7621ac42e886922722b746ac8b271b6e2bf41868d8b1642384434f8f85029e51243984d8b8146171420b861d0c7621a489c8db715fa2cac4108b172992111c8888b6d0c1602fc7128b2590da2c926accadd16522cac4108b170e1e171430e863b10d621746ac8b210a8a1a7c39888151bde538c36a90409ab3188c5948b2b0e1e171430e863b10d6217443483e30ba235641e9881515fa1cb437c832f275e409a6acc1671a7b053c597d4bd283529d6051872114ea2c5c3b794411ab129d60518721082e2ca42e28b230c3a18ec433915f14e92be620e880294eb4b1495c8b0c921b02a406648038e7a1d9e3b788368e43060c20b80a30ece1c84261890d0c3a200c57c87bd14ea3a0a57ccc7b2472360a53ac7bd082e15f443591b910ce457c2e6818303aa028c69e899505fa314ca7192e89007060c401943d1aa1200ea4087bd104231f2390c0a3082e1d9c57c85cd165e362c3908c7b1aea35fc1df815b1c5d1c8620e85cd082e028c2be8e4510d244e4390839b14ea200c1df8c7518f2051c0ad90e08e4307540c1857d10ce457c0fa80d110d646e40d8806f0e412cbe05184170ece2be42e68d3d165e35d46b68e2f029e05640b38d0e9c5f52fc1f24d3d873629d440183bf061a1c244b6923a965f15f443591b910ba219c8af86230b9a060c0ea80a3132a22740a78b2f0ba2059c8bf8d1118e31be49984b2f9a0e538c5974af98b9a060c57c8e2f18e2512c74d814f02b6059c69e4e9b8306075444e943722753a0e63c815b25b539169c78e3f877e31ca717c183077226542038d508ecf1cf420b80a30ece362c20e876f239e35626c5c18303aa1f2c4be87d118f635fc8dc83bf12891d9e20b80a30ede35643b3832507723a6a6acc3d114ea40da3b3c76f0e7a1c6c3b38765083a25f44fa89f11a1e250c9478ef89aaf1be46ab4d47a2fe16142e8917a9a7b36048b58d4e98e335bc8b58d4898cb184c0ae86ff228d25969a08d72928334bc4a08d3492231dbc39e9252921b35dc6b38c7527ba2c8a20bc4171222028c5c78bb506fe10e45d94417882e028c40a83d312222b045ac8bb503061c3c4048bab0aba40cc6328bac902b200c56e83b715f9200e1dc83bf18a5105e19283651222028c5608b59121a2ed40c1870f12ca20245ce841717560c3440a8803175a1574051837f17661c3c0c189650c2a319458a9397205531962e6818301460dfc5d98ea10a7621ac5d791b9036201bc17e926a95f3060c1df8c7d22d6319a488c0a32572244253ac85f296e2b72488c3d10ede40dc486d4b5158120d629d9042900f4034135901082fb01340be47f5892a282a3c8c2d10265126e027849a8d9f1194812469b8df2459c899917e8d2f225c6a388a089bf1084a1340a3961e028a185c4a50afd028e26f837f0616028c5b18b550872267c5b240a389be028c1bf8b6281470c2c05184df0d2e4fd4433915f16ae4b145aa46978146137c632430b81462be426f87f506fe1b3c53a8b6306160ecc63293f510ce21a4435884d2272071c93a85f10bc24fcc5a9858116c251d45ae430b94ea1fd41bf8b63106a1c3c1ea83650b923454632869b0d2e119c9fa82e510ce457c4268e7f0ec249d406886af0be21ce439b81f7030e24444868791088e201c81782e106160df481446cf89be028c367837f16c631949fa8867109a2d946f88b5698cb15145ae46cf95f206541bf84df01461cf43b7871b24a61d9435786cf208a31941cd83b30e4e38fc8248c711a7a316462b8c5d095a4fd44338c4b259134f638289131df131c63b784c309a61334770903f011212344a184a298cb40dc1e18b5707fe2d4a367c76f0d9e410c5b1853f16bd1fd620e8421084a10a43fa8a751e0e319253ad44116c91fd67838c708dc3219c435915f10ba29d40fb44df961e137c051837f07761a7c3708bd31d2a0b9c5bb46e18dc20eec34f85c91a2a1fd41738b788dc30dfc2148bd308521a7c23082fd2046409437090210a8a2f1a3fad13d0fea119a68ac70f19921cc42f092fa99931c3c6644d13884210a45d444df81461a7c261873d0ede411426f86a495f30dfc5878af898870ef40c185c90c561c3c741842907ea225c3dc87cb0bd21cc412f94590fa12be662180a315f2344c55b869f159a3a541738ab89a272be40518d1316c6526c5b24d1398822f4c2e4818300f606c48dc886b18823a845e34af9961e310c57c4c6f87660eec1de8ad698870eec1de8ab681470dfc051419f888e3772051c0a3245a067a5dec16b1c89224e2128429173520d62e28d58852b062c21281fa845b17640b894a0833f08b4051819f177a20d469e82951b1610a42068d13078632141dd8c42906b07540c58711084a0e9c8898801081a) (ReplayFast.packedGroup 6 0x5254376818b1136119c388862b03ba18ec88584990bc6177488687d110ba46fc42a873106f21324336867d04ee106a0eec3a7084a119c388818b10ce21ac8af920110ba4b1488681fb04ce0de439881dd00b60b9c33f825a92cb0bac1768172928321748cb847a913310e4512484f84c60b82409c8130fcd212606b92c30b2a149241bc44f106d20b61dc83e48fd74d141cd83e48e67150c30a863910ce457c6258714887f1c6c21f876a8e2b13f4375c0d725951b862ab933e8d371c2c3aa44b7896e4b522d7c18307723a3226acf23211609bc85443038c2e44c4a0d41cf8e7a514a070c26100d9028e18181cf09aa028c1bf80e11a1e2ecc6bf86ff1b6e44e444c941f18f514162038d5289b712ec2db44d5882e028c18184d506fe535c5d941cf86fe073a26ac58106fe343a181c0a309b6135428283031a623a8c6b943038a0a135426d8635039e03842e280a30a8a18548f786391a6a21ac42e83030fd6383c5d843038b8a18e443392010606267c6a7450589aa18d40e784c301c217140518d090a8a185431c886b10ba533226ac4db0c6a073c0708417014613542828d73175a05fe0bf910a8a0b028c20b863501c2073c26d84d50b8a151430a91ef0c7221ac42e85051b021c3c26e8c788a0b47bc1b2850489bb1a7c1db873089ab17146848d0d0a8a185496d84950c72053c435885d038e314c34f84d51c46137226dc635039e03842e284170146188c26d869b175a185c2d7863a8d37136c20b86230c6a073c07085c50146151430a86390b5f21ac42e85d309861714a66869b283e407463044db882e18d40e780e10b8a028c2d784db1aee342463a8bad0e1e1a7c1db861714e1136e30a85c50146105c31a81cf0c4606542e980e10b5e1b8426d870f0a8a18e443483e327b21bac1cd83b7039634f45ac46eb8c46130c3758b1489b7171430a85450c7221ac42e8c7d0d3e3a0c2c984da8dc3171430a85450c7221ac42e8623082e028c68889a91356314c387869f0e62136c1cd84ab095a2034a658d0a8b5f188c2e981950aca1714318871b1b4616dc25585af09b627946848c75175a0edc0ea86170c762be437044db8b8a151430a863909b621aa2d7c73d0ba6188c261869f12da1dbc8aa930e89b7071c2e9873325de136a0e7c4170146073c9168d6c839f073c07087150b5d1fae7328d81290a38e238ad22d082d16be2e280a31ade16bc3f58d2f1c1e2eaa2d7c70f0146359c68385c5082e0224a1c85af0e1e359c30a85c50c46174c38a47eb8146359c3f58d6b0146341c37f86150b8a105c416839b03a2053c92f482d8dfe1c3c30a8b150a7639046b447eb882e065438780a31ace18542e286230ba64f64a1c87158c7621ac42e872d0dd71be42529166839f038420b80a3039e023ca1c87ea839f03840e745af9ad6332c0b08baa839f105c0e78365079621245f741cf8ede028c95c81ce8a0b4ae469a41cf99e231841e583b7206d066638a8ef881c3105c05183250b02073c416894113de27cc6ba8d7f1b06213c63d80e11a6e10c41d58cae81c3028c20b8c7b0d3e01bc2c08d7f13e227d40cc814f02d61bac90585370a7235ec28280e08333105c1e18195014616046bf8619092a360c3878c7b0d3e483437c806f0b92072c721859f03321374417884d23da25920ccc3c3032a27c44fa85370a7235ec2d7920b061e06641c983950c160b4429749659b0650dc93b8d50909f028c4a084170b0235fc2b181cf109e3a6c69b484f814620b44a08d830e1e073c6ba84170b0235fc24a85c909860f0c0e8814f02de3844251884f2272453444c896518f6172434f873109aa1374256828b1af6155c87a90f70dc6433a4b2c53912c9250641681cf0b92105c05189410112020c58589e713ca35dc5d688211c1e352c6238d309617105c2c084c312820224251808300de172405185450c2a18e443581c71616075475084951b02383c5974ea18b921374a68903d0d3e155c63b4b2f8b9218e443581c713da36044f58d3518f21c3c74f869f1a9e136c447923327e52c2e2e486150a8a18e443581c700de16045d8849529aa13724a0c5c9082e160405189411aee2c2c6988e0f17592c2e0ca83c303a2212458588212602352a4a0c5c90146151430a863910d621744a092d918fa383c5ac49418b9218542a2863910d6217443483e3082e1604051894125b6053c0e8839b07863994398869f18c1250669a83c303a2053c5978b0a90931684966482d8146105c0e7894110921c440c585811afe158c2e4862b18f61a7c1d5882d095a24446bd4e9b98f61c440c585c9014618ac34f83ab105a12b44b2ce411af521266ba85811afe12542e48d370e360f0c42481d100de24444b28d7b1086071ca6848499a6e1c6c6ba85811afe17240a78e111092312c4b2c73d0ede24443b294bb1af525060e785c912ca075430b863b10ce457c4a08dad225525064b28617039e172431d886b038e217426184170b02028c95c8d351a624b6c24a8545029e318434f84dd1282388e037859329a607424b2c1cf0b92105c0518965175a15149e5886b10ba4b645ac49659c46160458581d100de390c39e85c90ede24443b286af175e14fc256896529aa136a4b2c53f105e071c625886b25ba2592711c3c3171d2c2e0a78bad25b62ec20e7c417245a388c74d84170146))) (q (ReplayFast.packedGroup 6 0x22cc8ad857d17f2173c34e4e6b967631345fd8713159e061422e805f0c46257c3aa8be90df205641d08656989b117402f87730e7a4d344af8bed080e2fa2559cbe9156610345b64ab395662fa42e3839b0afa26544358597030a21745f5840723ca2fb45fd86550e5a2fdc37c862315a71df48d94ab397d20ee43be90370efa11740ac86170346017c31191470df2101c9bb4ab1880e2fb20d5c0f7035520060ea8800954f10747354a93847608e41fe4a8980ca50a253ccf4f01ee3b52533c63115a5295ea53860e948f003c1914a2d9fbe0d0ca194341868241d246dc32f210105260a48c4d08660c820dac1c3036a16da46ccc4b109a45242c9875a90fb291c43e8a89082229e243eca9d25922a9c21a92c9154e4b9c8bc88db11b2299c558887d1e462aca43ed2f5145a4b245538a671562085c52b8183148e2a74973870f10fa2a4c21883ad261a1f4442e91bf06ea0c048d491a294cf2a749648aa725ce4b7454e92f525ee2acc3878a2d0b9a4b9c52383810afa1be4433886b240221748dc8dff14ce0ddc18091a923654bde96488a9154d4bd654e92c9154e4b9c977c3c726894b9e964877d154d21f69648aa7153a10cc46d88d907820c34973819510f94ba61598478a5cf2a749648aa708660f040a38a9d25922a9c21983c1226e098c46d88d928b94b761c88a92a4b71e0492d528b888245e28e4c41d24e92a7653c8a9d0812291a862d1c90d96455a791d1c91cd5210e1dd90c48c5718ac421884710aa1f5c79152618df2449a44dc2c105ae1b9a44ac5c524c237c22c4c81b11362254426858925154b460c283ad03591f1e3e38db510cd4b368e49156a5974cec3b652c9948e103c53c52c3a2b62182960cf1f0615146630f8f1f0a314af60ce91d0a1eb14ec9e590f510cd474610291d10415390e21a829c965b100ca604aaf8b0a45fc2e892ac8cbb1974721807b00ea2aba32ed42d165919462eb865080d3033c13480690b6d091e32e8246a0ef005400680949fe341dc19f834106563fc283bd2bd065a0d0c83b52bd9fba0cbc7f2529d802a003404846f38dde1bcc1b0529b8ce2091a94cc26d048d43860ce90e1251b18341054ec5874a3b12944c21b090d36ee2e58dbaa4d703d403b9420a4bf1e043d6521d8882487238ac1e3040519663bd87ac8c9719642f245559896457c0ea87148327155432540e3832608340718202a4a7072c97b81d0a49f1c4ca0c41638282058a7f9c26f0502427a7f3cff31fce0cb483c4ff3867e0cac7f9458b8c26185430b8bc285df0c0c2c582eea497249c491842b1215265e2e2899685df0754177941aa473185ca0d83e310d218f2919c1d50b8a185c9ed523182e24512916c5c524c548462a480bd241b440c8fbd3e1021d47c622881e7253a43942da938aa3df111445451cf888212028e6d0d90e4e43728e3c0bd1cf93a762e981711d3920960c8932e83fb07840c5842b03f908fe39e876f047d090e33b87db104a090c12340af815e4cea8dbc0790a8e04f286fd231053942068409077066a437a840c327065642028d5d413232f21dc6f8452398962134291516b8b9a0ef43965155887a45361e0847c818300cc0f780c0a2970d54125513da0d241fc13b904ea263093498451278e7a18843b88754a20b1c4c1bc46eb9896457c37551038c2a152431e50f58c4e185497350e18e361db2291c5250a46164c946464b81d2192c10a85f90bfa14bc7fbc5b304053c8e2f581fc9ddf219c4268df110d61c3c0c284271ac921262a1884910ce3c8c777424382ba090a7efcff706823f7a2b9c6af0ae541260ad913aa08f060c9ba50418c2e221281cc6170c7540ce0f0842103f139fe2148e7e8f8f078439d87c70931357e6af842f084235f26afcd4d0852357a424cc4b22be2122818c2ed268d3bbe31e84990bbe3bba6a8c429181f150c2c3c1fb10ce161a47cc8f9181d192e10a864a83d3110c6a8414d83d20532815c71725a138462e292f48bcb16f47084061822a018202cc5e500b11a761d6869ca053173494c50278a824eda3cdc5c10f3540862e091aa8d5b14e435647ffa37a1ffa807d2bd0ed531a603a8c689b6b0784426915f0e7636d269ec18b1a793a862a18ea1282d3f2621284291a89161e06b85431d1a12642f185df0b0e07e494d93949ddf162c7774f238bc618f2777c0d72986148a741d2871d053a8e21491b69d43150c0fd4e9b8a964fd2746c5430c7a07ec4334db3a2be21343af87610be236ca44dc4291036207c44d884d22b644742c84e8390ce18f2732ceef0c79390e533807719053906720847308ea41ca720d08308ee41a2711cf3902063f226c1c56b0ad20c7a665c2fd19950ea603a83a89aa31ddc9a843d98b8e060c218871326ae0f642f183f49a7b1c4c1fa4ccba28a04d21d4c3a9036107ee625915f01ae07ec0fc859523ed32be0c181fa8d2f171434b4c4785564232597c3d9030617143878e81292515462a8910296171d0457cc6db0ea920b62e2882c83bb40c40ee4a7185ce449a4f9c39b072527c6351866a93df0344a0449e58ace4d4a4a1c2a921711d96175810e8d6f2a842a18d6880331cf43b787650d7a1adc31885650ba6250c2db8019098117762a5853f154913262b4870a829b0c5c0a6441b84c239da133c581154d096e37f901c83bb1714a4b83a7084a) (q (ReplayFast.packedGroup 6 0x4c747fe92a906ce18dc2948e9516da188488c817316da1dfc3ab8099233a3b84a13805f035225849b7872ea5530d9c2948e95267a4aa400281f30e1e1dfc8f194290b9e29ac2bd887ca55314a431b8e951ffa2db43bf821724d629ca7fec36713e71174002480b829e056c4058cbe86cf1dec2948e950c6e27cc99e8a371ffa2db41de92a90e9e2dac4b28366a55314a474a863713e64cf451b8ffd16de01dc1e994269ffb2dbc3bf821724d527ce59d8529030618dc5b7870f27c125861108fdf255115ee0ac861b0af514a674a8ab9000a3a5455c86210efe10ec88c8a210a522b3c0d4819d19ce50a48f19389279e2b940bd85a115e6058437f8ffd0e1e186c4b0910113e514a60f9877f1d2a2ae431080f5287218dc2a98aef15e214a497b54398c9e32dc954464b80ee192aa1bc26d21953a566fa80051d2950ce2508faea51f1c14947542d87fe2daa74acdf516da50b4a19896502e62db41dd8e950c6e1a7c5b75433a86632a459d54339bea0012a16cdf5285a519c6fa933d2863001459d542d9bea4d1c6fa9466a85306a48aa5427834605cc04c83bf1e31508e38893e0a84346c41ba51c5830a1c446ff91c51bf9507e3888374a8331dd4a4f54178e2e0c641c953fb88524eda9f9c3c528054bb61e292ec8ff31e943fc4801874e20029f0c80902e51c860c18720a7bb064410691aca7b7062c9999104a7a306142e3849910ce21ac90091b906ea0cb476253b7a91205ca97bc53d25ed4e7e41c8514a72f175c2624a738c6e33445b7837f0ef6463c539539581e23882526c3c114994e3e2d1932ea717534403787b2a04f409c42a85eb263d4dde2f588548c970ec432552a98442117402f4bf5895a2fd2952c0d70a8212b40c192a91b75460e0c1879aa2434f0c1254bf18b9601dc95248918c6e2fc23c5c62111222dcc31b8b6f146e2ae403b8d99157228dc22e822116761e2c06b841d224144c68c191308dd316f424a8539095a1ba299fd4830279473e17d91ce802f010400b520984324822975c3ad243545068a08944a54f428c1419098a2c31254356513b83c244ea325c15d0c9541260ea85c120913b8e2e383a9830a0ea26dfc2fb254d351e010802503da2792523c7090c46059c2c28d47094a291c1b0454f8a9e4baa451c6610d491e5e2a48aea8353117402f821703511cbe2e683c102e60e6c9e7821f0e5e326c535807b28e636fc64f472fa79e087c65b870f03aa060c2e68173073605649d987bb0f2e0f8c451872f14de01d46df8e1f22c11cbe1e293cf043e026423985cf0aca188431683c102e60e6c8d9917d0df21cbc7719473070a0e1c99f536f830617340d887b922be4ac49acc4071949339e10b87e88ca3086c3284cd994fa3364670948719cd13568f884d4a6a70f943dd83e31c3e33829a8c1d5227548f69e7923d196d4cee311873d273d36ae99d853f1b554cee66b853b19a145862a98cda910716dc1c394308fdb19fc3f6482b8cf620aa3f6c6a10fda458243fc5d322cd20ae415829880c7018c0db8090848721fc44182430f420202556c50b020a2ab23c7c78f178528ae51580bd017e2872515ca2b01722b123c7c0bd10f900ee2b8803b0667050437683330f1d3596388933b1ac94d1e10d80a2a67f0984898533d842a385299dc185287d4ce6076888a9b672f1c2078ce0915f061434e47a5885236ca2a6c5d50a9a49fc9754591915e1f3c39d85910f4912061e2821d090138560738e14a65308ac113819124f54c8621283a526b140d603b8541021939e6865903520451ece25684fd0f6644ba292c4ad0a8214922efc5c50e1e17b42ef8f2e9c9f39ec73c83691c9d4a3e39f928ea61f4ca49e65309822e0b7a980c61701724bee175911e882f089420b52f9817e21b21fac18303aa10a41fa527d87de49f22bbc61b0aed403e9b7900ea5ef02ec2aa87a926414bd610b91d50b46478a973c03f01264b7600a80c6a593186c0ad81f0a55f1dfc327521780de174427851e98a8249c28f1c21723ad472630e80bb28d5468e311860ea2f30644226927aa07b130c24a85471eb24b8c81e514985d2485a88fd1f70c7941d60c183bd198d3ef60738e209e4746e4a2a4e6b83aa1f2c95783e489ab079c3a2845107f108f611e828909a936fe0ea80d7223d2fd6214818328d92ace3878760898f0eec34f870f132d11f622c80f10eda182430685350b66082a0a1c1430c7506be387862916762b3c0d485cd17ee158c30d815b0af62fa423e8beb030a0eb4909896117f21be4310877f236a055c5f68bf110a622bc4589139237221546df84c7035d15ee37f83b912c111f61e0857b17f21dfc8f441a9959e2cec0d48bf9156615f46268867109a1df423e457b878215ec5f68a4d861a10cc89b92e907e515ee5678b3b15660f042be8867109a1cec93a841d104d11f66f7895f17da1cd439e8bfb1e462fac1e091c908f906a65678b3b0efe3f7c9e78be9043e056452683b9196e14dc31b947317e22fd45f9857b00ee13f430e81a91f7a1eea626cb3b189a2fec22e805f1cd62fac56785cd07823f7c5fc82230c2e18ec433884d0efa41d20a5cf1b02960a7283ac7090c461d5439a91e324e93f7e38486230efe23dc6ec81751fbd39ae59d8acf08ba017c6268bfb0efa39ac3a08f2317d93f7e42284a49e47061431188531162) (ReplayFast.packedGroup 6 0x27a698291c88f47123465b87a31f55275e03b807512dd270e2dd8f84871b07841c649b18a7e234a4d1c40713450d06840834106724202215c42b085a25724c8c20f239d25ce0f081db12151f3e2208dfa8b1b13f40f086270c3238dc2c687cf2562237a4abc4fd03c2189c48088b9120a38dc3e78d9e8b1b060c2c6493580ee3b2a47fc4fd1265235e0f092368ec71d0431981e713c915ee49a89910ec626c42bd86210c46284449a817f141d15ee3b189b113ae4d34509870f091a15ec47f8df51422171449a817f2072283c43585d310ba459c37c872d076e25ca2bdc9d7269a284c3b181a3113a28444d8870f091a004c012893502ee056430b857b228e467c507489d8e8212340098667004a1dfc3aa81770b5a1c2a3b1c9d70e82235c47f876313860eb444e8a0f13d227f437c8a05142218b44f2893503ce472c4ab4a0593d227f437c889d141e235c47f87632692270a4f4c89d141e235c47f8763138606141d6862113d127f644e8a0f11ae23fc3b189c3030a0eb44eb91b30efe27a650892131269227646b88ff0ec6270c0c283ad091a188c3848585126a37640a7889d14211d8e4eb848d0ec620c48f989d7126a0f0421988d711fe1734507814702b60e4437c877f270e284246bc9d7269a284c6f28df5078e255c5088439138610cc186913707e64ba410c8a0511ad275e4eb8ddb1425275e5368a111bea23fc2e68aa713860eb4310877f004a275c0098663003610b449a89e926a2255c10b93cf02ae05e44fe8daf12e529b655389c313ae29b450988850c2e24d2536ca6d13622a9c4e189d723de22a439e877312ae10744af81e1246e283a553ca6d26be26c254dc21722a929b653689d694e7084c70a42078426081a536c40712692886319819d1cb128165028a110a9218543be8ddb142618f417a886713ae4a1c21a89c305f60f1423d49f38a6e306c61749e9891a053c0ad85ad141d26464f4840f132126360ea92bf2615258630285ff0b6d17d62fa85f71fc122d68128277202122468fb863890ef188c8b3482f83062fc2405c1290195200631086488fa703e4759429f9f1e3d9c14f8f808f13076c2e584950176056c44446b58e7649d443b93cc8b3314e425685630c3212543c491df0b3220ec41786b527151e6e61f923a83cb11041b28069842618cc0738fbd26b64cbc17c879b0c0e07942d185b500d21a343e1c29d05bd1e6e10980e71f7a4d6c17c82d90f17079414e472f84fe427a103c1e70e8210dc10383f9056e4a8232bc6571c2a2da232bc52916ee2de432b8fbd16d5195e5b886150b8a1c4439d842d1e5e14ec2a28b73096e2dba294c295199e06a21b3c2151f7906a61b38295035214a432b844d0f85195e993852914e6195c3bc8df523c616e4397818528451cbe5748af7085a1cec96b8cc88caf2db46668b6d165a1dec2b783a715d20614388872f197e1e2c37c87090cae056464b478b8e5e32fc2e781850c4232dc29b880b22ce1aac24987bb257632ea397c62124364ad437c87b9109a449c3aa8cc30e6a2012390c6f9236914a610b800483531dec14a836703e618842b7852916da1de40d491e30e2229cc9e785a30b72475432c8ab916ea2dcc5bc8b6b030a158c31384ad2606214a294c529146d1b3e0c288908d3b109c0c28dbb1c261ee2294c56f15721c441d385cd030a18dc3c58b6f16f201dc3978427013e1ee44f98e130d2a0b949b2436786ce2a6c14a81f306ce18843bf8df50352055c5738a730a3649ac536451ba71e478a14ac3670d9e1e6c14a8df5043e258428d8a6d15ce2da464a81d502b217341dc83e50f760f8c70f8cac8a3737d422e805f0b9e087c4b086210a36288453591e10e4229bc9a68a7c8a3737d4310821f0efe50e44b0852903aa062c29b86370aa6146c64d8c9d247e327a28dcdf50c42087c3bf94390a6e062c4b085290c6e117402f85cf0aa6146c0ea8af115de48fc576452995722d9c1d086370aa62dbc9528b728a3707540c581590d3a1f443e4931f1c3e336a14ac79b0d9e0d9c29480f504422a6c3bd85d70c4219245b689650c6e154c14a8b6d10022dca14ac4250a6e07ec41c829516de334430e9220852b035c14a87d7116a1f4c35a851b084a062c07a84ad260e14844c6898f0bda20149cd8cd8953700145b445298d9e14a40028ab9043628da294c1a306ce1e6c5b686210a522da431b877b249248f40ea8cab0b4216e4658815b077a310c9a88aa7196914a65b681a30f361dec91e852915362de49908cea95371c44212818b1535207640e83a71ac92a6e7458c6b28b527ce2338eeb1b75224603b85cb074a3c8c0d841a99bea06a23cdc79b159e37d4a18479b8f361b3c0d181a923251e6e44886cf06ce2fac10d821f0f3514a63bd86210a5249223cdcacf16da1dec1d28185167648f45fb879b17e51b3e1bf939706ce1b3a397cab9244e28da367c6cf23ae16e43bf8a730c42497c0658f5d1c521cbc6ed8a7d22122de2397c0cb1eba389c71581af250e3a3c3898c6b0316225c54d8855236612b437c910f15e11b3e3108b6d0ef6193c36f86cf295514a62d08bee86cf0d9c9428b7913e64a145b68df508762bdc2e6852917f60754397805f043e3f7c53e8ca5077205649a9472f9bea2bdc3bf93cf19d635648a68ca48a531dfc10b8ce722aa4d6466143678a52)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x221445f88cb087a101c62488c883fb0f0423d41af83d2185c2e2809b142615ec2a1863910ce457c0d781fd071a24148f791e5187e238a1c6c6170b8a150c31c886b2372219c8af8409071a2684286c013004a008400d91ef23ca256495a894a83fb185c2e285430c72219c8af83d503fa10241c6862307b6167428691ef13411436577895c83fb0f5448286310c4647bc57741af83d2026c20488e903d2185c2bd8543080e10242c6809b05ea4104509877d03fa10ac4bd877d08ba017c0d7915512fd10ae2e883da83fb004c00d809303f90f6e311848d002600945f8857e83fb275c2b08f2883d3143404d88e1142615ec0f488bd0a8644a4433915f071a242c22083db117a23842a1912910ce457c1c6890b0a3e213462583d50e1e1d6c35781fd01a2244c1df8db10b2a23fc29041fd85f600843e141e980260094010801b03d21c44387892123ca24f20f4c8e103d224c448983bf03fa242c17a8ddb127907f62ae85c5091a004c012848f0042006c28f8a73265e07f449085a3127a10b42778695199107f6109855d091a123c3bb91a109de1a544cb853b126507a60fe893d27f2219c8af877707aa07a4941860d26b625cc485924b0f9507f629f85c500260094010801b0e760bd4797890b085a29cc490409b942615ec04d8bdb0b32171421589310a7e07f449e870f0a1a3a7c412890a8a1b185449941fd97b624c42e282ff00260094010801b0d06248438891ef00260094010801b12420f54331890b249607f406886bf0886531a0fec18b095a189c0fe862b0fa24f24a04442b8b32026c509857b0f321bac21587110e1e14344e4442b8c2e17145ed850d0856257450189c9258a14fc969442b8c2e171400980250042006c39d882112a6252c29f842b1e5d1e6634191ef0f311a0e10c83c50d051e665ed879913461fec20389488ff7185c2e292c523c2457c4d6886727ed1e6617f8219078e370a2ccca13013616342bd8799104a256c4e3818b0e222f6c50085c905fe08643138a0b0b32285c8f0858113691e66509809b0a1b10ec9f9409b8b1a143404d8a0a8a1b026c50983d50af6143437587fb10a21e648f2924a90a31fec20e88a90c2e1e523fdc5430b8a1fec30b863910ce07ec4aa47fb92e617148b9890a8f33242c959893c8f2b283417a89548dd7284c3be8a13041e4a2a286c09b11a910fe1e2838b8efa264204dc58d142615ec010801b087e176404d81f303c203cc1c585c50c2a0bd439992e111be219c6d18956871707840098021018e13f449d88dd12ee02ec29e80d70dd6101c3d489b5248a0f1c79b409b887e176404d838b117d026e21f85d90b1a026c4ad838b94261df43fd409b8a1a10fc2ec80130042031c2bd84fd1426189c3338567004a123c00d85c50c2a4b8443388690716242c319851f088a074c71b809b1c6511163cc84451bf5147e39d83dba3de24f21c5c3d503b602ec6e58dc923b621647a883db06460e2c7aa450d9426083c4858409128d10fe2c68a130af6008400d85610f2a083c4b980f3087e242c45f895312b602ec73e895901371df404d443f8026008406384fd091a10fc29e80d70dd63ce47e788670a1a02ec4988865127510fe27e88bd11ba234c30b85c505ea4b8446f88670eee457c62592c50a3e232c357843e8f2b16342b0857b091a008400d879510a207cc07988fb11ba234c29d91dc90a31e542b6858d0ac2284c2bd877d10a227a44858953017640f24f4ca130efa4a2a428c48d11ba234c29d8f988f2b16342b08a130af61e544f4877d10a127a62bd8021003607cc07988fb117a237430b85c50a760bd431c88df10ce2bb44abd15f258a232a47dc53d1f7d21462bd858d0ac2026c3cac0130042031c50b893910fa14ec3ca409b8b1a15ec24685d30c4615fc0a787fb117e14f404d47fb942618cc0c891ef285e0f144c8409b92e6242c4ad80bb013516365098df50b191e6676e8bee8b1b284c2c68789843e0dfa2c6c58d14261e042bd862714da1e2447088e311fa23ec45c81db0c3a1de410b84fd120a4f3c39d89010ac612544f4478994da004c00d80930042031c2c68a130f021fec3cc8217121622fc4a9878917e625623ccc0130036024c246802500424f3c0bc8799126238cc45e849500ee3b6a3ccc85110fa1e644ff4851891a056c7eb8f3d092a02ec46947fb92aa27ec46a821728491636509862d07aa15ec0f987fb043e29b45f9858d0c42351a2c6c7350e7a255c428858d127221f44ff807725ed2146499882914191fee0f081f314261e042bd8013004a496c9e781790ff60b9417f885124ae060c7ed815b126224cc93288bc8ff74f94009802514261e049e7817924b607cc1ea857b091a008400d8c9f01e6024c3fd88bd117223544698a9d092a056c7eb4c9fa7ca284c92d80130036157c04b813a98873d84a37495792ae23f261fd2c511da0e344654c2fa1660aac8304a139426100c200891a94db1234009848f003617542ac8a6c983708340c88c1a91af107c46b4bf197e2459a3fac7f5142d306e22c932c97e7123400980250b5a37645f8c70902ed2fbe0c8942e95e3123465b90f7092a24e2577c73d1a8d2bb62b3848f0ba6299a553c5d30c4615fa536c09109e1284ea60892a9423083470a4a0f8bae086c6624a058b5a0d646ec49fd8c6a089222bc45721c1) (ReplayFast.packedGroup 6 0x166405e80b9126516669e2911e89df0bb4366857b09de14ae2a1853b11a913be17684ef00260094010801b0a5638cc45e936b0c26248c57589128a570bb49b584ef0afa21ac8dc852b10fa4ad4465452b8afa21ac8dc88691076185c9b5859909eb48842bd44ef87020bb42bd8013004a008445c85430d9a24049a08869107623f4063817911c2472405d85710efa3d221c0c2ed0d9a0bb427784f512720e0430b936b136605648a344f58b8a1434632910b123e21ac9b5885d221e248a1c0c9c5070224e2277c2ed11c224042e2857b11fa4b84434886b227221746db88eb26d61714476882311c90bb62e2809b11de0bb427a84ef13b114360ad938689eb17142e889270afa0e0443589bb10ba2884386872d077e25aa277c50d270d0bb604d88ef08562764286809b13b2442c43591b90dfe269c47785c525a24c644dd425f8efa1d5212dc1af0b8a026c2bd848d091e096c4e882ed11de0ef4277825f00de227c31d886b0a561be446989d90ba213d42c186951155234e12d809b13a223bc2bd84ef0a561be42e283bd113e18ec43591b904be01bc2468927128a4ad48d7818113761a5427c863508a647442fe860d15f114ae2e2809b077a227c31d886b10ba18cc247944522d64a5c4dd870d033a14ac4ec921f124d227e30b892684bf249c1de85c5091a185c430814310d6053c0ad885d2372276412f85d129324a5a277c8ef13a614fc9fa886b10ba46e444f896a85db06bc12d809b13a2234c12d809b13a213bc4ee892710c221ac42e85c505da1cc4388823f13750bb64308873234e0bb2277c92710c221cc8d3886b10ba171438788d30e620bb64b58695091a123c34f89d30bb237042778bdb13aa01bc29b88cd05da044a47dc92710c21714435885d0e1e1cb4469c3bb12d522fe387848d0ba6188c2c09167134e1be4a34425b84b61b36311876284b7096c3b145d581a222fa12dc25b0b46079c31a857b0baa279c4f6844d23a24f745b685d911a2471c4f045d584b618444cf857b0baa1b34499840f131d1b3638785a30b8a15ec00980250042006c29d92e110ce312c36688fb0e8603446f188d3127e38ca469c74301a211243f481e70c6a4af42ec820d13164c0446948fb83ce18d400980250042006c490844d235a082c8e8897f041a034498088ca8d9b15ec29d85670b4616840f386350c66123c1d38427089a46b48e881b5041a17642b090e28bab171450c8a0d127a13f429d92e110d221ac41d9139237236dc4db874f13924ad448285d90d9a143a12dc99f0b8a18cc2bd825b14322834970886910d644e48dc893d1b6e26dc3a7942f1392064495a890484b7267c2bd870f0c2217143198013004a008400d88fb0baa24cc71992e110d6217449f942f1246064412d8eef11c124fe3a7891f076648622eac8fb0baa23fe20789988bab218443491390c6636dc2ea89af0e9e50bc4e081911dde23f22eac86110d244e46db886b237214ec2ea87430e9e034488d93d312f64bec46445d58c6650bc0c081910baa103c47448fb8b8a18cc4f3892b13da4b84434886b227246e46db89ab0e9e50bc0c081910baa23d2471c3c31ced22fe17592108d5716d48e845d582b64ad435589be835f026c4a781af117e175401280130cce1df46df9345078e06ec1258949063e3f9a45fc8bf0bab25442ea890a917f06bc04d9229129d06be0d7857b12b622fc29d8954917f22fc3be88e312b6504c00980251216089447d8953085625640bc815b0db63f6247dc8e310d621748dc889f127d22fe4718013004a242c45f8953085625640bc815b1ff63f6c2ae8222917f238c4ad890b0c2e1ef449f41af921606bc4a885d5881e251a0d7c5d5035e25622eac955121615ec04d88bf129d13c62ea848d0026123c00d84f0917f1234009848f003622fc4a985d509e3496c2ac84f1043e087404848bf8a7213f430d878123f6056c0b088e325de2522428c53d0a72234a3fdc9d3092a27523e1c62d0922159c3108da08f3307540fc4795881e0a52375c92701762752341d15f237218ae2e381591cd5167636486c71f6a03e486b458d90e6469c086451fa6523882286c15b124d0e360ad8ffa83d3087c9e741af9bea2fca04dc58d035e282c0d7858d071a237449d81db0136240c50983d50af6189c009802109fa187405d853d018e14340f4842b1436285c39d856324ba4b22286c8dd1206004c00d80930ac2280403b8ebe871b284c04d858d035e240c1ea81e914360e344ad850d085a29cc4e3450d8426240c49d8013004a14340bc8a1702b611047ea450da71e0f6a1c6c1af0b1a0f54509809b120607a450d8829127507a649d863123de22a48f2873d12b610744e38d47075a188c8248a16835f026c50983d50af617140f481af0efa0e3428f863123de22a48f2873d083a351c311850d1d0e1f448af91b910ce4b842ccc9c1256a2822286d1ef0b8a255428691bb25c1147e3be838d05fe171428f8a0d25c2101c43389b722be16644ae8213088211fa2ccce87258a10740fe89c88a3f185c442851f0f2a29cc4e0451f8e761df4203882103b6171429d90f51c4e3aa410981291292379c05f8c4c871b171447e8ddb120a1cec970886909fa076c1ea862721ea38dc7138d971202084c31188e31a8e208439e8904835f07a450981af0c2e1df46ed88df05ea)) (q (ReplayFast.packedGroup 6 0x263a0dac18701b226720c3c0d90136024c0d781f30af6008400d81bd01e607dc0ea93e5030e07e49a6877d036a282c46e80d70a7a15543d4810f05d225da0dac187082206d446f88c908720e4446541f993ea279c46885c50e6507de49981bd00260084064892b0efa22f406b80bd1e7506f60de89331256004c012802100364d343be82ff127624f42e292e10e1e10e4435892110ba46e49a7839107360f1448f872d11c20d0c41641bd837a282c4f38617269a1df417f8a0d08724f344e0886710d64d3c8af91b9078a0f0447e862b135d06f69f281f3002602fc0de8bdb0aba10ac8b481f70a763d647b5822505fe0aac7ca41f7802600940bc93e513ea285c48182ff039f056c7a182ab1e7d06f60de853b0a7228020dec0bf03aa07cc24681bd0efa028c4fa89e1044a171473e888713da053c55341bd817e4f940ea848d037a073c3118e1103ee07e450b87f511123d5c0ad8219120507e605f861d09fa4eec97041f7817e280443689fe839f02fc30e84fd0e8246cc37c8515107621a420881cf1402171497041cf8b92470c9708a17230e26d20dec1d513ea27842e28e7d110e27b43118def1b3626aa06cc09b035e07cc2bd86210ef618dc14a93e501b244642af892b13ce278405f85390f4503660d781f301260a5431b877b0c42026c2bd8021003603cc06c892b126637d48d9885117e61be46e740d9a7ca07cc14a877b030e03640dac0d71e7503660f982950f86074c3bd862111a237d48d98bf3113a22e437c887d26d215d204dc093035e07cc2bd809b0f2a03620c3c0b91ba5057e31080db8c9e20042eb822081b31dec31b8933126214e406c88bd0abe2bc206cc539095a1f0c0e98013004a008400d80d7260e3a4c423818b0fae24840fc8963085224f204dc1af0af6036422285c502be1c3c214949b0136178c2f881d51d1a3cbc47089f31179026e2bd81af01b211140af84290b8a45cc04d88bd081e231204dc093035e036422280db02be10e42e2809b061a11740f980a3044a0f0c2c08bdb13e6162c24c88692272061c4fd84c712e1061e0c381b511fe24e20dac5e523f251fa0c3c931081e262a04dc09b1245057e49e840f1341036e06d840d0816246a06dc91f081e25ea06cc99f0125026e207897e8127026c3be80928137024c0d781f3013615ec4e881cf0146036431693470c8223bc4938d470e6a096c38783f481b3028c4e888b703e612144ed85c513fa249c0ea886110ce21ac8af885d036a27742148ea31cfe23ec3d288bf17b607dc353873701b6036435989d913aa274c0c386fd02be4b6a0dac92710c2219c8af9113137621ac42e848d0ace123c33186311372299c57681b50bb206f44ec89d312d61a941dd869f21ce3fd42b8872a839f026c4e88093035e15ec466877b13b6150c2c388490852109435789dd039e26ea12dc77113b9024e04d825b13b6024c4e881af124e0d1417693470a6e23bc65b83bd13b24124990841d085226ec8ca89dc85db026c12d89db012606bc1768345835e026c0f9857b0042006c07988cd01ae23340098021018e1bac79d42ed83e6004c012934711de157c91e89d902f20e3212dc09b012627440d781f30af6096c05189fd124e2184433915f222626ec30b8bdb13a614fc4e98567091e198c4b586a50776131c34f89dd21de070c533425b812606bc31a81f3044e096a049c1af013615ec04989db05da233449385c503aa1ccc4ea42ed8136024c4ed81af0af60bb410c892711de185c1a284ef13a50d160c1855d12d60efc1a2853b13a90d1630b848d091e12d44c3921713b10bb604d809313b615ec17689d30aba20d44ea42ed8136024c4ed85c5035e15ec29f81f30c4e123424c8e271c5a40fc43389d509fa185424a89d9124e075442c87350c46351a049c78909e206bc0f9809b0af6008400d80f31bea274c46680d70026006c47780931269096e0d781f3013615ec010801b01e6233406b8fc0835f0d14176809b035e23bc493825b13b62fcc4ec815b002600940bc848d1ff218dc3fd4345813606bc12d877b13b506be12d83450a56096c1768345120606bc00980250d9a05e449d8a1702b616644e381e70ec6184450585cd0af64b443dd883b26b6237429e84f48b331b3450b8a0b1276004c33380210fd21d3c10989b50e16237406386ff01763d1a1a2c1af03ce1f0a176c1af0c66064417683450b32175c3e6942e8b33096c0d782ed1bca14ae4fa8445966224ea1a2cd99035d0bb60d7825b013632a44ed425b835e18cc04d86670cc6171412d82ed1bca0644107834513a6176472c844503a6249c8f7871f078a2f6c0e588cd029e4c544ea434585da37942e2809b0af6209446689270c2e18ec43581c7189e25aa176c2ed01360d144e988ef124e185c277c7bd12d50d162bd82ed09de084c44f8013004a1b340bc843703ce18d433385990a564dac3858e1b0ac20d12295c2ed09de084c17d801b0cc609a429548ab868e18fa44fc543136116663a88762868b004c1258fb521fa3fec846834527a514ae009801b0126198c35291690c7e25a44b788e5278e2302277c43727221d8c9d582b707031df423f42ed85da079c9ad838105da10dc0f3845d0af6004c3338025004213bc36687410ec6162c063852b07ee1ffc18f874301a2017c12587510b3221f437f88c88b33) (q (ReplayFast.packedGroup 6 0x11427b4001800238c48c0807f1ba236940278e5b000e0abc040804f1cb600047188173051e09d41458e6d1c9a398434583c1263645a2003c04f1cb6374415780011c62001c005804302e62db46d2828f04ea11942308e6d1c9a398473183831685001e2b2856b000e05e4003804f1cb637440008e31046a181c30185670ad6382c0f780331cc2119456081a716b2369470c82731c9a01940138091023602d2019cdd11c1607bc04080011c6215941a383551cbe39cc01d942b1ccd001e0278e5b1ba20abc0408325000238c40d182411c1600cc0f7817d068e0d5472f8e730282058c37687b10f6a04fc3d3879f061246641eb8df31cc600d46d281030182001c168807d04ea39320becdd1009e396c157817c8483013c72d8dd1055e02040008e3106a605f6730846516d902060008e310aca15ac0be856b0ad21814303808107f60c7c1fc837b086609046e8804f1cb639842328e0b066e07bc5bf408181023744120c00109fe38c2040c0011c6202046fb8da4810315a42b583211cbe00047188081048245d40278e5b055e382c0f78b66848301bc0008e310b52166c73082411c1607340f781a7157509062b2856b02f902060008e31065a0cbc70583591ce5013e03f8da5000238c430386050b52166c02783591c1645a48c0917d001637441a7835503de397c1fd8e61039a069c55c8ab7157e09e4148840107ae39347368ac11cc610ec5a1404f9ce6013c00091771c61013e0008e311c16013c73091651cce46048be8dd1068e397c0f7803a809f01fc70585a90b360e6c0e6807f1b4a069c0008e310aca4594733857115c20a44027407f8002520c71840019cea1b74000405b8bee166c36e9366806b070470c40019cb60aac0008e6d050605ca000c2ab00024f5c72640018556000473086070c0a05cc1408da5289a0e0c1be8e6307f2397c230832b07ae2db41e08c968003000472d82ab04fe00d43ed87f71cb6119417840358002396c13f82ab066a09741204001800211dc70c40018002393415d8e6308be181c30283f90b520af41058df30b4a180c15f85351cde169c7298463006a2f74143804f9cda1b8c73a40359abe10bc70c851d01ae39a40988aaa8057015407e807e80030cd4000826d0aca0c1c3f087a1005619dc33a86711cce39cc736824927fa37446d2803500ae013c03f807d0986069c24d8e0a8057000401582c104da396c155817280570c1c02d83691cbe15a41b2856b06460f543ef88170056396c23282ab082900ae13683070056399c01e8df3048e39bc161800080b70c1c3ec918b000209b43db82570d02016c73782d71be500ae3f188190fc21e84000826d0aca15ac0408dd1006a00ac14a826f1b490a562b293fd1cda19fc14a84c30d410a562b284a284df015c027826f00fa382c0d18178809f03dc14a402b800209b4022804f1b4a382c02b81a704de00ac14ac1031be60b0472d40818fc620643f087a104da159402583291cda4ff42518da5098600bc02b8081052a068c3998e0a86531594025867f0d42130c2514307860e09b42b2864c800309b412a839b0aca169c2d48397065200043f387db06d6193633b8e6704923744158864c86d700043f387db0b4e0e6c2d48255072e0ca4183d29904bb00a401780391b4a382c3b18e188003169c1cd85a904aa0e5c1948e6306d609b42b28307027e1f64000916304ba39b43299299007a00bc73393fd1b49000613685650002015c94c929b1b4a19dc73693fd1ccd0ca619283291b06397a183ce6306d6169c1cd85a904aa0e5c13686070c0a15a42b5833507f20c8c72f87b707ae196c183447788ee39d23b1c5650ad606e40bc47338aca15aca6246eb9c1a069c6d3433b8b364d82137c26f005e0cec0d3947b25311ba66d98d768d4f0eec1d38bd887db133c5564339a1da0ce487e43eb82be089a1a0c8db06810ab65168337066a0ce47f242a387da0faa035c71700d5063e0c78f92853f0a7c15690690546416a156c2ad054e42ba339c1e72645162621485888cbf1d1441b46598ede4312327c4210f8d19062e28d14805700ac646450d8b761432315c5cd25a100ee339803a8b93186437445998c2a1e5a2c3c77d1b7d14662e785188af718544e145778b8215da2bac6210cb107ae3a381ea89eb02cc28344f197c2024a277c5950cbd0166245805889bb111c76744b58c2a20fa242c5c909b911f60c5924e888b18d472a41eb8e2e07aa215c71d1c890fd66378814877f187ca2b439188521e0a1c6c54924190d16131839685db2c240ad8b8a85ab1d1c8154295834e0202146c04b04924e94252425ba62243720fcc1f904b641b413b908a84b709c413590d483f342a484d828320a107de0fb81f905aa0a341458efa83f307dc77b9099051e428a0fbc1f703f209d413b8f1683f307dc782827d219507de139827b04f23c320dec1f7037a44f4139827b20dd07de0fb92a704fe0a1c84e41f7a09e41341469052837b09ac1389436836b003414e41af81ce0b820c3c6c308f90366361819108b203c423e820b0b62493204dc73d0ede1da2049c1871236061c06c899d012615ec0d7809b030e06d45b681bd0a76263a0dec6170b8a18e443591b910ce457c17f877d269a268421c84351b7e48944bf8219078223a4315897a836b06bc0ea81870af606d42e288c50e66) (ReplayFast.packedGroup 6 0x171c30b85370c7221ac8dc885d10d244e4433877d040e1d0411c806b05fe105415f835f08fe0d2414d879509ba11942d7823104ca19aa26ec74109ed08c6701888f04610d7e721829708d6005400680ad012e04ca15fd15f0b8e189423d841d1c860fa4949800d003a05e41af86f90aee30c415f8c14882b11741e7847b0906390c14b805f001a0f6e1259062816702cc1abc77d00d60bfc6f78435039f0f3c23d40b38efa081c03582ff08ba10542fb83571c86003400e80ad02f204dc02f80b30496104460481cf180902ce72180ad026e11ac05983e9040e185c1af86f90ea60f6c05f84dd02b64c3c60a43db98260f6c61944dd9b8e371415143578e821df422e847b08fe017c29783ce839f02fc0e743498e820d5c1a484dc8bef1df411c806b05fe17da20ac23900d60bfc3be84150bef4f9414b80a71bf236fc9a280a1022e15e41e785af8e820c5438286f30ded15e6335879705c21a2c37344158e82376c2e3806b05fe1df422e93bd08f611fc1cd805f082a14be83184f786aa0d1c26ed1a90ea910560ea8183082210544a287630f7202fc8af8d19261a33d220acce303064a4c9a887d102b24e8c8dc91bf1a3a33dc62d81b104ea44121eec00d0162050419d830a87b7056c0c2921b20420e6c037847b052e04d21c3c06b079d0e1611c8796870301ac38483ce860b1734182406b80d64d72052c6230e7e1c0c3aa406b8e660e0417f846b014a01ac1f9837d05b2046c08b8f6102e618fc36284dc864336ac6728cdb0a8a334a18bd04b054241320f6c2ab054a4252035c1ed0c461df405291b30df207ac1c0846b237a1d041e0839b0e66084c10f91e505fe01ac163837d04c60fdc335860b03f3123c27b809280d746f43cb856505c21e54068811b022e03ac04984f513e201ac0fc860f07de0e642d1818120c605cc18b8fe7029e0c8455c84d916dd0c8620a832117f24e0c57a4321932a48b4567431799462fa49168b6683f33ab4a238172814b0f041c0846b03da0bfc0528239053a008405a8703070d02d60a0801d001a188c9d684630ba21292052c3c103da188c39983810426087c8f282ff0efa02943aa873f016a3d842b3838f281e4ebc19084630ba2003c25240b5a3222aba052c3c1070211ac0f687330426087c8f282ff0efa029405a93091ec102d638180b50ace0b6c1be8fe70af20f6c3f740a583da1c0c3a583c10702188c2b2873304261df436281f905fe1df40528f6106222794307838901521b8c28341f98f2e02d611d80b512f107b61c0845d00be4d7c1c0935d07361df421d83850b1605ec10f8b350e66084c8f282ff03da0c5c0fc82d506321be429785af1fce0f7468e91cb16110f761ee90388b5f05ec59a8fe71dd22e2a297c17b0a5e16bc59e452f9fce2b446068c0902b63822232c129025e15743c241f987021ccc0bd82ff043e4d7421d81ed062e1c5c2b485f707361df41c2821323ca14bc7f48ead02961d4c37b837d21be1abc36286c90d8204d403781f908ca1a0c20884090cea2bea341c58b0d0634742038d628d074f3417a886710d634043418b1a88cb162c2328bd105ea2e92232c465157619d60c1898488cb162c59a878308ca2afc37f86748f07060c45241f983f210442d7cb4f156a19545a541f9a71a07e45eb4317847210ec17f83170b5d17de21d838126ba1ccc10f82ff0e821cfc0f682390b5f0a7401083878cd60a4c13190de870b0e04109821f23ca11749ae83c10f3e017c3d185af08221e0a0f6cf610622048c08b812927ca09241c482df05b21b143608293070e0e1427c85690f4102962fe86070c0218340a58f61014a17dc0f6479f8702087c9ae83c102f60e6c3be87330426117402f831705aa0c6437c87a30b5e3f9c3cf47a3969a104460547a18bb644c23cfcd1b23962c1a18bc43b237a1d049ae83c105fe1df434d91a927560c5c1be829b0f121e543cbc6c101260a4a3cac6e702420b823c4c2ff0d8a0b8408d811701d60394049802713e21e1625080528f07340c68f8829160d1d8e8a092c88b5f2e245658bc50b5e2f3a1c4c01f07111cce9af917c8ddb189ca2146e38aae1e12340d0b7055e0a847c546758e7625d2232c465159919ce339827704ea3b02339ceb7051e3de232dcebb1eea09f47cb465385523e6a1c0c43b0701193600e85f7801e03322d4c56523450e0617f83808b1b201c8124567994632945b38c9710422fa2297c0ad053913de2ab852e89cb05840ac8b1a89af03b48a144a38ba611da24dc03f019911de311912088cb101c58f44638c46161222fcfe10d4910565fd8ced15ee05cc0c1940a87af06e402081768707448c14e436f8b52169c1c9436b85ca042407e8e2286cb0d548be432983ce0fe2183c5c520390bc63a0870085af0c5437b42c386864072160c5d917a90afe1d68e9723890a5605c914884df16349a0425d9ffe401c1b79004815f169c0574259800a2d9a12bc5cb038e46e495184d6848311443394205840a456456e4205a2b252da0bec0570532134c016825882c708dc11c82da82bb05840ac8b2682830034920413f82ba2ec2060c211090d02d653a8fe6812306441088204810306044ca407f833a039c105407d805a0cca027c44d01dd01160e0809880771394937403596d22de42188b3a806706f40b940078aca16942cd84a90942)))) (q (q (ReplayFast.packedGroup 6 0x5a4340825328ba1a8c2ed835f22d2002c00781a106ae0e147f0435f8c06393c73d8dd527fe0d7c37584b6870b0aa46eb4357800239747f041699f360aa48598eff212a42c48578feb04f2015c2858168869345f40a2431385420abc7c6427385fe1b5c0a2817908ba017c8be827307b633ca139c62322fa45d48b283550b0905e6a4191810275051602c806b05fe1df40a28f6102e605e4139805905fe01ac23586c505b60b7c15fc68b00cd0a163cb82da84e7016417f81451ec201ac3be817304db09cc13f944d04da433413590a484db09b43974273a10641cc14582731de6513482a427f850a3c6413f8f0e850b0a1498b414585fe01643be81e902890996345944d00ce04e2103c207054a0aac8094207a0060a8480041e9a0ce3ecc1509072828b1df403582ff08ba05cc0a280a500be05e62c6944d291d05163be82ff0dae1b141c48173025e0164335868b0fe61632097c48f092214b40494059857e04bc02c806b05fe1df410f847b1c86003400e81e9028a05e41039169129907a63be82ff268604be1cd81e904720bfc3be8387057e11ac1ab87411bde0a6c1a484dd0b5e1e5c09785790dce0b1c3c4823186261e1a097c23903d216bc335829b0efa37bc3a082bf0426087c02c806b05fe157409786d708ca0e1431f826504610d5e17f8fe9057e11740a2805f0efa0a740068356870b32445f28b6315c6322c8c18c8483d3123c24880930aae4aaa0a2c06b07ba0f3c1ee839b0efa376c05281e90aca016411c806b05fe257c1c285ff0c1a0a7415f8a4726b60054010846b029e051427990df049a16e41f28d2b182e30842168c3a87cb0f9458e8ba726a230821f2c3e5081232cc5fc8c6b19d90f96565913b16990f763be8623014a07a402c806b040e1c2476693e907b705d48b44207840e0e061c08407080a2dda1c0ccc108222e9a103cca317121024681405980b2188c17f877d057e081c14e800d22d23fa422e84e2858b102457d420780b2188c22e82bf00be0bfc3be8207058a0f6c16280590ea6188c17f877d070211ec72183e9003a1ff21c0c20700b2188c22e82bf00be0bfc3be846b09ba418a162c2bf042601643118635047201ac17f877d0016003400780131c86068423d91a9058a0c541a383490cd61e5c232849b0dce176c2fa42c58efa0bfc0068e43070e11ea103c2bf00b208e403582ff0efa4f944058297022e4d148d48579062a0f3a02cc2c500b2029c7f483dd019901663be82c5057e1d5422e8059268a0f74103838100bd0f763be9345057e1d541c38013001e1df49a28435053608e417f87051bde0d241aa879708ca15e437382c70f11081e3be8059268a0b143aa914b0efa0bfc83140598efa0b1415f875507ca016417f845d1e360a7400682070aba155c8b484ed07ba017c2088b0516024be458144ed8e12138e831805e840f3c6c3be829d01620afc00a801d0042003411c82ff08ba332c8b48097093619ac2b480a5040e183a24dc6bb0d461b9a162c2390e821cfc14e8015001a007401080a7058a1b5c4f8809719950b1615f82390e820a7439f8385004219ac3a5860d26b60054035801d03420c8c053800d0e7a17fc30283e500b20bfc3be86e70a6e04bc24d846b058a07dc3cd917d06822b5a24dc61708f6437c12683cf22d216e41b08639029e219c434915f07c6126ca0d84b7258a4c3458f44b7a95e2c4224dd063159d0f9615f806b00b22af46ed8acd042610e455a40b58b0e0a72059c0a70935016603580b3057e084c6ed83e509da138c03580b3057e084c1f284ed0df2376c99b85c704721df430a80b500b210e449e8bd109ee18e4433886910d6457c41d91b9258a2ea43a091b30bf2143c5e68557096e4ffc9558bbf0cd616c496d82d727c5143e9628ba909fa143c2b89313268913de2a2853b177e12dc5e640599bb62d3c5a585630e26241c30a85c70c4a1bf41d693cd0df62614433886910d6477c41d885d237237fc8e2862b0cfa2d1402c8571096e143c29d8b48816b185403580b3057e084c1f284ed0df2376c3be8623014a46cc14e80b5148e053c27b8b41110a2d3a27bc43923362ea2276cb93167e18549e68ddb17362da45c986f905fe1df4433886910d6457c41d91b925622e348d98623172e13b45ca8557096e2e442508545092a144c15790ce89db18542e3853b09fa143c2b887ea87cb376c15f8213016601ac17f877d07ca2e4c59f86151736171c99a8b2f279a10744a0886a87cb376c15f80b304260f94271cb4708722f1a1f2c615261d0d7e5c98b91172a17245cb42bf8efa0bfc23f8483052e390c05681370aba0d7a059c23905fe1df422e80b31fd20a740068021015a0afc1f2813708d615e4052835700bd0f96059829d001a00542ae80970d9214dc15f80b3053a02c49ad80ad001a3fa403582ff0efa04cc23590df22d2171c30b863910d646e41cd829d002a11741e782690cc2105402f8173148e053c1f287c117d510567f49062857f02cc14e800d1fd20bfc3be847b09060b1415f86d7025e07dc0b98357a2d2418a15fc0b30efa0bfc23d82cd09060a7400e801500d602c49ad81a1015a00840068fe91bb6117409a86e729060afc34380a50dde05e41b18414857f08e404b948313e213b42718569014a16dc103cead00bd02ce059855d0d921b5c2ab809306ae) (q (ReplayFast.packedGroup 6 0x4aba067c4f5054502d611c823b111901ae035833d02ba0454360855701d20bf40bb8213079207e40c993a714b621c40ff80cf22fa09440de814518a2259c05a8ad7074a37ac83e90e91f9a428487580290ce2091a0a2c3c9055a0514a008fee84a3155c07488710b3e14c43018a5b0c66117a0bbc17707ae011c09a411581d2155c229811482bb0cf403582fd042603a42ab819302ba1b5436393a710e212f425d8453079209a40de8c6118a62b745ac8c7b028a4de20dec1bd1bee07da0aec06b0d820bf407485570c664e9c2988a5b10e21b9c0ff86030b3e117a09fc15d027e2b0210cc139007e04da0e2c58b0c7506de2268114828b05141d8839d15b1051663083a115b9045636093a68113171c0a1406b8d8203a42ab853110e2182c7fb4067828a1df4017821905fe11fc03386d7011204ec14b9209078a099403586a5224a45f41cd8df503d205cca238115071e0a620a2c02f04320bfc03386d7011204ec904806b0d4a19841e2877d224a09fa08ac7530e9604548a9408980ce00bc904806b0d4a1a24330886f05fe1df410c9125011206fc0db81c50bea2584185869a80cf00bc17f877d043244948be8067028a09447dd90dd21263a9c87f42518efa0944017920905fe08648928df500d60e6c1e2817305260a666518c9d193632542a286150d3e1c444cb42938efa00bc17f8219224a01ac90483c522fa019c1288173071e1bfc2c3831b063a3f8c052869f19a909460a2802f05fe1df410c912503db45f4831419983320aac9f84199a0e20abc7b84145805e0bfc3be8219224a45f423f8297028905e60cc92cc80cf00bc90482ff0efa0864892917d08fe01ac3a9874b00ce1984385811d02f236a40b98311052e3ab20bcce570cca198c08a813b02661b249188e3d25ca0b44349411d8ba606fc96041158ba6020e2b293a11219019e033877d005e0bfc10c912500d648248be87531bb61b243608082816b317462a854518ad020e1e2811504320bfc23f889b059a04dc09c831f010606fc0db81c50622130496084c90b6d019e3a58753005e482417f877d043244948be83c508fe1b9c2ab809300ce08e414b80b509ea19ac00a80b10ad209a4757860e80cf1df417f86e7005e48241e28219224a45f408e806704d2020c099814583d20c7a08ec2dd0232047462141158dde1c7a035c02f04320bfc5a8405999822ba4653937316d500be0bc918105fe00bc08a877d00d605140bc805904a21b9c0f683870c7d094617f81292005016602c82ff005e045482b877d00d605140bc831f20b202dc1288ee7052614dc2af855d0aae1b240948119255a120c23f8fc520d60e6c20e866f09a21fb41ed429385fe0454017814502f21df418f82511dce016482c80b70dce0e1414c821f27ca0e243608293014a092427c8c7f190a32044368c8285330bfc801425185fe07b60919002822b00bc0a282ff00b21df40bc831f20b2117407a829903da048c092811508fe1b9c7e182d3062e09dc16f41ed85320bfc02c877d028a05e418f9059005e117407a8ee504a2051417f80590efa01ac0bc831f20b20a640178ee5051e0bdc18b80cf06921b9c14682d309f222a403481ed20b90d2605b806b05fe1df429b855f0aba155c3648129090611fc1cd841d07b50a663be814502f20a8418f41ed990e07b46314251851e094414c42f789864ab4150905f099a134461781251dc900be3be814502f20c7c155802e83db10c45ef402f828a0bfc02c877d00d605e418f90590ce202dc07a82f706ae0d2401781ed0a6e157c2ae85570d9204a4956848308fe0e6c20e83dd09a20d7c1ed43dd854a42c21edcc8519022b7c63f8c6309fa18540c28515107248041bc91050e1a455c64341ed85fe01643be806b028a05e418f8357069200bc82c82f70ce203d4373838506be07b41c3c68d04d2002c00a80cc870b130c26984d1255a433a1afc0570cfe4df21abc05905fe048c152901285ef0bfc138828903da0bdc1a4c2a51dfd0c7e17f8173063e0d2486c82710512427c17b8f0e86930bfc141828104d63cac17b90ac863f0bfc8479073051e09dc779905505ef048c092847f05a61b9a16fc251283909fe326831e82f31df4035814502f2016417f8f6104fe0bdc052834902e60b7c31f858d08d6046c16c42df82e60bfc11b82df00ca3dfc134855d09350b7e17f948f08d61e5c16f81210dcd09fe17f848308f600cc16981730dce15744c0827f211e3bcc14790728693016417f81791ec21df40a2806b05ee0d241e78e5102e60edc1d58c94869302946f78a4685ef117402f8173201a41141419024857f167c2d0869284e73d0c75d81a71f1d094e3a083fa83f312440fc41a19f260aa485841798efa45f48b4804d0086002c8b282ff028a0164035845d01ea05e413486790342094c7cd805905fe1df44a14253855e0a847c38eb91f061344337828f0d42220417b41a188ba06842418cf300bd068622e835508c6017c3c8847e82f31df417f814522fa45a4026804322ca11740bc817303ee0d54231805f116a41120bcc77d05fe01640b4c3130ca642e20a2c05900d60bfc36b8145290605e40b4918108d604d415f945e82d305141a48ef5028a46041a4877d05fe1b5c0a28179043e09cc109948300b201ac07a8135057e0c4c679942b0d8a04bca4182350d2a) (ReplayFast.packedGroup 6 0x7e4196c403183d07e63888185081a443421281f8862f0adc28f42ff881e33a2168ce2f1ad50b0e0178417185507fe1688d288227103c294402f822600bc0ff8b4b1bca2e940208df523de0a640338bcf17a2518c99a887d0c2a17148a841ff822607fc9a68bd1005e37d45e7843905322e5a0ffc113174a044c0178df5179e010430a82f5062d044e02081ff00ce21f42a480bb058600bc0898de5269a30e43be861d0b8a1c3c430886910d620ec42e82ff0b0e4d141cd81c103860cf4398869501a63b6461a431f851e4942161c2ff008207fc089802f00ce21f42a480bb269a440c91c886710d6217421a922507360f1c161928719ee171461e927885ff0a6401742c39a8a34742e282c283ff00bc0898de5008237d4033934d186e21f46ca82ff1a3607fc6a1818b261a10c4389898d0fa20cb419b91c085ff00bc08982cd8efa4bba0ffc02f1bea044c50a8a1703fe0d7c68d41ff886606541e28f01222220c489b8607049a055e947866a8227055c01781ff0225055e0178157078e0c7c089829923de0bfc166431f805e37d419c815782260e2c0174113808218740178df500ce21f40898c1f1ac215246ed8d631bea358431e8867250e0a646944113822610245fb4113805e37d4033887d008218746ed829902ae20842a4811282af350c6358d94822739941d4402f805e21f4020815702262dd405e80cb159218dc5dd807705f60c7c5b043dd9f363cec0808fb482af044c3c0815700820bec1ee887d01761d0431086370a521d549a280cb0cba026475d82e908220aac62d83551d690f760ab81130f02087c6df43db8176187427e8555273d0f2616f852c863f02641748eba82af0f24089877f0c42085c0ab80410a3621f405d8f5d25ce0c7a1e4c1130efe01041e48b1b183e18dc0178d5510fa151c03b83dd01760f6c6ae43dd90fa197497b43db8aa63ed49738f288793044c2048528876b151c00143a998724b146a243a183aa076c60f4387876a1a12089c113070e00bc1a48112871b02ec1c64387805e1df421b845d0b0e0e1417d80cb00be418c26e917c8693088c2c34131a3720ea2093c131024e3ed218ec59902e50b7e304860b07ed050e2fc86090ea9044e59a80410692185416f8ba51636044c68084e50772050c017831d10f9044e16f83491636010430a81131a5200bc43e854915d631b2089c2df174a0d2458d857d10e6469c020802f0efa21f41c3854905ca044c18ec07518d90b7e16f83a1063a2e1a1d0c409080e328216fc04106920b7c017887d2206219c8af884d07922f44429935f172d0b7e02083490c2a0f6c9af840907420b7a1edc0410eee00bc8f7887d0446463a1ebc0cb1eb90f268f791e516964b145cb43a19962116c67543499ac20d246744387878207f423d93bd183d0e16220922486bf104467443578882209a0fec43d03f90d262048bce867b305461892d917c50ce61e384071a350c7e32e8ee0863b10145ba43179bb62f4217fd041081232c217bc45b0806360216fcb13110a2cda16ec617164e225459b42d388062c9a168c4031a690b362038d1c858308343f44299878a4d720ffc20f05f61df489281ff1a010a562078bf685270ba463c42698a6a024a123c57d10d646e46158183014621f47038c7883ff104465f41c5881e2bca0d4c3a5109a48040c287130327201421383750e6a46c20aec40f196102be15b9062808301046ad8bc308123372020cbc3032601046c785c503fe21f40e2886b237205740d48c331bca47545998181015d06a60208d8f03522f0c0ae8d910872350452682471a2d07fe5e1815d04d207fc6b981a91b2201046c784391a8210cc1498b33078a07fca018d72852701046c781a91b2210e46a0815d03064dd45268d1683ff05740ff82699f7a30ca123c41119b905765e182691ae605740ff8c330e9e091a13fc33921da0cd419b908d06b23fea134c2470082363c2c58bc300ce21f464485c504d20e6c1e283c11666345c0ac8075028509a69ae824684cb21cc8d38294848f35041238d73191206a46c880411b1e171421c8c331bca084c599887d038a46ec7714247848e2f0a0c9c2471ae505de21d8480815f381c644404182ee30cc31b8d85015e2ccc0208d9103061c3c4048c8882ef02bc59980411b2217343878177199e1dec31b887d1b0a01dc1288d730326350404f84270d3a1a5436784ad05ca4d8c6c642518ef6085c9454177815e2ccc1de83ad077235cc6a08d170efe2a6a057cdf51ae607fc6548c3280831dc40578b330ade37d45e18c33008235ca057c0af0ef247949a68c331a82356c93093ea815f1cf43b886211ae607fc619817703ce18cc228929f015e4392123c40f19b907fe0208bc2811f023c16040418082363c0d48d910c2e16242148c8914e23372020c041035236420fcc403294906a65048a072735010622e81a916664d1c43e80411a8206f41758cdc837b0e9ca3b4193832621f40fc81bd166507e610d9396837b064c43e81a9267a30ca0d4cc411911064e07a81bd1866064c17581a8837b2f0c2018d5b0e9e05720c9d075166601060bb8041186610a49cb8bc3043621f4223877b0a52032c05c8fa882bb103468b40419412281c3e680411ab605746b940418422175c97688a7008237b20bbcd5b02bb100c5e14145a8ca4b1c89741158c42))) (q (ReplayFast.packedGroup 6 0x16942fc8609026e0864486458988521622346cd370a322e622f1c68d0dcd178661685191699162640d858922be21342f185e10eb91cbe0788a448e4b4f7455541f9847608e40fc89cc8e47185405e88908e4334ec29f8d3e8887152c2a48d66882f07cc20b433982ea174419c41638d7e110c0b187228a5f1c44297471f99e218ac57e471b88b21b0c078900e8e331b0ca2844ad892a1864256444f889e4ed232cc3c3032a05bc04681cc8c4f189c32c807915851a162c68b6c8b7b16f4342471781ae07ec3d480bd0ec91c5605e8ec281f303e47614627834601d432c44ad895a26220dcc1b925810e4647c8390890712b42a086270b9a060c06b92a5090622b439290268e1b30ac28c8b4a8e172a5c28c8a3c8e0f295428c8a328e07309428c8b448e032a8428c8a408dff035c60846f58346217a379c0a317b91bbe76a90230512400a375cbdd286a319a1c8c3911d0a34e2371c87d0dfe2a0a1c8c3910dc5135e9c484d68dc7380460846cd8e221c6234ec5190852109c59f46878d8e04ba342c61922c11a0e08081071d6119fe0828f348cfb2ebc51f853d175919e60c185c724c519d62a48a628a17142c2a2853b1ad119c60a593b10c1d19be15b839304720ad49ce45278a4e13d232ec0a72405142e6b685391af513ae2a48c7489c3002c96e420b8322082a04ec667092204fc04e43f18a8e15246424323802600840634097802a003404b426987e21bd41914065838211fa031c065007e0494031409d891e09a2015c4d1005502565b8853b16e500c651a854916b900ae018866f00564dec6ef406380c6025427084eb110500de04e80fb099a142c33780368cb328d455b807716b5194e5218b5d00f22eda0ffc4590d7e07fa24fc66f093d10b62168e171752109c5c6442d973a2ed42168b8e8c9b49b407586c110e217e42cf92488c3f2a6403d8a5e8c0b28a4590807915b9180e5a38b45092a2d2a2ffcbc7092a2efa2fbca4b017a2f1a2facf3d1eae15c47ad45dba876309a2e4cbdd075630422dac55f196d09d613a90548b3b501427a45938ba644821a2c71d068916463a08437270a47543ff85a30e064eb22c7cd09092a341a2c6c519017202fc5514585886234f2240c5650901160e2bc8a6100f62a822bcc07700ea31ca2bbc01702823b0a2b4c5a328024eba2aac3b7252114be1d192908a3702ec63a451988ba2c3a289c19703c64742287c227206d0c3e42e92d882d705ac18791f4809f079c0274331a01a0cc481644f78aae06da278c77b0aa6057a277d0f725c63ed21dfc1851039005e00b85188283173c30f93a1018e05041df44ed80ee01e456d44e588624f6a271c2ff0b1d06de07881b680d3110403444dd8a7a155217fc48f05fd07e63a281f885af1d1c16b407f88a601fa26dc02f176113262c984ee898317348e244bd8a721eca1d8c3b127a112de8de870084871b2c2ce40398072090a24fc27d105501a65398068847b01bc11e442f885e1642241c541105d035606a8a7901fa1f4a240c0a9294511963cb884f0cd5103e3a3870681f303e4765440d819e0b82201d18914090ff692a80ee87f713d41fc41878e36061a0a6c16d02990f9e317871d09b50f960f3874508a22a4c366880286ef13f41bb43db82ea45fa17fc66705fd0ea632c86df09e10e863b7933a8727123c248826886f31d0407743778a7249c21b3c40715190d7e2a980f124fe499a077c1e7089a2a4c077433d82da05c40764339893e160a028c05109f10b6611b823905b10cb638a806a810302040ae42f7892a0bda168c2d106b90a16131828485ff1e5c248936d01250bde05d910685bb168c0ae42d38322114c1c98397061e098499c42d1a48e0d6a161c0f122f10a5622992bc82bb079c22691d081370a540ae809a852b1d143b342478e7a1db20ffc76b0ed216d494641f988a2079c1fe41c597ae297462b8c59035314f41ed415d8d7a024a09fc6c301263be2048c0c10bfa0242089c15d022604fa0c9d28f061a10ac335413f805e2c9c0ae8193035204fc69a81c506ce21f43bd86371ad601dc3908e04838b00bc6c08d4f10a622c48dc8637199e35ac913887c827f00bc593933d10fa071471294050e8635e406886370e9e35ac5b68d0d00ee150405c813f22e204320e2c02f03fd06a60178d81005e2c9c61581830e1e18dc16841938eea50649418d791a6a064c22c8c451e4e17ec30685b5108a0f9c1058d6b10fa010406880bb244e45bc81a41938eea4a0c69a83ad0e220614a308d4f18562ca496287d110ba46e48df8dff1bfa0de413e8c7882bb091c0fc81c5005e0bfc4308867240221340ae8b3705ba1c3c58d844d03ce474495e818116260e9c0c9415d848e07140fc82ff10c2219c0178295089a079c95e815d0352103c6754295848e103c2018cbe848f07e40e28b35005e2c9c6bf8d81048e34d417b8d4f005e11340f38b271afe185c9e6886b2372091c69a885d1bfe219c900870f0e820fdc180837718f1091e017819d08a647440f381ffa982353a0fccd99038b00bc11281f903fe0a5401780a310fa07140c182470082185c2a493252936324a123cd95188232420ffcb27048e35fa0fcc99f05864ae401781ff03f20b4c58d42c3858621f40178b271afe30ac02086170a92060c9928c7885870b0c01782250146267c19641f98742) (q (ReplayFast.packedGroup 6 0x15ec96d86f9029e326471e86d0843335341068d4927f238544358d21061e319a0fec5191af201049078d6a82d72aac071c1e7032208343ee82c127b220340718027177a0f2a070c7251aa5021e10c816b0322114c16980ed267216c404380e083f321740f6d2d914c1066e24a84b4831b177435b41898aba138a057c04d1659020e95b81d0809b47bc02640698c2e152c1328864809b01a40148de5041e020c0c4839b015e1df42e2886110d221ac89c885d031a36dc017804d203a4cc4696404d8c46174c37c824f063605b40268330831b1df41cd8de51a0a4cc437c8c990f9d02be014808300d2379430b84070b8a02ba0c4c38b0051020e014820f078e0d5a026c359231201349ea40719d863e941488fb680d310fc014c0290a3201a4a6b402980d214640148afd00e22a0c2be886b2372020c6788ee318a5026e770902502063d72041c0690a3200a4038863504561fa40414069a3de00a404d80690efa4b7a034c09b00d2171c03886170afa21a4435885d237206240ac84070a1234b45478655077240a401780890df2479c2e88d2510ee124c2a492ba831301a42be886b2372026c2e380710052185c0c681890c2e02be20480ae831333bc9e392b519fa00bc2e88188831b2a3453f8875150102be64a8c9710ea329204dc09b087a1df40f3874107f21fa403880290c661464057409b813601a4038857d080e21ac8dc8159031a10441c38172831b1044537409b887a01c401486330a321df404d81e70e821fa41fc80afa2fa032c17d940520c613d42d4805e81374d741cd82fb005201c403485c70afa21ac42e809b0efa46e430b80af0c4645f40b2817323a61ef40a78c9b0ba245fc6388ca482cb10540f440af8efa01a40148519005e05ec0ad937f1fb6017c2048cfe81371df421e809b1502079c3a0874307f229ac8be80cb015d026e2048a6a80d301a401483cf070901a604d8069086e079c3a083f90c66218443491391b6e00bc2ce85a8813701a43a180d100e200a4511886110e6469ca028ae5160602e42a1810f05d22b5a040c6b123b20634259885480e7032c0f64069805201a2038c07300e200a431a851901020fd404d8159080e26549b9818102ba3482039c02900e2146457e80730afa21ac8dc8165033633c495a83e51a19066e88d816580e200a428c8083a98233ea040c23f00e701cc03380290c6a146404185c70afa21ac8dc8165080e142469083f5010105960148067010601cc2be886b2372185c31a851919e205940c283f50e3e484c987814f1a1a1be431182dd22fd020e03380290a322bf42038b1709ee019c28c802915fa01cc5868407162e1d040f386330c6a0bf40ae85a316da0fd41e6852f164e188c2d4847709ea020c14f41658a322bf46888cf108b633ea039c19d00ce18d40ae80670a32535c014806700e605942be886b10ba219c42685c7033a185c28c89ab135233ec39d80e705fa114c387875b0d5e0b841fa8c5304c21cc43de888b0d2a341c045855d026a012c27c4073833a019c31a815d0a32019c014807315f9065e0cd819700d5066e074832c8313188c45741658a321414688409b80e214645b685190052104457e4073880e2c5a038ca73042600a422082f9079e11e2034c06915d2104457d4069880e1024572405988220b12014c02900b2146403483d508a207e404d402980d2079c02c863505fe11340ae82950a2646f42d18181033600a4178807300e2044a039c57d10d646e44a286f5040900a631a806900b205740cd85a3089a46f428981e7052a0bfc28c8b2b13260bc40148b2700e31c2431183da8053146402c8b6d164602fc014886110d220ec43385c511e623c40c086250ac6477c0388b211d922c92038c61725b612542a2857b095e12c40aa85110df61bf4280406980d2016430b86350a3215f44358071139a0594089862300e6348445785d11a921ef463340738c461c242b282ff0c66114c14a928f00e5059602c8519139a15f443591b905fe18cc31a850d256a1be46908453052a4a3c2fe860700e7183464c866b02961b7414240718a320164a60406980b214645b68409162d0026430886b10ba21a41f188671896171430b807301fa01c4a0485250bde179c35485030d6607c48fe818906da1e3400492970e621ed433681650df6216a02cc2fb088201a402c831302e61df478381fd196a29f457b859919c1016617d80690c2e18d428c83130efa0e1494581fd0736017c0528def148e4f340a7886900b20f8c0ed88851c5207c2189c44105f601a41c2831303ce1df43a080cb07ee0d1c8314313870a0bec034877d0ed21964065906306a645a48b2800d08c60a74017831304b51da63be80cb14563e6c83183130ecf06d48b447238a921c8a18fc0bb0a9217141c6831f02191d9618f8dfc8e2f3b8c0b941b98ba606e2353c53d0e2d172635385c88ec71dbc966416385f6058a256c53909591b361d686cc80570a3c015470d8a32344a339c51911251326017870c8947160425142ff8cd20bfa0a2c53d0289119624484c885b30b6423242d387860b4a0bcc76f02f1196e339865a82fb09f40be475d8a3252ca32cc6f90e121962076c0f1012603b23a3c29d1ec11cfe34a86928e672a7c2048a7c8cb3143401746098b76171c56442198bb2196209bc2fd0c5e4b542ab926d01d6) (ReplayFast.packedGroup 6 0x3b42070c0d31de609ac77e40d39e1e3fcc83940af82b6474a039cb65156e2ce41ec8b54809b2d946478b5480531bbc14182811dbd008e3be802301ea00bc2dd80090c2e18d407082fb1bb6034c0148587268a088c1e281c1037601340b08073015d01361818fed02063b42014c02f0b76008c30b863b01a602346ed80e110d244e4433915f0efa03d46db80290532038c0268d0481c736d40874029801218d4111817b00522bea069c0e1005e16ec30b80230c7621ac42e8869227220ec3be80f5001218d40718587268a088c1e281c3038236dc5eb8bfd180a494496c882326fe1a54601857101a6472460340e39bb60bec070802f0b76185c011863b10d244e43be80f5001218d46db80e3053210ec111847e81c300bc2dd8617004618ec433915f01ea002431a8ddb26be0514070841d02d63a843cc930b01a2165c0c581891a5a102465a41898b76185c31d88691076219c426927724ea1d8469385ed0d5e296c69282f71a4505ae004816b184610245fd416b8c2e18ec434883b10ce21340b540e185f61df491280e108fd05ae004927724ea2fb405c8c1d0a923a420a2c77d268a03842c3410fa50e33ba077c8e715ed038e5ff8bfd10ea3032057cc9526ae3292046c86b237221a41f1886722be07540ad818324d206ac9644023805e05fc0178023015e019c9a680e3151a10e453f829900ce02bc01780090c6a288c0ad877d0119038e004817f149d03861e38222815f008c03382cd0c6a00241a4408184462932011cddb004600bc040806702fe2a02046c17b04463f6a040c0230102019c54f843926be2a3a040c00900ce294a011c02f011a008c033808123ca22a420e81db080e48dc53f4023804602366ed80af011a00bc033910b1042219c8af92c505322a52057c08d03b600bc03380af23ca22a420e897d246e2892057c06710421cca046c02f0012019c04680af1bb62962057c3c70c2e489420e86b4811b019c3be80090c2e18d41118a1f02b6023452c91e511862942046c8850d6a294420e914c8103019c4108366809b4b1467c402380ce008a014c821080e0bb47ed40238012101c527400980520234161808d01020f9405780f5011a079c01180290102002402686330a3234446be85c510c21d042d4854310d221ac42e8d7709ea038c37c901d1a7211241fc40af8126023401480810012013428c83e513ee05aa046c0af009a14640048d991aa502066cc80230012013428c8d8102fe3442011cd99004602bc02680090a32354c01487bf0a3201340048c7d009a002428c80af1aa61d3c69c886110e6469c435885d063e35da011c5190052013405780091b320382004c0810012008c0f386330e8216a4764844d07f5008e01480810586008a027c0cb1f35008e01180290102013428c804f008245e45b680d105260e32027c023221602043a080290012013430b851922f22db406880b90822013c2a4838d04de0ba40378c5303ce1134549917901a221a441d88671896024c2ec83f718ee0c544f88144809f35c42a1911f05d231d2011c0810052013428c808d009d002604080290586008c07a808103ce013401486330c2e1464049818d0c7a219c4348c4b10761d0400485d30c4616a427d9179089a2db40688a9301720cf42bf8493220e03bc8f48d6681df18cc004802301ea02040268519031a1d0431180290ba6120431a856103ce16a427d85810c2e18f4435885d10d220ec6b48d711a16170c05d80e30a223d6437c870f03724cc439484d11b710026011804d01ea14640c686170c7a21cc8d388671896020401481a30c6a45e42268b6d01a202e40fe826f021e15840658fa70312148c3ac80ef28120ddc24589e308223424004874f1a6103be28c804d16da185c31e8873234e02e4014917901a2043c17480ee831302e428c8d69033635c2077c51918e5008e04080290586008a071c5190d0a065a011c081005206440498741004602043a0809303ce013401486330c2e146402785a901c613ec5508aa527f2219c62589ef22f102369ee88ce8047004401180ee810302bc02680290c2e1464387808d279a21a40408d4f0b0233ec6a585490176065c37c8b15076e319a040c189015e013428c80811d923532040c0af009a146430b808d279a21a489c8db719f6158c0c4886b10ba20ec433870f0b8a27344e889cf139600a43128543010e34840e386fd0df6352c8e484970ae24c542f881d903ae23643598080838f17144118c66831302bc02685190c2e4f34435885d0e1e00a46a481890b0233ec2428c66832f174c1278877029e124c94a4189811a02bc02685191a92185c9e6886b038e353c6a5884118cd0236057804d0a3227340148617152e013c0c489d1032208344e687dd101a0e6c2e986230b021c3c6a481971a9a4fe429f82fd10ce21a458a8d4b023a312c41d86f9097a124c43b404f809e078c046804d0a3221f454186e30d1d078e057804d005214643858d4f19f614bc5088d20839b535c541408da7ba00a2027c02903c60b0c01481e3177a1d040f3804d0322146404981f90bb229dc8bc844d009e0fdc1fc8a6102de023418a82b7058e27c445581cc83f31d3c014804d0a324f741338a910e02442c0fc886a83c702bc02680290322185c28c89d10e16353c10687dd14ee352410c80e90406182c0f1920b1a96))))) (q (q (q (ReplayFast.packedGroup 6 0x2de4429816b1165058e0b18b6c82db083c02f416796ee2db40408b691bca2ae42e3849910d646e438b408796e628dc5bb854308ba059c59d816d16f2504c43392011896213404388050e26214c21385ed0e6a2dac0f3844d0a3e03442908595074e5082043ca3716ee2dcc2a1941310ce21340b68b79010e37c45b5408796e605b45bc8a3716ee059c59d8b690a86504c43991a710d621743a180d1010e2dbc8188172810f067422e815d0fd2246c48b808716ce1c3c1d98e39001e06fa0b8d2b916d105b651b8b7316ee059c6cc8b3a82cf21246a88c0f0d5e2de4212842116d2112c5b5414d801e017a04fc22b0411003e04f8b77146e003c0a6858104550536107808115722da418e8b70801f027c5bb85c5146e2d9c5b8910310d621748dc800f041e020455c8b690c564f1c80e814f1aae2dba007c09f16ee28dc5b8910310d621745b38b6d0456059ca168917029a1d0c00780ec82cf06445b385c512362da480e86f90946093c0b681bb02e20de40d5409f8c66159428c800916da083c04f8ca30c460e0421b93b10e824e4c1fc860f09ea03c4a028f150ad249ea04fc6330aca027c2e88167033a32f4004851916da266c4ce84f3230d059e04f80090a322db41078af514f600246598cdf0176059a116c29b07f9059e66f861d0ba2059c3118709029e22bc43b87c9107a124c0f885ef0a2d027e004851916da083c57a8a7b19ae01dc04f8384843314649af8b6c813f0f0465981730d3e027a0ecc81b103e312c8ad9414837f00bc5b6851916e905e60c28343065e4d5476241499aea14645e240ef8a322f02019c9a90a32247200cc96d0a32243a002c00509721984331866513e200cc38e86cb1305001600285810c46174c330800f0032503c18540198cca1984019879704c61c74331800f0e82053422384b7097e1b643494005832a1c743f28149037e00cc38e86650cc6065400c8453056a1b7c36e8cb703ae03bc0024019803205e20a4c1bf00661c74330800f032a174c2c083c5043211bc0a492ed03b2494a10cc3c5032a0d120a4c46f0292494a0e3c411080a102c5ce41bf85fa00ca08ecbdd0a322ce2019c71d0cc2003c0ca85d30b021594251811d04c60e5c1ca81bf197a3f842db8033097e071c1f48382838f199433185d30c4615947b092ad10fe15fc3a5816d23d506fe38e819504c60e541cb944f02e63ab418883e91fd1047613184a30ba6188c10c811d038e511c91a81bf09d215fa0e3c6610cc619942518219001e05cc75683111fd2029c0a6844705b24514064411d8946188c08e81731d5a367495681c6823b188c08e94468433003c2b285d3032a32f438e85b7097e08b433286630c461d2c10c92ad0152488c2bf4219801e15942e98195197a3f84116874b0946188c10c811d188508b6311824f226621fa10cc5d30aca06541f384f50e3a19943318cbd0b6e183c18584bf0162488a0ebc3eb0ef6089a007c171049e1d3431185d327864e840078529196e047e36f9062801f00440098171049e0964311822d0aca06542e981d7049a117c1e293c327423c7c0078581023e440410c42598e7a361a10ccfe704b20984133411f8c4606540eb83c5045a490c08f800596da00140b98b7716e22de41328b6e823f16040b88623032a075c1e29243045a15942e9824d08be4f0c9d08f1f1d3a004483186cb04c2099c7f3837b06fa08640f383ef044e047c171426796a62e245c58b8316fe2e04132c6150a8a131a130c5190822314c68480bf1d863dcc1448fb6849b188c0ca81d7078a0e6c0b8824f0df2188c2e993c3274208b412682610dba3ab2130ce4b1bd20ac4126c62f0c6218b4002832116e22de45bb86150e1e2c5210cc623001a174c2bf848d03d61d040ca85650b5219ac1f385068407019c06540a585423d042b88f8281130abc1548feb0ae242c2040d35d078a0f041cd80810c6a47940fe80a50012185c2b3808927022ac2052d35d078a47940fe808116f22dac55c9273167602941098656814b07f48f28b7926ba0f1455c808116d649cc59d819d0c660f045b38655005e45f4387891b122e05cc1cd8a3700ea1df4052809916de3bcc2a5869f090a0cfc3c940a5814a15942e88cbd0cd507f6040935d07820bec3be917d02c903be80d82a9054a3d748c0900c811303bc567408180ce10cc31a808907824dac7889137058e0b241c9808108664a3c1e0830d06de46f4780913710620654126866a811307f43be829905f645f406587410866117431a847f269e418c9d88223073628dc5b3805f157205cc5b883f90c661d0c2d480750c2a152429391ff011107f6004863503f30a641a441ef9e9e0aac7a541d78ba6075a0f1c45d0fd2379402f41db85720adc1c941d995120e520ebc17125e505163b98144838f1d3443f41c380f22bfa0dccfef066a0cdc1938fdc8107053c0f7808282c324f40118a1a81fb186c6db8161226903e6a3c80f901fa040c79d41ab86820c6c156419b8db61a1a030c06105c1065e41192fd2255063630a86b4831315cc5af416ba2b6504a0a2c73d12bd04c603a813110a616e459a88b10c461c248dc87af22fd043e2e2810f203904c6429813111610386855827d21f500a637780291da60a3c805407380e62d8a069c0e101a63fcc13a404d809a2d8a087d2c31141038e7968f210ae2) (ReplayFast.packedGroup 6 0x25606e80951276376c39e899f1216249c0f080930cd21b0c04e812f28a6034429b941310ce457c0fa810f031626fa087d033221a26ea06ed419012502566ed851901ba27b2043c5190a5600244a885bf012a105c046808681bb1464049848d0922123c3b786e110f2279c19180870f3a278206cc4370651025647a851911c1021e45e851911a101f620489da80bf1b040974057888e3c4201ac22f04660dc2016c70f240d003e016851916da376c016851916da003c02b8529006a328c676805f19660e8c218830515ea14bc0df86230b2601f41c084e508fa0954180832b086a097203ec3a3250e139423e889706560cbc720872b04ee05ca02fc0570a5233b43878035194600b402f81bf0aaa05ca02fc05f00ae00d42948ca3005a0e0428c858716d9017e02b852900fa017c57a407d80ae00d42948ca3070207ac4cd899d0299017e294802d001e07cc28c8b6d0346019c111400f80ae00d4016851916da017c2948cb319462fe40ce838103c6003c8ea405f80ae00d4016851916da14a46518bf90a5e06fc0078623070237942c84057806a00b428c8b6d0012008c040805f17d62fa4311840717da1d0402b810e80bf00b428c8b6d010200d402f8c9500fa101c653407d8a322db401186230b8a40e4435885d269a1d0465a870f02e617141db80570e59017e01685c5207221ac42e886722be14645b68023006a10e496286231bb6329466183070e82015e37c825e806b14a401a8325005a14645b6805700fa32cc57a85cd075a017c5fc81d51bb633b493985850fe211f439b815110220c2202fc0350a5201f4659805715ea00b428c808700be14645b691ef19da2bd41d6817303ca29ec09885871981021e016851916da0614388899b133a1c2400781731012335c220833909ad003e016851916da084c007407d80ae00b4043851916da008c0048145012a2b3c5fd845b00fa2fb204ac51916da008c0a2886110ce457c2e28e0f258a01f46614087805a015c004851916da008c01a8ae717d625f40a28cb506e601f63a0918680af14a401a802d0a322db402b8cb30b02008a02bc02d0a322db41e385290b02008c0b983ab0efa019c66f80cb10c629ea01ac219005b021c01a8057005a2cec2948416805b021c02b8b6d005a01f45b4841f16d61074073842716f2079c3a286bf259501f6043911b010e015c5b6802d16d6108c5bc80e70d7e115a01ac02d083a021c03e809516da03749f98034812b01f45bc802d010e109c214842316d22cec1608b6a80fb36b4016c02d00af019c043402d805a14a45bb402d805a18d45b6808700ae2dac03e8b7901b22cec20b808701ea07745b4891b122e02541d9869916cd025604386410d2a2dc404a8545011e2dba06cc08701b2446c5bc870f0d2e2ae48b583bd0b8a2da40bc8eef16e218549e6407d80ae2dac03e8b3b08a23c1a03ecb6d010e03d40ee944116d1015e0168b6d00ae2da404380f503ba2cec38883a70b8a059c5bc80d90d2e49dc35a864126622ae445886130cda06148dc91bf03620dd403e81ac80af00b45b680571572058c59d816716f20ffc17a8b670c2616040df4167810e244404a41639422021a02bc635010e068c20b8b3b047e2de40dd86b4805b18d45b6808702c62de40b381a30b8e1264433886910d621cc900885d23721f5420b83bd1676119c0b58b6b005a08fc5b4402da402171c312808701ea246448a81850c561c446ff910f0d9a37f43b283750cda015c01683e107be0ccc2b186130982215c5b7815309f646342818b7282d719141208b6906020614a0f416782c62de45b68ab902ce2cec04380f503ba05c20b3cc1b010d058e5b680870eae058c0b38b3b02d6036455c416b8b8e1264433886b10e6480442691b90faa05ac3af87610e761c4c5b5874f16d105ae043832502d62da488d927716d505ae2e38185074a441442984670362106440993c082cf18d4043841702c62db43278b6b010e246c48b8581037e184c2dd93570d322da20b1c70f16ce2db40b18b6907622ae45b886150eae021c74180d91675058e5b68b670c6a021c48d89170b8a1264435885d23560ecc998921916d61be40df911b05aa2cec20b814d800a19aa06cc20d0cad021e2948b77010e058c06c8b6901022db4113800f037e184c0c3940516f222545b540d98a522ddc06c8b3b08722de40b18ddb044d03660b18529001e036422e816c81b3058c2948b77001e06fc30980d916f222145b58087058608aa06cc52902c6021c0a6845d01b208aa0b1c16302d62de404381670e362cea0b3c16b16f2058c0438167089e2daa0b3ca370a522ddc1048b690b8a4b148af886702cd08260b58b7902c61c64043416b8a522ddc51b816b167610e45b4808116da10a42c493b682d714a45bb816b16d202043f48b6d16d622540ddc61516e105ae2948b770b8a021c51b80f11c422dac42988b322b6059e7558b7082c714a45bb85c5010e28dc5b885492796219c426816316da02045b4816716f2214c21c8b6b1676079c90e416782c61ddc5b641638a522ddc51b8b710a9217149e588730faa1dbc5bc91ab16d6058c9fd8b3a82c74e54043c52916e628dc5bb808716da02040b18b3b181e376c01a414d829a2db20b1ca3716e62ddc2a1808702c50536107814c82c72ddc5b6808116d2246c0b38b6b02c6)) (q (ReplayFast.packedGroup 6 0x12542a380770c960ef412b82d3170a22c45a48df105b22e8c3a78b9482a71254132405d80ba0a440a942d5892a2f22148c77b0abe32dc507851908ba333c31b84a101da1c0c30190f70a7219345a4415380ba1dec28c845d0e0e1c3c2b78a1d0b9a18dc0a9887d09421dec22e86370e02146452184950522168c16a8643235a28f4171c401001d0b5652190f70a72291439782cc8523290c24a880106be29140d2800f055e0b6a0a9c45d0c6e1c043108519143a173c26c8a3480bb054c02e81f30a321dec2af8cb7141e2b24562845d0c6e1284561849521ee14e43268ac682a701740f98519143a054c51e873b03c210bc1ff8a390a32290c22e858109e221f43768a4482a714640a98a3903bf102c294415380ba146450e8a43085207cc3bd845d0c5a188431b858109e2057c25085290e0221f406584950dbe43c475282d480bb1dec22e941124e61be402e91b50e15017638784291d02225c7388695077a060c3dc93b305a601bc83a82e508ba1dec0f981a3247a310431485190abe1b9c3578ab3116222cc24e8291195e1f2c255848900ba132c0ef855b125a054c5dd42dd801e0bac16dc6df21a50b6621389650d9d0b56067816885a7060c2148e8129590b4616885eb0bd21612168c6290e26215474742cd8d8209ca0a8c431075a0c140a842c59ad214645dc42c182262e92153c0f5040a1464313429f877e119a147c28f1e350a061408f08852b0a6c013426b8d16178a102c5830c09080642f8204820314b4299820105bd03fe07f813d04d60402149cbad175628fc8db8b588523060c2e693770f9504060808ec683cb1b040f285530ef609ca147c30d05bd099e51f8bad17562d6403c83b4821303fc001810104ce3b1a07fc0ff02110a1e1e9830d07a10a16639854718e90a0e155908685030aac7764275855642120f2c281015a003c07582b704ea0a742a986c101e20b2c142828304421e042a686e70d4a18849ff81e505bd0a0e06581ef85060abc0f742858aea08742784281856e1b040568280850707bc158900285030a743bd8553196e153437387410c42228c34d4277a1e643c478e83ed1f5109d6056829d0aa61b04165877b10021d0431094730eaa167c8ae83c884e714cc298859f24fd09be0048b5884d7099c1b5813c84cf0dac34142658a7243da06ec51901ba2d8a0e3c1c7045e10242008b7e84c334dc0048b8e84bf2aa40048a3e84bb3d64158900884b321f45508495154508b6020887d0a9214f46c94101820203ec75d40ff81fe08b2084ce23021219fa12ac2272019093628c8a1c84831abc256423f80122dfa119c6c1203d08be5be851919f508b61b58e2301ee3e52104d115041108663a081e704a60d3c3aa421383ce11349b842099b162eca0fed0c11f5e0a9c84441f582960b8a0d2c539092a18642b185bd225e20e441e91fd0d2206942f241e5a3660d2c23d41e3a1be0b6a000c00105420a9471a41db8efa418a0dfc6710b3a088a0ddc77d001e02dc0d3d06303271df40c9419b8336029605282af05423ae20cdc1a7055e0aa40cd41a784e60a847c081a71e8106c65138adb00f22c620d6cf0305523b0a0c9c2fb011302248b4800d2302064a0cdd0af034e3faa052c0a51d75064e007829d02d102961548efe81134d0c8be836501120d1c21a91a915a502268ba916506ca118c0079169001a012414e802f011211cc2fa82a9202e3f4c2b8901881131a0404480a5031d03663a080d882a349cc0ea81830b9a1c3c31483ad086216149438e8f26664d442f487390e6e225c0a888550e5a1cc433684648027004c116417980261d8a0b9c01305b1055e009815682e3004c0c9416d80261a620b5c01305e1059e009880282c7004c1d04161802651720a6c0130cbd051600984b6827f004c4f841338026223a098c01309e504be009866a804f004c013412184f63d7a087c28704e23dda07ed063001d03b66138519168d03765aa81dd1671031e0638b59073e2e3a063c3af073a2d5205acfbb1f5e15c47a4409da0ca0ac47c44093858e04ca019d0b5055e3e1a00dc01b0126006c01980958816003a049c9291352021e208800e80fb08e411a80219ec2003a00dc01b00fa08e411a823b010e11c42348021066a0c9c83c4087801e08e411a81e9046a08ec2368086803708e411d83f300fa003c00d84111249006e00d807c810f1d341a0407d816a269400784091239017e0518c0080472df45bf88d7170d0086a06800e803710140074013891e024c96a80130042031c00d80930922123c011800f053a4aaca7181db0496009636d90628047004c01080c7001e008c0cd816880471b2c36f812e8037006c28c805f05fe025400980230a5625444fc89ed0c2e218441085c502fe10e4434808713a226ac4df9139061a0f0c8b482d08047006c02f82ff012a00bc0b0802300ce00944e3895b03aa003c0498491091e237405c80fd136a027429a83c1001e10ec915807c813b0f044ad80d110f610ec91789da804b256c2978c6b250e26d44ed87b9256a0b34481401b80be0bfc04a8013004a008400d893d1c66242c49d809d001e07f421c8922813b027445e892b01461fe4357812f02420e4a04ec4392216248c43980810faa24ac214809c80bf024c2a9805e813b52244894095812a199c334813f0026009433480ed0725) (q (ReplayFast.packedGroup 6 0x114014847f08f608741e7406f801e006c07a80b900ee0712032c18703d100a617d8066802b45f400a806705f6003c3be81e8802b019c03780450052005445480ae8053019c047917d08d611a414b80ba802b019c047917d00ea005416486c70d961b14032863e802b019c047917d002a1b7423a86d5003603d405d865d005102ee0f7800e802b006c033800f011e45f403a804501763fa414e82fb002a02b40f1847f1686070404440bb8036019c007808f22fa01d402280f501760acc1638dbf03820364065808981123db206cc0f516861b5c27081088177019c047917d00ea02ec0e0847301a502ee6df8066811f019c17d808e815f31745eb8c510872317a047c067011e1df49a281b50495023e033800f011e0a5c0ed408fa44a019a044c2e901123d8c1448eba81130ac47e280f71dcd01d6033806f003603d403a83491fd101d6033819305f6006c07a806f001e088c0f7406f80de1df4033406f80de4a2c033406f80ce1df4033820f008a0bec22081ce808b019c007801b01ea0114319808104a22e2405c84091a060a6406c87430fd21d045838c5d01a20ba403a810b0f5646e4057802f0aca188c0df404580ce01bc3c0801b01ea0bec21d847f08f605dc065863703760224022802100ee07940e28b5280ef003c00d82e91d7601d40e1406f80ce003c00d80f501022e2420481f91a05019e00b8d0900ce005c037877b1a1d01be00b806f047e3002037c01716fe005c047806f01a23874683801b220621cc8d385490176006c00b800f2292314a037c1f30036440c43991a70a9218d407a801716fe089c05d867924660bbc0868afd0302053c03781c90bb201dc683408f8036440c43380171a1613745bf4067802e342400b8b7f0036019c6878009017603d411380f507ad019e00b8b7f0036342405d80670aa61b0465b854d1a1a341c2c7854709dd019e31b80171a1634245bf8d0700ce023c2b78c00811f006c00b92f700ef01e46294067802e341c6858b7f0036342405d80f515fa01dc2de85771a19017e35e81788037005c033808f1a1e006c0a88b7f0012017a047c01b06fe054200dc00f00ce044c00b8b7f1a1e00241128d09002e019c5bf886110d62174434883b0b8a0024600861702a2006c05f8303038e267c688843919e2111c0ca8c53011e0e6c1a29417025d023e387814f0b8a4cc439886f90d2a1a7c1278d071a1a023c2b892051a15044e00b806716fe05442af8ccf04361dec31b8d090b6a193468384a10226054c685418789fe05a2033c06702a3005c5418151149e061c51c800f25ea1024540418782a2293c54580091471054600b8a831bb6005c541822f151637d4511818714fe2a344638151147108be0c38a7f08722a320c3c0171506061c0408a8a830f28e431b8a85002e2a0c6fa8a23150e1df400780bf0196297404c807b1d8503c6098875481d3109c233881b103e21348ad8023a23a201200bc51900d6005c59e801b08ba4ae45bd80e91712058c4cf802281d301ac22e9461030d01ae28c8017167a2e2c214845d00d62e2402e8b8301ea13c429486a7170901ae28c8b8b0a32005c59e85890852003c5388b52802f146400b8b7b01d21dec5c48d99171601ac55d85c71dde32e431d40e98a3203a407884d5171503c628c80f117122e0c30a85c5002e2dec0358abb1dde18ea074c45d01d101ae03593dd08ba061e171822e81e3333c03540e9838e003a035c519147201ac5c48b83001e0bac28c801716f6440c908886710e6034442687d51b322e2c213885308ce2df48bc948c80d7146451c800f0a322e0c22e806b1e261dec31b80f080d711740e340178a32005c95c8b8a802f114c28c806b171218dc3bd805d17022e0c04880f5157600ec00b814100ee3b0c05e800e80d714640ce845d0c6a03a4035815d16f901ae28c806b170a46ac29d8b8281d314640358b85142228e42a180e90a32061c5c140e988ba03a20c3c7430baa003a074d1ab045d01ae2298519030e2e2c074806b171103a63bd809103f501ae28c8ec91702114c0358a391d36219c426845d280a37c4117406b81d23c5403541fb8ef6154c65b803a82230b4c12b82d30c6e14645db805d0a8200ec07a845d0ade03b421480d703f61ea4329811085a700ec2eb863705b20b4c28c845d05aa0b1216cc03b0bae14645e082d38aa62002168c6df02bd0b360c582d0834b172c0d240138472004a0d5c325035508ce17e8232854f019c9a3429184761bc40974035806a1192132cdad085905ce223817284af017407a877b0a7a003c06582eb017a3ed436f8f9a81e303d41538099001e032c38a403b807601742a980f50ef611740af805b8aa603c4166403b84ae017407a851908ba016c110803b158a099455a403b8c6e017428c803b176e120c5a3403b8c6e01743bd845d00761c0c132c52908521a9a01dc53d20861464a128bf50076180c81f405b8a32016c132829105c62afa148c6370a32128414882e317410a4602e877b0a32536407a849500ee026479042658a320b8c5d2405b8a32079c1328ac90b9a016a132c2570c6e01743bd851904ca2b1456184a1092a0b740a942658b82079c02dc3bd0e1e017407a877b0c5a1884294874101960bac3aa86f9229e10741fc83f709ea4574307805b20c5095e31b805d0a322ee45e48bc1158e) (ReplayFast.packedGroup 6 0x167c4c1401f8dba0bf417d801f00b20ad4018809105a100c6172800f05fa007c036805903ca011403a82fb0062088436f825c8063016401882b50022067476b927b0f1501d629b8cb70a3201d431b8111094242241588fae80b301b428c8031003e0bf400782e5008a1b2c36f8cb71b7a09cc02c8075979a292c29e8bc680db00c400f82fd001e0bec03a858d00da022436586df013a36f4139851d154a35c42a38637058901b617d82fd003e02bc03a800f01760acc2c6806c8177298431b8284815f0bec17e800f00ea163436f8fb480eb00c400f82fd001e0bec5ac8a3f175a02f403a82b300db1b6403640758d961b7c6de82730cf900c617e800f05f600c42c68075013f28fc05e8bac80eb0bec17e800f003e00c42c682b70dbe32dc17280450bee016631b84a1022207f2022d285002100c615b8045001d007e36f86d905fa003c17d93ef056a0adc159801f006201b415880591f8e100407d870b201a147c1f5406d9f6e3dcc1388f7a80b30ac47e380fb04be0952018d08d05623ed200fc2fb05fa1b7c00793ef056e0ad401881c5003e410a018c51908022d8c5ab851f07d600c412e40118216004436e8059001e01b4a4181c127cd01b617d801107961b7c36586d90dba016417e800f00da08d48b2916906aa0d1c1d484f9001a326404f829d00ea0af415d827704160e4204fd371056a094a036c2fb00220f2c02c85810dbe1b2c36c86dd05fa003c9f78239056a0adc159866f013e2ef48bc874100da05140b780530942075c2ec884a80db01b425f85b1025e058416b409f853a003405884a9041613e41c8827680eb13e40d680691f723ed47d78f7b1f6e134c24f40698552430c1f690c080b30bec1e88010803f0bf417d81b514c100761428a6080230bf400782fb003a08ec11b801f002208d411c8059018a00643ae8f6501ee26f41b486d9212d01660648058803b01a417e801d01961b7c36e82fd001e0bec04f82b7056a1d0417e82fb0176079c0db851f09ea01d204fc05922fa02ec0c88218803b1b7c36c801d0a3201a417e800f05f6032c132809f22ca520c8b484f9001a0a7406c84012961027e02c82b51f3a0ac483d401d803a01a417e800f05f6031c04f8637013208140658ebd0dbe1634133409f85fa003c17d86dd0db21b7c085809f29064a74057829d056a0c5a04fc1bf09f2459405782b5056e027c2d1883282170bf406540c780d20bf417d86dd0dbe02ee0af850e803b1b7417e8069018e0bec00e810b0a1e02ec0c8410b80d2003c17e80cb05f608240d4822702160ad41d48391205d06a600782fd01960bec12f8009175a02f47d24191889a4eaa00ec00f05fa032c03480c705f61b7c00e80af22fa45a4a41816f03a2089c0c88219227e0a4c0048208803b0bf403480c705f60ad415b801d0a3e143a00ec6d905660adc15a82b9001e0bec14e800d003a45a40d48755038e08a40b081f50b4e169434941a98e9609a40d5835d0029031e3bd85d70dbe2002034c2fd05f608043ae806914c2031c3bd85d70c4220040608c750aa617245ac81a7835231da063c2fb18c231ec0e1811d087231f4041c6bf02f101a61d582fb001e0bf406380150eba08042c082e5152234d42df8b8f0172072469b826100d2089c608947d0bb2442c1818873029e469c1eb81cb01061b4c37285b301a214cc0d341c9971e2a443bd8621018213c46988c11035234ca063c411018d071611381c384de31ea0dfc2051e3106ee221834c836b13ac63d41b18256032a0d3c6ff1a6506960d281b082ef05dc15782b11c69069630f84ed18d104065318bdf01ae3202040c1010102376c5184081943a146451481a5143e069c51780811131069e50e851900ee28a20d2c1a5144e287428c800914524bd451741a5801e102450e4101849a28a2033c6370e022a8c51f88cf0c42032c2c6840908222a5c0338def236a21f425082590df205840ad81a51e8a470c55283510a6e1eb427886b9097604020d0c1e10e7617cc8c2402f805e353a0cdc02f164e146456440bb856e45e202cc059055202ea019c2a90065064e15781a0830f06841508f8280df01bc7c3417ba3e20a7405681fe81fb064c17d877d040603f20bbcdd5055637320b2c16505620abc83441659f1e0aac7b34151856241b2090c2ab1ed1027604e82a9054a3dba08ace4905563a22089c3611fe20052087c363055a0052086c4d3099e3eb2085d01505523d4a07bc0f705620aa405d827b209503de02c810f0241036685e82a9054a3e8c8c0907e8177416c1588f80815f4fb485f40899e660a9479840778f0201dc99582fb001e02243c086212366064c0b2408f8d3e3c32044c07706ca0dfc08a80cb01121b7c0104089898a15d4310878105f613d423f8e430e9602c419d4077843e003c06582fb0f02069a03ac62106762002037c2a11f2d01667c082a51ecd01169f68f8c8053005c5bf401b805e343200ad17d003603d4065806700b2006c00a804524b600a407a80211c8602b483b80d480b3011400a8067001e006c07a821d042e11bc065805900420794165807700ea156436b808900de2d4a03bd29d1c8501d6033804508de006c07a80cb00b20084165810880b3006c07a801500ce003c065804508d611bc10e840302f6092c00680431c8610d40cd80591575011603380150f02)))) (q (q (ReplayFast.packedGroup 6 0x7607e801c817f03f401c851900be298456e85d718ea18843bd86490182154c0d38bdc80bf03f401c85190c42017c56e877b2511017e07e80390a3231d431081a3199e2f740ea86370abe1dec9248c73196e16e463c815b092a222405f852880732d743bd8038809f003c3a7840b16a500e601c805f16c900e607e875716b200e407e8b5912ca013c29440bd890e4f3c01d404f81ea004405e804e80bf03f45ae863716b60064893816302f2017c37c818916c104567f4880b1c41018607e8060822305ec3638110822717f40f3814a822303f422c86ab0ed9043e07e83d0818b03f411281ee813703f407a822b0135030e214858908cd02ee07e8b550a323182057c0fd0411018e07e8bb30eae445c07380af0e86018c00740af81fa2ecc1d383bd0d1a2844565406381fa2f4c5d9868d084e02bc03185e101fa0f545d993dd053e2b2a057c0fd17660b9c5b1406b8a320b9c5b180fd05ce146420b80f503e62d9448780dd081601ac2c0816d16c22f9c02a4075881600a2031c0fd0852119c663858903161a32030cd6d00122eaa02acc670a322d5a01ec029002e002468740398a3201745b2403781fa418c0f480a71fd24d2c01c80150196033405080b30096034c01b855f0b5a079437384f90d5e02bc6398c7518f212b463b40378072418c0f480b301a6032c00a80fd007a04a408c8036807b027483181e9014e033402580b30dce053427c86c100a900de83181e90166029c066804b0196005409c86c90056409200ac0150dae05340f486c50072418c7f480a701fa032c05080b301a600dc3a9803d06fe1944422811707a2228c033403d83d203f48318fe900721b1436b814d0196029c05080b301a600dc3a987410472367408a809d007a051c0af849b0d124b5402ad16d020a14645ae403d9fd203141f4823314ad00de3a08f250286044c93683e922da0b8408b903a802b07a483180a7006e005401e80a106c500f683181e91fd200dc00a80391cee09b406586c501fa011c03a83e905c206bc08b8150806f418c0f48fe90e821b1436b8039014e367419280bb04fe03141f480a105c2043c14891530ea6126c0308565196e295c06980eb006d00e683181e91fd208e405380fd00721a2c0af812f002a051c18c86f107960284156403983d20b2483186e700724ab42ae81108073418c0f482c90dce054c163802b21a6391c83990db00723c3c33b803d018619ec86684d1066a4e6201cc1e9058e0b2483180a71b3a434c7238e8920e63f2c86d867700c619ec787828909a20154350803901423fb2015c2ab21123bcc847909100563f1a0afc12f014216ba0a9c1250cb9018635d849b04d601820a8d03b0de5053662390d6828f00548be80bb871e011c7f34077a1a60a848604071a1ae0a84861404380ee02eca0c87750c6e1c040a38519008601c4364815e828f290c45d8a4502c605e4120887c80e301dc03888cf02f102ee0388519017505163b8814c808f0d64023874d20c5016602c82ab055e3daa081c22703dd011e02383590e9a07a2023c0472349011684682a5218500de01b804514ca152c64540e384b6038c08180b4827b168497841118096139a085d0c9054242ea082c50b0a321112080c2af1f6d03de86982af1f5d03863ae947c81b32b745ee8c7d18f60f6463040c985460a72037c2df1e3500ce019806e818f031c15782a92025031e7a682a11e9d031630686010c0e17f41f7814a81270acc04940bb80ba292a057c519141e32dc01d81e509422f445df8bc702a62f3204fc51b14c1004e0f3844d0462004c1fc409d98f614645b140918a0e183a02cc1511f29015e02b887d00e22aa455588cf147e010c30b8a5505ea2a5c02c84391522001600281eb025d015e02b8a8300e22aa48858869227236dc51f405780e22aa42dd86131556015c54893570121015e02c80711552184c5558057152e0bd4048c04314a9015e51f807115520f0c5de88cf0012089c048816f08360a5402b4091861a0f0c2538447275101c6038809110f901c60218a55155601c45489287112e18dc0f68aa080e32a8c02c8195155628fc30d85630086295431488cf00e213c455284fd034205c454b407180e228fa048c059147e1604038ca8300d31044294405980b2010e021825f0a5218dc3bd809101960964a194043947e0734021825e80b32954555870f01023a6454b8a3f00b22aa421c8679208e2a440688a8300d221f4207806680b32aac38780590a5101a60c1856d165e1434909841d0df20e6c0a34067802205ca021c5cf0e1223dc43b8175008501663bd806680a3102400740438c6e129201bc3f1008a151453440318326061a00fc04300a1004600f86df0db21b74008823522fa1b2c947812f00622004007801f22d200348b286df0db2520c27c8011230245f436586dd05fa0bec01b80591f6a43dc87d806909a20ad415b82b3053a0a3c2988fd101c21d0c080405985f6003c17e801f22ca1b7436c86df2302520c01b84f9002245dc8be809d1f6e0434022807104fa0f0c7bd82b300b1027603483ed020a0acc85390f902fa3fe201bc13d035a3c847958ec3056e163401b8eca8123163404f40898dd6137c08e401f8216007a03ac1b906b60052036c7410539016617e800f05f608142058401002a015c0d24045990a19d463f40318b42) (q (ReplayFast.packedGroup 6 0x2f43a0808300ae004400e802300a20f0c05f804e8047020c02b8519149217145258a3b074e003c01c80e8803b020c02b85191492171405e8a4b0102008ca4d80e10fd2003c226821314763774213801d068e0aac80341178106015c04a8016817b045c04180570a32292c2118a49031a290a041c145017a020a0a2cd9901c2146452481dd0ede1cf49408a3a8287027c28c8b48820f434426790d4810f2b1428c808681f70f740a180fb020e3f2a0a1c2431fa103f607e81ba807b03f401e410381fa040a082c0fd0209050607e82f280af03f402b402981fa00a2096c0fd040104ae07e828681db03f4076412781fa178208ec0fd0291045e07e870a81c303f438340dd81fa176a06dc0fd0b19036607e86e881af03f491e40d181fa04b2060c0fd249102fe07e8226817b03f446740bb81fa089205cc0fd1ae1028e07e8d30813f03f4614409d81fa35ea04cc0fd1a69023607e8d7e811303f44f5408781fa2c8a03ac0fd175901a607e8c2c80b7154c02d85f927fe01a436a86c50a9a1a92039d0f1099e43ca02dc0fd0aa601a436a86490b3e016c96a80da80d31dec008936280cb18fc00c4061857e104a00ac6d50029017e2dd925880bb09e4145909a80ab45a4006829d02d21b6c36a801e80a3079c0d9403b8076013609393be80774094821812b1eb900e61738018806b03f405140138d3e0062002c03b000a115400980050a322efca308038802700d40268621002600143bd80bc806b001431a8054802700d400980fd006a0014028822101ea0172028c0fd000a1c0c01a851900762e7c10d805103be00a2028c0fd0e02001421485190a520bac0de8b91088e0f0c00c80111085004e002851900762e7c108801280770b8c002403580aa0012009c0050c5a079c3a0803b0ef607ec2948cb70b5237bc27a86df00c9001607e8bab000a004c0348d068027003c07e8bab00be2a84009870303aa01cc2c08d6b00a235bc4ef808d1a92018469792870f8a16fc16685850e721cdc99984310c360c9405c81f102aa03f42df801901c2065c37e803480c32ef42c0800f088e0f0c0ca80b90022006425083450836032c174816102d605bc0c74013800a0184654801280c303f45d580871a0d004e07e8bab1642001403a808d1a92004c8da874f1ad61be49758d2e80bf03f4002805f199e309202fc005054e01ca028c0fd000a2eac4ef814500a23522002c0fd13be01340308703000a34bc21c80831add001607e804d1756185c0308703000a352417a92b91add001602f80fd032a0014683830d13be0222002c0fd009a2eac030870313be411c0bf8b21000a35aa046c0fd00a22eaa009c8f70e8205d400940758ef6017a039c05f0ef603f44ef805f00e635240a28d6f0e1e1d043108bab16421d5437c80751ad6257c6838159280d01d607e8e3f239501ce07e805f16422eac9398d6f0ee203f439e9281224e34bc37c8407075a472c683895f1ad5017e07e8061044a2c8407e8bab009a018438180fd0afa21ac8dc818301462a847038c7280ab00e428c8b9f1be222cc8ad8519009a171460c404f8022067a01cc03903e6267c0274039933e03f402685190072290438185c5089a147c068800f05d61c8c5db404f81fa00e428c804d00aa1c0c52085890852522400c4039807213dc07e80f50a3201344978703082e07745c8816d00ea003a01cc0fd009a171428c8039009e01543878bb725c2219c9ee911b042648040ae915917220c040c0842706e9015628c8bbe809f14645df80fd009a1c0c2148589003229c4007404d81fa36246b6403981fa0b12011c0fd045500761d280e8803303f400e80390a32017c00c8055232e2d9200ec0fd00721464011801900aa007404e910b07fe2d842c08016804703f401c8519156e017c5b2801900aa465c07e801d013a171c01c85190c7618545ae40198072146402f801d0032013407e80230072146402f8b65003202ec213800f003a02748bc93dd0586034451a8b5f05d6150c0ec875d08cd008e07e80390a32017c5b2801901761c4c213801d013a2adc03985c7030a0e9422681e726e20c041ba880f237e456c4588022803303f401c851900be2d9400e809d00322adc027949b0239013e07e8ad4803303f4223800f0072007400c804f0816005c18683c3222205b49d4841b0266089c0b784a6809f00e428c804e80bf03f401c801925721d740b1801d013a162c2e287570c7621cc3ea8167083a119c00782eb080244b406e403981fa00e402f899f18cd017e07e803916b200740e1809d10c2219c8af8bdd258a4ae405d403981fa00e456e801d03862f7404e8c7d087202ec0ca8b5910c221a489c861705ea319c00c805f18f236dc0b88c5281134a3c215812e80bf03f400e81c317ba02745ac861718fa0bd46338439017600e456e8019000900e607e801d03862f745ac809d0346171c0c1857d12fa105c9ba886914c2314c1f1808d18f200e406c8089001e02e4a0d814f0e12118c8b294da807303f42e3857d14c2023463c867901ae31dc4be841d10d603f436186230e7a091ca4885a1115e318200ec0fd0072146400e8c77017e18dc63985cb00be068c04c8a610af231d404f861d0b7a1ab463c84930b9e21dc384814107a60fd475e401d81fa00e428c805f0c6e007405f81a3013229842bc85530005) (ReplayFast.packedGroup 6 0x3c1400a84cf218d009e7d08f9f099e3af200bc0030d8a0044003807d02f21b5c36a8001001200dc0b4948322ca45f43b3813501ee37bc3a082c701ce0b2c3aa80bb02c2238c35180051c2201cc0138495002e047403a80ed01b2383c051402789923f240a04015a67e01748644013853600a40134007a302004400a80038002004c094812300064ab4025828d000e16ac25c8389001204c4486401f89f2001400f802d01063c2a016c4cd09a63c2200fc4f9005e0012001c0010026048c0948011230213e40028003005a007c2678f0d05563bc200fc28321a1000e27c800500060a0426982750105000e26684d10005004e008801320c61b6c00880130042418c00f80051eda01642668035006604d41638050806b02040908f9280670044009803320c61d340cc8f6d006a1c9c0b2403580220084756800902ee418c3a4814b00020704062812b042500ce00880130ef6418a00fc55d003e00440098021026a00ae1638064803f0044009802100123ab40bb90630e92052c14d807d0002046c04580850266183c70e85068027007c01980050022004c01540338066004c0024033800a00cc8b280110002191ca418035055e00be86a802f1e1900d6011810d1d8100ce00080110066520c002917b0db604d416380e70176006432d81f7055e0e6c0838e78805f133c868402b8202436200fc55d003d00a6068856b019208c2000c029005600fc06691a5230200440048311000202a43a481e8805700a405b8011001200bc002802b014e0a747de80a11bf20dfc09b8037006a1d34093814301da2abc73e84c8805f00a4008802f009603342ae80de805f00a40088f7d00561b5c09c82c72302006436a80d2805700a48c0802a805b422c15590d48057004410340298022031c01480110056520c09d8043003200b436b81f6805b00241b28b0a80571d9c014c01103dd007e00f9168803700742a0854700b603bc05c40098c4600a400486210bf21d443a9801b003a032c015800500220074a158537005a153ca41917701c608b2016c169059e03ea015c54b0a8e047200dc02b000a18840148751003617e4004801102d2188ca1585370bfa45f4a4187671c7604d493680e70596019c0399111023a03b406c84310e4100ae01487510036002400881690ea6188ca1582350a6e45f402a948300c2013c16b813e805300443a88036801300a400480b70ea200b40159483023d00b63a88029001202dc311942b023d00ae00482af0ea200a416d86d700120abc3a98751005202dc31086230056437478790d909a200142ae91cd003a036c3c7809b0ae20914812402b8dbe00a60048751055e004486b4009805200240158751005900ae06581b102321d4408a918103d1002601480cb001200ac3a8802d025206c40178df9006d00be31192e3019601dc01a80dc805b00b48c08044805b02cc6fc8f29029a423415986d9047a0062015c75100520044065802d005604940598070805b188c124402b8052004406580090c42188c01580491bf203340388551025200d403484c901da21b404f402b819605340f481190dae0194164802b007500a600880290c461d447da90630dae50ac7db8faf0aba001426894831d8500a600e87511f360ba400c40098012007406582eb00221d447cd40239f563afc7d884f900450026004801b8ea200448c080368013004403e803d0c4218443118519005a00bc31c8867109a00247ac803500221464311855d0aae001400d804100522f446f88fbd1749010628c8bc71be23ef45d04029a5b615ec0a786f90125006e26480ed1cfa2d22004c6110a3200bc00d8009029e017c01480050bfe131c00c402f802201f431085190c462f3c0178b4d015e00f40358bd3002e06f47c88447173100f63b78fb50d9205e2017c62100c636645e940298022157400c82e71f29002600d814f0c42188c30885fd00122f3c26d863d10d646e4014820d03361824762807f172d00a631086230036053c00484db01761324205840100522e94311893709b618845e780f503ba05b45cb40098a32023400492390991006e3108623012a006c017851900120232017c01b041a188c04a80410c4218442fe85fb179e136c31e886910760044017804d02d2044423085150bbe2f42017c6210c22188c5e7863d09b608340cd876f17a2225420582c1007a3bbc3a78b968037188c04a87530c4202ec264801b0c46136c0178401174900be3118621179e136c07a81dd172e51045e8806b0186102c1cd91ed0051006e31184c90c42184428c81d5011a18f4433915f081200bc208801b242a188c04484c90c42050404c93b902cd02563a980110127188c3a89063285602d2040c2af056241aa039c0731e39019e26181050a720202016c5c50b7e2f3a00bc51900ce2d3c2118b41024e1a74309890925fe1c3c2df802d002e0c3400c815707761aec38e826308561cc42d9873e80cf146420e870d0ce610a45e98067012a00a2033d10b10ce457c8de830d02ae4dc4947842b03a64b3c0334083a19e134486a4081813a14645e54061826a0b3c3734051826a001c36380ad01d601b43a6875109ea014409a80ad053a01f409e8061025e0b5c37b917d07de015e756860e80a345ec032404f8b4216c46f0404381260b1c06a801c80734f7c096402389a2001200ec043022e))) (q (ReplayFast.packedGroup 4 0x4c02c802100120a6c75681770e8200040028007022606dc04840058c6e006c00240138016004401240078016004400081028007000400e8011000600dc36a86db001600840158108800745f400380010022000c3bd86db0016459400e84f9003e0bac15780fd0045002e00080ca8007000406582350012000c0978007000200740089165001613e402784b90d921a4c0b482c701f1002e0038001003a0044002801905d201e40474007846a000400e801100121b5436b917d230245a407f800b001a000c097813f000a001c1a7816905961d9c109806f27fe03ca003c001003a0044004875500da006403c80a48007198438280f08003000c36286d5000e00040088009002e18b410a821b0c6e030402d86a50b361a2c009811b2906025c010840d0e8d004e00b86370002086c00186d5042a035c25086d70012228c0028019000e004409a8015015a0a7403680130d35005601880a500f6066c24a80868027000c36b8009002e18dc352868b0002086c36a821501ae128400280c1000e00448da8013004200c40528365069e133c01c810a8027005c02d80090022000c36b8007026a000410d86d5042a03043a080ab0a0e46d402386370d4a1a2c2d1859b01ae12844378005003218b403e80cf24fa0394009839900a604b40878027055e) (q (ReplayFast.packedGroup 1 0x4400580012906418a000c00500020a74058800d1e36004400580090e9245a40bb8056800b002c0088005004100060008005a906000a000c0110016) (ReplayFast.packedGroup 0 0xf0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38046 : (runProg 6 (evenMask 217) (s38046,get4 s38046 0) p38046).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5950 := (m.poolC false [63] [40, 46] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [40] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 57] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [15, 27] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6345 := (m.poolC false [17, 63] [40] 0 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [27, 33] [40] 0 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h16 h30 h60 h64 h78 h84 h87 h118 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u117 := (R u126 (R u120 (R u118 Z2762 118) 120) 126)
  have u114 := (R u126 (R u120 (R u118 Z2771 118) 120) 126)
  have u102 := (R u126 (R u120 (R u118 Z2774 118) 120) 126)
  have u86 := (R u126 (R u120 (R u118 Z2775 118) 120) 126)
  have u56 := (R u120 Z2840 120)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s38046 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3555,(R Z7294 u16 16),(R u1 Z3 1)⟩,⟨Z758,Z4604,Z758,Z758⟩,⟨(R u30 Z1521 30),Z5237,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u109 Z2321 109),Z6152,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z165,Z3795,Z7451,Z165⟩,⟨Z1001,Z4827,Z1001,Z1001⟩,⟨Z1676,(R Z5383 u84 84),Z1676,Z1676⟩,⟨(R u49 Z2588 49),Z6472,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z363,Z4100,Z363,Z363⟩,⟨Z1254,(R Z4983 u102 102),Z1254,Z1254⟩,⟨(R u45 Z1899 45),Z5602,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R Z2971 u62 62),Z6812,(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨Z512,(R Z4325 u86 86),Z512,Z512⟩,⟨Z1390,(R Z5118 u78 78),Z1390,Z1390⟩,⟨Z2204,Z5778,Z2204,Z2204⟩,⟨(R u120 Z3310 120),Z6961,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3619,(R Z7337 u16 16),(R u65 Z30 65)⟩,⟨(R Z824 u78 78),(R Z4736 u86 86),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1575,Z5263,Z1575,Z1575⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z6256 u16 16),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨(R u1 Z206 1),Z3863,Z7525,(R u1 Z206 1)⟩,⟨(R u30 Z1097 30),Z4859,(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨(R (R Z1778 u102 102) u114 114),(R Z5437 u86 86),(R (R Z1778 u102 102) u114 114),(R (R Z1778 u102 102) u114 114)⟩,⟨(R Z2651 u56 56),(R Z6628 u64 64),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z388,(R Z4142 u78 78),Z388,Z388⟩,⟨Z1305,Z5012,Z1305,Z1305⟩,⟨Z2018,Z5653,Z2018,Z2018⟩,⟨(R u60 Z3054 60),(R Z6868 u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z559,(R Z4368 u86 86),Z559,Z559⟩,⟨Z1416,(R (R Z5140 u78 78) u102 102),Z1416,Z1416⟩,⟨(R u107 Z2229 107),Z5972,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3357,Z6995,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3680,(R Z7383 u16 16),(R u65 Z63 65)⟩,⟨Z904,(R Z4759 u78 78),Z904,Z904⟩,⟨(R u87 Z1606 87),(R (R Z5316 u84 84) u86 86),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨Z2477,Z6332,Z2477,Z2477⟩⟩,⟨⟨Z268,(R Z3988 u84 84),(R Z7617 u64 64),Z268⟩,⟨(R u87 Z1182 87),(R Z4911 u78 78),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1833,(R Z5459 u86 86),Z1833,Z1833⟩,⟨(R u120 (R u87 Z2823 87) 120),Z6726,(R u120 (R u87 Z2823 87) 120),(R u120 (R u87 Z2823 87) 120)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4193 u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u30 Z1325 30),(R Z5062 u78 78),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2056,(R Z5681 u102 102),Z2056,Z2056⟩,⟨(R u126 (R u109 Z3141 109) 126),Z6904,(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨Z608,(R Z4484 u102 102),Z608,Z608⟩,⟨Z1440,(R (R Z5165 u78 78) u102 102),Z1440,Z1440⟩,⟨(R u43 Z2246 43),(R Z6028 u64 64),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3437,(R (R Z7067 u16 16) u64 64),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3739,Z7417,(R u65 Z115 65)⟩,⟨(R u87 Z979 87),(R Z4789 u84 84),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u30 Z1627 30),(R Z5353 u84 84),(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u113 Z2512 113),Z6410,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z330,(R Z4052 u78 78),(R Z7732 u64 64),Z330⟩,⟨(R u87 Z1199 87),(R Z4946 u84 84),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z1870,(R (R Z5487 u86 86) u102 102),Z1870,Z1870⟩,⟨(R u120 Z2883 120),(R (R Z6778 u16 16) u64 64),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z478,(R (R Z4254 u84 84) u86 86),Z478,Z478⟩,⟨(R Z1358 u94 94),(R (R Z5082 u78 78) u84 84),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R Z2097 u102 102),Z5738,(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨(R Z3236 u64 64),Z6933,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u45 Z634 45),Z4556,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u30 Z1473 30),(R Z5201 u84 84),(R u30 Z1473 30),(R u30 Z1473 30)⟩,⟨(R u45 Z2300 45),Z6084,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3495,Z7196,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3572,(R Z7301 u16 16),(R u1 Z18 1)⟩,⟨Z775,(R Z4628 u102 102),Z775,Z775⟩,⟨(R u30 Z1527 30),Z5241,(R u30 Z1527 30),(R u30 Z1527 30)⟩,⟨(R u109 Z2325 109),Z6176,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z178,Z3823,(R Z7473 u64 64),Z178⟩,⟨Z1005,Z4832,Z1005,Z1005⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5391 u84 84) u102 102),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2604 113),(R Z6490 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z372,(R Z4122 u78 78),Z372,Z372⟩,⟨Z1279,Z4990,Z1279,Z1279⟩,⟨Z1950,(R Z5609 u102 102),Z1950,Z1950⟩,⟨(R u126 Z2991 126),Z6822,(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨(R u43 Z528 43),(R Z4332 u86 86),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1397,(R Z5122 u78 78),Z1397,Z1397⟩,⟨(R u43 Z2213 43),Z5806,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3323,Z6968,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z35,Z3639,(R Z7345 u16 16),Z35⟩,⟨Z828,Z4741,Z828,Z828⟩,⟨Z1582,Z5270,Z1582,Z1582⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z6290 u16 16) u64 64),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3875,Z7552,(R u65 Z227 65)⟩,⟨(R u30 Z1103 30),Z4863,(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨(R (R Z1782 u102 102) u114 114),(R Z5444 u86 86),(R (R Z1782 u102 102) u114 114),(R (R Z1782 u102 102) u114 114)⟩,⟨(R u49 Z2693 49),(R Z6669 u64 64),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z394,(R Z4150 u78 78),Z394,Z394⟩,⟨Z1309,Z5016,Z1309,Z1309⟩,⟨Z2032,Z5657,Z2032,Z2032⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z6873 u64 64),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R Z586 u16 16),Z4430,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1421,(R Z5147 u78 78),Z1421,Z1421⟩,⟨(R u107 Z2234 107),Z5984,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3392,(R Z7015 u64 64),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3707,(R (R Z7397 u16 16) u64 64),(R u65 Z67 65)⟩,⟨Z908,(R Z4763 u78 78),Z908,Z908⟩,⟨Z1610,(R (R Z5320 u84 84) u86 86),Z1610,Z1610⟩,⟨Z2482,(R Z6346 u64 64),Z2482,Z2482⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4000,Z7646,(R (R Z296 u86 86) u102 102)⟩,⟨(R u87 Z1187 87),(R Z4915 u78 78),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1843,(R Z5466 u86 86),Z1843,Z1843⟩,⟨(R u120 (R u118 Z2869 118) 120),Z6742,(R u120 (R u118 Z2869 118) 120),(R u120 (R u118 Z2869 118) 120)⟩⟩,⟨⟨(R u65 Z440 65),Z4204,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1336,(R Z5066 u78 78),Z1336,Z1336⟩,⟨Z2064,Z5708,Z2064,Z2064⟩,⟨(R u126 (R u118 Z3186 118) 126),(R Z6916 u64 64),(R u126 (R u118 Z3186 118) 126),(R u126 (R u118 Z3186 118) 126)⟩⟩,⟨⟨Z613,Z4512,Z613,Z613⟩,⟨(R Z1460 u84 84),(R Z5172 u78 78),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u60 (R u43 Z2250 43) 60),(R Z6037 u16 16),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨Z3454,Z7112,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3759,Z7424,(R u65 Z128 65)⟩,⟨(R Z986 u84 84),(R Z4794 u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1656,(R Z5364 u84 84),Z1656,Z1656⟩,⟨(R u113 Z2520 113),Z6426,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z335,(R Z4064 u86 86),Z7754,Z335⟩,⟨Z1213,(R Z4955 u86 86),Z1213,Z1213⟩,⟨Z1879,(R Z5494 u86 86),Z1879,Z1879⟩,⟨Z2893,Z6783,Z2893,Z2893⟩⟩,⟨⟨Z485,(R Z4268 u84 84),Z485,Z485⟩,⟨Z1362,(R (R Z5090 u78 78) u86 86),Z1362,Z1362⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5754,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z3261,Z6939,Z3261,Z3261⟩⟩,⟨⟨(R u109 Z663 109),Z4564,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1503,(R Z5209 u86 86),Z1503,Z1503⟩,⟨(R u45 Z2307 45),(R Z6100 u64 64),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3501,Z7203,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3598,(R (R Z7319 u16 16) u64 64),(R u65 Z22 65)⟩,⟨Z810,Z4656,Z810,Z810⟩,⟨(R u30 Z1536 30),Z5248,(R u30 Z1536 30),(R u30 Z1536 30)⟩,⟨Z2329,Z6204,Z2329,Z2329⟩⟩,⟨⟨(R Z188 u84 84),Z3847,(R Z7487 u64 64),(R Z188 u84 84)⟩,⟨Z1009,Z4839,Z1009,Z1009⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5403 u84 84),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2617 113),Z6548,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4127 u78 78) u84 84),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1284,(R Z4994 u102 102),Z1284,Z1284⟩,⟨Z1965,Z5616,Z1965,Z1965⟩,⟨(R u60 (R u43 Z3009 43) 60),Z6833,(R u60 (R u43 Z3009 43) 60),(R u60 (R u43 Z3009 43) 60)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4344 u86 86),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1408,(R Z5129 u78 78),Z1408,Z1408⟩,⟨(R u43 Z2221 43),(R Z5827 u102 102),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z3328,Z6974,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3653,(R Z7355 u16 16),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4750,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1591,Z5279,Z1591,Z1591⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6298,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R u65 Z237 65),Z3883,Z7571,(R u65 Z237 65)⟩,⟨(R u30 Z1112 30),Z4889,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R u43 Z1793 43),(R Z5448 u86 86),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨Z2801,Z6713,Z2801,Z2801⟩⟩,⟨⟨Z399,(R Z4156 u78 78),Z399,Z399⟩,⟨Z1316,Z5028,Z1316,Z1316⟩,⟨Z2046,(R Z5664 u102 102),Z2046,Z2046⟩,⟨(R (R u60 Z3077 60) u64 64),Z6886,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R Z590 u16 16),Z4444,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1425,(R Z5151 u78 78),Z1425,Z1425⟩,⟨(R u107 Z2238 107),Z6000,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3412,Z7022,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3715,Z7405,(R u65 Z71 65)⟩,⟨(R (R Z933 u84 84) u114 114),Z4772,(R (R Z933 u84 84) u114 114),(R (R Z933 u84 84) u114 114)⟩,⟨Z1614,(R Z5340 u84 84),Z1614,Z1614⟩,⟨Z2486,Z6356,Z2486,Z2486⟩⟩,⟨⟨Z300,Z4012,Z7668,Z300⟩,⟨(R u87 Z1191 87),Z4924,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1853,(R (R Z5473 u86 86) u102 102),Z1853,Z1853⟩,⟨(R u120 Z2874 120),(R Z6763 u64 64),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z460,Z4216,Z460,Z460⟩,⟨Z1343,(R (R (R Z5073 u78 78) u84 84) u86 86),Z1343,Z1343⟩,⟨Z2082,Z5712,Z2082,Z2082⟩,⟨(R u126 (R u118 Z3198 118) 126),(R Z6921 u16 16),(R u126 (R u118 Z3198 118) 126),(R u126 (R u118 Z3198 118) 126)⟩⟩,⟨⟨Z617,Z4516,Z617,Z617⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z5182 u78 78),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u107 Z2270 107),Z6050,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3463,(R Z7162 u64 64),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z148,Z3763,Z7432,Z148⟩,⟨Z993,(R Z4803 u86 86),Z993,Z993⟩,⟨Z1660,(R Z5372 u84 84),Z1660,Z1660⟩,⟨(R u49 Z2526 49),Z6440,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u87 Z346 87),Z4081,(R Z7802 u64 64),(R u87 Z346 87)⟩,⟨(R (R Z1223 u23 23) u56 56),(R Z4959 u86 86),(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨Z1885,Z5588,Z1885,Z1885⟩,⟨(R u113 Z2928 113),Z6788,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z500,(R (R Z4284 u84 84) u102 102),Z500,Z500⟩,⟨Z1381,(R (R (R Z5094 u78 78) u86 86) u102 102),Z1381,Z1381⟩,⟨Z2175,(R Z5761 u102 102),Z2175,Z2175⟩,⟨(R u126 Z3293 126),Z6944,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R Z693 u16 16),Z4570,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1510,(R Z5213 u86 86),Z1510,Z1510⟩,⟨(R u45 Z2311 45),Z6116,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3519,Z7246,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3613,(R Z7330 u16 16),(R u65 Z26 65)⟩,⟨Z820,Z4692,Z820,Z820⟩,⟨(R (R u30 Z1544 30) u62 62),Z5257,(R (R u30 Z1544 30) u62 62),(R (R u30 Z1544 30) u62 62)⟩,⟨(R u45 Z2334 45),(R Z6242 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R Z192 u84 84),Z3859,Z7502,(R Z192 u84 84)⟩,⟨(R Z1065 u23 23),Z4850,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1754,(R Z5433 u86 86),Z1754,Z1754⟩,⟨(R u60 Z2637 60),(R Z6568 u64 64),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨Z383,(R (R Z4131 u78 78) u86 86),Z383,Z383⟩,⟨Z1293,Z5003,Z1293,Z1293⟩,⟨(R Z1969 u54 54),(R Z5631 u102 102),(R Z1969 u54 54),(R Z1969 u54 54)⟩,⟨(R u107 Z3042 107),(R Z6847 u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4348 u86 86),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1412,(R Z5133 u78 78),Z1412,Z1412⟩,⟨(R u43 Z2225 43),Z5953,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3351,Z6980,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3671,(R Z7374 u16 16),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4755 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1602,Z5302,Z1602,Z1602⟩,⟨(R Z2457 u16 16),Z6312,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z261,Z3976,(R Z7577 u64 64),Z261⟩,⟨(R u87 Z1178 87),(R (R Z4906 u78 78) u86 86),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u107 Z1818 107),(R Z5455 u86 86),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u120 Z2819 120),Z6718,(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z404,(R Z4168 u78 78),Z404,Z404⟩,⟨(R u30 Z1320 30),(R (R Z5057 u78 78) u84 84),(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨Z2050,Z5671,Z2050,Z2050⟩,⟨(R u45 Z3119 45),Z6895,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z602,Z4470,Z602,Z602⟩,⟨(R u60 Z1429 60),(R Z5158 u78 78),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2242,Z6007,Z2242,Z2242⟩,⟨Z3432,(R Z7035 u64 64),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3721,Z7412,(R u1 Z92 1)⟩,⟨(R Z958 u23 23),Z4783,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u87 Z1618 87),(R Z5345 u84 84),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u49 Z2495 49),(R Z6400 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z315,Z4026,(R Z7681 u64 64),Z315⟩,⟨(R u87 Z1195 87),(R Z4940 u84 84),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z1861,(R Z5480 u86 86),Z1861,Z1861⟩,⟨(R u120 (R u118 Z2879 118) 120),(R Z6771 u16 16),(R u120 (R u118 Z2879 118) 120),(R u120 (R u118 Z2879 118) 120)⟩⟩,⟨⟨Z471,Z4232,Z471,Z471⟩,⟨Z1353,(R (R Z5078 u78 78) u84 84),Z1353,Z1353⟩,⟨(R u120 Z2092 120),Z5724,(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨Z3229,(R Z6926 u16 16),Z3229,Z3229⟩⟩,⟨⟨(R u45 Z627 45),Z4532,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u30 Z1468 30),(R Z5196 u84 84),(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u107 Z2277 107),Z6064,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3488,(R Z7182 u16 16),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z160,Z3771,(R Z7443 u64 64),Z160⟩,⟨Z997,(R Z4807 u86 86),Z997,Z997⟩,⟨(R Z1672 u94 94),(R Z5376 u84 84),(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨Z2575,Z6450,Z2575,Z2575⟩⟩,⟨⟨Z356,Z4087,(R Z7826 u64 64),Z356⟩,⟨(R u87 Z1235 87),Z4979,(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z1889,Z5597,Z1889,Z1889⟩,⟨Z2946,Z6800,Z2946,Z2946⟩⟩,⟨⟨(R Z507 u78 78),(R Z4318 u86 86),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1385,(R (R Z5101 u78 78) u86 86),Z1385,Z1385⟩,⟨Z2197,Z5768,Z2197,Z2197⟩,⟨Z3300,Z6954,Z3300,Z3300⟩⟩,⟨⟨(R Z748 u16 16),Z4588,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1516 u94 94),(R Z5217 u86 86),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2315 109),Z6128,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3547,(R Z7277 u64 64),Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3557,(R Z7295 u16 16),(R u1 Z5 1)⟩,⟨Z772,Z4620,Z772,Z772⟩,⟨(R u30 Z1522 30),Z5238,(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u109 Z2322 109),Z6164,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z172,Z3799,(R Z7452 u64 64),Z172⟩,⟨Z1002,Z4828,Z1002,Z1002⟩,⟨(R Z1677 u94 94),(R Z5384 u84 84),(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨(R u49 Z2591 49),Z6476,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z365,Z4104,Z365,Z365⟩,⟨Z1255,Z4984,Z1255,Z1255⟩,⟨(R u45 Z1905 45),Z5603,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u126 Z2978 126),(R Z6817 u64 64),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4326 u86 86),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1391,(R (R Z5119 u78 78) u102 102),Z1391,Z1391⟩,⟨Z2205,Z5782,Z2205,Z2205⟩,⟨Z3318,Z6964,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3620,(R Z7338 u16 16),(R u65 Z31 65)⟩,⟨(R Z825 u78 78),Z4738,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1576,Z5267,Z1576,Z1576⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z6264 u16 16),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨(R u65 Z221 65),Z3864,Z7526,(R u65 Z221 65)⟩,⟨Z1098,(R Z4860 u102 102),Z1098,Z1098⟩,⟨(R Z1779 u102 102),(R Z5438 u86 86),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u120 Z2660 120),Z6648,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z390,(R Z4144 u78 78),Z390,Z390⟩,⟨Z1306,(R Z5013 u102 102),Z1306,Z1306⟩,⟨Z2020,Z5654,Z2020,Z2020⟩,⟨(R u60 Z3056 60),Z6869,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z565,Z4424,Z565,Z565⟩,⟨(R u60 Z1417 60),(R Z5141 u78 78),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u107 Z2230 107),Z5976,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3359,Z6996,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3683,(R (R Z7387 u16 16) u64 64),(R u65 Z64 65)⟩,⟨Z905,(R (R Z4760 u78 78) u102 102),Z905,Z905⟩,⟨(R u87 Z1607 87),(R (R Z5317 u84 84) u86 86),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨Z2479,Z6340,Z2479,Z2479⟩⟩,⟨⟨Z269,(R Z3990 u86 86),(R Z7622 u64 64),Z269⟩,⟨(R u87 Z1183 87),(R Z4912 u78 78),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1837,(R Z5463 u86 86),Z1837,Z1837⟩,⟨(R u87 Z2833 87),(R Z6730 u64 64),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4194 u86 86),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u30 Z1326 30),(R Z5063 u78 78),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2058,Z5693,Z2058,Z2058⟩,⟨(R u109 Z3143 109),Z6905,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z610,Z4488,Z610,Z610⟩,⟨Z1442,(R (R Z5166 u78 78) u102 102),Z1442,Z1442⟩,⟨(R u43 Z2247 43),Z6032,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3439,Z7069,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3741,Z7418,(R u65 Z116 65)⟩,⟨(R u87 Z980 87),(R Z4790 u84 84),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1630,(R Z5354 u84 84),Z1630,Z1630⟩,⟨(R u113 Z2513 113),Z6418,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z331,Z4056,Z7742,Z331⟩,⟨(R u87 Z1200 87),(R Z4947 u84 84),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z1873,(R Z5488 u86 86),Z1873,Z1873⟩,⟨(R u120 Z2884 120),Z6779,(R u120 Z2884 120),(R u120 Z2884 120)⟩⟩,⟨⟨Z480,(R (R Z4255 u84 84) u86 86),Z480,Z480⟩,⟨(R Z1359 u94 94),(R (R Z5083 u78 78) u84 84),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5742,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z3237,Z6934,Z3237,Z3237⟩⟩,⟨⟨(R u109 Z657 109),(R Z4557 u102 102),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u30 Z1474 30),(R Z5202 u84 84),(R u30 Z1474 30),(R u30 Z1474 30)⟩,⟨(R u45 Z2301 45),Z6092,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3496,Z7197,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3574,(R Z7302 u16 16),(R u65 Z19 65)⟩,⟨Z776,(R Z4632 u102 102),Z776,Z776⟩,⟨(R u30 Z1530 30),Z5242,(R u30 Z1530 30),(R u30 Z1530 30)⟩,⟨(R u109 Z2326 109),Z6182,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z180,Z3830,Z7474,Z180⟩,⟨Z1006,Z4833,Z1006,Z1006⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5392 u84 84) u102 102),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2605 113),(R Z6492 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z374 u16 16),(R Z4124 u78 78),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1280,Z4991,Z1280,Z1280⟩,⟨Z1956,Z5610,Z1956,Z1956⟩,⟨(R (R Z2996 u114 114) u124 124),Z6823,(R (R Z2996 u114 114) u124 124),(R (R Z2996 u114 114) u124 124)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4336 u86 86),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1398,(R Z5126 u78 78),Z1398,Z1398⟩,⟨(R u43 Z2214 43),Z5810,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3324,Z6969,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3641,(R Z7347 u16 16),(R u1 Z36 1)⟩,⟨(R Z829 u78 78),(R Z4743 u102 102),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1584,Z5271,Z1584,Z1584⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z6291 u16 16) u64 64),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u65 Z231 65),Z3880,(R Z7556 u64 64),(R u65 Z231 65)⟩,⟨(R u30 Z1106 30),Z4867,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨Z1784,(R Z5445 u86 86),Z1784,Z1784⟩,⟨(R u49 Z2694 49),(R Z6672 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z395,(R Z4152 u78 78),Z395,Z395⟩,⟨(R u30 Z1312 30),Z5020,(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2038,Z5658,Z2038,Z2038⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z6877 u64 64),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R Z587 u16 16),Z4432,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u60 Z1422 60),(R Z5148 u78 78),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u107 Z2235 107),Z5989,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3394,Z7016,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3708,Z7398,(R u65 Z68 65)⟩,⟨(R (R Z930 u84 84) u86 86),(R Z4767 u78 78),(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,⟨Z1611,(R (R Z5321 u84 84) u86 86),Z1611,Z1611⟩,⟨Z2483,(R Z6348 u64 64),Z2483,Z2483⟩⟩,⟨⟨(R (R (R Z297 u78 78) u86 86) u102 102),Z4004,Z7647,(R (R (R Z297 u78 78) u86 86) u102 102)⟩,⟨(R u87 Z1188 87),(R Z4916 u78 78),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1847,(R Z5467 u86 86),Z1847,Z1847⟩,⟨(R u120 (R u118 Z2870 118) 120),(R Z6747 u64 64),(R u120 (R u118 Z2870 118) 120),(R u120 (R u118 Z2870 118) 120)⟩⟩,⟨⟨(R u65 Z446 65),Z4206,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1337,(R Z5067 u78 78),Z1337,Z1337⟩,⟨Z2067,(R Z5709 u102 102),Z2067,Z2067⟩,⟨(R u126 (R u118 Z3189 118) 126),(R Z6917 u16 16),(R u126 (R u118 Z3189 118) 126),(R u126 (R u118 Z3189 118) 126)⟩⟩,⟨⟨Z614,Z4513,Z614,Z614⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z5173 u78 78),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u43 Z2251 43),(R Z6040 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3458,(R Z7117 u64 64),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3760,Z7427,(R u65 Z130 65)⟩,⟨Z990,(R Z4800 u86 86),Z990,Z990⟩,⟨Z1657,(R Z5366 u84 84),Z1657,Z1657⟩,⟨(R (R (R u113 Z2521 113) u114 114) u117 117),Z6428,(R (R (R u113 Z2521 113) u114 114) u117 117),(R (R (R u113 Z2521 113) u114 114) u117 117)⟩⟩,⟨⟨(R u87 Z336 87),Z4072,Z7756,(R u87 Z336 87)⟩,⟨Z1215,(R Z4956 u86 86),Z1215,Z1215⟩,⟨Z1881,(R Z5498 u86 86),Z1881,Z1881⟩,⟨(R u49 Z2898 49),Z6785,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z488,(R Z4272 u84 84),Z488,Z488⟩,⟨Z1365,(R (R Z5091 u78 78) u86 86),Z1365,Z1365⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5755,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z3262,Z6940,Z3262,Z3262⟩⟩,⟨⟨(R u109 Z664 109),Z4566,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1506,(R Z5210 u86 86),Z1506,Z1506⟩,⟨(R u45 Z2308 45),Z6104,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3503,Z7215,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3599,(R Z7320 u16 16),(R u65 Z23 65)⟩,⟨Z811,Z4672,Z811,Z811⟩,⟨(R u30 Z1540 30),(R Z5250 u102 102),(R u30 Z1540 30),(R u30 Z1540 30)⟩,⟨(R u45 Z2330 45),(R Z6232 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z189,Z3848,(R Z7488 u64 64),Z189⟩,⟨Z1042,Z4843,Z1042,Z1042⟩,⟨Z1731,(R Z5407 u84 84),Z1731,Z1731⟩,⟨Z2626,Z6552,Z2626,Z2626⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4128 u78 78) u84 84),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1286,Z4996,Z1286,Z1286⟩,⟨(R Z1966 u54 54),Z5620,(R Z1966 u54 54),(R Z1966 u54 54)⟩,⟨(R u43 Z3018 43),Z6840,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4345 u86 86),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1409,(R (R Z5130 u78 78) u102 102),Z1409,Z1409⟩,⟨(R u43 Z2222 43),Z5838,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3335,Z6975,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3654,(R Z7356 u16 16),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4751 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1599,(R Z5286 u102 102),Z1599,Z1599⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6300,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3885,Z7572,(R u65 Z239 65)⟩,⟨(R u87 Z1175 87),Z4893,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u43 Z1802 43),(R Z5449 u86 86),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2804,(R Z6715 u16 16),Z2804,Z2804⟩⟩,⟨⟨Z400,(R (R Z4160 u78 78) u102 102),Z400,Z400⟩,⟨Z1317,(R Z5030 u102 102),Z1317,Z1317⟩,⟨Z2047,Z5665,Z2047,Z2047⟩,⟨(R (R u60 Z3078 60) u64 64),Z6888,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R Z591 u16 16),Z4448,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u60 Z1426 60),(R Z5152 u78 78),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u107 Z2239 107),Z6004,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3415,Z7025,Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z87,Z3716,Z7406,Z87⟩,⟨(R (R Z934 u86 86) u114 114),Z4773,(R (R Z934 u86 86) u114 114),(R (R Z934 u86 86) u114 114)⟩,⟨(R u87 Z1615 87),(R Z5342 u84 84),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u49 Z2490 49),Z6364,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z302,Z4016,(R Z7672 u64 64),Z302⟩,⟨(R u87 Z1192 87),Z4927,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z1856,(R Z5474 u86 86),Z1856,Z1856⟩,⟨(R u120 Z2875 120),(R Z6764 u16 16),(R u120 Z2875 120),(R u120 Z2875 120)⟩⟩,⟨⟨Z463,Z4220,Z463,Z463⟩,⟨Z1347,(R (R Z5075 u78 78) u84 84),Z1347,Z1347⟩,⟨(R u120 Z2083 120),Z5716,(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R u126 (R u118 Z3201 118) 126),(R Z6922 u16 16),(R u126 (R u118 Z3201 118) 126),(R u126 (R u118 Z3201 118) 126)⟩⟩,⟨⟨Z618,Z4520,Z618,Z618⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z5186 u78 78),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u107 Z2272 107),Z6052,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3464,(R Z7175 u16 16),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z154,Z3764,(R Z7433 u64 64),Z154⟩,⟨Z994,(R Z4804 u86 86),Z994,Z994⟩,⟨Z1668,(R Z5373 u84 84),Z1668,Z1668⟩,⟨(R u49 Z2530 49),Z6442,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z348,Z4083,(R Z7807 u64 64),Z348⟩,⟨(R (R Z1224 u23 23) u56 56),(R Z4960 u86 86),(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨Z1886,Z5589,Z1886,Z1886⟩,⟨(R u113 Z2934 113),(R Z6792 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z501,(R Z4288 u84 84),Z501,Z501⟩,⟨Z1382,(R (R Z5095 u78 78) u86 86),Z1382,Z1382⟩,⟨Z2176,(R Z5762 u102 102),Z2176,Z2176⟩,⟨(R u126 Z3294 126),(R Z6945 u64 64),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z724,Z4571,Z724,Z724⟩,⟨(R Z1513 u94 94),(R (R Z5214 u86 86) u102 102),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2312 45),Z6118,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3521,(R Z7247 u64 64),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3614,(R (R Z7331 u16 16) u64 64),(R u65 Z27 65)⟩,⟨Z821,Z4708,Z821,Z821⟩,⟨(R (R u30 Z1545 30) u62 62),Z5258,(R (R u30 Z1545 30) u62 62),(R (R u30 Z1545 30) u62 62)⟩,⟨(R u45 Z2336 45),(R Z6244 u16 16),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R Z193 u84 84),Z3860,Z7506,(R Z193 u84 84)⟩,⟨(R u87 Z1082 87),(R Z4851 u102 102),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1755,(R Z5434 u86 86),Z1755,Z1755⟩,⟨(R u60 Z2642 60),Z6608,(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨Z384,(R (R Z4132 u78 78) u86 86),Z384,Z384⟩,⟨Z1301,Z5006,Z1301,Z1301⟩,⟨Z1996,Z5638,Z1996,Z1996⟩,⟨(R u107 Z3044 107),Z6857,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4350 u86 86),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1413,(R Z5137 u78 78),Z1413,Z1413⟩,⟨(R u107 Z2226 107),Z5956,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3352,(R Z6981 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3672,(R (R Z7376 u16 16) u64 64),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4756 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u87 Z1603 87),Z5306,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6320,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z262,(R Z3978 u78 78),Z7591,Z262⟩,⟨(R u87 Z1179 87),(R Z4908 u78 78),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u107 Z1827 107),(R (R Z5456 u86 86) u102 102),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u120 (R u87 Z2820 87) 120),Z6719,(R u120 (R u87 Z2820 87) 120),(R u120 (R u87 Z2820 87) 120)⟩⟩,⟨⟨Z405,(R Z4172 u78 78),Z405,Z405⟩,⟨Z1321,(R (R Z5058 u78 78) u86 86),Z1321,Z1321⟩,⟨Z2051,(R Z5672 u102 102),Z2051,Z2051⟩,⟨(R u45 Z3121 45),(R Z6900 u64 64),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z603,Z4472,Z603,Z603⟩,⟨(R u60 Z1431 60),(R Z5159 u78 78),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u43 Z2243 43),Z6008,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3433,(R Z7036 u64 64),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3722,Z7413,(R u1 Z100 1)⟩,⟨(R Z959 u23 23),(R (R Z4784 u84 84) u86 86),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1621,(R Z5346 u84 84),Z1621,Z1621⟩,⟨(R u49 Z2496 49),Z6402,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z318,Z4028,(R Z7686 u64 64),Z318⟩,⟨(R u87 Z1196 87),(R Z4941 u84 84),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z1862,(R (R Z5481 u86 86) u102 102),Z1862,Z1862⟩,⟨(R u120 (R u118 Z2880 118) 120),(R Z6772 u16 16),(R u120 (R u118 Z2880 118) 120),(R u120 (R u118 Z2880 118) 120)⟩⟩,⟨⟨Z472,Z4236,Z472,Z472⟩,⟨(R Z1354 u94 94),(R (R Z5079 u78 78) u84 84),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2093,(R Z5726 u102 102),Z2093,Z2093⟩,⟨(R Z3232 u64 64),(R Z6930 u16 16),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u45 Z628 45),Z4536,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u30 Z1470 30),(R Z5197 u84 84),(R u30 Z1470 30),(R u30 Z1470 30)⟩,⟨(R Z2294 u124 124),Z6070,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3489,(R (R Z7187 u16 16) u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z161,Z3773,Z7445,Z161⟩,⟨Z998,(R Z4808 u86 86),Z998,Z998⟩,⟨(R Z1673 u94 94),(R Z5377 u84 84),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u49 Z2576 49),Z6454,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z357,Z4088,(R Z7836 u64 64),Z357⟩,⟨(R u120 (R u87 Z1236 87) 120),Z4980,(R u120 (R u87 Z1236 87) 120),(R u120 (R u87 Z1236 87) 120)⟩,⟨Z1890,Z5598,Z1890,Z1890⟩,⟨(R u60 Z2949 60),Z6801,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4320 u86 86),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1387,(R Z5115 u78 78),Z1387,Z1387⟩,⟨Z2201,Z5769,Z2201,Z2201⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z6958 u64 64),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4592 u102 102),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1517 u94 94),(R Z5221 u86 86),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2316 109),Z6132,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3550,(R Z7282 u64 64),Z3550,Z3550⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3559,(R Z7296 u16 16),(R u1 Z7 1)⟩,⟨Z773,(R Z4624 u102 102),Z773,Z773⟩,⟨(R u30 Z1524 30),(R Z5239 u102 102),(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨(R u109 Z2323 109),(R Z6168 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z174,Z3800,Z7468,Z174⟩,⟨Z1003,Z4829,Z1003,Z1003⟩,⟨Z1678,(R Z5385 u84 84),Z1678,Z1678⟩,⟨(R u113 Z2602 113),Z6484,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z366,Z4120,Z366,Z366⟩,⟨Z1275,Z4985,Z1275,Z1275⟩,⟨(R u109 Z1931 109),Z5607,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u126 Z2979 126),Z6819,(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4327 u86 86),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1394,(R Z5120 u78 78),Z1394,Z1394⟩,⟨Z2206,(R Z5790 u102 102),Z2206,Z2206⟩,⟨Z3319,Z6965,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3633,(R (R Z7342 u16 16) u64 64),(R u65 Z32 65)⟩,⟨(R Z826 u78 78),Z4739,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1578,Z5268,Z1578,Z1578⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6276 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u65 Z225 65),Z3866,(R Z7530 u64 64),(R u65 Z225 65)⟩,⟨(R u30 Z1100 30),Z4861,(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨(R (R Z1780 u102 102) u114 114),(R Z5442 u86 86),(R (R Z1780 u102 102) u114 114),(R (R Z1780 u102 102) u114 114)⟩,⟨(R (R (R Z2678 u84 84) u114 114) u124 124),(R Z6650 u64 64),(R (R (R Z2678 u84 84) u114 114) u124 124),(R (R (R Z2678 u84 84) u114 114) u124 124)⟩⟩,⟨⟨Z392,(R Z4146 u78 78),Z392,Z392⟩,⟨Z1307,Z5014,Z1307,Z1307⟩,⟨Z2021,(R Z5655 u102 102),Z2021,Z2021⟩,⟨(R u60 Z3061 60),Z6871,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z567,Z4426,Z567,Z567⟩,⟨Z1419,(R Z5142 u78 78),Z1419,Z1419⟩,⟨(R u107 Z2232 107),Z5978,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3375,(R Z7000 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3684,(R (R Z7391 u16 16) u64 64),(R u65 Z65 65)⟩,⟨Z906,(R Z4761 u78 78),Z906,Z906⟩,⟨Z1608,(R (R Z5318 u84 84) u86 86),Z1608,Z1608⟩,⟨Z2480,Z6344,Z2480,Z2480⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R Z3992 u86 86),Z7644,(R (R Z294 u78 78) u86 86)⟩,⟨(R u87 Z1185 87),(R (R Z4913 u78 78) u102 102),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1840,(R Z5464 u86 86),Z1840,Z1840⟩,⟨(R u120 (R u118 Z2867 118) 120),(R Z6732 u16 16),(R u120 (R u118 Z2867 118) 120),(R u120 (R u118 Z2867 118) 120)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4195 u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1327,(R Z5064 u78 78),Z1327,Z1327⟩,⟨Z2060,Z5697,Z2060,Z2060⟩,⟨(R u109 Z3147 109),Z6910,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z611,Z4492,Z611,Z611⟩,⟨Z1445,(R (R Z5167 u78 78) u102 102),Z1445,Z1445⟩,⟨(R u60 (R u43 Z2248 43) 60),Z6034,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨Z3451,Z7070,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3756,Z7420,(R u65 Z117 65)⟩,⟨(R u87 Z981 87),(R (R Z4791 u84 84) u102 102),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u30 Z1636 30),(R Z5362 u84 84),(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R u113 Z2514 113),Z6420,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u87 Z332 87),(R Z4060 u84 84),(R Z7747 u64 64),(R u87 Z332 87)⟩,⟨Z1201,(R Z4953 u86 86),Z1201,Z1201⟩,⟨Z1876,(R Z5489 u86 86),Z1876,Z1876⟩,⟨(R u120 Z2886 120),Z6780,(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨Z483,(R (R Z4256 u84 84) u86 86),Z483,Z483⟩,⟨Z1360,(R (R Z5087 u78 78) u84 84),Z1360,Z1360⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5746,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z3258,Z6935,Z3258,Z3258⟩⟩,⟨⟨(R u109 Z659 109),(R Z4558 u102 102),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u30 Z1475 30),(R Z5203 u84 84),(R u30 Z1475 30),(R u30 Z1475 30)⟩,⟨(R u45 Z2303 45),Z6096,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3498,Z7200,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3575,(R (R Z7306 u16 16) u64 64),(R u65 Z20 65)⟩,⟨Z808,(R Z4648 u102 102),Z808,Z808⟩,⟨(R u30 Z1531 30),Z5246,(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨(R u109 Z2327 109),Z6186,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z182,Z3843,(R Z7478 u64 64),Z182⟩,⟨Z1007,Z4837,Z1007,Z1007⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5398 u84 84),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2614 113),Z6540,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4125 u78 78) u84 84),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1281,Z4992,Z1281,Z1281⟩,⟨Z1961,Z5611,Z1961,Z1961⟩,⟨Z2999,Z6824,Z2999,Z2999⟩⟩,⟨⟨(R u43 Z532 43),(R (R Z4338 u86 86) u102 102),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1399,(R Z5127 u78 78),Z1399,Z1399⟩,⟨(R u43 Z2216 43),(R Z5817 u102 102),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3325,(R Z6970 u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3649,(R (R Z7352 u16 16) u64 64),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4745,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1585,Z5272,Z1585,Z1585⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z6292 u16 16) u64 64),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3881,(R Z7560 u64 64),(R u65 Z232 65)⟩,⟨Z1107,(R Z4868 u102 102),Z1107,Z1107⟩,⟨(R u43 Z1789 43),(R (R Z5446 u86 86) u102 102),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2700 49),(R Z6688 u64 64),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z396,(R Z4153 u78 78),Z396,Z396⟩,⟨(R u30 Z1313 30),Z5023,(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2043,Z5662,Z2043,Z2043⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z6883 u64 64),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R Z588 u16 16),Z4436,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u60 Z1423 60),(R (R Z5149 u78 78) u102 102),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u107 Z2236 107),Z5991,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3395,Z7017,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3710,Z7399,(R u65 Z69 65)⟩,⟨(R (R (R Z931 u84 84) u86 86) u114 114),(R Z4769 u86 86),(R (R (R Z931 u84 84) u86 86) u114 114),(R (R (R Z931 u84 84) u86 86) u114 114)⟩,⟨(R u87 Z1612 87),(R (R Z5322 u84 84) u86 86),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨Z2484,Z6350,Z2484,Z2484⟩⟩,⟨⟨(R (R (R Z298 u78 78) u86 86) u102 102),Z4008,(R Z7651 u64 64),(R (R (R Z298 u78 78) u86 86) u102 102)⟩,⟨(R u87 Z1189 87),(R Z4920 u78 78),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1849,(R Z5468 u86 86),Z1849,Z1849⟩,⟨(R u120 Z2871 120),Z6758,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z455,Z4208,Z455,Z455⟩,⟨Z1341,(R Z5068 u78 78),Z1341,Z1341⟩,⟨Z2080,Z5710,Z2080,Z2080⟩,⟨(R u126 (R u118 Z3195 118) 126),(R Z6919 u16 16),(R u126 (R u118 Z3195 118) 126),(R u126 (R u118 Z3195 118) 126)⟩⟩,⟨⟨Z615,Z4514,Z615,Z615⟩,⟨(R Z1462 u124 124),(R Z5177 u78 78),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u60 (R u43 Z2252 43) 60),Z6042,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨Z3460,Z7131,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z139,Z3761,Z7428,Z139⟩,⟨Z991,(R Z4801 u86 86),Z991,Z991⟩,⟨Z1658,(R Z5367 u84 84),Z1658,Z1658⟩,⟨(R u49 Z2524 49),Z6430,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u87 Z340 87),Z4076,(R Z7758 u64 64),(R u87 Z340 87)⟩,⟨Z1218,(R Z4957 u86 86),Z1218,Z1218⟩,⟨Z1883,(R Z5502 u86 86),Z1883,Z1883⟩,⟨(R u49 Z2902 49),Z6786,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z489,(R Z4274 u84 84),Z489,Z489⟩,⟨Z1366,(R (R Z5092 u78 78) u86 86),Z1366,Z1366⟩,⟨Z2155,Z5756,Z2155,Z2155⟩,⟨Z3263,Z6941,Z3263,Z3263⟩⟩,⟨⟨(R Z665 u78 78),Z4568,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1507,(R Z5211 u86 86),Z1507,Z1507⟩,⟨(R u45 Z2309 45),(R Z6108 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3506,(R Z7237 u64 64),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3601,(R Z7322 u16 16),(R u65 Z24 65)⟩,⟨Z812,Z4674,Z812,Z812⟩,⟨(R (R u30 Z1541 30) u62 62),Z5252,(R (R u30 Z1541 30) u62 62),(R (R u30 Z1541 30) u62 62)⟩,⟨(R u45 Z2331 45),(R Z6236 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R Z190 u84 84),Z3854,Z7489,(R Z190 u84 84)⟩,⟨(R Z1063 u23 23),Z4848,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1742,(R Z5431 u86 86),Z1742,Z1742⟩,⟨Z2628,Z6560,Z2628,Z2628⟩⟩,⟨⟨Z380,(R (R Z4129 u78 78) u86 86),Z380,Z380⟩,⟨Z1287,Z5001,Z1287,Z1287⟩,⟨(R Z1967 u54 54),Z5624,(R Z1967 u54 54),(R Z1967 u54 54)⟩,⟨(R u107 Z3037 107),Z6842,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4346 u86 86),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1410,(R Z5131 u78 78),Z1410,Z1410⟩,⟨(R u43 Z2223 43),Z5856,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3337,Z6976,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3656,(R Z7357 u16 16),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4752 u78 78) u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u87 Z1600 87),Z5292,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨Z2435,Z6302,Z2435,Z2435⟩⟩,⟨⟨Z244,Z3886,Z7573,Z244⟩,⟨(R u87 Z1176 87),(R Z4904 u78 78),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1807,(R Z5453 u86 86),Z1807,Z1807⟩,⟨(R (R Z2810 u23 23) u56 56),Z6716,(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨Z402,(R Z4164 u78 78),Z402,Z402⟩,⟨(R u30 Z1318 30),Z5042,(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z2048,Z5666,Z2048,Z2048⟩,⟨Z3105,Z6889,Z3105,Z3105⟩⟩,⟨⟨Z597,Z4452,Z597,Z597⟩,⟨Z1427,(R Z5156 u78 78),Z1427,Z1427⟩,⟨(R u107 Z2240 107),Z6005,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3417,(R Z7026 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3718,(R Z7410 u64 64),(R u1 Z89 1)⟩,⟨Z936,Z4774,Z936,Z936⟩,⟨(R u87 Z1616 87),(R Z5343 u84 84),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u49 Z2491 49),Z6372,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z305,(R Z4020 u102 102),Z7673,Z305⟩,⟨(R u87 Z1193 87),(R (R Z4937 u84 84) u86 86),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1858,(R Z5475 u86 86),Z1858,Z1858⟩,⟨(R u120 (R u118 Z2877 118) 120),(R Z6767 u16 16),(R u120 (R u118 Z2877 118) 120),(R u120 (R u118 Z2877 118) 120)⟩⟩,⟨⟨Z466,(R Z4224 u102 102),Z466,Z466⟩,⟨Z1348,(R (R Z5076 u78 78) u84 84),Z1348,Z1348⟩,⟨Z2084,Z5719,Z2084,Z2084⟩,⟨(R u126 (R Z3207 u94 94) 126),(R Z6924 u16 16),(R u126 (R Z3207 u94 94) 126),(R u126 (R Z3207 u94 94) 126)⟩⟩,⟨⟨(R u45 Z622 45),(R Z4524 u102 102),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1466,(R (R Z5193 u84 84) u86 86),Z1466,Z1466⟩,⟨(R u107 Z2273 107),Z6054,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3465,(R Z7180 u16 16),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z158,Z3767,Z7434,Z158⟩,⟨Z995,(R (R Z4805 u86 86) u102 102),Z995,Z995⟩,⟨Z1670,(R (R Z5374 u84 84) u102 102),Z1670,Z1670⟩,⟨(R u49 Z2531 49),(R Z6446 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z353,Z4084,Z7818,Z353⟩,⟨(R (R Z1225 u23 23) u56 56),(R Z4961 u86 86),(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨Z1887,(R Z5590 u102 102),Z1887,Z1887⟩,⟨(R u113 Z2937 113),Z6794,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z505,(R Z4292 u84 84),Z505,Z505⟩,⟨Z1383,(R (R Z5096 u78 78) u86 86),Z1383,Z1383⟩,⟨Z2177,(R Z5763 u102 102),Z2177,Z2177⟩,⟨(R u120 Z3298 120),Z6947,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨(R Z746 u16 16),Z4572,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1514 u94 94),(R Z5215 u86 86),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2313 109),Z6120,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3545,Z7252,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3616,(R Z7333 u16 16),(R u65 Z28 65)⟩,⟨Z822,(R Z4733 u78 78),Z822,Z822⟩,⟨Z1572,(R Z5260 u102 102),Z1572,Z1572⟩,⟨(R u45 Z2338 45),(R Z6248 u16 16),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3861,Z7507,(R u1 Z195 1)⟩,⟨(R (R Z1093 u86 86) u117 117),Z4853,(R (R Z1093 u86 86) u117 117),(R (R Z1093 u86 86) u117 117)⟩,⟨Z1756,(R (R Z5435 u86 86) u102 102),Z1756,Z1756⟩,⟨(R u60 Z2643 60),Z6612,(R u60 Z2643 60),(R u60 Z2643 60)⟩⟩,⟨⟨Z386,(R Z4138 u78 78),Z386,Z386⟩,⟨Z1302,Z5007,Z1302,Z1302⟩,⟨Z2006,Z5642,Z2006,Z2006⟩,⟨(R u107 Z3045 107),(R Z6862 u64 64),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4352 u86 86),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1414,(R Z5138 u78 78),Z1414,Z1414⟩,⟨(R u107 Z2227 107),Z5960,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3353,Z6993,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3674,(R Z7377 u16 16),(R u1 Z45 1)⟩,⟨Z883,(R Z4757 u78 78),Z883,Z883⟩,⟨Z1604,(R (R Z5314 u84 84) u86 86),Z1604,Z1604⟩,⟨(R (R Z2459 u16 16) u64 64),Z6324,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z263,(R Z3980 u78 78),Z7592,Z263⟩,⟨(R u87 Z1180 87),(R Z4909 u78 78),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u107 Z1828 107),(R Z5457 u86 86),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u120 Z2821 120),Z6721,(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4188 u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1322,(R Z5060 u78 78),Z1322,Z1322⟩,⟨Z2053,Z5675,Z2053,Z2053⟩,⟨(R u126 (R u109 Z3134 109) 126),(R Z6901 u16 16),(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨Z604,Z4474,Z604,Z604⟩,⟨(R u60 Z1432 60),(R Z5160 u78 78),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u43 Z2244 43),Z6012,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3434,(R Z7056 u16 16),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3733,Z7415,(R u1 Z101 1)⟩,⟨Z960,(R Z4786 u84 84),Z960,Z960⟩,⟨Z1625,(R Z5347 u84 84),Z1625,Z1625⟩,⟨(R u49 Z2499 49),Z6404,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z328,Z4032,(R Z7687 u64 64),Z328⟩,⟨(R u87 Z1197 87),(R Z4942 u84 84),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z1863,(R (R Z5482 u86 86) u102 102),Z1863,Z1863⟩,⟨(R u120 (R u118 Z2881 118) 120),(R Z6773 u16 16),(R u120 (R u118 Z2881 118) 120),(R u120 (R u118 Z2881 118) 120)⟩⟩,⟨⟨Z475,Z4252,Z475,Z475⟩,⟨(R Z1355 u94 94),(R (R (R Z5080 u78 78) u84 84) u102 102),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u120 Z2094 120),Z5732,(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨(R Z3234 u64 64),(R (R Z6931 u16 16) u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u45 Z631 45),Z4552,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u30 Z1471 30),(R Z5198 u84 84),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u45 Z2298 45),Z6072,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3491,Z7191,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z162,Z3774,Z7447,Z162⟩,⟨Z999,(R Z4812 u86 86),Z999,Z999⟩,⟨(R Z1674 u94 94),(R Z5381 u84 84),(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨(R u49 Z2578 49),Z6456,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z359,(R Z4092 u102 102),(R Z7842 u64 64),Z359⟩,⟨(R u120 (R u87 Z1237 87) 120),Z4981,(R u120 (R u87 Z1237 87) 120),(R u120 (R u87 Z1237 87) 120)⟩,⟨(R u45 Z1892 45),Z5599,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u60 Z2960 60),(R Z6805 u64 64),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4322 u86 86),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1388,(R Z5116 u78 78),Z1388,Z1388⟩,⟨Z2202,Z5773,Z2202,Z2202⟩,⟨(R u126 (R u120 Z3305 120) 126),Z6959,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨Z750,Z4596,Z750,Z750⟩,⟨Z1518,Z5235,Z1518,Z1518⟩,⟨(R u109 Z2317 109),Z6140,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3551,(R Z7292 u64 64),Z3551,Z3551⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3561,(R Z7299 u16 16),(R u1 Z8 1)⟩,⟨Z774,(R Z4626 u102 102),Z774,Z774⟩,⟨(R u30 Z1525 30),Z5240,(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u109 Z2324 109),(R Z6172 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z176,Z3820,Z7469,Z176⟩,⟨Z1004,(R Z4830 u102 102),Z1004,Z1004⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5389 u84 84),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2603 113),Z6488,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z369,(R Z4121 u78 78),Z369,Z369⟩,⟨Z1276,Z4986,Z1276,Z1276⟩,⟨(R (R Z1939 u102 102) u117 117),Z5608,(R (R Z1939 u102 102) u117 117),(R (R Z1939 u102 102) u117 117)⟩,⟨Z2982,Z6821,Z2982,Z2982⟩⟩,⟨⟨(R u43 Z525 43),(R Z4330 u86 86),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1395,(R Z5121 u78 78),Z1395,Z1395⟩,⟨(R u43 Z2212 43),Z5802,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3322,Z6966,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3635,(R Z7343 u16 16),(R u65 Z34 65)⟩,⟨(R Z827 u78 78),Z4740,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1579,(R Z5269 u102 102),Z1579,Z1579⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z6289 u16 16) u64 64),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3868,(R Z7551 u64 64),(R u65 Z226 65)⟩,⟨Z1101,Z4862,Z1101,Z1101⟩,⟨(R Z1781 u114 114),(R Z5443 u86 86),(R Z1781 u114 114),(R Z1781 u114 114)⟩,⟨(R u49 Z2692 49),(R Z6652 u64 64),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z393,(R Z4148 u78 78),Z393,Z393⟩,⟨(R u30 Z1308 30),Z5015,(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨Z2026,Z5656,Z2026,Z2026⟩,⟨(R u60 Z3067 60),Z6872,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z579,Z4428,Z579,Z579⟩,⟨(R u60 Z1420 60),(R Z5143 u78 78),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u107 Z2233 107),Z5982,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3376,Z7010,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3688,(R (R Z7396 u16 16) u64 64),(R u65 Z66 65)⟩,⟨Z907,(R Z4762 u78 78),Z907,Z907⟩,⟨(R u87 Z1609 87),(R (R (R Z5319 u84 84) u86 86) u102 102),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨Z2481,(R Z6345 u64 64),Z2481,Z2481⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z3997,Z7645,(R (R Z295 u78 78) u102 102)⟩,⟨(R u87 Z1186 87),(R Z4914 u78 78),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1841,(R (R Z5465 u86 86) u102 102),Z1841,Z1841⟩,⟨(R u120 (R u118 Z2868 118) 120),Z6736,(R u120 (R u118 Z2868 118) 120),(R u120 (R u118 Z2868 118) 120)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4196 u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1335,(R (R Z5065 u78 78) u102 102),Z1335,Z1335⟩,⟨Z2062,Z5701,Z2062,Z2062⟩,⟨(R u109 Z3150 109),Z6915,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z612,Z4496,Z612,Z612⟩,⟨Z1451,(R (R Z5171 u78 78) u102 102),Z1451,Z1451⟩,⟨(R u43 Z2249 43),Z6036,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3452,(R Z7081 u64 64),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3758,(R Z7422 u64 64),(R u65 Z126 65)⟩,⟨Z982,(R Z4793 u84 84),Z982,Z982⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5363 u84 84),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2518 113),Z6422,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u87 Z334 87),(R Z4062 u86 86),Z7749,(R u87 Z334 87)⟩,⟨Z1212,(R Z4954 u86 86),Z1212,Z1212⟩,⟨Z1877,(R Z5493 u86 86),Z1877,Z1877⟩,⟨(R u120 Z2891 120),Z6781,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨Z484,(R Z4262 u84 84),Z484,Z484⟩,⟨Z1361,(R (R Z5089 u78 78) u86 86),Z1361,Z1361⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5753 u102 102),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z3260,Z6936,Z3260,Z3260⟩⟩,⟨⟨(R u109 Z660 109),(R Z4560 u102 102),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1477,(R Z5207 u84 84),Z1477,Z1477⟩,⟨(R u45 Z2306 45),(R Z6097 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3500,(R Z7201 u64 64),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3578,(R Z7312 u16 16),(R u65 Z21 65)⟩,⟨Z809,Z4652,Z809,Z809⟩,⟨(R u30 Z1533 30),Z5247,(R u30 Z1533 30),(R u30 Z1533 30)⟩,⟨(R u109 Z2328 109),Z6188,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z185,Z3845,(R Z7482 u64 64),Z185⟩,⟨Z1008,Z4838,Z1008,Z1008⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5402 u84 84),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2616 113),Z6541,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4126 u78 78) u84 84),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1283,Z4993,Z1283,Z1283⟩,⟨(R Z1964 u54 54),Z5612,(R Z1964 u54 54),(R Z1964 u54 54)⟩,⟨(R u60 (R u43 Z3005 43) 60),(R Z6828 u64 64),(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4340 u86 86) u102 102),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1407,(R Z5128 u78 78),Z1407,Z1407⟩,⟨(R u43 Z2218 43),(R Z5823 u102 102),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z3326,Z6972,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3652,(R Z7354 u16 16),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4746,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1588,Z5276,Z1588,Z1588⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6296,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3882,Z7568,(R u65 Z233 65)⟩,⟨(R u30 Z1109 30),Z4870,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨(R u43 Z1792 43),(R Z5447 u86 86),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨Z2787,(R Z6712 u64 64),Z2787,Z2787⟩⟩,⟨⟨Z397,(R Z4154 u78 78),Z397,Z397⟩,⟨(R u30 Z1314 30),Z5024,(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2044,Z5663,Z2044,Z2044⟩,⟨(R u60 Z3076 60),(R Z6885 u16 16),(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩,⟨⟨Z589,(R Z4440 u102 102),Z589,Z589⟩,⟨Z1424,(R Z5150 u78 78),Z1424,Z1424⟩,⟨(R u107 Z2237 107),Z5992,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3399,(R Z7021 u64 64),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3712,Z7401,(R u65 Z70 65)⟩,⟨(R (R (R Z932 u84 84) u86 86) u114 114),Z4771,(R (R (R Z932 u84 84) u86 86) u114 114),(R (R (R Z932 u84 84) u86 86) u114 114)⟩,⟨(R u87 Z1613 87),(R (R Z5326 u84 84) u86 86),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨Z2485,Z6354,Z2485,Z2485⟩⟩,⟨⟨(R (R (R Z299 u78 78) u86 86) u102 102),Z4010,Z7667,(R (R (R Z299 u78 78) u86 86) u102 102)⟩,⟨(R u87 Z1190 87),(R Z4922 u86 86),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1850,(R Z5472 u86 86),Z1850,Z1850⟩,⟨(R u120 Z2872 120),Z6759,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z459,Z4212,Z459,Z459⟩,⟨Z1342,(R Z5072 u78 78),Z1342,Z1342⟩,⟨(R u120 Z2081 120),Z5711,(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u126 Z3196 126),(R Z6920 u16 16),(R u126 Z3196 126),(R u126 Z3196 126)⟩⟩,⟨⟨Z616,Z4515,Z616,Z616⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z5178 u78 78),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u107 Z2269 107),Z6044,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3462,Z7152,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z141,Z3762,Z7429,Z141⟩,⟨Z992,(R Z4802 u86 86),Z992,Z992⟩,⟨Z1659,(R Z5368 u84 84),Z1659,Z1659⟩,⟨(R u49 Z2525 49),Z6438,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u87 Z343 87),Z4080,(R Z7762 u64 64),(R u87 Z343 87)⟩,⟨(R Z1222 u23 23),(R (R Z4958 u86 86) u102 102),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z1884,Z5587,Z1884,Z1884⟩,⟨(R u113 Z2921 113),Z6787,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z499,(R Z4280 u84 84),Z499,Z499⟩,⟨Z1371,(R (R Z5093 u78 78) u86 86),Z1371,Z1371⟩,⟨Z2174,Z5760,Z2174,Z2174⟩,⟨(R u126 (R u120 Z3292 120) 126),Z6943,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u30 Z688 30),Z4569,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1509,(R Z5212 u86 86),Z1509,Z1509⟩,⟨(R u45 Z2310 45),Z6112,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3517,Z7238,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3602,(R Z7325 u16 16),(R u65 Z25 65)⟩,⟨Z813,Z4676,Z813,Z813⟩,⟨(R (R u30 Z1542 30) u62 62),Z5253,(R (R u30 Z1542 30) u62 62),(R (R u30 Z1542 30) u62 62)⟩,⟨(R u45 Z2333 45),(R Z6240 u16 16),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R Z191 u84 84),Z3858,Z7496,(R Z191 u84 84)⟩,⟨(R Z1064 u23 23),Z4849,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1749,(R Z5432 u86 86),Z1749,Z1749⟩,⟨(R u60 Z2636 60),(R Z6565 u64 64),(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨Z381,(R (R Z4130 u78 78) u86 86),Z381,Z381⟩,⟨Z1292,Z5002,Z1292,Z1292⟩,⟨(R Z1968 u54 54),(R Z5626 u102 102),(R Z1968 u54 54),(R Z1968 u54 54)⟩,⟨(R u107 Z3041 107),Z6843,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4347 u86 86),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1411,(R Z5132 u78 78),Z1411,Z1411⟩,⟨(R u43 Z2224 43),(R Z5950 u64 64),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3339,Z6977,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3660,(R (R Z7361 u16 16) u64 64),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4753 u78 78) u86 86),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1601,Z5298,Z1601,Z1601⟩,⟨(R Z2456 u64 64),Z6304,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z247,Z3930,Z7576,Z247⟩,⟨(R u87 Z1177 87),(R (R Z4905 u78 78) u84 84),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u107 Z1815 107),(R Z5454 u86 86),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u120 Z2818 120),Z6717,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z403,(R Z4166 u78 78),Z403,Z403⟩,⟨(R u30 Z1319 30),Z5046,(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2049,Z5667,Z2049,Z2049⟩,⟨(R u45 Z3117 45),Z6891,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z599,Z4468,Z599,Z599⟩,⟨(R u60 Z1428 60),(R (R Z5157 u78 78) u102 102),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u107 Z2241 107),Z6006,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3418,(R Z7030 u64 64),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3719,Z7411,(R u1 Z91 1)⟩,⟨(R Z957 u23 23),Z4778,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1617,(R (R Z5344 u84 84) u102 102),Z1617,Z1617⟩,⟨(R u49 Z2492 49),Z6384,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z309,Z4024,(R Z7677 u64 64),Z309⟩,⟨(R u87 Z1194 87),(R Z4939 u84 84),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z1859,(R Z5476 u86 86),Z1859,Z1859⟩,⟨(R u120 (R u118 Z2878 118) 120),(R Z6769 u16 16),(R u120 (R u118 Z2878 118) 120),(R u120 (R u118 Z2878 118) 120)⟩⟩,⟨⟨Z470,Z4228,Z470,Z470⟩,⟨Z1349,(R (R Z5077 u78 78) u84 84),Z1349,Z1349⟩,⟨(R u120 Z2085 120),Z5720,(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨Z3211,(R Z6925 u16 16),Z3211,Z3211⟩⟩,⟨⟨(R u45 Z625 45),Z4528,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u30 Z1467 30),(R Z5195 u84 84),(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u107 Z2275 107),Z6056,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3467,(R Z7181 u16 16),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z159,Z3769,Z7442,Z159⟩,⟨Z996,(R Z4806 u86 86),Z996,Z996⟩,⟨Z1671,(R Z5375 u84 84),Z1671,Z1671⟩,⟨(R u49 Z2532 49),(R Z6448 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z354,Z4085,(R Z7822 u64 64),Z354⟩,⟨(R (R Z1226 u23 23) u56 56),(R Z4965 u86 86),(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨Z1888,Z5592,Z1888,Z1888⟩,⟨Z2942,Z6796,Z2942,Z2942⟩⟩,⟨⟨(R Z506 u78 78),(R Z4296 u84 84),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1384,(R (R Z5097 u78 78) u86 86),Z1384,Z1384⟩,⟨Z2178,(R Z5767 u102 102),Z2178,Z2178⟩,⟨(R u120 Z3299 120),Z6949,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨(R Z747 u16 16),Z4586,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1515 u94 94),(R Z5216 u86 86),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2314 109),Z6124,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3546,Z7255,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3618,(R Z7335 u16 16),(R u65 Z29 65)⟩,⟨Z823,Z4734,Z823,Z823⟩,⟨Z1573,Z5262,Z1573,Z1573⟩,⟨(R u109 Z2356 109),(R Z6255 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3862,(R Z7511 u64 64),(R u1 Z200 1)⟩,⟨Z1096,Z4858,Z1096,Z1096⟩,⟨Z1772,(R Z5436 u86 86),Z1772,Z1772⟩,⟨(R u60 Z2648 60),Z6620,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z387,(R Z4140 u78 78),Z387,Z387⟩,⟨Z1304,Z5011,Z1304,Z1304⟩,⟨Z2017,Z5646,Z2017,Z2017⟩,⟨(R Z3047 u124 124),Z6863,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4366 u86 86),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1415,(R Z5139 u78 78),Z1415,Z1415⟩,⟨(R u107 Z2228 107),(R Z5968 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3355,Z6994,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3675,(R (R Z7382 u16 16) u64 64),(R u65 Z62 65)⟩,⟨Z898,(R Z4758 u78 78),Z898,Z898⟩,⟨Z1605,(R (R Z5315 u84 84) u86 86),Z1605,Z1605⟩,⟨(R (R Z2460 u16 16) u64 64),Z6328,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z267,Z3984,(R Z7596 u64 64),Z267⟩,⟨(R u87 Z1181 87),(R Z4910 u78 78),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u107 Z1830 107),(R Z5458 u86 86),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u120 (R u87 Z2822 87) 120),Z6725,(R u120 (R u87 Z2822 87) 120),(R u120 (R u87 Z2822 87) 120)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4192 u84 84),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u30 Z1324 30),(R Z5061 u78 78),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2054,(R Z5680 u102 102),Z2054,Z2054⟩,⟨(R u126 (R u109 Z3137 109) 126),Z6902,(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨Z605,Z4476,Z605,Z605⟩,⟨(R u60 Z1433 60),(R Z5164 u78 78),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u60 (R u43 Z2245 43) 60),(R Z6025 u64 64),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨Z3436,(R Z7062 u16 16),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3735,Z7416,(R u1 Z102 1)⟩,⟨(R Z962 u23 23),(R Z4788 u84 84),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u30 Z1626 30),(R Z5351 u84 84),(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u49 Z2505 49),Z6406,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u87 Z329 87),Z4048,Z7695,(R u87 Z329 87)⟩,⟨(R u87 Z1198 87),(R Z4943 u84 84),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z1866,(R (R Z5483 u86 86) u102 102),Z1866,Z1866⟩,⟨(R u120 (R u118 Z2882 118) 120),(R Z6774 u16 16),(R u120 (R u118 Z2882 118) 120),(R u120 (R u118 Z2882 118) 120)⟩⟩,⟨⟨Z477,(R (R Z4253 u84 84) u86 86),Z477,Z477⟩,⟨(R Z1356 u94 94),(R (R Z5081 u78 78) u84 84),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u120 Z2095 120),Z5737,(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨(R Z3235 u64 64),Z6932,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u45 Z633 45),Z4554,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u30 Z1472 30),(R Z5199 u84 84),(R u30 Z1472 30),(R u30 Z1472 30)⟩,⟨(R u45 Z2299 45),Z6076,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3493,Z7192,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z164,Z3794,Z7448,Z164⟩,⟨Z1000,Z4826,Z1000,Z1000⟩,⟨(R Z1675 u94 94),(R (R Z5382 u84 84) u102 102),(R Z1675 u94 94),(R Z1675 u94 94)⟩,⟨(R u49 Z2579 49),Z6464,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z360,Z4096,(R Z7848 u64 64),Z360⟩,⟨(R u120 Z1247 120),Z4982,(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨(R u45 Z1898 45),(R Z5600 u102 102),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u60 Z2962 60),Z6806,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4324 u86 86),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1389,(R Z5117 u78 78),Z1389,Z1389⟩,⟨Z2203,Z5774,Z2203,Z2203⟩,⟨(R u126 Z3306 126),Z6960,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z756,Z4600,Z756,Z756⟩,⟨(R u30 Z1520 30),Z5236,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u109 Z2320 109),Z6148,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3553,(R Z7293 u16 16),Z3553,Z3553⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38046 ok38046)
