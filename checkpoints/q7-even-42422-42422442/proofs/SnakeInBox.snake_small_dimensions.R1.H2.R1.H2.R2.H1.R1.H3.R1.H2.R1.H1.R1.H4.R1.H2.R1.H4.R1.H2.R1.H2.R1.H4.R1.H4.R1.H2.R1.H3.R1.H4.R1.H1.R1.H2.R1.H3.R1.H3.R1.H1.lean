import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s18675 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 783713204634501150) (lf 57349) (lf 57349)) (node (lf 97318390292645) (lf 1044957720908464176) (lf 97318390292645) (lf 97318390292645)) (lf 131405666967755) (lf 113643749955258445950943320)) (node (node (lf 11476787339) (lf 112161460944936) (lf 11476787339) (lf 11476787339)) (node (lf 102816619585683) (lf 1098956382189109262) (lf 102816619585683) (lf 102816619585683)) (lf 1777877) (lf 3227941)) (node (node (lf 118757323341960) (lf 13422362676) (lf 118757323341960) (lf 118757323341960)) (node (lf 94905178124558541550665754) (lf 828753594928267302) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1925315) (lf 3195235)) (node (node (lf 31338833174565) (lf 139650862661696) (lf 31338833174565) (lf 31338833174565)) (node (lf 7822338331541218279556) (lf 130849266188348) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15906726059) (lf 837769597188259894))) (node (node (node (lf 1597587) (lf 8264979101420431556638) (lf 1597587) (lf 1597587)) (node (lf 26941189316623) (lf 6493893499862860808200) (lf 26941189316623) (lf 26941189316623)) (lf 6510223437) (lf 114852675792889672658419804)) (node (node (lf 927828394254614662) (lf 123156845821996) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 64324987412501) (lf 9445534687845413175316) (lf 64324987412501) (lf 64324987412501)) (lf 1810587) (lf 3178801)) (node (node (lf 1810581) (lf 8322482228) (lf 1810581) (lf 1810581)) (node (lf 68723839311925) (lf 828755793951522858) (lf 68723839311925) (lf 68723839311925)) (lf 16443580645) (lf 3482023)) (node (node (lf 97318121824421) (lf 13691224140) (lf 97318121824421) (lf 97318121824421)) (node (lf 44535120437257) (lf 1153051255569743932) (lf 44535120437257) (lf 44535120437257)) (lf 130307833036972) (lf 13087801408))) (node (node (node (lf 13221666949) (lf 116558836432926) (lf 13221666949) (lf 13221666949)) (node (lf 131403519221931) (lf 936823494652952584) (lf 131403519221931) (lf 131403519221931)) (lf 1744981) (lf 1153061708850118878)) (node (node (lf 3422724115) (lf 105564793733166) (lf 3422724115) (lf 3422724115)) (node (lf 65424767508519) (lf 6567833613938326896676) (lf 65424767508519) (lf 65424767508519)) (lf 1810645) (lf 3178821)) (node (node (lf 1351843) (lf 9371954895824997842998) (lf 1351843) (lf 1351843)) (node (lf 69823216705567) (lf 1044931877553012784) (lf 69823216705567) (lf 69823216705567)) (lf 6912794663) (lf 3539325)) (node (node (lf 128105521225897) (lf 139653010145376) (lf 128105521225897) (lf 128105521225897)) (lf 128107132035209) (lf 1990771) (lf 15033720928))) (node (node (node (lf 4899282953) (lf 6862972514117985091624) (lf 4899282953) (lf 4899282953)) (node (lf 3288719401) (lf 6789194530728616263694) (lf 3288719401) (lf 3288719401)) (lf 1777815) (lf 141304291655872)) (node (node (lf 1237139) (lf 864791188308672564) (lf 1237139) (lf 1237139)) (node (lf 1515577) (lf 1044925280483246116) (lf 1515577) (lf 1515577)) (lf 1153045214564942032) (lf 3424597)) (node (node (lf 30239724216359) (lf 12483264570) (lf 30239724216359) (lf 30239724216359)) (node (lf 12953518256) (lf 1062947375842574386) (lf 12953518256) (lf 12953518256)) (lf 128108608430249) (lf 837761900606865448)) (node (node (lf 8633859947400709554314) (lf 116008006680590) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 14027432139) (lf 16443654356) (lf 6715371534432717832222)))) (node (node (node (node (lf 1138821) (lf 900806791724957726) (lf 1138821) (lf 1138821)) (node (lf 15906218155) (lf 129749620514876) (lf 15906218155) (lf 15906218155)) (lf 8781650092566125297862) (lf 8523849851)) (node (node (lf 1417349) (lf 11275305000) (lf 1417349) (lf 1417349)) (node (lf 1089971177395601554) (lf 9445831922122285285390) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 761931) (lf 3162407)) (node (node (lf 1269787) (lf 112158239719476) (lf 1269787) (lf 1269787)) (node (lf 137451504287914) (lf 936839987327369254) (lf 137451504287914) (lf 137451504287914)) (lf 1597603) (lf 3309929)) (node (node (lf 26940786663433) (lf 116561655005256) (lf 26940786663433) (lf 26940786663433)) (node (lf 1630279) (lf 1062957271447273532) (lf 1630279) (lf 1630279)) (lf 16846250155) (lf 13087719478))) (node (node (node (lf 4630585349) (lf 9371783745845017919518) (lf 4630585349) (lf 4630585349)) (node (lf 25841409253391) (lf 6493992579054663139336) (lf 25841409253391) (lf 25841409253391)) (lf 123709085573321) (lf 114852675792886373586534460)) (node (node (lf 122889) (lf 954858784151732270) (lf 122889) (lf 122889)) (node (lf 31339638464533) (lf 1062930883168141332) (lf 31339638464533) (lf 31339638464533)) (lf 1663131) (lf 3408183)) (node (node (lf 86441664369572064459407374) (lf 102266795671606) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 35738356244511) (lf 1044928579018129450) (lf 35738356244511) (lf 35738356244511)) (lf 15906676933) (lf 3408249)) (node (node (lf 101716705222823) (lf 13825409102) (lf 101716705222823) (lf 101716705222823)) (node (lf 99135754527527676485877768) (lf 9003056050843736145988) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 13503584176538450182190) (lf 13423108168))) (node (node (node (lf 2617368583) (lf 123155906297886) (lf 2617368583) (lf 2617368583)) (node (lf 96218744414351) (lf 1152996279987961864) (lf 96218744414351) (lf 96218744414351)) (lf 102762974726248130400632852) (lf 70927023841377)) (node (node (lf 1220629) (lf 8265060175009817395246) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407855638) (lf 9002803831672416895012) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1040479) (lf 3342661)) (node (node (lf 29140078370853) (lf 8265006138411358617658) (lf 29140078370853) (lf 29140078370853)) (node (lf 69823216607263) (lf 1153018270220517424) (lf 69823216607263) (lf 69823216607263)) (lf 15638257831) (lf 3441023)) (node (node (lf 8560118005452542083208) (lf 1015928) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 8560262138234951729288) (lf 16577880243) (lf 123156242071648))) (node (node (node (lf 11342520453) (lf 954855485616848936) (lf 11342520453) (lf 11342520453)) (node (lf 4362477609) (lf 8781442890692871716878) (lf 4362477609) (lf 4362477609)) (lf 2023623) (lf 3252619)) (node (node (lf 10671546515) (lf 100063611633716) (lf 10671546515) (lf 10671546515)) (node (lf 66524279136297) (lf 1098968476817014820) (lf 66524279136297) (lf 66524279136297)) (lf 876647) (lf 3424599)) (node (node (lf 88859811120682653817520134) (lf 7822338327135587500096) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 140750441873584) (lf 1062950674377441336) (lf 140750441873584) (lf 140750441873584)) (lf 1049465172316979368) (lf 837765199141748782)) (node (node (lf 26941055131685) (lf 1044951123033391140) (lf 26941055131685) (lf 26941055131685)) (lf 15906513101) (lf 8121147447) (lf 92369580261406)))) (node (node (node (node (lf 1138823) (lf 86869740519454) (lf 1138823) (lf 1138823)) (node (lf 15906218149) (lf 134154579509308) (lf 15906218149) (lf 15906218149)) (lf 8781650092016033906830) (lf 8523833403)) (node (node (lf 1171471) (lf 94566321913900) (lf 1171471) (lf 1171471)) (node (lf 31339638579237) (lf 9002749779680795328532) (lf 31339638579237) (lf 31339638579237)) (lf 1007699) (lf 3309863)) (node (node (lf 1269899) (lf 116556286296116) (lf 1269899) (lf 1269899)) (node (lf 1126002723126591642) (lf 1153012772662378534) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 7047258181) (lf 3244397)) (node (node (lf 26940786647049) (lf 139651399532616) (lf 26940786647049) (lf 26940786647049)) (node (lf 13490512007) (lf 1062963868517138492) (lf 13490512007) (lf 13490512007)) (lf 13429788191944845590604) (lf 13087752250))) (node (node (node (lf 1122437) (lf 864777998195752990) (lf 1122437) (lf 1122437)) (node (lf 61026049810447) (lf 6494001586253917896712) (lf 61026049810447) (lf 61026049810447)) (lf 123159329751244) (lf 115457138711704186634616894)) (node (node (lf 663567) (lf 7084369475098456277038) (lf 663567) (lf 663567)) (node (lf 64325524299813) (lf 6494001601647080685604) (lf 64325524299813) (lf 64325524299813)) (lf 6510321741) (lf 3359035)) (node (node (lf 999886538786652302) (lf 109963377180726) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 69823350956087) (lf 1062942977796063274) (lf 69823350956087) (lf 69823350956087)) (lf 15369543845) (lf 3506553)) (node (node (lf 128105521160359) (lf 1008922872817385556) (lf 128105521160359) (lf 128105521160359)) (node (lf 114912455614601) (lf 9445831973799331790956) (lf 114912455614601) (lf 114912455614601)) (lf 140203773452495) (lf 13691805772))) (node (node (node (lf 11208302727) (lf 10604183582) (lf 11208302727) (lf 11208302727)) (node (lf 792729753094504590) (lf 738668408241160206) (lf 792729753094504590) (lf 792729753094504590)) (lf 9003002018649834406036) (lf 70927023611969)) (node (node (lf 1220755) (lf 1008901982096457774) (lf 1220755) (lf 1220755)) (node (lf 135802102669479) (lf 9002812838871671652388) (lf 135802102669479) (lf 135802102669479)) (lf 2089183) (lf 3375437)) (node (node (lf 88255274414891845003001860) (lf 109963645616186) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 35738356228145) (lf 9445795912016963928112) (lf 35738356228145) (lf 35738356228145)) (lf 15503777959) (lf 107212987334686)) (node (node (lf 90068884478223274941366282) (lf 1004392885984198664) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 13893214411) (lf 68727329415253) (lf 1335420))) (node (node (node (lf 1138699) (lf 100066832859176) (lf 1138699) (lf 1138699)) (node (lf 106114751783081) (lf 78069486813198) (lf 106114751783081) (lf 106114751783081)) (lf 6510288981) (lf 3522833)) (node (node (lf 12282159239) (lf 12482723892) (lf 12282159239) (lf 12282159239)) (node (lf 12416639145) (lf 9445795905419894161444) (lf 12416639145) (lf 12416639145)) (lf 1990885) (lf 3318163)) (node (node (lf 127005875298439) (lf 113262583201856) (lf 127005875298439) (lf 127005875298439)) (node (lf 1630403) (lf 1098979471933292600) (lf 1630403) (lf 1630403)) (lf 1925227) (lf 107215269134388)) (node (node (lf 59926403964965) (lf 1153044111160246308) (lf 59926403964965) (lf 59926403964965)) (lf 1695823) (lf 16577880247) (lf 94568603549726)))) (node (node (node (node (lf 1204363) (lf 100066161770526) (lf 1204363) (lf 1204363)) (node (lf 34637904994347) (lf 140752454680636) (lf 34637904994347) (lf 34637904994347)) (lf 5436465225) (lf 16846315707)) (node (node (lf 113811198697611) (lf 105564659515436) (lf 113811198697611) (lf 113811198697611)) (node (lf 33538661834773) (lf 9002803822876323872788) (lf 33538661834773) (lf 33538661834773)) (lf 1007643) (lf 3244331)) (node (node (lf 12550660251) (lf 123153624596532) (lf 12550660251) (lf 12550660251)) (node (lf 33539064504365) (lf 9002803834970951778346) (lf 33539064504365) (lf 33539064504365)) (lf 7852564549) (lf 3211631)) (node (node (lf 57727112224777) (lf 1008918474770874444) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535120453701) (lf 1099005860212703292) (lf 44535120453701) (lf 44535120453701)) (lf 13429788191944442740780) (lf 918841539252813888))) (node (node (node (lf 1220741) (lf 918821193724297246) (lf 1220741) (lf 1220741)) (node (lf 61027123585039) (lf 792708305234821128) (lf 61027123585039) (lf 61027123585039)) (lf 1745107) (lf 141304358953199)) (node (node (lf 5436219401) (lf 8264979110216524578862) (lf 5436219401) (lf 5436219401)) (node (lf 34638441930803) (lf 6494019616045590200356) (lf 34638441930803) (lf 34638441930803)) (lf 8389369933) (lf 3277119)) (node (node (lf 794689) (lf 8265096208204882935862) (lf 794689) (lf 794689)) (node (lf 34638576148511) (lf 828759092620623920) (lf 34638576148511) (lf 34638576148511)) (lf 7047274567) (lf 3391869)) (node (node (lf 128104984289445) (lf 139652204838996) (lf 128104984289445) (lf 128104984289445)) (lf 114912455598217) (lf 1144045712696983726) (lf 116561319755860))) (node (node (node (lf 11208417415) (lf 1144001175227400222) (lf 11208417415) (lf 11208417415)) (node (lf 1071953480082833550) (lf 747675607495917582) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 103367511432038938879508502) (lf 70926620958785)) (node (node (lf 14295408773) (lf 11677958190) (lf 14295408773) (lf 14295408773)) (node (lf 1107986675685277846) (lf 9002839860469435924516) (lf 1107986675685277846) (lf 1107986675685277846)) (lf 106390194929471084095537232) (lf 3408207)) (node (node (lf 8412490009117514285188) (lf 123157785346106) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4362575921) (lf 97860696113202) (lf 4362575921) (lf 4362575921)) (lf 13282196222757368004648) (lf 10940039198)) (node (node (lf 102816082649227) (lf 1044957718224109576) (lf 102816082649227) (lf 102816082649227)) (lf 1679437) (lf 66528305913909) (lf 13087244408))) (node (node (node (lf 1171595) (lf 102265856147496) (lf 1171595) (lf 1171595)) (node (lf 105564995961000) (lf 1062927584633257998) (lf 105564995961000) (lf 105564995961000)) (lf 8120967257) (lf 3440927)) (node (node (lf 12416360585) (lf 954868679756480564) (lf 12416360585) (lf 12416360585)) (node (lf 34638710399027) (lf 8560081975002093977638) (lf 34638710399027) (lf 34638710399027)) (lf 1990887) (lf 3490145)) (node (node (lf 8486322021408760414342) (lf 123158187999296) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 97926681079912863791333380) (lf 9445831945212029468728) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7181262891) (lf 10939727924)) (node (node (lf 59927477755949) (lf 950360688256548912) (lf 59927477755949) (lf 59927477755949)) (lf 100948774286038799349235726) (lf 1144050111280365750) (lf 7084333437505344225310))))) (node (node (node (node (node (lf 90119) (lf 783713204902936606) (lf 90119) (lf 90119)) (node (lf 11879686315) (lf 1062965522348212272) (lf 11879686315) (lf 11879686315)) (lf 131405666967751) (lf 113643749955258445950943288)) (node (node (lf 13624500363) (lf 116559507521576) (lf 13624500363) (lf 13624500363)) (node (lf 133603213631667) (lf 9003056021156922195982) (lf 133603213631667) (lf 133603213631667)) (lf 15101272265) (lf 3260709)) (node (node (lf 118759605059732) (lf 109959216431156) (lf 118759605059732) (lf 118759605059732)) (node (lf 94905178124558541550600218) (lf 828753595062485030) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1925283) (lf 3178857)) (node (node (lf 22542605918217) (lf 105561438748736) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412634141899923931268) (lf 134148203724860) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16846282987) (lf 878307492667850806))) (node (node (node (lf 7158066364012550996100) (lf 102265185058846) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 61026184060967) (lf 639585917903945736) (lf 61026184060967) (lf 61026184060967)) (lf 6510223433) (lf 114852675792889672658419772)) (node (node (lf 927837190347636870) (lf 11543707692) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 33538930286629) (lf 828743699323617300) (lf 33538930286629) (lf 33538930286629)) (lf 2056403) (lf 3211569)) (node (node (lf 14765211796) (lf 139646433427508) (lf 14765211796) (lf 14765211796)) (node (lf 68723570810925) (lf 93462649602090) (lf 68723570810925) (lf 68723570810925)) (lf 15638241477) (lf 3391859)) (node (node (lf 101716168335525) (lf 139651667968076) (lf 101716168335525) (lf 101716168335525)) (node (lf 57730333745221) (lf 1153052355081388092) (lf 57730333745221) (lf 57730333745221)) (lf 130307430383788) (lf 107215269593152))) (node (node (node (lf 13221798021) (lf 954849990474891294) (lf 13221798021) (lf 13221798021)) (node (lf 97318524477583) (lf 1044909887320457224) (lf 97318524477583) (lf 97318524477583)) (lf 64327135043605) (lf 1148555360443678942)) (node (node (lf 10134659219) (lf 864786794020339758) (lf 10134659219) (lf 10134659219)) (node (lf 34638307680295) (lf 792723698397610020) (lf 34638307680295) (lf 34638307680295)) (lf 1810637) (lf 3195205)) (node (node (lf 1368227) (lf 12214796342) (lf 1368227) (lf 1368227)) (node (lf 34638307647519) (lf 1062946276330930224) (lf 34638307647519) (lf 34638307647519)) (lf 16040927463) (lf 3359103)) (node (node (lf 128104984289417) (lf 123153624793184) (lf 128104984289417) (lf 128104984289417)) (lf 128107668906121) (lf 111830139851395719213236274) (lf 15033983072))) (node (node (node (lf 9740205152082650513412) (lf 7084333443002902364200) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 4362477615) (lf 792711603769704462) (lf 4362477615) (lf 4362477615)) (lf 2023635) (lf 17248813248)) (node (node (lf 1302679) (lf 954863182198259764) (lf 1302679) (lf 1302679)) (node (lf 31339772813353) (lf 1062939679261163556) (lf 31339772813353) (lf 31339772813353)) (lf 1153045214564909264) (lf 3490133)) (node (node (lf 88858040197222780681601030) (lf 139650460008506) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 140750441873584) (lf 1098976173398409266) (lf 140750441873584) (lf 140750441873584)) (lf 128108474212521) (lf 13087604776)) (node (node (lf 8633913990596238000266) (lf 950356289404665892) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 13758980293) (lf 16443539668) (lf 6862945487022662680606)))) (node (node (node (node (lf 1204357) (lf 954849988058710046) (lf 1204357) (lf 1204357)) (node (lf 11879686309) (lf 129756532932668) (lf 11879686309) (lf 11879686309)) (lf 8191291231262545068174) (lf 8389615731)) (node (node (lf 1679493) (lf 139649252048936) (lf 1679493) (lf 1679493)) (node (lf 1089973376418857106) (lf 6567779561946705330196) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 1007709) (lf 3211559)) (node (node (lf 3959676955) (lf 13825065012) (lf 3959676955) (lf 3959676955)) (node (lf 137451504287898) (lf 1044926379994873894) (lf 137451504287898) (lf 137451504287898)) (lf 8929278100447367282850) (lf 3342697)) (node (node (lf 57727649128487) (lf 123158724870216) (lf 57727649128487) (lf 57727649128487)) (node (lf 5302198343) (lf 1071964470836232252) (lf 5302198343) (lf 5302198343)) (lf 15772246187) (lf 878307492936286266))) (node (node (node (lf 2483200005) (lf 7822284265248361283614) (lf 2483200005) (lf 2483200005)) (node (lf 61026049810471) (lf 738665109706276872) (lf 61026049810471) (lf 61026049810471)) (lf 123709085556937) (lf 2089087)) (node (node (lf 3288457225) (lf 11677368366) (lf 3288457225) (lf 3288457225)) (node (lf 64325255864357) (lf 1098959680723976212) (lf 64325255864357) (lf 64325255864357)) (lf 2056347) (lf 3424567)) (node (node (lf 122056462254230) (lf 105565330604086) (lf 122056462254230) (lf 122056462254230)) (node (lf 69823350956091) (lf 1062942977796046890) (lf 69823350956091) (lf 69823350956091)) (lf 15906676901) (lf 3424633)) (node (node (lf 97318121824393) (lf 13825441870) (lf 97318121824393) (lf 97318121824393)) (node (lf 99135754527527676485861384) (lf 9003074065242245660740) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 13503516619794991923246) (lf 13423370312))) (node (node (node (lf 2617434119) (lf 1008893186003435550) (lf 2617434119) (lf 2617434119)) (node (lf 131403384971431) (lf 9445795890026731372552) (lf 131403384971431) (lf 131403384971431)) (lf 134704470204565) (lf 70927023841345)) (node (node (lf 46732801122323) (lf 112161863598126) (lf 46732801122323) (lf 46732801122323)) (node (lf 93696104730989123407757334) (lf 9445525689442251440164) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 778271) (lf 3375433)) (node (node (lf 24741763391493) (lf 105565599039546) (lf 24741763391493) (lf 24741763391493)) (node (lf 96111964126363120197550110) (lf 1098975073886781488) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 16040911047) (lf 3506559)) (node (node (lf 1400875) (lf 17046683768) (lf 1400875) (lf 1400875)) (lf 8560262142083443753096) (lf 16846315699) (lf 1144037461594194016))) (node (node (node (lf 13490004101) (lf 1008898681950601256) (lf 13490004101) (lf 13490004101)) (node (lf 11215908654132681343016) (lf 9002803819577788989454) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 1630359) (lf 3350935)) (node (node (lf 12282159251) (lf 864793387331960884) (lf 12282159251) (lf 12282159251)) (node (lf 66524816023605) (lf 9445669804630327558180) (lf 66524816023605) (lf 66524816023605)) (lf 106994141370981130044981282) (lf 3359067)) (node (node (lf 88859811120685952352403462) (lf 8265060184905422045248) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 140750441873584) (lf 1071957873766400056) (lf 140750441873584) (lf 140750441873584)) (lf 1049465172316979368) (lf 13087653934)) (node (node (lf 33538393350187) (lf 1044957720103157796) (lf 33538393350187) (lf 33538393350187)) (lf 14832738501) (lf 7986896951) (lf 756691606870229022)))) (node (node (node (node (lf 1204359) (lf 6863008537417445982238) (lf 1204359) (lf 1204359)) (node (lf 1062946280693907620) (lf 140746078969916) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 1712209) (lf 17114816755)) (node (node (lf 3154370575) (lf 6863008545114027376684) (lf 3154370575) (lf 3154370575)) (node (lf 31339638579221) (lf 9445471637450629873684) (lf 31339638579221) (lf 31339638579221)) (lf 679963) (lf 3326247)) (node (node (lf 1532059) (lf 1144030862041055284) (lf 1532059) (lf 1532059)) (node (lf 35738222026805) (lf 9445831935316424818726) (lf 35738222026805) (lf 35738222026805)) (lf 7047258149) (lf 3309933)) (node (node (lf 57727649128485) (lf 113263388508236) (lf 57727649128485) (lf 57727649128485)) (node (lf 13893165191) (lf 1153035862406725692) (lf 13893165191) (lf 13893165191)) (lf 13429788191944845590572) (lf 107214866939962))) (node (node (node (lf 10000343173) (lf 7822320294045380313118) (lf 10000343173) (lf 10000343173)) (node (lf 34637770711055) (lf 747672308961034248) (lf 34637770711055) (lf 34637770711055)) (lf 123159329751240) (lf 115457101795695841518534718)) (node (node (lf 5436219407) (lf 8264961095818015064110) (lf 5436219407) (lf 5436219407)) (node (lf 64325524299797) (lf 747687702123823140) (lf 64325524299797) (lf 64325524299797)) (lf 8389402717) (lf 3391803)) (node (node (lf 532511) (lf 8265060179407863906358) (lf 532511) (lf 532511)) (node (lf 35738356146207) (lf 801737494722134064) (lf 35738356146207) (lf 35738356146207)) (lf 9003074085041038983332) (lf 3187075)) (node (node (lf 128104447402121) (lf 1008922873085821012) (lf 128104447402121) (lf 128104447402121)) (lf 128106595147913) (lf 140203773452463) (lf 13826023502))) (node (node (node (lf 13355786375) (lf 10604216350) (lf 13355786375) (lf 13355786375)) (node (lf 1071953480082866342) (lf 9002749776382260445198) (lf 1071953480082866342) (lf 1071953480082866342)) (lf 974937) (lf 70926889590881)) (node (node (lf 14295408787) (lf 1008901982364893230) (lf 14295408787) (lf 14295408787)) (node (lf 135801968418983) (lf 9445534696641506197540) (lf 135801968418983) (lf 135801968418983)) (lf 1826975) (lf 3391821)) (node (node (lf 88255274414894044026257412) (lf 8265060181606887161914) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362592313) (lf 9003083061446384140336) (lf 4362592313) (lf 4362592313)) (lf 9076870068535266164902) (lf 864780749256523806)) (node (node (lf 90068884532267569981440010) (lf 950356287525617672) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 13758980235) (lf 64329148440629) (lf 1597564))) (node (node (node (lf 2885804043) (lf 819747499211669544) (lf 2885804043) (lf 2885804043)) (node (lf 106114751766697) (lf 882783596854083598) (lf 106114751766697) (lf 106114751766697)) (lf 5973385289) (lf 3178773)) (node (node (lf 10134659209) (lf 102262634922036) (lf 10134659209) (lf 10134659209)) (node (lf 12953526441) (lf 9445831934216913190948) (lf 12953526441) (lf 12953526441)) (lf 1876163) (lf 3375457)) (node (node (lf 6715398561535624495238) (lf 116561118134336) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1663171) (lf 9002893914660080746552) (lf 1663171) (lf 1663171)) (lf 7449976939) (lf 116561319460916)) (node (node (lf 59927477723179) (lf 950356289538883622) (lf 59927477723179) (lf 59927477723179)) (lf 61028331806735) (lf 17114783975) (lf 774706005648179230)))) (node (node (node (node (lf 1335435) (lf 819742001653530654) (lf 1335435) (lf 1335435)) (node (lf 26941189349391) (lf 134154579509310) (lf 26941189349391) (lf 26941189349391)) (lf 6510223439) (lf 16846250171)) (node (node (lf 96217938911367) (lf 109962706092076) (lf 96217938911367) (lf 96217938911367)) (node (lf 64325524299827) (lf 6789203541226405904404) (lf 64325524299827) (lf 64325524299827)) (lf 104576584825608356753915930) (lf 3326251)) (node (node (lf 12550627475) (lf 983092) (lf 12550627475) (lf 12550627475)) (node (lf 68723570860085) (lf 9445525692740786323498) (lf 68723570860085) (lf 68723570860085)) (lf 7852564517) (lf 3244399)) (node (node (lf 31339370061833) (lf 1008918475039309900) (lf 31339370061833) (lf 31339370061833)) (node (lf 57729259987013) (lf 1153049056546455612) (lf 57729259987013) (lf 57729259987013)) (lf 130307833233612) (lf 954870336271843392))) (node (node (node (lf 1351813) (lf 9371864810638310735902) (lf 1351813) (lf 1351813)) (node (lf 91277957880799342247591950) (lf 8560081958509419560968) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (lf 1728707) (lf 9445881521099734106334)) (node (node (lf 663601) (lf 837765196256067630) (lf 663601) (lf 663601)) (node (lf 31339772796967) (lf 765702100633337892) (lf 31339772796967) (lf 31339772796967)) (lf 15101305045) (lf 3350935)) (node (node (lf 303139) (lf 116560447045686) (lf 303139) (lf 303139)) (node (lf 69823216705591) (lf 9002839867066505691184) (lf 69823216705591) (lf 69823216705591)) (lf 7047274535) (lf 3416479)) (node (node (lf 101716168319113) (lf 1144030862041382996) (lf 101716168319113) (lf 101716168319113)) (lf 128106595131529) (lf 1076488969238724782) (lf 116561319788628))) (node (node (node (lf 13356032135) (lf 1144001175227432990) (lf 13356032135) (lf 13356032135)) (node (lf 1071952929991475342) (lf 6494019603950962294798) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 1777875) (lf 141304358772929)) (node (node (lf 14295408773) (lf 95665834098734) (lf 14295408773) (lf 14295408773)) (node (lf 9076626847213796245654) (lf 90164114718756) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 141302345441489) (lf 3440975)) (node (node (lf 1026913085091496068) (lf 1008908579166224442) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 4362543153) (lf 1062947375842558002) (lf 4362543153) (lf 4362543153)) (lf 13282128667113555558440) (lf 13087522846)) (node (node (lf 129205167055019) (lf 950356287928270862) (lf 129205167055019) (lf 129205167055019)) (lf 59928551710789) (lf 68727329169461) (lf 139651063988344))) (node (node (node (lf 1269899) (lf 9371783751342576058408) (lf 1269899) (lf 1269899)) (node (lf 105564995944616) (lf 1071934784022216718) (lf 105564995944616) (lf 105564995944616)) (lf 8120901705) (lf 3490079)) (node (node (lf 14564139157) (lf 12885426228) (lf 14564139157) (lf 14564139157)) (node (lf 34638710399019) (lf 9002803832771928522790) (lf 34638710399019) (lf 34638710399019)) (lf 1892547) (lf 3514795)) (node (node (lf 8486322024707295297670) (lf 1008911877701107776) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 97926681115941660810297348) (lf 114354578505788) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16040960235) (lf 13087211572)) (node (node (lf 59927477723173) (lf 116010288382000) (lf 59927477723173) (lf 59927477723173)) (lf 100949364644900102929465358) (lf 66528440295481) (lf 7527055295275178770462))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 819741997224329246) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11611234469) (lf 1098994319367241776) (lf 11611234469) (lf 11611234469)) (lf 114912858267791) (lf 113643749955258445950812216)) (node (node (lf 1417355) (lf 123156577386536) (lf 1417355) (lf 1417355)) (node (lf 837769598262853778) (lf 9003074035555431710734) (lf 837769598262853778) (lf 837769598262853778)) (lf 1843417) (lf 3309861)) (node (node (lf 118759605059720) (lf 1008918473160097844) (lf 118759605059720) (lf 118759605059720)) (node (lf 138001260109995) (lf 9002839861568947552294) (lf 138001260109995) (lf 138001260109995)) (lf 1990851) (lf 3211625)) (node (node (lf 57727112241189) (lf 1144019866925072448) (lf 57727112241189) (lf 57727112241189)) (node (lf 8412670170696942895236) (lf 140746078797884) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16040943819) (lf 1008906383028650038))) (node (node (node (lf 1409359877) (lf 837756400163045406) (lf 1409359877) (lf 1409359877)) (node (lf 61026184060943) (lf 9002650693891923230728) (lf 61026184060943) (lf 61026184060943)) (lf 114912858317001) (lf 114852675792889672658288700)) (node (node (lf 927837191354310794) (lf 11543740460) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 33538930286613) (lf 9002839851673342902292) (lf 33538930286613) (lf 33538930286613)) (lf 1728667) (lf 3326257)) (node (node (lf 1302559) (lf 7084387493895012302902) (lf 1302559) (lf 1302559)) (node (lf 35738356244535) (lf 882798990016872490) (lf 35738356244535) (lf 35738356244535)) (lf 15638241445) (lf 3252619)) (node (node (lf 92919941079177) (lf 116562057658446) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729259970569) (lf 1153055653616320572) (lf 57729259970569) (lf 57729259970569)) (lf 1957999) (lf 107215269625920))) (node (node (node (lf 1006706695) (lf 954849990743326750) (lf 1006706695) (lf 1006706695)) (node (lf 131403519221927) (lf 1062924286098374664) (lf 131403519221927) (lf 131403519221927)) (lf 102762974726248130400632900) (lf 2105473)) (node (node (lf 12013707411) (lf 864786794288775214) (lf 12013707411) (lf 12013707411)) (node (lf 34638307581975) (lf 8560081973902582349860) (lf 34638307581975) (lf 34638307581975)) (lf 794719) (lf 3227973)) (node (node (lf 1400995) (lf 12214829110) (lf 1400995) (lf 1400995)) (node (lf 69823216672815) (lf 1071953475719888944) (lf 69823216672815) (lf 69823216672815)) (lf 16577798375) (lf 3383707)) (node (node (lf 128105521160329) (lf 1144037459111116896) (lf 128105521160329) (lf 128105521160329)) (lf 7969930299079227113608) (lf 16846332147) (lf 123156242038880))) (node (node (node (lf 11342520455) (lf 8264925063722461151272) (lf 11342520455) (lf 11342520455)) (node (lf 3288703017) (lf 792711603903922190) (lf 3288703017) (lf 3288703017)) (lf 1728663) (lf 3187075)) (node (node (lf 1237127) (lf 1008906378532012084) (lf 1237127) (lf 1237127)) (node (lf 66524279136309) (lf 1098968476816998436) (lf 66524279136309) (lf 66524279136309)) (lf 843877) (lf 3359063)) (node (node (lf 88859811120685952419553314) (lf 7822320312737077985344) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 17181450424) (lf 9445831941913494585394) (lf 17181450424) (lf 17181450424)) (lf 128108541542600) (lf 94568939159596)) (node (node (lf 8633913991695749628042) (lf 1004399484933111844) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 14027432133) (lf 2023543) (lf 7084306415907579953182)))) (node (node (node (node (lf 1335429) (lf 10603626526) (lf 1335429) (lf 1335429)) (node (lf 130304007577765) (lf 129749620613180) (lf 130304007577765) (lf 130304007577765)) (lf 8781650092566125297806) (lf 8389615675)) (node (node (lf 1679533) (lf 95669054717996) (lf 1679533) (lf 1679533)) (node (lf 8929061901273685835922) (lf 6789140490831622602772) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 761883) (lf 3227943)) (node (node (lf 1302683) (lf 1008922871206674484) (lf 1302683) (lf 1302683)) (node (lf 137451504222362) (lf 1062940778772791334) (lf 137451504222362) (lf 137451504222362)) (lf 7315726437) (lf 3178861)) (node (node (lf 57727112241161) (lf 13422755912) (lf 57727112241161) (lf 57727112241161)) (node (lf 13893181639) (lf 1153029265336860732) (lf 13893181639) (lf 13893181639)) (lf 1941613) (lf 1008908582051905594))) (node (node (node (lf 4630683653) (lf 105563719991326) (lf 4630683653) (lf 4630683653)) (node (lf 34637770743823) (lf 8560027915313891016712) (lf 34637770743823) (lf 34637770743823)) (lf 1008921229322191048) (lf 70927023726655)) (node (node (lf 5435940873) (lf 95665833541678) (lf 5435940873) (lf 5435940873)) (node (lf 64325255864341) (lf 1153002877057728532) (lf 64325255864341) (lf 64325255864341)) (lf 9224371956932425629850) (lf 3506487)) (node (node (lf 122056462254222) (lf 864791192066850870) (lf 122056462254222) (lf 122056462254222)) (node (lf 35738356211759) (lf 1071950177185005610) (lf 35738356211759) (lf 35738356211759)) (lf 16443547845) (lf 3449251)) (node (node (lf 128104984289447) (lf 139651802185806) (lf 128104984289447) (lf 128104984289447)) (node (lf 114912455614661) (lf 9445831958406169002064) (lf 114912455614661) (lf 114912455614661)) (lf 140203773485263) (lf 1008918477656555596))) (node (node (node (lf 4765048839) (lf 1008893186271871006) (lf 4765048839) (lf 4765048839)) (node (lf 131403384971407) (lf 6493920524759159963662) (lf 131403384971407) (lf 131403384971407)) (lf 9003002018649834406084) (lf 70927023808609)) (node (node (lf 1243022085866012676) (lf 954858786836348974) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 101717107957927) (lf 6789203550022498926628) (lf 101717107957927) (lf 101717107957927)) (lf 1843423) (lf 3408201)) (node (node (lf 88255274414894044227608610) (lf 864793391090106426) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1581121) (lf 9003056039848619868208) (lf 1581121) (lf 1581121)) (lf 16040911015) (lf 3539327)) (node (node (lf 32438747504683) (lf 17046683772) (lf 32438747504683) (lf 32438747504683)) (lf 5302231115) (lf 2007157) (lf 1335416))) (node (node (node (lf 13490266249) (lf 11274715176) (lf 13490266249) (lf 13490266249)) (node (lf 97318524526761) (lf 828740400788733966) (lf 97318524526761) (lf 97318524526761)) (lf 2023575) (lf 3293449)) (node (node (lf 10671546503) (lf 954865381221548084) (lf 10671546503) (lf 10671546503)) (node (lf 66524279119913) (lf 9445777891021384646692) (lf 66524279119913) (lf 66524279119913)) (lf 1892581) (lf 3391835)) (node (node (lf 100617059377319) (lf 112163071557696) (lf 100617059377319) (lf 100617059377319)) (node (lf 565315) (lf 1098979471933276216) (lf 565315) (lf 565315)) (lf 128108541313192) (lf 102265520603188)) (node (node (lf 59926672416811) (lf 1098994318561935396) (lf 59926672416811) (lf 59926672416811)) (lf 15906480325) (lf 8523800631) (lf 756691607138664478)))) (node (node (node (node (lf 1335431) (lf 7527091324072197799966) (lf 1335431) (lf 1335431)) (node (lf 1433647) (lf 140751649374268) (lf 1433647) (lf 1433647)) (lf 5436465229) (lf 17114816747)) (node (node (lf 5301854223) (lf 100067101294636) (lf 5301854223) (lf 5301854223)) (node (lf 64325255864371) (lf 792714902438805524) (lf 64325255864371) (lf 64325255864371)) (lf 1007691) (lf 3162411)) (node (node (lf 10671579283) (lf 15033172020) (lf 10671579283) (lf 10671579283)) (node (lf 35738222026797) (lf 792726996932493354) (lf 35738222026797) (lf 35738222026797)) (lf 7315693637) (lf 3342701)) (node (node (lf 31338833158153) (lf 116561923440716) (lf 31338833158153) (lf 31338833158153)) (node (lf 8486430125394151096454) (lf 1062977062656868412) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 13429720636300764741676) (lf 102265521143866))) (node (node (node (lf 11074084997) (lf 109961766567966) (lf 11074084997) (lf 11074084997)) (node (lf 61027123585063) (lf 8560036922513145774088) (lf 61027123585063) (lf 61027123585063)) (lf 123159329734856) (lf 141304358985975)) (node (node (lf 401417) (lf 100067235512366) (lf 401417) (lf 401417)) (node (lf 64324987297813) (lf 8560036937906308562980) (lf 64324987297813) (lf 64324987297813)) (lf 6241820749) (lf 3440955)) (node (node (lf 794655) (lf 112162400469046) (lf 794655) (lf 794655)) (node (lf 69823350956063) (lf 9002812845468741419056) (lf 69823350956063) (lf 69823350956063)) (lf 7449944167) (lf 3219847)) (node (node (lf 101716705222821) (lf 14228062292) (lf 101716705222821) (lf 101716705222821)) (lf 119311039013061) (lf 140203773255855) (lf 14228414548))) (node (node (node (lf 10134610055) (lf 139648580960286) (lf 10134610055) (lf 10134610055)) (node (lf 8781442908838841073806) (lf 9445471634152094990350) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 729111) (lf 70926889590849)) (node (node (lf 1220741) (lf 9371954891426951331886) (lf 1220741) (lf 1220741)) (node (lf 828762948696850582) (lf 828752495416639524) (lf 828762948696850582) (lf 828762948696850582)) (lf 1843297) (lf 3490125)) (node (node (lf 774711505958748292) (lf 9371864826031473524794) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 4362592305) (lf 828760191998033970) (lf 4362592305) (lf 4362592305)) (lf 1908841) (lf 1008895937332641822)) (node (node (lf 102816082665643) (lf 1004399483054063624) (lf 102816082665643) (lf 102816082665643)) (lf 13893197963) (lf 68727597867093) (lf 17046986878))) (node (node (node (lf 2885902347) (lf 9371765736944066543656) (lf 2885902347) (lf 2885902347)) (node (lf 97318457409704) (lf 936826793187835918) (lf 97318457409704) (lf 97318457409704)) (lf 8120901717) (lf 3277077)) (node (node (lf 12416376981) (lf 102262903357492) (lf 12416376981) (lf 12416376981)) (node (lf 105565532897448) (lf 765703200144965670) (lf 105565532897448) (lf 105565532897448)) (lf 1876131) (lf 3408225)) (node (node (lf 8486322024707362447522) (lf 954868682172563520) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1613893) (lf 9003056044246666379320) (lf 1613893) (lf 1613893)) (lf 7315742763) (lf 123156241842228)) (node (node (lf 33538393350181) (lf 122606687060006) (lf 33538393350181) (lf 33538393350181)) (lf 61028197556239) (lf 17114783927) (lf 6715398556030482104350)))) (node (node (node (node (lf 1597579) (lf 9371765731446508404766) (lf 1597579) (lf 1597579)) (node (lf 61026184060971) (lf 1153051261139943532) (lf 61026184060971) (lf 61026184060971)) (lf 53331750395977) (lf 1144052310303654074)) (node (node (lf 113811198828687) (lf 112161729380396) (lf 113811198828687) (lf 113811198828687)) (node (lf 29140480991253) (lf 801722101559345172) (lf 29140480991253) (lf 29140480991253)) (lf 1810635) (lf 3391789)) (node (node (lf 12550627467) (lf 1015860) (lf 12550627467) (lf 12550627467)) (node (lf 68723570860077) (lf 801734196187250730) (lf 68723570860077) (lf 68723570860077)) (lf 6778560549) (lf 3285391)) (node (node (lf 57728186064937) (lf 9371954907919625748556) (lf 57728186064937) (lf 57728186064937)) (node (lf 57729796874311) (lf 1071986461069115452) (lf 57729796874311) (lf 57729796874311)) (lf 130307833233580) (lf 1008911880586788928))) (node (node (node (lf 1613957) (lf 113260301500446) (lf 1613957) (lf 1613957)) (node (lf 97318524510375) (lf 9002803816279254106120) (lf 97318524510375) (lf 97318524510375)) (lf 1990867) (lf 1153061709118619870)) (node (node (lf 1225023082331226120) (lf 837765196524503086) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 34638441930791) (lf 8707628904894762926116) (lf 34638441930791) (lf 34638441930791)) (lf 15101305037) (lf 3375425)) (node (node (lf 319523) (lf 123157516910646) (lf 319523) (lf 319523)) (node (lf 34638576082975) (lf 96761184485424) (lf 34638576082975) (lf 34638576082975)) (lf 7449927719) (lf 3441021)) (node (node (lf 128104447385737) (lf 15033368672) (lf 128104447385737) (lf 128104447385737)) (lf 128107668971721) (lf 1144045712696787118) (lf 1144030864524427348))) (node (node (node (lf 7305658333200028598407) (lf 94569274638376) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1450033) (lf 765690006005432334) (lf 1450033) (lf 1450033)) (lf 1777863) (lf 17249059040)) (node (node (lf 1237015) (lf 1144009971320422446) (lf 1237015) (lf 1237015)) (node (lf 1107986675685179542) (lf 882795691481989156) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 1013431976714764496) (lf 3375445)) (node (node (lf 1026915284114751620) (lf 1008908579434659898) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 96718788228421268288241712) (lf 1098976173398392882) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 13282196222757367775272) (lf 107212987891742)) (node (node (lf 6862972516324592599178) (lf 950360685974847502) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 59928820162629) (lf 134706416615636) (lf 6420223629252828135454))) (node (node (node (lf 1400971) (lf 105564391079976) (lf 1400971) (lf 1400971)) (node (lf 1466419) (lf 1098956382189092878) (lf 1466419) (lf 1466419)) (lf 15101272277) (lf 3178789)) (node (node (lf 14564139145) (lf 105561169854516) (lf 14564139145) (lf 14564139145)) (node (lf 33539064487979) (lf 801731997163995174) (lf 33539064487979) (lf 33539064487979)) (lf 1892515) (lf 3539297)) (node (node (lf 1384489) (lf 12885884992) (lf 1384489) (lf 1384489)) (node (lf 97926681115943859833552900) (lf 127550328651836) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16846266603) (lf 13087244340)) (node (node (lf 11068532859376786292772) (lf 122607358148656) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 100949364644900102929432590) (lf 66528306077753) (lf 8264925058224903012382))))) (node (node (node (node (node (lf 1106053) (lf 837756396002246686) (lf 1106053) (lf 1106053)) (node (lf 130303739125925) (lf 1098994319501459506) (lf 130303739125925) (lf 130303739125925)) (lf 131405666967695) (lf 113643749955257345633878072)) (node (node (lf 1679499) (lf 11275272232) (lf 1679499) (lf 1679499)) (node (lf 1089973376620322978) (lf 9003083042754686468110) (lf 1089973376620322978) (lf 1089973376620322978)) (lf 1777865) (lf 3326245)) (node (node (lf 118759605043336) (lf 13690830900) (lf 118759605043336) (lf 118759605043336)) (node (lf 102816283967642) (lf 91263626346534) (lf 102816283967642) (lf 102816283967642)) (lf 1990819) (lf 3228009)) (node (node (lf 31339370061863) (lf 112163608428616) (lf 31339370061863) (lf 31339370061863)) (node (lf 8412670172895966150788) (lf 1044942872669356092) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16040943787) (lf 12215148598))) (node (node (node (lf 2483101701) (lf 837756400431480862) (lf 2483101701) (lf 2483101701)) (node (lf 34637770743847) (lf 6125057697579801018376) (lf 34637770743847) (lf 34637770743847)) (lf 123709085573325) (lf 114852675792889672121417788)) (node (node (lf 927837191354310790) (lf 139649520484396) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 64325524332597) (lf 81368021696532) (lf 64325524332597) (lf 64325524332597)) (lf 2056395) (lf 3359031)) (node (node (lf 4228112399) (lf 8264979114614571089974) (lf 4228112399) (lf 4228112399)) (node (lf 35738356244527) (lf 936842186350624810) (lf 35738356244527) (lf 35738356244527)) (lf 16443613413) (lf 3375481)) (node (node (lf 128104447402149) (lf 123159127523406) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729796874249) (lf 1099005860212703294) (lf 57729796874249) (lf 57729796874249)) (lf 69826438094895) (lf 1144021520621748288))) (node (node (node (lf 2617319431) (lf 9371900839435329765406) (lf 2617319431) (lf 2617319431)) (node (lf 131403519221903) (lf 1071931485487333384) (lf 131403519221903) (lf 131403519221903)) (lf 102762089264516544363790356) (lf 70927023841401)) (node (node (lf 7748434236364146507923) (lf 900815591039369262) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65425170161703) (lf 8707655926492527198244) (lf 65425170161703) (lf 65425170161703)) (lf 778319) (lf 3293509)) (node (node (lf 1466531) (lf 139650191573046) (lf 1466531) (lf 1466531)) (node (lf 69823216672799) (lf 1098975073886765104) (lf 69823216672799) (lf 69823216672799)) (lf 15638257863) (lf 3408255)) (node (node (lf 8560118009301034123428) (lf 1144037459111149664) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 8560226109437932765320) (lf 16443662515) (lf 123158389522528))) (node (node (node (lf 13490004103) (lf 9371729708147047514152) (lf 13490004103) (lf 13490004103)) (node (lf 4362477613) (lf 8560081961807954444302) (lf 4362477613) (lf 4362477613)) (lf 1827015) (lf 3227907)) (node (node (lf 1499287) (lf 12214255668) (lf 1499287) (lf 1499287)) (node (lf 66524816023607) (lf 1153011673150750756) (lf 66524816023607) (lf 66524816023607)) (lf 876645) (lf 3408215)) (node (node (lf 88859811084653856798556166) (lf 109964048269376) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 17181450416) (lf 101159230996536) (lf 17181450416) (lf 17181450416)) (lf 128108541542568) (lf 13087637548)) (node (node (lf 1417261) (lf 122606552842276) (lf 1417261) (lf 1417261)) (lf 14832771277) (lf 8523817079) (lf 8264898036627138740254)))) (node (node (node (node (lf 1597573) (lf 86869472083998) (lf 1597573) (lf 1597573)) (node (lf 15906250925) (lf 129757338239036) (lf 15906250925) (lf 15906250925)) (lf 8781650092566125265038) (lf 8523833459)) (node (node (lf 112161729888388) (lf 11543150636) (lf 112161729888388) (lf 112161729888388)) (node (lf 33538930286643) (lf 738671706776043540) (lf 33538930286643) (lf 33538930286643)) (lf 680011) (lf 3260711)) (node (node (lf 1269907) (lf 14227767348) (lf 1269907) (lf 1269907)) (node (lf 1126002723126591642) (lf 1071947978161750054) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 7852597349) (lf 3195245)) (node (node (lf 31339370061861) (lf 13422788680) (lf 31339370061861) (lf 31339370061861)) (node (lf 15503794375) (lf 1044949469739221052) (lf 15503794375) (lf 15503794375)) (lf 68726792233005) (lf 12483584058))) (node (node (node (lf 4630814725) (lf 864777997927317534) (lf 4630814725) (lf 4630814725)) (node (lf 61027123585067) (lf 9445471630853560107016) (lf 61027123585067) (lf 61027123585067)) (lf 114912791199944) (lf 115457138711704186634747998)) (node (node (lf 401423) (lf 6863008546213539004462) (lf 401423) (lf 401423)) (node (lf 33538661720085) (lf 9445669795834234535956) (lf 33538661720085) (lf 33538661720085)) (lf 6510321749) (lf 3522871)) (node (node (lf 122056462221454) (lf 864791192335286326) (lf 122056462221454) (lf 122056462221454)) (node (lf 35738356211743) (lf 1153014971685634090) (lf 35738356211743) (lf 35738356211743)) (lf 16443547813) (lf 3473785)) (node (node (lf 101716168335497) (lf 123159530176596) (lf 101716168335497) (lf 101716168335497)) (node (lf 128107132035271) (lf 9445795942803289505896) (lf 128107132035271) (lf 128107132035271)) (lf 140203773485231) (lf 13691543628))) (node (node (node (lf 9597689991) (lf 9371954882630858309662) (lf 9597689991) (lf 9597689991)) (node (lf 131403384938639) (lf 6493992582353198022670) (lf 131403384938639) (lf 131403384938639)) (lf 8117540287063797563540) (lf 70927023808577)) (node (node (lf 1243039678052057092) (lf 123156980039726) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 101717107859607) (lf 801730897652367396) (lf 101717107859607) (lf 101717107859607)) (lf 1827023) (lf 3457353)) (node (node (lf 88255274378863047984037892) (lf 864793391358541882) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362592317) (lf 9003074054247129382960) (lf 4362592317) (lf 4362592317)) (lf 16577781927) (lf 89620801290270)) (node (node (lf 90068884532267570048622626) (lf 950349690455752712) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (lf 5167996939) (lf 68727597867123) (lf 1597560))) (node (node (node (lf 900812293645844612) (lf 92367030222888) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 106114751783085) (lf 9002839848374808018958) (lf 106114751783085) (lf 106114751783085)) (lf 9076798002143725928598) (lf 3326217)) (node (node (lf 12282224791) (lf 1008908577555300404) (lf 12282224791) (lf 12282224791)) (node (lf 12953526455) (lf 9003074047650059616292) (lf 12953526455) (lf 12953526455)) (lf 1925349) (lf 3440987)) (node (node (lf 127005875364007) (lf 918839885421969472) (lf 127005875364007) (lf 127005875364007)) (node (lf 1614019) (lf 1153022668267028536) (lf 1614019) (lf 1614019)) (lf 128108407095464) (lf 105564055535668)) (node (node (lf 33538124898341) (lf 1153037514090479652) (lf 33538124898341) (lf 33538124898341)) (lf 8707854109071898132676) (lf 17114783987) (lf 9371702681051725103134)))) (node (node (node (node (lf 1597575) (lf 8264961087021922041886) (lf 1597575) (lf 1597575)) (node (lf 26941189349415) (lf 140746079068220) (lf 26941189349415) (lf 26941189349415)) (lf 53331750412361) (lf 17114816699)) (node (node (lf 96217938911371) (lf 102266124582956) (lf 96217938911371) (lf 96217938911371)) (node (lf 33538661834789) (lf 8560081965106489327636) (lf 33538661834789) (lf 33538661834789)) (lf 614427) (lf 3195179)) (node (node (lf 10671579275) (lf 123153356161076) (lf 10671579275) (lf 10671579275)) (node (lf 68723839311931) (lf 8707655929791062081578) (lf 68723839311931) (lf 68723839311931)) (lf 7315693605) (lf 3162479)) (node (node (lf 57728185999397) (lf 123158993305676) (lf 57728185999397) (lf 57728185999397)) (node (lf 1646665) (lf 1071984262045827132) (lf 1646665) (lf 1646665)) (lf 110016824868412175078228012) (lf 1144016570873266234))) (node (node (node (lf 13221568645) (lf 112160789856286) (lf 13221568645) (lf 13221568645)) (node (lf 61026049777679) (lf 765686707470549000) (lf 61026049777679) (lf 61026049777679)) (lf 696403) (lf 141304358985967)) (node (node (lf 663561) (lf 7084387489496965791790) (lf 663561) (lf 663561)) (node (lf 1499191) (lf 9445480653445977653284) (lf 1499191) (lf 1499191)) (lf 8389369941) (lf 3522875)) (node (node (lf 6510092319) (lf 113261912113206) (lf 6510092319) (lf 6510092319)) (node (lf 34638576148527) (lf 828759092486406192) (lf 34638576148527) (lf 34638576148527)) (lf 7986815079) (lf 3375485)) (node (node (lf 97318121808009) (lf 14228095060) (lf 97318121808009) (lf 97318121808009)) (lf 128107132035269) (lf 1144045712696983758) (lf 14228676692))) (node (node (node (lf 11208351879) (lf 86869741076510) (lf 11208351879) (lf 11208351879)) (node (lf 1071953480082866318) (lf 6494001589552452780046) (lf 1071953480082866318) (lf 1071953480082866318)) (lf 974871) (lf 70926889394241)) (node (node (lf 1745045) (lf 11677925422) (lf 1745045) (lf 1745045)) (node (lf 1107986675685277862) (lf 8707691955289546227748) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 8657838161) (lf 3359055)) (node (node (lf 1026915284316102818) (lf 116560715481146) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 4362575929) (lf 9002839868166017318962) (lf 4362575929) (lf 4362575929)) (lf 66527500509225) (lf 1008913529518686238)) (node (node (lf 129205167038635) (lf 1044951121154342920) (lf 129205167038635) (lf 129205167038635)) (lf 8634004080183119200394) (lf 68727597867061) (lf 17047249022))) (node (node (node (lf 5033517067) (lf 7084387486198430908456) (lf 5033517067) (lf 5033517067)) (node (lf 105564995961004) (lf 1044913185855340558) (lf 105564995961004) (lf 105564995961004)) (lf 6510288969) (lf 3408159)) (node (node (lf 12416376969) (lf 1144016568389681204) (lf 12416376969) (lf 12416376969)) (node (lf 1531963) (lf 792724797909237798) (lf 1531963) (lf 1531963)) (lf 1925351) (lf 3440993)) (node (node (lf 8486285992611741450374) (lf 954868682440998976) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 46734412161093) (lf 9003074058645175894072) (lf 46734412161093) (lf 46734412161093)) (lf 7449960491) (lf 1335348)) (node (node (lf 59926672416805) (lf 950357389721616432) (lf 59926672416805) (lf 59926672416805)) (lf 100949364644900102929465414) (lf 16577781943) (lf 6862972508620426952734)))) (node (node (node (node (lf 1335443) (lf 7822257243650597011486) (lf 1335443) (lf 1335443)) (node (lf 34637904994343) (lf 1153051261945249900) (lf 34637904994343) (lf 34637904994343)) (lf 5436448841) (lf 68727329366077)) (node (node (lf 783713206178758790) (lf 116559775957036) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 64324987412517) (lf 9002812830075578630164) (lf 64324987412517) (lf 64324987412517)) (lf 2056413) (lf 3359023)) (node (node (lf 1269909) (lf 17046683700) (lf 1269909) (lf 1269909)) (node (lf 35738221977645) (lf 8707664936990316838954) (lf 35738221977645) (lf 35738221977645)) (lf 15906709733) (lf 3342703)) (node (node (lf 57727649128457) (lf 13691191372) (lf 57727649128457) (lf 57727649128457)) (node (lf 57729796874309) (lf 1099008059235991612) (lf 57729796874309) (lf 57729796874309)) (lf 1067481769849749676) (lf 1008913531800387648))) (node (node (node (lf 11074183301) (lf 8265096195010743402526) (lf 11074183301) (lf 11074183301)) (node (lf 97318524510351) (lf 882780298319200264) (lf 97318524510351) (lf 97318524510351)) (lf 1728659) (lf 1153061709118554334)) (node (node (lf 1543675923) (lf 8265006131814288850990) (lf 1543675923) (lf 1543675923)) (node (lf 31339772698647) (lf 9445498667844487168036) (lf 31339772698647) (lf 31339772698647)) (lf 1843421) (lf 3547567)) (node (node (lf 352291) (lf 1008906380142968886) (lf 352291) (lf 352291)) (node (lf 69823216705583) (lf 936845484885508144) (lf 69823216705583) (lf 69823216705583)) (lf 7986798631) (lf 3506557)) (node (node (lf 101716705222793) (lf 15033401440) (lf 101716705222793) (lf 101716705222793)) (lf 119311039013001) (lf 1144045712428351662) (lf 1144030866671910996))) (node (node (node (lf 1122313) (lf 6715398561528040243240) (lf 1122313) (lf 1122313)) (node (lf 3288719405) (lf 6567833601843698991118) (lf 3288719405) (lf 3288719405)) (lf 2023641) (lf 17249059008)) (node (node (lf 3691241495) (lf 1144009971320455214) (lf 3691241495) (lf 3691241495)) (node (lf 1107986125593821334) (lf 936838887815741476) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 1153045214564942040) (lf 3391829)) (node (node (lf 1368103) (lf 12483231802) (lf 1368103) (lf 1368103)) (node (lf 141300197695665) (lf 1153019369732145202) (lf 141300197695665) (lf 141300197695665)) (lf 13282196222757233557544) (lf 1144003926154002462)) (node (node (lf 8633913991695816810658) (lf 1004403881503293454) (lf 8633913991695816810658) (lf 8633913991695816810658)) (lf 12249124504285802504266) (lf 16443654372) (lf 756691602306826270))) (node (node (node (lf 1663115) (lf 8265060171711282511912) (lf 1663115) (lf 1663115)) (node (lf 32439284441139) (lf 1152999578522845198) (lf 32439284441139) (lf 32439284441139)) (lf 14564368585) (lf 3195173)) (node (node (lf 101165137297544) (lf 105561438289972) (lf 101165137297544) (lf 101165137297544)) (node (lf 34638576115755) (lf 801731997298212902) (lf 34638576115755) (lf 34638576115755)) (lf 1990891) (lf 3162467)) (node (node (lf 26940786663461) (lf 12885917760) (lf 26940786663461) (lf 26940786663461)) (node (lf 117111478853765) (lf 129749620342844) (lf 117111478853765) (lf 117111478853765)) (lf 15906726091) (lf 139648916504628)) (node (node (lf 11068532865974057410602) (lf 1044951123838697520) (lf 11068532865974057410602) (lf 11068532865974057410602)) (lf 114912858300615) (lf 70926621024313) (lf 95668115193886))))))
set_option maxRecDepth 524288 in
private def p18675 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdc41ca41df828a077a0f1c14503c507860a281e0881b133c2064409899e1022208c4cf0821190e26886428c77134431d463f89a218fa145c14705150a360a3828c8513051c1444287828e0a1a5dac147176904be269812e8257134c095463d89a218f2320c4d10c8130362418c0c982f051460b468982861a22004c201001132d60118c4f01c20402659c4bf09bf133424184de9773134c5dc438f871e11ba096c4d3025932066408604991b134464644f989f2159a658c46d020532be15682b515a919de3598676995b0ecc2374c0d899a32b2362cc0d0d891bee39f86d58df61b52371c6e30e7d15a62928568995b12f421584dc995712f421383ee99531844264833b0bda18c2223c437088d329e26684de9873134461c4ca581fe040407382f4994711ac08046e38df61b8a63dc4cd18f519c635f86708daf1d1436b4c57828a315a165c345059532862ab847b00c20e2c20c83a89877134461d4c9f89a630ea165c16105951ce630282d785ae1ce264ecc8f0c090b5e39d872885ab0b5423682d6993718342eb8c998636189264bc0d701ce12040814c95893e12841854c93886e17542244bbf89a62efa648c4070149323e2af8728991b03bc5dc4c8b8bb21812644c2c90d530c0435486b38e761aca643c60918a13216018808e8d4f1d143534c8381c631a2629c4c118a516be2d78c7e9823181460886a699031d0c39346e58e8a1b9422c4c7f8bde17cc2854c7d899a12fc63dc48509bd31e62688c6908da18f25f6c43917d931de064812298eb134c0718bb8977b17a41728bbc83b704c40ed4283821a31620edc30b061a0a0c0ed4c738a9215a2638cbb70045114621c845098df0ac45694c6d85921aae39686aa98d7134431e84ab025531a62688bb898cf1854309850a968b08c45a24c6589a2185c3214c638a3e1672226c43908991be637d86f898c30e442374c5f8a86147c2b44c5d8b5e16cc2854c5b8c1a0c5c3124c5989a603bc0954c47897e048a357c6bf0d5d1b7e62386de98af16040f04c558de61d0e3a2874298a7035c0914c51899217b41a3863083b7076c2854c4f81aa03440114c4d8e761ce2370c6e10c4a1cb439e43ab87561b7c39d86cc98971cb43704bbf81de2efa61fc4c90c12192c61f863118931ce4623c73b0e8d311607181029887039c081467b8df619ea620c6f90df61cc216cc0e70bea0b6261fc64b187b18243124c3b81c62efa2d1c4cd0b45053e017814e88ff11fc260844e97c301f41258be08aa315442a7846e9873185c2fa863c9827050c2a88c12986f140c27b805102ed30d62a48c338a3e159a618c5210acd18b631685a8982f160403e8c16984f0af429e8c2697e315342c38bf102f530be27f859c985b147c2a48c23835a159a38ac1470e291a5e2bb823100e60742344c2430a9206b45f444e7809208a409d84e702ce1394274814d184630a2273c13b0d121a2c39987350cfa1a5c0a684e7185130ae0628285828e0a12614c07304520742228c4bb08a1309e09d8181046a059260ec0811839309603e808e98471a5433e4c21828e171c1444c1f828e172c14446c78de21b1a60ec23f03c1306e601867c87c70f8c2564c198722008a221c36d08860dea351c67f0d4609aa60bc20903c5305623f846e9827016c0bc470780f2027a08ec7250e0d046e08e811b004530463a28726981f1a643348bdc97ff161c0a08081049a2ffa606c7250e210e1e1b783ed070d302e1b6851908860df20adc1410a4a056a604c14102b5301e2a48566980b0dbc1c34be980ae05da351c7350d45055e0a081568e2b03145f4466b8cd61c52601c7330d113006102815480870504021853102b51a362a185668cd319a43464bff840a07820e7c575039d2ff613586890e661a820b8c50b004605c428580230bee03c416e4bfb8e6a1a5a5f9c1a117f500260d08141047a00240ac84ed09de2fca004c007001205dc27b81e097f7082c0aac141007605525fcc11306152fde2978bf682bb05040ae4bf7828200ec0ae46658d121994381855897eb050429281568d2b1ccc34a4bf382ee2fc600881e097df118416e4bed898211425f5c7250d892fa62e3828a97cf05040aa4be58282010c298815897c71c44340c7250d012f862c381e097bf165434a87330e19168e25d847d09b916862d084ef0b452f7609f80490452059a053c4590cf21cb437440a5814a00440534bdb90a202544d44bd9828e043c089828a8e5f011c29d81668e4314842ee456f8ade20d2367c72f0e421b3a2b7c7e90aae21422b6c56f09da15b2516c18b02fe28b25ebc4cd084e0f44205440f899e103a5eac5870b752f0e2c481e0879716142db41318c3618642854117978604c408b8022878f0f2c22e83c697a70504298815c8b0b16142c184ac97a3043c0888022979f121c0824bcd8dea157e39d86de8abb157c272855c97970f542084bc98282050c0e4463589a211bc31a84ac978f133c1c683d1084a102a207c38d081d16fe30b863e8b7b185c2e5828a83cb161c0f243098b7e13dc2de410783ba078408985890b1612b207fc10708c203fa183c30909560c1a5e2c5350aee16aa5e1c0e9022a04c25e0c24f02f52efe08c812a977b09fc1644bbb977604e4099884a977720bc09a897a977304340954bb780f601fc2564bb5818a0a225d9c13b029d) (ReplayFast.packedGroup 6 0x13c0504d6f8a9a2fa2152c2a505522b926b6c02717652f8e5f185949ad709340f044e589ca13a42ca4d69890a040a560c2a905262b02614c6471851359e01b852307760e0a6b2c26f0b712ac612081e09463035c2274a29872e1592513ca290326062c0cf8a26945328a40cc8185146128a65588a289ac70064144440b881616ea6b0c1850299357e0c2818b158535762c381de9ab701a40328022956306345584d59836e2f9a69dc80f1a76206a6abc91712b609fc49f4d55826a209254dca9b1aaa2b441568a8a9aab0aac1548a9e95372d5c54d82b51599055e295815689b3153426c45458a8a17e2397c5e70e5d12c625884c49aa713d428385de9aa313cc28285de9a9f203c2f488049a9b13bc2dd4d4b82f617cc2a68642891f123c6a4c09507f1351e2ef852d089d351624f84a10619350e01c803d089d350618e891899930c34664830698ff31fc3204d1b8076346a69fc60d0c4934f603c80a29a17319c2d7c63d0b5e18fa143c4f1050d1abe377868688d7118423583c88257037c08acca90d5e342a074c11501d204aa69dc27f104934e667783788e6704543994b3383d22cca354c10b0636183435446ad8672037c5de810b0d5a19ec0944d378c8a0d9a69ac60505ae18a2699c40708610fee1e683fa9a630a241854cc3894e18fa657c0ed195d1aa613f83390d522ef2635c65b1986329c22f846118d5330e250849f198618f2697c09d02592ef606f8bbc9a5b09fc19c831b16b134ae08781229a53044c0914bbd86722ef2693c65309663422692c5e91a1d189e2c786269a13175c684490d8bae17544864d2383d207dc0fa8b2a83df07bc0f88b429a4314bc0ae4d1f9a3e0d2419f88129a3f1fd41a088ae905320a419d83470fed20a61a18337068a20a2319c38b0c65315662a84c49a3b12d42244c6f877a0ebc23745478a8e1514237413f827e07a40a74b6583de07d458d4af395e62d946378b5e96cb0a6c14f8ae695e72bcc5b28ba49a3714ac108815c9a3312bc6664d1788ea176425a8ccc9a2b12d42ec85e91999111e1bb84468dc71b8c61e4bc384e609c45e14d138bae32063048c810c6131063028c41098925062f385e9128134461858bc3060d315e1048c5696cb0a5c5b2474d83aa0c32285c1d70a151abe357874c9a1f11d4686c5d5096e3332685c33b1779342639c8c9a98db17b463687489a0f01b417880e7179d33e60898cf886ff0dfc06d847e9a0b19ac2ca4d038baa1812680c07d03c133fe1b984ac99fb176c64c4cfb8bce181264cc60d193133e630b830a99ef09142dd4cf5898612b2679cc670c7933c60a98cef8d921a1a2d8c64518f916b62d885ad0a1533b6294838299d712ec24285a307ca113a647cc8f0c0133a630686e899cf037c64385ed0e8311643a446b786021adc3a04ce58b8a177a671c0e500dd3386172860499bf0e342044cdd81ce041266dc06501ca040266cc45f08da040204dc03d0701025e04b809b0045136602b84d899af130c5e8812297e317b45f84cd581c604ba669c0e3020933460728cb4999f11a420843ab86ee12d41d58446999b32742244ccb807a0e0a664c5cb1769331e3718620998b01e40474cc388da04aa630c6170c79015602a8c6088af115c3024cc1976e023a65fc5730a1a156c2ca86ff0e0918be30485e70c5d32f60438022997700dc1c040f18a4e1672075c0f101d52f365e6844499731a9c5de4735895e176439a4caf81d2008a614c5e717e31824318463388b21d243194bd38a5a0e0a5e0cc8f0889178e1e884088bc3178c27885e0945b12fc26e47458a262eca39dc4af0ca6175439ac4c5179a1122399c0e9018d1cbe30886308e5b148c1c1472b82da0b72392c16d05a91c8e0198037089d1c7e07884d380a611ba075c0eb0045045e2698116820f051408342cb8bda0b2a316c5350c591c7601d8bd28e2f0acc657414f8a3a053a387c13d18511c2e0a28bf08e03062451646bf831a1cba0e7c13f039d058e09e816289b3050c5e04167827a059a0b5c13d02d5059609e816483a304fc0e841d3827e074a1bcc36d06f10dee1b6837a86fb0db41be414d827605320a9c13b02a50fe626383f8889310dc2244445886e1112262c4c509b118c626486308253132c094462f899218ba319c4c90c650ff626383fc87ef131c1fb43fb898e0fea0a8c13b02a11ade35f86b6800b1c9400246eb8e6a1baa361c7350d8519fe39a867e8dff1cd438744598e5a1162378c72d0e55170e39d85c28dcf1cec37346d38e761b4a34ec73b0d391ba63a286e88d631d14358469f8e8a1a7a35dc6bb0e3d1bbe35d870a8d931aec364466d8de219b235cc71d0d7119d638e867489d71ccc27546ed8e661c5a2e1c7230b8513ae37f84ea8dd71c04275449b8dde126a374c6eb09351b9e376849a88b31ba422c46678dce1162002c667000905a629d813d02d132de071812a88ff10e423f4c0b805a302a34bc13f0d2d30760a28c1c97d3050c5f44be1828a2f825e1c145178516fe26885be9797133c5e545bd828e16f20f2c14503c90e161b78384818f10fc0634159828205620bcc14302f105ee0a1817a83bb05140ee44e1899a138226ec4cd09b905de0a1817682eb050c0ba4173828605ca227c439089d0f5e1b983d687030dbc1c0438386de0e0a205c4cf0815138e26684e2872b)) (q (ReplayFast.packedGroup 6 0x1cbe1a0872e8c4f0c7431347318b1e0f7a0e5cc7503951a7e48f82e51a2912c62f38946818704345dc812d00f2030a20ec7870f12008a0e5c1cb12f204d4416423b85ca23ea0fec45f18c1072e6d984b90396212423c823b03fa206417780e7192e21042ea841d106a121c081880d0192108439a423b88f212c439841fd8bd211e440685d719c1072e09a891503fa0bbc64b8db50bc20f640e5865d16f20bb44428d07086a262c20f8bac839704d40fe84b905de17d407382dd02be0b6464b89af08ea24541b0845d04ba03240688c930b7a1b746258643167a1a7c39e85a5119e326c04989590476044c0e5830c88bb17d407382ef01fe040c2438dba83fb0f640fe8135127a27044a08915068e0b946898475135e0b2606b8d6083fb04d449e89150bd2037c35482e512b2044c30b8cf918a60c3413e89af0396277468787270e520324353869d059211741a182f3119e22145b088a10b1e09940a481fc89631be421084b09b4b17a46704d61946213042408d611b4a314c01e852d1672177c6d3850717a1117603e845d1b560d826ddc03106c20b746dcc1ab179b01440374621989a157c25c84750baa11143108602883b10741bb8bcd098910362068411071a10d26dbc73706821d0c6144db58baa175c487462187b618826d9c9bf1b6304d44294dab98ca080c5584c1185ca304268ac9471372345448f49519b56247a095c93112a204ac4804daf890235820e6c1cd060536b6391810091230c842eb862481b709a4133885c81a7034c06d8022862b0c4c18b8315112136a616b862099a3051403e8022962f2b1c0f78b1696c3185c3a64b319662175c2ea88f8966323fc2ec89768e9b044c3a64b1f963e2cc45b082fd16fd2c7e6688b2b05f22c7a668c2ff05f62d6a658c1e309de0572651c371087611ba5e0c47517812cf61228642967328c42408bd31ac12cde2308cd0818f0384063445b88b61194081445d88be32c216dc14702860b6a1adc45d19450d661ac835706a60d6c59e4359966e2ce41ac8b66966f0d541a78b3680bb0e4402e4c8b809e30fe018806e9437121c080810300da0bd24efc10f028e0a342828bd093bb11d464546e793be277423746b3890e28c406b83b90201181e3a386b30601180e21b84b50dcd114e30184530c0d1ed62f384b90bae0c8461f43fb81ae1edc3da8c4e87ef263c6d4894487130f341fb83fb0712049c50d846e97832f043034ce9821633a2608c5e918222ef26d5c991128e26e46d4c5e90f75113e23a844e8e5717d407382f10e552f2e04c8bca9b4f039403381009b4307640ea808e8f7711ec25a83770bb21eea6b0c0d717d935662fa85ef0511120e241842909b9347e2c787f0950f12e41bb8a86888f12d422340c381da030c011473588f21cd21d5c473075532ae2898d60854b0ab415241ef83d207ba414cd1f0c5620a2311c4af0c450e162968384993b150c6194ab18b0e2ac260ac0351ab1053e09d814e8e17092c385444b88fa112a5d5c2ef01ce35a2577c5e70c612b5e21c8c14950f17543ddcc9d08891ce62f38739187911361b7850509e61304226477d8efa1eec15382b115ad1eee5b48b9f05562b8a3becb7715de0a8c5cf47738f761dcc2ea877c8f7717642eb87ba8dc3176c370844895071ec42c7876694a71d1c626862094631304518476386de0dcc655416d9b420dbc28284fb09e61f3c3e984bb097e17743db85d5090a13740b68429084e15943d587b106ee2eac5d4858f0aae1d9c3b18a2585e6169e139836082db12fc63d865b0fae121426e86450fa61f3c25d87b70baa11d421b84f30a0a17746d08501003a13ec00b84cb024a02843d985b7012a2a1454385a70ed628943d88c0d0aca1eac541838b0aae339c3b1878904e205b412c4a25801e13cc1ec858f085e1d9c1378a6b016a28941e0806d15061d8c0c98c0914a512ee1b7850509e611f425d844c9b4b0dbc28284f3090211362ef844c9b4718742564da189e614042ce808d0b35113e2ea844e974f0d1c5d34ab5854a0a645b64a3b95362a941488a90946b16e42084a27836e0562380ca2714761c0455a81911469367e24383c8966709bc1b14af996662b3a562c4d108760dc4314c5f50c5128c62408a309477289c51d8ac503062be2663c1b917e918a6073846e8c4711c4262444f896e331c224444b8976113a1c2c44b0709122e311848b0c511cee23c873a9ad702042c38d6a91270d1c1a0889298af001c008808e870f00f42948386943f26f44e48649139527c650f8a1903f627c24eac07d18ad0c3e0a38145061d1afe09e86be93a327444ea46af8d5e15626cec07d03b9366e2a481749b2f14940de803502b127ae0d98d9693b3070c13d49d193a227640c889ea93a3064c4e84a018a9a05e24f2c3c100dd27564f289d5033228026ccc0850045365e2a48d9580a205e26c9c57503a127460cf89d09b2315340ba4d8f80ae05ca6c6c5730b2927f61f98bc493eb191c46849e793ce27f40bf89f4806700cc0374d8b80a205da6c4c05102e521d66c487ef068621d26c4c349068a1f826c3cc1b1af536160238d789b0715340bb4d81857a05924e3c6590caa271a6bfc57703a135f629a855a9af7012411b8d788b87170c333486190c2219c1a087dc9af314f40b34d778c9a26fa6bac1671ae7156c37786929ae3) (ReplayFast.packedGroup 6 0x9ea11dc23b0f1231f4030865e8477110403081331662122c1c4813300c208ec495448b871204cc24584750f1212fc030892b11f617a43548605129621c4394448b826601844bf438982661e2425a84750882121403080e70bea2b14598838905c2040c08282db01921124625873d12fe23ec176848b10fa22640328dc8871301843c484bf026625fc2208b3101ce12d423a8437090a137447d83891296183464d831b0e6e1b8462480c9079a040c17887ba871301843c484bf0266110459885e10bea039c24284dd0826133430b86430b4a21c436c83890f7625c41788407112d21c608984750abe31dc68e47bb90fa25c4471842912cd1e2609987888e6b1cd44868918871f17dc1c7478f840a30923c4c06112f11dde2fa8c648d4f12b403f8b368d3f1a9c34f4735921a17644d9469f8e4e2772313c58b07ad180e37884568be7175c2ea88a887ef0fdc6da891c8acb0dc460c447d8bae244a225c4bf083b11f46a1844a83d307a457343fb86460c7447543db85ce343a1bac51f0ac90b2625c862685271754312412b8be6190a034cb6d055e2b62030cdb718fa196c25f8485099a04941ec8d6500c20b8417982c90256044c6948cc90192034406a80f501f2051403e8dbb196a01a42418da1014a01740b9843d094634c2034c4b112a20a4c2b685e107ee345c03489891276155c5d3412b87b231f403082c905e60b846b2865b025603242588bed0527243c687891c825712140958da7024a31f46238111097e120c05083d90592178432d829311e2247c485891d068202546da8a80852731f432d8d6500c2311c08784b1090a04ac6d38125022212fc24180a102120f6416485e106be0bcc17084cb1b8e0fdc23a84b513ba1ca42af844506ea0fec6e08735089e2f44149808907b61e2430189610c2227321fdc4851b4e0fec018846b02010fee0b68023083a1e3c35487d082570f6463e806105920b846b2865b09622544095847b07f6243c543891c87f71eec6e34069911221c444182e51a1d01861ec8061097e34a406a81131aca01a41b043f79b6a17644db4293969e02bc54240699a6a3322030cd6518fa196c034829300c20fec03383f689f715440bc444f89e613ec2b343fb98fa01a4242865b052604146b280e507ef035c06483f71b8501861498d6500d231f432d80d7019212c403043f7810a035406b80d1019212c41fd841d16f211d41a3869e852701a46b284bf090a137463e865b024a040c07f80e101ca0a141fb8483077201ac5188c47022202840b68bd102821784258877705262fb21fbc069090a040c0728c3f01fd01a66b2848518fa196c2668069089e03cc03680651b760fdc0428273038e313a1fbc06d01920f646b083f69b7713ec28285f91945113e6b2806901920f646b0848518fa196c08280dd0b4e113a6d1c5050a020dcc6d144fd89ea13f42b243d586e60f54627444f889e25144b089cd022a24721fbc44f128a26dc48e82e507ed01a61ec84bf090a133407f845b19b601a40368c470956330413981c702da2f42149cdc71536176414988969acb31f432d84bf090a137426683d905de039c64b8bab020a178406a8dc502260d846748d35060e0c340a384a3094e186c6e68d650906019c1d8846f0bee0b4c1e58dbb1b9f34d41378cc504b536ee13a808502da313a6b2cc8b006610bc6dd801100a617dc0478d650821373617783611a6a0c1c0a38113061a325c0738d0704e606dc0e1809b1b76023c29985f7003a04c26e2cbab01a203241778c9701ce12140828c7d0cb637146e58da900a2370c0a1808504de313c27d81769b970bbc1b049138baa244a5bccbed123a243c48f84b916f137260428c4e80c32fb4487886d00c224025f6cdc71a2e0bb4445887917da22226e3c9b9136e2fb44ab4dc5890a2eac06880e705de04141b081ab1b5128d627d83710a020dcc51a4dc38bc2113c48e8889136e25844e682ed0bb20d045b8406180c2107c2ab83aa9b8313d427e8566838f13d427e8143028215940e348e585d22392666c475199936fe003808e9b7b01e46d54db7869a072a6d9c20b182936ae027809e96f330a423a8b789b530b7416a85f10515358606b8a3105e603fc03680371671126e22c849a9a8f0f042b64ca7872611ba0b9c17302ea01642a84bd38a8a31ba225c47d08a22f4c225438387721c8c1c14ad78a5a332a396c39115ad07d60fa8af083fb196c0fe8ca6876f0edc3964d158b7a12b2649c27106c12fbe23a8c928e6b147c39a8c3294df044c529c6170619225e5b8812714dd1cd627b859a8c4309bc1b0444f8972113c2ea889f12ae1cd44dc444f8972132c68a844f0b1e229c44b810b0c41113e68a844f1372255c1a0860914a51e2625c83d90b422fbc2c7888f112e1e244534bef9a2a2fbc5cf85e712c60c6c48f46218682229c310889e896317a42584d358406309268ac60d0c12258a689c5f50c81294e5298c2899d3083c2d04ce188f634d2624c4cb19d10576295815c97df36a43024bed89721e22245c58f0646122a5e0c52f18112de636f8c929637179c6894abf965e2c6c0fa8abe967b3054573473586821cd24a0c4c11a8e2fb2471c557096a0ddc5e047898bae36dc64c46218c421d1c61446b18baa175c47143038d620c0a313c60d0c4d1e1e22f8bee8e6b30a43048c490c4d))) (q (q (ReplayFast.packedGroup 6 0x14e4ed8a2d090a014c23780f714c20d4c0798a4d0182178453582ad166223f206cc0e101ca033c668814304a1014e1d880530729033e25f83d4818312fc516848514621c8c1dc83e51671009603f821518fa196c24284bf145a036453585e1088228c406b89410a5a171c52f802507ca0e0a012ca4d0182288465280ff004a05f406786730cea300c3418d8514ae06c40d18a67149e144c14e815081b331f432d80d91832299414dc34f14c5036663e865b01b2038c1fb80e318fa196c2a585cd1b5e31f432d85db12ea0c8453141e58f721dec2ed87d881b331f432d812f0b9a36bc201407f93b631f432d8485097e28b426880d9022630ec30b8401095a298c6298123061e304403f83e10bc2035406884fd14d607941fb829b14be2ed46ac84ff08de0ffc1eb41e598320d3c53240d998fa196c24284bf145a13440f285f501b116162ea85d71015100e1fb84030a97215c09989828807176c4ba813310850fde47e8133101d0cce1fb89c91236176c4da42f98be622b446640d981ce04bc4ed8a6501b2178453582f906662cc44614333866617cc45d832910010cce45e832910050be617c8333064e209c41285d5103d0be659882f881b3039c3598c9701ae03641788bed02010be6417833d1299079663e865b090a12fc5328cd514c60d3c2a581e501a2035c14285e114be29ac17c829b166223ca0f2ca6513b6048c255807b0806295c113823514b60794534454b916e1fe419c88b0880713446a58cdb02e5100626880e70bea1ddc201846f0b0a152a1eac0e109f90f4e2c2840107ad071e06880d501f201b403281c700460f541e9842e919330e40ef8d5d0c7507be4648d2303de2c52464cac315c607b455d418196de2b9c0c08b108e2f0184464406995461c5c0344acd85622b325e7c29b0cf52b96572829505562b3a572cad5053e2d52569c5f505b216f431e4ad189a217d423784a30c792a7e11185aa818712fc09180390185181625e86048c0f09fc3038ca8839b183418e81cc8d6f17a467346258c1a1adc3124a2d890a28b226dc0e500ce2f3a02ac2471a66101c26d8d3d061210bc31c8054953b303c38748c5849215245f4465187ba0e841bc44e3890a138a230c461059e2312327c64f0ca12a2e1e18cac918b304c0bc805908dd22fe1dd8ad288af115c46288d10caa22fa462c6571181115e46d88d30cb22312157cd8702a10a86329845685330a641578a9d05620a5c54f429995160a6457282a1159d0a6614c82b315a12a2e5458a8f05362a4254ec2af153a0a7c55542af856a0abc14e8b5c9b430b444f54d81809e31d40504d65877a15b228dc51b056a00ac0a84d618a260542698c6930d36338e0b3800303a12b4e291856a9543121c2b2802300ce0f12368c6d107bd1fae0818ce301fd168e09a87ea890336bc518852d01ae130424080ff0706168a38fc4d10bea1c7a549cd3115422a4c14c8ad295430abc14b8aa09a632b9c556829d16bd271e52483a51719261600e800f011d25ee00d800d011d19464bd89bd0ca2272a327c64f130219344bc464f8c9e271a4bdc98512f5312e5a38299166915fe4438653111115f618d8c4a8acf2164324885688cf159c2cd83c90afe15f423384ac9a3b194c68e49d182e605d42a489d09a4f010c6048525079134762eb84569a33194c32389c08df31cfc37c862291c705044718c089a2f00d40ad4d1190da155c48040d9890203646d641298216037c19c81289a07143429d83a70ab52db628886bf15b30de4546c6c30d151cce03c80230e6636aa40ec1871b011d2e2c481e28cf719ec5688b5d05462d5a33dc67b15ca0a445b6467b851e0a5c56c4631826a207224cc2ef192d124e024822102cd124654682a115b1077e2c481de814f029c31887490e96116433d84930251029e24c8491014e04a267fc6170c752a961d28378840f081c0ae4aa395462a941588a8c99e7162c0f04ce788f2349a672c113010e02346884015802a006c04f49df8226277a222c4710889111e2398446999f121c6d34c8f88ea346263bc4c919cd31c62fa8cf298b7333c3204c4b896611c4370443d887e10f41444985930a19244c14c49978e091c5d34c4180761e3a614c349185130662e68daf166122b62ec88ac982310ec67f454b8a9616ea5f7c4b318792fb638f806e888b12bc2224bc987c212b25dec6c30e092e9e1e8842519bd1dbe3b7877117a122be647844889fb11940728c70870b13f45e4404180820e12197c32f115d2de635d8692969f018443f403f807e2f9a34fc5e90d3e2ef2543c4750bb23042542c1891b092a062d6864293bb051c0a28306936f175c6d2495189ee16721fdc3fb1131114e1768452922730a436f873c921b12dc37048f1809e008a475c4751a05074e11881d291c713cc01148af866622ba454c51d02a5225e02b809e90e317d416e47bb8226314a3c4c0c90e7b12dc5f744538aae114a394c4b718b51a9e4c385571101181621384dc8c071aec34344578966114623c8c40887307042b6441d88aa115a201c4d10bea039c632840308dd08ee22a860280c31e2403080d707b212fc20e848501ae0f6451884bf09ba1144296838306de10e41bf84850202039425f84cd0c090186099823b00c225ca302cce50bbe141c5e886a6891728c459c80d7006e03fa1c4c27916c2) (ReplayFast.packedGroup 6 0x214a084cc7d097e019c32284d500c204243228c7504d1042663e864509aa01840848945191a214a084cc7d0cb6019c17e83d9145a10bc32284b9021230ec0868c59127624a423a83170c1a286c47380c90dc1042625c83d9145a31f4217864509aa0184033800f0cb612fc40c883d1082341c40684c7079a10dc23a83890642208c3068cfd0dc21cdc06486e90212048a17ecc7d0c8a135403080e301ce20640718c7d0c8a135403084bf04d317a4173884110a611d425a8d0f101a34240d1c0c91a52208a033cc7d0cb625f426a8c7d0cb6019c60681a280cf31f432d84d500ce068c4be40cf8ada07040e180fe80cf31f432d897d18fa191432d8a2d084e003c20984d11832019c47d897112ce25fc1c5826912560bf406742698716104c322830118ea1cac416838910fa02544a5826919410c0604682768477023413d403381ce0b74082810300a200ca0e3c6cf1941019e23a847b00422592007c00f00ce31f432d864509aa303463a897d12da0184416400f80ce003c516841318fa196c3228485038e109c63a897d183223ec4b8896712fe20b41c5847b05fa24ac073823b0db21b6c2af86f108a621f41788c9702061e244b9423b871611ec17e892b012a25fc6a483fd092e125424485a50eee252c18d823b1932230439b833d043a0c0a17ec4c70bd2037c6d287270dae123c372423b871602544bf823b04d224ac650872b10f90a26064890c84d31b2c36686d7189a0fe42448c9a847702bc35641c780ce31f432d897d18fa019c32d84d5034719144b68061019f31d44164067819e31d403381c6818318342eb832105d609fc2f4823a80cf003c63e864500ce098c0608b610e5609a4099880d0346208c40c885302220bac189860d0bd2175c11dc23b091a2244684873708aa32e211dc5e90602322411d86b484d304cc428426782661d6a0e3c1330fe10446406882304fe2062067c267001d030609987fe80cf09a409987e8804b036c44c826510f9003e26880210666003a010c4bf145a1214518844d01ae36bc6a1894107ca2b5c28385c5019e1aca007c02518fa196c24284bf0bc2003c0888067023e310c0104067890a17840888b3b18fa12fc32d800f168e0d5c5028025145a134462380d501a203042568067038e0412060cb3b0b7a2d2c16c80c08223121463e865b004a178425f800f05e200841708a050c8a28b426a84d1168e311c06480f517722d2c1a782890222260c497897710621a7c030894f12de185c5e441118c8a0c8c18d8899011a044417e882f129a24b41a18b6111850bf617e8d0f0bca17a4632892485fb25a4030882a8513238447f88f91a4a23f2010c485021a044c087811f050a336c54c8b47166a312c010828919a22f4458c82fd0ed90a2604483150266201a010c1130ede23fc04483fa801f005c0108505001e2b14144830f16760c9c086811f1532312c3a881330edd0c9e1b98371140a18d407a8122861f0c3c1a98b4a861f1dc43d182e50f050bd6147880e80d701ac40841e58ee60792158c28f055b20146a78811101e0f6c405428f851e215c2ed8842851f175c2ec884481b303641478813064e1fd2147c325065a1fda0d1c819064a208a088c4d10c6e2edc1e984ac80a70034007803d079214cc2178c67150100960128c7d0cb6121425f8a2d09a2329406a80d101ae178402982f5020a047c03385bd06b2068c59d8b471696030659a828f05722382033c46518220f5425684f50282051428183e10b36084c6604053890a31f432d8025194a034406a806702822f9c0298d27010a1592029cc7d0cb612140128ca501aa019c5f3815b01ae17840688a2d010a238c08f808d18b210bc1c980530535019e63e8067090a009432d8ca501ae034451685e1018215b432284bf09aa134408f8c5906662d345a38ac9147a15bc0cc88871a22018414b8239166a0f8468a40c18ada28144fd89e313a627fc1588d11033221ba033c48518fa196c0128ca501ae178406a84bf145a303408f8c5900ce28144fd89e303460ac40998811101e01ae2ea880a80cf2b142fa80e709a20a6c1c78c6f075a0e44033801b010a2edc2d0853318cd019e65a808f09ea05142338212804b00940648c47090a00940648a2d01820ee423f85e100d6019c1d88c7d0cb6134425284ab02220434089810f11c60a6c50d82f5050a0c3c3b7813305590c3e0648a9b15820a7424842ad8e9e1d44067429b89a218a2128c0e509a508e6353899e81b30ca419740c1991600c4516806f01ca04bc01280c9090a1fac63e8d470cb6030417a85e10e3e014e4ff8251140900965168c7d1a8e196c14d802500a603042f082390062068c03780e5025e036407c835881b3036454b423980a60a6c0128a2d1a8e2d3454c80f3025e15bc0938b4a80a728b41dc8a3100a6178408f83331531014e2428a2d077228c41d8829b004a31f432d84bf188e178407980f9055a014c1ac81a280a713445028b3b0c6a11bc25385f50c722d2c0298b53024e0d4c11c87f8853728b4645842905350ab60798bb8853701e46c042518ade04cc0d140d98ade049c54a407f89da2542029c64304b2153c6ca402580fe31f432d8485097e13440128a690b6616d431c863714ca014c128844d01ae04046a180d884a331f432d8a650bc229ac14d81a39662260c4ba85db11f9)) (q (ReplayFast.packedGroup 6 0x318a1acc51906b11796323862e8bb328d40b6444d806a1132108c20b198d055e10881568107020c31345cd810633ca2e3c76302d91716131825f113105c609581708b7b11d445745658c922fba2a9c4b719f9152e017837c89ff04d416ecc75101905be0b782dc89fb130c2608c0489f3147469c814e89a701441c744cb975e2bc40cc8a4a849f093c6b744bb8a2e2eca252c21b00e6364a24bc5171ad90bf620a82fc84cf13c427c416d897605b4265849682db099c24b84a50c2e05b463e44bb84ce125c09284d30f66141400e84f3002e13f427f87a50f3e129425d86170bba1e6c3d385d50c8e028404a865f151105b60b6865c84cf099c3c844ff8266125a27ec135092d137e30b84d106e610ec0898cf489a7137c3ae84d309be1d74099816d0f45137e1338c9f0f25134e09a87c684cf125c133816d099704d43e144c785de2b4a24bcc750eb5105e046859c84cf1e84263813304ce31d43ab426784ce12fc06184de8537121c14d426784ce1e843d984950f561f3c3e187d30f6e105c32c86230baa125c37a4267899a0bdc21d84bf001e099c0868da284cf099c3d044c782721e82248cb2f169207b45d0448f8baa1e6a14fc24f0145019e1418066852b123c54d8295053e124225ac67b096a2b3457244b58cf60a9c57244b186de0dcc26183ee894b133425f81131821125e6268728892b0dbc518448f95362ad451d448d837a345a244c855012a26b2194c32912c511fe1218be888cf080418f444d83762f02189c3e50625110e25986f919f910761068cc6879b131c1e686e90da1101651c8403815e288a200c0791b7e34f21ffc64716350ff61fe864d0ca6237a1fec8dd0c92236a178c64705e10a1e1438c08831328ac0c48ab287f712b41f08cc087f317642f482e5191d0fde123827687c7226c60684d5025e228c44e806107b731d43f843d7869a038a1eacc1b1ad90f4e1e08434820b0394082411f8052047a1e4c64506c90eb60b083c8825f16c41d6412d825e04b423684ab0c790f2619b8afe876f00e409143ad9146228432988a4872b0f941db43918a46332a1c7c2451b050e2623782d109f50e1629a855b0e06300c11586be870700f41f18cc087031bb42d5435b831a0d6a1bdc03100f2322c1238d81174e023a1adc53b074a14546b986be86b300b422140c7837e00c40a1805101ee03f427d82cd05a2031c651802286af061429d80491ae90d3e1dc8312867f06b4639432f8cde018a196c709064f19b403140d98a76036218fc035144d0c5e01b8cec862b2ef42ae431396720e02187c243112d0c2628e837b060733bc0a7430185de21c217ec3cd0e610bc62ea85e719010aee4fc89f7057627ca173ca0313f6187c50242db809e00c439942b19986316a156c5b50c7d0a76033892b053a04e449e429d80ce038a147c4b708e61b82071cc7d0187003c32f40a7821a030a033c067126a029c1478c751031029e26a8067126a0d3409a881901c631a44a389450c92072c4a1406780ce31d440c829d004336bc266802080cf2514156893b18ea2064261834d096e250c2ea8475056224f45168c0d00ce109c4988947096224dc304838b012a029c064873d1a1a239c36e82e10dc21d0c1918c29112a188445a40a7869a019c2588947099634a4494872f06821d2405386f101ba10741708d68856331d409a8818855b31d440c84c30c8a31ec14ec13512790a5e59b8104851f24f463e864500c2250a136c407061109a6134833d067e1fba134c7e3069221ea11dc865026a31d43ee412b828e050c16a411f8a222a92088c11914a5042629e85770456338a080cc030d2a2f74274870e81e72ca4585822914ed0366332816681ab05d46c8812a819f2e8c597822b1621026621e8bb50b9612b2029c97d0ca625fa007cc75001e033c428402180421782007c0d5021e043402980cf00ce003c63e865b090a0234045811f04f6336c04c40d598fa28b425f865b001e019c067805301e6191409180c901a2035c2f080d50b7a31d40358301011a09ec39582ad01b204445ae40d9863e0c843f940d5890a31f451684bf0cb6003c029812300ce033c21580f30602191406a823a80d70a3c03540d598ea134460880d70bc203243958c2b05620ab404383e101aa12b406c8a07142206d414b89ec81e7044c046838904ee1cac079861708c610f46328241062103ce089861709a22f2206cc10500ca1d6462740d581aa03d40798385166d014e067805318ea20da067c13300cd026613387591979014e268802118fa191426a806107b2019c0078a2d0cb6121425f8109085209a42f080530ada31d42c2856f019e03541c08098819f16141ec8ca5197602665d4809910120ddc405409986422e62029c5e10c8a014c13b80cf1a5209b408080e701c2206404c828501b20b9c16d81b50b0a2d8c574829d10190b6e17e8b70820304040df810284db038c62281bf0201033e32280c9019e31d404cc81905ce0262067c0d101aa039c2fa8ac505e20b6c08280651b3102662f48d0f1081014e2f084b907b231d4136872b1032347c17385e900a6032468782ad056220cc1908ce080a709b42d085b518ea033c18181b5037e3364029835b0822129c321405399b216d420280990486190c2a9808f0c26014a181cb7705fb175c406426998fa191426a806118ea) (q (ReplayFast.packedGroup 6 0x29fc25a8b10880307c459781e7082610040568a7e880301f45588c1d047e162c66f8400872313541c8843517250e461c88b8d007a34d21c8c39117420f744c342b195ce145c52484d50a462e4c15884970be61a1c1ca86ef173615141cb87de8a8b2e4c230c4d508690ac65738a49142a28640be8409030606545888b6f086210d434485491aca11841c6846f05a2099c0b98545048a0ac23efcd7d174634cc3ef45f3971a2e4c26a8a49086a0e5c218838d1b3e053c342866d004e17cc58886890fbd17ce02380628a472b9c52485f3171a1ffc0be84090306148c6038b108fff00f428b8a49092e1a1c33587e3884234d43f185948be72b9c28b8a49004e0e841ee85f309f21b1c0be840903060654389868516222dbc6c681530a922e8c1228d9b059a30c457947f98436085c53f8b11034a093a18fc52b041a0c7a3fbcd3309a629fc58887f5830a1fce080867d029d1fbe1cf83788ad3150c0de85688fc715d45974391874e0e845cd839117191f862cf858103d10cfe5248ae70812060c28f833f1621150663e85408f7b285450c87bd09211f7e0548a7e8f7b01f4083479f836e06e43de45418f3e327c3dc404d8a8201340b347dd85de0d923dcc8490f72265a3ecc20306191f1e05a8b488f7f079c047427b83ce09ea3dec9c717351e7e63a879e8f67267403089c48f4f2d3c443479f8f4e1e7c3d98c7d05b21ef4030895b127e0ce45c247bd85b2266c4a9899912661aa448247b398fa1ecc3dcc06113791ece4ce895306822e123cfc79f0f4f31f4424479f98fa1e7c0308bba8f3f04cc4b543298f4e1e7c19489808f4f20b442a832b10451e7e19a834112951e6e0578a7e8f132d2405a8a488f072dbc5738181032a134c52446ab937e1aac450461d89e230ba2c4c5890c391c9643e829d0e4a2302355c58f132d05be2fb816e8a172b8c1488b5a88a719741b241318262142a165c7490d560b2a0e3c1c708a51dc62f08ba48edf2ca45be82271615195632a89be889311d42ea84488a17142c1864313807a0c4a3b6c53d153d0bd603582f48bcb14346c644658ca61792178c47505e1118623284608ecb063468141198c2e046235ac0270d6917ce01485f2872b00f41ca4763848e32423adc0850b410cb6015832c870b06341c243578a260d5a309c23113f90c9629a8cbe81830c94060441187e608dc152437386e20dcc20845af8c2616ba371cb6b164208c4536437786ee231a36fcb8f15be06145844011802205ea2f1c4270bc5111e36f844688931b8c2244757970a0d445b744ad8a863534346431194c62d1458a411982320c421f0c3e107ce12b23a8c72904251d3e2da816d18b916b62d680a48e7b2d5458082c316cd1cce0bf8ade881b103421847318f7e1ef40114411882205b2308c2f31925181e1a0810b0c220c6c303430386061292395c2990ec91ca601d815a8533051c0a0829888132924573819917350896590822914d907ae596822514b907a655f81eb03d22d220f5cb6503d62b2a0f9c37106e610240b641ef83de1ca40f981eb03f22af20f9cac703e62ae2394c1ef1a4607ec58b472380fa078a0aec03502b91c7e19d8347100d1be601a81a517cd15ae2a3856a8dd300d45f346e184760d8236ec23b10b91b6e1018d448db315446c546cf8fbe04d463e886a847708ec3678273011a220436c86db026a1fa236dc6450dae1f9a36cc64509aa221c03087e88daf0184443423b847603a408c8bbf04061a7e1838c1f061909a62108880847709cc436820b04e609bc367869f10f231d4134865b04760cf43f4469f8d3e09cc1558889063621e2155cb6715b61b5c15582a917061c5455346d796ce2b6c1488b588da304d43f046cf8d3e0d9223bc477111109a613488608d3f31d4139869f0fd11b361af8c7c8d3f0d7c139869f18fa15fe2bf88848d3f09cc443835f18fa04d4030808d10fd180643a869f10bd157e27684f718fd138632f84e088ef191c44340ff85e6356c07f44458dee1bc437a855f08ee11141d286008147109c25e84e08103093402784070102028a35bc407085d1ad6289819917651ace2bb822b03a1185621088ca8b6f05b42dd8d0b0b6d184e309861518ba31fa19bc3370ff91ab6597822716210f161e2856c898f2e142638b5e8d4f194c48a44c785fe2cba1b4c9bd053a1aa442443018d4e28ca16ccd1305de0c0426382d906d2031426980fe8d4f2c2c0cc8ab28d3f219c1a387dc82cb088c0b2467b877232ea339c673032606444eb4673939e067c4f446438316190a10fc21f1039143e29a850f033a17f42ac41658a7a0592337c19d04d5199610e8d7e8ca32ef42ad46438a76124a31cc513030a14ec2ad463784462a121e2c5230789189e1d286268c6b00c402881b313c918be2bd85ba887f0f0461f443b806210ec21f807911e112d60c182a58a7a35ec5bc85aa813f108c4c3401d802e007404f42a3841e082c299406980d20a8c1528a8f05562aaa153c2a715ca19ea153cbcf09690a8e03482a505460a9c54844d38356134a314c39f09f11796259847918aa1792131c7a104c61daa14fc079080e015c14f446188da1182060c6550181189e0148b6c89f300bc27c42fd89720bf2184c02f06110c0607383008c3f17d446445f38a2a19422a5c2e50d6d129628e854a83db07b425245198af6) (ReplayFast.packedGroup 6 0x2f846b58587162229fc0f1864302261a2c1fd86c3060a04f422681bb007e2e946058aac827b2e145888b5f05860b5414e411787ce14345a483d9022e2c440c5853b019a2cbc102811b0376217208dc20500e9045e01a8141142a286402881a51402093c2a6806f01ce362c21283b1077e0a6c0b6846f07962e1408b82d102360ca4599807480972e345d08b9b169200d45098a1717460744588804b03ce12443de813d03762f9a09ecba316922c441118b9b031600d40a0825916de01f45a48a151432013c1b58b850eae1e8415e8bd100460a7439283fb05021d2a025c223031604f429a857306da143419285e507460e6c38687110cd6300c37684eb023a1a940b281670b5217ac307855904d60cc4025874115dd074601a8ba1169201440d2806f072e00b40f38be6805b143419285e5033a1c445b78beb01f200b20e7c003031f12343c44163809e01ba09fc3c10ad103362ba82171a0a34c2001cb4900060332036c57517be07b2026c4611725000e5d08b4915ce07dc28b8789008a0f641f28b8d005e000c5cd819309760c0c34384410cd61bbc27285990ab217543b8400395ce00bc5d08b4903ee145c5098a170aaa18d4588817f097613e4181867d0d0e11cc60186950cd636345d1813f165e084c10b885d1b2601340e2800300da2dba09fc41300be284c50b808114fe08840248493009a058c29f83a90d961b941628b8481a7059c10b8b2e817f0fa402240ab938e047c03bcbbd1af901d65a4875706c62262036c5750a2a19f4342868718061a54363866b02c6364c0e7837d0b2e0b0415f807500ee12dc306849a808b150402280bf00da00c405540bf9a3601b405f8b93169200c4069808f00f21182069c06d017e2e4c5738b490062079c1048085165e04fc5cd8193031e0e5c0e88b8d06de0e1c29484fd054a034c58842a58326085c15240d3828601445e880d302450a96289853b0c721c0c3828c030cfe059c0008bb2831f064c18b8b8d073e074209fc209165e079c6b38b8d027e2e8c0c7817d1939063e04f83971ace07445c6413f942a286409f839707660f0c0e8818f02fe2dbc5888da101ee11ba0e8c42109f104fe01880c702fa05fc03780511621031e09f867d18061a540848697162229fc0d98c8a817f2b9c5a485a109aa0f4c5cd8193082616340f38209165e02fc5d18d33086a29fc1cb83b9043601cc5c6813f061213e433e84af0c461a5437a81d10da615e41ef40bf87a62e6c2898193017e0e5c1dc8d7d171a1c1433f813e817f08741e98b9b032610b418b83f1171a2f14301813e81730fcc15240ab841e1d6c047406d99d2346c5248b49017229245a48ae7032213540368b9b086a0e5c05586b503ce07a4612858100722ab428d8ba50a4e167a055c51303221a1c37780ab1afa29fc6998ba280db2b9c5a4851f00da079c3f0406d872a2e3428e84d5086a0e5c20981910b1a35b418484f90cfa12bc3118c030d2a1bd405586d314fe0f7c69983cf1746199431b8b2f162209244ea40458a82011405f8db3006234d45978ba109aa285450c8ae703e201b40be835b07222e6c0cb818516de2c4407b814309a601440f980f901fa2f4427d80c7059a0214549888e87231354573835b172600c469a8b2f03e2145c6b38b8d005e0f7404f839706f21b1c38987e286b705f40188a1514320f4c5cd8197030a0e420adc2d108dd01b65d084d506b62e4c0ad806d04d10d6e0188d35165e07c428b83d3173610d41cb83b9171a1fdc0a78ba30d0e1bbc6be40bf808a150426a8b49017e0d6c20080cc805b0de40168aac880305f40188a1514320f4c5cd818b033a0e465888b6f00a20e2607b806f07620efc1c4435b97422d2426a835b172600c43c78b2f092215d41c8839708022e6c286832d04d206945884401972606f4134439189aa056c1adcb4900621e3c2488435072e0f041c8879a817f2d240228a1514322b9c05f817d031e064c0bf8b6f17362c4402889eb1b420b3c5458c3e817f2e845a48ae7008a15041ad80bf080111860598a7e88032d24066c0bb172502fe1cb81f70a2e284c50b841307720f045c68b9b005e053c18486830d0e11c431186750cd61bbc37986f70ab6157437884e90a6e14e42c986e50e7623ac05f82a901990d6e230815b9726027e210809e808b01141ad815a875f05f45f3435b94922e841088b9b041600ec69a808f165e01e453f8bf3162208a41ad83278e3a2e32158c1a117cd056e022803b149215045a482b102fa067c0ad8b9a856300ec15881e7184a1242158cb491492135419380b91692292421a839705620e465d08b9b0a1a2d2401d8079011e08145978575065a2c4414f8ba31afa14d410e84310e060fc41c0432d842e14ec2ad86ef1a610c9e5a48a4901722d2452482b109aa292421a83bd075e0e5c1ca8b8d005200ec6998ba3064e2c440d38d26864f011c31b83270d2101165248541008a1f1a158c0ab14fd02e605c8b92808b2b9c5248ba1142a286415881e703e22cbc03e804502fa10240c1819516222dbc2a4823d1b3a041c0ba82cd192901165d08ae7056207c4597807d03ce2ac45d18517149213541c8839708022e4c69a8039007a2ab425a8b9b08d635f41968045008e29fc5888bb9061d12d603e8ab1174610c41f884b504ea09dc0e08364896b15cc10a823f047a))))) (q (q (q (ReplayFast.packedGroup 6 0x2e8c0168b9b0a6a2b9c2898009000601141ec803f165e0fa41f68b93171a00bc1cf83790d821b1c37687090c26156c53f8077081100fe0268008805b2b9c01680091746000c02283d9185a2c4401f80cf07d20fb45c98b8d00da29240e1804a80db14740178183008e0e8456c8d78809b000c11e89d4809709d41bd825a807f0024016804c800b2fac340813b06da1474252800502a6032c07c8aac805b0024107800280132e8c0018045174200b40f38009007e2cbc0f88b3c807f079c60a81e7174215cc1ec8a1514322b9c09d851700fa130c0838215047e08f453f8b11009214f40258b9b030a036401f8d79171a1a2c1b686ff0d861bac2c884a50b9e11043b8404b95ce130c0f3807d142a2864083823d162214f411f8a7f00922e1410a85170ae60f645098a17038601b40a58181009603f407b8b930a8e0fcc2d5871b0e3219a45f586ff02d6164416282c7058601c4055c8bf171901c609d836d094a0de437584730ba20e6430585c280db012428b857307b235e4345806d007e2e32036c6c30a7a04ec1b6802f094a1bac06382ae801300b40f38ba31742000c02283d9149201b40048b2f007608445cd850d01560ebc03840ab84222e6c5f283e503422e4c58883a7070900265248ba10ae6000c02283d900122c440558b9b0a1a0634038803f942a286401f40ab998e000a036ca49005a079c5d18ba10ae6000c02283d9142a2864573851703e22cbc0368b11030602ac5cd8071007f0f9401f8b93082229fa055cba30a7a060c5d0802d03e22cbc013851703ce15cc02280ab14fe08dc1578d7b0d1603345c683e501722e4a066c6c31742145c09d857307b20db425286eb018f11042e985c10e422e92055c003047e02ac0e08274807f08fc03e803e815708fc1b2827680db2e840168ae703e22cbc03e851703ce2e8c001804507b2285450c823d00da2e6c204803f00e329240558b8c80db00b40f38ba103e22cbc03e8003047a078427b84ef184500fe1f58106805b2e8c5d08573000601141ec802d173614d42f2870d0e221a543768beb00da031c52480cd162200fc59780cf0d2e1acc2d58a7f00e20fc46c0403f836e119c100852f0a622e945c68c0b007e2ab2066c035036e285450c800900a22cbc34b8a7f08fe090c0378d8901ce121c2a840c780da2e8c02283d90bca1c445f5870d1806047c5c680c716221afc11a8b84818f000c0d0820b17c901b65d1804507b2179438886810e1a1a54601800315ce1ad4524806d165e1a5c53f8077162206140844077848606ac0278d3d174e322a036c04507b21794388868115ce1ad4524870d180605140368b11030a12ec6bd814f005629fc5c6807d155a013c1b78c4e80db2b9c35a8a49000606ac11e8c370087080c680402d805a0844001402d97422e8c0018045005a29240e18ae70a2e0f640368b2f0086145c645839707762e346c6802f0d8a0de2036cae70a2e15cc1ec8a151432080c03e84c3020e085411f823d14fe2c4429e804b172636341f983810e19012e0e18d46805b2b9c28b8ba3000601140168b2f00962c440678047030614f41ea81668097145c1ec8689008729fc34b869b0cd63632016c5170006080c0168b11030635b442e867d0382300c5b78c27170900b603e8003040601140d6823d10ba07746cd819516de0b346724003808a0f645a48789000600b45c98043009600d4295806d173601dc0f3815902fa069458880c707da2e32063c53b0a220e7c2ad87030e0a300c361864306f229fc0008d6b01a501de0168b9300da2e6c025804300061e240228b4907b20fb40ab8b8d02fa06940dd8511073e2c4408d853b165e156c3fc80758e061c1460186c302ce00041bc406d831e012e021802d1726000c0228ae700da2e6c02581e703d22f846b583ed13aa2c4453f8b8d042a0e7c1ab404b95ce2d240368b9b032600b45c98003008a0f64025406d95ce000c021806d03ce1462036c0450f12000c0218b4900da2c440bf854307b20fb45c684f9072e0dd2036c5430a3e15ec0a181b318be093c5e385b6808700b45c980030f12011402181e702ba079c5d18b4907b22b9c0f483ed171a00bc28e804d1736064c1cf807706f101362c08c62808700b45c98b491746000c3c480450086063c5cd804d165e15dc1f68157171a05f40d2839f0a220cb4588404d8086000c3c48035040d010e0168b9300062d2402283d915ce010c5cd819300970fb43148b8c80872b9c5a48ba300061e2402283d900862c440bf83ed00962e3459784f9072e031a025c20910ba071403a404380061e240d98c34805b02fc001402583662312001c04b17262e840e78b9b0a1a2d240018789008a0f64012802d1622062c29d804303ce12446b58460808702cc0668a7f17fe2cba016cba116920694127854d14fe362c1258b2f092201b2012c1cf00962e4c5a48ba11736000c3c48ba303e615cc01681e7092201f437c8b110316088c05c8a7f008606ec1b3802480872dbc01a81411692013c1b58023170a1d5c15e829d0e4a0a04658402d97422e8c2b9804b039e2e4c5a48b9b0f12000c02283d9009a179438686ed005a2c440c5876d08320c92016c04f174600d41ec81a500de0e5c01680431719012e0e780030f1201145d08b9b169200d41ec8a1514320f9c1f28b8d0096045c0f3849100fa) (ReplayFast.packedGroup 6 0x59a02dc0070076059c105800317ce005e1388052800f059c02d8265000e000c0f181eb1a6600fc2a6801704e606b40d4812f18ae07b415681e902f617fc14188d700b3024c428401783c6001c0f5854d00b610c42678435071a36440bb8059002e050c00180d30bea31c4568872d076a0ef40ca41eb84ca08d40f182d1000d078e0b3805b086210d41c68265000e09bc1228243081a2f2c0f5405b82ce000c003826503c60b54269803f01a6016c139820680b715341278d9102ee17d402d863d094e160c20542d582ce000c003826503c60b4413981ab025e034c2df8d9d05810b4600182c78236034a0f1c26f047a090c0f142ad96422da40f88ad4846b0bcc1b242218152088a103c2c1025d078e11a812e800f0994001816701a6001c0f1822104e6081c00180d3000e059c13281e3020e08841568273025e07b41628d33031d0b160018273025e04b414681e9037e024c11285ff10a10ab60b3826504e6315c4c2897b000604bc21a83d30ac615846338c790e0e0a3401f85cd08190a361118259815207a2110c10704ea080c0c78d330441078e218800301a60ab42da849f09560edc6e740078006034c1328167000e041c0f1828d04e604bc103816b04b20b02146c27504060a320f1c0070006034c132816703c609cc0e1812f0582081e01f8206858305ac152c0b70445078e001810704ea3704227856d010a0224101818f0d1a12b41c6822103c6013c6d58bd1196d078e2b684870789001e00180d304ca059c1378271025e25ec4c2857f0b5e13bc0f18169053607b40c2800683c700fc03e85bf03c50a6e001826f025e05ac14d824704810a6e0b5827104de1904120845f08d20dec1e2428d84ea02142bf8221036631d46d5428184e209bc1bd81b30afd09960298002846b09040b5422f96122c9c1138b7a830308bc132404583da060411a83a5023e1b1c384855b0aba14d4022426d831e115a0c0c181171109ae1178b8704cb0e9c51f422f873e0e845214225844a2c02110c22f04410966018808f00f20902125ca77030a2942120c0b103d108d6286851315c507b60f68b9484672e3c56f8199148108be1178a59044e2972117c233045a2bd2111ca2b148a07c451b422194e22c1c1148b2282d705ac5c8421b972e2ca41188a76842f2c8c56d81f116fd08361058be6836706cc18041df8c7633fc0ef42078b7e077c31f41f3851a2b3a0bccd130abe05e20b4c169161907b657081f1165106ce0d98185031a28aa0f5c49d09520edc04741e994f229440f88a5c83a3144c0cc86af0d69073e51b8a470462288a0d9cae11486060c585418f8366063c5878227165906ce5918b8104562c1a08dc11b09a2344c320845f02e506562f08532831f08d41178af483131d2c31f418195ba07c4592416b964e07c456f4169956607c457a416782a6000a0aec183147105660ac817f03162b820accab303262c2a0a9c36700a5036e06d85c504ca218a0a5c61f0e1504765f5835880a7014c08e89bd0cae272209ec03b011a2f9a08ec6590ca9046e23184a30c75045e326885a821303dc1b54107820e2362029c05312f1041e467865311ad03b61fe88d513ea234a069ca1f1a3235dc4e640cf8d2a0422066c0b50805032e0f5821d043629ea063cc4f19ad001e571800715bd02fe0288031071102e605c8a2b033e2b8205cc1930322290a036c189032205fc519404d81762e42022c5ff16d500b60d783628053088c6bc4009815e29e2003c4d70d5500160548a628007000c0048005005a0c7c106852b1492331c5cd802902fa06340ac8b11000e0e3a014c003000a00b4022831f14920f641f6821102ae2e345cd81a10f3e00a408f8b110d92011c197402d8012000c002804515ce00b40be804d1492134c5888185193a2e6a026cae70af6017c0c18409067e2c442a18689178e33da016c0050012000c022802d149201b459784d316222b9c10780b914fe14645cd853b009a2a345ee40b9841e091c1fb8275015706fc1b2402d805a02dc5c9406d800a0024001824113a900b605f80058012000c0228ba1000a2e6c0168ae7041601b460a8a4880db00b4573820b07b201b458880b901562e4a05cc03f165e0f641f28b8d0c4e08a40388a7e81571d9438286c3023e0c9a038c247080e1d8c1368d3d01da31a2036c245034209d2016c03f165e15d41ec81f1005a29242698b11030a134c588853b007e2cbc0f885750a1a1654386871118061a0408e84bb029a1564000802b02d22ab417280f916dd00b628683d917c61ad2002c009000601140168b110a862e841ec821115ce00fc597857503e201b40be8783030629240388a7f009201cc3878699015600bc0024071848e013c6458dbd087e34f41dd8cb707a212841f7406d84222b9c01f8b2f03e2150c0368a7f020219f424b814f14922e340e188be80db091c0368b93016e29240e186dd04f101b6123821115ce150c1ec83e5080e2e342dd84f909de28a201fc2410b0e010a016c0090006011412281ad011a09d2004c003008a2e8c004802d063e292401f8b9b00da2c440c6853514920f641f68b8d138e1444328811e80db000c004802d0342055a01fc00300121074016c009008a2b9c0168b9b007e2c441f483ed009a2e4c5c686c7073e1c2431c404d8a260f641f483ed17262e3401787ee807f)) (q (ReplayFast.packedGroup 6 0x266c03089c2822f1e9c3f340fb8f76178407d80f9022e366c09e867305cd045e07c8701022e197204cc14b102d020e07d80f5087a2ed404c85c9194e020a08bccf904ce2ed2035c2ef00d603560ea8d45060e1d3430c8bb51a5101ae64f82ef053a0564035811700d60b8409a885b0f7617b442b808d108a0bd441c84af08421142035ccf900d6191463085ef176a059c1b3406b8c2e0bcc06a813510061fb442b81610f7601ac0ab85e106be2c4a0acc15902b7044c0b3815b1991059e36d8d2882bb044c30b830d02b7075c021415982b218ac17982e10f7602340ad860102ba05a4439415d8c922fc43a486f10b4611e40b3415b85c2056c0ae81698c9212cc2f386b108a2108409a881482b71924170816902b6052e2f082e102960d1413082f5169505a62f68649096611e40b482f919f6114439384210e86321c3fd416982960d1417883ff1015056617982e10f7602340ac84b3110e11e43298269098a1bdc37886d102cf17a44db88eb10d10566046815902ce18c208bc135022d059e0b3813510b1059e23e85e90542108409a883a82b3023430b80d502b20a720aec135103505660ac815702b704d440041598bd2055c17c86150541055e2f0816104c204d417a8afa82a7037c1a38c6d190d052e06f82cb190d04f66c489d0825b00742ec41299a22246a08bc5670ca6045a05fc1af017d047e01b834e800f191c00340138406004a03bc24d00ed036e0f380da812f02740b68096800b00145a4411b8c8a0012083c47301be17b421b84c90c66037c21b810b08e60e2c22c849b0cf20fd409440938672042c04981070399004e03e8012820f19dc09440cb8b1e0f3205cc5d5096e23ac16b8d3e8167191c2244017896e005a055c48519b9023e2428cd280ff32bc5dc4011989a0042038c56f16e901b642980611341014e1a382e507fd00b616486fb05f9005e25c8994802312dc1494007896e175423a87388007000c002c053002e00140a98243000e093c6c78d1301a5001e00b800502a6090c02b800704e6034c03f817b1a2601e40384005802e032c00280110356134c016811b0c9d00b60028017019600440d587dd1b11004600b8005019600b46c5854d1b12001c689806c800b032c00b800500220b1a036c06d01d9004600280cb000e004410782748023327405c857e800b023c00b8005035206b40be80cb000e041c069805304e6344c2df85a10022073c10d86e30bfe02aa047c017000a06b406580070af6153431785b9020e014c139859d0b42052c2948bc70166047c0478b2714ea08b45bd411f94ee290c0568b8e8197014c00b8153048a0dcc0a18271019601440bc80d28197054c138826f0196001c2d0815707da0fa41e3857f046609ac0964109859e056a016c053002e00b400240b982ae02e2065c0cb000e30d400b40cb80a6005c0d6811e81670fa421a40ab87b20fb40558b8b14e608c4592406d93aa032a00bc053000e005c0368367007e083c67483ed04ea14641f4810706ca06fc3b7822f078e023e0c0812c80db034c00380170b6a16cc036836704e2091c1378519011e15fc09e815c811f001c1b3826f07d21682036c57b028214ac2db4017800e005c06985bf182d012e0058284808b01f46424017800e346c00b836704da094c00bc08f002e15fc025804500a6001c084806d008a279c6e08d4702ce056421d89e1016627ea0b3cc330ada0f0c2a3404b800e083c0258c6309ee30ca025c04b0365031e04380c682b32cfc3998b0880db056457b8d5f16810116022806d15ed05761258a58827b02c436f40118022077a096c98d131e194c4c540cb81960c4205cc0b9158628e40cc8b40823f06c41b540cd834e0f0401a8bcc800b1014066800481570e9418a811e814302dc5c840778a86101c5ea405b81fa03dc2a340598bfe0742022c06d02ba2b0a008c54f00220772009c03f00b5001e0b38013000e02340228275036a000c1b28052808b059c00180070026014c138813c8027004c003808d0006059c022823d007e05a2022c167000e021c0098045011a09140388003025e09d40d681ed03520ab42ff810700b2034a038c30f0506136202cc1e9025a0162022c0130286001c043808b0986059c022807700a20dcc5e88c4f024501160018007011a04bc111801307b2059c038827502fa06b40d4804507ca0b02038c003000e004c046812f02ce090c12c401382ce028401f8003000e0234097817703da004c13a8265020e034c162807102d602ac15241778006001c04681670142004c097803f04ea070c146807105810286003808d0026000c05081699b3a03ce2df80d28143000c009808f831e041a009c167000e021c0468003011e059c001826500260a04003808d025e07a40f6816904e215fc06981b3030a04b40258adb0b6a049c5ed88530ca62122009c167000e021c04680030026023e01f80d300b716fc0c440138006001c046812f02ce0994138856d1892113c6e080870afe034c2d78013048e07a41108d470535004e001812f042e05a413882670b7e344c320805b053a11b41bd82c318d2088c0508183002607ca02dc27103d209041108d4702d5001e0b38007041600ec1588167000e05dc0da805b041600ec1088c41011e01e400180d3020e04b411280f30bfe26f40cac13510a105de003803b041a) (ReplayFast.packedGroup 6 0x1f0a008c7c300661404279859d0fa6022402880110cba0244541809a81231404279859d0a0a17740b684b10826109404c87d70f9e1edc3d585e708ca1dcc31184450b4a1bd437e8373189a19c4048856503f202f2008c0330a0213cc2ce87d30112014404b84b109be104c3e787b70f22188c306831d00221bd204dc50509e6177404cc1e51761025e019898481131f0c3e986530f9d00560b685050a120dc427985e317ae1d3c00a407b814605b2038c1fb159501ae3b582630066097c028406981921172033c16f03b50146028813507b5014609788a1114a01c444c83e3114601a42ea84b700a2032403585e7122602642de82e10aae0d8442e8271111a0d241a280670fe101ae03588a680a301ac45388a1097e048c08687f11142228c0288071113222942f0872b097e048c03d810f1a5201a45d5889302b221743b380fe810b03a404b8cd480e30f5c450406b801e2282034c89f00a30f8c1cb80d719d6112a025c23f04e9007604f8088802b005400e85ac80670574046827300d20214025806b0c420a0c5d580e7090a003c51684990156034409685e10cf6351c0958c4f09b601440198da90bee17c408982a3026101a6038806900960a0c42840899316107c4cb4071826a01a44de406d8c1a15f2034c06900d60f22034c08d00960a0c1a681cb132e04d441b404b853a31d402585b100d22724034804b09aa02340364069809616c4025808d001e021403584cd011212142408a2d082601c408a813d085e045c06480d10bc201a448480ed1222111c4814069850a026c044806b00d205043e78023052e0394082839300be013c0288c09110e13b427880fb05c617e413786e704a202bc15d41179ad2039408b877b0eba1f6c3038792827b12fc24184db02da045c0688c4f050a17840a082a70ef1045e6238bd1027a1de208ac071009628b4209808d00d612042428089001e12fc04286211a52277409680c901a2178414b802300be19ec02884db020a221c07dc9b501f624244818129075503ee171856d0bb62c145ba8b7302c20ddc11c4071811a012c0358481001e135408b811502ae056c06485e101f605f4174807082b701ac025808d001e022408b8115090a28943f5415789aa215403089550d52247a08ac06b0902022425f80850906136c0b68157022a034462782850bc213d40a18141028a140c2cd82a704261c7c1378177047504560358481090a0224623845b021e2f4466884f50282140c6a9859b022a09bc109415782ae034462787310f2e1d7c543877e82af311c5e889df0282354c14a877e822f01ac2408485097e021426a86211a5204b406485e113ba313c26d8105022e01c417282e910d901c62b68099132a01842c28070822f17a400b84d510aa11f4445806105d233344ca4115899a01ac1b0882904e608ec0b9817681bf037c62940fb80d61b82076c921101e23a46438922809701ac2d3806b08a6057411d826f02ce01ac04681690bc2320c076815b01f6245c4d889c31aae01a42ed804b16ad03ee0ad81170bc21cd45b840ed990601ac046816902ba08ec137816701120d3407680fb0bc201a4604804b09da05d409a8801103634ec1d6882481db03b40b5813502ae209a076c5e101da0454105806882ef0ba45b88b0302c20be20b5c135102105a66d7848b18a6354c6a880de82cf01ac0ae84530226185c3ec415d80d60d820adc15b122e0b8c49f4069854e30ac034410580ca041208bc1171042045c45c8343124d056e17688e482b30bc4174829c8297072c41b41158396241a06fc0d706fe037a035cc7505de01aa076c0ed02360c6c35340ed8ca62562035c06b1b5e28c462980d71aa63544296808d0112332c06fcccf17a102e63228c7d12321a9c48b406b8172239c05c891b01be02e403582e101da0b8448a800f101a0ce448e890f05e2247a076c8ed12b2201c47a800f11ee0d1c17840df817204d440640b980d60b840a584d5097e003c63e864501be056405c829d02b6272206fcc2b1a560a1205cc29d0172214c06f8a87022a26ea05cc5e906361aa407680b9108d05664af829d12c2208c030895708ea014c04689548297052c0ac415b84fe178418d8d2d05ea2d720acc06b12b205644e1893f1aae212c4d8831b02160ce425b85db023618920acc15902360c6c4df415985c20a740ac884d150e26ca0acc5e906361aa405c883e8297052c0ca8157853a152c6d8414b80d6355414e806b05c2054c046814a82a704d4413414b8bd2347409a8421106d04f66a982988097012c1434117822e205c19e88b2822f0ce419b40fb826a203a076c33b022a11541ff40d58a960a72035c06b03aa020e6a2811302460bbc664406b993e01ac179808d0d9a020c25f81fd11161fa426a888108ee1b5a04cc5e70c8e343a041c2ef00d612fc0fe80850226048c04684cd05e628b424280d101ea03e4096869f13ba081462780830616128c30c81730e022f4c2b6406b993e0bbc06a82ef01f6130c03582f30132045c11d8d36813301ac07d8c9504fa052c04c815b06cd026626082e10c8a0d7c07687fd109e026442640ed8986130407687b3069204f40a9893f05e224e20a5c0fb098601ac0a5815d06cd052e32287b881db2344076871681f70bbc035811305e602346948cc90406082410283670c8a045c07d884d027b))) (q (q (ReplayFast.packedGroup 6 0x48c01c80c0812f025c44441038b96040a085c02f115102664ee8098820f062c1964103860a162207fc1c304f103ee2bb807303a503c65758bad056a2aba029c58700a503be08d8a1481db04e401640eb826e00b2028c1e70e45012e0f3804a806700cc02840e783ce3312022c1e7008903960f3861c81bf1d4402840d783ce1ba206ac1e717ed033e0f386f88197079c1c140c983ce0fda063c1e71a41030e0f380f08183079c61240bd83ce365a059c1e713b102ae0f38bf4814f079c55840a583ce35aa04ac1e71839024e10280508117082c028408984020142036c20300a101a60f3827480c3079c13b405383ce078200bc1d500a1001e01685b1005a12fc003800f18f5001e0168a2d005a01a40308007002e1f444d084850156109c4d580210666071c44482f3020a01ea00bc02d00d201840038017084e014c3ea80ab137217544d68125091200cc02880210bc20c8c0e38a7d00da222a029c47b01122eac14e80530041022606486090066014400d80210bae0c8c14780ab004204944d285e1012a071c53e888300db18440524007805a00cc028806d002e10ac3d489910156262400384b70111005e016803300a2268c3d780ab002e26540038089975600840648323016501b64d0842b131d01a625f803300a227244e5806912be34a406489c90c121f340558021066626d419184b7051e30f44c6873f085610a436a899f05fa26a2034c6090f9a104c0198051021602ac4da8437096e01a44c6842b0852267c06589a880d31f3405589b50066014418e860908e601a414e8bab05120082034c4b7090a0d043048c51020e1d1c4d48c4d0c0a0b244cf402d80d2034c01089bf005a0a740458499135e01b44ac8283109201a44e085530e6e1d0c39789bc80d326fc010808b005a0a744de803300a201b44ac831d0c1a126416c89af0c8a11d4034890c80db022c016829d05de0d94063865c805b022c0198051137e0084191811b005a26f4172808b069a072c4cb84c3022626fc3dd80a7024500b615b89bf12b200841b489bf011600cc028831d023601b43e0810d1a5e02244d3802d132d01b601088cf00da022c0198051137e0c8c049834312b21eec4d785db0bc22e0a05cc3190005029e0648d25135d022e036813312f101b663a8848801f31d405c86450eb220b4019805100da212400780ab10aa210442888530c1211d40038bab00420324191890c800f00cc028829d000e008203dc08b014d001e19182e5000d01b626a80b9105a191442984ff017a214403d84c301822104061829d01ce0bbc063882300da110c06484230206121c41a40c79b961ddc01f8a6e8187152c0d183f881831eec24c80d5104502f626a865c817302e41a6800f0cc502ae6d78a3101ae02ac6758ad681730d340718660815f300c067406782362e82008c01100cd02ae00880de814f004406340a38022029a04fc01105b502760088aa08137004407540998022076a011c0110045025e4e48557131d024601985a0811b00cc0aa4089810e022c03fc01100fd01ee0a58850803f007c20a841b132d007e4d384211325006e63a800d003e1d4c09a801a80d70234028401f8272006e0a28147003601ac00f87750f9204cc3aa811900f61e343c280c10f8901ee2fa8143028e03bc16f406b801a1e7400fc00f0037006c006865f18f9006e006879d0f9601ac3e5801b04ba1dd4006879d003e1f24190864b0c120d7435e874315de1f12035c33506620cac3aa8785177e1e3200dc01b0f961f24006879d0eea05140a3807b0f5a01ac19583070f1901ee0a08145002a140c27a841680d71ed43e2401b828a050400a84bf090a140c27a801b09b9007e17587c480370fa42cd4015842607bc028400d801a31f404b80210a0e050427a814706be177c153400d806601440108145028e0c1c04c8503028213d404b800d00f6022456781f10b3a2c7a006c011028a051c18385070a06050400f800d0036050c27a806b01221da400a835f055605c43c082b90e79005608d814502861ab400a409986460c643ca4097806601442818145028213d42ce81ee812301ac0a28147060e00cc0288141028609c43b0814915b62acc161878105de04aa035c145028e0c1c01980510282050c5ac8b1d15fa2b3c113806b02921da41388760811301ec010803300a20c640a28147060e050417f82ab06be31f400a407b804200cc0288319028a05040a38b1d15760a44590835f098e31f408d406b8282051c57c402185ba008409988fa804301ec48f84ff122a246c24280b9123a01844838c0d0c0a0084480890b121e11cc1c5843718ee0a745d580c900d6244a03dc4ff001e2452035c4ff122a246c0308907181a179c48e834706920a744558499121e0ccc30884b7025216f200ac11b1709004624a801118fa004400a834d0185005600a87a5006601ac008850109e616742e3406b802a025c3d24015802a0044019850109e616742e38984802b005424787a2802b022400a806b012e1e62035c01102da140427984bd0b8e109c2ce803309c10056008850509e617740b6850106e201ec00a85c717ae0274635859d13aa01ac1078111168e2d2c58c82fb0f1501ee03d80890022141427985dd0a021e642cd80330cb62a0c5d8407b811219143d8807b002102261ec80970f41004600887a10272) (ReplayFast.packedGroup 6 0x2c340128b4300362cac10e857700220e5c1dc802a805f00a45868025009e002c5a1801b165608742bb8001006a00440b1843f072e0ee45ca802b9712144403a810707b2046a014c0010282002c00d8025022a013c01a8b430022282c50781a5179a02fc24380e107622da427d846f05a62dfc1838b1f06a221da012c00b00362cac00080351686004453c8073004a2c340d28bcd019a0e5c1dc8b95171214446be87030d2a033c332402594f22d0c5958577002200042d2815f0a7a124c12a8a9d0d26036c05e86ef03762e545b4850f01aa2e7a00dc001012600040058b43017a2e5429a801b037606945b48b0d004a2e7c28787031806087c5bf4025818e000200dc0d70001002e000800b0112006c52281b702ad006e03380010016006c11f805e80370184044400b9656000400580010076005c52281b903422c3411580a914f201e404587bf006e0f6408b4017800206dc0054011802205f40058000802305f40008b43002229140cf8149172a024c06f4011800205f4600801716d203f40be80f7168600442d28a0b141e2cac00d8b9503162c3412b86d88037005c5b480f9155203f40be8001007603dc5e08b9f002229e45058a0f0a4a02ac02d8697117e15ac34c8b89072e047200bc001168600440be85a5033a066c0c38b95148a2c340a5854904ae362a008c001002229140be801700162d0a00bc17d033e1ca45ca4011800205f40058b4300f2050408a801700222e5200bc17d006a0384027806f090e282c507819d03162da458684fb01d204241c68d7080231ca4000400b80ce09ec045400195c6002c0128001002e2914027817d1416283c21f8b95030a065c0088b0c802f06640c881830189000600d80010016048c5a180b5148a04540748dbc800300ac00d80151686048c0058ae3042a092400b8b0d16fe0d5405a8a45022a03a45fe8b4306aa02d4522853d0066059410f802916d2000401787e5038a2e543518744805f04d419c80e3129100ae005801b002a2d0c0918027009e01ec0224027816a291200dc01b00562914012800b15c6009c019802f00da19f459580af161a1a2402b8b950a6a09e40d48b6900b22e840478662804f019c030401b95c600ac5228027004a002c09d8215048608fc5868b2b0a7a36142bb80790d1619fc017803717120db428e86eb02a2170400d8067007a1df413d8b690392142c1548521155200e45da871517b2026c0b78098807b2b8c10a802b148a002c1218b0d1b0a1a2c33f8025047e00bc01b80670d261aec348866d165615dc5bf803d174218b40948b94807b2e240238027000e04a45ca83a500c500de1f2803d01cd00ae005804f004a00ac5ca81c3087d00ae005802b16d20144033802515c600dc13d81ab16fe2c34613807900621efc34583e50cfe04cc5c4403795c6144c005802b16d20144033814d0cfa00dc13c81ab161a02bc0244037848608fc58680af165500ae033802500162b8c07c81bf02562aa40158279048608fc5868b2b015e351c33e8745172900960058ae317220284522804f010e009404f806701f206fc06c812b15522e5401585130a6a1d1434386ef0ab60e5c1cf806f006e2e2204fc0bb17210096571809f168600540c9817f172a0094586409f82fa2b8c07c80d9172a061458681430486363c166809e81b32b8c07c8aa90056019c0958a0b141e05545c4851d1916016c1cb8c31173e04bc6788358818b2d0c5ca86891619021e00580a1148a2da4010805195c6142c154801b1552031408a404980da2caa017c6b5029e2e541ca8b88802302fc5b4400b801600245a1400b94f22b8c5058a0f00be2914018800b00da2cac34b86990d0219a40088b9100a2012458686351b7202fc5ca83b916d2144c5c48197005e2eca028c17d0356054a024cd7b004706146a38b948023017c522800b00da2cac53c86970d361aec3098b9503861a64340806700622b8c5058a0f04f200442a489eb1b720ecc1e183bb02122e24618877d021500462d2825a8017017c522806704ba29e45718a09141a09ec095800b02fa06ac0e18b6917222c345ca8411009208dc28985710aee03641ab8b2b03fe11ec2fd85fd073e0e740a2804300a21a743338b9f1712044c06e82bf0a5a004414e400b80be291453c8ae3027602cc13d812b172a05f40d58b690a2614d45868d7b0d162fec011804500162cac08f857701f62e2417b836d005e1bac15785c10516142a011c17d14f22c345b4803115c6021c1f28b89005e0abc3be82a90a16006c55480c51842008c3c3810480bf017c53c80a91489055e13d8067800e04dc0334155877610e20a9cd7b1619052e05580928293067c0c88b9501562b8a03ac53b00ea156a08cc4cb03f6046209ecbf905de2ed208ac03100f2045209cc0e91ae104de0038c7c826700bc6b0406580ca0032063c035018d04c608d804f00f502ee05d8b4280af015c383412f85660ad4571412d893a130c206412b837e09ea094c1c104f5048e0a081450029046e01d80e681df03bc4f781fb143902b60fd8aeb14aa02b4517411995da2adc0c68a2e822f2e543138b88822b013c0114111800e0d9200fc15312b900762558c530bc10036006807a8033104c00f840f0039001e003802d026a003a003c4d50cb6001a005c01900161efa087cd4111dd043663a88108183)) (q (ReplayFast.packedGroup 5 0x33e42f78d6300a5000609b800b000a04440198c9f000202442c080e509860d9c0218d29001a04f2000c111026e002c3dd85e1193e0bcc002800f006600044f880ef007e01a402580090042000c2618121003203c2001c005001e04dc01980010026044400587bb0bc20bcc0348c9f13e203bc004802115e6040c025807d05de044c0a28d29019600e406880f9176a02740018267064602b404b8bae8013001401f81370016044c08880330012030400683e0801300140888033025a0bcc02540058222020c09b800a80030014004800115cd002600481f4800b00140048b50801b002c0ec83050c2e034c30d800f00660d9c04a823d178600340618af300410036261800b1a52185c069800d0066003c07c801d00062bcc08c86ce801b130c0058d290ada03e407a805d0019003e04682f3022100060fb80008017001c00580330006043c191831912b9002e003800b0066003c18e8002801f002c019813518ea201c19180028017002c63a801e8017001c09a810d017200ca004c1f900e100060058b43001200045ce8011002e002c2038d3308660f641cb801b15c6005414f8077010202941f281b3001d006e0008b9d17fe00440008b9d002e34cc00583e5053e2c3403c8b4316fe2cac10c840707b2048c00d8117148a04e408a401b802200045ce800b168604fc013401780162d0c004800b0246028c0088001173a101c0058b4300f235c40134011813e002e033800a801f13e45c4400b80022e7401f8b2b00162c34007827b02fa004453c80a9045229140598031025601845ca8b690a762dfc5ee812706a60af434786b906962c7c0a3808510590046007800101922e72007c00b161a00045ce8011148a005c5c880b114f2008c5ca853b01162b8c28982470036013c383812504f206fc5b4805119561a1c37780250846003c271802c804b156c5ca4023848e03fa00dc17d04f1005e0458ae300022e7401f8b2b002e29e400d802506262e2401187f2804b0f041dc8b950fea2e2200dcae302fa06fc08084e716d219f43be82a9029e2aa45c483b90081005e0278247080e34f2008c001173a282c50780b701522e4453c806b1a661adc02a8cb2801700045ce84d3148a002c14f805e801700045ce84d301422912000c0011722002c00b80b71489002e5a1804d00030004522800b016a2d0a000c00b168600242d28001002200cc01a814100f2046c00d8ba700fe35c200dc06519150046000800b1686004400d8b2b043a00a4586853d005e06f40dd8b9516d200ac1898b890a22009405786a10e06008433782eb0ab10096000814102620092015c00b000200bc0de8b950052) (q (ReplayFast.packedGroup 1 0x400180ec800b04d4000c0011059000e0718001800e001401981370016000400181d906ce029c0794003800204dc00580050066034c63085bf1872) (ReplayFast.packedGroup 0 0xc75000600b4002800301d6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18675 : (runProg 6 (evenMask 217) (s18675,get4 s18675 0) p18675).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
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
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h56 h70 h76 h78 h90 h94 h95 h120 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s18675 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5232 u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1122,Z6476,Z1122,Z1122⟩,Z2025,Z3073⟩,⟨⟨(R u65 Z232 65),(R (R Z5393 u56 56) u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1292,(R Z7150 u95 95),Z1292,Z1292⟩,(R u107 (R u76 Z2272 76) 107),Z3491⟩,⟨⟨(R (R u76 Z613 76) u80 80),(R (R (R Z5621 u56 56) u90 90) u120 120),(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨Z1489,(R Z7522 u94 94),Z1489,Z1489⟩,(R u113 Z2516 113),Z3767⟩,⟨⟨Z991,(R (R Z5785 u56 56) u120 120),Z991,Z991⟩,⟨Z1779,(R (R Z7773 u94 94) u95 95),Z1779,Z1779⟩,(R u113 Z2714 113),Z4470⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5263,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1154,Z6736,Z1154,Z1154⟩,(R u8 Z2064 8),Z3179⟩,⟨⟨(R Z348 u72 72),(R (R Z5499 u56 56) u120 120),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1317,Z7247,Z1317,Z1317⟩,(R u109 Z2317 109),Z3545⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(R (R (R Z5650 u90 90) u124 124) u126 126),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1532,(R Z7588 u94 94),Z1532,Z1532⟩,(R u113 Z2550 113),Z3830⟩,⟨⟨Z1016,(R (R (R Z5833 u56 56) u120 120) u126 126),Z1016,Z1016⟩,⟨Z1850,(R Z7793 u94 94),Z1850,Z1850⟩,(R (R Z2784 u120 120) u126 126),(R (R Z4576 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5299 u56 56) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1178,(R Z6850 u94 94),Z1178,Z1178⟩,Z2155,(R Z3262 u95 95)⟩,⟨⟨(R u1 Z414 1),(R (R Z5547 u56 56) u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1369,Z7423,Z1369,Z1369⟩,(R u109 (R u78 Z2362 78) 109),Z3632⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5701,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1588,(R Z7655 u94 94),Z1588,Z1588⟩,(R u49 Z2591 49),Z3879⟩,⟨⟨Z1033,(R (R Z5865 u56 56) u120 120),Z1033,Z1033⟩,Z1882,Z2893,(R (R Z4694 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u8 Z160 8),Z5329,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u8 Z1207 8),Z7108,(R u8 Z1207 8),(R u8 Z1207 8)⟩,(R u107 Z2230 107),(R (R Z3314 u120 120) u126 126)⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R Z5588 u90 90),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨Z1413,(R Z7456 u94 94),Z1413,Z1413⟩,(R Z2485 u80 80),Z3710⟩,⟨⟨Z941,(R (R (R Z5748 u56 56) u120 120) u126 126),Z941,Z941⟩,⟨(R (R (R Z1672 u80 80) u94 94) u95 95),(R Z7708 u95 95),(R (R (R Z1672 u80 80) u94 94) u95 95),(R (R (R Z1672 u80 80) u94 94) u95 95)⟩,Z2664,Z4270⟩,⟨⟨Z1091,(R Z6134 u94 94),Z1091,Z1091⟩,(R u70 Z1973 70),(R (R (R Z2995 u90 90) u124 124) u126 126),Z5196⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5238 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u70 Z1131 70),(R Z6585 u94 94),(R u70 Z1131 70),(R u70 Z1131 70)⟩,Z2043,(R u45 Z3108 45)⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(R (R (R Z5413 u56 56) u120 120) u126 126),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨(R Z1304 u90 90),Z7172,(R Z1304 u90 90),(R Z1304 u90 90)⟩,(R u45 Z2299 45),Z3498⟩,⟨⟨Z618,(R (R Z5629 u90 90) u124 124),Z618,Z618⟩,⟨(R (R Z1514 u94 94) u95 95),(R Z7533 u94 94),(R (R Z1514 u94 94) u95 95),(R (R Z1514 u94 94) u95 95)⟩,(R u113 Z2520 113),Z3799⟩,⟨⟨Z995,(R (R Z5803 u56 56) u120 120),Z995,Z995⟩,⟨Z1784,(R Z7778 u94 94),Z1784,Z1784⟩,(R u113 Z2725 113),(R (R Z4500 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5267,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1160,Z6781,Z1160,Z1160⟩,Z2080,Z3184⟩,⟨⟨(R u16 (R u8 Z358 8) 16),(R Z5515 u90 90),(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1321,(R Z7261 u94 94),Z1321,Z1321⟩,(R u109 Z2326 109),Z3574⟩,⟨⟨Z750,(R (R Z5659 u56 56) u120 120),Z750,Z750⟩,⟨Z1575,(R Z7600 u94 94),Z1575,Z1575⟩,(R u113 Z2554 113),Z3859⟩,⟨⟨Z1020,(R (R (R Z5847 u56 56) u120 120) u124 124),Z1020,Z1020⟩,⟨Z1862,Z7825,Z1862,Z1862⟩,(R Z2809 u56 56),(R (R Z4606 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5303 u56 56) u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1186,(R Z6855 u94 94),Z1186,Z1186⟩,Z2178,Z3267⟩,⟨⟨Z459,Z5561,Z459,Z459⟩,⟨Z1383,Z7432,Z1383,Z1383⟩,(R u45 (R u43 Z2394 43) 45),Z3641⟩,⟨⟨Z894,Z5712,Z894,Z894⟩,⟨Z1592,(R Z7659 u94 94),Z1592,Z1592⟩,(R u113 Z2605 113),Z3883⟩,⟨⟨Z1039,(R (R (R (R Z5869 u56 56) u120 120) u124 124) u126 126),Z1039,Z1039⟩,Z1887,(R u113 Z2934 113),(R Z4702 u126 126)⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z5346 u90 90),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u8 Z1218 8),Z7115,(R u8 Z1218 8),(R u8 Z1218 8)⟩,(R u107 Z2238 107),Z3322⟩,⟨⟨(R u107 Z551 107),(R (R Z5595 u90 90) u124 124),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1422,(R Z7466 u95 95),Z1422,Z1422⟩,(R u49 Z2495 49),Z3719⟩,⟨⟨Z960,Z5762,Z960,Z960⟩,⟨(R (R Z1676 u80 80) u95 95),(R Z7737 u94 94),(R (R Z1676 u80 80) u95 95),(R (R Z1676 u80 80) u95 95)⟩,(R Z2677 u120 120),Z4378⟩,⟨⟨Z1096,Z6330,Z1096,Z1096⟩,(R u70 Z1985 70),(R u43 Z3009 43),(R (R Z5204 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5245 u90 90) u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u70 Z1140 70),(R Z6594 u94 94),(R u70 Z1140 70),(R u70 Z1140 70)⟩,Z2048,(R u45 Z3121 45)⟩,⟨⟨Z300,(R (R Z5441 u90 90) u126 126),Z300,Z300⟩,⟨Z1309,Z7200,Z1309,Z1309⟩,(R u45 Z2307 45),Z3505⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z5640 u90 90) u124 124),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R Z1518 u95 95),(R Z7538 u94 94),(R Z1518 u95 95),(R Z1518 u95 95)⟩,(R u49 Z2525 49),Z3813⟩,⟨⟨Z1001,(R (R Z5813 u56 56) u120 120),Z1001,Z1001⟩,⟨(R u107 Z1819 107),(R Z7783 u94 94),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R Z2755 u56 56),(R (R Z4540 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z5275 u126 126),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1164,Z6794,Z1164,Z1164⟩,(R (R Z2099 u72 72) u120 120),Z3234⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z5522,(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨Z1325,Z7399,Z1325,Z1325⟩,(R u45 Z2331 45),Z3589⟩,⟨⟨(R Z776 u95 95),(R (R Z5676 u56 56) u120 120),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1579,(R Z7608 u95 95),Z1579,Z1579⟩,(R u113 Z2558 113),Z3863⟩,⟨⟨Z1024,(R Z5854 u124 124),Z1024,Z1024⟩,⟨Z1870,Z7851,Z1870,Z1870⟩,Z2830,(R (R Z4636 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z5307 u56 56) u120 120) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1195 u95 95),(R Z7073 u94 94),(R Z1195 u95 95),(R Z1195 u95 95)⟩,Z2204,Z3274⟩,⟨⟨(R u78 (R u76 Z486 76) 78),(R Z5578 u124 124),(R u78 (R u76 Z486 76) 78),(R u78 (R u76 Z486 76) 78)⟩,⟨Z1395,Z7442,Z1395,Z1395⟩,(R u109 (R u107 Z2420 107) 109),Z3671⟩,⟨⟨Z907,(R (R Z5721 u56 56) u120 120),Z907,Z907⟩,⟨Z1630,Z7684,Z1630,Z1630⟩,(R u113 Z2617 113),(R Z4204 u90 90)⟩,⟨⟨Z1065,Z5972,Z1065,Z1065⟩,(R u109 Z1918 109),Z2952,(R (R (R Z4714 u56 56) u120 120) u126 126)⟩⟩,⟨⟨⟨Z194,(R (R Z5359 u56 56) u120 120),Z194,Z194⟩,⟨Z1232,(R (R Z7137 u94 94) u95 95),Z1232,Z1232⟩,(R u43 Z2243 43),Z3399⟩,⟨⟨(R u107 Z558 107),(R (R (R Z5604 u56 56) u90 90) u120 120),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u76 Z1447 76),Z7485,(R u76 Z1447 76),(R u76 Z1447 76)⟩,(R u113 Z2508 113),Z3756⟩,⟨⟨Z982,(R (R Z5770 u56 56) u120 120),Z982,Z982⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z7746 u95 95),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z2681,(R Z4432 u90 90)⟩,⟨⟨Z1102,Z6348,Z1102,Z1102⟩,Z1996,(R u107 Z3041 107),(R (R Z5218 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5254 u56 56) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1150,(R Z6600 u94 94),Z1150,Z1150⟩,(R u8 Z2056 8),(R u109 Z3150 109)⟩,⟨⟨Z342,(R (R Z5469 u56 56) u120 120),Z342,Z342⟩,⟨Z1313,Z7236,Z1313,Z1313⟩,(R u45 Z2311 45),Z3521⟩,⟨⟨(R u109 Z660 109),(R (R Z5645 u90 90) u126 126),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1524,Z7576,Z1524,Z1524⟩,(R u49 Z2530 49),Z3820⟩,⟨⟨Z1005,(R Z5829 u124 124),Z1005,Z1005⟩,⟨Z1838,(R Z7789 u94 94),Z1838,Z1838⟩,(R Z2760 u56 56),Z4560⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z5290 u126 126),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1168,(R Z6820 u94 94),Z1168,Z1168⟩,(R u109 (R u107 Z2129 107) 109),Z3242⟩,⟨⟨(R u8 Z372 8),Z5537,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1361,Z7411,Z1361,Z1361⟩,(R u45 Z2337 45),Z3610⟩,⟨⟨(R u16 (R u8 Z797 8) 16),Z5693,(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨Z1584,(R Z7644 u95 95),Z1584,Z1584⟩,(R u49 Z2578 49),Z3874⟩,⟨⟨Z1028,(R (R Z5859 u56 56) u120 120),Z1028,Z1028⟩,Z1876,(R Z2835 u120 120),(R Z4684 u124 124)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5311 u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1199 u95 95),(R Z7086 u94 94),(R Z1199 u95 95),(R Z1199 u95 95)⟩,(R u43 Z2225 43),Z3283⟩,⟨⟨(R u76 Z500 76),(R (R (R Z5582 u56 56) u120 120) u126 126),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R Z1409 u95 95),Z7451,(R Z1409 u95 95),(R Z1409 u95 95)⟩,Z2456,Z3682⟩,⟨⟨Z932,(R (R Z5743 u56 56) u120 120),Z932,Z932⟩,⟨(R u16 Z1639 16),(R (R Z7697 u94 94) u95 95),(R u16 Z1639 16),(R u16 Z1639 16)⟩,(R Z2650 u56 56),(R (R Z4238 u56 56) u120 120)⟩,⟨⟨Z1082,Z6012,Z1082,Z1082⟩,Z1943,Z2962,(R (R Z4724 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),(R (R Z5369 u56 56) u120 120),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R (R Z1252 u72 72) u120 120),(R Z7141 u94 94),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,(R u43 Z2248 43),Z3463⟩,⟨⟨(R u76 Z605 76),(R Z5611 u90 90),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1467,Z7507,Z1467,Z1467⟩,(R u113 Z2512 113),Z3762⟩,⟨⟨Z986,(R (R Z5779 u56 56) u120 120),Z986,Z986⟩,⟨Z1754,Z7768,Z1754,Z1754⟩,(R u49 Z2700 49),(R (R Z4458 u90 90) u124 124)⟩,⟨⟨Z1110,Z6454,Z1110,Z1110⟩,Z2018,(R Z3047 u124 124),Z5225⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5233 u126 126),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u70 Z1124 70),Z6478,(R u70 Z1124 70),(R u70 Z1124 70)⟩,Z2028,Z3074⟩,⟨⟨(R u65 Z239 65),(R (R Z5404 u56 56) u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1293,Z7165,Z1293,Z1293⟩,(R u107 Z2273 107),Z3493⟩,⟨⟨(R (R u76 Z614 76) u80 80),(R (R Z5622 u90 90) u124 124),(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨Z1490,(R Z7523 u95 95),Z1490,Z1490⟩,(R u113 Z2517 113),Z3793⟩,⟨⟨Z992,(R (R Z5786 u124 124) u126 126),Z992,Z992⟩,⟨Z1780,(R (R Z7774 u94 94) u95 95),Z1780,Z1780⟩,(R u113 Z2718 113),Z4476⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5264 u56 56) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1155,(R Z6739 u94 94),Z1155,Z1155⟩,(R u8 Z2067 8),Z3180⟩,⟨⟨(R Z349 u72 72),(R (R (R Z5503 u56 56) u120 120) u124 124),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1318,(R Z7248 u94 94),Z1318,Z1318⟩,(R u109 Z2323 109),Z3546⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),(R (R Z5651 u90 90) u124 124),(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1537,(R (R Z7597 u94 94) u95 95),Z1537,Z1537⟩,(R u113 Z2551 113),Z3835⟩,⟨⟨Z1017,(R (R Z5834 u56 56) u120 120),Z1017,Z1017⟩,⟨Z1851,(R Z7795 u94 94),Z1851,Z1851⟩,(R (R Z2786 u120 120) u126 126),(R Z4580 u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5300 u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1180,(R Z6851 u94 94),Z1180,Z1180⟩,Z2175,(R Z3263 u95 95)⟩,⟨⟨(R u65 Z434 65),(R Z5548 u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1371,(R Z7425 u94 94),Z1371,Z1371⟩,(R u109 (R u78 Z2364 78) 109),Z3633⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5702 u56 56) u120 120) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1589,(R Z7656 u94 94),Z1589,Z1589⟩,(R u113 Z2602 113),Z3880⟩,⟨⟨Z1034,(R (R Z5866 u124 124) u126 126),Z1034,Z1034⟩,Z1883,Z2916,(R (R Z4696 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z165 u12 12),Z5330,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u8 Z1209 8),(R Z7109 u94 94),(R u8 Z1209 8),(R u8 Z1209 8)⟩,(R u107 Z2233 107),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩,⟨⟨(R u107 (R u76 Z545 76) 107),(R Z5592 u90 90),(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨Z1415,(R Z7457 u94 94),Z1415,Z1415⟩,(R Z2486 u80 80),Z3713⟩,⟨⟨Z957,(R (R Z5749 u56 56) u120 120),Z957,Z957⟩,⟨(R (R Z1673 u94 94) u95 95),(R Z7710 u95 95),(R (R Z1673 u94 94) u95 95),(R (R Z1673 u94 94) u95 95)⟩,Z2670,(R (R Z4300 u56 56) u120 120)⟩,⟨⟨Z1093,Z6302,Z1093,Z1093⟩,(R u70 Z1976 70),(R (R (R Z2998 u90 90) u124 124) u126 126),Z5197⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5241 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u70 Z1133 70),(R Z6586 u94 94),(R u70 Z1133 70),(R u70 Z1133 70)⟩,Z2044,(R u45 Z3111 45)⟩,⟨⟨(R u78 (R u70 Z291 70) 78),(R (R Z5414 u56 56) u120 120),(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨(R Z1305 u90 90),Z7191,(R Z1305 u90 90),(R Z1305 u90 90)⟩,(R u45 Z2300 45),Z3500⟩,⟨⟨(R u45 Z634 45),(R (R (R Z5634 u56 56) u90 90) u120 120),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R Z1515 u94 94) u95 95),(R Z7534 u94 94),(R (R Z1515 u94 94) u95 95),(R (R Z1515 u94 94) u95 95)⟩,(R u113 Z2521 113),Z3800⟩,⟨⟨Z996,(R (R Z5807 u56 56) u120 120),Z996,Z996⟩,⟨(R u43 Z1789 43),(R Z7779 u94 94),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2726 113),Z4516⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5271,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1161,(R Z6784 u94 94),Z1161,Z1161⟩,Z2086,Z3211⟩,⟨⟨(R u8 Z359 8),(R (R (R Z5517 u56 56) u90 90) u120 120),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1322,(R Z7263 u94 94),Z1322,Z1322⟩,(R u109 Z2327 109),Z3575⟩,⟨⟨(R (R Z773 u80 80) u95 95),(R (R Z5668 u56 56) u120 120),(R (R Z773 u80 80) u95 95),(R (R Z773 u80 80) u95 95)⟩,⟨Z1576,(R Z7601 u94 94),Z1576,Z1576⟩,(R u113 Z2555 113),Z3860⟩,⟨⟨Z1021,(R (R (R Z5848 u56 56) u120 120) u126 126),Z1021,Z1021⟩,⟨Z1863,Z7828,Z1863,Z1863⟩,(R Z2810 u56 56),(R (R Z4608 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z5304 u124 124),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1187,Z6880,Z1187,Z1187⟩,Z2201,Z3268⟩,⟨⟨Z469,(R (R Z5562 u56 56) u120 120),Z469,Z469⟩,⟨Z1385,Z7433,Z1385,Z1385⟩,(R u45 (R u43 Z2395 43) 45),Z3652⟩,⟨⟨Z895,(R (R Z5713 u56 56) u120 120),Z895,Z895⟩,⟨Z1593,(R Z7665 u95 95),Z1593,Z1593⟩,(R u113 Z2613 113),Z3885⟩,⟨⟨Z1042,(R (R (R Z5870 u56 56) u120 120) u124 124),Z1042,Z1042⟩,Z1889,(R u113 Z2937 113),Z4706⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z5347 u90 90),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R Z1223 u56 56),Z7116,(R Z1223 u56 56),(R Z1223 u56 56)⟩,(R u107 Z2239 107),Z3328⟩,⟨⟨(R u107 Z554 107),(R Z5598 u90 90),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1426,Z7478,Z1426,Z1426⟩,(R u49 Z2505 49),Z3733⟩,⟨⟨Z962,Z5763,Z962,Z962⟩,⟨(R (R Z1677 u80 80) u94 94),(R Z7738 u94 94),(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,(R Z2678 u124 124),(R (R Z4408 u56 56) u120 120)⟩,⟨⟨Z1097,Z6332,Z1097,Z1097⟩,(R u70 Z1987 70),(R u43 Z3015 43),(R Z5205 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5247,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1143 u94 94),(R Z6597 u94 94),(R Z1143 u94 94),(R Z1143 u94 94)⟩,Z2049,(R u109 Z3143 109)⟩,⟨⟨(R u8 Z308 8),Z5443,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1310,Z7201,Z1310,Z1310⟩,(R u45 Z2308 45),Z3506⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z5642 u90 90),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1520,Z7566,Z1520,Z1520⟩,(R u49 Z2526 49),Z3816⟩,⟨⟨Z1002,(R (R Z5819 u56 56) u120 120),Z1002,Z1002⟩,⟨(R u107 Z1828 107),(R Z7786 u94 94),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R Z2756 u56 56),(R Z4544 u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5279,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1165,(R Z6797 u94 94),Z1165,Z1165⟩,(R (R Z2100 u72 72) u120 120),Z3237⟩,⟨⟨(R u8 Z363 8),Z5527,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1326,(R Z7402 u94 94),Z1326,Z1326⟩,(R u45 Z2332 45),Z3591⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z5682,(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨Z1580,(R Z7634 u94 94),Z1580,Z1580⟩,Z2574,Z3866⟩,⟨⟨Z1025,(R Z5855 u126 126),Z1025,Z1025⟩,Z1873,Z2831,(R (R Z4660 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z5308 u56 56) u120 120) u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1196 u95 95),Z7080,(R Z1196 u95 95),(R Z1196 u95 95)⟩,(R u43 Z2213 43),Z3276⟩,⟨⟨(R u78 Z492 78),(R Z5579 u126 126),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1401,Z7443,Z1401,Z1401⟩,(R u109 (R u107 Z2421 107) 109),Z3672⟩,⟨⟨Z908,Z5727,Z908,Z908⟩,⟨(R u16 Z1631 16),Z7685,(R u16 Z1631 16),(R u16 Z1631 16)⟩,Z2626,Z4214⟩,⟨⟨Z1068,Z5982,Z1068,Z1068⟩,(R u109 Z1925 109),Z2956,(R (R (R Z4716 u56 56) u120 120) u126 126)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z5360 u124 124),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1238,(R Z7138 u94 94),Z1238,Z1238⟩,(R u43 Z2244 43),Z3412⟩,⟨⟨(R u76 Z593 76),(R (R Z5605 u90 90) u124 124),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u76 Z1456 76),Z7488,(R u76 Z1456 76),(R u76 Z1456 76)⟩,(R u113 Z2509 113),Z3758⟩,⟨⟨Z983,(R (R Z5775 u56 56) u120 120),Z983,Z983⟩,⟨(R u113 (R u65 Z1723 65) 113),Z7752,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u49 Z2682 49),(R Z4448 u90 90)⟩,⟨⟨Z1104,Z6354,Z1104,Z1104⟩,Z2006,(R u107 Z3042 107),(R Z5220 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5255 u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1151,(R Z6622 u95 95),Z1151,Z1151⟩,(R u8 Z2058 8),(R u109 Z3151 109)⟩,⟨⟨Z343,(R (R Z5477 u56 56) u120 120),Z343,Z343⟩,⟨Z1314,Z7238,Z1314,Z1314⟩,(R u45 Z2312 45),Z3525⟩,⟨⟨(R u109 Z663 109),(R (R (R (R Z5647 u56 56) u90 90) u120 120) u124 124),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1526,Z7577,Z1526,Z1526⟩,(R u49 Z2531 49),Z3821⟩,⟨⟨Z1006,(R Z5830 u126 126),Z1006,Z1006⟩,⟨Z1840,(R Z7790 u94 94),Z1840,Z1840⟩,(R (R Z2781 u120 120) u126 126),Z4568⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z5291,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1171,Z6824,Z1171,Z1171⟩,(R u109 (R u107 Z2139 107) 109),Z3258⟩,⟨⟨(R u16 (R u8 Z373 8) 16),(R Z5539 u124 124),(R u16 (R u8 Z373 8) 16),(R u16 (R u8 Z373 8) 16)⟩,⟨Z1362,(R Z7414 u94 94),Z1362,Z1362⟩,(R u109 Z2356 109),Z3613⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5694 u56 56) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1585,Z7650,Z1585,Z1585⟩,(R u49 Z2579 49),Z3875⟩,⟨⟨Z1029,(R Z5862 u126 126),Z1029,Z1029⟩,Z1879,(R Z2836 u120 120),(R Z4688 u126 126)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5312 u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1200 u95 95),Z7095,(R Z1200 u95 95),(R Z1200 u95 95)⟩,(R u107 Z2226 107),Z3300⟩,⟨⟨(R u78 Z503 78),(R (R Z5584 u124 124) u126 126),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1410,(R (R Z7453 u94 94) u95 95),Z1410,Z1410⟩,Z2478,Z3683⟩,⟨⟨(R Z933 u90 90),(R Z5744 u124 124),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u16 Z1642 16),(R Z7701 u94 94),(R u16 Z1642 16),(R u16 Z1642 16)⟩,(R Z2651 u56 56),(R (R Z4240 u56 56) u120 120)⟩,⟨⟨Z1083,Z6122,Z1083,Z1083⟩,Z1949,Z2965,(R Z4728 u124 124)⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z5372,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R (R Z1253 u72 72) u120 120),(R Z7142 u94 94),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,(R u43 Z2250 43),Z3465⟩,⟨⟨(R u76 Z607 76),(R (R (R Z5613 u56 56) u90 90) u120 120),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1468,Z7510,Z1468,Z1468⟩,(R u113 Z2513 113),Z3763⟩,⟨⟨Z988,(R Z5780 u124 124),Z988,Z988⟩,⟨Z1755,(R (R Z7770 u94 94) u95 95),Z1755,Z1755⟩,(R u113 Z2708 113),(R (R Z4460 u90 90) u124 124)⟩,⟨⟨Z1113,(R Z6458 u94 94),Z1113,Z1113⟩,Z2020,Z3061,Z5227⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5235 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u70 Z1127 70),Z6486,(R u70 Z1127 70),(R u70 Z1127 70)⟩,Z2029,Z3075⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(R (R Z5408 u56 56) u120 120),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨(R Z1301 u90 90),Z7168,(R Z1301 u90 90),(R Z1301 u90 90)⟩,(R u107 (R u76 Z2275 76) 107),Z3495⟩,⟨⟨(R (R u76 Z616 76) u80 80),(R Z5627 u90 90),(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨Z1510,Z7529,Z1510,Z1510⟩,(R u113 Z2518 113),Z3794⟩,⟨⟨Z993,(R Z5787 u124 124),Z993,Z993⟩,⟨Z1781,(R (R Z7775 u94 94) u95 95),Z1781,Z1781⟩,(R u113 Z2719 113),Z4494⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5265 u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1158,Z6746,Z1158,Z1158⟩,Z2076,Z3181⟩,⟨⟨(R Z350 u72 72),(R (R (R Z5504 u56 56) u120 120) u126 126),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1319,Z7255,Z1319,Z1319⟩,(R u109 Z2324 109),Z3551⟩,⟨⟨Z724,Z5653,Z724,Z724⟩,⟨Z1573,(R Z7598 u94 94),Z1573,Z1573⟩,(R u113 Z2552 113),Z3854⟩,⟨⟨Z1018,(R (R Z5839 u56 56) u120 120),Z1018,Z1018⟩,⟨Z1853,(R Z7796 u94 94),Z1853,Z1853⟩,Z2787,(R Z4584 u126 126)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5301 u126 126),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1181,(R Z6852 u94 94),Z1181,Z1181⟩,Z2176,Z3264⟩,⟨⟨(R u65 Z440 65),(R Z5549 u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1377,Z7429,Z1377,Z1377⟩,(R u45 (R u43 Z2383 43) 45),Z3635⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5703 u56 56) u120 120) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1590,(R Z7657 u94 94),Z1590,Z1590⟩,(R u113 Z2603 113),Z3881⟩,⟨⟨Z1035,(R Z5867 u124 124),Z1035,Z1035⟩,Z1885,(R u113 Z2924 113),(R Z4698 u124 124)⟩⟩,⟨⟨⟨(R u76 Z175 76),Z5335,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u8 Z1213 8),(R Z7110 u95 95),(R u8 Z1213 8),(R u8 Z1213 8)⟩,(R u107 Z2234 107),Z3318⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(R Z5593 u90 90),(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨Z1417,(R Z7459 u94 94),Z1417,Z1417⟩,(R u49 Z2490 49),Z3716⟩,⟨⟨Z958,Z5755,Z958,Z958⟩,⟨(R (R (R Z1674 u80 80) u94 94) u95 95),Z7732,(R (R (R Z1674 u80 80) u94 94) u95 95),(R (R (R Z1674 u80 80) u94 94) u95 95)⟩,(R (R Z2675 u120 120) u124 124),(R Z4318 u90 90)⟩,⟨⟨Z1094,Z6304,Z1094,Z1094⟩,(R u70 Z1982 70),Z2999,Z5198⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5243 u56 56) u90 90) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1134,(R Z6587 u94 94),Z1134,Z1134⟩,Z2046,(R u45 Z3115 45)⟩,⟨⟨(R u78 (R u70 Z293 70) 78),(R (R Z5427 u56 56) u120 120),(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1306,Z7192,Z1306,Z1306⟩,(R u45 Z2301 45),Z3501⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z5638 u90 90),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R (R Z1516 u94 94) u95 95),(R Z7535 u94 94),(R (R Z1516 u94 94) u95 95),(R (R Z1516 u94 94) u95 95)⟩,(R u49 Z2523 49),Z3810⟩,⟨⟨Z999,(R (R (R Z5811 u56 56) u120 120) u124 124),Z999,Z999⟩,⟨(R u107 Z1815 107),(R Z7781 u94 94),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2734,Z4534⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5273 u56 56) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1162,Z6788,Z1162,Z1162⟩,(R Z2097 u72 72),Z3220⟩,⟨⟨(R u8 Z360 8),(R (R Z5519 u90 90) u126 126),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1323,(R Z7264 u94 94),Z1323,Z1323⟩,(R u109 Z2328 109),Z3578⟩,⟨⟨(R (R Z774 u80 80) u95 95),(R Z5669 u124 124),(R (R Z774 u80 80) u95 95),(R (R Z774 u80 80) u95 95)⟩,⟨Z1577,(R Z7602 u94 94),Z1577,Z1577⟩,(R u113 Z2556 113),Z3861⟩,⟨⟨Z1022,(R (R Z5849 u56 56) u120 120),Z1022,Z1022⟩,⟨Z1864,Z7842,Z1864,Z1864⟩,Z2827,Z4630⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5305 u126 126),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1190,Z7041,Z1190,Z1190⟩,Z2202,Z3270⟩,⟨⟨(R (R Z480 u12 12) u14 14),(R Z5575 u126 126),(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨Z1388,Z7434,Z1388,Z1388⟩,(R u109 (R u107 Z2409 107) 109),Z3653⟩,⟨⟨Z905,(R Z5714 u124 124),Z905,Z905⟩,⟨Z1625,Z7680,Z1625,Z1625⟩,(R u113 Z2614 113),Z3886⟩,⟨⟨Z1044,(R (R (R Z5871 u56 56) u120 120) u126 126),Z1044,Z1044⟩,(R u45 Z1892 45),Z2946,(R (R (R Z4710 u56 56) u120 120) u124 124)⟩⟩,⟨⟨⟨(R u76 Z187 76),(R (R (R Z5348 u56 56) u90 90) u120 120),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1228,(R Z7128 u94 94),Z1228,Z1228⟩,(R u107 Z2240 107),Z3357⟩,⟨⟨(R u107 Z556 107),(R Z5602 u90 90),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1428,Z7482,Z1428,Z1428⟩,(R u113 Z2506 113),Z3735⟩,⟨⟨Z967,(R (R Z5764 u56 56) u120 120),Z967,Z967⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7739 u94 94),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R (R Z2679 u120 120) u124 124),(R Z4426 u90 90)⟩,⟨⟨Z1099,Z6342,Z1099,Z1099⟩,(R u70 Z1988 70),(R u43 Z3018 43),(R Z5206 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5250,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1148,(R Z6598 u94 94),Z1148,Z1148⟩,(R u8 Z2053 8),(R u109 Z3145 109)⟩,⟨⟨(R u8 Z309 8),(R (R Z5450 u56 56) u120 120),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1311,(R Z7230 u95 95),Z1311,Z1311⟩,(R u45 Z2309 45),Z3517⟩,⟨⟨(R u109 Z657 109),(R (R (R Z5643 u56 56) u90 90) u120 120),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1521,(R Z7569 u94 94),Z1521,Z1521⟩,(R u49 Z2528 49),Z3817⟩,⟨⟨Z1003,(R (R Z5824 u56 56) u120 120),Z1003,Z1003⟩,⟨Z1833,(R Z7787 u94 94),Z1833,Z1833⟩,(R Z2757 u56 56),(R Z4546 u126 126)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5281 u56 56) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1166,Z6801,Z1166,Z1166⟩,(R (R Z2101 u72 72) u120 120),Z3238⟩,⟨⟨(R u16 (R u8 Z370 8) 16),(R (R Z5528 u56 56) u120 120),(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨Z1327,Z7406,Z1327,Z1327⟩,(R u45 Z2334 45),Z3593⟩,⟨⟨(R u16 (R u8 Z786 8) 16),(R (R Z5683 u56 56) u120 120),(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨Z1582,Z7641,Z1582,Z1582⟩,(R u49 Z2576 49),Z3868⟩,⟨⟨Z1026,(R (R (R Z5857 u56 56) u120 120) u124 124),Z1026,Z1026⟩,Z1874,Z2833,(R (R Z4678 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5309 u56 56) u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1197,Z7081,Z1197,Z1197⟩,(R u43 Z2214 43),Z3277⟩,⟨⟨(R u78 (R u76 Z496 76) 78),Z5580,(R u78 (R u76 Z496 76) 78),(R u78 (R u76 Z496 76) 78)⟩,⟨(R Z1407 u95 95),(R Z7444 u94 94),(R Z1407 u95 95),(R Z1407 u95 95)⟩,Z2435,Z3677⟩,⟨⟨(R Z930 u90 90),Z5731,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u16 Z1633 16),(R Z7688 u94 94),(R u16 Z1633 16),(R u16 Z1633 16)⟩,Z2628,Z4234⟩,⟨⟨Z1070,Z5984,Z1070,Z1070⟩,(R u109 Z1931 109),Z2958,(R (R Z4718 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z5362,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R (R Z1250 u72 72) u120 120),(R Z7139 u94 94),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,(R u43 Z2245 43),Z3417⟩,⟨⟨(R u76 Z594 76),(R (R Z5606 u90 90) u126 126),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R Z1461 u90 90) u124 124),(R Z7492 u94 94),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,(R u113 Z2510 113),Z3759⟩,⟨⟨Z984,(R Z5776 u124 124),Z984,Z984⟩,⟨Z1731,Z7761,Z1731,Z1731⟩,(R u49 Z2688 49),(R Z4450 u90 90)⟩,⟨⟨Z1106,(R Z6368 u94 94),Z1106,Z1106⟩,Z2012,(R u107 Z3044 107),Z5223⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5257,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1152,Z6698,Z1152,Z1152⟩,Z2060,(R Z3153 u126 126)⟩,⟨⟨Z346,(R (R Z5484 u56 56) u120 120),Z346,Z346⟩,⟨Z1315,(R Z7239 u94 94),Z1315,Z1315⟩,(R u109 Z2315 109),Z3528⟩,⟨⟨(R u109 Z664 109),(R (R (R (R Z5648 u56 56) u90 90) u120 120) u126 126),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1528,(R Z7579 u94 94),Z1528,Z1528⟩,(R u49 Z2532 49),Z3823⟩,⟨⟨Z1007,Z5831,Z1007,Z1007⟩,⟨Z1843,(R Z7791 u94 94),Z1843,Z1843⟩,(R (R Z2782 u120 120) u126 126),Z4570⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z5294 u56 56) u120 120),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1175,Z6827,Z1175,Z1175⟩,(R u109 (R u107 Z2140 107) 109),(R Z3260 u95 95)⟩,⟨⟨(R u8 (R Z376 u6 6) 8),(R Z5540 u126 126),(R u8 (R Z376 u6 6) 8),(R u8 (R Z376 u6 6) 8)⟩,⟨Z1365,Z7419,Z1365,Z1365⟩,(R u109 Z2357 109),Z3614⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5698 u56 56) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1586,(R (R Z7652 u94 94) u95 95),Z1586,Z1586⟩,(R u49 Z2588 49),Z3876⟩,⟨⟨Z1031,(R (R (R Z5863 u56 56) u120 120) u124 124),Z1031,Z1031⟩,Z1880,(R Z2837 u120 120),Z4690⟩⟩,⟨⟨⟨Z139,(R (R Z5323 u56 56) u120 120),Z139,Z139⟩,⟨Z1201,(R Z7098 u94 94),Z1201,Z1201⟩,(R u107 Z2228 107),(R (R (R Z3311 u120 120) u124 124) u126 126)⟩,⟨⟨Z512,(R Z5585 u124 124),Z512,Z512⟩,⟨(R Z1411 u95 95),(R Z7454 u94 94),(R Z1411 u95 95),(R Z1411 u95 95)⟩,(R Z2483 u80 80),Z3707⟩,⟨⟨(R Z934 u90 90),(R Z5745 u126 126),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1647,(R Z7703 u94 94),Z1647,Z1647⟩,(R Z2653 u56 56),(R Z4244 u124 124)⟩,⟨⟨Z1089,Z6130,Z1089,Z1089⟩,Z1955,(R (R Z2993 u124 124) u126 126),Z5194⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),(R (R Z5378 u56 56) u120 120),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1254,(R Z7143 u94 94),Z1254,Z1254⟩,(R u107 Z2269 107),Z3488⟩,⟨⟨(R u76 Z611 76),(R (R Z5614 u90 90) u124 124),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1471,(R Z7513 u94 94),Z1471,Z1471⟩,(R u113 Z2514 113),Z3764⟩,⟨⟨Z989,(R (R (R Z5783 u56 56) u120 120) u124 124),Z989,Z989⟩,⟨Z1756,(R (R Z7771 u94 94) u95 95),Z1756,Z1756⟩,(R u113 Z2712 113),(R (R Z4464 u90 90) u126 126)⟩,⟨⟨(R Z1118 u6 6),(R Z6460 u94 94),(R Z1118 u6 6),(R Z1118 u6 6)⟩,Z2021,Z3067,Z5230⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5236 u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1128,Z6526,Z1128,Z1128⟩,Z2032,Z3078⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(R (R (R Z5412 u56 56) u120 120) u124 124),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨(R Z1302 u90 90),Z7170,(R Z1302 u90 90),(R Z1302 u90 90)⟩,(R u107 (R u76 Z2277 76) 107),Z3496⟩,⟨⟨(R (R u76 Z617 76) u80 80),(R (R (R Z5628 u56 56) u90 90) u120 120),(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨(R (R Z1513 u94 94) u95 95),(R (R Z7531 u94 94) u95 95),(R (R Z1513 u94 94) u95 95),(R (R Z1513 u94 94) u95 95)⟩,(R u113 Z2519 113),Z3795⟩,⟨⟨Z994,(R (R Z5792 u56 56) u120 120),Z994,Z994⟩,⟨Z1782,(R Z7777 u94 94),Z1782,Z1782⟩,(R u113 Z2720 113),(R (R Z4498 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5266 u126 126),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1159,Z6779,Z1159,Z1159⟩,Z2077,Z3182⟩,⟨⟨(R Z351 u72 72),(R (R Z5505 u56 56) u120 120),(R Z351 u72 72),(R Z351 u72 72)⟩,⟨Z1320,(R (R Z7257 u94 94) u95 95),Z1320,Z1320⟩,(R u109 Z2325 109),Z3572⟩,⟨⟨(R u16 Z732 16),Z5658,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1574,(R Z7599 u94 94),Z1574,Z1574⟩,(R u113 Z2553 113),Z3858⟩,⟨⟨Z1019,(R (R Z5843 u56 56) u120 120),Z1019,Z1019⟩,⟨Z1856,(R Z7810 u95 95),Z1856,Z1856⟩,Z2807,Z4588⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5302,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1184,(R Z6853 u94 94),Z1184,Z1184⟩,Z2177,Z3265⟩,⟨⟨Z455,(R Z5556 u124 124),Z455,Z455⟩,⟨Z1378,Z7430,Z1378,Z1378⟩,(R u45 (R u43 Z2393 43) 45),Z3639⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5704 u56 56) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1591,(R Z7658 u94 94),Z1591,Z1591⟩,(R u113 Z2604 113),Z3882⟩,⟨⟨Z1037,(R Z5868 u126 126),Z1037,Z1037⟩,Z1886,(R u113 Z2928 113),(R Z4700 u124 124)⟩⟩,⟨⟨⟨(R u76 Z176 76),Z5339,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u8 Z1215 8),Z7113,(R u8 Z1215 8),(R u8 Z1215 8)⟩,(R u107 Z2235 107),Z3321⟩,⟨⟨(R u107 (R u76 Z548 76) 107),(R (R (R Z5594 u56 56) u90 90) u120 120),(R u107 (R u76 Z548 76) 107),(R u107 (R u76 Z548 76) 107)⟩,⟨Z1420,(R Z7460 u94 94),Z1420,Z1420⟩,(R u49 Z2491 49),Z3718⟩,⟨⟨Z959,(R (R Z5757 u56 56) u120 120),Z959,Z959⟩,⟨(R (R (R Z1675 u80 80) u94 94) u95 95),(R (R Z7733 u94 94) u95 95),(R (R (R Z1675 u80 80) u94 94) u95 95),(R (R (R Z1675 u80 80) u94 94) u95 95)⟩,(R (R Z2676 u120 120) u124 124),(R (R Z4356 u56 56) u120 120)⟩,⟨⟨Z1095,(R Z6316 u94 94),Z1095,Z1095⟩,(R u70 Z1984 70),(R u43 Z3005 43),Z5203⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5244 u90 90) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u70 Z1137 70),(R Z6588 u94 94),(R u70 Z1137 70),(R u70 Z1137 70)⟩,Z2047,(R u45 Z3117 45)⟩,⟨⟨(R (R u70 Z296 70) u72 72),(R (R (R Z5439 u56 56) u90 90) u120 120),(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨Z1308,(R Z7193 u94 94),Z1308,Z1308⟩,(R u45 Z2306 45),Z3503⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R (R Z5639 u56 56) u90 90) u120 120),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R Z1517 u94 94),(R Z7536 u94 94),(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R u49 Z2524 49),Z3811⟩,⟨⟨Z1000,(R (R (R Z5812 u56 56) u120 120) u126 126),Z1000,Z1000⟩,⟨(R u107 Z1818 107),(R Z7782 u94 94),(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2754,(R (R Z4538 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5274 u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1163,Z6792,Z1163,Z1163⟩,(R (R Z2098 u72 72) u120 120),Z3232⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z5521,(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨Z1324,Z7282,Z1324,Z1324⟩,(R u45 Z2330 45),Z3579⟩,⟨⟨(R (R Z775 u80 80) u95 95),(R Z5670 u126 126),(R (R Z775 u80 80) u95 95),(R (R Z775 u80 80) u95 95)⟩,⟨Z1578,(R Z7604 u94 94),Z1578,Z1578⟩,(R u113 Z2557 113),Z3862⟩,⟨⟨Z1023,(R (R Z5853 u56 56) u120 120),Z1023,Z1023⟩,⟨Z1869,Z7845,Z1869,Z1869⟩,Z2828,(R (R Z4634 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5306,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1193,Z7070,Z1193,Z1193⟩,Z2203,Z3271⟩,⟨⟨(R (R Z481 u12 12) u14 14),(R (R Z5577 u56 56) u120 120),(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨Z1394,(R Z7435 u94 94),Z1394,Z1394⟩,(R u109 (R u107 Z2419 107) 109),Z3656⟩,⟨⟨Z906,(R Z5715 u126 126),Z906,Z906⟩,⟨(R u16 Z1628 16),Z7683,(R u16 Z1628 16),(R u16 Z1628 16)⟩,(R u113 Z2616 113),(R Z4202 u90 90)⟩,⟨⟨Z1064,Z5970,Z1064,Z1064⟩,(R u45 Z1899 45),Z2947,(R (R (R Z4712 u56 56) u120 120) u124 124)⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z5349 u90 90) u124 124),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1229,Z7135,Z1229,Z1229⟩,(R u107 Z2241 107),Z3359⟩,⟨⟨(R u107 Z557 107),(R Z5603 u90 90),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u76 Z1445 76),Z7484,(R u76 Z1445 76),(R u76 Z1445 76)⟩,(R u113 Z2507 113),Z3737⟩,⟨⟨Z980,(R Z5766 u126 126),Z980,Z980⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z7740 u94 94),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R (R Z2680 u120 120) u124 124),(R Z4430 u90 90)⟩,⟨⟨Z1100,Z6346,Z1100,Z1100⟩,Z1990,(R u107 Z3037 107),Z5207⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5253,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1149,(R Z6599 u94 94),Z1149,Z1149⟩,Z2054,(R u109 Z3147 109)⟩,⟨⟨Z340,(R (R Z5460 u56 56) u120 120),Z340,Z340⟩,⟨Z1312,Z7233,Z1312,Z1312⟩,(R u45 Z2310 45),Z3519⟩,⟨⟨(R u109 Z659 109),(R (R Z5644 u90 90) u124 124),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1523,Z7574,Z1523,Z1523⟩,(R u49 Z2529 49),Z3818⟩,⟨⟨Z1004,(R (R Z5828 u56 56) u120 120),Z1004,Z1004⟩,⟨Z1837,(R Z7788 u94 94),Z1837,Z1837⟩,Z2759,Z4550⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5288 u56 56) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1167,(R Z6809 u94 94),Z1167,Z1167⟩,(R u45 (R u43 Z2103 43) 45),Z3239⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z5532,(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨Z1360,Z7410,Z1360,Z1360⟩,(R u45 Z2335 45),Z3596⟩,⟨⟨(R u16 Z787 16),(R (R Z5689 u56 56) u120 120),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1583,(R Z7643 u94 94),Z1583,Z1583⟩,(R u49 Z2577 49),Z3873⟩,⟨⟨Z1027,(R (R (R Z5858 u56 56) u120 120) u126 126),Z1027,Z1027⟩,Z1875,(R Z2834 u120 120),(R (R Z4680 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5310 u124 124) u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1198 u95 95),Z7083,(R Z1198 u95 95),(R Z1198 u95 95)⟩,(R u43 Z2224 43),Z3280⟩,⟨⟨(R u78 (R u76 Z498 76) 78),(R (R (R Z5581 u56 56) u120 120) u124 124),(R u78 (R u76 Z498 76) 78),(R u78 (R u76 Z498 76) 78)⟩,⟨(R Z1408 u95 95),Z7449,(R Z1408 u95 95),(R Z1408 u95 95)⟩,(R u16 Z2455 16),Z3680⟩,⟨⟨(R Z931 u90 90),(R (R Z5739 u56 56) u120 120),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u16 Z1637 16),Z7695,(R u16 Z1637 16),(R u16 Z1637 16)⟩,Z2648,Z4236⟩,⟨⟨Z1077,Z6010,Z1077,Z1077⟩,Z1939,Z2959,(R (R Z4720 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z5363,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1251 u72 72) u120 120),(R Z7140 u94 94),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,(R u43 Z2247 43),Z3462⟩,⟨⟨(R u76 Z599 76),(R Z5607 u90 90),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1466,(R Z7503 u94 94),Z1466,Z1466⟩,(R u113 Z2511 113),Z3760⟩,⟨⟨Z985,(R Z5777 u126 126),Z985,Z985⟩,⟨Z1742,Z7764,Z1742,Z1742⟩,(R u49 Z2694 49),(R (R (R Z4454 u56 56) u90 90) u120 120)⟩,⟨⟨Z1108,Z6450,Z1108,Z1108⟩,Z2017,(R u107 Z3045 107),Z5224⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5262,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1153,Z6700,Z1153,Z1153⟩,(R u8 Z2062 8),Z3176⟩,⟨⟨(R Z347 u72 72),(R (R Z5495 u56 56) u120 120),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1316,Z7246,Z1316,Z1316⟩,(R u109 Z2316 109),Z3536⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R (R (R Z5649 u56 56) u90 90) u120 120),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1530,Z7584,Z1530,Z1530⟩,(R u113 Z2549 113),Z3825⟩,⟨⟨Z1008,(R (R (R Z5832 u56 56) u120 120) u124 124),Z1008,Z1008⟩,⟨Z1849,(R Z7792 u94 94),Z1849,Z1849⟩,(R Z2783 u120 120),Z4572⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5298,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1177,(R Z6849 u94 94),Z1177,Z1177⟩,(R u109 (R u107 Z2141 107) 109),(R Z3261 u95 95)⟩,⟨⟨(R u1 Z408 1),Z5546,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1368,Z7422,Z1368,Z1368⟩,(R u109 (R u78 Z2359 78) 109),Z3620⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5699 u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1587,(R Z7654 u94 94),Z1587,Z1587⟩,(R u49 Z2590 49),Z3878⟩,⟨⟨Z1032,(R (R (R Z5864 u56 56) u120 120) u126 126),Z1032,Z1032⟩,Z1881,(R Z2838 u120 120),Z4692⟩⟩,⟨⟨⟨Z141,Z5328,Z141,Z141⟩,⟨(R u8 Z1204 8),Z7107,(R u8 Z1204 8),(R u8 Z1204 8)⟩,(R u107 Z2229 107),(R (R (R Z3312 u120 120) u124 124) u126 126)⟩,⟨⟨(R u43 Z531 43),(R Z5586 u126 126),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1412 u95 95),(R Z7455 u94 94),(R Z1412 u95 95),(R Z1412 u95 95)⟩,(R Z2484 u80 80),Z3708⟩,⟨⟨Z936,(R (R (R Z5747 u56 56) u120 120) u124 124),Z936,Z936⟩,⟨Z1669,(R Z7704 u94 94),Z1669,Z1669⟩,(R Z2654 u56 56),Z4250⟩,⟨⟨Z1090,Z6132,Z1090,Z1090⟩,(R Z1967 u6 6),(R (R (R Z2994 u90 90) u124 124) u126 126),(R Z5195 u90 90)⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z5392,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1255,(R Z7144 u94 94),Z1255,Z1255⟩,(R u107 Z2270 107),Z3489⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R (R Z5615 u90 90) u126 126),(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨Z1477,(R Z7514 u95 95),Z1477,Z1477⟩,(R u113 Z2515 113),Z3765⟩,⟨⟨Z990,(R (R (R Z5784 u56 56) u120 120) u126 126),Z990,Z990⟩,⟨Z1772,(R (R Z7772 u94 94) u95 95),Z1772,Z1772⟩,(R u113 Z2713 113),(R Z4466 u90 90)⟩,⟨⟨(R Z1119 u6 6),Z6474,(R Z1119 u6 6),(R Z1119 u6 6)⟩,Z2023,Z3070,(R (R Z5231 u56 56) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18675 ok18675)
