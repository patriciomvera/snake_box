import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1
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
private def s30659 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 215373) (lf 3589) (lf 3589)) (node (lf 8139281) (lf 6344752262828056) (lf 8139281) (lf 8139281)) (node (lf 48064151) (lf 7049679613228078) (lf 48064151) (lf 48064151)) (node (lf 117443) (lf 17617726241812) (lf 117443) (lf 117443))) (node (node (lf 9808654857) (lf 13423689620496) (lf 9808654857) (lf 9808654857)) (node (lf 31319216807) (lf 22568521756) (lf 31319216807) (lf 31319216807)) (node (lf 8471211551) (lf 8951012525644864) (lf 8471211551) (lf 8471211551)) (node (lf 120427) (lf 8315628749348902) (lf 120427) (lf 120427))) (node (node (lf 23526186631) (lf 12806024623156) (lf 23526186631) (lf 23526186631)) (node (lf 16241464267916) (lf 6766965536346142) (lf 16241464267916) (lf 16241464267916)) (node (lf 5876288089845695494) (lf 7331836686534664) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 30714421) (lf 8177091625394224) (lf 30714421) (lf 30714421))) (node (node (lf 7121154581) (lf 6344751189086224) (lf 7121154581) (lf 7121154581)) (node (lf 5478632320136138768) (lf 6768203829113896) (lf 5478632320136138768) (lf 5478632320136138768)) (node (lf 21273161) (lf 8388193027661836) (lf 21273161) (lf 21273161)) (node (lf 206095) (lf 17624997095532) (lf 206095) (lf 206095)))) (node (node (node (lf 71303) (lf 221527) (lf 71303) (lf 71303)) (node (lf 13569905189) (lf 8948670694709272) (lf 13569905189) (lf 13569905189)) (node (lf 50686633) (lf 17478134048814) (lf 50686633) (lf 50686633)) (node (lf 27576869) (lf 8174203796737060) (lf 27576869) (lf 27576869))) (node (node (lf 7048438653193348) (lf 17480959458328) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 5372024291182269986) (lf 12805191785500) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 34276212407) (lf 6905775927597064) (lf 34276212407) (lf 34276212407)) (node (lf 31871060140) (lf 8600952018882598) (lf 31871060140) (lf 31871060140))) (node (node (lf 74257) (lf 14182002492992) (lf 74257) (lf 74257)) (node (lf 8468059663) (lf 11978417396766) (lf 8468059663) (lf 8468059663)) (node (lf 31325523653) (lf 5991120222297100) (lf 31325523653) (lf 31325523653)) (node (lf 25854391406680) (lf 17617734106162) (lf 25854391406680) (lf 25854391406680))) (node (node (lf 24199113348) (lf 6345163505949712) (lf 24199113348) (lf 24199113348)) (node (lf 7933291059) (lf 6415536008748076) (lf 7933291059) (lf 7933291059)) (node (lf 61017) (lf 7329638468569102) (lf 61017) (lf 61017)) (lf 200999))) (node (node (node (lf 9710085) (lf 216433) (lf 9710085) (lf 9710085)) (node (lf 8034429470852228) (lf 7049676660438040) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 25684698795) (lf 24181250100) (lf 25684698795) (lf 25684698795)) (node (lf 60132005) (lf 8385997225615396) (lf 60132005) (lf 60132005))) (node (node (lf 6047408653) (lf 26222821404) (lf 6047408653) (lf 6047408653)) (node (lf 88621) (lf 13218583964700) (lf 88621) (lf 88621)) (node (lf 8950050334534814) (lf 8174062599686152) (lf 8950050334534814) (lf 8950050334534814)) (node (lf 34288291503) (lf 8316591358901290) (lf 34288291503) (lf 34288291503))) (node (node (lf 10884489741) (lf 10464695169040) (lf 10884489741) (lf 10884489741)) (node (lf 32128197295) (lf 13215367987230) (lf 32128197295) (lf 32128197295)) (node (lf 8177645701663880) (lf 6203738284902412) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 13449173917031518) (lf 8601367556971582) (lf 13449173917031518) (lf 13449173917031518))) (node (node (lf 6564361) (lf 7260781820802064) (lf 6564361) (lf 6564361)) (node (lf 8527424074368146) (lf 6768204365984812) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 23374409) (lf 8174888038719502) (lf 23374409) (lf 23374409)) (lf 207153))) (node (node (node (lf 10228231) (lf 215421) (lf 10228231) (lf 10228231)) (node (lf 86569) (lf 12390725860380) (lf 86569) (lf 86569)) (node (lf 27181) (lf 7050093540704314) (lf 27181) (lf 27181)) (node (lf 119401) (lf 8388196248887332) (lf 119401) (lf 119401))) (node (node (lf 73231) (lf 26213914654) (lf 73231) (lf 73231)) (node (lf 11815437) (lf 17480549957660) (lf 11815437) (lf 11815437)) (node (lf 100933) (lf 6274931126460424) (lf 100933) (lf 100933)) (node (lf 27566641) (lf 6908392636441648) (lf 27566641) (lf 27566641))) (node (node (lf 12114126772360) (lf 12801165244432) (lf 12114126772360) (lf 12114126772360)) (node (lf 8386960926002318) (lf 6345166727175208) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 6020121941324106766) (lf 17615039779852) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 201987) (lf 8389851421921360) (lf 201987) (lf 201987))) (node (node (lf 14861) (lf 13764315330584) (lf 14861) (lf 14861)) (node (lf 24340417173) (lf 17477865609260) (lf 24340417173) (lf 24340417173)) (node (lf 65119) (lf 17624972453902) (lf 65119) (lf 65119)) (lf 209815)))) (node (node (node (node (lf 5639) (lf 213327) (lf 5639) (lf 5639)) (node (lf 17054233) (lf 7048439709847576) (lf 17054233) (lf 17054233)) (node (lf 64847543) (lf 8949635720180782) (lf 64847543) (lf 64847543)) (node (lf 118467) (lf 8600949602963476) (lf 118467) (lf 118467))) (node (node (lf 27015844487) (lf 17480957361168) (lf 27015844487) (lf 27015844487)) (node (lf 23800924809) (lf 11980286482460) (lf 23800924809) (lf 23800924809)) (node (lf 8470158879) (lf 17481623709768) (lf 8470158879) (lf 8470158879)) (node (lf 62773995) (lf 8175028698899494) (lf 62773995) (lf 62773995))) (node (node (lf 27829019279) (lf 13218609922102) (lf 27829019279) (lf 27829019279)) (node (lf 6589011495) (lf 6133921711937566) (lf 6589011495) (lf 6589011495)) (node (lf 60661447) (lf 8388192490790920) (lf 60661447) (lf 60661447)) (node (lf 64349364) (lf 17620149510192) (lf 64349364) (lf 64349364))) (node (node (lf 11416119813) (lf 11564221485072) (lf 11416119813) (lf 11416119813)) (node (lf 25950510761) (lf 12804393301032) (lf 25950510761) (lf 25950510761)) (node (lf 28105872017) (lf 8600948529221644) (lf 28105872017) (lf 28105872017)) (lf 205077))) (node (node (node (lf 99979) (lf 207763) (lf 99979) (lf 99979)) (node (lf 5263726380768838660) (lf 11977612090392) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 13218614431896) (lf 12531126004788) (lf 13218614431896) (lf 13218614431896)) (node (lf 30722629) (lf 6204153822991396) (lf 30722629) (lf 30722629))) (node (node (lf 3938827) (lf 23396637724) (lf 3938827) (lf 3938827)) (node (lf 25144679083) (lf 14179586563100) (lf 25144679083) (lf 25144679083)) (node (lf 25684700847) (lf 8594625800443912) (lf 25684700847) (lf 25684700847)) (node (lf 122479) (lf 8601364335746086) (lf 122479) (lf 122479))) (node (node (lf 10876100109) (lf 17480969944128) (lf 10876100109) (lf 10876100109)) (node (lf 14914706983) (lf 12390734260254) (lf 14914706983) (lf 14914706983)) (node (lf 29180138181) (lf 8313288797461516) (lf 29180138181) (lf 29180138181)) (node (lf 50496852056) (lf 17623371272242) (lf 50496852056) (lf 50496852056))) (node (node (lf 14433815) (lf 8948807059921936) (lf 14433815) (lf 14433815)) (node (lf 5516420955310679586) (lf 11980294347820) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 60999) (lf 17614234994702) (lf 60999) (lf 60999)) (lf 216361))) (node (node (node (lf 39129733) (lf 211321) (lf 39129733) (lf 39129733)) (node (lf 5299825684777029154) (lf 7050088977301528) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 49112234) (lf 17478939355188) (lf 49112234) (lf 49112234)) (node (lf 27577895) (lf 8597240898675748) (lf 27577895) (lf 27577895))) (node (node (lf 4829408839209325572) (lf 42768412) (lf 4829408839209325572) (lf 4829408839209325572)) (node (lf 14642600491) (lf 24449674268) (lf 14642600491) (lf 14642600491)) (node (lf 33343) (lf 17614233421832) (lf 33343) (lf 33343)) (node (lf 16455422287022) (lf 8177090820087850) (lf 16455422287022) (lf 16455422287022))) (node (node (lf 21258769) (lf 6343651677450256) (lf 21258769) (lf 21258769)) (node (lf 32123999911) (lf 21228460062) (lf 32123999911) (lf 32123999911)) (node (lf 14649955909) (lf 8174063136557068) (lf 14649955909) (lf 14649955909)) (node (lf 34560929519) (lf 8388200543854660) (lf 34560929519) (lf 34560929519))) (node (node (lf 40184457) (lf 13213488939024) (lf 40184457) (lf 40184457)) (node (lf 13919765) (lf 8949635451745324) (lf 13919765) (lf 13919765)) (node (lf 23368217) (lf 8316587600804878) (lf 23368217) (lf 23368217)) (lf 205107))) (node (node (node (lf 37556871) (lf 213375) (lf 37556871) (lf 37556871)) (node (lf 6587436553) (lf 13765120637980) (lf 6587436553) (lf 6587436553)) (node (lf 97855) (lf 8950049647657018) (lf 97855) (lf 97855)) (node (lf 53833) (lf 8389845516341284) (lf 53833) (lf 53833))) (node (node (lf 6316367371) (lf 13216730873896) (lf 6316367371) (lf 6316367371)) (node (lf 23801976485) (lf 17481623703580) (lf 23801976485) (lf 23801976485)) (node (lf 11428727301) (lf 8174887233413128) (lf 11428727301) (lf 11428727301)) (node (lf 25303558692912) (lf 6909217270168624) (lf 25303558692912) (lf 25303558692912))) (node (node (lf 14317311564936) (lf 14175560022032) (lf 14317311564936) (lf 14317311564936)) (node (lf 6589010449) (lf 11979757476904) (lf 6589010449) (lf 6589010449)) (node (lf 32132931215) (lf 8315625259687948) (lf 32132931215) (lf 32132931215)) (node (lf 206083) (lf 8601232533936208) (lf 206083) (lf 206083))) (node (node (lf 16530967) (lf 17475181230104) (lf 16530967) (lf 16530967)) (node (lf 64318101) (lf 6556686083450926) (lf 64318101) (lf 64318101)) (node (lf 67219664) (lf 8596276678510612) (lf 67219664) (lf 67219664)) (lf 204101)))) (node (node (node (node (lf 34315) (lf 211285) (lf 34315) (lf 34315)) (node (lf 20003) (lf 6345027140737048) (lf 20003) (lf 20003)) (node (lf 25683650199) (lf 13217515470894) (lf 25683650199) (lf 25683650199)) (node (lf 120483) (lf 17623900280852) (lf 120483) (lf 120483))) (node (node (lf 27015844485) (lf 13216056901656) (lf 27015844485) (lf 27015844485)) (node (lf 31317117577) (lf 13217241782300) (lf 31317117577) (lf 31317117577)) (node (lf 5730834862954798110) (lf 34405918256) (lf 5730834862954798110) (lf 5730834862954798110)) (node (lf 55915) (lf 17617730960422) (lf 55915) (lf 55915))) (node (node (lf 27824823943) (lf 13219146793018) (lf 27824823943) (lf 27824823943)) (node (lf 8468586023) (lf 11840976345118) (lf 8468586023) (lf 8468586023)) (node (lf 14112033289) (lf 8389841758244872) (lf 14112033289) (lf 14112033289)) (node (lf 126583) (lf 17623370747952) (lf 126583) (lf 126583))) (node (node (lf 4974933053048890372) (lf 6415394811697168) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 25950509713) (lf 7261197358891048) (lf 25950509713) (lf 25950509713)) (node (lf 43603) (lf 17623898183692) (lf 43603) (lf 43603)) (lf 218399))) (node (node (node (lf 68101) (lf 202083) (lf 68101) (lf 68101)) (node (lf 30781297317) (lf 6767789364766744) (lf 30781297317) (lf 30781297317)) (node (lf 25817600152) (lf 8949636525487156) (lf 25817600152) (lf 25817600152)) (node (lf 64344805) (lf 8315216164049956) (lf 64344805) (lf 64344805))) (node (node (lf 37558923) (lf 24201947164) (lf 37558923) (lf 37558923)) (node (lf 31590275755) (lf 12805997094940) (lf 31590275755) (lf 31590275755)) (node (lf 34275686063) (lf 6202638236395528) (lf 34275686063) (lf 34275686063)) (node (lf 29150767) (lf 8174891796815914) (lf 29150767) (lf 29150767))) (node (node (lf 12853775) (lf 17481641819208) (lf 12853775) (lf 12853775)) (node (lf 23802500775) (lf 12528173214750) (lf 23802500775) (lf 23802500775)) (node (lf 29178038921) (lf 6202638773266444) (lf 29178038921) (lf 29178038921)) (node (lf 63083) (lf 8176268870715454) (lf 63083) (lf 63083))) (node (node (lf 48050839) (lf 12388855212048) (lf 48050839) (lf 48050839)) (node (lf 25146254995) (lf 6767792049121324) (lf 25146254995) (lf 25146254995)) (node (lf 111303) (lf 7330050785432590) (lf 111303) (lf 111303)) (lf 204075))) (node (node (node (lf 43326085) (lf 217465) (lf 43326085) (lf 43326085)) (node (lf 23532490375) (lf 8950045084254232) (lf 23532490375) (lf 23532490375)) (node (lf 15493661) (lf 13218587115574) (lf 15493661) (lf 15493661)) (node (lf 64869095) (lf 8316590553594916) (lf 64869095) (lf 64869095))) (node (node (lf 23257750155) (lf 22038044) (lf 23257750155) (lf 23257750155)) (node (lf 28596779) (lf 24984450076) (lf 28596779) (lf 28596779)) (node (lf 67470015) (lf 6696456399899656) (lf 67470015) (lf 67470015)) (node (lf 29153873) (lf 8319477576945706) (lf 29153873) (lf 29153873))) (node (node (lf 28089589389) (lf 10464709849104) (lf 28089589389) (lf 28089589389)) (node (lf 25681546895) (lf 6133923054114856) (lf 25681546895) (lf 25681546895)) (node (lf 11688643994620996) (lf 6203875723856908) (lf 11688643994620996) (lf 11688643994620996)) (node (lf 34426707134) (lf 8389849811308612) (lf 34426707134) (lf 34426707134))) (node (node (lf 8141339) (lf 10878086297624) (lf 8141339) (lf 8141339)) (node (lf 15717393941) (lf 13217247035436) (lf 15717393941) (lf 15717393941)) (node (lf 56988313) (lf 8599299530203150) (lf 56988313) (lf 56988313)) (lf 219447))) (node (node (node (lf 39657095) (lf 13420736819216) (lf 39657095) (lf 39657095)) (node (lf 14105727525) (lf 17475986537500) (lf 14105727525) (lf 14105727525)) (node (lf 17062723131) (lf 13769685110848) (lf 17062723131) (lf 17062723131)) (node (lf 31333388969) (lf 8601226628356132) (lf 31333388969) (lf 31333388969))) (node (node (lf 10615537167) (lf 23128217644) (lf 10615537167) (lf 10615537167)) (node (lf 31855040165) (lf 27670912028) (lf 31855040165) (lf 31855040165)) (node (lf 30788651653) (lf 17615844040712) (lf 30788651653) (lf 30788651653)) (node (lf 64349875) (lf 8386960908909616) (lf 64349875) (lf 64349875))) (node (node (lf 39660179) (lf 6062589015505936) (lf 39660179) (lf 39660179)) (node (lf 12869137) (lf 6767791512250408) (lf 12869137) (lf 12869137)) (node (lf 16383207115918) (lf 8175849842965516) (lf 16383207115918) (lf 16383207115918)) (node (lf 201993) (lf 8390129521055848) (lf 201993) (lf 201993))) (node (node (lf 41757838) (lf 6344065068055576) (lf 41757838) (lf 41757838)) (node (lf 8470160935) (lf 6556823522405422) (lf 8470160935) (lf 8470160935)) (node (lf 54887) (lf 7330463907602452) (lf 54887) (lf 54887)) (lf 209223)))) (node (node (node (node (lf 71301) (lf 210263) (lf 71301) (lf 71301)) (node (lf 85667) (lf 7048714587756568) (lf 85667) (lf 85667)) (node (lf 48065177) (lf 13767271288878) (lf 48065177) (lf 48065177)) (node (lf 117349) (lf 6203878945082404) (lf 117349) (lf 117349))) (node (node (lf 27017945737) (lf 14182424550424) (lf 27017945737) (lf 27017945737)) (node (lf 61166217) (lf 23107491868) (lf 61166217) (lf 61166217)) (node (lf 25954186911) (lf 16799258171487) (lf 25954186911) (lf 25954186911)) (node (lf 28613165) (lf 8388196517322790) (lf 28613165) (lf 28613165))) (node (node (lf 7259957204161670) (lf 17480968371258) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 14914708015) (lf 6345165384997918) (lf 14914708015) (lf 14914708015)) (node (lf 5912387393181747208) (lf 8601222870259720) (lf 5912387393181747208) (lf 5912387393181747208)) (node (lf 66973427) (lf 8601365677923376) (lf 66973427) (lf 66973427))) (node (node (lf 20440228996) (lf 11839097296912) (lf 20440228996) (lf 20440228996)) (node (lf 12186746441872) (lf 13766465982504) (lf 12186746441872) (lf 12186746441872)) (node (lf 11970669802988612) (lf 5851894829828110) (lf 11970669802988612) (lf 11970669802988612)) (lf 204069))) (node (node (node (lf 18092549) (lf 205711) (lf 18092549) (lf 18092549)) (node (lf 6345029317903492) (lf 6767926803721240) (lf 6345029317903492) (lf 6345029317903492)) (node (lf 16545323) (lf 13218320777268) (lf 16545323) (lf 16545323)) (node (lf 62245573) (lf 6908253586874404) (lf 62245573) (lf 62245573))) (node (node (lf 72205) (lf 25007256604) (lf 72205) (lf 72205)) (node (lf 8245948290520738) (lf 14180391872540) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 34275683999) (lf 6203737748031496) (lf 34275683999) (lf 34275683999)) (node (lf 17074789935) (lf 17615852953642) (lf 17074789935) (lf 17074789935))) (node (node (lf 6581131785) (lf 34142485580) (lf 6581131785) (lf 6581131785)) (node (lf 25682075303) (lf 8949633572697118) (lf 25682075303) (lf 25682075303)) (node (lf 8177645701663940) (lf 8595176093132812) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 63085) (lf 8319480261300286) (lf 63085) (lf 63085))) (node (node (lf 48053911) (lf 12526294166544) (lf 48053911) (lf 48053911)) (node (lf 32664020627) (lf 6556823253969964) (lf 32664020627) (lf 32664020627)) (node (lf 102039) (lf 6274931931766798) (lf 102039) (lf 102039)) (lf 216367))) (node (node (node (lf 51726981) (lf 201607) (lf 51726981) (lf 51726981)) (node (lf 8104935923207842) (lf 17475181258776) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 33333) (lf 24449685558) (lf 33333) (lf 33333)) (node (lf 62770887) (lf 8317002870458404) (lf 62770887) (lf 62770887))) (node (node (lf 11839114384516) (lf 34142485532) (lf 11839114384516) (lf 11839114384516)) (node (lf 14642600485) (lf 13769684058140) (lf 14642600485) (lf 14642600485)) (node (lf 35395) (lf 8385306272746504) (lf 35395) (lf 35395)) (node (lf 29139505) (lf 8601227433662506) (lf 29139505) (lf 29139505))) (node (node (lf 23794621065) (lf 11839088900112) (lf 23794621065) (lf 23794621065)) (node (lf 6697148857535630) (lf 7048716735240232) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 11688643994617868) (lf 6204150601765900) (lf 11688643994617868) (lf 11688643994617868)) (node (lf 197891) (lf 8601230923323460) (lf 197891) (lf 197891))) (node (node (lf 14875) (lf 12389920552984) (lf 14875) (lf 14875)) (node (lf 15717386773) (lf 13767002853420) (lf 15717386773) (lf 15717386773)) (node (lf 63051) (lf 8390117441460238) (lf 63051) (lf 63051)) (lf 205117))) (node (node (node (lf 6977933276680327) (lf 13421542128656) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 10421727417093128) (lf 12529507520540) (lf 10421727417093128) (lf 10421727417093128)) (node (lf 8740691487) (lf 14182002497600) (lf 8740691487) (lf 8740691487)) (node (lf 16042568028328) (lf 8596691411293222) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 21378702987) (lf 13217536180270) (lf 21378702987) (lf 21378702987)) (node (lf 31856089741) (lf 6133646834028574) (lf 31856089741) (lf 31856089741)) (node (lf 15694935983236) (lf 8597237140579336) (lf 15694935983236) (lf 15694935983236)) (node (lf 60019) (lf 8317004481071152) (lf 60019) (lf 60019))) (node (node (lf 76309) (lf 10877026712592) (lf 76309) (lf 76309)) (node (lf 8737018385) (lf 6556822717099048) (lf 8737018385) (lf 8737018385)) (node (lf 21274189) (lf 8176262159829004) (lf 21274189) (lf 21274189)) (node (lf 203021) (lf 17624190737512) (lf 203021) (lf 203021))) (node (node (lf 25543126158) (lf 10878100454424) (lf 25543126158) (lf 25543126158)) (node (lf 10915271640894486) (lf 7260510969424942) (lf 10915271640894486) (lf 10915271640894486)) (node (lf 6381115388755739682) (lf 8597101312237588) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 216393))))) (node (node (node (node (node (lf 5637) (lf 216397) (lf 5637) (lf 5637)) (node (lf 17055257) (lf 6415121007530008) (lf 17055257) (lf 17055257)) (node (lf 64843443) (lf 12805196510254) (lf 64843443) (lf 64843443)) (node (lf 117411) (lf 8177087867297812) (lf 117411) (lf 117411))) (node (node (lf 4758337232222555140) (lf 13426105548816) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 44387977) (lf 14178781253660) (lf 44387977) (lf 44387977)) (node (lf 17062196791) (lf 17480549967936) (lf 17062196791) (lf 17062196791)) (node (lf 29153899) (lf 8385997494050854) (lf 29153899) (lf 29153899))) (node (node (lf 27821153927) (lf 13218341486644) (lf 27821153927) (lf 27821153927)) (node (lf 16241060825228) (lf 7048440515153950) (lf 16241060825228) (lf 16241060825228)) (node (lf 54366919) (lf 8316999112361992) (lf 54366919) (lf 54366919)) (node (lf 30714421) (lf 8317829114798128) (lf 30714421) (lf 30714421))) (node (node (lf 11416121877) (lf 6415119933788176) (lf 11416121877) (lf 11416121877)) (node (lf 23802501801) (lf 7049678807921704) (lf 23802501801) (lf 23802501801)) (node (lf 21273105) (lf 17620140072972) (lf 21273105) (lf 21273105)) (node (lf 218385) (lf 17624997619822) (lf 218385) (lf 218385)))) (node (node (node (lf 75399) (lf 210267) (lf 75399) (lf 75399)) (node (lf 5262036981152760836) (lf 6345164579691544) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 50686617) (lf 6556824327711796) (lf 50686617) (lf 50686617)) (node (lf 30726757) (lf 8314941286140964) (lf 30726757) (lf 30726757))) (node (node (lf 7048439728771718) (lf 26213891100) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 5372023466279846922) (lf 13217510218780) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 25954180767) (lf 7327988395808776) (lf 25954180767) (lf 25954180767)) (node (lf 62248108) (lf 17623368126502) (lf 62248108) (lf 62248108))) (node (node (lf 2285640201) (lf 14182435036224) (lf 2285640201) (lf 2285640201)) (node (lf 14914706987) (lf 6556683935967262) (lf 14914706987) (lf 14914706987)) (node (lf 27030030985) (lf 6202226456402956) (lf 27030030985) (lf 27030030985)) (node (lf 50496858216) (lf 8177091893829682) (lf 50496858216) (lf 50496858216))) (node (node (lf 77335) (lf 6556269740055568) (lf 77335) (lf 77335)) (node (lf 15449483827) (lf 6556273498151980) (lf 15449483827) (lf 15449483827)) (node (lf 45591) (lf 8174063404992526) (lf 45591) (lf 45591)) (lf 202023))) (node (node (node (lf 18098693) (lf 218023) (lf 18098693) (lf 18098693)) (node (lf 85543) (lf 12802243720216) (lf 85543) (lf 85543)) (node (lf 25550480554) (lf 17478939351092) (lf 25550480554) (lf 25550480554)) (node (lf 8601235784829092) (lf 8597103459721252) (lf 8601235784829092) (lf 8601235784829092))) (node (node (lf 10342375949) (lf 26862437916) (lf 10342375949) (lf 10342375949)) (node (lf 6588487205) (lf 13768341875740) (lf 6588487205) (lf 6588487205)) (node (lf 8949980942916766) (lf 8314800089090056) (lf 8949980942916766) (lf 8949980942916766)) (node (lf 34288279215) (lf 8598066337709098) (lf 34288279215) (lf 34288279215))) (node (node (lf 12853769) (lf 5921439209238544) (lf 12853769) (lf 12853769)) (node (lf 32124526223) (lf 8950045889560606) (lf 32124526223) (lf 32124526223)) (node (lf 8177645701662856) (lf 6274107029604364) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 13449173917023294) (lf 17624179727422) (lf 13449173917023294) (lf 13449173917023294))) (node (node (lf 9857674860046344) (lf 12801172075536) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 8527424342803602) (lf 7049679344792620) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 45653) (lf 8315625528123406) (lf 45653) (lf 45653)) (lf 197939))) (node (node (node (lf 10231303) (lf 219517) (lf 10231303) (lf 10231303)) (node (lf 6587436581) (lf 12528165338140) (lf 6587436581) (lf 6587436581)) (node (lf 27165) (lf 13219123986490) (lf 27165) (lf 27165)) (node (lf 53863) (lf 8599302482993188) (lf 53863) (lf 53863))) (node (node (lf 6316368399) (lf 14182426123294) (lf 6316368399) (lf 6316368399)) (node (lf 28596773) (lf 26863505436) (lf 28596773) (lf 28596773)) (node (lf 11428729413) (lf 6697143594672136) (lf 11428729413) (lf 11428729413)) (node (lf 25303559753808) (lf 7330605104653360) (lf 25303559753808) (lf 25303559753808))) (node (node (lf 14313150027912) (lf 13213483677712) (lf 14313150027912) (lf 14313150027912)) (node (lf 8386960790473870) (lf 6415535471877160) (lf 8386960790473870) (lf 8386960790473870)) (node (lf 6020685853485732878) (lf 6908250365648908) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 203659) (lf 8600957656027216) (lf 203659) (lf 203659))) (node (node (lf 7612941) (lf 20421031960) (lf 7612941) (lf 7612941)) (node (lf 32930883237) (lf 14179319716908) (lf 32930883237) (lf 32930883237)) (node (lf 48671) (lf 6274108103346196) (lf 48671) (lf 48671)) (lf 222127)))) (node (node (node (node (lf 9735) (lf 215375) (lf 9735) (lf 9735)) (node (lf 17054225) (lf 11565295226904) (lf 17054225) (lf 17054225)) (node (lf 48058007) (lf 7050091930091566) (lf 48058007) (lf 48058007)) (node (lf 118435) (lf 17623363407892) (lf 118435) (lf 118435))) (node (node (lf 27017941639) (lf 26212317208) (lf 27017941639) (lf 27017941639)) (node (lf 31319216805) (lf 12392604915740) (lf 31319216805) (lf 31319216805)) (node (lf 17062194735) (lf 27670912076) (lf 17062194735) (lf 17062194735)) (node (lf 62248619) (lf 8315766188303398) (lf 62248619) (lf 62248619))) (node (node (lf 23529856651) (lf 14182432414774) (lf 23529856651) (lf 23529856651)) (node (lf 8468586027) (lf 6345027946043422) (lf 8468586027) (lf 8468586027)) (node (lf 102985) (lf 8599298724896776) (lf 102985) (lf 102985)) (node (lf 32946899124) (lf 8319478382252080) (lf 32946899124) (lf 32946899124))) (node (node (lf 11422415381) (lf 8948394743058448) (lf 11422415381) (lf 11422415381)) (node (lf 25950510737) (lf 8949634914874408) (lf 25950510737) (lf 25950510737)) (node (lf 54894225) (lf 17623361310732) (lf 54894225) (lf 54894225)) (lf 217369))) (node (node (node (lf 83603) (lf 220075) (lf 83603) (lf 83603)) (node (lf 5263726381305709572) (lf 8948808133663768) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 25817606312) (lf 8949361647578164) (lf 25817606312) (lf 25817606312)) (node (lf 30722597) (lf 6696735035905060) (lf 30722597) (lf 30722597))) (node (node (lf 7084555) (lf 23371471900) (lf 7084555) (lf 7084555)) (node (lf 23533541003) (lf 23375928348) (lf 23533541003) (lf 23533541003)) (node (lf 25684700831) (lf 17611012184072) (lf 25684700831) (lf 25684700831)) (node (lf 29152847) (lf 17624978745382) (lf 29152847) (lf 29152847))) (node (node (lf 4464137) (lf 26894702664) (lf 4464137) (lf 4464137)) (node (lf 14914706959) (lf 8949221255833630) (lf 14914706959) (lf 14914706959)) (node (lf 31327621829) (lf 8383657542163468) (lf 31327621829) (lf 31327621829)) (node (lf 50496327768) (lf 8601228507404338) (lf 50496327768) (lf 50496327768))) (node (node (lf 40185491) (lf 6415944567515152) (lf 40185491) (lf 40185491)) (node (lf 5516420955041973266) (lf 11980296444972) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 36375) (lf 6203875992292366) (lf 36375) (lf 36375)) (lf 197931))) (node (node (node (lf 43324037) (lf 213369) (lf 43324037) (lf 43324037)) (node (lf 5299825134215644166) (lf 13214560583704) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 25550480554) (lf 6768205708162102) (lf 25550480554) (lf 25550480554)) (node (lf 29150759) (lf 17616119817252) (lf 29150759) (lf 29150759))) (node (node (lf 4830535840239196682) (lf 51157020) (lf 4830535840239196682) (lf 4830535840239196682)) (node (lf 11818533) (lf 17479207775260) (lf 11818533) (lf 11818533)) (node (lf 17071665) (lf 5992768952880136) (lf 17071665) (lf 17071665)) (node (lf 17486886575278) (lf 8317828309491754) (lf 17486886575278) (lf 17486886575278))) (node (node (lf 4902734445166467080) (lf 6414020422152208) (lf 4902734445166467080) (lf 4902734445166467080)) (node (lf 25681548943) (lf 17475986561054) (lf 25681548943) (lf 25681548943)) (node (lf 10354461197) (lf 8314800625960972) (lf 10354461197) (lf 10354461197)) (node (lf 34560925375) (lf 8599306777960516) (lf 34560925375) (lf 34560925375))) (node (node (lf 56963733) (lf 8950044010512400) (lf 56963733) (lf 56963733)) (node (lf 30698035) (lf 7050091661656108) (lf 30698035) (lf 30698035)) (node (lf 45593) (lf 8316999917668366) (lf 45593) (lf 45593)) (lf 210231))) (node (node (node (lf 39654023) (lf 215423) (lf 39654023) (lf 39654023)) (node (lf 14105727527) (lf 21226339356) (lf 14105727527) (lf 14105727527)) (node (lf 8740697655) (lf 24986556474) (lf 8740697655) (lf 8740697655)) (node (lf 53801) (lf 8600951750447140) (lf 53801) (lf 53801))) (node (node (lf 10611334667) (lf 13770111881256) (lf 10611334667) (lf 10611334667)) (node (lf 23801976461) (lf 27669338140) (lf 23801976461) (lf 23801976461)) (node (lf 5840188786643076100) (lf 8315624722817032) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 25303290257456) (lf 7331429738380336) (lf 25303290257456) (lf 25303290257456))) (node (node (lf 14317311563912) (lf 19349387280) (lf 14317311563912) (lf 14317311563912)) (node (lf 12869161) (lf 11979759574056) (lf 12869161) (lf 12869161)) (node (lf 31998451398) (lf 8385994004389900) (lf 31998451398) (lf 31998451398)) (node (lf 208131) (lf 17623916009552) (lf 208131) (lf 208131))) (node (node (lf 16530959) (lf 5921852599843864) (lf 16530959) (lf 16530959)) (node (lf 32930876053) (lf 6767792317556782) (lf 32930876053) (lf 32930876053)) (node (lf 52837) (lf 17614236567572) (lf 52837) (lf 52837)) (lf 206149)))) (node (node (node (node (lf 34323) (lf 212309) (lf 34323) (lf 34323)) (node (lf 22051) (lf 6415395885439000) (lf 22051) (lf 22051)) (node (lf 8668436843023510) (lf 8950048037044270) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 124611) (lf 17624168717332) (lf 124611) (lf 124611))) (node (node (lf 27017941637) (lf 13214558224408) (lf 27017941637) (lf 27017941637)) (node (lf 46486153) (lf 13766999693340) (lf 46486153) (lf 46486153)) (node (lf 5733016363415923758) (lf 15970863195728) (lf 5733016363415923758) (lf 5733016363415923758)) (node (lf 55909) (lf 8317003138893862) (lf 55909) (lf 55909))) (node (node (lf 27829026447) (lf 13426116558906) (lf 27829026447) (lf 27829026447)) (node (lf 6589009423) (lf 7259821627168798) (lf 6589009423) (lf 6589009423)) (node (lf 14114132489) (lf 8600947992350728) (lf 14114132489) (lf 14114132489)) (node (lf 65143) (lf 8390122004863024) (lf 65143) (lf 65143))) (node (node (lf 24333593235) (lf 6556132301101072) (lf 24333593235) (lf 24333593235)) (node (lf 25950507665) (lf 13216710164520) (lf 25950507665) (lf 25950507665)) (node (lf 58963) (lf 17624971929612) (lf 58963) (lf 58963)) (lf 198949))) (node (node (node (lf 3412485) (lf 204131) (lf 3412485) (lf 3412485)) (node (lf 30780246661) (lf 12389928953880) (lf 30780246661) (lf 30780246661)) (node (lf 25817075864) (lf 7050092735397940) (lf 25817075864) (lf 25817075864)) (node (lf 61196997) (lf 8385584908751908) (lf 61196997) (lf 61196997))) (node (node (lf 44898955) (lf 24176781340) (lf 44898955) (lf 44898955)) (node (lf 25144678027) (lf 13218315528220) (lf 25144678027) (lf 25144678027)) (node (lf 34275686047) (lf 7328538151626760) (lf 34275686047) (lf 34275686047)) (node (lf 33349199) (lf 8315629286219818) (lf 33349199) (lf 33349199))) (node (node (lf 21242383) (lf 27700010060) (lf 21242383) (lf 21242383)) (node (lf 25682075307) (lf 8949358694788126) (lf 25682075307) (lf 25682075307)) (node (lf 31325522569) (lf 6906326220285964) (lf 31325522569) (lf 31325522569)) (node (lf 63035) (lf 8177093504442430) (lf 63035) (lf 63035))) (node (node (lf 41758355) (lf 8949219376785424) (lf 41758355) (lf 41758355)) (node (lf 32664021683) (lf 12392611211308) (lf 32664021683) (lf 32664021683)) (node (lf 126681) (lf 8174475721856014) (lf 126681) (lf 126681)) (lf 207147))) (node (node (node (lf 51714693) (lf 219513) (lf 51714693) (lf 51714693)) (node (lf 24606232199) (lf 13764318498840) (lf 24606232199) (lf 24606232199)) (node (lf 30261) (lf 7261199237939254) (lf 30261) (lf 30261)) (node (lf 61198023) (lf 17617730436132) (lf 61198023) (lf 61198023))) (node (node (lf 23257750149) (lf 42772508) (lf 23257750149) (lf 23257750149)) (node (lf 14641550861) (lf 14181197181980) (lf 14641550861) (lf 14641550861)) (node (lf 34544647857) (lf 7329775102217224) (lf 34544647857) (lf 34544647857)) (node (lf 29153841) (lf 8389846321647658) (lf 29153841) (lf 29153841))) (node (node (lf 23794622089) (lf 8947295231422480) (lf 23794622089) (lf 23794622089)) (node (lf 32128196263) (lf 6415398032922664) (lf 32128196263) (lf 32128196263)) (node (lf 11686719445829644) (lf 7329775639088140) (lf 11686719445829644) (lf 11686719445829644)) (node (lf 34290130110) (lf 8600956045414468) (lf 34290130110) (lf 34290130110))) (node (node (lf 15481371) (lf 11565283686424) (lf 15481371) (lf 15481371)) (node (lf 13912597) (lf 8950047768608812) (lf 13912597) (lf 13912597)) (node (lf 63071) (lf 8319473818849294) (lf 63071) (lf 63071)) (lf 220471))) (node (node (node (lf 43851399) (lf 19336542224) (lf 43851399) (lf 43851399)) (node (lf 14103628297) (lf 11842310131740) (lf 14103628297) (lf 14103628297)) (node (lf 8740695599) (lf 7261750335934528) (lf 8740695599) (lf 8740695599)) (node (lf 31332864681) (lf 17623904475172) (lf 31332864681) (lf 31332864681))) (node (node (lf 4865508142411944966) (lf 23105406508) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 31855040141) (lf 17482429013020) (lf 31855040141) (lf 31855040141)) (node (lf 30654171842) (lf 7330599735944200) (lf 30654171842) (lf 30654171842)) (node (lf 64874163) (lf 8598067143015472) (lf 64874163) (lf 64874163))) (node (node (lf 47000211) (lf 6344063994313744) (lf 47000211) (lf 47000211)) (node (lf 12868137) (lf 7049266491058216) (lf 12868137) (lf 12868137)) (node (lf 31998184590) (lf 8316587332369420) (lf 31998184590) (lf 31998184590)) (node (lf 206089) (lf 8601235755161704) (lf 206089) (lf 206089))) (node (node (lf 49888918) (lf 6414433812757528) (lf 49888918) (lf 49888918)) (node (lf 10911423350197270) (lf 6767929756511278) (lf 10911423350197270) (lf 10911423350197270)) (node (lf 58987) (lf 8174888844025876) (lf 58987) (lf 58987)) (lf 211273)))) (node (node (node (node (lf 75397) (lf 213335) (lf 75397) (lf 75397)) (node (lf 87715) (lf 11840171038744) (lf 87715) (lf 87715)) (node (lf 50687657) (lf 23375943726) (lf 50687657) (lf 50687657)) (node (lf 28627557) (lf 6696460157996068) (lf 28627557) (lf 28627557))) (node (node (lf 27022140041) (lf 26212345880) (lf 27022140041) (lf 27022140041)) (node (lf 8174891678910600) (lf 17477865592860) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 34276212411) (lf 34421659731) (lf 34276212411) (lf 34276212411)) (node (lf 28613165) (lf 8599302751428646) (lf 28613165) (lf 28613165))) (node (node (lf 7259959083474570) (lf 13770118172736) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 8468059687) (lf 6415534129699870) (lf 8468059687) (lf 8468059687)) (node (lf 5912387943877872648) (lf 17623897135112) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 66973415) (lf 17624176057392) (lf 66973415) (lf 66973415))) (node (node (lf 24199113362) (lf 7259819748120592) (lf 24199113362) (lf 24199113362)) (node (lf 13217941770384) (lf 22570637352) (lf 13217941770384) (lf 13217941770384)) (node (lf 11968745254193172) (lf 5992632319232014) (lf 11968745254193172) (lf 11968745254193172)) (lf 207141))) (node (node (node (lf 5511685) (lf 211313) (lf 5511685) (lf 5511685)) (node (lf 8034429471640226) (lf 12527367908376) (lf 8034429471640226) (lf 8034429471640226)) (node (lf 15492651) (lf 8950048842350644) (lf 15492651) (lf 15492651)) (node (lf 62245541) (lf 7330466055086116) (lf 62245541) (lf 62245541))) (node (node (lf 6047406603) (lf 26221245468) (lf 6047406603) (lf 6047406603)) (node (lf 8245123388097674) (lf 24181237788) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 34275679903) (lf 6274106492733448) (lf 34275679903) (lf 34275679903)) (node (lf 34288293583) (lf 8175029235770410) (lf 34288293583) (lf 34288293583))) (node (node (lf 10876099081) (lf 27700013134) (lf 10876099081) (lf 10876099081)) (node (lf 23802498703) (lf 7050089782607902) (lf 23802498703) (lf 23802498703)) (node (lf 7614145052117128) (lf 17612086978572) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 60013) (lf 8600955240108094) (lf 60013) (lf 60013))) (node (node (lf 48049799) (lf 8949356815739920) (lf 48049799) (lf 48049799)) (node (lf 6556824359486610) (lf 6767929488075820) (lf 6556824359486610) (lf 6556824359486610)) (node (lf 126615) (lf 6697144399978510) (lf 126615) (lf 126615)) (lf 198961))) (node (node (node (lf 6907426824589445) (lf 211325) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 8104385361822854) (lf 11566088993820) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 33325) (lf 17479207786550) (lf 33325) (lf 33325)) (node (lf 62770855) (lf 8387371615160356) (lf 62770855) (lf 62770855))) (node (node (lf 23123270282) (lf 13425303909406) (lf 23123270282) (lf 23123270282)) (node (lf 12868109) (lf 25789759516) (lf 12868109) (lf 12868109)) (node (lf 36419) (lf 17614501858312) (lf 36419) (lf 36419)) (node (lf 28627537) (lf 17623906048042) (lf 28627537) (lf 28627537))) (node (node (lf 28089588361) (lf 11976528377872) (lf 28089588361) (lf 28089588361)) (node (lf 8386960926004390) (lf 11842318522408) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 106063) (lf 6696731814679564) (lf 106063) (lf 106063)) (node (lf 199555) (lf 17623912863812) (lf 199555) (lf 199555))) (node (node (lf 7616013) (lf 12527360030744) (lf 7616013) (lf 7616013)) (node (lf 47539877) (lf 8950597524426796) (lf 47539877) (lf 47539877)) (node (lf 63003) (lf 8601223675566094) (lf 63003) (lf 63003)) (lf 197951))) (node (node (node (lf 70153) (lf 11566787350544) (lf 70153) (lf 70153)) (node (lf 44388005) (lf 12804386476060) (lf 44388005) (lf 44388005)) (node (lf 17062723119) (lf 25791862848) (lf 17062723119) (lf 17062723119)) (node (lf 16042568028328) (lf 6697147621204006) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 23526186635) (lf 13217511014446) (lf 23526186635) (lf 23526186635)) (node (lf 31855037069) (lf 6344753068134430) (lf 31855037069) (lf 31855037069)) (node (lf 30653383812) (lf 6909211901459464) (lf 30653383812) (lf 30653383812)) (node (lf 60005) (lf 8387373225773104) (lf 60005) (lf 60005))) (node (node (lf 11415071251) (lf 8947707548285968) (lf 11415071251) (lf 11415071251)) (node (lf 17064489) (lf 6767928951204904) (lf 17064489) (lf 17064489)) (node (lf 10892384785) (lf 8316999649232908) (lf 10892384785) (lf 10892384785)) (node (lf 206093) (lf 17624996046952) (lf 206093) (lf 206093))) (node (node (lf 8141337) (lf 8947708622027800) (lf 8141337) (lf 8141337)) (node (lf 10915272581729302) (lf 12530320698414) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 118501) (lf 17615847186452) (lf 118501) (lf 118501)) (lf 218441))))) (node (node (node (node (node (lf 9733) (lf 218445) (lf 9733) (lf 9733)) (node (lf 17055249) (lf 6555858496933912) (lf 17055249) (lf 17055249)) (node (lf 50163367) (lf 7260785847333934) (lf 50163367) (lf 50163367)) (node (lf 120551) (lf 8599300335509524) (lf 120551) (lf 120551))) (node (node (lf 20573393543) (lf 26210244624) (lf 20573393543) (lf 20573393543)) (node (lf 61166247) (lf 22570618908) (lf 61166247) (lf 61166247)) (node (lf 17062196783) (lf 26865604680) (lf 17062196783) (lf 17062196783)) (node (lf 28628523) (lf 8597103728156710) (lf 28628523) (lf 28628523))) (node (node (lf 23529857679) (lf 26219681844) (lf 23529857679) (lf 23529857679)) (node (lf 16241464264844) (lf 11566100533278) (lf 16241464264844) (lf 16241464264844)) (node (lf 60658375) (lf 8177086256685064) (lf 60658375) (lf 60658375)) (node (lf 64349412) (lf 8388197859500080) (lf 64349412) (lf 64349412))) (node (node (lf 11415071237) (lf 6555857423192080) (lf 11415071237) (lf 11415071237)) (node (lf 25950510765) (lf 12804391203880) (lf 25950510765) (lf 25950510765)) (node (lf 21271057) (lf 8319473550413836) (lf 21271057) (lf 21271057)) (lf 198933))) (node (node (node (lf 99975) (lf 212315) (lf 99975) (lf 99975)) (node (lf 5263726381306497570) (lf 6556270813797400) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 47534745) (lf 6767930561817652) (lf 47534745) (lf 47534745)) (node (lf 28625477) (lf 8385310030842916) (lf 28625477) (lf 28625477))) (node (node (lf 7048439728771716) (lf 22591328284) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 5372024290913567754) (lf 13767268129820) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 34276212399) (lf 8172413332232200) (lf 34276212399) (lf 34276212399)) (node (lf 31871060140) (lf 8601226896791590) (lf 31871060140) (lf 31871060140))) (node (node (lf 4464141) (lf 25812576320) (lf 4464141) (lf 4464141)) (node (lf 14910510607) (lf 6767790170073118) (lf 14910510607) (lf 14910510607)) (node (lf 31327621831) (lf 7328126371634188) (lf 31327621831) (lf 31327621831)) (node (lf 50496858200) (lf 8319478650687538) (lf 50496858200) (lf 50496858200))) (node (node (lf 8139287) (lf 6767375974161424) (lf 8139287) (lf 8139287)) (node (lf 15450532403) (lf 6767379732257836) (lf 15450532403) (lf 15450532403)) (node (lf 42567) (lf 8314800894396430) (lf 42567) (lf 42567)) (lf 204071))) (node (node (node (lf 18106885) (lf 219505) (lf 18106885) (lf 18106885)) (node (lf 7394316839) (lf 12802245817368) (lf 7394316839) (lf 7394316839)) (node (lf 49903282) (lf 14180393458740) (lf 49903282) (lf 49903282)) (node (lf 118375) (lf 17615851380772) (lf 118375) (lf 118375))) (node (node (lf 10346570253) (lf 26862454300) (lf 10346570253) (lf 10346570253)) (node (lf 12868139) (lf 24447577116) (lf 12868139) (lf 12868139)) (node (lf 98881) (lf 8385168833792008) (lf 98881) (lf 98881)) (node (lf 17486886587598) (lf 17617732009002) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 21242377) (lf 6062176698642448) (lf 21242377) (lf 21242377)) (node (lf 25681548967) (lf 13765123805214) (lf 25681548967) (lf 25681548967)) (node (lf 20748875) (lf 6696319497816076) (lf 20748875) (lf 20748875)) (node (lf 13449173914926142) (lf 17624985036862) (lf 13449173914926142) (lf 13449173914926142))) (node (node (lf 40185493) (lf 8949631693648912) (lf 40185493) (lf 40185493)) (node (lf 92725) (lf 12804928074796) (lf 92725) (lf 92725)) (node (lf 23374361) (lf 8385994272825358) (lf 23374361) (lf 23374361)) (lf 199987))) (node (node (node (lf 18619911) (lf 210303) (lf 18619911) (lf 18619911)) (node (lf 5513169417) (lf 12803044293660) (lf 5513169417) (lf 5513169417)) (node (lf 23069) (lf 7261199774810170) (lf 23069) (lf 23069)) (node (lf 27577897) (lf 17620146364452) (lf 27577897) (lf 27577897))) (node (node (lf 10611335695) (lf 26213918750) (lf 10611335695) (lf 10611335695)) (node (lf 14641547789) (lf 14183076237340) (lf 14641547789) (lf 14641547789)) (node (lf 13576213061) (lf 6908249828777992) (lf 13576213061) (lf 13576213061)) (node (lf 25303559753776) (lf 8175030041076784) (lf 25303559753776) (lf 25303559753776))) (node (node (lf 7330463521249416) (lf 13763241588752) (lf 7330463521249416) (lf 7330463521249416)) (node (lf 90673) (lf 6767379195386920) (lf 90673) (lf 90673)) (node (lf 6020685853485730830) (lf 7330462833860620) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 204035) (lf 17623379136592) (lf 204035) (lf 204035))) (node (node (lf 81439) (lf 14176633763864) (lf 81439) (lf 81439)) (node (lf 47532693) (lf 17477865613356) (lf 47532693) (lf 47532693)) (node (lf 131793) (lf 8174064210298900) (lf 131793) (lf 131793)) (lf 198981)))) (node (node (node (node (lf 34311) (lf 216399) (lf 34311) (lf 34311)) (node (lf 17052177) (lf 8948395816800280) (lf 17052177) (lf 17052177)) (node (lf 64843431) (lf 13217513373742) (lf 64843431) (lf 64843431)) (node (lf 124651) (lf 8390118246766612) (lf 124651) (lf 124651))) (node (node (lf 27022135943) (lf 13425302336536) (lf 27022135943) (lf 27022135943)) (node (lf 44386953) (lf 12530044393500) (lf 44386953) (lf 44386953)) (node (lf 17062194719) (lf 34124376140) (lf 17062194719) (lf 17062194719)) (node (lf 62772907) (lf 8175853332626470) (lf 62772907) (lf 62772907))) (node (node (lf 27824823947) (lf 26220210230) (lf 27824823947) (lf 27824823947)) (node (lf 6589011471) (lf 6767240414255134) (lf 6589011471) (lf 6589011471)) (node (lf 14114132549) (lf 17620139024392) (lf 14114132549) (lf 14114132549)) (node (lf 32946899124) (lf 8389847126954032) (lf 32946899124) (lf 32946899124))) (node (node (lf 4973805503337735172) (lf 6133919832889360) (lf 4973805503337735172) (lf 4973805503337735172)) (node (lf 25950509737) (lf 7050091124785192) (lf 25950509737) (lf 25950509737)) (node (lf 54891153) (lf 8390117173024780) (lf 54891153) (lf 54891153)) (lf 210207))) (node (node (node (lf 99987) (lf 197987) (lf 99987) (lf 99987)) (node (lf 24338846373) (lf 6415945641256984) (lf 24338846373) (lf 24338846373)) (node (lf 25817606296) (lf 6768205439726644) (lf 25817606296) (lf 25817606296)) (node (lf 26511909) (lf 7330053738222628) (lf 26511909) (lf 26511909))) (node (node (lf 11278859) (lf 26218093596) (lf 11278859) (lf 11278859)) (node (lf 31587130027) (lf 17478134029340) (lf 31587130027) (lf 31587130027)) (node (lf 34275686071) (lf 6202225919532040) (lf 34275686071) (lf 34275686071)) (node (lf 29152815) (lf 6697148158074922) (lf 29152815) (lf 29152815))) (node (node (lf 6581132809) (lf 14183106911304) (lf 6581132809) (lf 6581132809)) (node (lf 5444222897855681550) (lf 6556821374921758) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 28104297097) (lf 5780426305054732) (lf 28104297097) (lf 28104297097)) (node (lf 65147) (lf 17623908145202) (lf 65147) (lf 65147))) (node (node (lf 41759383) (lf 6556682056919056) (lf 41759383) (lf 41759383)) (node (lf 25146780339) (lf 8948810818018348) (lf 25146780339) (lf 25146780339)) (node (lf 60951) (lf 7329775907523598) (lf 60951) (lf 60951)) (lf 199979))) (node (node (node (lf 51712645) (lf 214393) (lf 51712645) (lf 51712645)) (node (lf 5299825683971458054) (lf 7261195211407384) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 17069621) (lf 8949636793922614) (lf 17069621) (lf 17069621)) (node (lf 27037223) (lf 7331428127767588) (lf 27037223) (lf 27037223))) (node (node (lf 4830535840238408708) (lf 27669333532) (lf 4830535840238408708) (lf 4830535840238408708)) (node (lf 14641550885) (lf 13219120837660) (lf 14641550885) (lf 14641550885)) (node (lf 33329) (lf 6203875186985992) (lf 33329) (lf 33329)) (node (lf 17486885526702) (lf 8388197054193706) (lf 17486885526702) (lf 17486885526702))) (node (node (lf 19499129481) (lf 6554757911556112) (lf 19499129481) (lf 19499129481)) (node (lf 32128196267) (lf 14177440668702) (lf 32128196267) (lf 32128196267)) (node (lf 10891856397) (lf 8385169370662924) (lf 10891856397) (lf 10891856397)) (node (lf 34426711278) (lf 17620154753092) (lf 34426711278) (lf 34426711278))) (node (node (lf 56963721) (lf 14175561620496) (lf 56963721) (lf 56963721)) (node (lf 7126927893) (lf 13217244938284) (lf 7126927893) (lf 7126927893)) (node (lf 111305) (lf 8177087061991438) (lf 111305) (lf 111305)) (lf 213303))) (node (node (node (lf 43848327) (lf 217471) (lf 43848327) (lf 43848327)) (node (lf 14103629321) (lf 14177439071260) (lf 14103629321) (lf 14103629321)) (node (lf 8740697647) (lf 14181198765114) (lf 8740697647) (lf 8740697647)) (node (lf 27562537) (lf 17623367602212) (lf 27562537) (lf 27562537))) (node (node (lf 6316367367) (lf 13426112888876) (lf 6316367367) (lf 6316367367)) (node (lf 31856089771) (lf 22059036) (lf 31856089771) (lf 31856089771)) (node (lf 5840189336398889988) (lf 8385993467518984) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 124531) (lf 8175854674803760) (lf 124531) (lf 124531))) (node (node (lf 75283) (lf 17474107488272) (lf 75283) (lf 75283)) (node (lf 8737021457) (lf 8948810281147432) (lf 8737021457) (lf 8737021457)) (node (lf 27971652750) (lf 8597100238495756) (lf 27971652750) (lf 27971652750)) (node (lf 209815) (lf 8601369972890704) (lf 209815) (lf 209815))) (node (node (lf 5155429569463331854) (lf 6062590089247768) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 16791892478100) (lf 12392881743918) (lf 16791892478100) (lf 16791892478100)) (node (lf 54885) (lf 6203876797598740) (lf 54885) (lf 54885)) (lf 209221)))) (node (node (node (node (lf 4650039322884967428) (lf 217429) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 26147) (lf 6556133374842904) (lf 26147) (lf 26147)) (node (lf 50687669) (lf 13767269191726) (lf 50687669) (lf 50687669)) (node (lf 124579) (lf 17624974026772) (lf 124579) (lf 124579))) (node (node (lf 27022135941) (lf 13426107645976) (lf 27022135941) (lf 27022135941)) (node (lf 61170345) (lf 23105394716) (lf 61170345) (lf 61170345)) (node (lf 25954186935) (lf 15970863201872) (lf 25954186935) (lf 25954186935)) (node (lf 55885) (lf 8177090283216934) (lf 55885) (lf 55885))) (node (node (lf 6132957785691270) (lf 14182433463354) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 14911036967) (lf 11840978442270) (lf 14911036967) (lf 14911036967)) (node (lf 5912387943877872708) (lf 17623360262152) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 60983) (lf 8601228238968880) (lf 60983) (lf 60983))) (node (node (lf 24333593221) (lf 6767238535206928) (lf 24333593221) (lf 24333593221)) (node (lf 6767586187497616) (lf 8950047231737896) (lf 6767586187497616) (lf 6767586187497616)) (node (lf 42515) (lf 6202639041701902) (lf 42515) (lf 42515)) (lf 199973))) (node (node (node (lf 5509637) (lf 207203) (lf 5509637) (lf 5509637)) (node (lf 24338844293) (lf 8949220450527256) (lf 24338844293) (lf 24338844293)) (node (lf 95803) (lf 13218318680116) (lf 95803) (lf 95803)) (node (lf 61196965) (lf 17615046071332) (lf 61196965) (lf 61196965))) (node (node (lf 44899979) (lf 24470383644) (lf 44899979) (lf 44899979)) (node (lf 31590276779) (lf 13768073439260) (lf 31590276779) (lf 31590276779)) (node (lf 25683648159) (lf 5851894024521736) (lf 25683648159) (lf 25683648159)) (node (lf 33349167) (lf 8385998030921770) (lf 33349167) (lf 33349167))) (node (node (lf 10884489743) (lf 42772556) (lf 10884489743) (lf 10884489743)) (node (lf 23802500751) (lf 6768202486936606) (lf 23802500751) (lf 23802500751)) (node (lf 31329723081) (lf 8172963624921100) (lf 31329723081) (lf 31329723081)) (node (lf 33355323) (lf 8317830993846334) (lf 33355323) (lf 33355323))) (node (node (lf 48049811) (lf 6556819495873552) (lf 48049811) (lf 48049811)) (node (lf 25146779283) (lf 12392613308460) (lf 25146779283) (lf 25146779283)) (node (lf 111255) (lf 8315213211259918) (lf 111255) (lf 111255)) (lf 208171))) (node (node (node (lf 43330181) (lf 221561) (lf 43330181) (lf 43330181)) (node (lf 31052357287) (lf 20423153688) (lf 31052357287) (lf 31052357287)) (node (lf 30253) (lf 13218589212726) (lf 30253) (lf 30253)) (node (lf 61197991) (lf 7331840444631076) (lf 61197991) (lf 61197991))) (node (node (lf 11839114384516) (lf 22054428) (lf 11839114384516) (lf 11839114384516)) (node (lf 12868133) (lf 24986547228) (lf 12868133) (lf 12868133)) (node (lf 67470001) (lf 8174200038640648) (lf 67470001) (lf 67470001)) (node (lf 29151825) (lf 8600952555753514) (lf 29151825) (lf 29151825))) (node (node (lf 28089589385) (lf 10877012555792) (lf 28089589385) (lf 28089589385)) (node (lf 32123997839) (lf 6556135522326568) (lf 32123997839) (lf 32123997839)) (node (lf 11688643994620940) (lf 8174200575511564) (lf 11688643994620940) (lf 11688643994620940)) (node (lf 67501761) (lf 17623375990852) (lf 67501761) (lf 67501761))) (node (node (lf 15482395) (lf 11840162641944) (lf 15482395) (lf 15482395)) (node (lf 30698021) (lf 13767000756268) (lf 30698021) (lf 30698021)) (node (lf 42571) (lf 8600948797657102) (lf 42571) (lf 42571)) (lf 198973))) (node (node (node (lf 43855495) (lf 19344930832) (lf 43855495) (lf 43855495)) (node (lf 14105727497) (lf 11979749609500) (lf 14105727497) (lf 14105727497)) (node (lf 8740695583) (lf 13769687208000) (lf 8740695583) (lf 8740695583)) (node (lf 31333140680) (lf 17624978221092) (lf 31333140680) (lf 31333140680))) (node (node (lf 4866635141830415366) (lf 26217584684) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 23801973389) (lf 34124376092) (lf 23801973389) (lf 23801973389)) (node (lf 26895287428) (lf 8175024672367624) (lf 26895287428) (lf 26895287428)) (node (lf 33081648818) (lf 7331842055243824) (lf 33081648818) (lf 33081648818))) (node (node (lf 47001235) (lf 6555170228419600) (lf 47001235) (lf 47001235)) (node (lf 17064493) (lf 12392076437544) (lf 17064493) (lf 17064493)) (node (lf 107089) (lf 17617724144652) (lf 107089) (lf 107089)) (node (lf 198925) (lf 17623922301032) (lf 198925) (lf 198925))) (node (node (lf 49888910) (lf 6555171302161432) (lf 49888910) (lf 49888910)) (node (lf 10915272581735462) (lf 7049404735319086) (lf 10915272581735462) (lf 10915272581735462)) (node (lf 54851) (lf 8315626333429780) (lf 54851) (lf 54851)) (lf 213321)))) (node (node (node (node (lf 83589) (lf 214359) (lf 83589) (lf 83589)) (node (lf 91811) (lf 7259820821862424) (lf 91811) (lf 91811)) (node (lf 50687641) (lf 17478134044718) (lf 50687641) (lf 50687641)) (node (lf 30724709) (lf 6907566392101924) (lf 30724709) (lf 30724709))) (node (node (lf 27022144137) (lf 17475181233688) (lf 27022144137) (lf 27022144137)) (node (lf 87595) (lf 12392873352220) (lf 87595) (lf 87595)) (node (lf 25954184879) (lf 5005819820644360) (lf 25954184879) (lf 25954184879)) (node (lf 62248164) (lf 8319477040074790) (lf 62248164) (lf 62248164))) (node (node (lf 7259959083474566) (lf 25812572224) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 6319525391) (lf 6556271619103774) (lf 6319525391) (lf 6319525391)) (node (lf 5912387943877871624) (lf 17624970881032) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 66973367) (lf 17624981366832) (lf 66973367) (lf 66973367))) (node (node (lf 12389946041476) (lf 11839099394064) (lf 12389946041476) (lf 12389946041476)) (node (lf 13217941246096) (lf 17477328742440) (lf 13217941246096) (lf 13217941246096)) (node (lf 11970669802988564) (lf 6696319766251534) (lf 11970669802988564) (lf 11970669802988564)) (lf 208165))) (node (node (node (lf 9705989) (lf 213361) (lf 9705989) (lf 9705989)) (node (lf 8033879178167428) (lf 8949357889481752) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 32273971) (lf 13768076595252) (lf 32273971) (lf 32273971)) (node (lf 64342725) (lf 8174890991509540) (lf 64342725) (lf 64342725))) (node (node (lf 10342373899) (lf 25786598940) (lf 10342373899) (lf 10342373899)) (node (lf 8245948021818506) (lf 17478939338780) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 6768549873409182) (lf 6696318960945160) (lf 6768549873409182) (lf 6768549873409182)) (node (lf 34288293551) (lf 8315766725174314) (lf 34288293551) (lf 34288293551))) (node (node (lf 12853773) (lf 17482447125582) (lf 12853773) (lf 12853773)) (node (lf 32124526247) (lf 13215365890078) (lf 32124526247) (lf 32124526247)) (node (lf 8177095005538440) (lf 5851894561392652) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 51034777708) (lf 17623374417982) (lf 51034777708) (lf 51034777708))) (node (node (lf 6414433838244998) (lf 6768200607888400) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 8527424343074466) (lf 7049404466883628) (lf 8527424343074466) (lf 8527424343074466)) (node (lf 33074285718) (lf 6908250634084366) (lf 33074285718) (lf 33074285718)) (lf 201009))) (node (node (node (lf 69127) (lf 212349) (lf 69127) (lf 69127)) (node (lf 8104935117636742) (lf 11840967949340) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 33309) (lf 14180661894198) (lf 33309) (lf 33309)) (node (lf 64868007) (lf 8177090014781476) (lf 64868007) (lf 64868007))) (node (node (lf 23122482308) (lf 13426109218846) (lf 23122482308) (lf 23122482308)) (node (lf 28598829) (lf 14182002491420) (lf 28598829) (lf 28598829)) (node (lf 101059) (lf 7330049980126216) (lf 101059) (lf 101059)) (node (lf 28627505) (lf 8601364872617002) (lf 28627505) (lf 28627505))) (node (node (lf 28097979021) (lf 12388846811152) (lf 28097979021) (lf 28097979021)) (node (lf 8385998717799566) (lf 11842320619560) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 14919441935) (lf 8174475453420556) (lf 14919441935) (lf 14919441935)) (node (lf 199939) (lf 17624181300292) (lf 199939) (lf 199939))) (node (node (lf 7612941) (lf 12802238986264) (lf 7612941) (lf 7612941)) (node (lf 47539861) (lf 14179318143020) (lf 47539861) (lf 47539861)) (node (lf 12182189156897818) (lf 17623898707982) (lf 12182189156897818) (lf 12182189156897818)) (lf 201023))) (node (node (node (lf 9804456457) (lf 13422884311056) (lf 9804456457) (lf 9804456457)) (node (lf 46486183) (lf 13216704909340) (lf 46486183) (lf 46486183)) (node (lf 17062723103) (lf 17480549963840) (lf 17062723103) (lf 17062723103)) (node (lf 31333126312) (lf 7330466323521574) (lf 31333126312) (lf 31333126312))) (node (node (lf 27821153931) (lf 13426113413166) (lf 27821153931) (lf 27821153931)) (node (lf 12117892221068) (lf 6415121812836382) (lf 12117892221068) (lf 12117892221068)) (node (lf 101959) (lf 7331424369671176) (lf 101959) (lf 101959)) (node (lf 59989) (lf 8598479459878960) (lf 59989) (lf 59989))) (node (node (lf 11416119827) (lf 6063276210278416) (lf 11416119827) (lf 11416119827)) (node (lf 12866065) (lf 12529515392040) (lf 12866065) (lf 12866065)) (node (lf 21274185) (lf 8177086793555980) (lf 21274185) (lf 21274185)) (node (lf 197903) (lf 8601373730987116) (lf 197903) (lf 197903))) (node (node (lf 8141329) (lf 6063277284020248) (lf 8141329) (lf 8141329)) (node (lf 50163379) (lf 8949360842271790) (lf 50163379) (lf 50163379)) (node (lf 120549) (lf 8597238751192084) (lf 120549) (lf 120549)) (lf 211277))))) (node (node (node (node (node (lf 34309) (lf 210255) (lf 34309) (lf 34309)) (node (lf 7614993) (lf 6766964731039768) (lf 7614993) (lf 7614993)) (node (lf 50163351) (lf 12805198607406) (lf 50163351) (lf 50163351)) (node (lf 124647) (lf 8389843368857620) (lf 124647) (lf 124647))) (node (node (lf 22720877191) (lf 26210248720) (lf 22720877191) (lf 22720877191)) (node (lf 46486181) (lf 17477328719900) (lf 46486181) (lf 46486181)) (node (lf 17062196767) (lf 14183077813320) (lf 17062196767) (lf 17062196767)) (node (lf 29152811) (lf 17615851905062) (lf 29152811) (lf 29152811))) (node (node (lf 27824824975) (lf 14182431890484) (lf 27824824975) (lf 27824824975)) (node (lf 89647) (lf 8948396622106654) (lf 89647) (lf 89647)) (node (lf 52792967) (lf 8317823746088968) (lf 52792967) (lf 52792967)) (node (lf 32946899124) (lf 8599304093605936) (lf 32946899124) (lf 32946899124))) (node (node (lf 11422413333) (lf 6766963657297936) (lf 11422413333) (lf 11422413333)) (node (lf 23802501777) (lf 7260785042027560) (lf 23802501777) (lf 23802501777)) (node (lf 54894281) (lf 8389842295115788) (lf 54894281) (lf 54894281)) (lf 199957))) (node (node (node (lf 75403) (lf 217435) (lf 75403) (lf 75403)) (node (lf 5263725831013024772) (lf 6767377047903256) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 50680473) (lf 12531123907636) (lf 50680473) (lf 50680473)) (node (lf 28625445) (lf 17614509198372) (lf 28625445) (lf 28625445))) (node (node (lf 71179) (lf 26216517660) (lf 71179) (lf 71179)) (node (lf 5372024291182003210) (lf 23373831196) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 34276212383) (lf 8313150821636104) (lf 34276212383) (lf 34276212383)) (node (lf 62245036) (lf 17623904999462) (lf 62245036) (lf 62245036))) (node (node (lf 6581132813) (lf 26222831680) (lf 6581132813) (lf 6581132813)) (node (lf 8468057615) (lf 12390732163102) (lf 8468057615) (lf 8468057615)) (node (lf 28104298121) (lf 8172551308057612) (lf 28104298121) (lf 28104298121)) (node (lf 25854391406680) (lf 8600953629495346) (lf 25854391406680) (lf 25854391406680))) (node (node (lf 14430743) (lf 11976538348560) (lf 14430743) (lf 14430743)) (node (lf 5514450355327091730) (lf 7048854711065644) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 61011) (lf 8385169639098382) (lf 61011) (lf 61011)) (lf 208167))) (node (node (node (lf 37032581) (lf 203659) (lf 37032581) (lf 37032581)) (node (lf 5298136284355380230) (lf 8949632767390744) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 49903274) (lf 8951010915032116) (lf 49903274) (lf 49903274)) (node (lf 29151847) (lf 8315765919867940) (lf 29151847) (lf 29151847))) (node (node (lf 10346576397) (lf 26894700572) (lf 10346576397) (lf 10346576397)) (node (lf 6588487181) (lf 14180660309020) (lf 6588487181) (lf 6588487181)) (node (lf 17071665) (lf 8596275067897864) (lf 17071665) (lf 17071665)) (node (lf 17486886587566) (lf 8176266186360874) (lf 17486886587566) (lf 17486886587566))) (node (node (lf 10884489737) (lf 6132545443344400) (lf 10884489737) (lf 10884489737)) (node (lf 23533014671) (lf 8950595645378590) (lf 23533014671) (lf 23533014671)) (node (lf 20223499) (lf 7329638200133644) (lf 20223499) (lf 20223499)) (node (lf 13449173378055230) (lf 8177094309748804) (lf 13449173378055230) (lf 13449173378055230))) (node (node (lf 40185481) (lf 7050087903559696) (lf 40185481) (lf 40185481)) (node (lf 13919781) (lf 7260785578898476) (lf 13919781) (lf 13919781)) (node (lf 45641) (lf 8597100506931214) (lf 45641) (lf 45641)) (lf 202035))) (node (node (node (lf 18632199) (lf 211867) (lf 18632199) (lf 18632199)) (node (lf 14103629349) (lf 13215362726940) (lf 14103629349) (lf 14103629349)) (node (lf 11122667424864284) (lf 13219126083642) (lf 11122667424864284) (lf 11122667424864284)) (node (lf 53861) (lf 8319476771639332) (lf 53861) (lf 53861))) (node (node (lf 10615529999) (lf 17480961031198) (lf 10615529999) (lf 10615529999)) (node (lf 28596749) (lf 26865602588) (lf 28596749) (lf 28596749)) (node (lf 13578312261) (lf 7330462296989704) (lf 13578312261) (lf 13578312261)) (node (lf 25303559741488) (lf 8597242509288496) (lf 25303559741488) (lf 25303559741488))) (node (node (lf 14317311564940) (lf 19347290128) (lf 14317311564940) (lf 14317311564940)) (node (lf 8737021481) (lf 7048854174194728) (lf 8737021481) (lf 8737021481)) (node (lf 32132931271) (lf 8174887770284044) (lf 32132931271) (lf 32132931271)) (node (lf 205711) (lf 8390126299830352) (lf 205711) (lf 205711))) (node (node (lf 16530971) (lf 20423129112) (lf 16530971) (lf 16530971)) (node (lf 64318117) (lf 6415948594047022) (lf 64318117) (lf 64318117)) (node (lf 67482321) (lf 8314801699702804) (lf 67482321) (lf 67482321)) (lf 202053)))) (node (node (node (node (lf 9739) (lf 218447) (lf 9739) (lf 9739)) (node (lf 18979) (lf 6133920906631192) (lf 18979) (lf 18979)) (node (lf 25683650215) (lf 7261198164197422) (lf 25683650215) (lf 25683650215)) (node (lf 120515) (lf 8601224480872468) (lf 120515) (lf 120515))) (node (node (lf 20573393541) (lf 13214557423128) (lf 20573393541) (lf 20573393541)) (node (lf 61166245) (lf 12804923349020) (lf 61166245) (lf 61166245)) (node (lf 17062190623) (lf 17482429016142) (lf 17062190623) (lf 17062190623)) (node (lf 121453) (lf 8598065800838182) (lf 121453) (lf 121453))) (node (node (lf 23529856647) (lf 17480967322678) (lf 23529856647) (lf 23529856647)) (node (lf 14911036971) (lf 7048715393062942) (lf 14911036971) (lf 14911036971)) (node (lf 10890807817) (lf 8319473013542920) (lf 10890807817) (lf 10890807817)) (node (lf 64342196) (lf 8600953361059888) (lf 64342196) (lf 64342196))) (node (node (lf 4974933052512019460) (lf 6345026066995216) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 23801975441) (lf 13216708067368) (lf 23801975441) (lf 23801975441)) (node (lf 28105609360) (lf 8601223407130636) (lf 28105609360) (lf 28105609360)) (lf 213279))) (node (node (node (lf 6836920372497540) (lf 200035) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 23264053893) (lf 6556683130660888) (lf 23264053893) (lf 23264053893)) (node (lf 24474898584) (lf 12806003913780) (lf 24474898584) (lf 24474898584)) (node (lf 62247653) (lf 8174478674646052) (lf 62247653) (lf 62247653))) (node (node (lf 11279883) (lf 24172840476) (lf 11279883) (lf 11279883)) (node (lf 25144153739) (lf 12531118139420) (lf 25144153739) (lf 25144153739)) (node (lf 25684696735) (lf 7328125834763272) (lf 25684696735) (lf 25684696735)) (node (lf 29150799) (lf 7330466860392490) (lf 29150799) (lf 29150799))) (node (node (lf 10876100105) (lf 26894706760) (lf 10876100105) (lf 10876100105)) (node (lf 5444222897855679502) (lf 6767927609027614) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 31329718981) (lf 5850795049756684) (lf 31329718981) (lf 31329718981)) (node (lf 63091) (lf 7331843934292030) (lf 63091) (lf 63091))) (node (node (lf 40185479) (lf 6767788291024912) (lf 40185479) (lf 40185479)) (node (lf 24609384083) (lf 6556685815015468) (lf 24609384083) (lf 24609384083)) (node (lf 6165082517612825622) (lf 8596413312158734) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 203051))) (node (node (node (lf 39131781) (lf 215971) (lf 39131781) (lf 39131781)) (node (lf 5299825684776764422) (lf 13214562680856) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 33339) (lf 7050093003833398) (lf 33339) (lf 33339)) (node (lf 62771943) (lf 8175853064191012) (lf 62771943) (lf 62771943))) (node (node (lf 4830535840239196676) (lf 27700010012) (lf 4830535840239196676) (lf 4830535840239196676)) (node (lf 11818509) (lf 13768878748700) (lf 11818509) (lf 11818509)) (node (lf 50691761) (lf 6274243931687944) (lf 50691761) (lf 50691761)) (node (lf 29153897) (lf 8599303288299562) (lf 29153897) (lf 29153897))) (node (node (lf 23794622093) (lf 6765864145661968) (lf 23794622093) (lf 23794622093)) (node (lf 32123999887) (lf 17475986565150) (lf 32123999887) (lf 32123999887)) (node (lf 14649952781) (lf 17614234470412) (lf 14649952781) (lf 14649952781)) (node (lf 34426711230) (lf 8319481066606660) (lf 34426711230) (lf 34426711230))) (node (node (lf 14863981684872) (lf 17474107516944) (lf 14863981684872) (lf 14863981684872)) (node (lf 15717393957) (lf 7261197895761964) (lf 15717393957) (lf 15717393957)) (node (lf 111257) (lf 8317824551395342) (lf 111257) (lf 111257)) (lf 214327))) (node (node (node (lf 52236935) (lf 219519) (lf 52236935) (lf 52236935)) (node (lf 6587435529) (lf 21228436508) (lf 6587435529) (lf 6587435529)) (node (lf 8740697631) (lf 17479744661562) (lf 8740697631) (lf 8740697631)) (node (lf 27562537) (lf 8390120394250276) (lf 27562537) (lf 27562537))) (node (node (lf 10611334663) (lf 23105394723) (lf 10611334663) (lf 10611334663)) (node (lf 23264578189) (lf 34124371996) (lf 23264578189) (lf 23264578189)) (node (lf 5840189336935760900) (lf 8597099701624840) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 30729779) (lf 8316592164207664) (lf 30729779) (lf 30729779))) (node (node (lf 13380115) (lf 5921851526102032) (lf 13380115) (lf 13380115)) (node (lf 17064495) (lf 6556685278144552) (lf 17064495) (lf 17064495)) (node (lf 31998451342) (lf 8175025209238540) (lf 31998451342) (lf 31998451342)) (node (lf 220075) (lf 17624184446032) (lf 220075) (lf 220075))) (node (node (lf 25677344399) (lf 6132958833949720) (lf 25677344399) (lf 25677344399)) (node (lf 93751) (lf 8949223403317294) (lf 93751) (lf 93751)) (node (lf 58981) (lf 17615041877012) (lf 58981) (lf 58981)) (lf 201031)))) (node (node (node (node (lf 69253) (lf 218453) (lf 69253) (lf 69253)) (node (lf 84643) (lf 6767239608948760) (lf 84643) (lf 84643)) (node (lf 48065193) (lf 7261747920015406) (lf 48065193) (lf 48065193)) (node (lf 8530729332999330) (lf 5992772710976548) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 22722978441) (lf 26212341784) (lf 22722978441) (lf 22722978441)) (node (lf 31319216777) (lf 14179318126620) (lf 31319216777) (lf 31319216777)) (node (lf 25954186927) (lf 34420609107) (lf 25954186927) (lf 25954186927)) (node (lf 55853) (lf 8317827772620838) (lf 55853) (lf 55853))) (node (node (lf 7258857692533894) (lf 26221258810) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 8468585999) (lf 8948671500015646) (lf 8468585999) (lf 8468585999)) (node (lf 5911824443228325896) (lf 8390116636153864) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 33353271) (lf 17623907620912) (lf 33353271) (lf 33353271))) (node (node (lf 12389946041476) (lf 7048713514014736) (lf 12389946041476) (lf 12389946041476)) (node (lf 13217941772456) (lf 13766463885352) (lf 13217941772456) (lf 13217941772456)) (node (lf 15725791765) (lf 8313701382760462) (lf 15725791765) (lf 15725791765)) (lf 202021))) (node (node (node (lf 9703941) (lf 209251) (lf 9703941) (lf 9703941)) (node (lf 30783392389) (lf 6556820569615384) (lf 30783392389) (lf 30783392389)) (node (lf 16545331) (lf 7261198969503796) (lf 16545331) (lf 16545331)) (node (lf 64346853) (lf 6697147352768548) (lf 64346853) (lf 64346853))) (node (node (lf 22854310027) (lf 26220194844) (lf 22854310027) (lf 22854310027)) (node (lf 6556273527833738) (lf 24179140636) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 34275684015) (lf 5992631513925640) (lf 34275684015) (lf 34275684015)) (node (lf 29138479) (lf 8597104265027626) (lf 29138479) (lf 29138479))) (node (node (lf 4463113) (lf 51161164) (lf 4463113) (lf 4463113)) (node (lf 32124526251) (lf 12803051123742) (lf 32124526251) (lf 32124526251)) (node (lf 31327621769) (lf 8313701114325004) (lf 31327621769) (lf 31327621769)) (node (lf 63093) (lf 8388199738548286) (lf 63093) (lf 63093))) (node (node (lf 41758343) (lf 6767925729979408) (lf 41758343) (lf 41758343)) (node (lf 32664022707) (lf 8949223134881836) (lf 32664022707) (lf 32664022707)) (node (lf 126663) (lf 8385581955961870) (lf 126663) (lf 126663)) (lf 210223))) (node (node (node (lf 51718789) (lf 199555) (lf 51718789) (lf 51718789)) (node (lf 6415535501558918) (lf 14176635362328) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 30237) (lf 8950049110786102) (lf 30237) (lf 30237)) (node (lf 64872167) (lf 8176265381054500) (lf 64872167) (lf 64872167))) (node (node (lf 19364385924) (lf 51161116) (lf 19364385924) (lf 19364385924)) (node (lf 6588484109) (lf 17479744648220) (lf 6588484109) (lf 6588484109)) (node (lf 34410429616) (lf 8314937528044552) (lf 34410429616) (lf 34410429616)) (node (lf 29151793) (lf 17623369175082) (lf 29151793) (lf 29151793))) (node (node (lf 28097979023) (lf 11564209944592) (lf 28097979023) (lf 28097979023)) (node (lf 32128196239) (lf 6767241756432424) (lf 32128196239) (lf 32128196239)) (node (lf 11688643591178252) (lf 8314938064915468) (lf 11688643591178252) (lf 11688643591178252)) (node (lf 67501248) (lf 8390124689217604) (lf 67501248) (lf 67501248))) (node (node (lf 7616013) (lf 11977602119704) (lf 7616013) (lf 7616013)) (node (lf 30698005) (lf 7261747651579948) (lf 30698005) (lf 30698005)) (node (lf 63059) (lf 17623361835022) (lf 63059) (lf 63059)) (lf 203069))) (node (node (node (lf 52252295) (lf 26210220048) (lf 52252295) (lf 52252295)) (node (lf 10417878186084360) (lf 12392068042780) (lf 10417878186084360) (lf 10417878186084360)) (node (lf 17062723127) (lf 8950600208781376) (lf 17062723127) (lf 17062723127)) (node (lf 31333140648) (lf 8174478943081510) (lf 31333140648) (lf 31333140648))) (node (node (lf 4866635143709463558) (lf 12392877287470) (lf 4866635143709463558) (lf 4866635143709463558)) (node (lf 31856089765) (lf 6063278089326622) (lf 31856089765) (lf 31856089765)) (node (lf 15694935983236) (lf 8315762161771528) (lf 15694935983236) (lf 15694935983236)) (node (lf 125557) (lf 8176266991667248) (lf 125557) (lf 125557))) (node (node (lf 23930153107) (lf 6766276462525456) (lf 23930153107) (lf 23930153107)) (node (lf 12868113) (lf 8949222598010920) (lf 12868113) (lf 12868113)) (node (lf 10892384841) (lf 7331837223405580) (lf 10892384841) (lf 10892384841)) (node (lf 199949) (lf 8601373194116200) (lf 199949) (lf 199949))) (node (node (lf 25543126158) (lf 6766277536267288) (lf 25543126158) (lf 25543126158)) (node (lf 10915272581735446) (lf 12530318601262) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 58947) (lf 8385995078131732) (lf 58947) (lf 58947)) (lf 214345)))) (node (node (node (node (lf 99973) (lf 218455) (lf 99973) (lf 99973)) (node (lf 84517) (lf 11840173135896) (lf 84517) (lf 84517)) (node (lf 48059033) (lf 14179588152366) (lf 48059033) (lf 48059033)) (node (lf 27576901) (lf 7329778860313636) (lf 27576901) (lf 27576901))) (node (node (lf 5921439234722948) (lf 17475181250072) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 5370334616419582986) (lf 12530312829980) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 25954184863) (lf 6202088480577544) (lf 25954184863) (lf 25954184863)) (node (lf 31871060140) (lf 8389845784776742) (lf 31871060140) (lf 31871060140))) (node (node (lf 7259959083209862) (lf 26222827584) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 14910510631) (lf 6767377853209630) (lf 14910510631) (lf 14910510631)) (node (lf 28104298181) (lf 5780013988191244) (lf 28104298181) (lf 28104298181)) (node (lf 17487962426550) (lf 8316592432643122) (lf 17487962426550) (lf 17487962426550))) (node (node (lf 24198325380) (lf 8948669620967440) (lf 24198325380) (lf 24198325380)) (node (lf 91699) (lf 6345167264046124) (lf 91699) (lf 91699)) (node (lf 45639) (lf 6907426000357390) (lf 45639) (lf 45639)) (lf 197927))) (node (node (node (lf 18094597) (lf 215409) (lf 18094597) (lf 18094597)) (node (lf 8034428933981316) (lf 6768201681630232) (lf 8034428933981316) (lf 8034428933981316)) (node (lf 8471209515) (lf 8950598598168628) (lf 8471209515) (lf 8471209515)) (node (lf 64342693) (lf 8315628480913444) (lf 64342693) (lf 64342693))) (node (node (lf 10346568203) (lf 25787400220) (lf 10346568203) (lf 10346568203)) (node (lf 8245948290253962) (lf 12806265531420) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 8950050334534830) (lf 7329637663262728) (lf 8950050334534830) (lf 8950050334534830)) (node (lf 34288291535) (lf 17616121390122) (lf 34288291535) (lf 34288291535))) (node (node (lf 21242381) (lf 34142485588) (lf 21242381) (lf 21242381)) (node (lf 25682075279) (lf 7261196016713758) (lf 25682075279) (lf 25682075279)) (node (lf 8177644761352328) (lf 5992632050796556) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 130687) (lf 8601230118017086) (lf 130687) (lf 130687))) (node (node (lf 78361) (lf 12801169978384) (lf 78361) (lf 78361)) (node (lf 8527149196461202) (lf 8949360573836332) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 111193) (lf 7330463102296078) (lf 111193) (lf 111193)) (lf 203057))) (node (node (node (lf 3936775) (lf 213919) (lf 3936775) (lf 3936775)) (node (lf 8104935922943110) (lf 11978407427100) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 13916701) (lf 17479207790646) (lf 13916701) (lf 13916701)) (node (lf 60657319) (lf 8317827504185380) (lf 60657319) (lf 60657319))) (node (node (lf 23123270276) (lf 13770109259806) (lf 23123270276) (lf 23123270276)) (node (lf 14642600461) (lf 25791856668) (lf 14642600461) (lf 14642600461)) (node (lf 102083) (lf 8174474916549640) (lf 102083) (lf 102083)) (node (lf 28615217) (lf 17624979793962) (lf 28615217) (lf 28615217))) (node (node (lf 28097979017) (lf 12526286288912) (lf 28097979017) (lf 28097979017)) (node (lf 8386960926004366) (lf 8948672842192936) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 6020685853485732934) (lf 8315212942824460) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 201607) (lf 8319482677219408) (lf 201607) (lf 201607))) (node (node (lf 14869) (lf 13214557419544) (lf 14869) (lf 14869)) (node (lf 64318131) (lf 23107508268) (lf 64318131) (lf 64318131)) (node (lf 48719) (lf 8601361114520590) (lf 48719) (lf 48719)) (lf 203071))) (node (node (node (lf 9808650761) (lf 11839094937616) (lf 9808650761) (lf 9808650761)) (node (lf 23800925833) (lf 13766462820380) (lf 23800925833) (lf 23800925833)) (node (lf 8471211567) (lf 14182004071488) (lf 8471211567) (lf 8471211567)) (node (lf 31332602024) (lf 8174891259944998) (lf 31332602024) (lf 31332602024))) (node (node (lf 21378702983) (lf 17480965225518) (lf 21378702983) (lf 21378702983)) (node (lf 16241464267940) (lf 6555859302240286) (lf 16241464267940) (lf 16241464267940)) (node (lf 20746823) (lf 8175849306094600) (lf 20746823) (lf 20746823)) (node (lf 59957) (lf 17618538891312) (lf 59957) (lf 59957))) (node (node (lf 11422411283) (lf 6133644954980368) (lf 11422411283) (lf 11422411283)) (node (lf 17064465) (lf 8949360036965416) (lf 17064465) (lf 17064465)) (node (lf 21274129) (lf 8317824282959884) (lf 21274129) (lf 21274129)) (node (lf 203023) (lf 17624191786092) (lf 203023) (lf 203023))) (node (node (lf 17055261) (lf 6133646028722200) (lf 17055261) (lf 17055261)) (node (lf 48064167) (lf 6768204634420270) (lf 48064167) (lf 48064167)) (node (lf 124645) (lf 17616115622932) (lf 124645) (lf 124645)) (lf 212301))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7e1459312580c6657458f11985921479a0a13d99a6324a01216399e613099ba801a0021d18f5a3af8f42125801a7ea9a0e30da02d7eac4f6669851e6828c92130a01211999ba8008f5a3af8f42125801a3d78ec6418858e679a0061d1845e11887966859faa7d29a017eacc3e2fc91df3408d39119c5921479a0a13d99a6324a01216399e6130878a11b99ce10ba03600d806202880b211980aa6519a0265989b230f91de66e9ffa7f19faa1d18f5e2a78ec668390622fc8d0235251df477a03b3458d49477da026519a0e2a791dd80dc51e682878a11b99ce10b91e580ccec63d15f9710b84823209a0231d9a0e11b99ce6518a9e7e5602f8078d0a3da8edb2fc8eda41b4593160878a11b99ce10b8592120a02b31d85ba683602702885b66516023160846e673842e00c8166120994631d85be683601311ba01213d9f61804c60e11b99ce10b84f614799a618a8626684995e346816a15d85e27e2da0a7e199cd163c78a10b858e65980aa80484822ff9f120b9878a7e2601f3428541806c7fa67e60131639966130878a11b842e7fb99ba80484f6147a0066699f6268287de8008c927c48f5a3d78c0e3068dda3788ebe3b19a163d0906230e84967df801a6578bf23439a1222386ae805cd8e3a59a19800c58211ba00267360137fb858e65982e61e2842e1dd87de801d9ba16084c211ba0066735fef1789a0e11b9fee6735fff3cf90ae3dd5f8b20f832d163c46e673858e66e9f8a1789a0e7fbc51e7ebcdba6825f8b7eb878a10b848200c80367e2878230685797e2c42e1e2848216480a2651846e673888267e83c61eb898e685a01620d9521164c0a2651846e16d99cd163c78a11b99ce10ba0127e2858e164994668380a231d84817e2dffe1f7a0121479a0a14e846e13d9f6266984c26739f8a1e2a0166858c3a324842e120803601880a202c877e6519a0230689b27ea8a9e7fb601710b8c7e378848200d877d804c4621e287ae803da16802cde23835fff14e84c211b99ce7ff8582801c4f614799a67d89a0a32484923d08ebe3d6a0037f185426518d0a17d9a0d7ffc78a7fec53a130846e673842e13d851e6699f626828c921248f423af8f5a7f19946028848231d9a0e34285921505fc7056858e14f446f7f1846d7fdcf4242c8f597fcc2de1d35fef34f9a0d7e3c6367e399b97facece3e45f8f18386521939f8d7f9c3c6056859e233853e7f78fa97f8ceea7f7d0ae3d55fd33d090b23e2433b0118a0e0ce8ba22a05fc77f49a0232085ee68385ea65185d266e9fc67f55fdb4148ef57f5c9ba27d5fd317a994617499ba05685ee6838d0a10985823128a9e01f9fd27f599e621d854a3d58eb63ba819a0f18e7665987d66855fd701f89b21f087c66599a160f18b2e06689de3bc8fcf4238fcd7f4c5ea65185ee68385d266e9fc610b850e11f9fcf31f9fcb39d9a157f1c15a3428426160842e00d806202c846a02a9a0265989b23128a9e0f1819a3ba8ef23ad8ec63d58fce15289de21a88762cb99e66859fbf378878111bc50e10b9fb66809fbe00c806202880aa651996611b84761e287b61f399e6685842a0b78dde2cb83c60c88f0a3ad8f861d5886a21d886e66e99fa7f0c66615b446f02a99660289946018803600c89b210b8bfa2ff8c3231a8c7631f846e6829a0e6858a9e2cb89de3f28fce3ad8ec63cf905a3bc9fc266e815a16983c60665fc315d860e19b866a1989a1265799a63418c8e03184222fc849e37787de1df99e57efc50e10b847211e87ce31d9a167eece766835fb710b80b232084797ecc0a206a5fa34238f2d478cc4e0208455477d766478879a65f9fa21208476673851e13d91de6825fa37e8996614384767ebcc7e1eb9a157e8c0aa14384717e5d1e2479df8a12051df7e599a61359fa25d98c9218391de47891e600d806202880b202a99467e09a026598c3e7ea99ba1a79f997eac15a7e98eb63cf8f56124853e1f7874221a87766795fa73ba8fca06683162775fa313596b6210899a5e65f9f3b190622fc5f9b36b9a117e5d9a647886ca5d49f627e4c62618a9f8f6579a1205a8d1a15d5f8b31d9f8736e9a0d7e0d9461b2995e0b2824e4cc4d473518bfa3535f7f10980c618e84953c6d0ce3c6423b31e89e508dc23601082397ded97e1e999657dcdf727bd5f772c08cd27af5bcb1ea87ae6f25f737c08d9e7c15f6f3788c623825f6b05a8d1615f5f6716288765d156073348cd65814ff34218ff17d8d9a6673861266e4cff33f8bf633e5f5f13584c66605f5b108841e1099c2d7d5c6927d35f532978a422de5f4f3468d912a1cc921264a7b2a18b6229e5f4b26e8c7a27d5f4742f9025407ca8a2a94edf3b7901d7d0cb0e7cfca062b85f3b2818b0e2b64d9b346857d365cd9a3028d957cdcf2241590dd7ccc6aa12f5f2f3188ce97cac7421fb5f272e58e497c8c39e04b88557c7da126838da66735f1b3088bfa02a84817c5c42619188721505f130b9877d7c3c41e1135f0b02781ad) (ReplayFast.packedGroup 6 0x479d94668389ba6808a9e48250ff3279fc530ddf1a16f84c211b99ce10b84f614799a668284223248c3621a9f824798d1a7e585de65190fe15f869a1a799fa657898e031824e1259f933cf90ae3dd870143fdf9617791e634690fe16f84f6669855605a9f917e5d1e634690fe30d886a16f851e6829f1a10b857a00c81667e551e747985bd43fcc361ed99e621b99fa1f299660b785be116886a1479a0a13d99a632484227c684c211b99ce10b857215e9fae1a5814e0598f4265782ca6518ebe031824e43f80763ae802930dc5be30d91e71479a0a11b9f9a6734c3730d99e61ed85be1479a0a13d99a611b99ce346a026479a04236e9a0e811cc7634f6043657846611b99ce177855265182ca0939359479d1e61779f91809cd1a1ed85be13d99a6119846e673842e05a869e15d8d9a177888265199fa1889fef0b5827a4d05f93651846611b99ce65782ca09386264d051e77c6846611b99ce10b9f925cf4c3730da02a16f851e682846e673842e7fba02602891e580ac5be13d99a610884661f387ca685996637782de1d560276519a0a7c684667e580aa65983c65455fef7fb85bd30dc5be13084f6669851e6828c923e28ebe3d09fae11b99ce10b8c36189862a6579a1205a8d1a8094ecf0c688ce0df898a2164c3716f84c213d99a61479a0a3248f8a3af8f427eb9f1a119846e6738ece68587ce30d973d3b3c5be13d99a63e28ebe3d08422130851e6828c9212580c6657816a0069fae3e48ece419846e673842e30e8dde2fc8d02809cc3615d5faf108860e12484961f880c667e86966575f1b160846e673858a66e85b6651816602881b95b4c2626574fab2cb8f0b7f59a011bcc9b23148b2e27745bf11b99ce10b85be16086f280984791bcc5be11ba02a67345bf16f9a1639d9a0e31d85be68596d200d80a265180aa6598e7668383c6119846e673842e3c28dda3779fae67999fa1ed8782263847621a85e223399ba1bc8fa93c2d6d202a996616f9a1602c9a022cb80a265183c60188032119a04211a87b6679842a0b783223c28eb63e1875621d9f1a66e604316f9a165b48062028994602c9a0202a996639d9a0e2cb83c6119846e673842e11d85e266e86f21098faa81199fa81099e60b788760c887563c2a04b42b8f85811c98e21c88cd810da1a26887fa2155faf10b8dda37799e61ed87fa1df56d37eb96d265985be685846610b8c7611e847e17887b666e86f2679842621d8dde0b787568008f8e4238f5d7ebc46e6739a0e7eb846e31a8cee3279f1d5b4c42e1f296d211f603f1a999f980dccaa33b60232cb9ffb27d9a013eac15a1098faa3ad8f5647785457f3c0ee2de5fc73a58d8d7eac0e612d5f83183846e673842e18a8626684995e05a8d991d2c4ae12c8042302857d16fc5be41785de31f85e210b874a6519a0e11980b211a80aa68099662a783c655b505f31f842e4175f1b6519a0211b99ce10b886a21b857a15b99fa34586967e09a0d16fcc7e10b85be417c7ce11d474b1f3847d16fdfaa66e8c7e10b85be21a887667987c67ef803611f45bf1f385bd1bcd9ba11b99ce7d8861a1bc80e665745bf17d994666e842631f846611b99ce10b847e00b80aa65986f27f985be262898e5b796c267e895221546f366e846e673842e1839f6218784b632d9a1116fc5f665180aa65983c6018815a109846611b99ce8009fe63d586f23ad8eea064446710b878a16f846621a874a41796d211f80367c69a167ea9fbe17899e621d99b97c6c78a1d2842e5b4847e02a9fc55b4cc767f3505f1d2878a10b847631d9ff91d2d6d216f846621a878a10b874a31f848200d80aa7ef99661e499e51d2c51e68296d216f846610b9a161d299e680d87ae66e9f1a659474b1479a0a30e84f66698c925b484c216f84661e2846e10b874a1d087a265980aa1208c763209a0e68089b27c699ba7d88d0a1248bf23d090b24175f1b1e29f1a02a85be119886a10b857a059a0227e556d316f846610b9fee66e96d2679a03721a878a21c99fa1fe877a1dd8de20b99a167f1c7ae65956d37fb99ba16f88761194c4742b8f3d16fc42266984f610999ba1e2842e16f8c76178847516fdfaa7fe96d268544671e2846e673842e1198c46160847611c8c760289a0e16f9945311c78a119842e3118c7611f80aa65987ae1e49a167e9e00a6794c471e2846680b9a0226c842e6839faa6858c467f19ffa5b499ba7f3847e01880a202a9946659815a2a79fa67f785497f3dfce683602f10b80b2320847d804cc4626c807e2a78e062775ffb683878a11b99ce10b847631a9fad7f1dfaa6859a0e1e2846e673842e3408d063429a1266e96d27ed847268080320288576651869e7e0ca9e7e056d3683878a11b99ce10b85de65187961eb99e665980aa0b9847e2ff8c6a3209f121e09a0a68087fe1fe85522a799a65b499f97eac46e31f9fa95b4c4d618896d17eada0e6738dba7c79a0a163cc9e33b446711b99ce1479a0a119858e30dc5e2)) (q (ReplayFast.packedGroup 6 0x16a801a65f8c5621a841e3ea99ba22099fa26387aa1128f2a42c8f7a1c08e766838d3e1798c393eacf563cf854214f8be200484953aec86a22099fa26388ce0f18d3e1799945348cf56673843a006997e107804e00d805a0b682e665980823488eba1de8bfe3068de26858c561ec84523cc90723c49f823ea857a7ee801a65f87b202085e665183c680883213eac01a65f808210787b231584523cc90723c48f5666e85423ea88ae0c85f83006997e160858615e99b93aec01a65f85aa21a801a65f9966020841e15099ba22099fa7de898e1118f2e4238fae0ef88cd348c01a65f82e6659808200d804e3d58f3e66999ce1078bda2f8849600480c66578eba21a9f6666e888267e9f7a16a898e1148f2a3cb90b24238f7a3eb870223382420f1994634881aa1799a0d7d9c41e161853d3aecd02013843a1de8bfe3ae9f1b34e9a0d3aecd023428eba3b1c57e66e4ebb3428d0666e869e6844beb006997e10787de1ff99a61318491290c15a006997e67e841e290887214f4a433c9801a65f807a67e841e3d78ec63e38bea6698eba11584462f78c323158c4231684c26859a0a6808cfe33b8a422978c0e3058ca221c8b7a3af99e61f887513afc7be20082ea1df4ebb2fa99a63d68ebe3d08f2614e801a65f807a05c99fa3ae86053f2cc66215886620088060e59f522de8ca633d4ebb1e2801a65f841e3ae9a1631b8fca7c38bd612487e27e94fcb31b878a006997e13084ce6828cee3038e153aec01a1ea997d2facf26006997e01e8bea6828caa3ae99e67c69f667c384c27e09a023f29a0e1309fef3178ced3f2c9b2006997e3c9807a7c384c23f28a9e80489d66858a163188cf17e0cc661e28caa10c801a65f9f8268587b265987fe12e9f1203a8de67f9df5233c5f83319878a8025f671e2801a65f8c32315a00d7c6ccaa006997e1079f193aecbea6828caa3c9801a65f807a1078eba7c6c4561118c3247bc4c233b4ebb2fa9a0a32a801a65f879e6858eb71428c373188ced2facf26006997e01e841e31085bf118845511bc0ee12e446702b9f49118c78a10c801a65f9f7a1e387aa6799a161ff8de27c4401b16f84f6006402315180222fc401b11b99ce26685be1309f1a30d99ba669846e7d8851e6828c921188eee3ad8f76673870236b8dba6849a0e11985f66519f82093801a65786ae67e446716f851e682846e6738dae6848dba6838d12811446330d99ba3408d0a6838c7634f8c3666e8d0e6848d0a6838bea7d999a616f851e6828c9211b9f6210984c217d99460569f8200699fa1ab995e0319f7e3d091ee3af82da0b98eba118401b16f845e7d987b6669851e6828c920068c3611b9f6266e84261308466673842e21c898e800a0067f98f5a1f799663af82e67c48f42309849602e805d7e0d9467d987b630d846e7d884667fb99cd7d9d9a667985be1308c3666e842611b9f621479a0a3249f663d68ebe3d084921f899fa7df995e6739f82810a02616f5f837d98f5e3b18f8e30d846e7d89f1a119a04e5cf9f8221aa029813d9a616f84c230d99ba109846e7d8851e6828c927d98f5a3af8f4212487e267e9f7e65799ce810c6ae7e65f6766985be1479a0a3248c3611b9f6266e9f1a130846621d8426150853e2f9801200784967f487553bbc4263cf8f5612580121514c3b09e99451f0d0b23bb446300a8076659401b1f08462679801a013803230d846e7d899a666e842616f84c210b851e1ed9a0a1208c922ff84921f7877d1f0c462679801a053803230d846e7d899ba1099f1a10b8f423af8f5a1518d0a6838c761ed8481118c14e30d846e7d899ba1099f1a1188f423af8f5a21d853d118cc3a1f08c3611b9f62810401b66985be7d98c3611b9f6200699e61188f5a3af8f421f0a04366999ba10985be13099ce1249f7e1f8995e67e851e1aba01b7e69a097fed0ce424446330d99ba1098876800401b30e85be11684621f0814e014804e00c8c3611b9f6266999ba1099f1a130842e47b84921259f7e1f7801a65787761df886a2238dda378853e1ab9a163d79a123b18d0e4188bf23149ff947bc5be1168c3666e842610b8f423af8f5a47b4c3b6699f6616f47c381085be1f0845a0138c3611b9f6266e842610b8c3a47be00221a8872806877530ee04266985be1479a0a3248c3611b9f6211987c211691ee01399ba10984c210b8f5a3d78ebe3b18f4241884921f787761df8c0e3068dda378888e6858c3a2fc8d0e8059a11810c5be1f0a0271168c3611b9f6266e8466679887622497d17f1cd0e6845f973068d8d1f0d9a616f87c27d9cc921479a091f0c14e30d99ba1099f1a11b9f621f0886a14f8f5a3af8f42119973e66985be1309f7e65781621f299666518c3666e8426119846e673899a7f947c311b8c367d887c26579f1a11b99ce09882d24c64eb33ac80291f0cc3666e9f1a119973e11b99ce05899467d999e61f099660f195117e0df1a119973e30d99ba11b99ce1ed9f66679520b0938701) (ReplayFast.packedGroup 6 0x1274beb18d8872150853e2f8801212749f3006997e1078c561e280821158f3241c8f120b6872a0ef83211cacb2e6808bea2cb9a02016803627d461b25e801a65f841e1ef9a16315878a1ee996602084563cd90523f58f3241c8f123c990ae3d5843a65183c63b18cfa669872a1339a0a186878600d805a0b682ea0c88b2e6808f0a31989f27d48ca230b461b006997e1ef9a1631587ba6598082200880633f8a167d4861933ec02210e87fe1e1804612b867a19c866268499fa7c599b91cad9463b187ba65983c625e801a65f841e1ef9a16315878a02084563cb908e3bc8f2642b8f3e008843a1ca8faa1648c8a3248c966829a1219b9f4e15f816a2b68a0633e459310e801a65f841e164857e013816a1e1995e1f780c61264593006997e107860e19a85913ead9463d58f3e006997e10799ba05681920909f1a1518faa2f888727df99fa657899e19f87357c6d9ba183863667e899e1cd472b6518ec61ee99660f1897a006997e10787be6858c561e280821158f3241c8f123cb908e3bc8f2642b8f563cf80223409f1a06482427cc99ba151860e18f863668499fa344899e18187297cccd167ee5f1b3078bfa006997e020843a1078012007815a0c899ba2cb8d1a6809a1227d8c9600d849a1f787853b1c7ba65983c625e801a65f841e1ef9a16315878a02084563cc90723c4843a20b878600d805a0b68ec60c84f0b2fe89f53b1cb2e68089f62facc727ee497b1ef9a162ff8c1a39d9f19249c5d615e462f283805d06acc0e2ff8ced008c43a006997e10799ce00884c213184e26699a0a1ff8caa12e804201180ea06a87761e1878a1ee87be2ff8c1a37999666859f820208c561158f3633d90522859f523f5861b68081ef26c8b2e27641ab673801a65f802213199a613087fe10e84e26828caa12e80e665780ea03b804a01184b2183886a06a877e1e287ba1ef9966685808231581ee66e856a30b8c5e7ee41ef1078586057853e3d7908e3cb845506acbfe37987662de885e2e88cf5008d9ce24987fe008886a18b860e25e99ba06a9f32006997e3038cb632a9a126828c4218641ab21a802e01180ee03a80e606a995e3798de21d98b7a07b9a1525ed9ce249802218b86926849f1e36b9a0a317850a80d462f1ff843a25e81aa801461b10e801a65f841e161861e34385423d7908e3cb844a113878a0209f1265941ab21a87fe10e801a65f802e0108046039877e65787be6858bea3c98f2a42b90b23d58f7a06a99ba186824f0579f6506ac01a65f85aa22099fa18b898e39d87026838242093994617981a925ec86a1ff843a30387723798de21d984be685802e03b80ea0398b7a65781ee66e888211899fa0fc862e0f5963107bc01a65f8c56107861a161815e14f8f5e4238f2e11287b265983960cb402324987fe673843a006997e1078ec67d88f0a8009f8215f99ba8038c0e3768de212f84b2685804602e80e61428c561dd995e682878a210815e1128f2642b8f563be905a7d9802221c9a1267e897a36483ca2ad81ed803c43a1ff8786011a00712b84be1428cb6806600310e8c0a30684be01187853c2d9ce24987fe3b1843a803a00601180e612887866578bfe2fa8f2642b8f563c299ba33ba001803d9ce2498cb632aa0193c2c15e3c2600767389261ff8ec610e84ba142a0027cc99b9008cd0e32380217ccc01a65f85861ff843a2fa8f2642b8f563c2815e6579f321a89a1267e9f173439f15800da0a67389267e6c6927e65f631ff8ec610e801a65f8042013814e1dd87861ee8c0e65984be02085aa2fa8f263cb90ae4238f563bc8f0a66e868e059995e65183c63484f0b006997e16a841e1519f66343887280f9a113b1c43a1838ec6010804e12f8c0e1e14ec7183843a3c284be01180e61e1995e306861a3b14f0b1838c0a32d857e684861e66e4927673843a669892618386267d8862a188995e68499fa05a8d1a220857d249d9ce24990ae3c98be93aec2e60cf4beb006997e10785aa2fa9a161ef8de23ae9a0e313844e0229a023afcc7a3854ebb10e8de23af87be006997e1078c6e30e84461139f7a3168c427c49a02682880626e80ae7d489f130ecc6e006997e018808a3c24beb1078c561ea8449249d9a6673843a006997e107892630e878a1ee87be6599a1616a8bea3ae99ba3ea887267e9a1a8009a123258d0e3bb60032689fa73a58ead3aeceba3468d167c74ebb006997e10799ce16a80821118f2e4238ef23ae99460f18d22657816a15e857e182869e6848dae6828fb73178d393aec16615e85e67ee4d23054824e0644beb006997e10799ce16a996602084463cb908e3eb9a16669886a39d8faa68399ba34588823ae99fa31c8c5e2639a0214d88ce2cb83c665185e65ae49273ed8f563cf843a006997e10787de2fa87fa1238c8a2f88c9667e80120319a126578d2215199ba346869e05a857e21a898e2498e7e3634d2300685aa65f4c3b66999ce10e801a65f8d221dd877e2ff8c1a3789a16))) (q (q (ReplayFast.packedGroup 6 0x65945bf00899e6006997e10785be685879e377845600286ad16fc01a65f841e30e85bd164cf8e0b68022679801a65f841e2f7844216499660b786af21d8755164c01a65f8c562fa9a150b6c022679801a65f841e0b699a619c868a1a986a267399ba684995e161876e3d7908e3cb80621e2879e685859230c8e1d164c022679801a65f80621e79a16107844e30e9f1d111c41e3cb8f46113800212342db11199ba00899e6006997e1e3859611199ba006997e01885923c9995e42b86ae0b69a113c2c00e2fc444700899e6006997e199869a6739a123259fae3cf90ae3c985aa00899e6006997e1e38063006997e107844611280620228c566809f4a6854ef7027805d3bbcc6e3524ec70599fc106fc6827f1801a65f841e183867e151815e65741b706d803206f492326289213afc60e19889f666e4beb31684666804a9f3178caa1408ced0b6cd0e0b64a43344860525eda12657876f343864a0578545164c0c618e841e16484962f58be21129f320ce45931078f3e3d090ae42c8f263d6844a2f68339126d0723ec44630fe93bd0cec15e18e85450b6c63e3258eed02dcf1241c8f31008c02225e80b5066c5da80e40b70b687fe66987fa67e85921da876e1d687de008843a006997e107819a6599f7a020846266e8a4202d85823bd85c67e399466838166345857619b866a684995e3258d420318c5e1279a0a3cf84ce42b8f2611440b711899ba0069f7a65f841e0ce8f2642b8f3e02d9a161269f8e5cf866e3c2449b1769fb902dc01a65f841e7d49a0a1338c92124849a7e380ba17685d615791e60178ebe02d4a43006997e3158c427f2433b006997e65980827de841e0ce4463006997e65980827de841e1658bea42b8f260cec4561188c567f2419b0b687fe66987fa67e87de008801a65f841e066833a16085da17c99ba65186362fa90ae290433b066801a65f833a6808a9e66e85960088592066833a6808a9e66e843a0b687fe66987fa67e9f8e1d687de21a801a65f841e2fa90ae3c98ec61189a0a14a8fc93b1c01a65f841e001807a14f99463d690b23ee9f612a7cc7280e433b06682da1ff99a61fe99fa164876e1d687de006997e1078c5a022833a66e85962a78f2642b8beb3cf8f562fa4a9f006997e107845611887aa6829a163178e1527dc01a65f85961079f1614f9a120578686657433b10e82da1ff99a61fe99fa7e3819a164875a1f7886a008801a65f841e345833a3bd994602781667d881b215d8fbe0a7866e423995e6848f463b1433b67e9f8e0ce973e22c97490cec01a65f808a31699fa21a841e19b866a684995e32580c61278f3e3d190ae4238f263ef844e130873a7e082c5066c2da164876a1d6801a65f9a0e1718926651819a8019a022a7979a22c9765066da0e006997e10782da1f785c68008f2642b8f561ff99a61fe99fa3cf8bea66e8592154855e10e80221d6876a24999463cb908e3bc83c20668a9e68089ba02b89f627a805e3198339066c01a65f807a107819a0678012090a01212684c21cd60133249a0a14a8735803cbe2127600702b833d800c01a65f82da164876a1d6a00201e89266516003006997e1718c4e0b685921db875a107845611887aa7f2da0a7d49a157d8c09e7e081b20589f617e0c29e7d8d95e26489230f589217d4cc623834927027833d0b6c92668382da7c69fc97ccdfde3c95f1b10e87be378877d3f5d0523f54ef700685c265f4927164886a008801a65f841e351858217685f222399ba651815a3bd89261528d023439a1234e8bf68054ef7006997e01e80222678f5e3d9908e4148f2e3bd8462682852a0f08192090873619f824a6574fab3118f253b3c3c20644927006997e107860e1a09fc615047733178d421cacc0a33b4463006997e310841e115844e11886190b6c04e00d82da160801a65f85c206e99450b6c01a0b9996616487721d882da21a9f7a1ca9a0e0ef892668589f331b8e0d249c01a65f80821078c561158f2e3cc908e41c8fae3c48ecd1cac2e60069f7a65985921d882da008843a1ca837e216885e26784fa1c4871a67e99a67e3973d1cac01a65f841e4788f3241c8f1202083be0c6461b13399a5164c02225e801a65f861a10e85921de8de268587760b999661ec89261078c5602084563cc90723c482da216837e1ca831d164c7fe66987fa67e87de249861a008843a006997e27c9a163789fbe0b999667de80821648e0d27cc7fa67e89261868022006997e1ea89f23ea956222795653eac01a65f87aa264985a5d8887266e85d60f0994527cc02225ec9aa6864593006997e1078bfa30c8c621159a0a3c98c9213390ae3cf8592124863666e4927008843a006892665f461b008843a006997e18689271708596171994666e9a0e0598d16249461b006997e1ef9a1631587ba65980821e2802210e841e1158f2642b8f3e3d5897a18689f21e187de1fe87fe67e99a62fa99ba1758166249856e7e38d1a3c2c66a684995e3b1cc9633ec0c6) (ReplayFast.packedGroup 6 0x2de40633468d8d009ce3a3a7400f10c8cbe11b400b00899e6006997e107800e6738026002858216185b216b99ba683994634581660059966020879a0b7806206f84523c990ae3e187563778eee68541bf00399ce006997e00285b2683858666e85823458c32352406300399ce006997e00285b2683858666e858234584e20b6401702781b9002c02600399ce1838022679801a65f841e00281be00599a60939a0a13880623c990ae3d58f8612487560079f66111449306f800e673801a65f824e68284e20188f2642b8f5600599a6009860e1078be61509f9a66e444766e868e5b4424f00899e61119a16377801a65f8c5606f8016669850a32a8432002802600399ce124850a32a8022679801a65f841e1f78816206875213e8f926809072022824d111c1be0058446669449312e80e65b441bf00899e6006997e1e79a161e281be110cc6e38741bf06f99a600899e6006997e1e79a16110844732a8eb5110c00e7e241bf00899e6006997e1e79a1600399ce06f99fa183841e1f884c61109a0a3108c921248f3e42b8f261138c3a7e1444300899e6006997e1e79a161e2853d002c00e67381be67e8996002401700399ce006997e131802267981be67e87e2009860e10780623c990ae3cf8f8612380161d3424f3cc8455002c02600399ce06f99fa1838022679801a65f841e002995e09399a61aa868e68499ba34385423d690b23de870213084e2140424f1f884c61c08f7e4238442111400b00399ce06f99fa1838022679801a65f841e00299a61f884c603187027ff848d002c00e6738022679801a65f841e093908e3cb800a1e2879e68585be6808c5a022844e138853e68245bf31e8e1d14fcc62387424f009800e673860e006997e3d78f7e093870266e84c21388692140da0a7c78caa7fb400b009800e6738022679801a65f841e3cb8f8e01884e26828caa00280621308c35002da163158dde115800a1d544fb3199fe50b6da0a3178d41009c02267981be21b99f9003c1be67e8022679886e00899e60039a16377801a65f8c561e7860e107850266e82da669867a19d84fa684995e057854e3d7908e3cb8f8e418875600280261158bf21668c8e6838a9e68242db14099ba00899e60039a16377801a65f879e06f99fa183841e1f887523e490723d28f6214f995e1a19a123438c960b6453f05780c6803854d140c022679800e6858dde006997e1e781be67e860e107866a198866e65799a668487e20318c961d49fd2127400f006997e140800e30c8c4e683819a140800e06f99fa1838022679801a65f99ba21f853e657867666985be1f88f5e423844116fc1be67e8022679887e18389f5110cbde2f5841e3d18f8e12484421d4453f06f853e006997e140800e3109a0a3139a0e0708a9e1b1453f140800e2f581be67e860e00899e6006997e107866e19e868666e99a6657887e1f880c6057849e7fd854d140c1be67e860e00899e6006997e1078d022f884fa66987e21409a1219b86861ab99ba6579a0e21f80c60578c6e1278f4242c8f5a14f85931608d3d140cd023438d0666e9a0e1768eed13ec66219e9fc666e400f06f99fa00899e60038c8a14087e2669867a13e9a123238c36682450332281be67e860e00899e6006997e1078502684866e19e868666e99a6657887e32480c60579a0a1538c623d7908e3d191ee12345033228c9632399a6682850230d400f06f99fa1838022679801a65f841e16f9a0e003906e3f08f4e3da859266e866a198995e66980c61f8849d1abc1be67e860e00899e6006997e107866e19e868666e99a665785921f880c63d7a032127400f16f9a0e06f99fa1838022679801a65f800e42c8f2a3d68f8a16499ba21b801a65f85c600899e606f99fa19899a61f8801a65f878e107874e0028455164c41e21f859a807400f3d0800e6828c6216f9a0e06f99fa1838022679801a65f841e14a8cee32a99a61f8849e00080c6657866a66e859a164400f006997e10786ae003808a0208bf268099663768c7a1f48e15248cbfe38446af06f99fa00899e6006997e107878e164859666e866a198995e66980c61f884ce2a18faa11445bf30e81be67e860e00899e6006997e107886e1e3859216585c266e994619a866265799a603187e21278f3e3d190ae4238f263ef85821149f8224884c21ce459300899e6006997e1e381be67e886e183841e1158f2642b8f3e3d585423af99ba669866a1f88cfa65742db127801215341bf006997e16499ba06f859a683858667382da19c99a61339a0a1608c5e35345930b6801a65f86661a299ce13199a506fc2da006997e10785924238f5e06f99ce13199a61a986a225e45930b684c21838022679801a65f841e3cb8f46418859216f867219f8682669995e68480c63438c96127899e1f78bea68586ae2159a0e1e28c3a1154beb107879e3778f0a11546af006997e10786ad16fc5923e38f2e0b6801a65f99ce13199a61a985be7c746af215878a1f491e2)) (q (ReplayFast.packedGroup 6 0x410ccb612f4ed33b490415abce6a3a151e33678abd42cd0b239050cf34a8dc542fccd228e50b32d48a2942bca8a2af509f35a89163a3509b3598abd2f5ce5a2f5508f0378b79421c36a01750732bc8d2a41bcaa22af906b4038ff9419c6f65ab505b38b906d118c402118424f316824d1d2c4361d24ec71758ec50cec4220ce50571349f5d414c42a7fc504f109a01d412c41e478448f108848d1d4c42a1d4475710a8755125c422125449f108849d151c426151454b1098549150c426150454f109854d275c9b227549db26c89d9277c9b2277444b1078449115c41e1154ac32ef8ac12cecb222ce4b332c88b313a1cbc23a143db2f183d93a2cbc23a24e832f08e812b2cbbe2b24abf2ef8abd2b1cbbe2b1445310784513f8d0563f84f074158f053fdd0563fd4ec34238ec13b8d08e3b84f0f42c8f0d401d0864014f534218f5140dd09e40d503f427909940ed0be40e4fff42f8ffd3f0d0ce40f4f6f4338f6d3b5cfc23b54fdb3f08fd93c0d0523c04ee74148ee53c4d0723c4504742b90453acd0ae3ac4efb42b8ef92fcd0662fc50474168bf1410d06a2fc4bbb4138bb940fd0462ee503b4128bb92d7d0422d7503740e8b5d3f8d03e2d74fdf40d8b5d280cfde2804ed73f88a0100aced600a4ecb3b280293b0cec200a5f631ef8de20ba88021df4e8f2f08e8d7c9ce2a7c9573f2e8973d1bcc0861bc476f109876d7d5c4327ea5f5310d9f697d2c43a7ef59e732d9f55366c436366448310b848111fc42e11f49e726e89e511dc42e11d447b10b847911cc42e11c44bb10c84b912fc43212f456f10d856d12dc43212d44b310c84b112bc43212b49eb26e89e927bc9ba27b457f10d857d15cc43615c457b10d857915dc43615d597f006997d008c022679478310e87811e1c43a1e1477f10e877d1ddc43a1dd477b10e87797c4c43a7c44deb38c8de925ac37225a5f3f2818b122a05f330829f2b25783e97c7cf223925f1725c8491680cc623828c0e33b59bb0d387f5113ce3611359b32818b795e7c9c229d56a33748fef5a88fed5e6d0c6402d056402579740b90c55e0c9fe4078a2e140c5023ff453f14f8a2908ec23a50b8cbe33597a22e58dfa3d68f46395532b2e58dfa3d691db3d18e4d42ec1f207f805d3d6cb963d6423b08e88ae5e0423b42e8fbe58683fa4ca97a237e90ba32f8cd65e68d4634a823a2c694e61cb896247b82da5e7961a2bc9ebe7b49e6a7db83d6225866a6e7423b5e697a232f8cd6476979633f89c67b9823a7a759a72dc8a81659ce2a39250bb5e98cbe33597a23898e5a2e18dfa390909642f90ba39e8d2a5e6595f38990272e18dfa385ce4a42590be4098e15323c42e323496b25a83ed5d9cbc23898e855d2d09e3fb573f0d681320e750cb39490924338bc24328e853e3d08e3e356d339a8bc22418e2e3a156bf38a8e515aed00e3f956b70899f3d2cdcb222cd56b30618a8a2aa56af3359e2128dc9fe28d56ab37596a742696a3427907d57bd0923944ed300a90523b454e72e881320b582d205881ba029809e4feca764becb720e74f173fc8f1547bc2127ce4feb3948d663fa90a140bd05640b51e7688998a13399b1403d0ce40350833278d89418cbc2389906141bc9163ec506335a8dd23a390331e790752d1cb462d087f5406cb222e183163808b393facdd23f2d0864204fc73358e513efc9660b64fbb6719cf61329c6d3ecc48a1fd4fa74368f734218f713e1cf8642e4f9f2e58b220c18dfa2ce8f973d18e493d6cb220c18f593e4c7fe1f64f8b24a8eaa0094f8742f90953d2ce5a3898b222e18dfa3d24f632c88f5b37e8b393d5c95a0094f4f2b482353d2cb3a409902e42f905642590d24318e423a08d9e39e4f477d190953d0c11e042805d352ce023924cbf32f94e635295ee0ff83f63d04d4b5398cbe2a18d493d0d6ae20e93f93cfce5a1ab4f2f4338f953cadffa3e54f231e790913c2d0ce40c8b5d3bbce3238d8c2d3afd0da384d0864064cbf53996a632f8e1257b4eb738a9f29384c3fe0fe83f65ab92fa4fe8b9e3ad96be3aa8e113adce5a1ab90ca43390225ae8b86385cb2237e83be2ce4e132f48b1a5ad8d4633f96b2341cd2a3349ee932fd4e65a98d0632f96be35ec94e3aa8e9e353cb760f94cbf32f92fa10393fa0d68c3a3534cbf32f8d4f22b96a932fce5a2f08e2a30e89320d683ea4fe820a5a889163a190ca433909232f9f25352c8ba5ab4d075ab88ba5394cfb25983e532fcdfa5ae4cbb2e38cd23944bd72f0891e2f54c8f31a8475322cb7630ec9320f94c371fb8beb4278f9d2f9c94e3a7414b2598ea5051c14600b81492f7cd7a3608c2d2f5cd6a3a24a8724f849127dc1f20f8497b3f18fa511bc46e409479f43390c91e6cbc238b88ee3a1474f0f9888a0d983721df46af2f08e2e2468e8516fca062a045b342f90b9161ca3a14fd026140d0be3fa44fb25584930dc83e511bd0be434444f3278e99111d0563c842db0d683e5093c08a11341bf32f8cba) (ReplayFast.packedGroup 6 0x847cb060619ac9845cdda1d561133028ce942ee0a642e83e907dc1f6080805d841c16208c60872c1a085840ce7a062a0211decbfe1de60cf24c89ad82dcb6a2dc8a7d3eacc427c38faa12560a70d983e57e0c7961fb5f6f81889d560fc9020d4a1020ea8fa211183d95acc9320fa51e30d98c39322cc8a3a750cf02381ad2b1ca8a2b1509b15488853adc36e7db4e172c08a8a27f909920dcb022a291e27e046c308283e90d1cb860c5a0b90c2d6b20c28e1621393ce3808b8620d93b61b083460d493a230e93ba2f98d7a4f44be738aa0a51b0c84e38588364ed8e2a0c293ce3808b862108be64f48e4a4248f1a3cb879e82d93ba1b093a224c83ea82e8e5a7f487923a08e864f287f219482264eb46c320d884e4ed891a1ab87f63a38bb61218d5235a83da4eb81c21c4892e1b04be74f38e022e18eaa2f993a23ad8cd24f08b9a4f18bd22488b1a2c388a634a92824f293ba7c081ca3519bc283282353adceaa2f993a238a8e4e42490a23cb8fca3ad93ba24d8ea23a78d522d98bd22ba90ce4f14e170c28dfe5ac8836210830a60f8e16248838268e851a1e99ce9385d6b220d8842833830a60f8e15669ce020c399a560fc9a23aa983e380830e669a04338a8e2656559a72e59ff960fcb9656498be57a8dfe3968e4a7eb9092537879e7f48e825788d6a84395555acc8c60c2545b6478d6e610532b35a8d6660f515f8108e51385c92270a4d4f2e68b1a2a04be72538d4e2f9430b5ac8b86841a0ce213884220d89220c2915e5168dfa38a8e15459ce2a4ca515f0c18dfa70a4c3f2e68b1a2f4430b2e184c2557915e45993b237e8e2a70a8e4a0e0830a4259a3a7d185b2149850614685322cc9e3a7559cea7bd8c3e36e8c921148e7a3c98e623979045476cb864768b395acc8425ac903e845985e21394662e5957620d985266996bd5acc84255da106400a112334987a2e698822f48d2a5ac611341f90d6210a1166178836614a106844989224d8ea23a78d522d98bd22ba90ce620611338aa1123cf8932594611b2e58e2a7e1611721088ae55d56b32ba8b0e2c6988a5ac9361841c842841957684588ae61761172108eaa841989220d985221394662e5957662f89a284490d640f8e52669ccc2334987a8458b9a0fd840e594936230e8b1a669611704d840e4d861133968f3e3a19fd2594891662297da843c2260fa61073aa884e2108836841955e5169856842ce263e761072e18eaa213884238aa10637e8e5a392909616c8e7a6578d2a55b610751a8f9e55e61030d48eb5811c9c68114eb72408eb583fce2a82f60fb7e88ef183de0f616a85961709ab183de0f66a0859e71460f716285b669f563758d891e242965958dd63624397e158ee0f6241891a58e60f724488fe245967183cc0ae7f54a6b3c88e51292ca6a2928b79328cca63288b7983bcb0216160eb3d18b39839ce2638a9375838cb863809ff9837c9c62cd57f7246891e5fd60db37f9f1f3969f1e3a158bf3898e2a62f60d73898e2a51e60d300c8575833c84e2108335832c92e831c55222360c31588c2d82fcb8682ecdfa7fe60b72418eb582ccf225b460af23188a656a4c3738b8c351d0c34e38a96d2241874230dcc3643560ab38a8f9d829df1e5b460a381f8a710d0c92a81c43370d080360cd609f37e8e49826cb827e0603f80f9621825cd6a3a360931b88d6a374608f05a805d822c11a017608734a8aa9820c16615d607f0269fd50fccb760fc607b2429fc981dcce23398c2d3b5ced600a60731d6888981bc6aa364606b12187f1819c456818cfda3ce4d7735f8d7630b605f31c89ed816c21a0f860574038ac17ffcd66396879e7ff8e8a07088d20fb605335b8dcd813d0b639e60472cc9f7a2ac57634079f7a2cc506b34a8ac241a8aa9402d00a43755234768b31387ce663f0423b387952208e884a2319761810cfe24295f9f7e78fad80fc18680ecd2a6c860372db8a8180aca062b560273358e55808cbb22aa601f40f974a42c5fe734a9fe62a8601b1a79f4d805cb662dd839d804c9fe42b421f085821e017600f33796bd801cc827f5600329d89c22cd5fff1e7900e3968d663a08b522b2458727185862cd5ffb3e58b395e5d79639e5ff72af8ebe3a05ff32aa9fe72ec8e797f4ce5a7f0ce267f05fcb35a8e897f1ce5a3a05fc33598e817efce5a7eece263a05faf1ab8f227c95fab2c88a8229e89fa2708fde7d18b317cbcc627cb9f9b3038e0950bcd862b7436b0da942d5e7cb8a2c8834a2f18e2a7c990924258f0a7d189fa5e78b317e3c9fe2b0508702689e90ddc37642141fb07e9f397e2c0a606e5f8740f8e517e0c9c62cd8aa27ded00640a453f271853e2cd4edf2af8dc628acede422450328a85022a85f6f0d9805d5e9ce265e8ce5a3a1577734a8dcd50bc75e0bb4e1f50b8e1e50b97a20c19521586cf462cc4e1f5e88b8a37e8b3a7d19096548995e0fd97a65869f167c99775248c9223875f6b2a28ac17d9cc427c35f5f0d982ed)))) (q (q (q (ReplayFast.packedGroup 6 0x21b9d798b0c9be2de62bf06881a6017561b2e196197c8cb662dd8e3a7c862bb6b68b2e6984cf72fe8c0a33d62b70d582ed4bedc721719df12d8cb624be626f04c910e89b48e323788e18acca8229da2af3199fd5352cb8635262ab2c890397fad1a646b805d45ad16e45a805d65accd265a4feb2b18a2a3744e473898fe92fcdfea2fc4b433918b4239562a73898e8f3598e8e3af8ac58a8cb8633489c6586d61a3954e1f0ea8e1d853cb8637e8b3239589c2853627f2e1a27d8a7c35e045839d8a6c95e0f9629737e8b8638988fa7c762933898e6a3599ff58a3ce3a38c877d8a0cd2a3348b022a289fe3b762772718f9587ec2123618ae187acd662bc8dcd863ccd63349411238c8d62389665861c1828636133389a13183bcb8283b61772e5a025161cb82161453f2e0853d85cc8ee87a6073247a1f9427ce2e427563b0d983e1322c966322563758d8e7e58e5bbf256a07166acb965af4a0326d8a01118c40a118479b396879949cccb68615267346a175496c09685c424f107824d3b1c4363b152573798c1a3038d923a94f4b2f08f4947ac35a30e511739a88e25d94deb1d98de93e5cdfa3e58b3141bca8a41b50732a29071444c102897510f3048c0233b50ef34a8d2e47a500b43485b239e4d072bc900908bcc263008e0a341a2863078052304804a0f2911608b910e43b83fa46781ca6f08eaa495911143bd10e2f190ee49691123aa9f0234a9109496c3be8a052573628d666ef5117341911666a8d064439255445c9ba26f8c123008b9a2c38a7229d8cee04e9115443cdfa44383fa46b52573008c1233a8d2a8a19ee63348cd60c291d5341e2863418eaa498926a496925649c9266497ccd23898b8e29a9fd1496cc123078d8a3008cea34a925a497927e49d8cd23599ee1496cc263008e0a496526330789be3048b1689d8ad9496cd2a3008c1233a89ba3078d8a49689c63349e9d496d2624968dfa3599ef949ac9ba26f8c123008b9a2c68a7229d813633b4d073098c123008c3e3828cea00f805a014804a341926a4958cd237e9ef5341cd2a341925e8a2cdfa7c059ab46583fa44251e766a91e613684e671262873008c1e34e511346c83fa44462833d2910d89fcdfa5e5627b7af9e023699ec189dc2123638ad589ccd8e2b96263144847947fcd6e35991fd66ada2274f84ca734511766a911610090ed66ac3f60fe90e1415c4ea898905671084de66a626f26e89be89acba229f626710f85c6867493b24e89ad898c4ea6749c7a1329cfd897cafa28d8fef3fb8dd520dc9fe2e489c60c18b3614f902240388355e5d7962ce57772c19775871c16a346a1c582ccb9682c96bd1fccb9638a834e5af90923cb87f1896c0a6895cc727f562534e289024dd624f00b803208f624b10e8436224618b028a189891cbfa11e456f059856d890c0a211e623f202a23b32a84b188dcdde1d5623301ea21988bc10688acee63cd4d433028d41889c40652e622356495aa24195e9887c07a054a21b83e8455885ccaa12e621312e86b9883c0da03486b9879e1e65a1620b2439895881c0da12e620332d84b187fc0e612b61fb23e891a5f961f707893ad87cc0da12b55fb57e960e24496fd57ec91e24595f987bc8fa23b88e259660fb83e819187ac91a2419669876c0c287661e724098d1878ccb612d47533778751877c24206b61db3258495875d29e4bb83f64b15e833248495761c16a3664b5b22b97011faccb67d54647039823d185c6167799d6e1919e31185c6167a0861e7614617185863276e47e71fa8b5a1f961d305a868e15d61cf03b80e62b6606f3448cb62b4a06d872c07a7c361c71a78575870c9461b061bf35c8e8949ad26e49a805d86ecde21df615b023829a85648230ba88221df61b73448d39811cb82811607b39aa07986cc37224f83ed393ce2a3378e4d807cb8e334a01d15cc57215f816618245e33458c761788d4184bce2684b617719b8575666ca1633a596b33594fd5b9ccd25b944eb66684e213584ea65a599b85d84e6133999985de17665c61af00d81ad86ae1aa16285aa71761ab71e859675861a7346a081744dd126b385aa6a45d1317085b671e59eb6b79f1269a599f67a84e6133999d67add1213299e9868c3d6581619f867859e1709c61867dabe1659a95866c0320138331865c02e0118331864ddae1659cd9863d32654781865e25ab76ad9d821679ae56adc5a21739ab571bdc6e16a85ba7285c6f71b85c6777618b31d8479861c69212c537f31f8475060e18606381824df61874b0818a5686183028847185fc30a217617b19b8d1a15c61771369c3185cc51211c616f013833d85ace02476616731d84755abce265ab6163088821a017615f029a15b05881ad855c16606b615310c842e14d614f330a0b5852cc123078d91851cbfa36461432ea8abd480c43a10d8886480613f2ec8abd84ed03e32e500b2a28d662aa900a3a0613737889f184cce5a84bce4a84acf223a0612700b81ad848c1ae) (ReplayFast.packedGroup 6 0x2c681323ab884a1eea462222a24a258a3e61cb518b8de884a5cb518791280ce2e78e5626283ca212918630f8b1a04ca29e8058b623538a768ac8c6600c80a60b18eae33b8c9e80a8ea6258823d461c3fe91980ce395884a903a44a21a878a2f1a1f665aa37a8048e2a23a8352461950257195da2e38cba2c8915e42489fa27f8f2e57587f62c5a1fa122954d461ce2a34aa39a461918a5738b222e18dfa90d8f963e190ab45790aa2738e62397897a2fc82de1fb639b2e3a399912e4660ffa44a0bca46a38aa0be22795a991ac89e55f637b8048e2a82f95ce5768b8e3348b028de64632e78b1a04ca2b20b594e628381a245aa0fe7fa644b0ff80ce2e78e5626283ca212a44a30f8b1a04ca29e8058b623538a768ac8c6600c80a60b582c63ab8cee327a02a3a9867e08f644b22795a256aa1ee567640f2e783fe1b2972e2c6813253982d62d881a68ac572f8048e2a5cb86f653f950a89dcb8e89d6013804958987de44a90395dd803cb8e8034bb72e18dfa65940cf91984060ff8e564f493b60d488ea38a84060ff878a2f193c634aa4624f38b8637ea1ee3e199662ed88b642490964ea8f1a3cb9f4691783da1fd87ee87d80cd919ce5620c84060ff8e564f49bbe918c89e4ee454f192854d891c0a205985de8918575917c962831645b300805d915cc4211564531bd95098f9c3260caa2b218b855e8f9644f2709619426c962426609f2e1a09d912c3fe57a64473168455910c952426643738a996632e8dfa573601390d95912f7caee804496f2f7896d90fccde2d04e5739583fe22c956d3b4cafa37441d70758ed190ecb8e33489fe2c8915d5cbc6f65404acb3358cd25cb4a2b3748a2a2b253fb2279561395d3fa39583fe37e88b28a89569903cb86565a40e574643787b9585395ce560ff840622c93b1395ce564fec3fe22c9575395cba22e18dfa10283fe8a588b24ae957a2c68132395955e38aa0ba3e582f227093f9395cba20d8883e38e99b2395643304c870e8af82d5395d4ee55c8d2a2bc8e558decd2a8b8620b334a37942cc91a8824e872718e85395c6f63358e5540ac9c633490b1401ccd65c14e872e18b31395d6aa3954aa7408902a1e790062a98e8590bce3a2568ea542ccb8e42c4b132818b128ac64172a281ca90555232e1952190ae0323bc64270708ad942ccb3240a9f463fc909642c64233358b41407caf6407641f23e97a5906c6e251364172bd8ac1904ccd266a640f38aa275200c8022de640b2e68a062c38a75901c45a218462f26f862d2abce7a2ec8aad8f0cdfe8f05ff33ff85b27fc64032c186e28bc63ff8ac80a629d60a32c38a062e6a0a28b9496f38e896e3a963fb3348dd58fdc9c2026961a330a2e5062cb060624b4b2d290398fcd03a3c763ef34a8a8a81363eb0709f3933acc5e33a63e71ee88918f8ce363a963df2bc81e28ba5f873718ede41f8b527e163db2d096a637163d72a2900e3f08b4a42b4e0f3018c2a38363d378a82626ed63cf2dea32e38fa35b2fda3598f2cc123098e3e8b063c73008c1233a63c337e989189ccc1226f8c1e89c63bf3018c1633b5ffb2e19ff92a9cbb22a963bb2f183aa3998a918edc5da35163b30348229801c0b280163af345857d8eaccde83ace2639a890e4326027380830e83aa0251cacbfa1ca63a71f2a3a302a847d8e7ccd68b84a6f29b8cfd7d4c6967d4639b2c0a2e129ace265d98cd629a6383334a3818e5c4ae12c80ea06f639378a85aa738638f79d83d66ea638b10b843617e638708084a21ae63831b890618dfccd6375637b33597315b9ccd65b963770b987ba1df63732e18f618dbcc5e8d69fed8dad31610094198d9cc7611f63633458d398d7cc5e33aa35b3028d398d5ce767ba6253894890e24693698d4c0d204f6337396a335250ceaa009c942009634f17d8d455bfce2a38996fd8d2cbfa3068e09890cc7e17aa2418d1cc7a8d0c0a67f5633f8cb8c998ceccfe7ba604f3998e1e813633740297a58ccc5f2351632f2ff8c1a34e5b9f6e783d679a4e1f2f18e1d3e1cf86392632b157888d8c9cc7e11f60db389a0d981ae06a1ad4c9b31b8e092fcc7ee1fd87563268bf18c8c2de1d5631f0848add8c6c5521ad631733789c65864f0f24d8ea1280cd5284c40cf2c88b3a2cc8f0a0b789d20338c9a0c68f0e280631317f81b18c3cdfa37f98515abc90e5ab630b24d8e9d062cd360628aa98aacc7283c4a9316c9f462e18dfa2cc8a928aa630731f8e0d8c0c8861ff86b58bfe1b63a94a932a48e79840c5b23ff8d3684062fb3308a818bdccc229e61ef37ea2a1237c8ea2379899238e1ee23896718bccd6e8ba8a2a37362ef2c18d6e8ba8a2a5dd62eb35b8ac58b9cb9a2c385bd8b8d6aa39462df41d907a1e78ffe8088e85822e0762e68b0e2818a722a0809a82262db2e389c638095218b5ce423e1cf8639e62d371f859675962cf76c859673862cb38a8e2662b62c737f8dfa61c5e3f6d285966da5d7b75e9d8221d9e3d75ec872)) (q (ReplayFast.packedGroup 6 0x11f60df31a847d784e0de7888daa78460df36c8dae7b2606b0ea835224083d91f5c7d68e8601302f806609181056a0e0126a0604f052a1c6223465f122865d0f1c0760f18191809c7ce8c96023138a1c9125c0c61898495804c5aa17185c26b45a8380485ba1739a81804dc7e16d9a951fdce2e1fd600b0d683e1800c13a8b95fab38a8fb1117c76a1ff805e11785355d5c20e2b68b720f8574f0d683ed5d1c03600b877e30384b95d0d31a1039511584d7425d6975658495123d2823a0c19f3650757435d5975237ea2a25d38c3e3aa951208e8cbe104941d584cdfa2e180ce22796125d184fa5d099663c8879932fc23a03396125d48d2a5d58dfa32f909616c889e39e97463968fbe5d64cbf37e8b86659a4225d0883e32f5f375d58dfa2e1883a5d09f3658491ea2f997457cdc91a8cd8d2a5d45e6f85f8859238caf28ba48df23788e1393cb8e3935c0b2e0a0dd6dfcba28a757832bb97811d3c2ea1d348372bc8835692c7c68025a0b79b9e6a3679e65619c9623a9579f180a36617e427369282726df57973968e8932bccae38f50bf27190bd5cbcb6a20955c73348dc5462ce026594fd33c48fd1461c6e25dd4e4337e8e41449ce024069f464258b41447da0a72e84ca74a50cb2e18b2238a8cd63f7915e42589fa7d1a001418c6d641850c77cd83d9426cca233b502b39a8f19409ccc23714fdf33596bd3d8c3560c9839d3d1cd6656e4baf2c08e163598a8a27f90167fd8bae40d4f1f56489c65624f1b38990c93b7c0aa11c4e9302d84551acc5521ac48df23e88dd35fc75a9104a8f134a1d928bc71e0b4437b55e830e57a42eb10e843622140cb40a80ce2f180ca52598f62c88dfa2e182ea6388cd20de98a20d48e2a39090923c6879e3c28f3e27e89fe63e98f22c5a1fa60689122b695b607083a20f6437b37e883e5c795b620c986a4068f4690f42eb37e8a8e56d98a220f88325c78e9261a40cb03380ca0ba837a37e8d7e8a88a2d35fcdfa2e78b1a04c8a8e5608d2a3b78b628be8d7d3b7d2120bca27e399989646188ca8f9823935fcb629138a752a3c1322c68b862c88b9e2f1835238a918928bc37a0ba80ce56c8a8e627437b0ba80ca03395be62a8a2e63a837a35f884a5c94d7f2c08cd234a8e2a0d4a00e8e6909242888ae1b286e61b58f2e1e78fca633823a6088f3e37185526418d5242689621cfa06928bc0ce56f837a032884a30f8eae03281322c680ce0ba98aa56f8b9e5c98cd628b8b3e3b798fe80aa2e69028d7e3198ced3b7c13234a924a4938af22a28ede35b98223c7832a0c9a2b2283a43223282393c7c1320e7a29e2d8835629d8a828aca4328db80a608e818e6bf4a2f3358d2a38a96be42488ae3cb98ce3ec982247ba45e63f823a2bc86e68b842eb0baa1ee28b42eb0328b9e20f80ce28b8f1e3ab8c3e2f495b263b971a2ba8d2a3898cd60ba4f1f2e18dfa2e7883e0d88e3a3c78b1a04c88320e799b20bc8f627d190962d08cc229e80ae0cf82e63f788ae4098cd65c0502738e895a3a9882667988953f7ccd653e4f1f37e95b25c688326198e934068f469084a2f03280ce56f88320dec8c661c420727f8aee28b40cb40a80ce2f1912644793be5278dfa2e18d2a8a8949230f8b9a2c68eae4318f1e51c835238a80ca51f82065268af20ba8cc23359faa04d940d0bacb8637e8e428b590963ff9f4680883c63d842072c68b9a0f28a067ce8ad60818e963a499b20de82ea2224f1f033902a5278dfa8a8949230f8eae34a8b22448912a3c7949a2a2a04e6ef947d3c7ce3a2c68b9a28181fa66c8376048a3f629d4a8f38a9025032ce2a0d48dfa8a88d2a2e18b220e88bc6399a3ba240a04e5e5a2d63c78fde0f68a8e2a282fa0c48cc60328ed5462dfaa3308e4254890922708f0a27e8a75039c6be03984b93ecc3522448fb1461c8c661250c7231946140bcafa27f81e23c5cd6e28a43870e18f1628d502b0fd80ce56f8dfa56d902a30f8eae40b837e37e95b640a8b1a2e68b96431956624883360c3a02670294fa2bc813656e8b128fda409431d59a37e95b640a8b1a2e68dfa0df9bbe560979e04d886140bcdfa56d902a2e68d2a2c88b96399a3ba8138e7a4258a8a431a17639295ba40b94fa38899b204da14d43ace5a389a2d540ad02a2c095b1439c45a1c7860940ad02a56c50ab2e58e2a4574e57116855217f446f5e9846e8dc48eb3ab8c3d033c3fe10280ce23aa2964b548eb033a41e4358bea40f90d27d184060ff8e5623a90aa0bc832a0c9a37222d953220c95920d490e62129509439d592803905a57395561c3a46142ae41e435903e389884a20ca09e2e7a41e4358bea40f88fa389959246991ae54283521fb905a22da00e1cf955654c95ce2c6a29e8ada43123ae2964f340cf0ff840a395a46603391864af835223a8bc64af8e2a43990ea1e292ce34a92d62128b222e18dfa82f92ae6598f963e1889e33590a9461c0ce2e7a4660ff8e56262a44a46182f20ca83264628c3e) (ReplayFast.packedGroup 6 0x389943e06d928a0618b063419afe2c3943950fce263968d2a5be943e50e8f4a0ee8d051accd4635e8b961ac8b1a5be8a868708cbe36595165f2977e0c18e2a82e551734aa10a35a97c62bc9ecd1acc40e4cf88c64c7a10a1ac542b3e193da50d8d7a5f0942a7f49fbe5ee8d5235a8b0e5ad8cbd50ad0d27d18f5a5ef4f8754a93da4ea8d2a35e95363968b96389953237e8f854f6d3da52e952a4ea942a4ac8c3e3aa953254d8dfa3d28d2a3969fae8cd9516546890e0d0951d50ac4024ea53db84393da838943630f8eaa50f94423d28dfa34a831622ba336508942a2468342509610f10383f64b8a10e30f8eaa58b610f842962982dd432549a0b6549a10e5878d7a5be97b65eb9fd24349f463d697b182dc40e4cb551782d951588acb163f6621b0d39059885c1627c257832719781818c0ae27a55178189515876c3960e28b7986fe1fe0fa616b38aa16986cc40e24a45870408306161619f0fe892985ac31685a60b70c0a0b5843c3f654960e30fe928982dc3065da60af10692b1819cd725d660630c3830254c5fcb19ea1e10c7cb2e31282de34d831d07bc08607b5f7f14983922195f37025a2617c7c8ba5775c9740fa421724c70617e5a136848a227a45bff2c3a0296fecc5a276a062093575b5d69c096f4c20a25a5bc73ad8b796dfce6a3a244ef12284ed2d1cbea2d15a6337e8e267c75a5b25782d95d6d0224038bdd5d5c1c20fa575301081ad1d4c7961d4501f061901d5d0c35a5d556132db8a75544cad2365541f31f9a4a221509b31a90991f5cc7e1f5539f53d950e53a891e24594b613e94f14e6c9662234c4709b8ecd2f8cc467f79f7e2f883394e4d39270f84da447539310f84e6447538712ca2028f84e472bf8e453c5c1ce3c553736b6826e67740b702d83194d8c256092993d4d3c26e6744c4f0d7908d172c15209285ca313a219350cbf6350531b37e892921fd95a09b9a451f8cdfa37f965118dc87e18d87e25f85313293814132fccbe50796125d04cbf584931a5d48d4654481b632f8d2a0619b227cd8eaa5d652f3083a1b14b5e3567bd49d7022a0662754c8f1458c8d4a8e32a01750df142a21542bcd662bf8e5a5dd90763a0d00e1e790ae322cb523a0492b1ac936223192d51acd38669893921ac89364e790de4a8892a4dc834e24c92f224b934e2f590d62fa905a6f146b369893920c2939a20a86b26f492f11acd3124dc934e12286b24e19a624e483e63228b6a4e789166df539b69893921ac938626b9bd24bc83ea19a888d4cecd523c350df69888464e446b34b59a5a4dc9a624e493864e691ea4bc8eaa4e78f3e43784464358bea246835238a83a20f681c2232933a6fe93123ec87f64d3848624b870a1ac539b4a89bfe4e65bc70c293114e6da624e48eaa4e78e5a69693722e58e2a3948f1a424891a245879e4bc934e7f4984e4e65a5b6f192a24e19a5a13e92f16ffdbfa33593116feda620c293916f4da624e492d60fd88464a853874e188ae4b55bc7698883a4e45b7f8e59d2169fce5a7f25a6322e92d5697c0ee12d43f30fc8ea5696c3f64b5588b1d6889540ac90a40a504b29589e53f6cb9e2f44a4b2928cfd03acb6a20580e93f5cc668d04f1317190493b2c15a3accd0a15240eb00384ba03a8b79166c59a41249df0fe95b11bcc04200c81410c8c3be0c883c269643230f09a621319a5d05fc17e1e987aa1e39bf905fc17e1e487ae724417f6f187966f4417b010803204f417786785ce1689a7d00ac7b22cb841e31489b205e845605d802a3b28fda3c486f2063832105dc17605f89de0c8417b2cb89b23c98f323cd8eb23c48fd60c8817a1bc585701ca22a04141eb057876e07a8f023d95853857a15a29d584f251a10d3afcebe86f583f34a86de8bc57570aa83e12d3c22625a43b734a8a8a3598e5a2f089fe3859ff64048b4e3ff903a0ed8aa95becb165d54fd30d781fe0f84e8f2bc8e8d0c7c31e277cfd2277431b0b783195bad6ea6f5879272556eb1e9878e6ff50cb014803e06c4ebb36b8dba7bf4c1700ca295240cc3e240884e89b8846305872226881322c682d622281a63ae983d240c84e89b8c161c8a27e06996ea60f82f25be8c3e213a26e20e884626890ba43281322e88b122c68eaa0b481c224098523d29855240e1da82f965261798926228902593caf28a950cb04c8ba2593984e6208b1a2f1835243256fb305884e89ba27e60f82f25be8c3d60fc1322e89b7e0e783568af56fb20e8eaa82ba0e23898e2a81088ae62656eb2e88132211883a2138b1a2f482d28ac8eaa26881c22d882da0bc96fa5bb8f4a5ba56fb5bea2b65c456fb82da2b660f96f98add6fe838629f8db860981ae06a2a2a3f18a5c16a5e760b75bf960a83895f5305c1322e88c06305803a015884e7f5884682d833e0e760b704c8cee82d622b88a824d89fc1321c88b1a0b5624b80b847e31a8a7d87eccd68f661f703684bd876ce2638a9855872c6d673d617f430903e827614f10ba45a))) (q (q (ReplayFast.packedGroup 6 0x16833279b804a30484be8f1884246e91d6453916e456848a74f51bb8f1884247583be703511747091ce262901a26e803e3078c260168c123008e0a3628eae0cc91be4458d6644ddf0646e9eb9445d11644d51cf43c8b7e2dd8c1e30489663a983ea364a45e8134b7f43c8cfa43ca3ca2df91ce30e83e649392522349a61473d0f28f28b7e47083e6234898a46f803e01680520129a6244d84127fa51c343c835a473920e2e791c1483d0f23ef91cf43c919e473927a48951cf0d68b9e8b08c263048d7a20e8e3d472ce2a0d38f09470c4fa8f251bf494920e46c51bb2cb9c2546dc14a451cb7633e50f343c91ba22e914543cd1ca451919e46d901a00f8c1e309805230091c2473907246f926a43c81ae0618d3a49d8e0a37e9b1d473cd524cd8d6647353373aa8f0d49ec8ba45d41df41da1e9075c1de075527734a91c128dccda28d51af39a9fc1467d01a46792762ef91ae0e9927a49f944249b527b35e822e47252774678b224068e6637e88ae49e8d7a49da3ee451527b37e8b8640691b2359a12d49dcd7a08b91c1475ccd233591d5491dd6a16a9c6548add5e16a9c59485c51e8e9519f227919d42ac34e42a520f104914144ad12a44151c737e924d44ad12a1039181467c8ae4604177899817544ccd6641c511710491ad406d336491901a44c8412467501b46791c6467942a48592764cf927a4cd924613e922a44590d27d1901a20c920d50acb9e0d6933e1f7a3c94cfd336491933e0d68cfa22792294cfd19e471d33649183fe4715337467933e44c933650a921613e83f6471542b4cf943a44c533f21188c648353374cd920e50a919e4cf921650ece2a3e7927550ac84644c533f4cd882a48353372299229195d90235b982518cc6321959b8d4ccc6767d5507327f89c641c4a2f04d8a2d4cbcc7e69253231749f35253c51a80948a32288e6624f894625393225fe984260e8e2a37e8d2a4c9e17e39e53232288946234932222b8dfa8cd8d2a553532322b95554bfcb823348e41228c9a224c893e25197e2253981238b88a24d188d260392fe2f495422ba8e5a5e898064348d2a0618ffe3418ab260289c62c398014bfcb9e512840e5504e8b3a292fd4b8c162849a1052b0d54a55389c6555420727f89c62a282065ae8ac13a2d3fe10394e9228d6fa228893224f894625388d24c897e25fe97f239a8d664b88e894c8c8a2251894e234932638a8f9e6108e2a3e78b962348e5a3c68cd24c853275568b9669895554b8d0d6436903e38489a230f93264b897ee90498294c9d7f2904982d4b8cb9638597ea3f7830a5b348a325188a224c944a22b93ad228c84624c894622897d22319541228d2e224f894625388d222897fa5f3953e0c5846d228d2e2251894e2348b862289a625f748a3251894e228955a4b88b865b48f2246253232688c3e60c52e325188465f688c655552b31088c963b6477b1de847d1fdcbea1fd528b0f083be69a4e830f09ae932fcd663a04acf27f8afa359a13e7ee4a932b38d9523ac976082974d1acd28a1ac93262a4823a23a841610294ba3ef84fa69695365468cbe1b6952a4278d6a4368fca5dd48eb2a4823a23a83fe03292b123aca924b88fbe0b6a00a13e88d207088ea4cc933e4c88e2e3a393362c38eae3f648eb3ef88e94b8c23a22e94b92a4d1ea2a4932e50c92e14cbd1ea2a4962234a82422c194ba06d942a4cb8eaa58993da58b4a932f1943250e92b24cc83a250f8eaa4cf8e5a51093362c3892a80a8a9235490d27ef54433968e262bc8a8a7f48d662d29ff550fd43250e933234a92b206d8d460f09b2150ed43206d8d460fe952a2c18d2a4cb952e4f695363aa884654c89228a2532f3518b0e2818fda6bf827a2b6a02a781a1c6269888d4c9d28a1ac93264cb53db396943d4c9cd464f6932650e952a54795362c18d2a399943e54b8b0e28195322b6a02a8718dfa8cd8872765543f34a8b062a28d6642b8e8209e8ffa2aa543b4f6932650c81b635188ae5e4978a8618d2a3968b0620e9afe5dc8b0e38b8d065e353274c994332c68c3e26a94e54f6ceaa35e8c3e3f681b62c389424f693274c988ae4ac53db50a93da547542b35183fa80f53db54a94ba54c952e5468e662f181ca0ea8b2281a532f08e93da22e82394a2c6b2549928a08e942a5ed97aa10594324cb4b4b2d290d150cce26032961e0b6a00a5be88d20708e8e5eb542b1ac95264a2823a033961e3ef94294a2c6b2549928a58791ea50ac8ae5e1528b1ac928a5ed8eaa5ec8dfa5ea8d4634a9f0221189214a2c6b25ea8d2a5ec8dfa8cd883a24697791acd28a50c86b208e841254953ab0899f294a2c6b208e928a22e93a94a2c6b208e841208ea22608e8d4654a8d2a4a28bca10692b254c96fa50a952e7c58af25468dfa38a9ffa218838204d9a0d50ad53634a823a5be952e2bc8d667b38d967cc93db227951d4a2cc3e82b46b31aca0b53e1dfbe4368e125d58ac51accf8650a8d464f68d7a34a86b25108e5a) (ReplayFast.packedGroup 6 0x5fe89291abd7e263d97ea52a8b9e2f186ae6468eaa2f48c3e2508aea2c5990a62c99160d49802405907e2ea97be34b88aa571933a6354bab64289fe38a8cd22e387224578baa64b99222afa35e3699935600d90a38aa1391abd5da5f898f65fa94aa1ab883a62c46af39686ae435903e23297be240990a803884e5cd57fb0fe95d95fcc40e57657ef63d841257657eb0fd95d95f2d7ca63d57e30ff95d95f3c20a0f857cb22e95d9105c92a10595d95f1c40e0fd892a5be969d5f0deca8d79ed55eed7ba17185ce6a457bb6c285c273357b73968e2e0d4891a1ab90d243585b22fa9f8239e4a372e4810228d4b4b46b8a8a2d2a2915ecc9aa0b557af35ba281587cb9e58757934fe97915eac77e05f57a3028a0dd494cdfe494543b10e842e05f43030c0943a4ef579361688ae55957870b4808e0b344df78e9cea1379a3948ad22a16597855e3c4ba5e2c02e01081b95e1d22a1629c755dec9be2b5822d5dad76a5de858a16e9c615dedc7e1689c515dac5aa171a2d15d5c76222256db05996d915ec16615e5713270a2f55bcc91e54e522f48b858a16e85b66af562301396215b6c08e06e56cf714863e70c56c71379e215b0c03a015833d5aec04600b833d5adc21e0fa4ab32c089c62ac562f58b97d224197cd58bc90a2459845588c03606e55fb00ca16d0cbc0920cb55f72a2a099096c6ca0a3825a09c54132fd9f994f5cc6a33b4d833608e366195317487858e4c1cd96487a0a14a1c92a3d2931543dc04e86b4e833039f951c6d30253b83fa57d421b26a8e82086899e1c287221c6928679b89424c193d65bb88a643d84fa5c553d7242891e4f5960a13e97114f5cdfa2e1933f35aa1314c1d3fe5b096da5b592df0c38f494a1c83a3f682da3a28e9e3a88e3638c962243ec88e2229f4e1df9f122c3804600d81428054e831c687222678e8220e84923bd50f78da960d3a0c9aa267821a1c68922588888e7a285d21759ca63a087aa53b421b1c8871a211821a3bdcef64b793d53bdcef64b792853bdc40258b4e8b57e933e5b1421b5ad871a1c8870a26a899e211882a5bf821a4ff94065068d6a245909e7a190d6365903e32e941228193a60fa8b9a2c398523a0421b20a871a5ad87221c289aa26788462e58e8a086840e53c950e2459a62542421b82990f643e93164ab930635a89163a09e8636583be0fa821a0888ef670056b735e871a1c888465ad92df4b784020fd92ad4b7d2de10394b55add28635e93d658bc3fa4e956274c5840e543562358894ee22b96dd588c8a65bc94f638a8dfe5c483167fe561f0d6839d57cdfc640c8dc554dccd22c28dd154bc96622247c71f1a325549c16a08c551f31084e67c34547343863e151480f2038b79546c3f654e451731a851633b55172c5a31d539c68e0b054170c2941510cc43210d86b50c0c3160c0949d52ee1d610383fa4fb543f3ca9fa950ec30e56f542b00d81414fec8ba4fe4efb34a952901dc0760f583ba3be533f5b6891a57c504b3199049421ca5a421533738a8f9549fca1633f4497135849549ece963655277135a42a125526f1899f912a3cc5611544d32a3862a1349f91125cc921255263026a2552a3c62a2a3525337e976948ccd12364522f48b85ce1689ab148bdad21679d65489df1e63e521f2fd8bfa36345bf7559ef61369a3904ecba204e85bd290cd8e0188a412f6cbda152516b285a05d13fc4fe45a521b8ae9ac547ecdfa3a1510722882d9440d10247e86e244151031b786fe44040eb2dd80e907ac64a07a402b0208029172c07a1724c170588c15390cb8639050bf2c090bd462c6e2462516f022916d3e1c58a3e1520f0229bf916bc5ae80851ff0a8a15d3c4c7a63c441ef31481ed475c50a88f51cf89c822d470d26208b494f025894d46fc5f68624bf31a39f56302a1d12d5cb562fc4baf2f08bad0e1cb920e150bf2e190bd46ecbbe8f551b3254a301467caf28bc518b073a2ed3facaf23fa4f972e18f95460c1ce90051772e1918942cc8fa42c516f3169f6e093516b0369fc9261deea73984e668d497f02a87ca11c47eb25f88a226146ab1aa87e9456d15a45a9c761359cb945ac4ce1319e01456dd2a73e84e270f514f05a83e944bc47611c8bfa00c8579446cba2049839d3bec24a05480c606481e63be8ee9445c69e76150f302aa0a60b6832d438cdfa5a04f871878d0e21d8541395c8f669f4b7f1c18e550fcc97636182260fc422f2df8f8608b83fe0fe80ca441501b24b871626b4f8708b91820338b7d304df027ad8b2e708422f08b8b7f2df919e43c91c2304923245d911a842922d304d1764468d7a10492252dfd0f213e901a43c91c22df8c1235e893244591424388f8644b511700f805a014804a445921e45aa10a48651172e5803e0168052012911646c9fea359912b37ea131445ce2a3e7927e49b892a3e1cd662bd8f85304cb7e44591c244a4b7f445901a43c91c22df8b7649a9f32852814a47f8c1248fa28248d4c137cc803e)) (q (ReplayFast.packedGroup 6 0x104d6fa30f98fe63a97ae10543ff0638a2a0ff8412227948928ad49e22b8a2a63343ff13e83fd28ae1b20328ba90d2c34a5a043ff10483fe4fc43ab27f8f150d2c3f6527418f0ea834a1058d2a0638a2a53791ea35e95ea888a33637f915d28ac34a1058d2a0638a2a20e884656495762488dfe5ed95ea24d8eaa22389ae8ed9f0128ac34a06395aa21188a655d49cb04c8b110f3c48a747434b0ea83ce0c2818e21189ca24a834a47a841628b8a2a2ca4a2f105830a0638846272892a0618a2e26a870a5ab4a2f0d2892e105818e47a89ca34aa0c628b49cb063834a0758cfe24891ea1058d2a62fa20a2e489ca231965261e97da6248b025fd90612e4d1ea24b8b928318d452e4dee679ca3c21f8891a8c34a2b2c18d2a62f8cd60fe969e28a95f12cac3fa5824b2785585fd28bc41624a818635181b60fe9ad21bb9629272cd2a5ce96d65cc8d6a2c095f10f3c3aa06388463aa834a0c289360638e9e3c38e3238d8fda0f390fa26b866e22343cf0638fda0d28b1640697c90eac83a06343878b797750d2c18e22b88c640543431b59e21075c90250c418f06381d635e95ea105834a5ac84fa070959238b83425558d6a42789164368e8e3f295e25be83850d2c18e0758d7a57a841656a83425558d6a81e90d64368bea3848fca22a88a654c95760d2838746189290d2c18e0758d7a57a93ce10596fa20a95e256488e2385a21a07095ce5428b1a28b434306381d635e95ea105834224a93da61395e10d0e1c2075c18e537933a06381d656a94de4f383421c58726555950a5f895ea396891e2e58a690d0c18e1058d2a4f394aa57a834a5738b1a0e195562478bd68cd90d64368dfe40f8e1255da3de0d095e2564a02a66a8cc24c14387063834a5738b1a52a95ea1058d2a2f1892e47ba0ca5788d462bc94420f39e690d2c18e52a95ea1058d2a4f3834a2c083865558d6a2f590da3f295c50e1c4160638b024f38b9252a95ea34a8cd23898bae57c95e23549515075c18e537933a06394de0ea84162f181d630f8eaa57a890e51090c68fa95e1075c41606395ce2c093ce2e48d2a07595e22c58cd254497c1075c9fe1058a8a2c0818e4f38b9234a83aa399834a46a91a20c2950a0408a363368fe60e185024038e1e46e80862729f8e2c98b2a3558d5e07543af00b9751063c4164ca892a06183ae06384fa35e8b0650594b251d8d2a3968e2e34194ae61394521b88d6a245a2de373541786c932b0eb818e5ac81c213e8d7a10596fa870932a52c947652b9692514532b0eb818e5058d7a87096fa4ca91c224c83e62dc8b6a5ac81c213e84162f282ea42e945a519812229d80a65ec546751998ba6438d2a38b8b025d054672bc8ac5516d32a5ef991e34a81222e58a8a2bc9f863308d4d2b1cac638490da7ef541724c83e62da96b22f482ae833532b4ca9459063c3ae06393f286793f2529945259094b22f590d62fa88c6519882a51d9faa50556431058d2a3aa94aa30f87221c9a18e351a339529c71652a94b224ba0c64fc83a22f18416351964252991ee59b564334a8b020ed94ae2c582126e754ab3aa97351d0cb0e2f4418f86c83ae5f197e210583f65a78d2a39694aa2e58e260d0966206396422458f1a3358741063d68a24b91ee831969a1ac818e34157e33aa97e15f1c4165fa8eaa0fd969e3898cd20ed8d2a2c095f25a68d525458a295efd7c65ef57eb28583ae10597e20fd969e34a83b62c0969a2c58cd25f043b72bc83b55f8c9368c28f0e2d98e362f48b165cd87165f2df4e223573724d89ad0ebc3ae5cd566f51094ad0ebd66e5f2a1b23968bc210596fa22b98da3898d2a51083ae34157cb35e88ae63757bf64798425eb99115d0ccd257c566f59b973722b948959bc3f622b966d5abc41635181b680e5693245964d52ad4aa594533b4ce8929544ceaa83a95e93c5c6e23c550c74f394de544834a0ea90c5576cb0a8e055135ab95e952ac8c6537533b10083fa4f3494725189ad457c84655d5017211985d2eac4fa5a04a2b35a964124fcae608b47430c296091abc5524e6441710586ae3aa97c91abc74263d95da23198821ab882a62c46af646893e52a86ae5a48a2a241891663598362a1df3286c4a2b24f94aa1d098f664688c66208b963968f1a335901524fc74263d86ae28a96911d0c4162628ead105c41652a97ee10594aa1ab969235e991a1d08bd22da8b9a30e990a2a198d6334a0b262c47431ab969210594aa1d0983622883ea0828ba91d0c6ae5a48d7a646841652a933a5ac83ea635893e81e98b243587422fa915d4cec6ae5a48d7a6468d6a18395124ce98d613e893262c89167a1533b1ab969235e991a35a860e544841652aa07a24290d67a18bea24f98b21d0915f8869882405c8425cd44171ab9692576841628ad1ea22b98d5105c6ae5a4835a0f881c23f68aea2e798f610596fa30f974208282ae645990a0e7983627f8d6e81886de28a9dfe28899e1105c41663d4bab5fc89291abc6ae) (ReplayFast.packedGroup 3 0xd68a2e6418eae3f682da0f8841623481c259398fe5be82262c3892a60895da63a4a2f0d2818e10496823ef8a2d28ac9760b6441306380ca86743ff39a8bc22d2434b22e818e52783fe62a834a6418eae0fd968228a982235a909e10490da24a8fca1b897761054a2b06398aa86c83f65a08a2a7cc98cd28ae0b23348c3e63a434b06383fe62a949e2c4834a2a1982286c89662e5924e49296fa1048cfa46d90ba63f8b6a2dc8d5228a84162f298ea34a8a8a2bc81228be9f850d2c18e0d24b130638a2f22b98cd28acbbe38a8cd22be8cba27f909242a900e85046c325d86c1))))) (ReplayFast.packedGroup 0 0x34b0d2818e1049682))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(2,14317174956040),(3,26757124263),(5,23124581002),(6,14315832778760),(8,14311925769224),(9,34426684087),(10,2110114892727458310),(24,17486885510315),(29,1136528616110431757),(45,5280051859084552708),(50,50405919),(51,33311),(57,1126048027642842841698471),(58,30914203287),(78,8177095811617433),(81,13766483845257),(82,17556546614943),(93,16240656586797),(94,11565311006345),(95,16791486146613),(96,12801165253133),(98,22825220463121),(99,98900),(102,31869461163),(106,63820456),(109,45162637),(111,31061003926),(117,27028435601),(119,14504703190407728),(122,2002345645007969798),(123,22280832846357),(125,3500961728144154244),(126,27835835019),(129,813190783305485917192),(134,25950509608),(135,3500961729889246852),(139,105667),(141,14179607584911),(142,25814925356),(147,20075359784997),(150,7328126363509257),(156,1921636923615767436297),(182,49888921),(186,49903267),(192,13214557432341),(194,98985),(198,4973807084423358980),(199,553523470874360902855172),(200,3176386033330704925),(203,12389946041481),(205,47263893),(206,10492233063878159),(208,9023165822950953),(209,15860001309),(210,22052893),(218,24609368211),(221,6838365632402564),(222,8949216935162389),(225,307625413946393571060883980),(234,3664682877738513),(235,37821063),(237,8737996968477),(241,9432438199556618),(243,2253931361294928862761),(246,10066995192540174),(252,34279874207),(255,4473923436836378),(261,43084),(268,16380783058595),(272,64346804),(273,219935),(274,10280715588489253),(275,34426704615),(276,10280715587439108),(277,10280715588487684),(279,147288082998199736810670832291974),(280,25809665553),(281,64326293),(283,17067965460),(284,12392635386500),(285,15692245061797),(286,15691170269828),(287,15692244011652),(288,15692245060228),(291,10347922430381574),(292,49901215),(293,20217631886863),(294,204605),(295,10351222040579590),(299,12530342776454),(300,15829952975015),(301,15828877659782),(302,15829951401606),(303,15829952974470),(308,2001853407536357385),(311,4620283121892386857),(314,6203878968185385),(315,5334200404125435912),(318,49114783),(319,32124522121),(320,510976398928874532277316),(325,31333114533),(335,1876493624525753364),(336,10492234943715371),(337,10492576661261834),(338,10492234943190538),(339,5372203513187933706),(347,12805221734029),(348,4259643996797228708),(349,16103756617354),(350,16105367230093),(351,16105367754378),(353,960764735757178124825),(355,32139233448),(356,31871060013),(358,10281334063516181),(363,10281065629633037),(364,213885),(367,4620286970451519529),(370,3838674943876621),(376,62215845),(389,4403900197238269999),(390,1921456566119264700936),(395,7085755747341444),(396,4401715459565321775),(397,3357093644141876775),(401,7259960295104138),(405,4582918419585228352),(407,2787442124183280833038),(426,32122162831),(427,17548611246751),(428,45125676),(432,34271477393),(444,13766481745545),(454,6344753092257832),(458,61723304),(464,34416467657),(466,6556823552086183),(467,16655663851679),(468,21043878587443),(469,10774259677816338),(475,20493313791503),(476,31870769320),(477,12806297577106),(478,3357094072058727044),(479,16654588274322),(480,16655125145234),(481,16655125669522),(486,51304497719),(487,211839),(496,201485),(497,16860340898436),(501,32927468181),(504,24200669726),(505,21311373730854),(506,8949980942916654),(508,7154220682265),(509,14821356358880278),(512,16934034304691),(515,16934034308791),(520,16655796233879),(525,2996110820129305),(543,3175539957498389006),(552,25954172462),(567,8949636802314815),(568,22962928639502),(570,17546996429457),(576,13838564274833),(584,125620),(585,24198325389),(586,37791760),(590,17618138128559),(591,31995823758),(592,66945719),(593,17618136293023),(595,64309897),(602,24607800974),(603,4602201932090400418),(606,222007),(607,23129574037),(609,4620005495206369321),(626,7614076320817796),(629,1804118820303951909),(630,11406619797654020),(631,7050078237769233),(633,59871429),(634,52529796),(635,30654171780),(636,32946903732),(637,21380014731),(640,32111388760),(650,34271477401),(653,11545982225633817),(656,4584082115216623756),(658,16936318881942),(666,8743771208745),(667,31327604873),(670,15970888681608),(675,10281883819592196),(676,17486880018094),(679,31870771879),(681,3147461850442000006156),(683,6857160631111682060),(684,11688644665709068),(687,11759150178276422),(688,13767267343388),(689,4475985155889678),(690,26887639628),(691,26295702167113),(713,4257602408244386436),(716,23380214458948),(717,23376455567380),(718,23380214458900),(720,98625640),(721,28942861364774),(723,27831131807),(725,100675684401455395827956702436672530),(726,6768203829104669),(727,7786378383466204182),(728,26749511816),(735,8316386694486697),(749,98609719),(750,14926570179826714),(757,51304488479),(758,10491891345806858),(759,22967089928777),(760,13689750181400079),(761,8742965900855),(762,215863),(764,11842745355919),(772,4620287249359099989),(773,6345304867675787),(781,13484350219510806),(782,25953123990),(783,67211921),(785,9432437124239876),(787,16934022484615),(802,26267917802567),(803,16035843758245),(806,64349421),(808,31333396630),(811,17487962431158),(814,98626633),(815,14539889441807949),(826,31870799048),(829,31602348200),(830,34274623126),(831,61182120),(840,4829585862192536068),(848,62246572),(849,121516),(850,50496842293),(851,15969948344968),(861,4602202692574348450),(862,66945695),(863,12875151531693),(864,34286171823),(869,34154060974),(870,16448965138058),(890,17556279490229),(899,64317603),(901,22969371630153),(912,50496852053),(913,4475573912756241),(915,25854111673897),(917,51304497711),(928,34155126446),(929,23380213668425),(930,4582072756907572776),(931,4476534776953870),(932,9752950007155204),(940,10492441101620746),(941,6836922120737924),(942,17624191783473),(943,11795508418608175),(944,7154040715702963204),(945,13150431041165),(946,10492441101620749),(947,9432437527680004),(948,12955422050521648),(949,246989877151181639122422788),(950,7335878509758284834),(951,12392635386517),(952,203529),(953,207625),(955,8989020060222626),(957,11566118412328),(958,23114045468),(960,207631),(961,219921),(962,7444104811786046486),(963,17626474054331),(964,39220169237),(966,8743775416382),(967,12516760775708),(968,196473),(970,193335),(971,211767),(975,51304492575),(976,3500503712831706249),(977,7261191864614940),(978,33335828),(979,8423450695245967),(980,217897),(981,34426681015),(982,45656324633),(984,14867740567176),(987,211759),(988,217903),(993,20493315629611),(994,34276210359),(995,203571),(996,8597586791188628),(997,30976580),(999,15859989017),(1001,196399),(1002,496790094862269765913604),(1004,10915271640109599),(1005,62248169),(1006,1755617073034107052073),(1007,34274623129),(1008,14539542086849562),(1009,50496843817),(1010,217969),(1011,203589),(1012,21380801159),(1013,61180557),(1014,67215513),(1015,50488962601),(1016,7732335187937758230),(1018,3877438378762254),(1019,22623230664752),(1020,217929),(1021,219977),(1023,213837),(1025,7049678816579642),(1026,51437430892),(1027,211791),(1031,11686650724760081),(1033,25320069060688),(1034,8741355288111),(1035,3664613346401823),(1036,196465),(1037,7588219999861902358),(1038,14680279575204890),(1039,215929),(1040,16448428265094),(1041,7011619336587609122),(1042,61186757),(1043,10492441102145579),(1044,10770410850248213),(1045,8174891275718697),(1046,10915890115400214),(1047,32928518309),(1049,17623370727977),(1050,1443936747503754252),(1051,1985389256410172484),(1052,7570571696713),(1056,17486886589134),(1057,54889097),(1059,16934021698183),(1062,16040673233558),(1063,51304492591),(1067,8737996955665),(1068,6768205724679711),(1070,6838846670840452),(1071,22551417098760),(1074,26217619597),(1075,19364385929),(1079,31320526470),(1080,13215376637982),(1081,8315973302297228),(1082,8742971166808),(1083,51206253),(1084,13080903106197),(1085,38609037),(1087,9058839049895598),(1088,13426113454129),(1089,25945780782),(1091,61179560),(1092,998000779088694891033),(1093,32126883471),(1094,13833189533829),(1095,2143575159334322085929),(1097,13980953117),(1098,17074532437),(1099,6556685844697253),(1100,8738802801225),(1101,4620287386798054485),(1105,34290366111),(1107,25546276491),(1110,4186670920545378345),(1113,7158248520217),(1114,31861311561),(1115,2678969353654309),(1117,50488176181),(1120,7432326897169),(1122,10623409681),(1127,3805351371628046),(1131,51304504891),(1132,8386755707362986),(1133,34288006815),(1135,31853726349),(1136,66684561),(1137,26222848576),(1138,7443259973730594329),(1139,34142510222),(1141,31322889383),(1142,8124494817812),(1143,62244971),(1144,25953123987),(1145,4295601049061874729),(1146,25953123993),(1147,27835850385),(1150,45656349257),(1151,28103220877),(1152,13080902530100),(1154,2805059747909703048717),(1155,2960444330364965),(1157,31332584085),(1158,2254039801739206746124),(1159,34154072750),(1161,34141699148),(1162,7330466882428973),(1163,16241463466029),(1164,16455824940206),(1169,4293630999095958058),(1172,24204339756),(1173,8988741414250158),(1174,12393307523721),(1175,33332809),(1176,62229129),(1177,16447756654218),(1178,52790929),(1179,2722049399440033980431),(1180,16448427479207),(1181,18499644968463),(1182,17693037657774),(1183,61165641),(1185,8948394720503824),(1186,15962819579933),(1192,1792763502254459784324),(1196,7335878853892539431),(1205,17624997154920),(1207,17067960857),(1208,14179603914381),(1212,14250883759761),(1214,4258306301824622637),(1215,50496842313),(1217,17486886048430),(1220,3772022542762839172),(1221,17486877908136),(1222,37808656),(1224,15691842144905),(1225,8399644317781),(1227,64317093),(1228,15829280312975),(1229,22317111),(1231,17076105263),(1235,4185542263507526157),(1240,6202088480580111),(1244,4401715324812025873),(1247,16860476166309),(1249,8985096056557735),(1252,2143575159334315774473),(1254,34274628767),(1255,4581790855494914076),(1258,27832180383),(1269,31333109925),(1270,17066400273),(1278,25011716660),(1284,125671),(1287,16861822276773),(1290,7048439057683078),(1291,17551438208654),(1294,32791930933),(1295,25914637046303),(1322,34276210352),(1326,6766277557256221),(1337,3176703176267339912),(1349,31998172817),(1350,6345151156338201),(1351,10281058110280196),(1352,8124494817860),(1353,7259960828305030),(1355,34274632863),(1357,25303550550033),(1403,55328690264),(1405,1948551218833166868),(1406,47262347),(1409,13766485398046),(1412,8705411282995336),(1414,15596563012),(1415,21380802696),(1416,45164173),(1417,8948394743058457),(1419,3357094071376838196),(1421,6556823548657215),(1422,41756302),(1448,22623499100208),(1449,193393),(1450,25921765548080),(1452,25953123982),(1453,3501490389229839492),(1454,47262343),(1455,50493173815),(1456,47269525),(1457,4619860901349313033),(1459,1626381778123724185124),(1460,51304494647),(1462,23130348169),(1465,13768098632244),(1466,17616119867445),(1468,3248722548293123612),(1470,54345361),(1471,17479218818600),(1476,14320664629829),(1483,8670293209736358),(1487,13833995626641),(1489,6415949295079045),(1490,215881),(1491,25543127694),(1493,25550482067),(1494,3876132708717076),(1496,1071499419523797518348),(1497,51304526910),(1498,16241463478317),(1501,25303551598609),(1502,62496963),(1504,1588263179654535176),(1505,14317311564933),(1506,45161095),(1507,8104935654772365),(1508,25818654772),(1509,51304520766),(1510,195405),(1511,3248796092524992644),(1512,16035841395341),(1513,100204094),(1514,2254868677379136496693),(1515,10623423023),(1518,8319476780027949),(1523,23529860241),(1551,2820188957597198),(1555,27833753247),(1556,3898442266670341773),(1557,665327331016819347974),(1561,17556546614959),(1570,13081847360170),(1623,33335837),(1625,50496319543),(1626,26887639580),(1631,14311925762056),(1638,31333140553),(1639,4185614698131509797),(1641,15860001305),(1642,50493156889),(1644,16934036673174),(1646,10915272581729305),(1657,32132126375),(1658,1144955796130354849916940),(1664,64344744),(1666,4295746327955415102),(1668,2198916445158978658377),(1686,25144671897),(1687,15832234676391),(1688,17068763710),(1696,16241461893165),(1709,8316591367289901),(1759,26267914632251),(1775,34274635445),(1777,2272847611003360056452),(1778,8174064213741621),(1780,24607800977),(1791,62496457),(1794,23376050819604),(1819,8316592178887725),(1828,6169176446421132),(1829,110422057),(1860,8174891000975405),(1886,8316592448919611),(1924,17623379173487),(1935,4257390680574286350),(1947,47802520),(1952,10351427123695110),(1986,20036262538),(1987,10280714513697284),(1989,66940575),(1990,32931145362),(1992,4602375378162755729),(1993,50496302617),(1994,25144671886),(1995,64344776),(1996,25144671889),(1997,15691842407049),(1998,54366862),(1999,8177645567419016),(2000,31998186126),(2001,213845),(2002,16861283575442),(2003,16454879108267),(2004,16312200418959),(2006,22860613667),(2007,23932512403),(2008,64317079),(2009,10281058111080964),(2010,11757088459230222),(2012,9023998812868724),(2013,8319482677205577),(2014,174925),(2015,13218345200265),(2018,26486053514),(2020,5316502733550800912),(2023,5714582643904906274),(2024,203557),(2025,34556707007),(2026,21310432104991),(2027,4476814615133721),(2028,11841933744778),(2029,26486067365),(2032,51304526927),(2033,51304524910),(2034,16447755603590),(2035,16934026161287),(2036,100204111),(2037,59869828),(2038,207629),(2039,199467),(2040,153357),(2041,13392891850299972),(2042,5146419632580636),(2043,31870799016),(2044,14679869136869900),(2047,14542092235481167),(2048,15970754450073),(2049,101029),(2050,41759374),(2051,50485030441),(2052,9293627406424585),(2053,33191962760),(2054,16454879106703),(2055,28946489971268),(2058,31998451401),(2059,26488164517),(2060,203559),(2061,8706511870202504),(2064,34139074076),(2065,2093475991198667276),(2066,199475),(2068,12955281390329903),(2069,14536653853461518),(2070,27824827531),(2073,2290824721524350484),(2075,16455819415183),(2076,6767929773030943),(2077,4367733621030212258),(2079,59869833),(2080,16103756617357),(2081,22825220448780),(2082,1144974693976982715704458),(2083,3500820990655270020),(2084,12956590281874961),(2085,26267916729391),(2087,98626645),(2088,31198387913),(2089,49888915),(2090,11422939673),(2092,8741347683865),(2095,30976532),(2096,2236207379969595496098),(2097,25550479021),(2098,25953132205),(2100,16103756617349),(2101,17479214624280),(2102,17068751925),(2105,17479212527120),(2106,8741355288095),(2107,3665026206672904),(2108,59869845),(2109,12117487982637),(2110,5279768801946375172),(2111,22310420),(2112,14679865377970705),(2114,17067948569),(2116,31602362568),(2117,10783124490315282),(2118,56532954649),(2119,3753196970533992977),(2120,983878140853282676947473),(2122,25924320423022),(2123,8743778573400),(2124,17076116568),(2125,32945563827),(2129,16454885153966),(2131,3248514064563375236),(2132,15966585308808),(2134,37558921),(2135,26478714509),(2136,3735817413582200452),(2137,16310720352421),(2138,7158248532509),(2140,6768202503454263),(2141,50496295449),(2142,16448965925035),(2144,12392635386509),(2148,9023165033402413),(2149,39922311),(2150,39922315),(2152,7048440523816463),(2153,16447354001037),(2154,8174891812573229),(2157,62773988),(2158,16860746704530),(2159,6697561039654559),(2160,25949978257),(2161,32123213455),(2162,3428939582056190502),(2163,27971636871),(2166,33069544085),(2167,18960943121),(2168,16447352950406),(2169,2346201817042747686455),(2170,12956590818499120),(2171,22321737),(2172,12530342776457),(2173,15829952974473),(2174,7986251604009),(2175,12530342776463),(2176,16448428265639),(2177,15829951401609),(2179,8385998717784711),(2180,1126047883316479142206598),(2181,20036263565),(2182,10915890115400217),(2183,923275503066725490189),(2186,34414080657),(2187,5280754788997532676),(2188,923275503066725489162),(2189,10774465836246546),(2190,16036111405223),(2192,16860072462989),(2193,11980184308365),(2194,1995876232958808756356),(2195,14179607584389),(2196,4582214040905596432),(2197,62229124),(2198,62229133),(2199,1949220271657607176),(2202,8176613566001800),(2205,15860013641),(2206,4295746327951757392),(2208,14784698953),(2209,121539),(2211,17556665624210),(2214,25144671894),(2215,8210076588394636),(2216,15591578185),(2218,62229141),(2219,61180548),(2223,3500891359399975558),(2225,25817049664),(2226,17480564665920),(2227,4403828452479785005),(2230,4158914160792117),(2232,4159191591723056),(2233,31192879752),(2239,17556546373822),(2241,32946874533),(2242,17626476151483),(2244,2179892327468009591940),(2245,7982888030761),(2246,4294124750164023974),(2248,10774259677816341),(2249,16860475116164),(2250,25550477963),(2251,124653),(2252,62218893),(2253,17076115518),(2255,125677),(2257,64326285),(2258,125675),(2259,62212749),(2260,5921439236297348),(2262,121575),(2263,62247624),(2264,62245035),(2265,16310719302276),(2267,62247592),(2268,89172500),(2269,32528492181),(2271,25303283949609),(2273,4293631343514165895),(2274,23667754636),(2275,4403689086428172319),(2276,4403828864796645421),(2277,14867880300711),(2279,4159189442125865),(2281,30645766805),(2282,4474472382616095),(2283,16311526184586),(2284,6132957785691273),(2285,62218923),(2286,28667450521119),(2287,61165731),(2288,34138553461),(2289,61182147),(2291,8953146069576854),(2292,4403828861843855377),(2302,25303283962416),(2303,7614145052088968),(2305,6767930724666008),(2306,27835861128),(2308,50485030425),(2309,11757019469463057),(2310,3464897048527253521),(2312,98625577),(2313,27971652623),(2315,34288006839),(2318,4158226966549014),(2321,10278585284708868),(2323,26471354453),(2324,11556163445276),(2325,10281059185871364),(2327,34274631341)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s30659,get4 s30659 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s30659 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2fa90d65e95907247953d5cecb965ce58ff33587f163dccd61b59e1d637c48a1b59d4626a9cfd537c91212294de637543f50f8fdd637c912122a1c95a8d6a24f458d706b8a2e31c98d5636e1ce87852a30ba92a1635c5fa182856234e50073379005362cd12362542b01194294bfce2a4bf58bf4f9909e4f758bb0ef846d0d0ccd60d058b31be86e25b241b716081b5197c65e4274b27212930d27dc4fa4db462f04c973e2e8835a27d884a0ca832620ca39618b4a2f2c9860918bc05e18b8a2d624d95e4d9587b65797dd611d87a0c59845620c46e4e2587b11b9899426ccfe2e89099617c67686f58430a89e1160fcd9e782583b23188ae4d658374c6892216f58330ef83c269d546b231946960bc8ba22b947d2d6c8ba2d6582b22e981322b98c1603c8ba22b98955efe4061f64cbf2598cbd549c48a2459cf5537c9aa7484fa71b88fa532fd1b65ef9399204caf232f47a30f288110c7c7a20c7431b2bb8319019c0665494b5706394dd26dc9b62d5501726890152b1c1ce2b140771938075087c22608b821d3c8c9163c84fa71be93fd197cfa6197568753888ba5a1580b245946d601dbd24bc9551600dbea77c8b2e78a434738a83455fec40e51857f70fe938d5edcdfa105578338a83525ed50b355ba1ee55a4e9310693c90c6c9c642c40837089e5a7399eb6020831a3168e91407e1ee4184fc3418a1ee56c4d732718b820619782407825635c8ff90e9ce660e98fc15e6c40e5244aab5e68aa952ec8ba52e57f32e097815fbc4ce66d430322e83060c050b327f906d237c8de42c513359e968659d967e44c96815fac83e4db523b0fe930d465c8ba465519348e88ba46454df5a088ba53757e322e94c94ded37a22e92c15f6d67622e94d15f2d38e22e92c95a8d2da10094e14d8c0ca580487f33696a228d4263098936221f42630a1826209e993950ccbfa844465750c8655191c16a1a386455f1c0ca59e57ab51f890651c50b342ca1e662b50b342c97a95f0cafe56e57bf87183e95edcbbe90e57b3103947d5ade0a65ad57ab85c965d5e8c1c243e575338a99b9522c8ba1bd86fe4ab5483520a1ee522481322e898a0328461203c812203574341f8dd52b3d54a2b3955159bc8ba59b428309a828264e427709d9a455cec91e83648fb23e94bd5cdc34a41857330fe960142ad0aa6d056d72889e9542ac2466a3419f01b84e6289a22e42a419b17686620678199576c03602797a93c3c8165764cb732d86923c3477700d87755abccb61a480613c3cf0e01844b713e857d067cbf62fe819e12d569f05985de7ec508f4d288ba4ad40d7035908d5a6c0968c94cb336580628718cb15a5c47611c8bfa83443030c094613c3ccb649c84b60108f563664ec75908f0e3b18ea132cccb22b656930958266002568f12c84ae2fd802e11e56132d996115a2cc9e018566f03392a9598cc6a163419f0108575065e24a2e8885d001c196001819d27bca1627b56530908229593c5d219b8731590c66e346962b175a081582ca6633f55f301ba0fa42a55db2068b792f8cc7617b9f35093cbe23c9824d549c15209181912b4cad28064f4754993cd236cf46570473b1608739235d5da2369542235953d576d59a55188fe56048db23688e655f55c757195461bf92b5571c6e21b792c556fcb062c092c91d0cb9a1d0551f5478d6635a955155dd5de5748aee579552743193d1072c1c60729551547d55a35b95e5544d5de27195d152cd32a5a754af34a9679118c46253392aa10693a1118c4624b184064a054a74b68d6a4ad54774eb8d6a4f44efb34b8ef9514d3c653584024b3463776c9e5679f863675250d303293ed2afca8a3598af22af503b22e94525974c8b37e98cd2afcbc240e90124348c8a2af546722e92ee06196790ffc3a60ff545b657818d514c3fa4db54432e58cd640a43ff2bc83fd50ccd6a359981d416d0d62fa9059505cb0e2819f3a6149b054e4c552549465f1b5865d4cecdfa063532b5a5a1ee5a34ebf3af88e1492c1865c751cf38a834e23987ed3c8ce268258f223f751cb0ca911946ec22e08391cd1d7c3261d79f5d0c7c0860c751a312287e5461c2f25874acf2be8cd22b34e330c98e31457cafa8fe43ab2bf8cd20ea4acf3598dd241d900e1e78acd43ecaf260f50f322c93f9431cb8669850ab01b951d16bcc4216b506306395bd406c6860ab8f4d2d5cb522d5445f854845d405c7ca43c4fe72e591c9311c0f64e449bf0198c4524fc9be24f40e715480e5225c05e15788953b4cd6e3b44f1761197d212296dd081cb822bb820507dc22e07d4e330d689f65be822e3d0805e0ca961d06fcb7a06f9a5d387c45a1549c91384c95e8314d7327f8aee4039f69039c0e68c6453f27f8aee14f4d5715d803211e4d0725d86bd2ebc08e1bc81ad2eac5fe5e886012cacc0e2ca4b931229d0d2d2c8e61964b2b3068d9128dcafa28d4b1334a8dc92b1cd722bd8ac52a1ce2e3a3434b22e834928bc1fe03c441325983e9) (ReplayFast.packedGroup 6 0x2d79f4611190928dc83da3908e4e0c482fa07881da0748cca3b546f31c894aa0c2885e24088c6657987e87b988518cc63220e93a24eb93d22478f4518cc18e0e2884624090b218c94e2531935252f46333818b8608d90967d18b325448ac20f4c91e43140770c2807620e8ef60f4863210386320f4807620a83f623192e518cc3d201d8f8a20a84ea10094e253094be177cb9637f933d13ad2ba4b692aa5ce92b50f4c0763e2883a20a83ce0f483fa137c8c64f843d323192910f3d3b24e893ae4f48dfe2f59c9643542934fd93de0a4438b3d193b64e889124eb4357431941908de0423358e41065c40253880835318bea52f40770c28076234893606380822118236065840e06388d20fe829343193f508dcf4605e822a10090c6538422b4af92b62fa92d906ac2928db803228b419718c90c64a9408301d89a226789360c2885e2488b9e3f6808206a81960e295fa5ae9f0a8e9822a0988bf62ff8c7631a931a38f8b7a2a49f71065c30a01d89362178b9e2688fda02081aa8e5818e26788d20e7835e08a885e2d88fda08d817a0658b1e2b9921e11f80a2098930108dc85e2d88fda08d819633f8b1e2b9921e11f80a20989835065c85e2d881960288262231989108dc85e3f682362c783ce2b9826248780a211f42371d0819636580a209894a64ad86d678d41ab217838e025847e2fd8bfe38f8c4e4c48b79020c30a01d89a2063899e24d8081037d0c655e40832178b9e8e580820bc839257e96ba7c2829208a82624159285020c85e2e7a3963f6837e2488582037839e02081aa072c8c64fc41ab24884de4c683fa1f84083234808205ed0c65434083248905606aa36e412882205f84de39d8081037c85e0e380de2eb942a0f490b20c88719037c126293a3ce28b407703781ca05e835601d417b1ed85d2221407705e81ca26a821a0c2807612c941288ea2028d6898639d9f7101dc17a07289aa063821a03788460c2807622385d660c4077514807634a89868cf8dfa16f40771609a0233f874208d888e17580750f3d2ca87b92cd05ec1ca26a818e03788460c2858205ea1f28ec90ce22297567c6807737e8075072c0de07283571ee88890a4df0a8a741cb03788460c28ef607289ae3aa80de211830a0a4a1fe06383561ed888617782620f3863264296a10d5c4b212b941287f87da1cf835613a86f10d5e1fe12b84860d584eb0eb82610d5d28263f92bd0a4c30a03789ae0728eaa211818e0d587ce1eda00622185de0a486f2098823690283fa4ca960629b42933aa88460a482621be8cd608d921a9028cfe4d3435713a90568db8cfe28b860a029a40a0d586f20fe8a4a29bce262e18e52424879e10398bd292d3f645996651bcc3ce18cc3060fd8f4a4bd43cf4a99296416928d0d5c4ea5a882922e186fa3918fba554891e53641cb0c280de21189ae3aa8ef606381ca1ed88890a4d3765a841cb05e90ce87c860a0c88d1e4c996a1037c30a160885e2e78b768ca80de26a821a3f6818e222888e8e585d68ed85d2072838a0e48de629289220a441cb2488fda2e781ca0e783561df81aa0a4c98639d85bd072e3b229b908624880764c687e20fe81ca38190b1072c3fa1d0930607291366ee8d9e6eb40777559c2a6f09e8a01d9b25037e32a0c2885e2dd80de0a496ba12b822a7c282624c0917623183cd0a4c30a217818e2dd82923a290c64f940df0c2885e2dd8b9e0e4838e0a493028ca90ce8ec818e4fc86f2025847e48786327d081420378ae51bcc92218283d28cba35a50a8e3e66c863323194ea541918a54042930c2885e2e782920e7835e08aa3962dd818e18c826254946332178b9e8e5863233f9056177888d08acc1608a46332178b9e8e58b6218c80a2065463324890568db81aa28b95da029a40a36583ce18c86f261e8d6a1b483be6fb46f362397de46298850f3c9224c692e64d083ce4d542930c2885e2dd8b9e06389220a486f22eba3b24d9942a0f4809611fa14e2fd8bfe38f8c4d0f4c60a05fa32e1df42930c2885e0e3a1f22dd89ae2e7911a8ca90ce8ec8bca7ce829280b909a8d98a7227e95260f489220f083be0fe87e269c43d3248818e0f4863355b957a54e8ac655c43d32e1a0422c88e02352a3d242496ee2f08f0a2e190c684c83d218c94bd5bbcd2a5775527248931a45d83c20ef9a710a4c30a5e78562248818e2178b7618283226358fb645691760a4827e48651774dd91754f9d3e654353034ab88c64c053f353b995e5bb537754992bd45dd1764dd53672488cfe5b9936637ea38d4d9c92233f87e263d96312ddcb9e0c28eaa3a789ae3a88fda222888e2dd8e368a38de6406839e01180367d39f3a0504de7379a375303c4b212b8c0e011877d4d4c91643143cf24483cd416d05a24590c64fc51774bd93664d4892a7ea8f2a45d590f3479325549d2b61b59525642d2be2fa92b54c9ce263968dfa4c94c370d4891a30d8f3d4f9c8c65bb505b0d4905a3cf53df4f989164f74beb8868916)) (q (ReplayFast.packedGroup 6 0x4e18ea23f68f4e22b88c607141970378076065882a60e88ae0864317231945d086c83a20a88c6103945d065c0de22b807603781960868316211836e516840e523436f01d80de065821a0c588460db88ae037436f4a68b964e28e5a4da8cd63f78f1a424a2521e792ea7f0984e4e04317130885e60e88ae0c5894626b818e23490c60d5c3fa59c431726888c60fe82da591408335980810bec8c64d6421b037819601d821a20a883a22b88c651797d26188e5a3898cd635a8b9684a8e51086c196037807608688460be831622b89ae234818e1038343431948d0c5c21a21188ae08a42fb086884622b89a208a82fa103946d0bec22a10384c2512948e3e989160db422b4a6936a4e28bea4d1421b130885e2e7821a26b818e23487ea8e588ae611848a08a86d2743422b4d68316620421b13089a260e88ae23198623c597d258b86fa0d5419706580de01d884622b8d7a074c1d210383fa4fa41d34ba83f64a6419735e80de01d8195071d6463c597d24d68dfa0719b5d065c8c622b96460fe9359037c07603786ca26789aa1c281d206384c2086819608a882a0d4a1be0f69d22431955a122959508ac49279b41970de882a08a81960e2421b0638b86130884620e8b9e3f682da2488aea8e582fa08696363809e89074cd7a06384c207481ca20a84de37ea4224248f2e0d0837e52f94c64e8848a23f97510dfc4024ed9faa4eb43434ad92be7ea92a9074cd7a06384c2211883a3f689224e18ea20868f4e3809bc27a29d561938341072c02621740df037882a21181ca07489ae234894a0df8e5a0638f462e28a690d4d3ba56b95422fa957d074c1d2072818e1308dfa335832378e9a0278841cb037882a21180763aa83220d4837e20a884607283ce0f489065b4834e82c90d613587f50f4c6fa4af43cf1be9281072c82a21183ce0f4890607243d34af93b62e58cd6391984e56343cf20a81ca0e8c90e24194c50dfd2da4f485be2e595de2c182f90d4d3ba4b095ae1378b961be8cd639183cd0c8ceaa268882a07483a20d481ca0c8890a54f435313095960df9559037c0760f4835224e80dd137d3ba4b0840253240df26b818e234894a03788a6137435301d83d23aa835220e85de18c88a613a4633177863222992ba4ec84022e58cd65308e4625a822655c46332299579177d3ba4b095ae2e586fa335840239194ca2d395a50d4ceaa01d83d20d484dd16fc6fa4b644eb1be92b90d4ceaa01d8352229957a24180de06344df56b957e5588cd63968dfe2d090921e78f3e7f0844753283cf61395a50dec3ce13a840252f94ca53094e22e583790f4c1d20f4883a137802611144df07483d220e8eaa111c4460d088a64ec944255e44474ee95ae55085de55843d3130885e2e783d20d083528e58b910f4c9a23aa83d10f6c32254f890a56543d313083420df83510e8c4c2550957e0dfc3220db437b242a0d90dbc48a0d5dcf61d2a20287f9d5a778864a6dd435355f88a6557422b08a92810d0d54222995390c8c32223f891656b4323550890655643130d08cd62b09ea9018cada2b78a12018421b557953a53794c1074c6d61be92b5020cb8644a4077832807630e836e47889320ba8d7a47a84fa0c2886a020821a217831246ea2be42e818e11a81d21828d1e0c896fe3e743234c994190c4c0760208d7a47a84fa0c2886a0c4818e074818e657830a35e96250c4d41a4ff940624581cb431818d020c07630e836e2da96b224c830a13ea1be47a808226a87222f4818e222888e7d893922c3814637e8cfe16f408301d91ea13e830a24c885e30e836e47882ea86f96b235e808207296fa46ea2be42e846a182a36e41582aa048809245683220a49575072c08207282932e5818e8428dfa4c9a13234a8d6a55341cb0c2807624c96b213e8c3a0db89ae0208b7235e8bca223818e4e48dfa07282922b5a316103921e574858e82842fb5bba0428e742934b6a0e63e741cb577a0aa62d408301d91ea13e830a24c885e30e836e47882ea35e808207291ba8af90ba063846a6438609072c08201d893226b8c3a0db8b725ac8bca223818e4e48dfa2e18a022b541ab34a9325020c07624c89ae30e836e47882ea0c284fa86f8d7a47a93d2450945651e848a1b58cd663783be0f09bda6a890168af81a901dc30a21a80761c894aa020818e07481ca06383f6657960d072c1ca20a883a2319401072c18e3a2835621181c9074d39e05e408307480761c894aa063808220a81da06388c684283f659541db24881da0a492de530429338990c666996f1076c37e0cd955a0dea3c21b59bf1020c07606381d21c894aa020a10a0fda0aa599408306381da020818e3968dfa4319fae64141db55694e25659faa3cb909208d41d301d872252a8632074882a20e946a137818e23183d251141d301d872252a863206381d20a4890265794b1074c0761c894aa18c818e1bc884665783a22f18b22515913e44e947a8358dfa2e189123ec83523e68fa23cb897a) (ReplayFast.packedGroup 6 0x4158bf20b047e313081321ded6e622f877713099691d3c03e0128846015883a00981661d396223d0474f13080264158d425e3404b21184c2009804a351833d1d2ce9648747434e18d8212e472373885ba7214343009834208e471b08e81764999a811c4d67a22e94d51bcca1633c46d30929b8d1acc5961679a9d17fc5fe6a785ce73945ff17185c26c845df72f85c26bf452f0929a8d01dc8ba45440575b0805601d85dd148c43610ba38a83d82390cfc5fe5da8239015cc2a10b805600e8c0610e85220cf8e1a05f45231489202009823a3088436301843a34f8d2e75e4523009823a308843610b8c0634f976a269863108bcbf685141b3259874d016c03e10da08d014d53a22e97d5012e16611c80a2162403f8a186d208b89ba00f804a8f1910e49aa40a148852e28b404b06c88ba300822e828918e1bc81b222e803e016805201286b28a89fe91bcd19606c46d306c831722d823906cc1b24ce91c606cc6d23098c02382803e30786f2470923e34e910a009823a06c86ee43b90ca78a83161c484791bcc6d23098c023828c1e48f8d3a0098eaa43b9f011b4cc263008e0a00f8c1e34e86f21c686d2009823a43b9f023aa91c24329b1e0c585b611e871278a471b3008c1e34e822e26e803e014926a9028b0e7cea0a25de86861a7910e16285228c446f33008c1e34e8c26382822e26e81b21b48d2a49aa40a8289102443852e78a41b33008c1e34e8c26382803e014802608e90ee15d9db21679b1e7c081b23aa91c11b4d24e87b92351acc03e01680520128dfa7fa465f23d9765181ca1a67f46031719c890c5c23a307805205d9a820c58575162d22e180823910ac58a75c85a278b4177181817608e4423108842a1f9423b1b486f208e88c65db995e197423b1ac86f21b488ba08e8eaa24892520fe83f60f088c622b931e5089b265d794aa0ae8fd91acc6f21b488c61ac88ae58584fa5d746b322e823a23188ae5d7961647a86b11bcc6f21b488ba08e88ae21186b11c2c91a62e46b322e823a1ac94265dc870a3888e265df8eaa8c2470b3e7865d1acc65e1ac870a4259f4647e8f5a50d470b38aa09e19746f31b488ba20a82391b4c65e1aca1ee54a465f19788ba54c465f06382390e2c6ca0e283a1162c58a16e9db518cc63273985a271a463316585c676d461b22e95d5177d20622e916116fd1d222e9149161c43683044eb68a84ca75144df36a8da27339d3a1329a1d111d60222e94b5100de1278d9ef23709edd0f6d6ca22e94e90f4c3ce7809e163689e190f3c3ce36d8daa78943cf60f9e050e8e27a36c8dbe7b8438b36b8dc27b34387311911e186997d0dfd9566a784e66c5437b55195c224794cd0dbc5a26cd43570d59a3e1739b490d5c5c61709a510d4ddee6f98b2e78743436a0856e5da431719b866a24f43132bc88123599076371421b2c0821907dc21207d430f2e58fc50becd2a2c189161b88d6a38b83850a4cdfa8cd423735aa09240c9fc508ac48a42789163c88b4643541ab2458d6a19741975dd9501009c30a00940773839439009c026065807622b81aa53f818e071e1ee54041ab0638c3e3aa950206a950d01dc196009818e1c8807653d81c6502830608a8c3e26b97065c283f657f8d7a5be88a25c5a0665c3422b3aaa10a5c541c7240970687b9709065c19622b81c5086ccde16141db2c691ee4c5a029071c1c620a884606580261c8821a0638dfa399823642585b239e81da06396ee431829287083a1086c18e3aa8c3e26b8cfe65a894a37ea44e0c441db4ed818e37e8b862f9a4224f4909635e93a28ee93c5071c196009872208688ae2178942063822a250818e0768b860be92f222981c5076c9420638c3e268849207691ee0becdfa85d9092229879e55e91ae55c422b2e193b238093d239a8cd683aa12e40a93a23599805086c196009818e24088ae22990b1065c026063872201d821a211882a08a882a211807606582fa0c1a0fe84298990bed48e06a9485065c82a211807635e8eaa30f81960be83f645996590bed482521422b0638dfa55f8e2a4eea1764248f2e1e7822a56b83523969fae7f4844508acd7a3aa94ca26b8fb22529541086c026063807608a82fa21789420c5821a06342fb1c8807620e89020be8196657989a85a98610becb9e20e8eaa26b894a8e58cfe0659d464498f1508ac18e01d956208a885e4ee89420c38f4a56b422b01d8026063883a240957e065959e5688e2a8b641d31dd8779071d57a530a3aa55a40270c281c622b81c600980764c2840e502884623196dd071c30a009807653d81d253c882a07141d3009807653d81d23bd8d7a543890605e818d074c846071c8a653b41971309005037de4221d9d89009c0de065818e1c28076009884620a81c635e88ae08a840e52383426029449071c8ae074402713080de065802601d899e1c288ae06381c620e8316086c8c60c18f4a61841c70be9e6e0b6835658d90c5009c9aa063870a267807635e81ca0098922))) (q (q (ReplayFast.packedGroup 6 0x1688596728495771585c676046d31b49ad9014c9564d08ab2511804a0144ab3255934212497d605e8d7a5469631262dc0a7de8ab1255d53a014840e51191060fe9631124c8ba12480ce53044931249e6e22e835a262953a2eb92ba5be957255b895643e4baf22e898a124955e2eb957a3ef90f12ebc8ba54e86de42790da3f2953a35a977655b4bab08983e1262c98a6968ba9255c1c20f8449312489564fe4bab2278a110dec8f20de4b7b0288b792e4c04a7c8457315c833d269c9a67e94aef2bb95f52dfc04a032408b022a445071c4360714afb52a817917ee0f617e49b72018de5108c42226d487f2be887d2dec78a5764b7722e8e91182da821824b5f0338b552d3d8e622e95c92d1c34a56a485b13399a11dac7621da88592ccc41a4ab495322e97f923ec8b253e426b21888662549889097da3a39d9a35096c25a4b1405b0348059096c8c64d7401b097801a096826a65648f322e88f223e955923cc98a23c88f65a14acf10693ad0a0c25e002826a0a0995909ccace781425f09782712cbc8661d688612b9cae616e85c665c4ae767585aa6614acf1719c75118d4ba118454f343815e153425b0a0825a0064ac722e954d280cb665cb42830968281071cc9e071463f78c9d6e18f9d0918adcf218a9db9207c81e303428f72d8a2266242770758e9909ac26a094993d097c25e280427309c828e09d4ac383e9f0d1ecdc6a6f787b276f4a937229bf61ec9e3929be41a4a74a6b1ff87fa1ad4a4b29286bd209ce3a2094a4f0759865292c80a1ae4a435ab8e9632d4a2f60b93bd284d56222e9859280c25a09c82466b249bb56e86de55449a378a9e0e36d9e1d0f4c8ca26843a317783e10e2c3d20e28dba0e849a322d88aa56645831f287b67d74317160831525fc582417457b16085791c6c5821c6423b1608cbd00fc03e08e497b8ca82391dcc77208e4027009823925bd7be08e496b4398239251c58232c493f16096d924ec5825a349371608edd1acc6b208e40e7039823924cce1e08e492f3848239247c582355491b2ea82391abc6ae08e49131609789243c58258849072908239240c58225f48ff160937d117c45e08e48bf8318239228e45e08e48972df8239217cd7e08e456f15b8239213c5828694847160a17920ec582871482b1609259208c582859401716080151fdc5827ed45f717d823917bc5ee08e446b11a8239120c58212045eb17a823917cc5f208e45e71798239174c5d208e45db1768239175c5d608e455b1568239158c56208e45571558239116c45a08e447b16084791cbc5821cb473316087311c3c70e08e47e71608d4506ec58206e45771608575182c60a08e45fb17e82391c7c71e08e47071c18239154c55208e41a30688239069c1a608e455f157823916dc2da23490c5161c18e16185b616e87e36bd9b1e2cb9a6d161d802173921901bc06e88b8451071cd1a071403f00f85851dec03e858477700f896d18bc03e18b477300f92a11d3c03e5ad472700f9bc51acc03e22545df00f8eb5117c03e117456f00fa2bd11dc03e822437700f837510fc03e42e431b00fa075076c03e35d41d700f8eed071c03e30b405f00f805d05ec02610f81c61c9871600981d6076817a0c68b165be8cfe1dd8efa3519ebe7ba89a679c8476247954a7dd954d11dd4d62c094d10c6c1c61c5817a07681d61c986ca0098efa3518d9633f87767b88d6a2b3417b07581c61c9871653a8d6a07694fe063802608e950234c831a54196fa52d891e05e41db07681c5075c1c607581db26a8c3d075c18e01293d22e281c61c9950e1b2802608e95d20408cda57795122c08d323fb8a39071c18e0c28476071950e075882a565933a07695d239390967d18e8657741db11d830a071950e009823a2c681da57795e61b98d323518af278141d711d81c655e80262308239071c47606380263be9325012c84e01281d6063847607194fd11dc02610fc8ca08e437f0098d45012c846012419b0669cce1659da1066c5c61689c5d012c4c2009819a860804a06682ba17784761c5802608e837e2e88a7a2a0899e26a8b6210f856e896863110fc88e05980150dfc5de10f80261de8239066c5de10f8476012802608e837e26a81990dfc4c2009823a7ed8ede2d8a26a1de419b130837e1ac85fe170999271a84da0669c4d177c04a130802608e8c8e177874e1dc85fd177c4c21ca804a0098c8e1c5823a1dc962a26a863110fc04a1c584c2009823a177874e10fa182736443f10f85c68649eea34596291d3c9aa01245df13089aa009823a6c585ce1709eea8599cd911dc04a0af89aa3f6447317785c61739a8d012c04a13081d633f404b012883a21184c2009874e44b847211d969600d8bfe24b877e222474f211802608e87e21d387e604c877a1fa47e71f8874e009823a1f987eb1fa85aa1719e151fadcce16e9c791f9c7e2012905620e84c20038166211802608e877a2e89f8a29f477b13087791f8c04a21184c2009823a74487e2) (ReplayFast.packedGroup 6 0x53e96fa30341ab00994fa26695065438e5a5408d2a06a4197540802616794fa52292ae5438d2a2c1831642b884e5418dce0658d6a0f682261114197009859e54394fa23b81960c5884d23bc02616794fa52292ae54394fe2c2950234a8316213996a37544471028445213c02653e90761e78e5622783da53d8852213419700994fa52292ae7d08d52065459f009859e53e8b3254388ee43195092cccb5a0098c1252d94fa3ef93a62cc802625994fa5be9f3254183ea0f697a25404c1300980ce53e4c0f03384452d6c02632d8b5a22794f925fc08e0258609240c0265f048fb85685061ae4853231802623e446300984611c6c8521c648c31a4833d214c7aa1e99c291c6dcea1eb9bd5180c8824cba1360cf45ff0098851167c02653c88ba5bd435f0d79fcd161c026230437f0098861063ddda6718a22774417b0ef8989012c71a1c74027009804a05e40271618c0e0df818e17f80250c2c60278b418f0df818e30385861678025063c30a009897e1fd85e2240818e1618d2e30449a32689ec636e9ed1180c5ba1804d37257888d34cc41a5f2443b10693c1015c43a01549532548bad32dd70222e94f5137d1e61378385316d1da0d24b1358e867e829425315f81d605241eb1618ead064c07a7d940031db8f667f681522ae8252064800207a469b1a68c59096c0a606e41df37e834906ac812077413b32da00a07082da23488ba4b68e5a09695c642397964368fca4b38d2a3af8b1237392d23308aea56f813a4ab88ba4b6a00a0708cb642381aa4af84fa227937932dc8ba6968cb5217d07e40fa42237e8b55213c85e124463318c884e17f4c3b5e490f2229459f1679db61739ac1167c59e1689b2118fda2630e9cd5184c61218f4d0f3439ef27ba8da67884ac301e8ac1343ceba78b8d9e36e9e3533ccb162c397c932fcc063088d3a11e4c1f2d9a0352fcda1e0028da2688425b09688ba5294beb1a4a1e1181c60667e9e5e2889e65181c60667d8a267984607287860526ac4ce74045870df8bea2fc837e26a80260c287f625f89021618c1e5a745871618025316cd1a43f4bf326a837e2fc8589015c7da01547231efa135171e39217187212fac02626a8bea1824c3b1329d412f1dafe6be8d9e6c049b703297d918ac662539461f1878db636a9cdd187dcbe3679cc1012ceaa012461318a861e1849d5125cc9b6805482725c88252c9c1d63a94b1f01a80726994afb0019fe23b2431f0e0831d209c3722094acb0d29591293c9aa14a885527dd5821229545267d24a4c343133968d2a0c448c323288c22eb495736f8db216a9cdd0ddc376209494b1a782d1250c4f61f5493b667997609b9a85247c40e1f8485b3158c5a7a94847211998e1e59975211c78e1ea99f111ec42e10d833d0d0c47a0d0482b56d8af256e427309c85ba16a9cbd1cccafe536470b4db87e24bb825a1cc8929096c7e2118892a4e587e24bb92c61c282591f8c7e24e592c624a85b68428cb11f8c92a4b187e237e8fbe32c8f5a7d190967c989f5096d36e20c82591f8ccbe4b147332e192c60fd8cb21cc937a0d1935e2c9943e4d288ca228473322b92c51c5c35a0f8867e0b6421708583e118dc43615a8a4d136c4da70b457b15e9cee13299bd15ec4e6133999511ec47a74684ca67f447b139885910ac4e613399ad0dbd9ae1339a1d0d0dc9e70d84da65e41cb30e85ce1719a89060dcda71384da66440a37119cce1369985012c0260d0830a028899e3a8836e5988cf20d080260c2818e25080a22678ea22f1837e060804a1c5842a072893a34687b62248d2e37e8635060c342009830a240818e028899e3a8836e8018bc60df87325938d862c78b9a2238e9e2db8a7e20a87b634b9d7a06087e110ac342009830a0db80a22678ea20df8c3e1c58b16364822e38d891e26b837e02880262679ab635e8ea20db901a0c28aca58183d634d8d0e1679b690dbc0a22678949028c0260d0830a240a0062f1837e16183420df80a22fe8c0e0098afa15e84290d0c37e0db860a0d08c0d0dbc37e009899e3a8830a0db8176211866e2d98e362f49f4e2c587310dbc30a267837e35e80263b1895606d8c3e0a78cfe0dba1a206640a30288479343c02669485ba1689a4669088478c280262118e9933cc2ba06d457315c8ccb3468d120cf4cbf22b937932dd2c222788aa00992c5229c8a6231959932cccb24a78026232928132cc8ba4a04c9f06398cd323c6f61b59545313c34a9149061210c18e52788ba4f34483124946111ec026120884211e45973708daa49185967204c476db9b6636a9b6130edca21709ae530bca262879af1309da1e16899bd307ceaa05e4c170f9914e177436f78f85c60db9e3d303c1b60094c0331d80aa11e49af26b9aba1739da126bc5a21679b09252cbd22d98e9d0d0c02605e8afa26b894a1f983412fcc0262faceaa05e81b52f9db1a1709cdd2f5dce21709b1d164cd1631d85912f1c0260c2897d2ebc4925594ab30639871255c956)) (q (ReplayFast.packedGroup 6 0x195c0261954eaf00993793aac0264644ea3009908d322c0263224e9f00994ad3a6c02651948d700988d53a4c02640e4e8b00990e130ec02630e4e87009922539ac0267df40cb00980c9395c0268b14e53009a2c9393c02681c4e470099241215c0262154e4300991f538fc02647c473b00987391cbc0261cb4737009873538dc0264484e1f00998ad386c0264844e1300998f9383c02663c4e070099869380c02659e4de700998a1373c0264bb4db3009930d369c02656e4d7f009986d35ec0266404d77009981d359c0265264d5700998c9352c02659f4d4700998a5350c0265274d3f00998a934cc0265254cb70099471323c0265284c37009959930ac0266254c1300998c5303c02651f4bbf00992212eac0265604b9300995b52d6c0264b14b4f00993bd2ccc0265704b2b009917d2bbc02645e486700988652b3c0264d74a6f00997fd277c02660649cb009982126dc0265f9499f009944d260c026551496b00994cd247c0265974917009968123bc02659a48eb009963d239c026592486300993ed214c026260484f009987520dc02660947ef00998d11bbcb6a2f446c3415862f14d819516fce5a4029fc5167c7fe880455714387f514fc556162413304c80810bec0261248bae61c986a0be935e30f808214f84820fd883659296fa61b453f0098c3e020987288a986e11190720ed82f235498762e48e990bec026124986a2eb83fa25481865928c3a0098fbe13e9a5a61d984a0be8051111caee5d68d9e14f443b009873a17443ff29e8081015cc0610b8c2a38280550f6c02656988ba63241fb38e837266c404b2c58b9e2728b9a281812229d80b202989e27cf81fa80a858e86d804a18243ab80a8081039cd82258a42e03943a71cf8c350b6c026020901e56d41b300981b203e95b600981b23f080fb22b80f906cc89e03e414b20b819503ec02606c80fa4de814a56697b200980822e38b0a33482da63283f25ff9f1663186e26258d2a38aa2e10b6c02602083aa28a97fd052df1600980fa22e81b24de808255f8e2a05295421b688ba2e38b0a334a2e234a95a1052c02603e88ba06c937a25d841a0b693b903ec02606c80824e6952e1cf8fbe03e88ba13e814a4af8cb238a834e90490924288f2e3f287ee239908e0fc85524b486ea34b915d052c4fa4e6814a08e8551052c1b203e88ba3ef8ace46d81b203e86da0208b8e22e8fbe3548cd254d907e40f841a5af93b503ec026451814a35487e23ef808203e860e0e993be5718b0a3348dd241f84fa40f99aa56043a7009808245180fa183814a35487e23ef83a629b8b0a3348dd241f903e13e94724bf949d0e9c02624740fb00987e23ef939a03e88ca154840e51340fb0098b8e3ef939a4ef954603e83f21548cd234b86ee89795b906cc1b20e943cb11a860906cc0263ef89660ba939a5be9f3213e823a0fa91b610f81a68068b2a8d681b225a88610e9c02602083a60f683ca7c598950f6c0265be98ca23a98c65eb97fd0f2c0260e98cd2566947e45997350e9d6fa22e95a60e98d6e1b095410e9e282568431716285fa31d8d3906ac02606a41cf1c1819506acc8e065408300980825f281ce06a88ba574841a10293c20c597d9020c02626d83ca06a96fa02041cf0098e7e06a88ba03397da02095ce5be81ce10e97c906ac02606a98ee0e9844643198e90e9c0260ff97d906ac02616797ca06a949216f8b7e5f641ab00998ea00995b20c18b22638859e5f283da59d96fa06a8a8a2ef8f5a40883a663084fa83f989d111c026111890a245884d0f6c0260f6459f009862e63b98ea167967656c840e16d9491213d8c213e989d18bc026167967656c979a16fc02656c8fbe6044447009981600985be4e3844659d95b218b98c2696979918bc02622b95b116fc026111967656c9f3260a459f00989dd111c0260ffc3fe56c8b7e5fd43ff00994920f6c3f656c408300988ba06a97da57380824f081ce0c5cfbe0c541cf22e85b6574408322e95ce073808257441cf22e81ce56184fa0c5c89e56741cf0098dfa2e188ba38a834e659889e424959e3cb952e1cf87ee239954a7cc8d3106ac0262d34197009819622e83da4c3840e009819622e940e0c580260ff8b9e06588ba0f6930e5c781aa1cd98b207383fa8478a06580985280241ab009819622e971e06a972211196020d68ba9111c02606588ba0f6923906ac02606588ba0f681aa4c343ff009819622e83da4c38b0e5c8971e07381ab5cc802606581aa0d6a29a0ff8cb5073c02606a819622e972235983da267930e39f96ca1cd98b236581ce6b592e26e24317009819622e83150f6c19606a802622e97264d885b6842940d06ac02606588ba06a83175c6971e87b972506ac02606588ba06a88525b841ab009819622e972a16f81aa4d89f165c996f638a83163e7940d0c5c8ea18b41ab009819622e972a4c383fa10396025038fbe2d64197009819616794fa03381a9089c6de81441ab7c594b5065c1aa0658026) (ReplayFast.packedGroup 6 0x18281668d2857618a9082255830918ac6361a7978517ac5ea29e46070208a227cb87e917ac60a2c681b516ec08250c8cd21fa430b07a830916ad2fa16e92fa16a9cb1173c9920f588e9168c6060ff459365085ce681454f3938835151caba1928425123de1a2889df511fddea2889e0110ec8ba55f442755488ba35d433b33581950c7d51e22e86550bfca7e02042df14381750b0c60a31b87e1098c60a7d485f907bc5467f889bd074c2c207441e718a868e074c262009415f32484ce3ea40972b189dd01cc7aa2a3406b01a873a1fd80720ae82b246f8a7a02080960578a1e7a785a276396423689ea1057c06a1ce80720aea24246f80bf7af80ab39d9ec5025c06a1ce80720ac82ba46f8c2689196422fc407301c9aba025994a4c88be231f8ace6c2409701a809624d88fe69a9b121eb928a2eb40971ed80966c2806a1fd9af26b787ca1f39a6a0c79b11025c0726ae859201a407301c8f5e3bf806a1ce87f62819a4e14e89ae2f8994a02f882205782421cb860e07983d66b886826c38cb2153407301a873a1fd8a06693853a26b8be265280be3008b1e69a882205784266bc89b23b082de2f0406b17a85ee6c2806a2d6994901ac5d217a9aba0259a4e057806a80b9af226c842617b9b0a02f807202a9ade21d8eb23d78ec20b79a6a1f58acd02ac5ea0259a4e02f81ee09085d26ae815e01a85ee6c28d0a1cf81d225080aa6aaa32611f863a0ce9b122ff8f661eb8f0267a81e61fe83d66b841d307b870e17a8096693806a1749aba07480526aa86422079ae102ac0aa69a80361eb9b1286e87967d241ef17485ea6ae8096693815e17b9b0a01aa02e6bc8c4a26c8d0a109802610e9aaa1f1863a031833a3d7a0323f3867e65281ee01c803602a8ec269a82fe1eb87922769b126b780fe86e87de123467f17a843a6aa87c601a969a6c487ae39a9a69025c06a80b85ea17b9b0a1749aba281843a6aa87362e2867e025994919fc67e17a806a80b8a061cd86866c385d26ae85ee6c28d0a10e9aaa6bc89b23128b8a3da92b23768c963d7a03218387c607b80c200d849e1e087466b7467f17a806a80b8a061cd86866c385d26ae85ee6c28d0a10e9aaa6bc89b23128b8a3da92b23768c963d7a03219f860e221809665281ee030803612787de1df4a070ab82a66be8a7a6528c2e020406b17a85ee6c28a066aa843a01a9a4e0ab86aa6be8da26c3406b17a8a066aa843a1c3878a1749aba10985ee6c2815e32e9ade21d8eb23d78f8e39d9b121f59a6a0b790521d587de2fba1f212b994a02e806a3b04cbb17a846a3734a071e287c717a8cba074c5ea17b9b0a1749aba80b8a061cd8b8a3d78f8e0748e766c487d61f19a6a6b782de845a305074c5d217a9aba17b9b0a2e28f5e80c860e21a887221d9ae26b781d21f7867e1a09a4e6c380c6325849d281daf21c3805218e9a4e0ab82a66be8a7a6528a1e02047c717487c637880361e0877e1e5c7fa507443b1ce85ea10e9aba17b9b0a36c9ae221c87966b789423a3846a39d8a125079b11250dade1e289426c487ae69a87fe8e98bfe67a49431e287c61ff97451e5db0a6ae9ae221c873e281888628487961e49b122509a693a3c73a17a8dcf17b9b0a1f18acd36cc6721cd4cbb17b8a066c24cb321d8bc31ed9add07bc73a17a85ee6c2a3262b340973d78fce1ce85ea17b9b0a02580d28d481422858a065a6a02e6c49af207b839269a4b8b342860e413833a21c9a4e19f9ae12d6ca065a68acf39d9b11281ce761f39b1124aca2202047e3182a36217e470b8b98081046c11a020413b2818081009c13a1f88dce2d6870a1f78b8a2b383f632c802636c8cd644989292e2c13a2e288321c24b8b1f884611c2c13a1c2430f0c3814904ec13a2278ead04ec8ba59b84fa24a92be3a38ea204e92da54b8fbe1cf8cb238a91ce3caa09d04ece8e3a88f8a330966e24a8b2222e84fa4af899a2f08e7e38b909e04e90d64368cb240f8fca0d38b8a40d89fa4b38cba02093063e792d234aa1e93e7ccf22b54e8f59b88ba13e92be26493aa7ca92d20708f9a4b68e2e3a392cd3e6c23a24b4f8b22e966e13e92be3e292da54b8fbe1cf8cb266a8f2a4734f8b39f909e04e90d68468cb13d6ccc2334a0020204f4f2e680813d1caea2c083a93d0cd4a22e94d93cfd3c622e8d313c8d5e622e8d793c5c5320df4efb2e68a066149f393bdd7363be8dfa3898ef53c2d61e3d8832a0174efb2cc840e3234ef754891da2718d320c18b9111bc46e2cc8c8e0fd8ec5009c0265fa495300989513bbc0265f1413b00981393b7c0265e448a700988a533cc02633c49f700989f53b5c02662c482b0098829120c026120470b00987091f8c0261f8476b00987692ebc0262eb426b00982692cbc0262cb4713009871126ec02626e4a130098a1128bc02628b43d300983d10dec0260de496f009896d3b2c0266034ec70099685236c0262364ebf00991310c0c0260c04ebb00990d13adc0265ea48df00988dd)))) (q (q (q (ReplayFast.packedGroup 6 0x3cf412f08d9f1601240fb04b8025012c8ba03e81ae0d283ae82a8eba0d280fa06b83ae37e834622e8b7e2398e9e1c4a1ee020804a3d0884a35b8af287e81950ebc0fa06b80260fe88ba009834a3a287123a68e9e2c19ff24258bb508ecf5a06542370fe871106bc3ae009840e0d283ae00980fa38a8dfa06b808206c8b0a8a88cd208d8e8506bcdfa0eb802603e860e22e823a07a81ae100918a38485b63cf41af2e68b0e6ff86ee06b440322e865610f423b03e83460eb80261b8860e11f823a0d68fbe22b840228483da21291ca2c3a05a1cda12108ec47e03e834622e8d6638d848208e88ae303423b08e896654b939a25e97561d9856211d837d11fc3ae009918a3cf840322e8fbe22b8c110ebc0fa22e840211f834a0d1a0aa0eb8fbe5cf88ae3f48bbe38c8a110ebc60e22e8e3622b83ae303447f10081ea30f443f3c882e234a8e2e16f44035be808206c88ba03e84023348b8e38a95ed100c60e195900e1e7909e3a18bde35e4397319858d06bce8232b99b103ec8ba0e581ae5be8d4610080fa379440322e839606b96fa3518e1a1838de634f88ae2c88c2a0eb8e1e0ecce5a0ec8abd0ebd6fa259952e4e68cfa46d843e4958b7208b81c60488d4d03ec8ba02080fa0ed8e1d06bc39622e80260eb8de62c1840232d81ae02080fa3348e1e394823506bc8ba0098de606181ae07a8fbe3b2440310380250ebc02622e8d464628de50e5c2720e58b7e3a4439722e82720fd8cb5006c01a0b2c2ca009436f18784ce74b8d9e74c436720188010ccca7a02083320d9847e67343672868a26672433329e8332020435712399d90ccde026748a1e77b431b7b28a227a642fb10287110b8c61a38342db2bf8b0610088ba38341cb0d581ca0fa89920f5896907ddaee6519afa29e892906bcb9a50541632c3808100dc55a00d409f6a49a3e1259a79013cba202040470db80a100dccca05880360118d060278b1a013409f33280461ae8c0a17e831a02788fa881409f05882d2011c16200d8cca17ea15a0a8820a01186c21a88ea6307804f02080ca1c4a1ee2d54047302803601185fa058820a08482a20cfa15a332804e1a88c1a3328bfa0908e0a03287122d58f4237e8af27839a167b69d3626684d1013cea62d98b6e8ff8ce9011c5fa01381620a8922a332820200d831a165a1aa43780461ad404f00d8cca1af804725883d100dc1620cf8cca30885fa00d80468e187e615b40470118cca013809e48a859686a409f058804600d8cca30885fa15b820288382d1013cc0a7fb833d011c16233285fa0a886ba0ad833e00d8c221f9856e12881962c6808233d8cda07a830900dc036011888e224876221a85fa302809e05882420c68cca340860e243804e0a886ba12e84c22f2860207d81ae15041f71ec82f906bdfde3dd82fa2a4899a1c0404f17e804630281620c68cca01386ba12e88fa0b4404f17e8036223816285686a21b082da0cf40370cf85fa0588036013831a33281ae07d885223786be0a8a25a16882db07a8c3e8d741f70d997cd06bcc2285686be0e88851027c5fa02781ae05880460b988920b8831a33281ea5f3885223786b61af9e86437984106bc5fa0cf82f20588cca2fe8172347a25a06b86be8bfa15a0a8820a584808203287122628b5506bc1620bc831a25d80ca05fcb5683f8271027cc0a3088cca0cf831a17e809e05881f61ae81ae34182f205c8d1e05f856e88380ee12881967fb837e0e582d28968a7e0208bca4198eee0b6898a0d241af0588cca17e809e30881f61ae833e302951605f856e07aa20e03b84a20659fee0cc9066353a00a2df8ebd05fc7e60cf416317e817e43d8c2212481ae087a00a866833e17e8cca0c6817e0eb8c1a07a90f634d878605844930cf85fa332831a05f83ae30681ea43d8d361e1809e058d6ea0588edd0ebd0f63068d361e18c221f98026341a15a885821e587a33e25b8b7a254417f332817e17e8c0a0eb831a85686ba23e84b9100cb062bf95d505fc5fa0eb833e302831a05f84022128461100c19612e9fee415416317e83ae43d8c1a0cf8c0a0c68cca32687da02781620cc884a884417f43d8c1a009877e10090f627c892605f44032eb84920fe88e50c6ccca17e831a8568a490c6cc1a2fe8c221dd8cca46c8a6a292831a100856b20b8c39100c5fa0cf8cca3028c3a1f6a2160a89fee07a84010c6cc1a3028bfa30887760cf844207a882e0659fee335830b68a96c673641630278c2205881f67c2427353188ba24741b722e93a1005c60a0058ae624f833d005c33e1828166096860a06d860617180161ba823f37e9735005c62a18180f616a83d20cf860a059830a37a823a08f808216e8a1e15d827225882a234b9c6e0059b8660083d62d5423f0f4833e182816611e85ea9028b1a0c682d2244856a08f462b03d83d20cf860a059819633586e61fa830a33f872a2c6961215d894a619460718281b603d85aa18185ea902833e18281662c681ba09c8c620f4833e) (ReplayFast.packedGroup 6 0x13ec4fa02144ef103899d10ec8ae021432b0d68216013843a3d8839e0caa1de08781d110ec35a0858126045a1de1d383e2017858209844232258085101da2e36d9a21100c04a109423b23c82390fbc47602043db18084490f4cb920128095084c64a08482cd0eecc7216a437b47785490dcc6821d2434790b80850cbc16687743130b983921ee832d08ec37a012854e23a41fb227808503ec88602140b704e8cf2165408703e80863d380b60d1408707e808608e837290490a23fc831108eccd203e80b608e843a2c0856a49f81ea7b2431310e90be2d1423b33480fa08e864210e83120f6436b02685b50d1c3ae0bdc1ea2f441fb021838203e8b463d2823903ec0fa30e878a0218b462c88dfa10e8d2a7c5837238aa0aa83f9f263e58c360bd909242589922738f2e16c8e7a2e98e6239784223f940fb021836a03e83f602140fb1018c3502dc086106840e30d408710080fa0d1823a2d18b8637e83ee30d840a0da83ba07e9f1623586da0dc8e2a659a0fe3e5909242882f202183d230e86063cb8f52587884a03d819612284ee46884f202da4550eec4020d1823a03e83ee30d840a0ee43ef100834608e80fa01283fa07e83bb28a8369050c0da05043471008e7e03e81ea3f68b4637e843a8a893da05883d90c9c20a0744203068805d03ec43a03e83ae19083da497823a5eba1ee07e82020da80ce32742030d683ed07ed54222e8a6d03ec3ba065843a03e81fa22e88b6033863a0da82d208381c208283da43e954107ec3ba065843a2e780fa07e8c36327804a232a1ee29b863a20f80260b4837206981a20808346090805e28483262d843bb03e83ba0eb8b9e335860628488320dc8e2a1a888ba03395aa0da918682f46a330d8c9e3228c5a58682f22708b6216543bb337843a2c08b8e1308d2a87b860628488320dc8e2a313a2e103ecc3a1a886ce04c80fa0658cde30d80f61b58642355843a03d8c9e83b83ba5fc46d730d804a29b8fda327843a1b583da50b81e91b5c3c25fc46cf30d804a29b813203d81c20848d56327820610e46b30d6820a0f846a303e819604c81fa22e8cde1ac835a1a883e20dc820a0a9a1fe55086ce122927e73f46b303383691a8c362042811e1d783e207c805d0fbc97608283ed19fc13a2b84243020a2ae1654143090814104fc24204f42330908231196c2421cd42d70908739009c2d600942c70b180250b3c2ce00942d30b48025048c122009413704d8025044c112009413304c8025192c70e00946432c580250a8c2a200942af0ab80250aec2ba009429f0a780250aac2aa00942bf0af80250acc2b200942b70ad8025084c212009420b082802518ec71e009410f04380250a6c29a00941ff07f8025080c202009420f083802507cc1f200941a30688025069c1a6009410b0428025047c11e00942a70a98025094c43609442df0b7858918ac13a3e745a71698af9079c662079461b10d8c15181c8b22294603310885917ac6fe3b545c71f4892116fcc6a4854143285814116eca1627945b728589e9020ca8202045ab29c8081165ca760204577295808115bca5a020455b2978081048c12202045432918081148ca3e020413704d808104ac12a02044eb338808112ec9e202044a33398081124ca66020448f2948081120ca6202041130448081045c1160204127049808111fca0e02044772828081118cde622e958910fccb622e93b506dc1b6218443b30488ba568440330388ba4ee437310e8c290dad7e223b431b35988ba4f2430f32388ba4f4423b1fb88ba56b41fb2ef88ba45c407701d8e3d078ce4622e919906cce4222e9155060c2ea1ac414b0c69a19051c18213a84e65fb412f1d88891032c832381404b22b8049018ccd608e404b05188ba07881fa04b8b1603288ee06c81463b18d6a012875a183888a2248062234853a07097964368f7219686d605241b36ef804904bc1fa04b804a22e81b2051812e0fd8f4107ec1fa032c0ca078c1e200983fa07ec14622e88c623941e305181fa118414704b804a05181e213e83d9078c12e22e814601281e27c58d79078c12e22e81460da8d66078804a2428d6a6df90d640f8e260c3436b07881fb20c804906cc832359414701281e220c96fa0dc860e05181b200988ca10f80822e6a2e69029f3a6ffa0068578ca2241414701281e220c96fa18384020da882e1cd81462e68b0e3be852207e96fa009843e0209f3a6ff877a487930604a858d10fc8ba3348ef5100c04a07888325bea196024882e04f41b306c8b9a07e41e301284fa30e412f04b81e22ad860e0c78d9607a8af25eb918a7b783af0208b1a00941e30129f1604b81e25eb8081078c12e078802622e83fa3a79181078c12e0788b1a2a28d6e2bc8d2a238919e404900e1b58ffe41d81962a88dc604d9711078cb1a0128e3a04b8ab618388ba0788af222b88ee90b8e9e256822e8bf9e6a190864e76599e674b412f22e834a04b995e384412f012812e0099f161c48b7e06bc3f6)) (q (ReplayFast.packedGroup 6 0x11ecc7216e44770838296462818511cc41a3cf446f4dc828609e995111ac8920214447259808510ed52e021442f5cd823e586440f28c8b3e28e44037858e7678743fb07581e90fdc19633592d50f8c95a02143df3bc8eea7e89fde2f68455072c07e0b3402700981c90f4c02688c43cb009a21d0f0c02620a43bf0098f1d0edc026240400300980010ecc0262b043a300989f50e5c02616941ab00981a90d6c0261cc434b0098bad0cac02626e432700996ed0c8c026236430700995f1019c026019430300994750b4c02617242cf0098d210b1c026233400700980050a6c02654f42970098da50a4c026578423700991a5088c02646a421f00993ad086c0262ea421700995e9083c0262e442070098b4d07fc0262cc41f30098b29077c0262bb41af0099555061c026260417b009896905bc7e611c40fb1598085037c0de03e4117771886e7754023008878e65f40df037887221b9d7d038c0e2594406327b8f4d016c0261bf86e2260405304e8f4e020404b11d84ea0bf403b6f29c121e99cd5009c02622e88c62ac8e062c88d2a00e884e0ec8d7e00988ba3958b863d290ea018830100ec04a00988c601488ca2288c39009c8ca045802600e88ba06b805a009884a06581de1be8cd622b8b4202190a23f2816e07a832105bc1961be88ba05b8b060b683d236180e505bc8ba3748dd63548d2a03983d1016c05a07c89c2009803a22e81fe061816e2458d4a3a28b862bd9761016c116009804a22e805a267884a196405b07c817a04e81623d38706081805a02084ba083858e19f420f1a18ad5081e0064988206856854d081c13a0588ad907cc1f207fc02600e823507cc6ca00e804a22e816e23a870606581f23528a8a0098b06061803a22e8e9e8218ffe41ea37d07cc16e1b2817a3d3816204e859616a80f633080262c1818600e88ba3a78dd64228f06909829506bc3fa218417b22e803a05b891687b8e0105bc3fa00941171038025032caf22a28aa241b8ffe27e907a409808102dc086154833d01dc1a60f2405b3d3813a090402700986420eb88ba0168e0e10588ba00e8e025e08de606b878a22e80c9016c0260eba1ee0d2402700e804a22e811623a89de272802634a807604c805901dc3c205e402700e811600988ca06881a622e804a27289de00e88ea01da1ee3d3824211f805e3d88059009c026232863a0658cd60b181c21b288ba01289ca277a1ee34a8f4e02d84028938a8a2bc824237589fa815907502dcf4e02d862a04e8396020411723288ae021855204881ea0454123258888d045c8ae021803a22e8fda22888be23483be11b8349016c3f6267403b00e8116085816e0d288ca152804a22e805a069812201d85de07c899e0c183e222e804a27788ca06981720d281c2083829a1008af22a284463d3824227e906907ccb9e0f881fe0a68f09048c64a082847a58e82d201786b2081405b00e8216232805a192820a0b3405b00e811608588ca04882ce162860a009846a1608059048c04a01d803a045821605b88ca15288ae021812205d812e11a805e07f83a1048c8ca174863a06588ba01289de26d816e0d281f200b84ae08782c68028122086899d087c8ca18e81961b288ba01289de070820e0a984022bc83863308fea35491b619541f3012807622e83a2177861a070820e33e88d21008a8620d416f23281f2068816e1578439085c11600e88ca0eb8642085864a08781a214f421f00e811623283ae1908216192847a087820a0e8421f19281a625f8325085c04a22e89de10082168a08d5246d8439085c40201288ba0ed8835045c21e0459f2a10e411700e81160eb8b8e33486422ba8d1e01288ba085421f00e81160eb8b8e33486422ba8d1e01288ba082821727784022a289fe14089c627241170458349081c10e0df411700e88ca152804a22e811682983ea070820a08381fe07c8076277840201781a611a821600980f60818121085c63a0a9985e065a36e2bc8385045cd1e00e88ca01288ba2348292045864a20d896610e411734788d20a4803a01288ba04582160b4411734788d20a4803a01288ba04582ce085c20a0f7883633e8439045c03a23281a2069829a32f83a100ec8ca22e803a1038d32045821622e804a26786ae28b4217103830e22e8f4e0bd81624f68d65045c03a15288ba2c284ee045840e34c8cb60c38d4206189c638b8b8235c831a4ea8eb62a983be2cd41171ab843900ec8ba00e804a27781862c1835a04584022a2a0863fe9ffe20d88ae049cfbe0214117212835a816803a065865a17a81160588cda03f927e1a8411700e85ea196835a81688ba01289de01d8b9e0f8a11e088a15a3c2403b0d682160458c0600e842e10d8c228778d3a05d41170d682166968b9e1b3832a03c802e0498f0903ccb120d682161d3805e0878672045847e03c46cf212819603f8cda1be835a085927e1c586a367483c26b3808e87746072aa8e7915ac55202144ef01288ba13b454f19a8175152c8ae) (ReplayFast.packedGroup 6 0x34d808515cc636021456f21a8571159c76a02145632cb8085060c182021455f24b8085156c742021403f00f8085154d756021453f25e808514bc772021452324c8085140c86a30e44bb360808512ac86a445449f6968085124d39a021445f11780850bac2ea021443346c80850fbcdea02143b73d580850e1c86a366436f21a857d0d9c88a021435b22080850d0c75a021432325880850a0c762021426b22c889e1088349092c83e086424714f86c108dcc5e66641fb2648341075d88a02141cf6ef8085050c7fa17f40ff1588085013c04e04c859503cd3d649f8ca63d38595031c01616140531578085002c05216d80f2002866a05080521c1864a00ca00603181960b6a2ae0e1a15a07540c700c83a9002c0322b781fa05080f21c1864a00ca00606581ce17c836e00282366d0400b00c80f2192870605081fa031819607385d61b18976091800a03f8f4e0bd4247031814203c81ce17586c6257808625d870600c819607ea00617c836e5829b9a7af9d927b0876e21d83223d79e462269fa20c4859a70141cf03c870600c819607e8142073824a0919b5a13284ce002960a6e6424b6a984ca133800a5829af9091c0f20928649073c0f200c81fa192a00614b9b41031c1fa05080f21c1864a00ca00603186c617685d6073826a582800a09184ca42a42476d682466a9426b0db9b9a0928bc5031c0f207e8706192803280181ce0319b42335823772e927e1249691031c1fa05080f21c1864a00c80c649f849200284ca5a49b59031c0f21998cd6050803207e860e2709ec274a9b9a7648c96031876e3d7a03212787de08d41cf07380f107ec0f21928b0a00c81f9050c0f2192803219d86720508b0a19f82825d382690a0c0f219d803219281422c2867e2bf8b760ed426b0ed840a0d6414303c866219c80521c1864a00c826a17c828205084920fb85810a0c0f209a85f219886721c180320a080860fb8c6632a86f200c80f219c866209a85f20a080860fb87060d98ced0fbda0a21c9d967648d9e766436712a8366013837d0a0c0f21988672223426b014a00603c8662075e25605d405303c8706192803280180a6026805219d866205d826a00281d6065426b2c281fb19f82d9075ca9e3359b9a0919af9014e00603c87060148cc202989c28db817615481fa10b405303c87061928032801819602683862c280520b640f300ca00609a81d603c809a0a0905503cc03203c9fd5075c03209a81d6130927e14041d709a84c28ef803203c9fd6801803607580a6026860a0fba2fd09ac03203ca00600d84ba10c8b2600c80f209a85ba140c55a0bd426b09a84ba1ad80320e285e6801803203c87e112ec26a00c80f281fa0061b08fd60fbc032801860a17e85e61a582310d9ccaa0fb4283029809a17e868e08c426b00ca006065826a15385e6142838909ae00600c85fa1a3850608cc2820b240f331c8c660e2403312e8232159803215d856e801836603c808612390561a08269123c67a230426b415834219b887213640f3130856603c82690d9e00600c857615b85020d9834203c84c2148848e203837d0d9c03215b857608ca00614088d215980f20eb85221238366154817647f86c50d9d056130808621c886e13685d60df836624e450313080f200c85221238501160c88e02144bb08c856600c83ae07384b908cc56603c803215d852215b848e8018232160808609ac55209a4233159a0061c18231160c196335837e20383663c383421b0887221b85da75d457b0d987be79b456700c80f20eb816211d841a0e7c21e3cf918a0c6436346d808509cc18635b829508ccc7289687e103cc0320eb8576148856e123a00608c819603c865a13a905503cc03215b848e03c839e0d8961e08c81962708237335842e03382724cd8b5503cc03208c81960eb852227080ae8768e223358f968aa842e08d84ba03380f22d5423300c83ae80182321c1803612e825731c8d3908cc0320eb816215d852215ba006212834a15984668768972211825609b80ae8aaa0f25ae95fa08ba1de08c9a566938d9e69445670d28bca2488719038c5de038454f0cf854b89685f9136c57a65b84da717453f07985f9140cf0e0df44eb3c3a39512ee0060bec60a0cf80a60cb42af212834900cc4ea1b28aea80189c216d80a602680ae00c864218e864a0ab819633684ba34a8dd641e8ffe2a88a8a0a588b216e904a30c8c7213b403316d80a613a86ca2baa0062708032065865a33680fe103974a41f8dd63478d2a05d820e15481f900cc5b602984ea1b28aea80189c21408dee00c81763478cd2807974100ccc7a37b870600c86ca2708cd280790d6400907e4308dd654d9fe639c8d520838096197889e3a1808615882520be450313a85b602b86ca2baa00641285020d28cd200e4503270884a20b8b8e334842e11c8d2a87ba2e238a8ac913bdb0a73383ca6e944eb80184ea31c860a02985b513ac9ee02987e112eccda0b8809640b8d6e1c4887e5878f3d))) (q (q (ReplayFast.packedGroup 6 0x23489960f583ea05e409f00a899a01c80a20aa802a1f985e61788cc202c9a7a49b809d02cc07200a85e21f981ca3bc9fda80c8f82125920a7139c36183864249e407317887e602882aa00a85e66d49a3e6cc899a01f80121908071004c7023df8f7a80c87c27a080123b340a719099e5028c02a36b87e617985e21768cc20288cde02980320a381d281b862d029c0a21788d16009997e288825672a40a33458cc20eb809b09583fd024c07e49d82cd01cc60e188927a6ce402b1f985da00a85e20099c76011ccd20eb402b1f985e6176802600a9aca0118cde0eb40471f985e600a85da011993e06580673348135011c7e6176802a17980266b280326b18a220eb402b1f98d161768cc200a80460958331011c02a17887e617680660538045019cc4233083060ec83d241587a61e387aa65899c267782e61ff9f19011c7e6176802a00c807a004815201981920118f366728ee63348105019c5e234587e61768cc213084e633790566568cf21a3a1fe12d8645011c1520048cc200a8cd21f985e61788d161768cf2615995a065853607999e6191836e67683620c7402b1f985e617885da0b08c421f9802a05483ca0ec878a1308cde04c886500ac0261f985da3458256011807a31080666e387aa01c83d23c98f320538012007a04a126802a6ca80920b189926dd835a88d9b71024c0921f985da10d858a183815e6d580da1a2805e6dd82e621b9b71019c07a1f985e617885da10d82aa05a9e0e1ea80720f48f26004801e81280d200a9be2024805e0b99dc637787560988115011ddea0aa9b79009ccc22ba8daa37082da00987e61768d1617885e60959dfe77d9ac671c827e310807a01183ca1159b7a3cc8f3612a849a7f682c600189922c082ae77440471ea878e77e872277040273708db60098046675828a3708db6009804667582da77c801a8019c7e2ba83ce78b8cc206786c202e86925ab904215b8e961ff8365011cdc20b68db60099df20da802637082da36d9df2801860a2ba83ce029832e0bd9c7d009c01a0b68db610d85d6174802619b8d1a0118b0a09f865a0a282666bd9b226539a52026811a150848205a965203885aa0f983720fe40470b6801a17585d20098db60119af672c8c4201982a613f9b96749815213383b1019cdb62ba8cc202c9a05011c01a18e82da17585d20098db60119a96019994e06780ba0308bea6ab406700685d21758db60119a9618e82da00984fe6ab84ce0654047006863a0b685d6174802619b8db601181520198c420c183b20f28cde13387aa1e380a213f85421208132752857a74540a310a859e67b4067011815200682da17585d2009866e36d9ce60199bce0f18ef23b880a26618a26335a011028c09a028406700685d236d9ce6011863a0b685d6009866e02b84667388066028c4fe71180a20dc9fd5028c1c272883ea19385cd019c2da00685d6174802619b8db6330998628980663bc8f8e3b8a012028859e29092727239ca21f7886e1d44047006863a0b685d6174802636d8cc20119b4a0a986aa0288195011c01a18e82da17585d20098db601187a61ea81ba0a986aa10a819506edb2e1199bb5011c07a310801a18e82da17585d2009866e36d84560f48f320538012126838606782c60119bba26489a66e4404736d8cc20a986aa0118195009cdaa36d8aea3309eae6c6861e09f8c4200983ca0f49bb200482a60678405009c7a61ea9c1a1199ef9006cdb60b68daa006802659081660969ead009cdb636a82da009883a2f9a0067ab402700682da36a8db60098be61559ead009c01a36d82da2ba8cc219b872e25180266bd85c272c851216480b328983fd009c0268018631009ce968018025006c2da3708db62ba83ce77c883a06e860a6b48c8202c87f6006827e27b813506ec0a605981b90bdc11204d81962fa89a90b6ca1a2708aea330822a2ba8cc22708a1a0ff82da04d83390abce968d68d8a08ac13a10441b77bf812b06b8d6a085408704a808622c82ad04ac89e06d840a1c4808604a81263a1412b065812a06d8096102822a1c484fa11841b734a8b0606580861bf8cd6102889e375899241d907e1e7903e5e9a42237e8b56049821504ac0862e7840a04a8aea2c182da0bd83f21c4412b102819633580861bf812a34a889e375849e217412b0218712227849d021c41a04a830e3cf808611c86fe34a90ae06d8319087cc7286d83a906dccc233481ea3d3816204e9ed60209262104412b106808633088b63348cd63d38196165889e111843a157839e058813a020811a04a856614b408711c889e1bf841a1028f3e06d84fa10f8d2a37590763db879e1e6830e15f84920d88086087853a35481c22d244732c18471172c0ee41045b7792886e79c4233179869e08c45ab1c99651169c52a0b5459b78e8e7678b459708180ce06d43df05683dd104cf4e16a42ff11f82fd021c412021412f04b8085048c122021458b21aa3ad15fcf9a021426321a8261039c0e60214577) (ReplayFast.packedGroup 6 0x2c0809a08d8091026c1723478b0281187e6179973602186420a882922f78a8a3858226354860608581ae1af8e660c840930038cd27b1404701180920109012425a34e1f985e68cc8172347800e00d8d3a31c809a2ba83ae05880865cd82962a28606399857605ea4162d4a09d026c3fe856809a13081361418b0674d9cc67679ba20939e95011c0923d38042425a34e1f985e68cca35a003809a0208186011923286d813a05883b9020cf4e02188b20eb81360d280821b0882e11f84bd011c612185880a87d84be03b80460bf409b9088195024c0424258cc22d040438cc8cbe8d387e6179817216c8ffe347800e024808e06981a20069ff22bc8aae2ba8b0227080420ff8fb633280363d1842618491d6185404304d811204c805e11a85820a08141006c7e6179a3328d6800e0068cd208d820e7bd9e1e07a86de0488095006c00e1f981a6006820e22ca34e8cc804230c899a026409f0eb83fd026dc862759df9019c6de63d9c8645b9df9010c20e8d387e6179a3320038d3a86d803602586de18586127219dfa4758602275401b083a34e8cc87e600c916a0878c720b88d3a86d803602586de35b9e31003cdee0038cc22d09096006804214782c205c80928cf8065024c02a2c18d2a7fc4067006800e010851e0318c6201994126664067248801a003804214782c2069833e059853232f87d21ef83ae3d382422dc847e0bb805d010da02003401b003852a680400f248a33e00680421f3800e019863a0cf80920ad86c219099e62f28d0d024c7ce0038042006882e019863a0e28cca0cf8cbe06981a21ef87d237b807e3348b42504909616c808e1088d8e3648092043805e0bb85522da8e962f440930e286c2873904101fc1363d386c2020869217240671f988b60058d2e08382b20ae9f768d183fd006c04200389221f382c218e87e65ee82de0068cd20eb816d010c00e010892202181f2077802a34a8b0637b878a1f3882e21282c208682061b28e2a2e59f268b890963318cce16ca102015ce7a0238e5e3989f9e0b1404305c800e37b802a0218b0634a9ff242580423928e2a086882e24840432e19735003c196003892237b8cd62d0909616c87be0238365003c00e0658042015814641589a68cf8bca13740571f38921003cdee0658cd62d090921e7804201f88d220297a621587ce1ef800e07a83260c28986019a35a12c400f01f8056202800e37b81963358b4242585b22e784ea023832101fc05601f80920158dee0658cd62d0909616c804221587d22e7a0160d7808e15640930658cd601081ea79e809221587ce1ef830a037866286f8239024c05601fc832248405737b81963358b4242585b201088660df87ce1ef80563d3a33e01f880a02381d602496ae07a9ef23439a2a01981020c040930ed83460758bce679848e636407f0518a0207a808e0f8405701081960df88661f380561ef8dee3358b4242585b201f81ea02383e20d9408f399889e0838d2a39e407f0c28146205806606f40572068e3a07a8145010cdee01f80420658cd601c8922015837e1f78e3a07a809101cc1961be807101fc94e0e685c6219837e1e287be1f780f637b81963358b424288f523d3a33e01f81ea2f3809a34a9f7501fdc16736808e7944043010807e0df87de21987be03d8dee0658cd62d0909642885b23d4809207a809a34a8e7a0278e6631b83e28bf409f792887a073409b335820e1bd84f212188261e88711024c7be1f4878a2539c167369e528cf808f7ba8f1234a8f26083a04a227905101fc196248805737b894e04c8cde2d090a23d4838e0e4810a04780f61ef883201f82c21b284f20b08cde8cf80560bb81765ee805e192805222783a101fc10a04782b232fa33e0bb8016080404337b807e024808e25380421108099010ccbe010838e0e48092023894e1ef80d60bb805e059a33e0cf409b0cb833d010c092023813e010a1dd024c94e37b82c201fc6ca01cc19600a8cd62d08d2a2c196a9019c66219c80dd011c032020402b021820d008c1520ec40130118d163308066026802a0048dae1f985e617682ca01c85ae3cc849a1788d160098cc211e814a68482c208c84aa34e874a168898e0b180221ea96d501cc7e61798d160098cc209581f5019c06600a80121388195004c0a2004813606580720288012044813600a8dae17887e6176802633084d601f82aa7308bea456407f6d38bea6cc407302880120448136345825600a83ae36b87e617985e20099cc26a39caa2fa81ca49d9c3d004cd16028825600a8dae1f985e6178802601c9cc26a39caa0279c3e00480926d0401300985e201c802a0288cde7328dae730809e70f8d160959caa1f985e66a3807e1a7899a0048622726874a34e409f03685062fa40733378d16028825600a8dae1f985e617882aa065807272d9b4e6a681ca3bca0321258506712407302882aa3378d16095802a17887e6029807270e9b3e26686267e4849501cccde029807202882aa00a809e)) (q (ReplayFast.packedGroup 6 0x569b460a9933266081ee710405f19681963548c560179aba01b9a4e2b7854501bc2a64cc994a1329aa9017c3ca0f4815a31182a64cc84d9016c7e60048d52007800a014865a8cc8c7234e8d1600c803a006800672e9d926be80723158059014c01e31c801200685ba01b40230268639007c0521f9805e18e84c2001801a00e80920048d520038dfe37e8df20d2882e212809e0f68f3a007873e08f82222b2884222787f212192b21b08d5a06b852215a88f9007c01a001803a0178dfe00384c21f9809e0f68f268129fde37c805218e809200480b27849e227948f8676b85e66c580220ec9bae053801e0aa8756091858902cc00637f834a2128dfa07a823e227843a029c7a22d5409f001801a00e805e01487e618e9c7a266823d017c05e06540933158c5272b405f0018dfe001801a0178aea37e84162c08af2104813a0a4405f001803a014823e1bd8d1e375907e40f805e0eb86420248dfa0d2884220ca00e2b24093375908a3fd809228d8291024cdd64228ff641e9f462e091120b889c67028382103405f014803a00680061f9800e78085da8cc805d00ec01200680063358cd2065806e00e807b01e819501bcd528d687e600c800a0878272021863a02040130018dfe01b8c7286d80128cc87e6176801a0018df6024809a18e81963359da6734805a6c3409b2c18029024c7e631ca1b600280327b09cc27669b023358cd2056821e0ec808611d406f001803a001806e08f405f0249cba180805d01bc0121f9863a176801a001809e026889e01b83fe04c856211a409f00487e618e819619285da00680068d682be02780a612c880a22781d5029d1e6051a1b60dc81f9026c006026809f37f8349026c0128cc87e617680061e2809a86d9e927309d9a6c08c52016409b1e287e618e81968cc85da0068c32335805f7649afa72e805b05683d1004c01a00187e6347805e17987e230c8c7237f809a00e801201680a20279e01028d7b62c083fe04d81961bd9ace2a69ded016c20e0169afa3719cba6499e8e64a83d239b8fca2a581562ee409b8d68006006805e1f985e61f88c3200e8dfe1f985e6004809a08f809f1b78dfa227856a06b409b6b39e1a71e8ad20f29b81024c8b21ea820e6a49cba2a69cad017c05e01ccdfe001405f17e801a00d8072152805e0248cd22669e01024c08600682b61b08086190801a26689920d5818e86d86a608b405f15285fa0d280360218cbe00683ae017407317e803632f801a001a25a2ba834a017806f2c097b5017c7e602181a206983fe044805e227812d016cb0208a83c100dc23e001401b001a35a1f98d1e3308fb63178d12006a3328d38036014a36e6668dfe18a834a20b884a01683c209c821a0818dc65a999a9016cfb6344801a8d3a3321f980360148d1e8d68c5e345999a0018dfe37da36e1308532142862a37c8dfa34083ae3d3806e01c920e02486de676805a741409302580ca10940737209cc21b7832a2bc809501bdf5a01b844a06b86de5b3406f3c98f3a01b8d6e35881e2411406f06c84263578ed9016c0c201b4053001803b021823d006cfb6345a36e147852a17e40070068006065803a317851e14a87e100ec006065801a003803a0149b12016852609e9e1d016c26e689405300e808600181961f980521c18526015c4763348709014c03a02181f20778006065801a1f98d1e01487e230c805a1e2882e212821a0818cc67c9909616c8055016c01a00e8006065800e016850611b405b006805217ea35a1f9800e01c8092016850215a409300a8b067838ad21b440730d28086140856a016818678c9d0a72186521e39de60d69dcd014c006065801a003851a11b403b001819600687e6003863a01c803a004831617e8d1213d845a18481861ae86b6082817a14084320c8846a08683a607f403b01c800606587e618e801a8cb800e78780920d2850200e8c7614684f686d9a2675084d27bb403b17e9cd600e80521e39e4e0c4a3761b084a6117409301c820e00181961f9863a006845a20b87e20868c7238a973689d807b04d809d01cc00606587e618e801a00380722669e1d01cc7e618e801217e8047116804322c8349001c01a1f9800e010802a08386f6011807a17b85da3359cd66c48072001407b1f99ada787889e00180123ba831675b9fde2fe815a0de40733bc9fa201e889e22ca4560f79da9011c4c28db4043130a36e130801a1f98d1e01086ca1be86f606a804607f8e5a39e90b620480920a5404713087e6908909616c808e15a80e63448315010c00e13087e601180720d280420dfa422335909678785b2176808e0f881d5010c00e07a8041024c64208440731e28865011c04613087e6347800e01ca42233590a27878fca17b8dd618f8b0204c4047130a35a1f9800e03a80462e780723359e1e7bd864a07a84b238e81bd011c4c21f988660df8cd620287fe7879e7679385da21b81d5010ccd67bd401b010820e00a889e0064043010907a404a3328d68046) (ReplayFast.packedGroup 6 0x4c042002c01e005800a0048086192800614a8cc2000800e0088d2a2279f0239b8dfa00a837e0ed81ae21082162e5802500adf0237e927e1caa3be065883204ca23a0979d4e1329ce631a966209d81b5008c01e005800a0048086192800614a819633080020038096008802a20ca23a118848a7558e76753402b0df8f3e0ed8b963a18e5a009c8f63c640232278011007c0122278012005800614a81ea0028002003801e00887b61748469008d27e02180221ee843a00981ce0df40270bc8832033817d008c3ae1f6856204c8b62013401f1caa3be07a8c668018fd60fe858e83c81763a9835a1f6401b7c087aa1eb9ce616f9c21005c016021800a0018cc2000800e0088d2634a841637e961a270889e007801a02586de72188b2275834a49f882e2128035008c016021800a001800200388b2227834a01da2ae007833e006802207a968a7c09efe37e8129008c002002889e021801a0cf88b20d2800600383ee008859a113802600f4023000889e22c834a00383ee0cf800a021801a00180221a681c600989927774023000800a2278086006800622c834a01da2ae003802230c802678a9df27899c7e37c8dfa26c841e02281ae3c98d623569045009c6de06a809606ba1ee1284023000889e0d188b20d2800e0fb800a0cf80fe1828166021801a0018cbe00f82520fe8b26329835a1f682f200886de0a6a0fe06b402378aa1da37e80a5007c0160218006000800e31a851e598819649f8cee1bd83ae329859a03c804e07a83463c5401700280063308002003820e34a80120d2850237f9f0278a8b4207a90967d197362e18b3a1e99ce231a851e598891a15c81a9004c78a000820e34a800a0018cc2003973608f842e2e18b424259f4616c8b3a0238e7a0b18e5e3eb9fa23e3808a8c89ce21ed9e55002c006000800e16188b634b800a06586e6004823e78a401300088b634b800e004823e7c040130008006161800a49f872e1698d2e22a88b600381ea0eb84ba08f85162f59ed28b396420a78ade0f0400b147852a005400700189c2004800a22d842d002c0120028006000800e00c80be008800e0008012001803202fa0064b5800a0cf82fa0e2840236f9cce7b987aa0d2882e07a807e3a59f7679c898e08340130028006000800e004a00600c801e0cf82fa0e280262688e7672f87aa0d2882e334807d007c52618e87060218055004c00a00189c216188b620b821a38a8f965cd400b0018002065a0060028586005872e22a8cd606697ba03e8259002c0068018196000800e00c800a0e2833a10086f606a820e1238d2a74e84c6733400b0658cd6000800600c800a1928012801819600392d67339ee631587aa0d2802a68784ca74e802e1ff880a16d801d00bc4ae8e584b200b8bf6018402b0a982b213b401f00c800e0d081ea1f683460f880ae14f82ea15481d6060837687399e5004c01236d8da20038006801801e0008d2a083800a0658e7622c9eee0d2802a18fa2027f28f9220ca19500ac2a60ac9baa0b49b11007ce767354013000800e004833a02a40130658cd67af400b801819600a809a0be8d2a0b5865a00c800a72f9ebe12384ce74b40070019736004801e065851a14380060838d2a000800e08f9eb278a9a3227183fe0a183ad007c002001800e007401300080060038012065801f0838d2a08f8cd67b9401300197361308002001820e34a800e2c8823e7ac993273889ce27489c62e180121e2882e212821a0818e2a7c9834e40f84524298fe240090c23cc89fa0238e7a12684122ec82c606283ad004c20e34a823e0d287a6707a0fe0928335001c0020038006004801e02188b618e84c237e803a011804a3348d9e36e81360199e321b0848e025404b02188b618e9e1e09a86de02540477ac9ce27b98cd245b403b22d8086227a1ee006808604d88b618e80823d3804900dcb8637e88b602184623cfa0fe65982f222790921f6801a3cb873e4738095007c01200380020018c8622d808606586f637e8cd69089ea673592d67879ee64288c4a07a88b2227864a34a8fca0d28eaa02589d60fb8ed20b886420769ec63689eed006c64a02d40130038006004801a22c834a1f68002227800e0fd856207a81262d74013004801b001800202188b618e833e130800e227856a06b86de01e8cd21004013003800222c889e0d287ba0fd81ea10e8b5d001c00600487ca01040130218002003801206586f622d8dfa3359ee60d4889e34a85d201a839676a401322d8045001c8b6000800e01188b60658cd61bd84024b585d207a889e1248b5d000c03602180122ba800231da1b61f9a00617b85e200680063478dfe0d2845a1ed819633586f64199dee7589dca37581ea21d907e0eb834640fa00e0ef401300087e617b801a01c834a116819680185f60018dfa335973631380860289e01000c01e31c8d3a345854e014801e31c8d3a34587e60048d52002803200e801a001a35a8cc865a01680021ea805d000dc5e6a48002))))) (q (ReplayFast.packedGroup 1 0x38002001800a0d280120838d2a006800a004820e34a85020d28006005852a06586ca3308a4e07a834637fa42235490a23f28dc9) (ReplayFast.packedGroup 0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1.H2 := by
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
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z255:=zu 5 0 [4,13,21] (by decide)
  have Z256:=zu 5 0 [4,13,37] (by decide)
  have Z257:=zu 5 0 [4,21,37] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z314:=zu 6 0 [4,14,22] (by decide)
  have Z315:=zu 6 0 [4,14,38] (by decide)
  have Z317:=zu 6 0 [2,14,22] (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z326:=zl 6 0 [4,2,14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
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
  have Z362:=zu 7 0 [6,15,39] (by decide)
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
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z376:=zl 7 0 [6,5,3,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z466:=zu 9 0 [8,13,41] (by decide)
  have Z469:=zu 9 0 [8,25,41] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z477:=zu 9 0 [13,1,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z673:=zu 13 0 [12,15,5] (by decide)
  have Z674:=zu 13 0 [12,15,29] (by decide)
  have Z679:=zu 13 0 [12,5,29] (by decide)
  have Z682:=zu 13 0 [15,9,5] (by decide)
  have Z683:=zu 13 0 [15,9,29] (by decide)
  have Z685:=zu 13 0 [15,5,29] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z727:=zu 14 0 [15,12,30] (by decide)
  have Z730:=zu 14 0 [15,10,30] (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z778:=zu 15 0 [14,13,11] (by decide)
  have Z779:=zu 15 0 [14,13,7] (by decide)
  have Z780:=zu 15 0 [14,13,31] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z788:=zu 15 0 [13,11,7] (by decide)
  have Z789:=zu 15 0 [13,11,31] (by decide)
  have Z791:=zu 15 0 [13,7,31] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z898:=zu 17 0 [19,25,49] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z925:=zu 17 1 [19,1,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z929:=zu 17 1 [25,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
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
  have Z1010:=zl 19 0 [18,17,23,27,3] (by decide)
  have Z1014:=zl 19 0 [18,23,27,3,51] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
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
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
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
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1228:=zu 23 1 [22,21,19] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1230:=zu 23 1 [22,21,7] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1235:=zu 23 1 [22,31,7] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1241:=zu 23 1 [21,31,7] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1261:=zu 24 0 [25,28,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1441:=zu 27 1 [26,25,19] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1450:=zu 27 1 [25,31,19] (by decide)
  have Z1451:=zu 27 1 [25,31,11] (by decide)
  have Z1453:=zu 27 1 [25,19,11] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
  have Z1460:=zl 27 1 [26,25,31,19,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1473:=zu 28 0 [29,24,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1529:=zu 29 0 [28,13,61] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1535:=zu 29 0 [31,13,61] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1538:=zu 29 0 [25,13,61] (by decide)
  have Z1539:=zu 29 0 [21,13,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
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
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1593:=zl 30 0 [31,28,26,22,14] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1669:=zu 31 1 [27,23,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1743:=zu 33 0 [35,37,49] (by decide)
  have Z1748:=zu 33 0 [37,41,49] (by decide)
  have Z1749:=zu 33 0 [37,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1773:=zu 33 1 [35,49,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1860:=zl 35 0 [34,33,39,51,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1968:=zl 37 0 [36,33,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2475:=zu 47 1 [45,39,63] (by decide)
  have Z2478:=zu 47 1 [43,39,63] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2633:=zu 51 0 [50,55,59] (by decide)
  have Z2637:=zu 51 0 [50,59,19] (by decide)
  have Z2639:=zu 51 0 [49,55,59] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2736:=zu 53 0 [52,55,61] (by decide)
  have Z2745:=zu 53 0 [55,49,61] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2790:=zu 54 0 [55,52,38] (by decide)
  have Z2791:=zu 54 0 [55,52,22] (by decide)
  have Z2793:=zu 54 0 [55,50,38] (by decide)
  have Z2794:=zu 54 0 [55,50,22] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2862:=zl 55 0 [54,53,51,63,23] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2947:=zu 57 0 [56,59,61] (by decide)
  have Z2957:=zu 57 0 [59,61,49] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2959:=zu 57 0 [59,61,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3165:=zu 61 0 [60,57,29] (by decide)
  have Z3167:=zu 61 0 [60,53,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3242:=zu 62 1 [63,58,54] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3300:=zu 63 1 [62,47,31] (by decide)
  have Z3312:=zl 63 1 [62,61,59,55,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3323:=zb 0 3 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3327:=zb 0 5 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3382:=zb 6 0 (by decide)
  have Z3385:=zb 6 2 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3397:=zb 7 4 (by decide)
  intro h16 h30 h56 h60 h62 h78 h92 h110 h112 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u94 := (R u30 (m.sepC 29 (by decide)) 30)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u111 := (R u110 (R u109 (zu 44 1 [45,46] (by decide)) 109) 110)
  have u105 := (R u110 (R u109 (zu 44 1 [45,40] (by decide)) 109) 110)
  have u101 := (R u110 (R u109 (zu 44 1 [45,36] (by decide)) 109) 110)
  have u125 := (R u110 (R u109 (zu 44 1 [45,60] (by decide)) 109) 110)
  have u77 := (R u110 (R u109 (zu 44 1 [45,12] (by decide)) 109) 110)
  have u46 := (R u110 (m.sepC 45 (by decide)) 110)
  have u106 := (R u112 (R u110 (R u109 (zu 45 1 [44,47,41] (by decide)) 109) 110) 112)
  have u102 := (R u112 (R u110 (R u109 (zu 45 1 [44,47,37] (by decide)) 109) 110) 112)
  have u126 := (R u112 (R u110 (R u109 (zu 45 1 [44,47,61] (by decide)) 109) 110) 112)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u64 := (R u62 (R u60 (R u56 (zu 63 0 [61,59,55] (by decide)) 56) 60) 62)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s30659 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 37 2 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R u16 Z782 16),(zp true [11,19,25] [] 0 0 (by decide)),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u92 Z1389 92),(zp true [22,28,35] [] 0 0 (by decide)),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [9,30,63] [] 0 0 (by decide)) u64 64),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨Z161,(zp true [7,22] [32] 0 1 (by decide)),Z161,Z161⟩,⟨Z1022,(R (R (zp true [13,19,37] [] 0 0 (by decide)) u78 78) u102 102),Z1022,Z1022⟩,⟨Z1584,(zp true [31,38,62] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨Z2681,(zp false [18,23,53] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨Z332,(zp true [25,28] [16] 1 0 (by decide)),Z332,Z332⟩,⟨(R Z1145 u94 94),(zp true [14,19,31] [] 0 0 (by decide)),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1807,(zp false [3,33,39] [] 0 0 (by decide)),Z1807,Z1807⟩,⟨(R u60 Z2962 60),(zp false [23,39,51] [] 0 0 (by decide)),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z471,(zp true [7,19,25] [] 0 0 (by decide)),Z471,Z471⟩,⟨Z1222,(zp true [19,28,31] [] 0 0 (by decide)),Z1222,Z1222⟩,⟨(R u56 Z2061 56),(zp false [5,39,54] [] 0 0 (by decide)),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨Z3388,(R (zp false [53,57,63] [] 0 0 (by decide)) u64 64),Z3388,Z3388⟩⟩⟩,⟨⟨⟨bk65.1.1.2.1.2.1,(zb 42 5 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z898,(zp true [11,21,62] [] 0 0 (by decide)),Z898,Z898⟩,⟨(R u92 Z1450 92),(R (zp true [22,41,62] [] 0 0 (by decide)) u106 106),(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨bk49.1.2.1.2.1,(zp false [17,18,51] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨Z190,(zp true [11,62] [32] 0 1 (by decide)),Z190,Z190⟩,⟨Z1064,(R (zp true [13,22,28] [] 0 0 (by decide)) u78 78),Z1064,Z1064⟩,⟨Z1605,(zp false [3,5,33] [] 0 0 (by decide)),Z1605,Z1605⟩,⟨(R (R Z2783 u102 102) u120 120),(zp false [18,51,57] [] 0 0 (by decide)),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨Z353,(zp true [31,38] [32] 0 0 (by decide)),Z353,Z353⟩,⟨Z1162,(R (zp true [14,22,41] [] 0 0 (by decide)) u106 106),Z1162,Z1162⟩,⟨Z1866,(zp false [5,6,20] [] 0 0 (by decide)),Z1866,Z1866⟩,⟨(R (R u60 Z3073 60) u64 64),(R (zp false [24,30,63] [] 0 0 (by decide)) u64 64),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R (R Z511 u78 78) u106 106),(zp true [7,22,25] [] 0 0 (by decide)),(R (R Z511 u78 78) u106 106),(R (R Z511 u78 78) u106 106)⟩,⟨Z1255,(zp true [21,22,26] [] 0 0 (by decide)),Z1255,Z1255⟩,⟨bk43.2.1.1.1.1,(zp false [6,17,39] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,(zb 18 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 55 3 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z934,(zp true [11,28,35] [] 0 0 (by decide)),Z934,Z934⟩,⟨Z1503,(R (R (zp true [25,37,41] [] 0 0 (by decide)) u102 102) u106 106),Z1503,Z1503⟩,⟨bk113.1.2.1.2.1,(zp false [17,23,54] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨Z261,(R (zp true [13,31] [32] 0 1 (by decide)) u78 78),Z261,Z261⟩,⟨Z1095,(R (zp true [13,26,31] [] 0 0 (by decide)) u78 78),Z1095,Z1095⟩,⟨Z1621,(zp false [3,17,51] [] 0 0 (by decide)),Z1621,Z1621⟩,⟨Z2831,(zp false [20,30,53] [] 0 0 (by decide)),Z2831,Z2831⟩⟩,⟨⟨Z369,(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),Z369,Z369⟩,⟨Z1183,(R (zp true [14,31,41] [] 0 0 (by decide)) u106 106),Z1183,Z1183⟩,⟨Z1888,(zp false [5,17,23] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨(R Z3232 u64 64),(zp false [30,54,57] [] 0 0 (by decide)),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u16 Z576 16),(zp true [7,28,38] [] 0 0 (by decide)),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1305,(zp true [21,28,31] [] 0 0 (by decide)),Z1305,Z1305⟩,⟨bk43.2.1.2.1.2.1,(zp false [6,23,51] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(zb 23 4 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 61 2 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z989,(R (zp true [13,14,25] [] 0 0 (by decide)) u78 78),Z989,Z989⟩,⟨(R u62 (R u30 Z1537 30) 62),(zp true [28,31,35] [] 0 0 (by decide)),(R u62 (R u30 Z1537 30) 62),(R u62 (R u30 Z1537 30) 62)⟩,⟨Z2628,(zp false [17,39,54] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨Z300,(R (zp true [14,37] [32] 0 1 (by decide)) u102 102),Z300,Z300⟩,⟨(R u30 Z1112 30),(R (zp true [13,31,62] [] 0 0 (by decide)) u78 78),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z1731,(zp false [3,23,24] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨(R u56 Z2859 56),(zp false [23,24,33] [] 0 0 (by decide)),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R Z400 u80 80),(R (zp true [7,13,28] [] 0 0 (by decide)) u78 78),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1199,(zp true [19,22,25] [] 0 0 (by decide)),Z1199,Z1199⟩,⟨Z2018,(R (zp false [5,20,63] [] 0 0 (by decide)) u64 64),Z2018,Z2018⟩,⟨Z3321,(zp false [39,51,54] [] 0 0 (by decide)),Z3321,Z3321⟩⟩,⟨⟨(R u30 (R u16 Z685 16) 30),(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),(R u30 (R u16 Z685 16) 30),(R u30 (R u16 Z685 16) 30)⟩,⟨Z1341,(R (zp true [21,37,62] [] 0 0 (by decide)) u102 102),Z1341,Z1341⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [6,57,63] [] 0 0 (by decide)) u64 64),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(m.conC 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 38 1 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R u16 Z789 16),(zp true [11,19,35] [] 0 0 (by decide)),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u92 Z1393 92),(zp true [22,28,62] [] 0 0 (by decide)),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨bk113.1.1.2.1.2.1,(zp false [9,51,57] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨Z174,(zp true [7,62] [32] 0 1 (by decide)),Z174,Z174⟩,⟨Z1027,(R (zp true [13,21,22] [] 0 0 (by decide)) u78 78),Z1027,Z1027⟩,⟨Z1589,(R (zp true [35,41,62] [] 0 0 (by decide)) u106 106),Z1589,Z1589⟩,⟨bk113.2.2.1.2.1,(zp false [18,24,51] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z336,(zp true [26,31] [16] 1 0 (by decide)),Z336,Z336⟩,⟨Z1149,(zp true [14,21,22] [] 0 0 (by decide)),Z1149,Z1149⟩,⟨bk107.1.1.2.2.2.2,(zp false [3,39,54] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),(R (zp false [23,39,63] [] 0 0 (by decide)) u64 64),(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z477,(R (zp true [7,19,41] [] 0 0 (by decide)) u106 106),Z477,Z477⟩,⟨Z1232,(R (zp true [19,28,41] [] 0 0 (by decide)) u106 106),Z1232,Z1232⟩,⟨Z2082,(zp false [5,51,57] [] 0 0 (by decide)),Z2082,Z2082⟩,(zb 9 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(m.conC 4 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z907,(R (zp true [11,22,41] [] 0 0 (by decide)) u106 106),Z907,Z907⟩,⟨(R u92 Z1460 92),(R (zp true [25,26,41] [] 0 0 (by decide)) u106 106),(R u92 Z1460 92),(R u92 Z1460 92)⟩,⟨bk49.1.2.2.2.2.2,(zp false [17,20,23] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(R (zp true [13,22] [16] 1 0 (by decide)) u78 78),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1070,(R (zp true [13,22,38] [] 0 0 (by decide)) u78 78),Z1070,Z1070⟩,⟨Z1609,(zp false [3,5,57] [] 0 0 (by decide)),Z1609,Z1609⟩,⟨Z2787,(zp false [18,54,57] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨Z357,(zp true [31,62] [32] 0 1 (by decide)),Z357,Z357⟩,⟨Z1166,(R (zp true [14,25,41] [] 0 0 (by decide)) u106 106),Z1166,Z1166⟩,⟨Z1874,(zp false [5,6,53] [] 0 0 (by decide)),Z1874,Z1874⟩,⟨(R (R u60 (R Z3077 u28 28) 60) u64 64),(R (zp false [24,51,63] [] 0 0 (by decide)) u64 64),(R (R u60 (R Z3077 u28 28) 60) u64 64),(R (R u60 (R Z3077 u28 28) 60) u64 64)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [7,22,62] [] 0 0 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1276,(R (zp true [21,22,37] [] 0 0 (by decide)) u102 102),Z1276,Z1276⟩,⟨bk43.1.2.1.2.2.2,(R (zp false [6,17,63] [] 0 0 (by decide)) u64 64),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,(zb 19 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 59 0 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z958,(zp true [11,31,35] [] 0 0 (by decide)),Z958,Z958⟩,⟨(R (R (R Z1517 u77 77) u94 94) u125 125),(R (zp true [25,41,62] [] 0 0 (by decide)) u106 106),(R (R (R Z1517 u77 77) u94 94) u125 125),(R (R (R Z1517 u77 77) u94 94) u125 125)⟩,⟨bk49.2.1.1.2.2.2,(zp false [17,24,57] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z268,(R (R (zp true [13,37] [16] 1 0 (by decide)) u78 78) u102 102),Z268,Z268⟩,⟨Z1099,(R (R (zp true [13,26,41] [] 0 0 (by decide)) u78 78) u106 106),Z1099,Z1099⟩,⟨(R u30 (R u16 Z1628 16) 30),(R (zp false [3,17,63] [] 0 0 (by decide)) u64 64),(R u30 (R u16 Z1628 16) 30),(R u30 (R u16 Z1628 16) 30)⟩,⟨(R Z2836 u120 120),(zp false [20,39,51] [] 0 0 (by decide)),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨(R u16 Z373 16),(zp true [7,11,25] [] 0 0 (by decide)),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1187,(R (R (zp true [14,37,41] [] 0 0 (by decide)) u102 102) u106 106),Z1187,Z1187⟩,⟨Z1949,(zp false [5,17,51] [] 0 0 (by decide)),Z1949,Z1949⟩,⟨Z3242,(zp false [33,39,54] [] 0 0 (by decide)),Z3242,Z3242⟩⟩,⟨⟨(R u92 Z605 92),(R (zp true [7,31,41] [] 0 0 (by decide)) u106 106),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u30 Z1313 30),(zp true [21,28,62] [] 0 0 (by decide)),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨bk43.2.1.1.2.2.1,(zp false [6,30,53] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,(zb 24 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 62 1 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z995,(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),Z995,Z995⟩,⟨Z1572,(zp true [28,31,62] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨(R u60 (R u56 Z2645 56) 60),(zp false [17,51,54] [] 0 0 (by decide)),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z314,(zp true [19,31] [16] 1 0 (by decide)),Z314,Z314⟩,⟨Z1122,(R (zp true [13,35,62] [] 0 0 (by decide)) u78 78),Z1122,Z1122⟩,⟨Z1749,(zp false [3,23,51] [] 0 0 (by decide)),Z1749,Z1749⟩,⟨(R (R u56 Z2865 56) u64 64),(zp false [23,30,33] [] 0 0 (by decide)),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨(R Z404 u80 80),(R (zp true [7,13,38] [] 0 0 (by decide)) u78 78),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1207,(R (zp true [19,22,37] [] 0 0 (by decide)) u102 102),Z1207,Z1207⟩,⟨Z2032,(zp false [5,23,53] [] 0 0 (by decide)),Z2032,Z2032⟩,⟨Z3325,(zp false [39,53,57] [] 0 0 (by decide)),Z3325,Z3325⟩⟩,⟨⟨(R u16 Z730 16),(R (zp true [11,13,62] [] 0 0 (by decide)) u78 78),(R u16 Z730 16),(R u16 Z730 16)⟩,⟨(R u92 Z1349 92),(zp true [22,25,28] [] 0 0 (by decide)),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u112 (R (R Z2486 u80 80) u111 111) 112),(zp false [9,17,57] [] 0 0 (by decide)),(R u112 (R (R Z2486 u80 80) u111 111) 112),(R u112 (R (R Z2486 u80 80) u111 111) 112)⟩,(zb 33 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.1.2,(zb 41 0 (by decide)),bk1.1.1.2.2.1.2,bk1.1.1.2.2.1.2⟩,⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [11,21,25] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1398,(R (zp true [22,31,41] [] 0 0 (by decide)) u106 106),Z1398,Z1398⟩,⟨bk113.1.1.2.2.2.1,(R (zp false [9,53,63] [] 0 0 (by decide)) u64 64),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨Z180,(zp true [11,31] [16] 1 0 (by decide)),Z180,Z180⟩,⟨Z1031,(R (zp true [13,21,31] [] 0 0 (by decide)) u78 78),Z1031,Z1031⟩,⟨Z1593,(R (zp false [23,63] [40] 0 0 (by decide)) u64 64),Z1593,Z1593⟩,⟨(R u62 (R u56 Z2736 56) 62),(R (zp false [18,30,63] [] 0 0 (by decide)) u64 64),(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨Z344,(zp true [28,31] [16] 1 0 (by decide)),Z344,Z344⟩,⟨Z1153,(R (zp true [14,21,37] [] 0 0 (by decide)) u102 102),Z1153,Z1153⟩,⟨Z1853,(zp false [3,51,54] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨Z2999,(R (zp false [23,51,63] [] 0 0 (by decide)) u64 64),Z2999,Z2999⟩⟩,⟨⟨Z484,(zp true [7,21,26] [] 0 0 (by decide)),Z484,Z484⟩,⟨Z1241,(zp true [19,31,38] [] 0 0 (by decide)),Z1241,Z1241⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [5,53,63] [] 0 0 (by decide)) u64 64),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,(zb 14 4 (by decide))⟩⟩,⟨⟨⟨Z35,(zb 48 2 (by decide)),Z35,Z35⟩,⟨Z922,(zp true [11,25,31] [] 0 0 (by decide)),Z922,Z922⟩,⟨(R (R u92 Z1464 92) u124 124),(zp true [25,28,62] [] 0 0 (by decide)),(R (R u92 Z1464 92) u124 124),(R (R u92 Z1464 92) u124 124)⟩,⟨bk113.1.2.2.1.2.1,(zp false [17,20,53] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(R (zp true [13,25] [16] 1 0 (by decide)) u78 78),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1077,(R (zp true [13,25,28] [] 0 0 (by decide)) u78 78),Z1077,Z1077⟩,⟨Z1613,(zp false [3,9,23] [] 0 0 (by decide)),Z1613,Z1613⟩,⟨(R u56 Z2794 56),(zp false [20,23,51] [] 0 0 (by decide)),(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨(R u16 Z361 16),(zp true [35,62] [32] 0 1 (by decide)),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1175,(R (zp true [14,26,41] [] 0 0 (by decide)) u106 106),Z1175,Z1175⟩,⟨Z1878,(zp false [5,9,23] [] 0 0 (by decide)),Z1878,Z1878⟩,⟨(R u62 bk45.2.2.2.1.2.1 62),(zp false [30,33,51] [] 0 0 (by decide)),(R u62 bk45.2.2.2.1.2.1 62),(R u62 bk45.2.2.2.1.2.1 62)⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [7,25,41] [] 0 0 (by decide)) u106 106),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1286,(zp true [21,25,31] [] 0 0 (by decide)),Z1286,Z1286⟩,⟨bk107.1.2.2.2.1.2,(zp false [6,20,39] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,(zb 20 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 59 3 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z968,(zp true [11,31,62] [] 0 0 (by decide)),Z968,Z968⟩,⟨(R u30 Z1525 30),(R (zp true [26,31,37] [] 0 0 (by decide)) u102 102),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨bk113.2.1.2.2.1,(zp false [17,30,53] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z276,(R (R (zp true [13,41] [16] 0 0 (by decide)) u78 78) u106 106),Z276,Z276⟩,⟨(R u30 Z1104 30),(R (R (zp true [13,28,37] [] 0 0 (by decide)) u78 78) u102 102),(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨(R u92 Z1658 92),(zp false [3,18,30] [] 0 0 (by decide)),(R u92 Z1658 92),(R u92 Z1658 92)⟩,⟨(R u56 Z2843 56),(zp false [20,51,53] [] 0 0 (by decide)),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z383,(R (zp true [7,11,41] [] 0 0 (by decide)) u106 106),Z383,Z383⟩,⟨Z1191,(zp true [19,21,22] [] 0 0 (by decide)),Z1191,Z1191⟩,⟨(R Z1964 u46 46),(zp false [5,18,23] [] 0 0 (by decide)),(R Z1964 u46 46),(R Z1964 u46 46)⟩,⟨(R (R Z3261 u111 111) u125 125),(zp false [33,51,54] [] 0 0 (by decide)),(R (R Z3261 u111 111) u125 125),(R (R Z3261 u111 111) u125 125)⟩⟩,⟨⟨bk45.1.1.1.1.1,(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1317,(R (zp true [21,31,41] [] 0 0 (by decide)) u106 106),Z1317,Z1317⟩,⟨bk107.2.1.1.2.2.1,(zp false [6,39,57] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(zb 26 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zp true [7,11] [32] 0 1 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1002,(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),Z1002,Z1002⟩,⟨Z1576,(R (zp true [31,35,37] [] 0 0 (by decide)) u102 102),Z1576,Z1576⟩,⟨Z2664,(zp false [17,53,57] [] 0 0 (by decide)),Z2664,Z2664⟩⟩,⟨⟨Z320,(R (zp true [21,37] [16] 1 0 (by decide)) u102 102),Z320,Z320⟩,⟨Z1128,(R (R (zp true [13,38,41] [] 0 0 (by decide)) u78 78) u106 106),Z1128,Z1128⟩,⟨Z1773,(R (zp false [3,23,63] [] 0 0 (by decide)) u64 64),Z1773,Z1773⟩,⟨bk113.2.2.2.1.2.1,(zp false [23,30,54] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zp true [7,14,21] [] 0 0 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R u56 Z1211 56),(zp true [19,25,31] [] 0 0 (by decide)),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R Z2047 u111 111),(zp false [5,30,51] [] 0 0 (by decide)),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z3353,(zp false [51,53,54] [] 0 0 (by decide)),Z3353,Z3353⟩⟩,⟨⟨(R (R (R Z772 u77 77) u80 80) u111 111),(zp true [11,14,25] [] 0 0 (by decide)),(R (R (R Z772 u77 77) u80 80) u111 111),(R (R (R Z772 u77 77) u80 80) u111 111)⟩,⟨Z1371,(zp true [22,26,28] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨bk49.1.1.2.1.2.1,(zp false [9,23,39] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(zb 34 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 42 0 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [11,21,35] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R u92 Z1442 92),(R (zp true [22,35,41] [] 0 0 (by decide)) u106 106),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨Z2522,(zp false [17,18,23] [] 0 0 (by decide)),Z2522,Z2522⟩⟩,⟨⟨Z185,(zp true [11,38] [32] 0 1 (by decide)),Z185,Z185⟩,⟨(R u92 Z1035 92),(R (R (zp true [13,21,41] [] 0 0 (by decide)) u78 78) u106 106),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1601,(zp false [53,57] [46] 0 0 (by decide)),Z1601,Z1601⟩,⟨(R u56 Z2750 56),(zp false [18,39,54] [] 0 0 (by decide)),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z349,(zp true [28,62] [32] 0 1 (by decide)),Z349,Z349⟩,⟨Z1157,(zp true [14,22,25] [] 0 0 (by decide)),Z1157,Z1157⟩,⟨Z1860,(zp false [3,53,57] [] 0 0 (by decide)),Z1860,Z1860⟩,⟨bk107.2.2.2.1.1,(zp false [23,54,57] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨(R (R Z507 u78 78) u106 106),(R (zp true [7,21,37] [] 0 0 (by decide)) u102 102),(R (R Z507 u78 78) u106 106),(R (R Z507 u78 78) u106 106)⟩,⟨(R Z1250 u120 120),(R (zp true [19,35,41] [] 0 0 (by decide)) u106 106),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R Z2176 u46 46),(zp false [6,17,18] [] 0 0 (by decide)),(R Z2176 u46 46),(R Z2176 u46 46)⟩,(zb 17 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(m.conC 3 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z930,(zp true [11,26,31] [] 0 0 (by decide)),Z930,Z930⟩,⟨(R u30 Z1468 30),(R (zp true [25,31,41] [] 0 0 (by decide)) u106 106),(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨bk113.1.2.2.2.1,(zp false [17,23,33] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨Z247,(R (zp true [13,28] [16] 1 0 (by decide)) u78 78),Z247,Z247⟩,⟨Z1090,(R (zp true [13,25,38] [] 0 0 (by decide)) u78 78),Z1090,Z1090⟩,⟨Z1617,(zp false [3,17,23] [] 0 0 (by decide)),Z1617,Z1617⟩,⟨Z2807,(R (zp false [20,23,63] [] 0 0 (by decide)) u64 64),Z2807,Z2807⟩⟩,⟨⟨Z365,(R (zp true [37,62] [32] 0 1 (by decide)) u102 102),Z365,Z365⟩,⟨Z1179,(zp true [14,28,62] [] 0 0 (by decide)),Z1179,Z1179⟩,⟨Z1884,(zp false [5,9,57] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨(R u62 (R u30 Z3167 30) 62),(zp false [30,51,53] [] 0 0 (by decide)),(R u62 (R u30 Z3167 30) 62),(R u62 (R u30 Z3167 30) 62)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [7,26,41] [] 0 0 (by decide)) u106 106),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1299,(zp true [21,26,28] [] 0 0 (by decide)),Z1299,Z1299⟩,⟨bk107.1.2.1.2.2.1,(zp false [6,23,24] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(zb 22 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(m.conC 1 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z984,(R (zp true [11,41,62] [] 0 0 (by decide)) u106 106),Z984,Z984⟩,⟨(R u62 (R u30 Z1532 30) 62),(R (R (zp true [26,37,41] [] 0 0 (by decide)) u102 102) u106 106),(R u62 (R u30 Z1532 30) 62),(R u62 (R u30 Z1532 30) 62)⟩,⟨bk113.2.1.1.2.1,(zp false [17,33,53] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨(R Z296 u102 102),(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1108,(R (zp true [13,31,35] [] 0 0 (by decide)) u78 78),Z1108,Z1108⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [3,18,54] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨(R u56 Z2850 56),(zp false [20,53,57] [] 0 0 (by decide)),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z391,(R (zp true [7,13,21] [] 0 0 (by decide)) u78 78),Z391,Z391⟩,⟨Z1195,(zp true [19,21,35] [] 0 0 (by decide)),Z1195,Z1195⟩,⟨(R Z1969 u46 46),(zp false [5,20,23] [] 0 0 (by decide)),(R Z1969 u46 46),(R Z1969 u46 46)⟩,⟨Z3317,(zp false [33,53,57] [] 0 0 (by decide)),Z3317,Z3317⟩⟩,⟨⟨(R u30 (R u16 Z674 16) 30),(R (zp true [11,13,25] [] 0 0 (by decide)) u78 78),(R u30 (R u16 Z674 16) 30),(R u30 (R u16 Z674 16) 30)⟩,⟨Z1327,(R (zp true [21,35,41] [] 0 0 (by decide)) u106 106),Z1327,Z1327⟩,⟨bk45.1.2.1.2.2.1,(zp false [6,53,54] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(zb 29 3 (by decide))⟩⟩,⟨⟨⟨Z139,(zp true [7,14] [32] 0 1 (by decide)),Z139,Z139⟩,⟨(R Z1014 u28 28),(R (zp true [13,19,26] [] 0 0 (by decide)) u78 78),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1580,(R (zp true [31,37,38] [] 0 0 (by decide)) u102 102),Z1580,Z1580⟩,⟨(R Z2677 u120 120),(zp false [18,20,57] [] 0 0 (by decide)),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z328,(zp true [22,31] [16] 1 0 (by decide)),Z328,Z328⟩,⟨Z1137,(zp true [14,19,22] [] 0 0 (by decide)),Z1137,Z1137⟩,⟨(R Z1781 u106 106),(zp false [3,24,57] [] 0 0 (by decide)),(R Z1781 u106 106),(R Z1781 u106 106)⟩,⟨(R u62 (R u60 Z2947 60) 62),(zp false [23,33,53] [] 0 0 (by decide)),(R u62 (R u60 Z2947 60) 62),(R u62 (R u60 Z2947 60) 62)⟩⟩,⟨⟨Z459,(R (zp true [7,14,41] [] 0 0 (by decide)) u106 106),Z459,Z459⟩,⟨Z1218,(zp true [19,26,28] [] 0 0 (by decide)),Z1218,Z1218⟩,⟨(R u56 Z2052 56),(zp false [5,33,51] [] 0 0 (by decide)),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨Z3375,(R (zp false [51,54,63] [] 0 0 (by decide)) u64 64),Z3375,Z3375⟩⟩,⟨⟨(R (R Z776 u77 77) u111 111),(R (zp true [11,14,41] [] 0 0 (by decide)) u106 106),(R (R Z776 u77 77) u111 111),(R (R Z776 u77 77) u111 111)⟩,⟨(R Z1384 u28 28),(zp true [22,26,38] [] 0 0 (by decide)),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u49 Z2505 49),(zp false [9,23,57] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zb 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 37 3 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨(R u16 Z783 16),(zp true [11,19,26] [] 0 0 (by decide)),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u92 Z1390 92),(R (zp true [22,28,37] [] 0 0 (by decide)) u102 102),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨bk113.1.1.1.1.2.1,(zp false [9,39,51] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨Z164,(zp true [7,31] [32] 0 1 (by decide)),Z164,Z164⟩,⟨(R u92 Z1023 92),(R (zp true [13,19,38] [] 0 0 (by decide)) u78 78),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1585,(R (zp true [31,41,62] [] 0 0 (by decide)) u106 106),Z1585,Z1585⟩,⟨bk49.2.2.1.1.2.2,(zp false [18,23,54] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z333,(zp true [25,31] [16] 1 0 (by decide)),Z333,Z333⟩,⟨(R Z1146 u94 94),(zp true [14,19,35] [] 0 0 (by decide)),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨bk107.1.1.2.1.2.2,(zp false [3,33,53] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨(R u62 Z2965 62),(zp false [23,39,53] [] 0 0 (by decide)),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z472,(zp true [7,19,26] [] 0 0 (by decide)),Z472,Z472⟩,⟨Z1228,(zp true [19,28,35] [] 0 0 (by decide)),Z1228,Z1228⟩,⟨(R u56 Z2065 56),(R (zp false [5,39,63] [] 0 0 (by decide)) u64 64),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨Z3397,(R (zp false [54,57,63] [] 0 0 (by decide)) u64 64),Z3397,Z3397⟩⟩⟩,⟨⟨⟨bk65.1.1.2.1.2.2,(zb 44 0 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z904,(zp true [11,22,25] [] 0 0 (by decide)),Z904,Z904⟩,⟨(R u92 Z1451 92),(zp true [25,26,28] [] 0 0 (by decide)),(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨bk49.1.2.2.2.1,(zp false [17,18,53] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨Z192,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),Z192,Z192⟩,⟨Z1065,(R (zp true [13,22,31] [] 0 0 (by decide)) u78 78),Z1065,Z1065⟩,⟨Z1606,(zp false [3,5,39] [] 0 0 (by decide)),Z1606,Z1606⟩,⟨(R (R (R Z2784 u102 102) u120 120) u126 126),(R (zp false [18,51,63] [] 0 0 (by decide)) u64 64),(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z354,(zp true [31,38] [32] 0 1 (by decide)),Z354,Z354⟩,⟨Z1163,(zp true [14,25,28] [] 0 0 (by decide)),Z1163,Z1163⟩,⟨Z1867,(zp false [5,6,23] [] 0 0 (by decide)),Z1867,Z1867⟩,⟨(R (R u60 (R Z3074 u28 28) 60) u64 64),(zp false [24,39,51] [] 0 0 (by decide)),(R (R u60 (R Z3074 u28 28) 60) u64 64),(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩⟩,⟨⟨Z512,(zp true [7,22,28] [] 0 0 (by decide)),Z512,Z512⟩,⟨Z1258,(zp true [21,22,28] [] 0 0 (by decide)),Z1258,Z1258⟩,⟨bk43.1.2.2.2.1.1,(zp false [6,17,51] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,(zb 18 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(m.conC 9 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z936,(R (zp true [11,28,37] [] 0 0 (by decide)) u102 102),Z936,Z936⟩,⟨(R (R Z1514 u94 94) u125 125),(R (zp true [25,37,62] [] 0 0 (by decide)) u102 102),(R (R Z1514 u94 94) u125 125),(R (R Z1514 u94 94) u125 125)⟩,⟨Z2574,(zp false [17,23,57] [] 0 0 (by decide)),Z2574,Z2574⟩⟩,⟨⟨Z262,(R (zp true [13,35] [16] 0 0 (by decide)) u78 78),Z262,Z262⟩,⟨Z1096,(R (zp true [13,26,35] [] 0 0 (by decide)) u78 78),Z1096,Z1096⟩,⟨Z1624,(zp false [3,17,53] [] 0 0 (by decide)),Z1624,Z1624⟩,⟨Z2833,(zp false [20,30,57] [] 0 0 (by decide)),Z2833,Z2833⟩⟩,⟨⟨(R u16 Z370 16),(zp true [7,11,19] [] 0 0 (by decide)),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1184,(zp true [14,31,62] [] 0 0 (by decide)),Z1184,Z1184⟩,⟨Z1889,(zp false [5,17,24] [] 0 0 (by decide)),Z1889,Z1889⟩,⟨(R Z3234 u64 64),(R (zp false [30,54,63] [] 0 0 (by decide)) u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z589 u28 28),(R (zp true [7,28,41] [] 0 0 (by decide)) u106 106),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1306,(zp true [21,28,35] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨(R u60 bk43.2.1.2.2.1.1 60),(zp false [6,23,53] [] 0 0 (by decide)),(R u60 bk43.2.1.2.2.1.1 60),(R u60 bk43.2.1.2.2.1.1 60)⟩,(zb 24 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 61 4 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z990,(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),Z990,Z990⟩,⟨(R u62 (R u30 Z1538 30) 62),(R (zp true [28,31,37] [] 0 0 (by decide)) u102 102),(R u62 (R u30 Z1538 30) 62),(R u62 (R u30 Z1538 30) 62)⟩,⟨(R u60 (R u56 Z2633 56) 60),(zp false [17,39,57] [] 0 0 (by decide)),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨Z308,(zp true [14,38] [32] 0 1 (by decide)),Z308,Z308⟩,⟨(R u30 Z1113 30),(R (R (zp true [13,35,37] [] 0 0 (by decide)) u78 78) u102 102),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z1742,(zp false [3,23,30] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨(R (R u56 Z2861 56) u64 64),(zp false [23,24,39] [] 0 0 (by decide)),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R Z401 u80 80),(R (zp true [7,13,31] [] 0 0 (by decide)) u78 78),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1200,(zp true [19,22,26] [] 0 0 (by decide)),Z1200,Z1200⟩,⟨Z2020,(zp false [5,23,33] [] 0 0 (by decide)),Z2020,Z2020⟩,⟨Z3322,(zp false [39,51,57] [] 0 0 (by decide)),Z3322,Z3322⟩⟩,⟨⟨(R u30 Z688 30),(R (R (zp true [11,13,37] [] 0 0 (by decide)) u78 78) u102 102),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1342,(R (zp true [21,38,41] [] 0 0 (by decide)) u106 106),Z1342,Z1342⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [9,17,24] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(m.conC 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 38 2 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨(R u16 Z791 16),(R (zp true [11,19,41] [] 0 0 (by decide)) u106 106),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u92 Z1394 92),(zp true [22,31,35] [] 0 0 (by decide)),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨bk113.1.1.2.1.1,(R (zp false [9,51,63] [] 0 0 (by decide)) u64 64),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩⟩,⟨⟨Z176,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),Z176,Z176⟩,⟨Z1028,(R (zp true [13,21,25] [] 0 0 (by decide)) u78 78),Z1028,Z1028⟩,⟨Z1590,(R (R (zp true [37,38,41] [] 0 0 (by decide)) u102 102) u106 106),Z1590,Z1590⟩,⟨bk113.2.2.1.1.1,(zp false [18,24,53] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z340,(zp true [26,38] [32] 0 1 (by decide)),Z340,Z340⟩,⟨Z1150,(zp true [14,21,25] [] 0 0 (by decide)),Z1150,Z1150⟩,⟨Z1837,(zp false [3,39,57] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨(R (R Z2996 u106 106) u124 124),(zp false [23,51,53] [] 0 0 (by decide)),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z478,(zp true [7,19,62] [] 0 0 (by decide)),Z478,Z478⟩,⟨Z1235,(zp true [19,28,62] [] 0 0 (by decide)),Z1235,Z1235⟩,⟨(R u112 Z2084 112),(R (zp false [5,51,63] [] 0 0 (by decide)) u64 64),(R u112 Z2084 112),(R u112 Z2084 112)⟩,(zb 11 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(m.conC 10 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z908,(zp true [11,22,62] [] 0 0 (by decide)),Z908,Z908⟩,⟨(R (R u92 Z1461 92) u124 124),(zp true [25,26,62] [] 0 0 (by decide)),(R (R u92 Z1461 92) u124 124),(R (R u92 Z1461 92) u124 124)⟩,⟨bk49.1.2.2.2.2.1,(zp false [17,20,30] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨bk1.2.2.1.1.2.1,(R (zp true [13,22] [32] 0 0 (by decide)) u78 78),bk1.2.2.1.1.2.1,bk1.2.2.1.1.2.1⟩,⟨Z1071,(R (R (zp true [13,22,41] [] 0 0 (by decide)) u78 78) u106 106),Z1071,Z1071⟩,⟨Z1610,(R (zp false [3,5,63] [] 0 0 (by decide)) u64 64),Z1610,Z1610⟩,⟨(R u56 Z2790 56),(R (zp false [18,57,63] [] 0 0 (by decide)) u64 64),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨(R u16 Z358 16),(R (zp true [35,37] [32] 0 1 (by decide)) u102 102),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1168,(zp true [14,25,62] [] 0 0 (by decide)),Z1168,Z1168⟩,⟨Z1875,(zp false [5,6,54] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨(R (R u60 (R Z3078 u28 28) 60) u64 64),(zp false [24,53,57] [] 0 0 (by decide)),(R (R u60 (R Z3078 u28 28) 60) u64 64),(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [7,25,26] [] 0 0 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1279,(R (zp true [21,22,41] [] 0 0 (by decide)) u106 106),Z1279,Z1279⟩,⟨bk43.1.2.1.2.2.1,(zp false [6,18,23] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,(zb 20 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 59 1 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z959,(R (zp true [11,31,37] [] 0 0 (by decide)) u102 102),Z959,Z959⟩,⟨(R (R Z1518 u77 77) u125 125),(zp true [26,28,31] [] 0 0 (by decide)),(R (R Z1518 u77 77) u125 125),(R (R Z1518 u77 77) u125 125)⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [17,24,63] [] 0 0 (by decide)) u64 64),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z271,(R (R (zp true [13,37] [32] 0 1 (by decide)) u78 78) u102 102),Z271,Z271⟩,⟨(R u30 Z1100 30),(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨(R u16 Z1633 16),(zp false [3,18,20] [] 0 0 (by decide)),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R Z2837 u120 120),(zp false [20,39,53] [] 0 0 (by decide)),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨Z376,(zp true [7,11,26] [] 0 0 (by decide)),Z376,Z376⟩,⟨Z1188,(R (zp true [14,37,62] [] 0 0 (by decide)) u102 102),Z1188,Z1188⟩,⟨Z1950,(zp false [5,17,53] [] 0 0 (by decide)),Z1950,Z1950⟩,⟨Z3246,(zp false [33,39,57] [] 0 0 (by decide)),Z3246,Z3246⟩⟩,⟨⟨(R u92 Z607 92),(zp true [7,31,62] [] 0 0 (by decide)),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R u30 Z1314 30),(zp true [21,31,35] [] 0 0 (by decide)),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨(R u60 bk43.2.2.1.1.1 60),(zp false [6,33,53] [] 0 0 (by decide)),(R u60 bk43.2.2.1.1.1 60),(R u60 bk43.2.2.1.1.1 60)⟩,(zb 26 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 62 2 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z996,(R (R (zp true [13,14,37] [] 0 0 (by decide)) u78 78) u102 102),Z996,Z996⟩,⟨Z1573,(R (R (zp true [28,37,41] [] 0 0 (by decide)) u102 102) u106 106),Z1573,Z1573⟩,⟨(R u60 (R u56 Z2646 56) 60),(zp false [17,51,57] [] 0 0 (by decide)),(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨Z315,(zp true [19,35] [32] 0 1 (by decide)),Z315,Z315⟩,⟨Z1124,(R (R (zp true [13,37,38] [] 0 0 (by decide)) u78 78) u102 102),Z1124,Z1124⟩,⟨Z1754,(zp false [3,23,53] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨(R (R u56 Z2866 56) u64 64),(zp false [23,30,39] [] 0 0 (by decide)),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R Z405 u80 80),(R (R (zp true [7,13,41] [] 0 0 (by decide)) u78 78) u106 106),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u56 Z1208 56),(R (zp true [19,22,41] [] 0 0 (by decide)) u106 106),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R (R Z2043 u101 101) u111 111),(zp false [5,23,54] [] 0 0 (by decide)),(R (R Z2043 u101 101) u111 111),(R (R Z2043 u101 101) u111 111)⟩,⟨Z3327,(R (zp false [39,53,63] [] 0 0 (by decide)) u64 64),Z3327,Z3327⟩⟩,⟨⟨(R u16 Z732 16),(zp true [11,14,19] [] 0 0 (by decide)),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1353,(zp true [22,25,31] [] 0 0 (by decide)),Z1353,Z1353⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [9,17,63] [] 0 0 (by decide)) u64 64),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zb 33 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.1,(zb 41 1 (by decide)),bk1.1.2.1.1.1,bk1.1.2.1.1.1⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [11,21,26] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1412,(zp true [22,31,62] [] 0 0 (by decide)),Z1412,Z1412⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [9,54,63] [] 0 0 (by decide)) u64 64),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨Z182,(zp true [11,31] [32] 0 0 (by decide)),Z182,Z182⟩,⟨(R u92 Z1032 92),(R (zp true [13,21,35] [] 0 0 (by decide)) u78 78),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z1594,(zp false [39,51] [40] 0 0 (by decide)),Z1594,Z1594⟩,⟨(R u62 (R u56 Z2745 56) 62),(zp false [18,33,53] [] 0 0 (by decide)),(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨Z346,(zp true [28,31] [32] 0 1 (by decide)),Z346,Z346⟩,⟨Z1154,(zp true [14,21,38] [] 0 0 (by decide)),Z1154,Z1154⟩,⟨Z1856,(zp false [3,51,57] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨(R u60 bk43.2.2.2.2.1.2 60),(zp false [23,53,54] [] 0 0 (by decide)),(R u60 bk43.2.2.2.2.1.2 60),(R u60 bk43.2.2.2.2.1.2 60)⟩⟩,⟨⟨Z488,(zp true [7,21,28] [] 0 0 (by decide)),Z488,Z488⟩,⟨Z1244,(R (zp true [19,31,41] [] 0 0 (by decide)) u106 106),Z1244,Z1244⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(R (zp false [5,57,63] [] 0 0 (by decide)) u64 64),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,(zb 17 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 48 3 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z925,(R (zp true [11,25,41] [] 0 0 (by decide)) u106 106),Z925,Z925⟩,⟨(R (R u92 Z1465 92) u124 124),(zp true [25,31,35] [] 0 0 (by decide)),(R (R u92 Z1465 92) u124 124),(R (R u92 Z1465 92) u124 124)⟩,⟨bk113.1.2.1.2.2.2,(zp false [17,20,54] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(R (zp true [13,25] [32] 0 0 (by decide)) u78 78),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1082,(R (zp true [13,25,31] [] 0 0 (by decide)) u78 78),Z1082,Z1082⟩,⟨Z1614,(zp false [3,9,39] [] 0 0 (by decide)),Z1614,Z1614⟩,⟨(R u56 Z2795 56),(zp false [20,23,53] [] 0 0 (by decide)),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u16 Z362 16),(R (zp true [37,38] [32] 0 1 (by decide)) u102 102),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1176,(zp true [14,26,62] [] 0 0 (by decide)),Z1176,Z1176⟩,⟨Z1879,(zp false [5,9,33] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨(R u62 bk45.2.2.2.1.1 62),(zp false [30,39,51] [] 0 0 (by decide)),(R u62 bk45.2.2.2.1.1 62),(R u62 bk45.2.2.2.1.1 62)⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [7,25,62] [] 0 0 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1287,(R (zp true [21,25,37] [] 0 0 (by decide)) u102 102),Z1287,Z1287⟩,⟨bk107.2.1.1.1.1,(zp false [6,20,51] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(zb 20 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 59 4 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z970,(R (zp true [11,35,41] [] 0 0 (by decide)) u106 106),Z970,Z970⟩,⟨(R u62 (R u30 Z1526 30) 62),(zp true [26,31,38] [] 0 0 (by decide)),(R u62 (R u30 Z1526 30) 62),(R u62 (R u30 Z1526 30) 62)⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [17,30,63] [] 0 0 (by decide)) u64 64),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z285,(R (R (zp true [13,41] [16] 1 0 (by decide)) u78 78) u106 106),Z285,Z285⟩,⟨Z1105,(R (zp true [13,28,38] [] 0 0 (by decide)) u78 78),Z1105,Z1105⟩,⟨Z1660,(zp false [3,18,39] [] 0 0 (by decide)),Z1660,Z1660⟩,⟨(R u56 Z2844 56),(zp false [20,51,54] [] 0 0 (by decide)),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z385,(zp true [7,11,62] [] 0 0 (by decide)),Z385,Z385⟩,⟨Z1192,(zp true [19,21,26] [] 0 0 (by decide)),Z1192,Z1192⟩,⟨(R Z1965 u46 46),(zp false [5,18,39] [] 0 0 (by decide)),(R Z1965 u46 46),(R Z1965 u46 46)⟩,⟨(R (R Z3263 u111 111) u125 125),(zp false [33,51,57] [] 0 0 (by decide)),(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨(R u30 Z1324 30),(zp true [21,31,62] [] 0 0 (by decide)),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨bk45.2.1.1.2.2.1,(zp false [6,51,53] [] 0 0 (by decide)),bk45.2.1.1.2.2.1,bk45.2.1.1.2.2.1⟩,(zb 26 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(R (zp true [7,13] [16] 0 0 (by decide)) u78 78),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1005,(R (zp true [13,19,21] [] 0 0 (by decide)) u78 78),Z1005,Z1005⟩,⟨Z1577,(zp true [31,35,38] [] 0 0 (by decide)),Z1577,Z1577⟩,⟨Z2670,(R (zp false [17,53,63] [] 0 0 (by decide)) u64 64),Z2670,Z2670⟩⟩,⟨⟨Z321,(R (zp true [21,37] [32] 0 0 (by decide)) u102 102),Z321,Z321⟩,⟨Z1131,(R (zp true [13,38,62] [] 0 0 (by decide)) u78 78),Z1131,Z1131⟩,⟨(R (R Z1778 u102 102) u106 106),(zp false [3,24,39] [] 0 0 (by decide)),(R (R Z1778 u102 102) u106 106),(R (R Z1778 u102 102) u106 106)⟩,⟨bk113.2.2.2.2.1.2,(zp false [23,30,57] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [7,14,25] [] 0 0 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R u56 Z1214 56),(zp true [19,25,35] [] 0 0 (by decide)),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R (R Z2048 u101 101) u111 111),(zp false [5,30,53] [] 0 0 (by decide)),(R (R Z2048 u101 101) u111 111),(R (R Z2048 u101 101) u111 111)⟩,⟨Z3357,(zp false [51,53,57] [] 0 0 (by decide)),Z3357,Z3357⟩⟩,⟨⟨(R (R (R Z773 u77 77) u80 80) u111 111),(zp true [11,14,26] [] 0 0 (by decide)),(R (R (R Z773 u77 77) u80 80) u111 111),(R (R (R Z773 u77 77) u80 80) u111 111)⟩,⟨(R Z1381 u28 28),(zp true [22,26,31] [] 0 0 (by decide)),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨bk49.1.1.2.2.2.2,(zp false [9,23,51] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,(zb 35 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 42 1 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [11,21,37] [] 0 0 (by decide)) u102 102),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R u92 Z1444 92),(R (R (zp true [22,37,41] [] 0 0 (by decide)) u102 102) u106 106),(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨bk49.1.2.1.2.2.2,(zp false [17,18,30] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨Z186,(R (zp true [11,41] [32] 0 1 (by decide)) u106 106),Z186,Z186⟩,⟨Z1038,(R (zp true [13,21,62] [] 0 0 (by decide)) u78 78),Z1038,Z1038⟩,⟨Z1602,(R (zp false [53,63] [40] 0 0 (by decide)) u64 64),Z1602,Z1602⟩,⟨(R u62 Z2754 62),(zp false [18,39,57] [] 0 0 (by decide)),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z350,(zp true [31,35] [32] 0 1 (by decide)),Z350,Z350⟩,⟨Z1159,(zp true [14,22,26] [] 0 0 (by decide)),Z1159,Z1159⟩,⟨Z1862,(R (zp false [3,53,63] [] 0 0 (by decide)) u64 64),Z1862,Z1862⟩,⟨bk107.2.2.2.2.2.2,(R (zp false [23,54,63] [] 0 0 (by decide)) u64 64),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨(R (R Z508 u78 78) u106 106),(zp true [7,21,38] [] 0 0 (by decide)),(R (R Z508 u78 78) u106 106),(R (R Z508 u78 78) u106 106)⟩,⟨(R Z1252 u120 120),(R (R (zp true [19,37,41] [] 0 0 (by decide)) u102 102) u106 106),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R Z2177 u46 46),(zp false [6,17,20] [] 0 0 (by decide)),(R Z2177 u46 46),(R Z2177 u46 46)⟩,(zb 17 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 55 0 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z931,(R (zp true [11,26,41] [] 0 0 (by decide)) u106 106),Z931,Z931⟩,⟨(R u30 Z1471 30),(zp true [25,31,62] [] 0 0 (by decide)),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨bk113.1.2.2.1.2.2,(zp false [17,23,39] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨Z255,(R (zp true [13,28] [32] 0 1 (by decide)) u78 78),Z255,Z255⟩,⟨Z1091,(R (R (zp true [13,25,41] [] 0 0 (by decide)) u78 78) u106 106),Z1091,Z1091⟩,⟨Z1618,(zp false [3,17,24] [] 0 0 (by decide)),Z1618,Z1618⟩,⟨Z2827,(zp false [20,24,51] [] 0 0 (by decide)),Z2827,Z2827⟩⟩,⟨⟨Z366,(R (zp true [38,41] [32] 0 1 (by decide)) u106 106),Z366,Z366⟩,⟨Z1180,(zp true [14,31,35] [] 0 0 (by decide)),Z1180,Z1180⟩,⟨Z1885,(R (zp false [5,9,63] [] 0 0 (by decide)) u64 64),Z1885,Z1885⟩,⟨(R u62 (R u30 Z3176 30) 62),(zp false [30,51,57] [] 0 0 (by decide)),(R u62 (R u30 Z3176 30) 62),(R u62 (R u30 Z3176 30) 62)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [7,26,62] [] 0 0 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1301,(zp true [21,26,31] [] 0 0 (by decide)),Z1301,Z1301⟩,⟨bk107.2.1.1.2.1.2,(zp false [6,23,30] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(zb 23 0 (by decide))⟩⟩,⟨⟨⟨Z87,(zb 61 0 (by decide)),Z87,Z87⟩,⟨Z985,(R (zp true [13,14,19] [] 0 0 (by decide)) u78 78),Z985,Z985⟩,⟨(R u62 (R u30 Z1534 30) 62),(R (zp true [26,37,62] [] 0 0 (by decide)) u102 102),(R u62 (R u30 Z1534 30) 62),(R u62 (R u30 Z1534 30) 62)⟩,⟨bk113.2.1.1.1.2.2,(zp false [17,33,54] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),(zp true [14,28] [32] 0 1 (by decide)),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R u30 Z1109 30),(R (R (zp true [13,31,37] [] 0 0 (by decide)) u78 78) u102 102),(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(R (zp false [3,18,63] [] 0 0 (by decide)) u64 64),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨(R u56 Z2852 56),(R (zp false [20,53,63] [] 0 0 (by decide)) u64 64),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z392,(R (zp true [7,13,22] [] 0 0 (by decide)) u78 78),Z392,Z392⟩,⟨Z1196,(R (zp true [19,21,37] [] 0 0 (by decide)) u102 102),Z1196,Z1196⟩,⟨Z1996,(zp false [5,20,30] [] 0 0 (by decide)),Z1996,Z1996⟩,⟨Z3318,(R (zp false [33,53,63] [] 0 0 (by decide)) u64 64),Z3318,Z3318⟩⟩,⟨⟨(R u30 Z679 30),(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R u92 Z1335 92),(zp true [21,35,62] [] 0 0 (by decide)),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨bk45.2.1.1.2.2.2,(zp false [6,53,57] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(zb 30 0 (by decide))⟩⟩,⟨⟨⟨Z141,(zp true [7,19] [16] 1 0 (by decide)),Z141,Z141⟩,⟨(R u92 Z1017 92),(R (zp true [13,19,28] [] 0 0 (by decide)) u78 78),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1581,(R (R (zp true [31,37,41] [] 0 0 (by decide)) u102 102) u106 106),Z1581,Z1581⟩,⟨(R Z2678 u124 124),(zp false [18,23,30] [] 0 0 (by decide)),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z329,(zp true [22,31] [32] 0 0 (by decide)),Z329,Z329⟩,⟨Z1140,(zp true [14,19,25] [] 0 0 (by decide)),Z1140,Z1140⟩,⟨(R (R Z1782 u102 102) u106 106),(zp false [3,30,33] [] 0 0 (by decide)),(R (R Z1782 u102 102) u106 106),(R (R Z1782 u102 102) u106 106)⟩,⟨(R u62 (R u60 Z2957 60) 62),(zp false [23,33,54] [] 0 0 (by decide)),(R u62 (R u60 Z2957 60) 62),(R u62 (R u60 Z2957 60) 62)⟩⟩,⟨⟨Z463,(zp true [7,14,62] [] 0 0 (by decide)),Z463,Z463⟩,⟨(R u56 Z1219 56),(zp true [19,26,31] [] 0 0 (by decide)),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2053,(zp false [5,33,53] [] 0 0 (by decide)),Z2053,Z2053⟩,⟨Z3378,(R (zp false [51,57,63] [] 0 0 (by decide)) u64 64),Z3378,Z3378⟩⟩,⟨⟨(R u16 Z778 16),(zp true [11,14,62] [] 0 0 (by decide)),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R Z1385 u28 28),(R (zp true [22,26,41] [] 0 0 (by decide)) u106 106),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨bk113.1.1.1.2.1,(R (zp false [9,23,63] [] 0 0 (by decide)) u64 64),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zb 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 37 4 (by decide)),bk1.1.1.1.2.2.1,bk1.1.1.1.2.2.1⟩,⟨(R u16 Z785 16),(zp true [11,19,28] [] 0 0 (by decide)),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u92 Z1391 92),(zp true [22,28,38] [] 0 0 (by decide)),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨bk113.1.1.2.1.2.2,(zp false [9,39,57] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨Z172,(R (zp true [7,37] [32] 0 1 (by decide)) u102 102),Z172,Z172⟩,⟨(R u92 Z1024 92),(R (R (zp true [13,19,41] [] 0 0 (by decide)) u78 78) u106 106),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1587,(R (R (zp true [35,37,41] [] 0 0 (by decide)) u102 102) u106 106),Z1587,Z1587⟩,⟨bk49.2.1.2.2.2.2,(zp false [18,23,57] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z334,(R (zp true [25,37] [32] 0 1 (by decide)) u102 102),Z334,Z334⟩,⟨(R Z1147 u94 94),(R (zp true [14,19,41] [] 0 0 (by decide)) u106 106),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨bk107.1.1.2.2.1.2,(zp false [3,39,51] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),(zp false [23,39,54] [] 0 0 (by decide)),(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z474,(zp true [7,19,28] [] 0 0 (by decide)),Z474,Z474⟩,⟨Z1229,(R (zp true [19,28,37] [] 0 0 (by decide)) u102 102),Z1229,Z1229⟩,⟨(R u56 Z2068 56),(zp false [5,51,53] [] 0 0 (by decide)),(R u56 Z2068 56),(R u56 Z2068 56)⟩,(zb 9 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.1.1,(zb 44 1 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z905,(zp true [11,22,28] [] 0 0 (by decide)),Z905,Z905⟩,⟨(R u92 Z1453 92),(zp true [25,26,31] [] 0 0 (by decide)),(R u92 Z1453 92),(R u92 Z1453 92)⟩,⟨bk49.1.2.2.1.2.2,(zp false [17,18,54] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨Z193,(R (zp true [13,19] [16] 1 0 (by decide)) u78 78),Z193,Z193⟩,⟨Z1067,(R (zp true [13,22,35] [] 0 0 (by decide)) u78 78),Z1067,Z1067⟩,⟨Z1607,(zp false [3,5,51] [] 0 0 (by decide)),Z1607,Z1607⟩,⟨(R (R Z2785 u102 102) u126 126),(zp false [18,53,57] [] 0 0 (by decide)),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R u16 Z355 16),(R (zp true [31,41] [16] 1 0 (by decide)) u106 106),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1164,(zp true [14,25,31] [] 0 0 (by decide)),Z1164,Z1164⟩,⟨Z1869,(zp false [5,6,39] [] 0 0 (by decide)),Z1869,Z1869⟩,⟨(R (R u60 (R Z3075 u28 28) 60) u64 64),(zp false [24,51,53] [] 0 0 (by decide)),(R (R u60 (R Z3075 u28 28) 60) u64 64),(R (R u60 (R Z3075 u28 28) 60) u64 64)⟩⟩,⟨⟨bk43.1.1.1.1.1,(zp true [7,22,31] [] 0 0 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1261,(zp true [21,22,31] [] 0 0 (by decide)),Z1261,Z1261⟩,⟨bk43.1.2.2.1.2.1,(zp false [6,17,53] [] 0 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,(zb 18 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 55 4 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z941,(R (zp true [11,28,41] [] 0 0 (by decide)) u106 106),Z941,Z941⟩,⟨(R (R (R Z1515 u77 77) u94 94) u125 125),(R (zp true [25,38,41] [] 0 0 (by decide)) u106 106),(R (R (R Z1515 u77 77) u94 94) u125 125),(R (R (R Z1515 u77 77) u94 94) u125 125)⟩,⟨Z2575,(R (zp false [17,23,63] [] 0 0 (by decide)) u64 64),Z2575,Z2575⟩⟩,⟨⟨Z263,(R (zp true [13,35] [32] 0 0 (by decide)) u78 78),Z263,Z263⟩,⟨(R u30 Z1097 30),(R (R (zp true [13,26,37] [] 0 0 (by decide)) u78 78) u102 102),(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨Z1625,(zp false [3,17,54] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨(R Z2834 u120 120),(R (zp false [20,30,63] [] 0 0 (by decide)) u64 64),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u16 Z371 16),(zp true [7,11,21] [] 0 0 (by decide)),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1185,(R (zp true [14,35,41] [] 0 0 (by decide)) u106 106),Z1185,Z1185⟩,⟨bk45.1.1.2.2.1,(zp false [5,17,30] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R Z3235 u64 64),(R (zp false [30,57,63] [] 0 0 (by decide)) u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u92 Z594 92),(zp true [7,28,62] [] 0 0 (by decide)),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1307,(R (zp true [21,28,37] [] 0 0 (by decide)) u102 102),Z1307,Z1307⟩,⟨bk43.2.1.2.1.1,(zp false [6,23,54] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(zb 24 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.1,(zb 62 0 (by decide)),bk1.2.1.1.2.2.1,bk1.2.1.1.2.2.1⟩,⟨Z992,(R (zp true [13,14,28] [] 0 0 (by decide)) u78 78),Z992,Z992⟩,⟨(R u62 (R u30 Z1539 30) 62),(zp true [28,31,38] [] 0 0 (by decide)),(R u62 (R u30 Z1539 30) 62),(R u62 (R u30 Z1539 30) 62)⟩,⟨(R u60 Z2637 60),(R (zp false [17,39,63] [] 0 0 (by decide)) u64 64),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨Z309,(R (zp true [14,41] [32] 0 1 (by decide)) u106 106),Z309,Z309⟩,⟨Z1114,(R (zp true [13,35,38] [] 0 0 (by decide)) u78 78),Z1114,Z1114⟩,⟨Z1743,(zp false [3,23,33] [] 0 0 (by decide)),Z1743,Z1743⟩,⟨(R (R u56 Z2862 56) u64 64),(zp false [23,24,51] [] 0 0 (by decide)),(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨Z402,(R (zp true [7,13,35] [] 0 0 (by decide)) u78 78),Z402,Z402⟩,⟨Z1201,(zp true [19,22,31] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨Z2021,(zp false [5,23,39] [] 0 0 (by decide)),Z2021,Z2021⟩,⟨Z3323,(R (zp false [39,51,63] [] 0 0 (by decide)) u64 64),Z3323,Z3323⟩⟩,⟨⟨Z724,(R (zp true [11,13,38] [] 0 0 (by decide)) u78 78),Z724,Z724⟩,⟨(R u92 Z1347 92),(R (zp true [21,41,62] [] 0 0 (by decide)) u106 106),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u112 (R u110 Z2475 110) 112),(zp false [9,17,51] [] 0 0 (by decide)),(R u112 (R u110 Z2475 110) 112),(R u112 (R u110 Z2475 110) 112)⟩,(zb 33 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.1,(zb 38 3 (by decide)),bk1.1.1.2.1.1,bk1.1.1.2.1.1⟩,⟨(R u16 Z794 16),(zp true [11,19,62] [] 0 0 (by decide)),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u92 Z1395 92),(R (zp true [22,31,37] [] 0 0 (by decide)) u102 102),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨bk113.1.2.1.1.1,(zp false [9,53,54] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨Z177,(zp true [11,28] [32] 0 1 (by decide)),Z177,Z177⟩,⟨(R u92 Z1029 92),(R (zp true [13,21,26] [] 0 0 (by decide)) u78 78),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1591,(R (R (zp true [37,41,62] [] 0 0 (by decide)) u102 102) u106 106),Z1591,Z1591⟩,⟨bk113.2.2.1.2.2.1,(zp false [18,30,51] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z341,(R (zp true [26,41] [32] 0 1 (by decide)) u106 106),Z341,Z341⟩,⟨Z1151,(zp true [14,21,31] [] 0 0 (by decide)),Z1151,Z1151⟩,⟨Z1849,(R (zp false [3,39,63] [] 0 0 (by decide)) u64 64),Z1849,Z1849⟩,⟨(R (R Z2997 u106 106) u126 126),(zp false [23,51,54] [] 0 0 (by decide)),(R (R Z2997 u106 106) u126 126),(R (R Z2997 u106 106) u126 126)⟩⟩,⟨⟨Z480,(zp true [7,21,22] [] 0 0 (by decide)),Z480,Z480⟩,⟨Z1238,(zp true [19,31,35] [] 0 0 (by decide)),Z1238,Z1238⟩,⟨(R u112 Z2093 112),(zp false [5,53,54] [] 0 0 (by decide)),(R u112 Z2093 112),(R u112 Z2093 112)⟩,(zb 14 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 48 0 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z920,(zp true [11,25,26] [] 0 0 (by decide)),Z920,Z920⟩,⟨(R (R u92 Z1462 92) u124 124),(zp true [25,28,31] [] 0 0 (by decide)),(R (R u92 Z1462 92) u124 124),(R (R u92 Z1462 92) u124 124)⟩,⟨bk49.1.2.1.1.2.2,(zp false [17,20,39] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(R (zp true [13,22] [32] 0 1 (by decide)) u78 78),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1072,(R (zp true [13,22,62] [] 0 0 (by decide)) u78 78),Z1072,Z1072⟩,⟨Z1611,(zp false [3,6,23] [] 0 0 (by decide)),Z1611,Z1611⟩,⟨(R u56 Z2791 56),(zp false [20,23,30] [] 0 0 (by decide)),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨Z359,(zp true [35,38] [32] 0 1 (by decide)),Z359,Z359⟩,⟨Z1172,(zp true [14,26,28] [] 0 0 (by decide)),Z1172,Z1172⟩,⟨Z1876,(zp false [5,9,17] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨(R u62 bk45.2.2.2.2.1.1 62),(R (zp false [24,53,63] [] 0 0 (by decide)) u64 64),(R u62 bk45.2.2.2.2.1.1 62),(R u62 bk45.2.2.2.2.1.1 62)⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [7,25,28] [] 0 0 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1281,(zp true [21,22,62] [] 0 0 (by decide)),Z1281,Z1281⟩,⟨bk43.2.1.1.2.1.2,(zp false [6,18,39] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,(zb 20 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 59 2 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z960,(zp true [11,31,38] [] 0 0 (by decide)),Z960,Z960⟩,⟨(R u30 Z1520 30),(zp true [26,28,62] [] 0 0 (by decide)),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨bk49.2.1.1.1.1,(zp false [17,30,39] [] 0 0 (by decide)),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩⟩,⟨⟨Z272,(R (zp true [13,38] [32] 0 0 (by decide)) u78 78),Z272,Z272⟩,⟨Z1102,(R (zp true [13,28,31] [] 0 0 (by decide)) u78 78),Z1102,Z1102⟩,⟨(R u30 (R u16 Z1639 16) 30),(zp false [3,18,23] [] 0 0 (by decide)),(R u30 (R u16 Z1639 16) 30),(R u30 (R u16 Z1639 16) 30)⟩,⟨(R Z2838 u120 120),(zp false [20,39,54] [] 0 0 (by decide)),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨Z380,(zp true [7,11,28] [] 0 0 (by decide)),Z380,Z380⟩,⟨Z1189,(R (zp true [14,38,41] [] 0 0 (by decide)) u106 106),Z1189,Z1189⟩,⟨Z1956,(zp false [5,17,54] [] 0 0 (by decide)),Z1956,Z1956⟩,⟨(R (R Z3258 u111 111) u125 125),(R (zp false [33,39,63] [] 0 0 (by decide)) u64 64),(R (R Z3258 u111 111) u125 125),(R (R Z3258 u111 111) u125 125)⟩⟩,⟨⟨(R u92 Z611 92),(R (zp true [7,38,41] [] 0 0 (by decide)) u106 106),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1315,(R (zp true [21,31,37] [] 0 0 (by decide)) u102 102),Z1315,Z1315⟩,⟨(R u112 bk107.2.1.2.2.2.1 112),(zp false [6,39,51] [] 0 0 (by decide)),(R u112 bk107.2.1.2.2.2.1 112),(R u112 bk107.2.1.2.2.2.1 112)⟩,(zb 26 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 62 3 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z999,(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),Z999,Z999⟩,⟨Z1574,(R (zp true [28,38,41] [] 0 0 (by decide)) u106 106),Z1574,Z1574⟩,⟨(R u56 Z2647 56),(R (zp false [17,51,63] [] 0 0 (by decide)) u64 64),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z317,(zp true [21,31] [32] 0 1 (by decide)),Z317,Z317⟩,⟨Z1125,(R (R (R (zp true [13,37,41] [] 0 0 (by decide)) u78 78) u102 102) u106 106),Z1125,Z1125⟩,⟨Z1755,(zp false [3,23,54] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨Z2893,(zp false [23,30,51] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨Z406,(R (zp true [7,13,62] [] 0 0 (by decide)) u78 78),Z406,Z406⟩,⟨Z1209,(zp true [19,22,62] [] 0 0 (by decide)),Z1209,Z1209⟩,⟨(R (R Z2044 u101 101) u111 111),(zp false [5,23,57] [] 0 0 (by decide)),(R (R Z2044 u101 101) u111 111),(R (R Z2044 u101 101) u111 111)⟩,⟨Z3328,(zp false [39,54,57] [] 0 0 (by decide)),Z3328,Z3328⟩⟩,⟨⟨Z750,(zp true [11,14,21] [] 0 0 (by decide)),Z750,Z750⟩,⟨(R Z1358 u94 94),(R (zp true [22,25,41] [] 0 0 (by decide)) u106 106),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨bk49.1.1.1.2.1,(zp false [9,18,23] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,(zb 33 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 41 3 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 bk1.2.1.1.1.1 49),(zp true [11,21,28] [] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R u92 Z1440 92),(R (zp true [22,35,37] [] 0 0 (by decide)) u102 102),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨bk113.1.2.1.1.2.1,(R (zp false [9,57,63] [] 0 0 (by decide)) u64 64),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨Z183,(zp true [11,31] [32] 0 1 (by decide)),Z183,Z183⟩,⟨(R u92 Z1033 92),(R (R (zp true [13,21,37] [] 0 0 (by decide)) u78 78) u102 102),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z1599,(zp false [39,51] [46] 0 0 (by decide)),Z1599,Z1599⟩,⟨(R u62 (R u56 Z2748 56) 62),(zp false [18,39,51] [] 0 0 (by decide)),(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨Z347,(zp true [28,38] [32] 0 1 (by decide)),Z347,Z347⟩,⟨Z1155,(R (zp true [14,21,41] [] 0 0 (by decide)) u106 106),Z1155,Z1155⟩,⟨Z1858,(R (zp false [3,51,63] [] 0 0 (by decide)) u64 64),Z1858,Z1858⟩,⟨(R u60 bk43.2.2.2.1.2.1 60),(zp false [23,53,57] [] 0 0 (by decide)),(R u60 bk43.2.2.2.1.2.1 60),(R u60 bk43.2.2.2.1.2.1 60)⟩⟩,⟨⟨Z499,(zp true [7,21,31] [] 0 0 (by decide)),Z499,Z499⟩,⟨Z1248,(zp true [19,31,62] [] 0 0 (by decide)),Z1248,Z1248⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(zp false [6,9,23] [] 0 0 (by decide)),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,(zb 17 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 48 4 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z926,(zp true [11,25,62] [] 0 0 (by decide)),Z926,Z926⟩,⟨Z1466,(R (zp true [25,31,37] [] 0 0 (by decide)) u102 102),Z1466,Z1466⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [17,20,63] [] 0 0 (by decide)) u64 64),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(R (zp true [13,26] [16] 1 0 (by decide)) u78 78),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1083,(R (zp true [13,25,35] [] 0 0 (by decide)) u78 78),Z1083,Z1083⟩,⟨Z1615,(zp false [3,17,18] [] 0 0 (by decide)),Z1615,Z1615⟩,⟨(R u56 Z2796 56),(zp false [20,23,54] [] 0 0 (by decide)),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z363,(R (R (zp true [37,41] [16] 1 0 (by decide)) u102 102) u106 106),Z363,Z363⟩,⟨Z1177,(zp true [14,28,31] [] 0 0 (by decide)),Z1177,Z1177⟩,⟨Z1880,(zp false [5,9,51] [] 0 0 (by decide)),Z1880,Z1880⟩,⟨bk45.2.2.2.2.1.2,(zp false [30,39,53] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [7,26,28] [] 0 0 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1292,(R (zp true [21,25,41] [] 0 0 (by decide)) u106 106),Z1292,Z1292⟩,⟨bk107.1.2.2.2.1.1,(zp false [6,20,53] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(zb 20 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 59 5 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z980,(R (R (zp true [11,37,41] [] 0 0 (by decide)) u102 102) u106 106),Z980,Z980⟩,⟨(R u62 (R u30 Z1528 30) 62),(R (zp true [26,31,41] [] 0 0 (by decide)) u106 106),(R u62 (R u30 Z1528 30) 62),(R u62 (R u30 Z1528 30) 62)⟩,⟨bk113.2.1.2.1.1,(zp false [17,33,39] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨(R Z294 u78 78),(R (R (zp true [13,41] [32] 0 0 (by decide)) u78 78) u106 106),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u30 Z1106 30),(R (R (zp true [13,28,41] [] 0 0 (by decide)) u78 78) u106 106),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R u92 Z1669 92),(zp false [3,18,51] [] 0 0 (by decide)),(R u92 Z1669 92),(R u92 Z1669 92)⟩,⟨(R u56 Z2846 56),(zp false [20,51,57] [] 0 0 (by decide)),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z386,(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),Z386,Z386⟩,⟨Z1193,(zp true [19,21,28] [] 0 0 (by decide)),Z1193,Z1193⟩,⟨(R Z1967 u46 46),(zp false [5,18,51] [] 0 0 (by decide)),(R Z1967 u46 46),(R Z1967 u46 46)⟩,⟨(R u112 Z3300 112),(R (zp false [33,51,63] [] 0 0 (by decide)) u64 64),(R u112 Z3300 112),(R u112 Z3300 112)⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [11,13,21] [] 0 0 (by decide)) u78 78),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R u30 Z1325 30),(R (zp true [21,35,37] [] 0 0 (by decide)) u102 102),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨bk45.1.2.2.1.1,(zp false [6,51,57] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,(zb 29 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(R (zp true [7,13] [32] 0 0 (by decide)) u78 78),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1008,(R (zp true [13,19,22] [] 0 0 (by decide)) u78 78),Z1008,Z1008⟩,⟨Z1578,(R (zp true [31,35,41] [] 0 0 (by decide)) u106 106),Z1578,Z1578⟩,⟨(R (R Z2675 u120 120) u124 124),(R (zp false [17,57,63] [] 0 0 (by decide)) u64 64),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z323,(R (zp true [21,37] [32] 0 1 (by decide)) u102 102),Z323,Z323⟩,⟨Z1133,(R (R (zp true [13,41,62] [] 0 0 (by decide)) u78 78) u106 106),Z1133,Z1133⟩,⟨(R (R Z1779 u102 102) u106 106),(zp false [3,24,51] [] 0 0 (by decide)),(R (R Z1779 u102 102) u106 106),(R (R Z1779 u102 102) u106 106)⟩,⟨(R (R Z2942 u105 105) u125 125),(zp false [23,33,39] [] 0 0 (by decide)),(R (R Z2942 u105 105) u125 125),(R (R Z2942 u105 105) u125 125)⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zp true [7,14,28] [] 0 0 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R u56 Z1216 56),(R (zp true [19,25,41] [] 0 0 (by decide)) u106 106),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2049,(R (zp false [5,30,63] [] 0 0 (by decide)) u64 64),Z2049,Z2049⟩,⟨Z3372,(R (zp false [51,53,63] [] 0 0 (by decide)) u64 64),Z3372,Z3372⟩⟩,⟨⟨(R (R (R Z774 u77 77) u80 80) u111 111),(zp true [11,14,28] [] 0 0 (by decide)),(R (R (R Z774 u77 77) u80 80) u111 111),(R (R (R Z774 u77 77) u80 80) u111 111)⟩,⟨(R Z1382 u28 28),(zp true [22,26,35] [] 0 0 (by decide)),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨bk49.1.1.2.2.2.1,(zp false [9,23,53] [] 0 0 (by decide)),bk49.1.1.2.2.2.1,bk49.1.1.2.2.2.1⟩,(zb 35 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 42 2 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨(R u113 bk65.2.1.1.1.1 113),(zp true [11,21,38] [] 0 0 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R u92 Z1445 92),(R (zp true [22,37,62] [] 0 0 (by decide)) u102 102),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨bk49.1.2.2.1.1,(zp false [17,18,33] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨Z187,(zp true [11,62] [16] 0 0 (by decide)),Z187,Z187⟩,⟨Z1042,(R (zp true [13,22,25] [] 0 0 (by decide)) u78 78),Z1042,Z1042⟩,⟨Z1603,(zp false [3,5,6] [] 0 0 (by decide)),Z1603,Z1603⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),(zp false [18,51,53] [] 0 0 (by decide)),(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z351,(R (zp true [31,37] [16] 1 0 (by decide)) u102 102),Z351,Z351⟩,⟨Z1160,(zp true [14,22,28] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨Z1863,(R (zp false [3,57,63] [] 0 0 (by decide)) u64 64),Z1863,Z1863⟩,⟨bk107.2.2.2.2.2.1,(R (zp false [23,57,63] [] 0 0 (by decide)) u64 64),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨(R Z509 u106 106),(R (zp true [7,21,41] [] 0 0 (by decide)) u106 106),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R Z1253 u120 120),(R (zp true [19,41,62] [] 0 0 (by decide)) u106 106),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R Z2178 u46 46),(zp false [6,17,30] [] 0 0 (by decide)),(R Z2178 u46 46),(R Z2178 u46 46)⟩,(zb 17 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 55 1 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z932,(zp true [11,26,62] [] 0 0 (by decide)),Z932,Z932⟩,⟨(R u30 Z1473 30),(R (zp true [25,35,41] [] 0 0 (by decide)) u106 106),(R u30 Z1473 30),(R u30 Z1473 30)⟩,⟨bk113.2.1.1.1.1,(zp false [17,23,51] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z256,(R (zp true [13,31] [16] 0 0 (by decide)) u78 78),Z256,Z256⟩,⟨Z1093,(R (zp true [13,25,62] [] 0 0 (by decide)) u78 78),Z1093,Z1093⟩,⟨Z1619,(zp false [3,17,30] [] 0 0 (by decide)),Z1619,Z1619⟩,⟨Z2828,(zp false [20,24,53] [] 0 0 (by decide)),Z2828,Z2828⟩⟩,⟨⟨(R u16 Z367 16),(zp true [38,62] [32] 0 1 (by decide)),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1181,(R (zp true [14,31,37] [] 0 0 (by decide)) u102 102),Z1181,Z1181⟩,⟨Z1886,(zp false [5,17,18] [] 0 0 (by decide)),Z1886,Z1886⟩,⟨(R (R u62 (R Z3179 u46 46) 62) u64 64),(R (zp false [30,51,63] [] 0 0 (by decide)) u64 64),(R (R u62 (R Z3179 u46 46) 62) u64 64),(R (R u62 (R Z3179 u46 46) 62) u64 64)⟩⟩,⟨⟨Z559,(zp true [7,28,31] [] 0 0 (by decide)),Z559,Z559⟩,⟨Z1302,(zp true [21,26,35] [] 0 0 (by decide)),Z1302,Z1302⟩,⟨(R (R u107 (R Z2241 u105 105) 107) u111 111),(zp false [6,23,33] [] 0 0 (by decide)),(R (R u107 (R Z2241 u105 105) 107) u111 111),(R (R u107 (R Z2241 u105 105) 107) u111 111)⟩,(zb 23 1 (by decide))⟩⟩,⟨⟨⟨Z88,(zb 61 1 (by decide)),Z88,Z88⟩,⟨Z986,(R (zp true [13,14,21] [] 0 0 (by decide)) u78 78),Z986,Z986⟩,⟨(R u62 (R u30 Z1535 30) 62),(R (zp true [26,38,41] [] 0 0 (by decide)) u106 106),(R u62 (R u30 Z1535 30) 62),(R u62 (R u30 Z1535 30) 62)⟩,⟨bk113.2.1.1.2.2.2,(zp false [17,39,51] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(zp true [14,31] [32] 0 1 (by decide)),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R u30 Z1110 30),(R (zp true [13,31,38] [] 0 0 (by decide)) u78 78),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [3,20,39] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨(R u56 Z2853 56),(zp false [20,54,57] [] 0 0 (by decide)),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z395,(R (zp true [7,13,25] [] 0 0 (by decide)) u78 78),Z395,Z395⟩,⟨Z1197,(R (zp true [19,21,41] [] 0 0 (by decide)) u106 106),Z1197,Z1197⟩,⟨Z2006,(zp false [5,20,51] [] 0 0 (by decide)),Z2006,Z2006⟩,⟨Z3319,(R (zp false [33,54,63] [] 0 0 (by decide)) u64 64),Z3319,Z3319⟩⟩,⟨⟨(R u16 Z682 16),(R (zp true [11,13,28] [] 0 0 (by decide)) u78 78),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u92 Z1336 92),(R (zp true [21,37,38] [] 0 0 (by decide)) u102 102),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R (R u45 Z2312 45) u46 46),(R (zp false [6,53,63] [] 0 0 (by decide)) u64 64),(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,(zb 30 1 (by decide))⟩⟩,⟨⟨⟨Z159,(zp true [7,19] [32] 0 1 (by decide)),Z159,Z159⟩,⟨(R u92 Z1020 92),(R (zp true [13,19,31] [] 0 0 (by decide)) u78 78),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1582,(R (zp true [31,37,62] [] 0 0 (by decide)) u102 102),Z1582,Z1582⟩,⟨(R (R Z2679 u120 120) u124 124),(zp false [18,23,39] [] 0 0 (by decide)),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z330,(zp true [22,31] [32] 0 1 (by decide)),Z330,Z330⟩,⟨(R Z1142 u94 94),(zp true [14,19,26] [] 0 0 (by decide)),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1784,(zp false [3,30,39] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨(R u62 (R u60 Z2958 60) 62),(zp false [23,33,57] [] 0 0 (by decide)),(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩⟩,⟨⟨Z466,(zp true [7,19,21] [] 0 0 (by decide)),Z466,Z466⟩,⟨(R u56 Z1220 56),(R (zp true [19,26,41] [] 0 0 (by decide)) u106 106),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u56 Z2055 56),(zp false [5,39,51] [] 0 0 (by decide)),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨Z3382,(zp false [53,54,57] [] 0 0 (by decide)),Z3382,Z3382⟩⟩,⟨⟨(R u16 Z779 16),(zp true [11,19,21] [] 0 0 (by decide)),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R u92 Z1387 92),(zp true [22,26,62] [] 0 0 (by decide)),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨bk113.1.1.1.2.2.1,(zp false [9,24,57] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zb 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.1.2.2,(zb 38 0 (by decide)),bk1.1.1.1.1.2.2,bk1.1.1.1.1.2.2⟩,⟨(R u16 Z788 16),(zp true [11,19,31] [] 0 0 (by decide)),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R u92 Z1392 92),(R (zp true [22,28,41] [] 0 0 (by decide)) u106 106),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨bk113.1.1.2.2.1,(zp false [9,51,54] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨Z173,(R (zp true [7,41] [32] 0 1 (by decide)) u106 106),Z173,Z173⟩,⟨(R u92 Z1026 92),(R (zp true [13,19,62] [] 0 0 (by decide)) u78 78),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z1588,(R (zp true [35,38,41] [] 0 0 (by decide)) u106 106),Z1588,Z1588⟩,⟨bk49.2.2.1.2.1,(R (zp false [18,23,63] [] 0 0 (by decide)) u64 64),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z335,(zp true [25,38] [32] 0 1 (by decide)),Z335,Z335⟩,⟨Z1148,(zp true [14,19,62] [] 0 0 (by decide)),Z1148,Z1148⟩,⟨bk107.1.1.2.2.1.1,(zp false [3,39,53] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨(R (R Z2994 u124 124) u126 126),(zp false [23,39,57] [] 0 0 (by decide)),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z475,(zp true [7,19,31] [] 0 0 (by decide)),Z475,Z475⟩,⟨Z1230,(zp true [19,28,38] [] 0 0 (by decide)),Z1230,Z1230⟩,⟨(R u112 Z2080 112),(zp false [5,51,54] [] 0 0 (by decide)),(R u112 Z2080 112),(R u112 Z2080 112)⟩,(zb 9 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(zb 44 3 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z906,(zp true [11,22,31] [] 0 0 (by decide)),Z906,Z906⟩,⟨(R u92 Z1456 92),(R (zp true [25,26,37] [] 0 0 (by decide)) u102 102),(R u92 Z1456 92),(R u92 Z1456 92)⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [17,18,63] [] 0 0 (by decide)) u64 64),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨Z194,(R (zp true [13,19] [32] 0 1 (by decide)) u78 78),Z194,Z194⟩,⟨Z1068,(R (R (zp true [13,22,37] [] 0 0 (by decide)) u78 78) u102 102),Z1068,Z1068⟩,⟨Z1608,(zp false [3,5,53] [] 0 0 (by decide)),Z1608,Z1608⟩,⟨(R (R (R Z2786 u102 102) u120 120) u126 126),(R (zp false [18,53,63] [] 0 0 (by decide)) u64 64),(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z356,(R (zp true [31,41] [32] 0 1 (by decide)) u106 106),Z356,Z356⟩,⟨Z1165,(R (zp true [14,25,37] [] 0 0 (by decide)) u102 102),Z1165,Z1165⟩,⟨Z1870,(zp false [5,6,51] [] 0 0 (by decide)),Z1870,Z1870⟩,⟨(R u60 (R Z3076 u28 28) 60),(zp false [24,51,57] [] 0 0 (by decide)),(R u60 (R Z3076 u28 28) 60),(R u60 (R Z3076 u28 28) 60)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [7,22,41] [] 0 0 (by decide)) u106 106),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1275,(zp true [21,22,35] [] 0 0 (by decide)),Z1275,Z1275⟩,⟨bk43.1.2.2.1.2.2,(zp false [6,17,54] [] 0 0 (by decide)),bk43.1.2.2.1.2.2,bk43.1.2.2.1.2.2⟩,(zb 18 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(m.conC 2 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z957,(zp true [11,28,62] [] 0 0 (by decide)),Z957,Z957⟩,⟨(R (R (R Z1516 u77 77) u94 94) u125 125),(zp true [25,38,62] [] 0 0 (by decide)),(R (R (R Z1516 u77 77) u94 94) u125 125),(R (R (R Z1516 u77 77) u94 94) u125 125)⟩,⟨bk49.2.1.2.1.2.1,(zp false [17,24,53] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨Z267,(R (zp true [13,35] [32] 0 1 (by decide)) u78 78),Z267,Z267⟩,⟨Z1098,(R (zp true [13,26,38] [] 0 0 (by decide)) u78 78),Z1098,Z1098⟩,⟨(R u30 Z1627 30),(zp false [3,17,57] [] 0 0 (by decide)),(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R Z2835 u120 120),(zp false [20,33,51] [] 0 0 (by decide)),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z372,(zp true [7,11,22] [] 0 0 (by decide)),Z372,Z372⟩,⟨Z1186,(zp true [14,35,62] [] 0 0 (by decide)),Z1186,Z1186⟩,⟨bk45.1.1.2.2.2.1,(zp false [5,17,39] [] 0 0 (by decide)),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,⟨(R Z3236 u64 64),(zp false [33,39,51] [] 0 0 (by decide)),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u92 Z599 92),(zp true [7,31,35] [] 0 0 (by decide)),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u30 Z1312 30),(zp true [21,28,38] [] 0 0 (by decide)),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨(R u60 bk43.2.1.1.2.2.2 60),(zp false [6,23,57] [] 0 0 (by decide)),(R u60 bk43.2.1.1.2.2.2 60),(R u60 bk43.2.1.1.2.2.2 60)⟩,(zb 24 2 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(m.conC 6 (by decide)),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨Z993,(R (zp true [13,14,31] [] 0 0 (by decide)) u78 78),Z993,Z993⟩,⟨(R u30 Z1540 30),(R (zp true [28,31,41] [] 0 0 (by decide)) u106 106),(R u30 Z1540 30),(R u30 Z1540 30)⟩,⟨(R u60 (R u56 Z2639 56) 60),(zp false [17,51,53] [] 0 0 (by decide)),(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨Z310,(zp true [14,62] [32] 0 1 (by decide)),Z310,Z310⟩,⟨(R u30 Z1115 30),(R (R (zp true [13,35,41] [] 0 0 (by decide)) u78 78) u106 106),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z1748,(zp false [3,23,39] [] 0 0 (by decide)),Z1748,Z1748⟩,⟨(R (R u56 Z2864 56) u64 64),(zp false [23,24,57] [] 0 0 (by decide)),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R Z403 u80 80),(R (R (zp true [7,13,37] [] 0 0 (by decide)) u78 78) u102 102),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1206,(zp true [19,22,35] [] 0 0 (by decide)),Z1206,Z1206⟩,⟨Z2028,(zp false [5,23,51] [] 0 0 (by decide)),Z2028,Z2028⟩,⟨Z3324,(zp false [39,53,54] [] 0 0 (by decide)),Z3324,Z3324⟩⟩,⟨⟨(R u16 Z727 16),(R (R (zp true [11,13,41] [] 0 0 (by decide)) u78 78) u106 106),(R u16 Z727 16),(R u16 Z727 16)⟩,⟨(R u92 Z1348 92),(zp true [22,25,26] [] 0 0 (by decide)),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u112 Z2478 112),(zp false [9,17,53] [] 0 0 (by decide)),(R u112 Z2478 112),(R u112 Z2478 112)⟩,(zb 33 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 38 4 (by decide)),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [11,21,22] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1397,(zp true [22,31,38] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨bk113.1.1.2.2.2.2,(zp false [9,53,57] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨Z178,(zp true [11,31] [16] 0 0 (by decide)),Z178,Z178⟩,⟨(R u92 Z1030 92),(R (zp true [13,21,28] [] 0 0 (by decide)) u78 78),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1592,(R (zp true [38,41,62] [] 0 0 (by decide)) u106 106),Z1592,Z1592⟩,⟨Z2734,(zp false [18,30,57] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨Z343,(zp true [26,62] [32] 0 1 (by decide)),Z343,Z343⟩,⟨Z1152,(zp true [14,21,35] [] 0 0 (by decide)),Z1152,Z1152⟩,⟨Z1850,(zp false [3,51,53] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(zp false [23,51,57] [] 0 0 (by decide)),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z483,(zp true [7,21,25] [] 0 0 (by decide)),Z483,Z483⟩,⟨Z1239,(R (zp true [19,31,37] [] 0 0 (by decide)) u102 102),Z1239,Z1239⟩,⟨(R (R Z2098 u102 102) u120 120),(zp false [5,53,57] [] 0 0 (by decide)),(R (R Z2098 u102 102) u120 120),(R (R Z2098 u102 102) u120 120)⟩,(zb 14 1 (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 48 1 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z921,(zp true [11,25,28] [] 0 0 (by decide)),Z921,Z921⟩,⟨(R (R u92 Z1463 92) u124 124),(R (zp true [25,28,41] [] 0 0 (by decide)) u106 106),(R (R u92 Z1463 92) u124 124),(R (R u92 Z1463 92) u124 124)⟩,⟨bk113.1.2.2.1.1,(zp false [17,20,51] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(R (zp true [13,25] [16] 0 0 (by decide)) u78 78),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1076,(R (zp true [13,25,26] [] 0 0 (by decide)) u78 78),Z1076,Z1076⟩,⟨Z1612,(zp false [3,6,39] [] 0 0 (by decide)),Z1612,Z1612⟩,⟨(R u56 Z2793 56),(zp false [20,23,39] [] 0 0 (by decide)),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨Z360,(R (zp true [35,41] [32] 0 1 (by decide)) u106 106),Z360,Z360⟩,⟨Z1173,(zp true [14,26,31] [] 0 0 (by decide)),Z1173,Z1173⟩,⟨Z1877,(zp false [5,9,18] [] 0 0 (by decide)),Z1877,Z1877⟩,⟨(R u62 bk45.2.2.2.1.2.2 62),(zp false [30,33,39] [] 0 0 (by decide)),(R u62 bk45.2.2.2.1.2.2 62),(R u62 bk45.2.2.2.1.2.2 62)⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [7,25,31] [] 0 0 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1283,(zp true [21,25,28] [] 0 0 (by decide)),Z1283,Z1283⟩,⟨(R u43 Z2225 43),(zp false [6,18,57] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(zb 20 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(m.conC 8 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z962,(R (zp true [11,31,41] [] 0 0 (by decide)) u106 106),Z962,Z962⟩,⟨(R u62 (R u30 Z1523 30) 62),(zp true [26,31,35] [] 0 0 (by decide)),(R u62 (R u30 Z1523 30) 62),(R u62 (R u30 Z1523 30) 62)⟩,⟨bk113.2.1.2.1.2.2,(zp false [17,30,51] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z273,(R (zp true [13,38] [32] 0 1 (by decide)) u78 78),Z273,Z273⟩,⟨(R u30 Z1103 30),(R (zp true [13,28,35] [] 0 0 (by decide)) u78 78),(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨(R u92 Z1656 92),(zp false [3,18,24] [] 0 0 (by decide)),(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨(R u56 Z2841 56),(zp false [20,39,57] [] 0 0 (by decide)),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z382,(zp true [7,11,31] [] 0 0 (by decide)),Z382,Z382⟩,⟨Z1190,(R (zp true [14,41,62] [] 0 0 (by decide)) u106 106),Z1190,Z1190⟩,⟨Z1962,(R (zp false [5,17,63] [] 0 0 (by decide)) u64 64),Z1962,Z1962⟩,⟨(R (R Z3260 u111 111) u125 125),(zp false [33,51,53] [] 0 0 (by decide)),(R (R Z3260 u111 111) u125 125),(R (R Z3260 u111 111) u125 125)⟩⟩,⟨⟨(R Z613 u80 80),(R (zp true [7,41,62] [] 0 0 (by decide)) u106 106),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1316,(zp true [21,31,38] [] 0 0 (by decide)),Z1316,Z1316⟩,⟨(R u112 bk107.2.1.2.2.1.2 112),(zp false [6,39,53] [] 0 0 (by decide)),(R u112 bk107.2.1.2.2.1.2 112),(R u112 bk107.2.1.2.2.1.2 112)⟩,(zb 26 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 62 4 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1001,(R (R (zp true [13,14,41] [] 0 0 (by decide)) u78 78) u106 106),Z1001,Z1001⟩,⟨Z1575,(R (zp true [28,41,62] [] 0 0 (by decide)) u106 106),Z1575,Z1575⟩,⟨(R u60 Z2648 60),(zp false [17,53,54] [] 0 0 (by decide)),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z318,(R (zp true [21,37] [16] 0 0 (by decide)) u102 102),Z318,Z318⟩,⟨Z1127,(R (R (zp true [13,37,62] [] 0 0 (by decide)) u78 78) u102 102),Z1127,Z1127⟩,⟨Z1756,(zp false [3,23,57] [] 0 0 (by decide)),Z1756,Z1756⟩,⟨bk49.2.2.2.1.1,(zp false [23,30,53] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [7,14,19] [] 0 0 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R u56 Z1210 56),(zp true [19,25,28] [] 0 0 (by decide)),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R (R Z2046 u101 101) u111 111),(zp false [5,24,51] [] 0 0 (by decide)),(R (R Z2046 u101 101) u111 111),(R (R Z2046 u101 101) u111 111)⟩,⟨Z3337,(R (zp false [39,54,63] [] 0 0 (by decide)) u64 64),Z3337,Z3337⟩⟩,⟨⟨Z767,(zp true [11,14,22] [] 0 0 (by decide)),Z767,Z767⟩,⟨Z1360,(zp true [22,25,62] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨bk49.1.1.1.2.2.1,(R (zp false [9,20,63] [] 0 0 (by decide)) u64 64),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,(zb 34 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 41 4 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [11,21,31] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R u92 Z1441 92),(zp true [22,35,38] [] 0 0 (by decide)),(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u113 Z2521 113),(zp false [17,18,20] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z184,(R (zp true [11,37] [32] 0 1 (by decide)) u102 102),Z184,Z184⟩,⟨Z1034,(R (zp true [13,21,38] [] 0 0 (by decide)) u78 78),Z1034,Z1034⟩,⟨Z1600,(R (zp false [51,63] [40] 0 0 (by decide)) u64 64),Z1600,Z1600⟩,⟨(R u62 (R u56 Z2749 56) 62),(zp false [18,39,53] [] 0 0 (by decide)),(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨Z348,(R (zp true [28,41] [32] 0 1 (by decide)) u106 106),Z348,Z348⟩,⟨Z1156,(zp true [14,21,62] [] 0 0 (by decide)),Z1156,Z1156⟩,⟨Z1859,(zp false [3,53,54] [] 0 0 (by decide)),Z1859,Z1859⟩,⟨bk43.2.2.2.2.2.1,(R (zp false [23,53,63] [] 0 0 (by decide)) u64 64),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R Z506 u78 78),(zp true [7,21,35] [] 0 0 (by decide)),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1249 u120 120),(R (zp true [19,35,37] [] 0 0 (by decide)) u102 102),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2175,(zp false [6,9,53] [] 0 0 (by decide)),Z2175,Z2175⟩,(zb 17 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 48 5 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z929,(zp true [11,26,28] [] 0 0 (by decide)),Z929,Z929⟩,⟨(R u30 Z1467 30),(zp true [25,31,38] [] 0 0 (by decide)),(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨bk113.1.2.2.2.2.1,(zp false [17,23,30] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨(R (R Z244 u77 77) u101 101),(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),(R (R Z244 u77 77) u101 101),(R (R Z244 u77 77) u101 101)⟩,⟨Z1089,(R (R (zp true [13,25,37] [] 0 0 (by decide)) u78 78) u102 102),Z1089,Z1089⟩,⟨Z1616,(zp false [3,17,20] [] 0 0 (by decide)),Z1616,Z1616⟩,⟨(R u56 Z2797 56),(zp false [20,23,57] [] 0 0 (by decide)),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u16 Z364 16),(R (R (zp true [37,41] [32] 0 1 (by decide)) u102 102) u106 106),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1178,(R (zp true [14,28,41] [] 0 0 (by decide)) u106 106),Z1178,Z1178⟩,⟨Z1882,(zp false [5,9,53] [] 0 0 (by decide)),Z1882,Z1882⟩,⟨(R u62 (R u30 Z3165 30) 62),(zp false [30,39,54] [] 0 0 (by decide)),(R u62 (R u30 Z3165 30) 62),(R u62 (R u30 Z3165 30) 62)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [7,26,31] [] 0 0 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1293,(zp true [21,25,62] [] 0 0 (by decide)),Z1293,Z1293⟩,⟨bk107.1.2.1.2.2.2,(zp false [6,20,54] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(zb 22 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(m.conC 0 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z983,(R (zp true [11,38,41] [] 0 0 (by decide)) u106 106),Z983,Z983⟩,⟨(R u62 (R u30 Z1529 30) 62),(zp true [26,31,62] [] 0 0 (by decide)),(R u62 (R u30 Z1529 30) 62),(R u62 (R u30 Z1529 30) 62)⟩,⟨bk113.2.1.1.2.2.1,(zp false [17,33,51] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R (R (zp true [13,41] [32] 0 1 (by decide)) u78 78) u106 106),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1107,(R (zp true [13,28,62] [] 0 0 (by decide)) u78 78),Z1107,Z1107⟩,⟨(R (R Z1675 u80 80) u94 94),(zp false [3,18,53] [] 0 0 (by decide)),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R u56 Z2847 56),(R (zp false [20,51,63] [] 0 0 (by decide)) u64 64),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z389,(R (zp true [7,13,19] [] 0 0 (by decide)) u78 78),Z389,Z389⟩,⟨Z1194,(zp true [19,21,31] [] 0 0 (by decide)),Z1194,Z1194⟩,⟨(R Z1968 u46 46),(zp false [5,18,53] [] 0 0 (by decide)),(R Z1968 u46 46),(R Z1968 u46 46)⟩,⟨(R (R (R Z3312 u120 120) u124 124) u126 126),(zp false [33,53,54] [] 0 0 (by decide)),(R (R (R Z3312 u120 120) u124 124) u126 126),(R (R (R Z3312 u120 120) u124 124) u126 126)⟩⟩,⟨⟨(R u16 Z673 16),(R (zp true [11,13,22] [] 0 0 (by decide)) u78 78),(R u16 Z673 16),(R u16 Z673 16)⟩,⟨(R u30 Z1326 30),(zp true [21,35,38] [] 0 0 (by decide)),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨bk45.1.2.2.1.2.1,(R (zp false [6,51,63] [] 0 0 (by decide)) u64 64),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,(zb 29 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R Z1010 u28 28),(R (zp true [13,19,25] [] 0 0 (by decide)) u78 78),(R Z1010 u28 28),(R Z1010 u28 28)⟩,⟨Z1579,(zp true [31,35,62] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨(R (R Z2676 u120 120) u124 124),(zp false [18,20,51] [] 0 0 (by decide)),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z326,(zp true [22,25] [32] 0 0 (by decide)),Z326,Z326⟩,⟨Z1134,(zp true [14,19,21] [] 0 0 (by decide)),Z1134,Z1134⟩,⟨(R Z1780 u102 102),(zp false [3,24,53] [] 0 0 (by decide)),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2946,(zp false [23,33,51] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨(R (R Z455 u77 77) u105 105),(zp true [7,14,31] [] 0 0 (by decide)),(R (R Z455 u77 77) u105 105),(R (R Z455 u77 77) u105 105)⟩,⟨(R u56 Z1217 56),(zp true [19,25,62] [] 0 0 (by decide)),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2050,(zp false [5,33,39] [] 0 0 (by decide)),Z2050,Z2050⟩,⟨Z3373,(zp false [51,54,57] [] 0 0 (by decide)),Z3373,Z3373⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),(zp true [11,14,31] [] 0 0 (by decide)),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨(R Z1383 u28 28),(R (zp true [22,26,37] [] 0 0 (by decide)) u102 102),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨bk49.1.2.1.1.2.1,(zp false [9,23,54] [] 0 0 (by decide)),bk49.1.2.1.1.2.1,bk49.1.2.1.1.2.1⟩,(zb 35 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 42 4 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z883,(R (zp true [11,21,41] [] 0 0 (by decide)) u106 106),Z883,Z883⟩,⟨(R u92 Z1447 92),(R (zp true [22,38,41] [] 0 0 (by decide)) u106 106),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨bk49.1.2.1.2.2.1,(zp false [17,18,39] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨Z188,(zp true [11,62] [32] 0 0 (by decide)),Z188,Z188⟩,⟨Z1063,(R (zp true [13,22,26] [] 0 0 (by decide)) u78 78),Z1063,Z1063⟩,⟨Z1604,(zp false [3,5,23] [] 0 0 (by decide)),Z1604,Z1604⟩,⟨(R (R Z2782 u120 120) u126 126),(zp false [18,51,54] [] 0 0 (by decide)),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z352,(R (zp true [31,37] [32] 0 1 (by decide)) u102 102),Z352,Z352⟩,⟨Z1161,(zp true [14,22,31] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨Z1864,(zp false [5,6,17] [] 0 0 (by decide)),Z1864,Z1864⟩,⟨(R Z3047 u124 124),(zp false [24,30,53] [] 0 0 (by decide)),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),(zp true [7,21,62] [] 0 0 (by decide)),(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨Z1254,(zp true [21,22,25] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨bk43.1.2.2.2.1.2,(zp false [6,17,33] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,(zb 18 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 55 2 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z933,(zp true [11,28,31] [] 0 0 (by decide)),Z933,Z933⟩,⟨Z1477,(zp true [25,35,62] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨bk113.1.2.2.2.2.2,(zp false [17,23,53] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨Z257,(R (zp true [13,31] [32] 0 0 (by decide)) u78 78),Z257,Z257⟩,⟨Z1094,(R (zp true [13,26,28] [] 0 0 (by decide)) u78 78),Z1094,Z1094⟩,⟨Z1620,(zp false [3,17,39] [] 0 0 (by decide)),Z1620,Z1620⟩,⟨Z2830,(R (zp false [20,24,63] [] 0 0 (by decide)) u64 64),Z2830,Z2830⟩⟩,⟨⟨(R u16 Z368 16),(R (zp true [41,62] [32] 0 1 (by decide)) u106 106),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1182,(zp true [14,31,38] [] 0 0 (by decide)),Z1182,Z1182⟩,⟨Z1887,(zp false [5,17,20] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨Z3211,(zp false [30,53,57] [] 0 0 (by decide)),Z3211,Z3211⟩⟩,⟨⟨Z565,(R (zp true [7,28,37] [] 0 0 (by decide)) u102 102),Z565,Z565⟩,⟨Z1304,(zp true [21,26,62] [] 0 0 (by decide)),Z1304,Z1304⟩,⟨Z2242,(zp false [6,23,39] [] 0 0 (by decide)),Z2242,Z2242⟩,(zb 23 2 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(m.conC 7 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z988,(R (zp true [13,14,22] [] 0 0 (by decide)) u78 78),Z988,Z988⟩,⟨(R u30 Z1536 30),(R (zp true [26,41,62] [] 0 0 (by decide)) u106 106),(R u30 Z1536 30),(R u30 Z1536 30)⟩,⟨bk113.2.1.1.1.2.1,(zp false [17,39,53] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),(zp true [14,35] [32] 0 1 (by decide)),(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨Z1111,(R (R (zp true [13,31,41] [] 0 0 (by decide)) u78 78) u106 106),Z1111,Z1111⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [3,20,51] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨(R u56 Z2856 56),(R (zp false [20,57,63] [] 0 0 (by decide)) u64 64),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z398,(R (zp true [7,13,26] [] 0 0 (by decide)) u78 78),Z398,Z398⟩,⟨Z1198,(zp true [19,21,62] [] 0 0 (by decide)),Z1198,Z1198⟩,⟨Z2017,(zp false [5,20,53] [] 0 0 (by decide)),Z2017,Z2017⟩,⟨Z3320,(zp false [39,51,53] [] 0 0 (by decide)),Z3320,Z3320⟩⟩,⟨⟨(R u30 (R u16 Z683 16) 30),(R (zp true [11,13,31] [] 0 0 (by decide)) u78 78),(R u30 (R u16 Z683 16) 30),(R u30 (R u16 Z683 16) 30)⟩,⟨(R u92 Z1337 92),(R (R (zp true [21,37,41] [] 0 0 (by decide)) u102 102) u106 106),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [6,54,57] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zb 30 2 (by decide))⟩⟩,⟨⟨⟨Z160,(zp true [7,21] [32] 0 0 (by decide)),Z160,Z160⟩,⟨Z1021,(R (zp true [13,19,35] [] 0 0 (by decide)) u78 78),Z1021,Z1021⟩,⟨Z1583,(R (zp true [31,38,41] [] 0 0 (by decide)) u106 106),Z1583,Z1583⟩,⟨(R (R Z2680 u120 120) u124 124),(zp false [18,23,51] [] 0 0 (by decide)),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z331,(zp true [22,62] [32] 0 1 (by decide)),Z331,Z331⟩,⟨(R Z1143 u94 94),(zp true [14,19,28] [] 0 0 (by decide)),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨bk43.1.1.2.1.2.2,(zp false [3,30,51] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨(R u62 (R u60 Z2959 60) 62),(R (zp false [23,33,63] [] 0 0 (by decide)) u64 64),(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩,⟨⟨Z469,(zp true [7,19,22] [] 0 0 (by decide)),Z469,Z469⟩,⟨(R u56 Z1221 56),(zp true [19,26,62] [] 0 0 (by decide)),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u56 Z2059 56),(zp false [5,39,53] [] 0 0 (by decide)),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨Z3385,(R (zp false [53,54,63] [] 0 0 (by decide)) u64 64),Z3385,Z3385⟩⟩,⟨⟨(R u16 Z780 16),(zp true [11,19,22] [] 0 0 (by decide)),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u92 Z1388 92),(zp true [22,28,31] [] 0 0 (by decide)),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [9,24,63] [] 0 0 (by decide)) u64 64),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zb 37 1 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
