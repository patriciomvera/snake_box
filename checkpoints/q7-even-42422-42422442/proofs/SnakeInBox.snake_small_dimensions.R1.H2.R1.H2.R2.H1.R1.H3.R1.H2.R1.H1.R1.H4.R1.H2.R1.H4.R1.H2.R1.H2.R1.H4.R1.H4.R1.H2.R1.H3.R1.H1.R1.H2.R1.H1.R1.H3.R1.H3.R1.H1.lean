import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s26086 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162419) (lf 57349) (lf 57349)) (node (lf 4094042149) (lf 9150503881753393463326) (lf 4094042149) (lf 4094042149)) (node (lf 121509793800333) (lf 9002749775282748817420) (lf 121509793800333) (lf 121509793800333)) (lf 15906726091)) (node (node (lf 11476770955) (lf 3309941) (lf 11476770955) (lf 11476770955)) (node (lf 105015777091735) (lf 139651802185806) (lf 105015777091735) (lf 105015777091735)) (node (lf 64327135043605) (lf 6494019607249497178132) (lf 64327135043605) (lf 64327135043605)) (lf 13577312605488242360368)) (node (node (lf 12416393365) (lf 1572928) (lf 12416393365) (lf 12416393365)) (node (lf 69823350956087) (lf 9298276022413756923988) (lf 69823350956087) (lf 69823350956087)) (node (lf 2056413) (lf 6789194546121779052586) (lf 2056413) (lf 2056413)) (lf 16577880247)) (node (node (lf 126455112851590) (lf 136354475212896) (lf 126455112851590) (lf 126455112851590)) (node (lf 15503794375) (lf 116012436029500) (lf 15503794375) (lf 15503794375)) (node (lf 7315693605) (lf 1062950674377441336) (lf 7315693605) (lf 7315693605)) (lf 140204578889919))) (node (node (node (lf 2483200005) (lf 3522881) (lf 2483200005) (lf 2483200005)) (node (lf 4228259855) (lf 136350717116456) (lf 4228259855) (lf 4228259855)) (node (lf 131405666967755) (lf 7010555458514021908492) (lf 131405666967755) (lf 131405666967755)) (lf 110016824881924623630630988)) (node (node (lf 113810124955787) (lf 3359103) (lf 113810124955787) (lf 113810124955787)) (node (lf 35737953558553) (lf 7600923349557583544374) (lf 35737953558553) (lf 35737953558553)) (node (lf 103367511432038938879508502) (lf 8560036937906308562980) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 132507057660081)) (node (node (lf 12550660251) (lf 131953610063926) (lf 12550660251) (lf 12550660251)) (node (lf 140200686117047) (lf 950367282910494732) (lf 140200686117047) (lf 140200686117047)) (node (lf 6241820749) (lf 855777391849996330) (lf 6241820749) (lf 6241820749)) (lf 9445854497302812360920)) (node (node (lf 57727649128485) (lf 102264782405656) (lf 57727649128485) (lf 57727649128485)) (node (lf 110514274869385) (lf 140753327775852) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047274567) (lf 1071971067906097212) (lf 7047274567) (lf 7047274567)) (lf 141304224751857))) (node (node (node (lf 9597689991) (lf 3342673) (lf 9597689991) (lf 9597689991)) (node (lf 7583703081) (lf 138550679928886) (lf 7583703081) (lf 7583703081)) (node (lf 53331750412361) (lf 1098955282677465100) (lf 53331750412361) (lf 53331750412361)) (lf 69826572574823)) (node (node (lf 10268876947) (lf 116558433779736) (lf 10268876947) (lf 10268876947)) (node (lf 136901614182553) (lf 9371954898024021098554) (lf 136901614182553) (lf 136901614182553)) (node (lf 5973385289) (lf 9002803831672416895012) (lf 5973385289) (lf 5973385289)) (lf 9224480056519836713138)) (node (node (lf 86441664369572064459407374) (lf 116561118134336) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1441187619047702584) (lf 140751649669156) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 778271) (lf 1153051258388316202) (lf 778271) (lf 778271)) (lf 16980598971)) (node (node (lf 101716705222821) (lf 8265096191712208519192) (lf 101716705222821) (lf 101716705222821)) (node (lf 13893214411) (lf 6494019600652427411464) (lf 13893214411) (lf 13893214411)) (node (lf 66528037642281) (lf 1153055657777070142) (lf 66528037642281) (lf 66528037642281)) (lf 3318163))) (node (node (node (lf 92919001325703) (lf 3162467) (lf 92919001325703) (lf 92919001325703)) (node (lf 102266796662930) (lf 138551351017536) (lf 102266796662930) (lf 102266796662930)) (node (lf 132505178579145) (lf 6789167509130851991566) (lf 132505178579145) (lf 132505178579145)) (lf 1080995317913796814)) (node (node (lf 10671546515) (lf 138549069316126) (lf 10671546515) (lf 10671546515)) (node (lf 855786745484361882) (lf 8855446071655795523656) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16711885001) (lf 1153035864822644772) (lf 16711885001) (lf 16711885001)) (lf 1135043461982863588)) (node (node (lf 1351717) (lf 123158993305676) (lf 1351717) (lf 1351717)) (node (lf 11953940561512800755716) (lf 1098994318964588586) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 843877) (lf 8707718983484380266544) (lf 843877) (lf 843877)) (lf 141304224719085)) (node (node (lf 352267) (lf 136350046027806) (lf 352267) (lf 352267)) (node (lf 100344827939109294114947084) (lf 1153035862943596552) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136904835899593) (lf 1153055660998295662) (lf 136904835899593) (lf 136904835899593)) (lf 3490073)))) (node (node (node (node (lf 1138821) (lf 3359031) (lf 1138821) (lf 1138821)) (node (lf 7315365937) (lf 9150593953745941037086) (lf 7315365937) (lf 7315365937)) (node (lf 8117504253868195217548) (lf 1153012773467504652) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16040943787)) (node (node (lf 13624270987) (lf 3424633) (lf 13624270987) (lf 13624270987)) (node (lf 105015642841255) (lf 139652204838996) (lf 105015642841255) (lf 105015642841255)) (node (lf 134704470204565) (lf 792714902304587796) (lf 134704470204565) (lf 134704470204565)) (lf 132507192107217)) (node (node (lf 14563877001) (lf 1736788) (lf 14563877001) (lf 14563877001)) (node (lf 4228341815) (lf 9298276029010826690656) (lf 4228341815) (lf 4228341815)) (node (lf 1826971) (lf 7674638261661448142890) (lf 1826971) (lf 1826971)) (lf 2039929)) (node (node (lf 26940786663461) (lf 138554572243056) (lf 26940786663461) (lf 26940786663461)) (node (lf 15503777927) (lf 134154579509308) (lf 15503777927) (lf 15503777927)) (node (lf 15906709733) (lf 8781505964177399201848) (lf 15906709733) (lf 15906709733)) (lf 9445881521099197104318))) (node (node (node (lf 10000343173) (lf 3227973) (lf 10000343173) (lf 10000343173)) (node (lf 7449436199) (lf 7527172394363048755240) (lf 7449436199) (lf 7449436199)) (node (lf 131405666967695) (lf 9002803818478277361676) (lf 131405666967695) (lf 131405666967695)) (lf 139104396091621)) (node (node (lf 113259295359110) (lf 3473791) (lf 113259295359110) (lf 113259295359110)) (node (lf 35737953443865) (lf 9150593966940080570422) (lf 35737953443865) (lf 35737953443865)) (node (lf 2023641) (lf 7674611236765148987428) (lf 2023641) (lf 2023641)) (lf 141303419117745)) (node (node (lf 10403094669) (lf 105565599039546) (lf 10403094669) (lf 10403094669)) (node (lf 140200551833759) (lf 950352989795991572) (lf 140200551833759) (lf 140200551833759)) (node (lf 15101305037) (lf 1062942977796046890) (lf 15101305037) (lf 15101305037)) (lf 9445854497302006923448)) (node (node (lf 31339370061833) (lf 113259898847256) (lf 31339370061833) (lf 31339370061833)) (node (lf 119310502109321) (lf 6493884492663606050824) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577798375) (lf 1071984262045827132) (lf 16577798375) (lf 16577798375)) (lf 141304224686273))) (node (node (node (lf 10134610055) (lf 3424599) (lf 10134610055) (lf 10134610055)) (node (lf 12886352040) (lf 112162668904506) (lf 12886352040) (lf 12886352040)) (node (lf 62127843418185) (lf 1153025967607234572) (lf 62127843418185) (lf 62127843418185)) (lf 7449927759)) (node (node (lf 14295408773) (lf 138548666662936) (lf 14295408773) (lf 14295408773)) (node (lf 1116998273120665752) (lf 7822347334334842257472) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 8120967257) (lf 8560118002699601379364) (lf 8120967257) (lf 8120967257)) (lf 68727597867109)) (node (node (lf 12819095695) (lf 138551351017536) (lf 12819095695) (lf 12819095695)) (node (lf 106115691389105) (lf 1004399485335765034) (lf 106115691389105) (lf 106115691389105)) (node (lf 1826975) (lf 7010591507102250238000) (lf 1826975) (lf 1826975)) (lf 16846315707)) (node (node (lf 128105521160357) (lf 6862945487022662680606) (lf 128105521160357) (lf 128105521160357)) (node (lf 13893197963) (lf 792708305234821128) (lf 13893197963) (lf 13893197963)) (node (lf 108807751488355205487820840) (lf 1153052359644790852) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3211529))) (node (node (node (lf 756688309476966532) (lf 3211625) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1499191) (lf 131954818023496) (lf 1499191) (lf 1499191)) (node (lf 1008921229322191048) (lf 792711603769704462) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 62129856946281)) (node (node (lf 6715326495144419672198) (lf 105564391079976) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1126002723126591642) (lf 8855365009061525962828) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 761931) (lf 1153055656032239652) (lf 761931) (lf 761931)) (lf 1135043461982748884)) (node (node (lf 125355601207428) (lf 139651667968076) (lf 125355601207428) (lf 125355601207428)) (node (lf 112713432342661) (lf 122607358148656) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925349) (lf 8781587024572645507120) (lf 1925349) (lf 1925349)) (lf 1153060609606975708)) (node (node (lf 128655344099466) (lf 7084369466302363254814) (lf 128655344099466) (lf 128655344099466)) (node (lf 130306155323595) (lf 666609714691473420) (lf 130306155323595) (lf 130306155323595)) (lf 136905372803241) (lf 3440927)))) (node (node (node (node (lf 1204363) (lf 3359035) (lf 1204363) (lf 1204363)) (node (lf 7315169293) (lf 9372062969021915398174) (lf 7315169293) (lf 7315169293)) (node (lf 8707854109071898083468) (lf 7010528436916257636364) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1941613)) (node (node (lf 1155085) (lf 3539321) (lf 1155085) (lf 1155085)) (node (lf 135802505322663) (lf 139653010145376) (lf 135802505322663) (lf 135802505322663)) (node (lf 9003002017000365523092) (lf 1062930883168141332) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 141303419363537)) (node (node (lf 2080595987) (lf 2064508) (lf 2080595987) (lf 2080595987)) (node (lf 8523341883) (lf 140751649439752) (lf 8523341883) (lf 8523341883)) (node (lf 2056395) (lf 9002803834970951778346) (lf 2056395) (lf 2056395)) (lf 13872496543863466033208)) (node (node (lf 31339370061863) (lf 139654889193596) (lf 31339370061863) (lf 31339370061863)) (node (lf 57729259986953) (lf 950373883335802942) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443613413) (lf 1153051259327840312) (lf 16443613413) (lf 16443613413)) (lf 141304359002353))) (node (node (node (lf 11074117765) (lf 3457353) (lf 11074117765) (lf 11074117765)) (node (lf 7449403407) (lf 9372026945722454507560) (lf 7449403407) (lf 7449403407)) (node (lf 8191291231262545068174) (lf 8707691942095406694412) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 9298240007368016167116)) (node (node (lf 3422724115) (lf 92369177608216) (lf 3422724115) (lf 3422724115)) (node (lf 11511308765289750265880) (lf 8265042167208377647162) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1728663) (lf 1153014974101405732) (lf 1728663) (lf 1728663)) (lf 9445818464106941382832)) (node (node (lf 14832279693) (lf 123157785346106) (lf 14832279693) (lf 14832279693)) (node (lf 1144019871287689374) (lf 1004399484933111844) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 16980353237) (lf 8707718980185845383210) (lf 16980353237) (lf 16980353237)) (lf 8389615731)) (node (node (lf 97318121824421) (lf 136349643374616) (lf 97318121824421) (lf 97318121824421)) (node (lf 128107668906121) (lf 6125057697579801018376) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040911047) (lf 140753326932028) (lf 16040911047) (lf 16040911047)) (lf 9482770506747171700960))) (node (node (node (lf 13356032135) (lf 3318163) (lf 13356032135) (lf 13356032135)) (node (lf 131954281685160) (lf 136351925076026) (lf 131954281685160) (lf 131954281685160)) (node (lf 12396716465226540220488) (lf 1153049057351761932) (lf 12396716465226540220488) (lf 12396716465226540220488)) (lf 132507192090831)) (node (node (lf 3691192343) (lf 102265185058846) (lf 3691192343) (lf 3691192343)) (node (lf 94905178124558541550665754) (lf 8265060189303468556360) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8120901657) (lf 855774093315112996) (lf 8120901657) (lf 8120901657)) (lf 139104933028083)) (node (node (lf 1581215) (lf 116561655005256) (lf 1581215) (lf 1581215)) (node (lf 17248559295) (lf 122606955495466) (lf 17248559295) (lf 17248559295)) (node (lf 1585320401457348696) (lf 855780690384879664) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 68727329366077)) (node (node (lf 128104984289417) (lf 100066161770526) (lf 128104984289417) (lf 128104984289417)) (node (lf 59928551710789) (lf 7010591485112017682440) (lf 59928551710789) (lf 59928551710789)) (node (lf 108807751488355205353373736) (lf 1153049061915164752) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3244301))) (node (node (node (lf 900812294652502150) (lf 3309933) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 93694038668630720082395158) (lf 116561923440716) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1080987069898653896) (lf 7674674275065304383502) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 62129856913457)) (node (node (lf 10330573028832560988180) (lf 116559507521576) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 8389140541) (lf 8855392031758801862734) (lf 8389140541) (lf 8389140541)) (node (lf 1007699) (lf 6789194543922755797030) (lf 1007699) (lf 1007699)) (lf 8523800691)) (node (node (lf 3691323431) (lf 136353267253326) (lf 3691323431) (lf 3691323431)) (node (lf 117111747289221) (lf 1062965522348212272) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990891) (lf 8781713125362212110384) (lf 1990891) (lf 1990891)) (lf 2089087)) (node (node (lf 3288686605) (lf 9150422816960100646942) (lf 3288686605) (lf 3288686605)) (node (lf 130305886871693) (lf 6272631652368769122316) (lf 130305886871693) (lf 130305886871693)) (lf 8855486620552901755048) (lf 3178789)))) (node (node (node (node (lf 2483101701) (lf 3408193) (lf 2483101701) (lf 2483101701)) (node (lf 3288686607) (lf 109962437656616) (lf 3288686607) (lf 3288686607)) (node (lf 100948774286038799349235726) (lf 9002776796880513089548) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 8389533805)) (node (node (lf 112159649513604) (lf 3391869) (lf 112159649513604) (lf 112159649513604)) (node (lf 9076626847213796245654) (lf 139654620758136) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778263) (lf 1153051256911921172) (lf 778263) (lf 778263)) (lf 132507057856721)) (node (node (lf 1269907) (lf 112162400469046) (lf 1269907) (lf 1269907)) (node (lf 69823216672799) (lf 950356287794053132) (lf 69823216672799) (lf 69823216672799)) (node (lf 1810525) (lf 7010591503803715354666) (lf 1810525) (lf 1810525)) (lf 136905775554793)) (node (node (lf 57728185999399) (lf 9371657641756916432920) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729796874249) (lf 140751447679056) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443547813) (lf 1062957271447273532) (lf 16443547813) (lf 16443547813)) (lf 141304358969569))) (node (node (node (lf 13221798021) (lf 3457359) (lf 13221798021) (lf 13221798021)) (node (lf 925745) (lf 112162400469046) (lf 925745) (lf 925745)) (node (lf 1712209) (lf 882782497342455820) (lf 1712209) (lf 1712209)) (lf 1135037413930598604)) (node (node (lf 7748434236364146507923) (lf 105563317338136) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136901614297257) (lf 8265096210403906191418) (lf 136901614297257) (lf 136901614297257)) (node (lf 1630359) (lf 7674638258362913259556) (lf 1630359) (lf 1630359)) (lf 16846332147)) (node (node (lf 10551960965571011592206) (lf 139650460008506) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 35738356260921) (lf 950373881590972452) (lf 35738356260921) (lf 35738356260921)) (node (lf 2072797) (lf 1153035865225297962) (lf 2072797) (lf 2072797)) (lf 8523833403)) (node (node (lf 97318121824393) (lf 7527136356769936703512) (lf 97318121824393) (lf 97318121824393)) (node (lf 8560262138234951729288) (lf 8560027915313891016712) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9076870068535266164902) (lf 8560172060188781084734) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 9482761497348356702400))) (node (node (node (lf 9740205152082650513412) (lf 3473761) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1378164161762451474) (lf 113262583201856) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 123709085573321) (lf 6789068429939049660430) (lf 123709085573321) (lf 123709085573321)) (lf 140203773485263)) (node (node (lf 10268893331) (lf 113260301500446) (lf 10268893331) (lf 10268893331)) (node (lf 105015911211163) (lf 8855365006862502707272) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564368537) (lf 1098968476816998436) (lf 14564368537) (lf 14564368537)) (lf 139104933028053)) (node (node (lf 1581209) (lf 138551887888456) (lf 1581209) (lf 1581209)) (node (lf 1153027620231119024) (lf 1004417077522071594) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15101272273) (lf 1062946276330930224) (lf 15101272273) (lf 15101272273)) (lf 14020088513050138345532)) (node (node (lf 8560118009301034123400) (lf 113260301500446) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 59928551661581) (lf 7231979435594699227144) (lf 59928551661581) (lf 59928551661581)) (node (lf 136904835915945) (lf 8781713156148537688168) (lf 136904835915945) (lf 136904835915945)) (lf 3375385))) (node (node (node (lf 2885787659) (lf 3482023) (lf 2885787659) (lf 2885787659)) (node (lf 105015777091763) (lf 139651667968076) (lf 105015777091763) (lf 105015777091763)) (node (lf 1745107) (lf 140747018305550) (lf 1745107) (lf 1745107)) (lf 62129722499121)) (node (node (lf 10268893321) (lf 138549740404776) (lf 10268893321) (lf 10268893321)) (node (lf 35738356244511) (lf 9372081009808703979598) (lf 35738356244511) (lf 35738356244511)) (node (lf 1007643) (lf 855775192826740774) (lf 1007643) (lf 1007643)) (lf 17114800375)) (node (node (lf 127004935774343) (lf 136353669906516) (lf 127004935774343) (lf 127004935774343)) (node (lf 1026937276696404100) (lf 140752455073840) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 7047258181) (lf 140749434224690) (lf 7047258181) (lf 7047258181)) (lf 141304358985967)) (node (node (lf 7315218469) (lf 9150449838557864919070) (lf 7315218469) (lf 7315218469)) (node (lf 130306960662733) (lf 7010501415318493364236) (lf 130306960662733) (lf 130306960662733)) (lf 7449960491) (lf 3162407))))) (node (node (node (node (node (lf 155655) (lf 3227955) (lf 155655) (lf 155655)) (node (lf 3288637453) (lf 9298077834343338311710) (lf 3288637453) (lf 3288637453)) (node (lf 130305886822541) (lf 1153011673955860492) (lf 130305886822541) (lf 130305886822541)) (lf 15906726059)) (node (node (lf 13624254603) (lf 3252619) (lf 13624254603) (lf 13624254603)) (node (lf 135802505339063) (lf 123159530176596) (lf 135802505339063) (lf 135802505339063)) (node (lf 102762974726248130400632900) (lf 765693304540315668) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 13577312604388730732592)) (node (node (lf 14563877013) (lf 1638472) (lf 14563877013) (lf 14563877013)) (node (lf 4362592287) (lf 9372081013107238862932) (lf 4362592287) (lf 4362592287)) (node (lf 1810587) (lf 792726996932493354) (lf 1810587) (lf 1810587)) (lf 17114783975)) (node (node (lf 1035927981128999046) (lf 138553498501216) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 13490512007) (lf 122609505796156) (lf 13490512007) (lf 13490512007)) (node (lf 7852564549) (lf 1071957873766400056) (lf 7852564549) (lf 7852564549)) (lf 140204578824383))) (node (node (node (lf 4630683653) (lf 3547567) (lf 4630683653) (lf 4630683653)) (node (lf 7449600049) (lf 138549740404776) (lf 7449600049) (lf 7449600049)) (node (lf 114912858300559) (lf 7231916387398939181068) (lf 114912858300559) (lf 114912858300559)) (lf 139104396091627)) (node (node (lf 113810124955783) (lf 3383707) (lf 113810124955783) (lf 113810124955783)) (node (lf 66524816023607) (lf 7822284278442500816950) (lf 66524816023607) (lf 66524816023607)) (node (lf 1777875) (lf 6494019616045590200356) (lf 1777875) (lf 1777875)) (lf 141303419314385)) (node (node (lf 12550627467) (lf 136351656640566) (lf 12550627467) (lf 12550627467)) (node (lf 105015911309471) (lf 1062965519932293132) (lf 105015911309471) (lf 105015911309471)) (node (lf 8389369941) (lf 882798990016872490) (lf 8389369941) (lf 8389369941)) (lf 9445854497302812360888)) (node (node (lf 31338833158153) (lf 105563317338136) (lf 31338833158153) (lf 31338833158153)) (node (lf 128107132035271) (lf 140753327874156) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047274535) (lf 1098992666072973372) (lf 7047274535) (lf 7047274535)) (lf 141304224751841))) (node (node (node (lf 10134560903) (lf 3375445) (lf 10134560903) (lf 10134560903)) (node (lf 7583834161) (lf 139650191573046) (lf 7583834161) (lf 7583834161)) (node (lf 62127843434569) (lf 140746884087820) (lf 62127843434569) (lf 62127843434569)) (lf 69826572574799)) (node (node (lf 14295408787) (lf 123155503644696) (lf 14295408787) (lf 14295408787)) (node (lf 864792845495894168) (lf 7822320312737077985344) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 8120901717) (lf 1153018272636338212) (lf 8120901717) (lf 8120901717)) (lf 2007157)) (node (node (lf 10671579279) (lf 123158187999296) (lf 10671579279) (lf 10671579279)) (node (lf 1441187619047702576) (lf 140752454975524) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1843423) (lf 1153055656434892842) (lf 1843423) (lf 1843423)) (lf 17114816755)) (node (node (lf 97318121808009) (lf 9150539907251877609496) (lf 97318121808009) (lf 97318121808009)) (node (lf 15772262603) (lf 7010528434717234380808) (lf 15772262603) (lf 15772262603)) (node (lf 62129453998121) (lf 8707800059272789360708) (lf 62129453998121) (lf 62129453998121)) (lf 3326211))) (node (node (node (lf 110512261111943) (lf 3195235) (lf 110512261111943) (lf 110512261111943)) (node (lf 133053122240658) (lf 139650862661696) (lf 133053122240658) (lf 133053122240658)) (node (lf 132506252353741) (lf 765690006005432334) (lf 132506252353741) (lf 132506252353741)) (lf 1144046262788374734)) (node (node (lf 12282159251) (lf 139648580960286) (lf 12282159251) (lf 12282159251)) (node (lf 1126004372998078634) (lf 9371954905720602493000) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 14564270233) (lf 8707908128071660404772) (lf 14564270233) (lf 14564270233)) (lf 1135043461982863572)) (node (node (lf 1315106069458231300) (lf 131955086458956) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 11953940565910847266820) (lf 140751649718314) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 942183) (lf 8707746005082144538672) (lf 942183) (lf 942183)) (lf 141304224653533)) (node (node (lf 12483649674) (lf 138549069316126) (lf 12483649674) (lf 12483649674)) (node (lf 100344827939107644646129676) (lf 1153051256106614792) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 136904835899561) (lf 3522841)))) (node (node (node (node (lf 1204357) (lf 3424567) (lf 1204357) (lf 1204357)) (node (lf 7315267597) (lf 9298167906335885885470) (lf 7315267597) (lf 7315267597)) (node (lf 8707800064226900869260) (lf 6494019602851450667020) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16846250155)) (node (node (lf 11476885643) (lf 3449251) (lf 11476885643) (lf 11476885643)) (node (lf 105015642841239) (lf 131956428636256) (lf 105015642841239) (lf 105015642841239)) (node (lf 9003002018649834406084) (lf 8707655917696434176020) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 132507192107185)) (node (node (lf 14564139161) (lf 1835104) (lf 14564139161) (lf 14564139161)) (node (lf 34638576148511) (lf 9372063005305799114848) (lf 34638576148511) (lf 34638576148511)) (node (lf 1728715) (lf 8560081977201117233194) (lf 1728715) (lf 1728715)) (lf 66528306077753)) (node (node (lf 31338833174565) (lf 139654083887216) (lf 31338833174565) (lf 31338833174565)) (node (lf 1035941177416278150) (lf 17180549180) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16443580645) (lf 8707800052675719594040) (lf 16443580645) (lf 16443580645)) (lf 9445881518900173848766))) (node (node (node (lf 11074084997) (lf 3293509) (lf 11074084997) (lf 11074084997)) (node (lf 7449600043) (lf 8855364989270316662824) (lf 7449600043) (lf 7449600043)) (node (lf 113813078204559) (lf 1153018271025725452) (lf 113813078204559) (lf 113813078204559)) (lf 132507057823949)) (node (node (lf 113260302033034) (lf 3506559) (lf 113260302033034) (lf 113260302033034)) (node (lf 66524816023593) (lf 7527136375461634375738) (lf 66524816023593) (lf 66524816023593)) (node (lf 1777815) (lf 8560054952304818077732) (lf 1777815) (lf 1777815)) (lf 9445818464107210014928)) (node (node (lf 1220749) (lf 109963645616186) (lf 1220749) (lf 1220749)) (node (lf 864796144299327646) (lf 950352990869733412) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 16980386013) (lf 1071950177185005610) (lf 16980386013) (lf 16980386013)) (lf 9445854496202495295672)) (node (node (lf 57728186064937) (lf 116558433779736) (lf 57728186064937) (lf 57728186064937)) (node (lf 128106595131529) (lf 8781280757807751200776) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257863) (lf 140753058463804) (lf 15638257863) (lf 15638257863)) (lf 141304224555201))) (node (node (node (lf 11208351879) (lf 3490135) (lf 11208351879) (lf 11208351879)) (node (lf 131954281685160) (lf 116560715481146) (lf 131954281685160) (lf 131954281685160)) (node (lf 62128917192781) (lf 8707745985290935238668) (lf 62128917192781) (lf 62128917192781)) (lf 8523735119)) (node (node (lf 954846693886673028) (lf 92369580261406) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1531963) (lf 9150512907644345892928) (lf 1531963) (lf 1531963)) (node (lf 6510288921) (lf 8707691955289546227748) (lf 6510288921) (lf 6510288921)) (lf 68727597867093)) (node (node (lf 105014032031887) (lf 139650862661696) (lf 105014032031887) (lf 105014032031887)) (node (lf 12953575609) (lf 950357389318963242) (lf 12953575609) (lf 12953575609)) (node (lf 1843297) (lf 8560118009296671146032) (lf 1843297) (lf 1843297)) (lf 16846250171)) (node (node (lf 128104447385737) (lf 7600815249972386922526) (lf 128104447385737) (lf 128104447385737)) (node (lf 1053955576194228362) (lf 8560081958509419560968) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 108807456308923179341512744) (lf 1153055658179723332) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3293449))) (node (node (node (lf 900803497552822404) (lf 3309929) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 34638441930803) (lf 136352864600136) (lf 34638441930803) (lf 34638441930803)) (node (lf 1080978823360118984) (lf 8781442890692871716878) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 62129856946257)) (node (node (lf 1253401) (lf 109962437656616) (lf 1253401) (lf 1253401)) (node (lf 4362575931) (lf 8855446073854818779212) (lf 4362575931) (lf 4362575931)) (node (lf 1007709) (lf 765703200144965670) (lf 1007709) (lf 1007709)) (lf 2023543)) (node (node (lf 125355601207428) (lf 116562057658446) (lf 125355601207428) (lf 125355601207428)) (node (lf 125908377215173) (lf 950363986791481392) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990885) (lf 1153035865627951152) (lf 1990885) (lf 1990885)) (lf 1153060609606910172)) (node (node (lf 128655344099466) (lf 9371765731446508404766) (lf 128655344099466) (lf 128655344099466)) (node (lf 114912724082829) (lf 8707529812508821061644) (lf 114912724082829) (lf 114912724082829)) (lf 132506789159081) (lf 3473695)))) (node (node (node (node (lf 80273610948740) (lf 3391803) (lf 80273610948740) (lf 80273610948740)) (node (lf 7315365901) (lf 100066832859176) (lf 7315365901) (lf 7315365901)) (node (lf 1695823) (lf 7231889365801174908940) (lf 1695823) (lf 1695823)) (lf 68727060930667)) (node (node (lf 1207006482449645572) (lf 3187075) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 7010591510958326464662) (lf 136355548954736) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 729159) (lf 140747420958740) (lf 729159) (lf 729159)) (lf 141303419363505)) (node (node (lf 2080595979) (lf 2080894) (lf 2080595979) (lf 2080595979)) (node (lf 69823216705567) (lf 950349690724188172) (lf 69823216705567) (lf 69823216705567)) (node (lf 1663131) (lf 1153018273038991402) (lf 1663131) (lf 1663131)) (lf 13872496543862660726840)) (node (node (lf 26940786663433) (lf 86871619387416) (lf 26940786663433) (lf 26940786663433)) (node (lf 57729796874309) (lf 1062972120357503038) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676933) (lf 1062953972912341052) (lf 15906676933) (lf 15906676933)) (lf 141304359002337))) (node (node (node (lf 13221601413) (lf 3375437) (lf 13221601413) (lf 13221601413)) (node (lf 11142328850567661961254) (lf 102266795671606) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 8781650092566125297806) (lf 8781478918390379118604) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 1135039063399416036)) (node (node (lf 10134659219) (lf 1245208) (lf 10134659219) (lf 10134659219)) (node (lf 106115288719529) (lf 9371846811632964010042) (lf 106115288719529) (lf 106115288719529)) (node (lf 1827015) (lf 6789194542823244169252) (lf 1827015) (lf 1827015)) (lf 9445818463007429755056)) (node (node (lf 120956615032972) (lf 131953878499386) (lf 120956615032972) (lf 120956615032972)) (node (lf 1144019871287656606) (lf 116009483075620) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1810645) (lf 7674728333653995716650) (lf 1810645) (lf 1810645)) (lf 8389615675)) (node (node (lf 101716168335525) (lf 138548666662936) (lf 101716168335525) (lf 101716168335525)) (node (lf 8560262142083443769540) (lf 6493992579054663139336) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040911015) (lf 140753461166140) (lf 16040911015) (lf 16040911015)) (lf 9482770506747171569856))) (node (node (node (lf 7305658333200028598407) (lf 3375457) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1466419) (lf 138550948364346) (lf 1466419) (lf 1466419)) (node (lf 114912858317001) (lf 9003074034455920082956) (lf 114912858317001) (lf 114912858317001)) (lf 140203907735783)) (node (node (lf 2080563219) (lf 105563719991326) (lf 2080563219) (lf 2080563219)) (node (lf 94905178124558541550600218) (lf 8855355999663247949896) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101272277) (lf 936838887815741476) (lf 15101272277) (lf 15101272277)) (lf 136905641320661)) (node (node (lf 1843359) (lf 123158724870216) (lf 1843359) (lf 1843359)) (node (lf 12953526449) (lf 950363986388828202) (lf 12953526449) (lf 12953526449)) (node (lf 1585320401457348688) (lf 882802288551755824) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 14020088513050675347548)) (node (node (lf 128105521160329) (lf 102265185058846) (lf 128105521160329) (lf 128105521160329)) (node (lf 59928820162629) (lf 1044909887320457224) (lf 59928820162629) (lf 59928820162629)) (node (lf 136905372803303) (lf 8781713142954398154832) (lf 136905372803303) (lf 136905372803303)) (lf 3326221))) (node (node (node (lf 900812294652502148) (lf 3162479) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 93696104730989123407855654) (lf 123158993305676) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 696403) (lf 8560117990604973473806) (lf 696403) (lf 696403)) (lf 62129856716849)) (node (node (lf 10330573028832560988168) (lf 123156577386536) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1564735) (lf 9150539936938691559502) (lf 1564735) (lf 1564735)) (node (lf 679963) (lf 792724797909237798) (lf 679963) (lf 679963)) (lf 8523800679)) (node (node (lf 10847144912192706764806) (lf 138552290541646) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 1026937276964864197) (lf 1062972119417978928) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 133056612319460) (lf 9003074054247129382960) (lf 133056612319460) (lf 133056612319460)) (lf 14093884496544902398014)) (node (node (lf 7315267627) (lf 9371783745845017919518) (lf 7315267627) (lf 7315267627)) (node (lf 121510062301381) (lf 6493992581253686394892) (lf 121510062301381) (lf 121510062301381)) (lf 9150666052579047833768) (lf 3195173)))) (node (node (node (node (lf 4630585349) (lf 3440961) (lf 4630585349) (lf 4630585349)) (node (lf 7449485355) (lf 112161460944936) (lf 7449485355) (lf 7449485355)) (node (lf 100949364644900102929465358) (lf 1153014972490792972) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 7584194637)) (node (node (lf 1171471) (lf 3416479) (lf 1171471) (lf 1171471)) (node (lf 9076653869361651826838) (lf 139654889193596) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 974919) (lf 1153052356423565332) (lf 974919) (lf 974919)) (lf 132507057856689)) (node (node (lf 1269899) (lf 113261912113206) (lf 1269899) (lf 1269899)) (node (lf 8523341855) (lf 1004399483322499084) (lf 8523341855) (lf 8523341855)) (node (lf 6510321749) (lf 8560118005998136262698) (lf 6510321749) (lf 6510321749)) (lf 136905775456441)) (node (node (lf 57727112241161) (lf 92369177608216) (lf 57727112241161) (lf 57727112241161)) (node (lf 99135754527527676485877828) (lf 140752455336016) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15369543845) (lf 140750642249788) (lf 15369543845) (lf 15369543845)) (lf 141304358969537))) (node (node (node (lf 1105927) (lf 3539279) (lf 1105927) (lf 1105927)) (node (lf 4362477609) (lf 116560447045686) (lf 4362477609) (lf 4362477609)) (node (lf 44535523156041) (lf 936825693676208140) (lf 44535523156041) (lf 44535523156041)) (lf 1135039063399366860)) (node (node (lf 1220629) (lf 109961363914776) (lf 1220629) (lf 1220629)) (node (lf 136901614297241) (lf 8855446063959214129210) (lf 136901614297241) (lf 136901614297241)) (node (lf 2023575) (lf 8560081973902582349860) (lf 2023575) (lf 2023575)) (lf 16443662515)) (node (node (lf 10551960982613777399830) (lf 109964048269376) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 35738356228145) (lf 1004417077119418404) (lf 35738356228145) (lf 35738356228145)) (node (lf 794719) (lf 8707908131370195288106) (lf 794719) (lf 794719)) (lf 17114833147)) (node (node (lf 128104984289447) (lf 9150449835259330035736) (lf 128104984289447) (lf 128104984289447)) (node (lf 8560262142083443769480) (lf 8707601867903835865096) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1908841) (lf 8560226103384309628990) (lf 1908841) (lf 1908841)) (lf 3162371))) (node (node (node (lf 79791760605869319544422404) (lf 3490145) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1378164162030886930) (lf 116561118134336) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 132505178595529) (lf 6789149494732342476814) (lf 132505178595529) (lf 132505178595529)) (lf 140203773452495)) (node (node (lf 10671562903) (lf 123155906297886) (lf 10671562903) (lf 10671562903)) (node (lf 138001528610987) (lf 8265096218100487585864) (lf 138001528610987) (lf 138001528610987)) (node (lf 15101272265) (lf 140748494700580) (lf 15101272265) (lf 15101272265)) (lf 136905641205973)) (node (node (lf 1843353) (lf 139651399532616) (lf 1843353) (lf 1843353)) (node (lf 1613893) (lf 1044951123436044330) (lf 1613893) (lf 1613893)) (node (lf 17248821465) (lf 1071953475719888944) (lf 17248821465) (lf 17248821465)) (lf 14020088509751603462204)) (node (node (lf 8560118009301034107016) (lf 116558836432926) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 100344827939109294114947140) (lf 7674701293364533772296) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 128108608430249) (lf 1153051262549065832) (lf 128108608430249) (lf 128108608430249)) (lf 3408153))) (node (node (node (lf 2885804043) (lf 3506545) (lf 2885804043) (lf 2885804043)) (node (lf 101717107957927) (lf 116562057658446) (lf 101717107957927) (lf 101717107957927)) (node (lf 1990867) (lf 1153025967741452302) (lf 1990867) (lf 1990867)) (lf 62129454063665)) (node (node (lf 12416393367) (lf 139649252048936) (lf 12416393367) (lf 12416393367)) (node (lf 69823350956091) (lf 9150593983432754987092) (lf 69823350956091) (lf 69823350956091)) (node (lf 104576584825608356753915930) (lf 1062940778772791334) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 16712130791)) (node (node (lf 127005875298439) (lf 138552693194836) (lf 127005875298439) (lf 127005875298439)) (node (lf 1026937276964839556) (lf 950373882933149752) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 7047258149) (lf 1153051258925187122) (lf 7047258149) (lf 7047258149)) (lf 141304358985919)) (node (node (lf 4093992973) (lf 9298023791147809767454) (lf 4093992973) (lf 4093992973)) (node (lf 121510062301325) (lf 7674584201973245181964) (lf 121510062301325) (lf 121510062301325)) (lf 109412288176133265261412394) (lf 3211559))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3277107) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 7315267621) (lf 8265096195010743402526) (lf 7315267621) (lf 7315267621)) (node (lf 130306960629901) (lf 6272640659568023879692) (lf 130306960629901) (lf 130306960629901)) (lf 16846282987)) (node (node (lf 10403045515) (lf 3375481) (lf 10403045515) (lf 10403045515)) (node (lf 101717107859607) (lf 131955623329876) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762089264516544363790356) (lf 7010528441314304147476) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 132507192107241)) (node (node (lf 101715094446217) (lf 1671244) (lf 101715094446217) (lf 101715094446217)) (node (lf 8523358271) (lf 9298240000213807661152) (lf 8523358271) (lf 8523358271)) (node (lf 1827019) (lf 7010555475006696325162) (lf 1827019) (lf 1827019)) (lf 17114783927)) (node (node (lf 126456052375686) (lf 139653010145376) (lf 126456052375686) (lf 126456052375686)) (node (lf 15503843527) (lf 129756532932668) (lf 15503843527) (lf 15503843527)) (node (lf 7852564517) (lf 1098979471933276216) (lf 7852564517) (lf 7852564517)) (lf 9445881521099734106334))) (node (node (node (lf 4630814725) (lf 3178821) (lf 4630814725) (lf 4630814725)) (node (lf 7449485327) (lf 139649252048936) (lf 7449485327) (lf 7449485327)) (node (lf 131405666967751) (lf 8560081960708442816524) (lf 131405666967751) (lf 131405666967751)) (lf 132507057873101)) (node (node (lf 86871016292486) (lf 3408255) (lf 86871016292486) (lf 86871016292486)) (node (lf 31339772715033) (lf 9371810780636921724982) (lf 31339772715033) (lf 31339772715033)) (node (lf 1827033) (lf 765702100633337892) (lf 1827033) (lf 1827033)) (lf 141303419314353)) (node (node (lf 1269909) (lf 138550679928886) (lf 1269909) (lf 1269909)) (node (lf 140200551866551) (lf 140752454778892) (lf 140200551866551) (lf 140200551866551)) (node (lf 8389369933) (lf 936842186350624810) (lf 8389369933) (lf 8389369933)) (lf 9445854497302812229816)) (node (node (lf 57728185999397) (lf 109961363914776) (lf 57728185999397) (lf 57728185999397)) (node (lf 128106595147913) (lf 140753864646772) (lf 128106595147913) (lf 128106595147913)) (node (lf 6912794663) (lf 140751447654460) (lf 6912794663) (lf 6912794663)) (lf 141304224751809))) (node (node (node (lf 11208302727) (lf 3391829) (lf 11208302727) (lf 11208302727)) (node (lf 62126769446953) (lf 105565599039546) (lf 62126769446953) (lf 62126769446953)) (node (lf 62128917192783) (lf 8707718963693170966540) (lf 62128917192783) (lf 62128917192783)) (lf 8523751535)) (node (node (lf 10268876933) (lf 131951596797976) (lf 10268876933) (lf 10268876933)) (node (lf 1116998273120780440) (lf 9150485886046581620800) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 5973385241) (lf 828752495416639524) (lf 5973385241) (lf 5973385241)) (lf 68727597867123)) (node (node (lf 12819095707) (lf 131954281152576) (lf 12819095707) (lf 12819095707)) (node (lf 1441187619047669808) (lf 950352991003951142) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1827023) (lf 8707664940288851722288) (lf 1827023) (lf 1827023)) (lf 17114816747)) (node (node (lf 128104984289445) (lf 9150593950447406153752) (lf 128104984289445) (lf 128104984289445)) (node (lf 13758980235) (lf 1153014972222357512) (lf 13758980235) (lf 13758980235)) (node (lf 66527500509225) (lf 1153035866970128452) (lf 66527500509225) (lf 66527500509225)) (lf 3547567))) (node (node (node (lf 110512261111941) (lf 3260771) (lf 110512261111941) (lf 110512261111941)) (node (lf 133053390676114) (lf 113263120072776) (lf 133053390676114) (lf 133053390676114)) (node (lf 132506252353737) (lf 7674611224670521081870) (lf 132506252353737) (lf 132506252353737)) (lf 1144046262788341966)) (node (node (lf 12282224791) (lf 1376296) (lf 12282224791) (lf 12282224791)) (node (lf 1126004372998078618) (lf 9372081006510169096264) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16711884953) (lf 1153049058962374692) (lf 16711884953) (lf 16711884953)) (lf 1117027414004498644)) (node (node (lf 11275640964) (lf 136353133035596) (lf 11275640964) (lf 11275640964)) (node (lf 117111747322053) (lf 140752455024682) (lf 117111747322053) (lf 117111747322053)) (node (lf 1594336947366314084) (lf 8560226095687728234544) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 9445872513900345131228)) (node (node (lf 15704998059) (lf 139648580960286) (lf 15704998059) (lf 15704998059)) (node (lf 100344827939109294114897932) (lf 6272559594774731063308) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 128108474212521) (lf 3359007)))) (node (node (node (node (lf 1138823) (lf 3506487) (lf 1138823) (lf 1138823)) (node (lf 4093943821) (lf 9371954882630858309662) (lf 4093943821) (lf 4093943821)) (node (lf 8707854109071898132620) (lf 6789167508031340363788) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 15772246187)) (node (node (lf 13624500363) (lf 3473785) (lf 13624500363) (lf 13624500363)) (node (lf 135802505322675) (lf 136354475212896) (lf 135802505322675) (lf 135802505322675)) (node (lf 8117540287063797563540) (lf 828743699323617300) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 132507192074449)) (node (node (lf 7969822186296669536392) (lf 1966192) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 69823216705591) (lf 9372081019704308629600) (lf 69823216705591) (lf 69823216705591)) (node (lf 2056403) (lf 8707655929791062081578) (lf 2056403) (lf 2056403)) (lf 13872496543863466164312)) (node (node (lf 22542605918217) (lf 138555109113976) (lf 22542605918217) (lf 22542605918217)) (node (lf 1646665) (lf 17181597756) (lf 1646665) (lf 1646665)) (node (lf 15638241477) (lf 1153035866164822072) (lf 15638241477) (lf 15638241477)) (lf 9408965512754617893054))) (node (node (node (lf 13221568645) (lf 3342661) (lf 13221568645) (lf 13221568645)) (node (lf 7449436175) (lf 9298086847040151207976) (lf 7449436175) (lf 7449436175)) (node (lf 131405532717199) (lf 8707664920497642422284) (lf 131405532717199) (lf 131405532717199)) (lf 139104396091597)) (node (node (lf 113260302033030) (lf 3539327) (lf 113260302033030) (lf 113260302033030)) (node (lf 66524816023577) (lf 9150449853951027707962) (lf 66524816023577) (lf 66524816023577)) (node (lf 1728711) (lf 8707628904894762926116) (lf 1728711) (lf 1728711)) (lf 9445818464107210014896)) (node (node (lf 1810581) (lf 112162668904506) (lf 1810581) (lf 1810581)) (node (lf 1144019871287689398) (lf 1004396186398179364) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 1843421) (lf 1098971775351881770) (lf 1843421) (lf 1843421)) (lf 2056315)) (node (node (lf 57727649128457) (lf 123155503644696) (lf 57727649128457) (lf 57727649128457)) (node (lf 128107668971721) (lf 1152998479547695112) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638257831) (lf 1071986461069115452) (lf 15638257831) (lf 15638257831)) (lf 141303956250849))) (node (node (node (lf 13355835527) (lf 3359067) (lf 13355835527) (lf 13355835527)) (node (lf 16107577512) (lf 123157785346106) (lf 16107577512) (lf 16107577512)) (node (lf 62128917192777) (lf 1153029266142167052) (lf 62128917192777) (lf 62128917192777)) (lf 110621361578709332567834702)) (node (node (lf 1237015) (lf 1294366) (lf 1237015) (lf 1237015)) (node (lf 34638710399027) (lf 9150539929242110165056) (lf 34638710399027) (lf 34638710399027)) (node (lf 8120901705) (lf 9002839860469435924516) (lf 8120901705) (lf 8120901705)) (lf 13724918087124272316500)) (node (node (lf 8191210140077751713934) (lf 112163608428616) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575601) (lf 950360687853895722) (lf 12953575601) (lf 12953575601)) (node (lf 12986944728738600517712) (lf 8707691961886615994416) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 9372081034555501134010)) (node (node (lf 101716705222793) (lf 8855193846986918133790) (lf 101716705222793) (lf 101716705222793)) (node (lf 1679437) (lf 8707655911099364409352) (lf 1679437) (lf 1679437)) (node (lf 108807751456828358694338600) (lf 8707908152260916215888) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3326217))) (node (node (node (lf 900812293645844612) (lf 3342697) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 31339772796967) (lf 138551887888456) (lf 31339772796967) (lf 31339772796967)) (node (lf 1080987069898670284) (lf 1153018271159943182) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 62129856946225)) (node (node (lf 31337759285257) (lf 112161460944936) (lf 31337759285257) (lf 31337759285257)) (node (lf 68723839311931) (lf 9298167931624653324364) (lf 68723839311931) (lf 68723839311931)) (node (lf 761883) (lf 7010528451209908797478) (lf 761883) (lf 761883)) (lf 8523817079)) (node (node (lf 15302172804) (lf 123159127523406) (lf 15302172804) (lf 15302172804)) (node (lf 117111478853765) (lf 950373882396278832) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925351) (lf 8707908134668730171440) (lf 1925351) (lf 1925351)) (lf 1139548161054703836)) (node (node (lf 3288686629) (lf 7084387480700872769566) (lf 3288686629) (lf 3288686629)) (node (lf 130305886871749) (lf 8781316788803793485836) (lf 130305886871749) (lf 130305886871749)) (lf 136904835670185) (lf 3490079)))) (node (node (node (node (lf 872488965) (lf 3350935) (lf 872488965) (lf 872488965)) (node (lf 3288686631) (lf 102265856147496) (lf 3288686631) (lf 3288686631)) (node (lf 61028331806735) (lf 8560054939110678544396) (lf 61028331806735) (lf 61028331806735)) (lf 68726792478797)) (node (node (lf 13758472331) (lf 3219847) (lf 13758472331) (lf 13758472331)) (node (lf 9076653869361651925158) (lf 139654083887216) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 974937) (lf 1153035863748902932) (lf 974937) (lf 974937)) (lf 132507191877809)) (node (node (lf 3959676955) (lf 102266795671606) (lf 3959676955) (lf 3959676955)) (node (lf 4228309023) (lf 1004392886252634124) (lf 4228309023) (lf 4228309023)) (node (lf 2056347) (lf 7010564482205951082538) (lf 2056347) (lf 2056347)) (lf 13872496542763149099064)) (node (node (lf 57727649128487) (lf 6862900447727854010392) (lf 57727649128487) (lf 57727649128487)) (node (lf 44535120437257) (lf 950373883738456132) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676901) (lf 140750239547452) (lf 15906676901) (lf 15906676901)) (lf 141304359002305))) (node (node (node (lf 11074183301) (lf 3391821) (lf 11074183301) (lf 11074183301)) (node (lf 1450033) (lf 105565330604086) (lf 1450033) (lf 1450033)) (node (lf 8781650092566125265038) (lf 1153022669072302092) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1080994218402152652)) (node (node (lf 12013707411) (lf 100065759117336) (lf 12013707411) (lf 12013707411)) (node (lf 136902151184567) (lf 8265060181606887161914) (lf 136902151184567) (lf 136902151184567)) (node (lf 2023647) (lf 792723698397610020) (lf 2023647) (lf 2023647)) (lf 7852679219)) (node (node (lf 1302559) (lf 136351925076026) (lf 1302559) (lf 1302559)) (node (lf 1144019321196298398) (lf 122606552842276) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 16980353229) (lf 1153029268155433002) (lf 16980353229) (lf 16980353229)) (lf 8523833459)) (node (node (lf 92919941079177) (lf 139648178307096) (lf 92919941079177) (lf 92919941079177)) (node (lf 7969930299079227113608) (lf 6789140484234552836104) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16577781927) (lf 140753863868476) (lf 16577781927) (lf 16577781927)) (lf 9482770506746634698944))) (node (node (node (lf 1122313) (lf 3408225) (lf 1122313) (lf 1122313)) (node (lf 1378133375436873746) (lf 139650460008506) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 123709085573325) (lf 1153051256375050252) (lf 123709085573325) (lf 123709085573325)) (lf 132507192058063)) (node (node (lf 2080563207) (lf 109961766567966) (lf 2080563207) (lf 2080563207)) (node (lf 105015911276715) (lf 7822347338732888768584) (lf 105015911276715) (lf 105015911276715)) (node (lf 14564368585) (lf 1044925280483246116) (lf 14564368585) (lf 14564368585)) (lf 139104664576213)) (node (node (lf 12953313433) (lf 131954818023496) (lf 12953313433) (lf 12953313433)) (node (lf 17248559289) (lf 950367284923760682) (lf 17248559289) (lf 17248559289)) (node (lf 1585320401457315920) (lf 936845484885508144) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 14020088513050675347516)) (node (node (lf 8560118009301034123428) (lf 109961766567966) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 44535388872717) (lf 1062924286098374664) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506789404841) (lf 1153051260938453072) (lf 132506789404841) (lf 132506789404841)) (lf 3178773))) (node (node (node (lf 1138699) (lf 3375473) (lf 1138699) (lf 1138699)) (node (lf 93696104730989123407855638) (lf 136353133035596) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 942163) (lf 1153022669206519822) (lf 942163) (lf 942163)) (lf 62129722695761)) (node (node (lf 10330573028832560971784) (lf 131952670539816) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 35738356244535) (lf 9371900865823608832078) (lf 35738356244535) (lf 35738356244535)) (node (lf 1007691) (lf 8560081975002093977638) (lf 1007691) (lf 1007691)) (lf 8523800631)) (node (node (lf 100616656707719) (lf 139651802185806) (lf 100616656707719) (lf 100616656707719)) (node (lf 954875284611965060) (lf 1098994319367241776) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 7315726437) (lf 1153051258790969392) (lf 7315726437) (lf 7315726437)) (lf 14093884496544365527102)) (node (node (lf 4093992997) (lf 7822284265248361283614) (lf 4093992997) (lf 4093992997)) (node (lf 130306155323589) (lf 6789140486433576091660) (lf 130306155323589) (lf 130306155323589)) (lf 9150666052578913616040) (lf 3309861)))) (node (node (node (node (lf 2483134469) (lf 3473729) (lf 2483134469) (lf 2483134469)) (node (lf 3288653839) (lf 123156577386536) (lf 3288653839) (lf 3288653839)) (node (lf 100949364644900102929432590) (lf 6789194529629104635916) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 68726792429645)) (node (node (lf 2080497671) (lf 3506557) (lf 2080497671) (lf 2080497671)) (node (lf 1515577) (lf 7084387493895012302902) (lf 1515577) (lf 1515577)) (node (lf 581655) (lf 6494001601647080685604) (lf 581655) (lf 581655)) (lf 141303419347153)) (node (node (lf 1532059) (lf 116560447045686) (lf 1532059) (lf 1532059)) (node (lf 106115691405495) (lf 116007872462860) (lf 106115691405495) (lf 106115691405495)) (node (lf 6510321741) (lf 8707691958588081111082) (lf 6510321741) (lf 6510321741)) (lf 141303956283609)) (node (node (lf 31339370061861) (lf 7822176175558769311768) (lf 31339370061861) (lf 31339370061861)) (node (lf 99135164195684672269221896) (lf 140753059340392) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 9003074085041038983332) (lf 1044949469739221052) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 141304358904033))) (node (node (node (lf 1006706695) (lf 3211601) (lf 1006706695) (lf 1006706695)) (node (lf 7583834161) (lf 123157516910646) (lf 7583834161) (lf 7583834161)) (node (lf 53331750412365) (lf 1044912086343712780) (lf 53331750412365) (lf 53331750412365)) (lf 1957999)) (node (node (lf 1243006692703223812) (lf 112160387203096) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 106115288604825) (lf 9150593969139103825978) (lf 106115288604825) (lf 106115288604825)) (node (lf 9076798002143725928598) (lf 8707655926492527198244) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 16577880243)) (node (node (lf 10551960982613777399822) (lf 112163071557696) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 11806208975238779568176) (lf 1062965521542905892) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 778319) (lf 1153049059365027882) (lf 778319) (lf 778319)) (lf 16980599027)) (node (node (lf 128105521160359) (lf 8265042148516679974936) (lf 128105521160359) (lf 128105521160359)) (node (lf 8560262142083443753096) (lf 6494001586253917896712) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 66527500755017) (lf 1153035866567475262) (lf 66527500755017) (lf 66527500755017)) (lf 3285391))) (node (node (node (lf 9740205152083657170950) (lf 3514795) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 102816619585683) (lf 123158187999296) (lf 102816619585683) (lf 102816619585683)) (node (lf 132506252353743) (lf 747675607495917582) (lf 132506252353743) (lf 132506252353743)) (lf 9372026984762366017742)) (node (node (lf 10268893319) (lf 131951999451166) (lf 10268893319) (lf 10268893319)) (node (lf 102816351084699) (lf 8855392028460266979400) (lf 102816351084699) (lf 102816351084699)) (node (lf 16711950553) (lf 8707718976887310499876) (lf 16711950553) (lf 16711950553)) (lf 139104664461525)) (node (node (lf 1843393) (lf 113263388508236) (lf 1843393) (lf 1843393)) (node (lf 46734412161093) (lf 1062965521945559082) (lf 46734412161093) (lf 46734412161093)) (node (lf 17248821457) (lf 1098975073886765104) (lf 17248821457) (lf 17248821457)) (lf 141304224768237)) (node (node (lf 1400875) (lf 123155906297886) (lf 1400875) (lf 1400875)) (node (lf 100344237589254090412032012) (lf 8560145008904202862600) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136905372803301) (lf 1153055660595642472) (lf 136905372803301) (lf 136905372803301)) (lf 3424537))) (node (node (node (lf 9597722763) (lf 3178869) (lf 9597722763) (lf 9597722763)) (node (lf 101717107957911) (lf 123159127523406) (lf 101717107957911) (lf 101717107957911)) (node (lf 1728659) (lf 1153035863346249742) (lf 1728659) (lf 1728659)) (lf 13577312605488510992464)) (node (node (lf 101715094462601) (lf 1490998) (lf 101715094462601) (lf 101715094462601)) (node (lf 4362592311) (lf 9371954912317672259668) (lf 4362592311) (lf 4362592311)) (node (lf 1810643) (lf 140748628918310) (lf 1810643) (lf 1810643)) (lf 16712130743)) (node (node (lf 100066833784966) (lf 139652204838996) (lf 100066833784966) (lf 100066833784966)) (node (lf 5302198343) (lf 116011227922492) (lf 5302198343) (lf 5302198343)) (node (lf 7852630117) (lf 855785088431390776) (lf 7852630117) (lf 7852630117)) (lf 141304358953151)) (node (node (lf 7315365931) (lf 9371810767442782191646) (lf 7315365931) (lf 7315365931)) (node (lf 130306155323533) (lf 8560027917512914272268) (lf 130306155323533) (lf 130306155323533)) (lf 16040960235) (lf 3326247))))) (node (node (node (node (node (lf 1106053) (lf 3309875) (lf 1106053) (lf 1106053)) (node (lf 4094042125) (lf 8855446048566051340318) (lf 4094042125) (lf 4094042125)) (node (lf 8707854109071898132676) (lf 7010510422517748121612) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16040943819)) (node (node (lf 11476787339) (lf 3408249) (lf 11476787339) (lf 11476787339)) (node (lf 135802102669479) (lf 136353669906516) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762974726248130400632852) (lf 1153014973027663892) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 141303419363565)) (node (node (lf 12416393353) (lf 1687630) (lf 12416393353) (lf 12416393353)) (node (lf 69823350956063) (lf 9372026976508780085344) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056415) (lf 7231916403891613597738) (lf 2056415) (lf 2056415)) (lf 16577781943)) (node (node (lf 1384489) (lf 136355548954736) (lf 1384489) (lf 1384489)) (node (lf 13893165191) (lf 129757338239036) (lf 13893165191) (lf 13893165191)) (node (lf 6778560549) (lf 140749836877880) (lf 6778560549) (lf 6778560549)) (lf 9445881521099733975230))) (node (node (node (lf 9463472261) (lf 3195205) (lf 9463472261) (lf 9463472261)) (node (lf 2886000655) (lf 9371783751342576058408) (lf 2886000655) (lf 2886000655)) (node (lf 114912858267791) (lf 8707655913298387664908) (lf 114912858267791) (lf 114912858267791)) (lf 139104127639757)) (node (node (lf 927828394254614662) (lf 3441023) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 66524279136281) (lf 8265060179407863906358) (lf 66524279136281) (lf 66524279136281)) (node (lf 1777863) (lf 7010528450110397169700) (lf 1777863) (lf 1777863)) (lf 132506789224625)) (node (node (lf 1269901) (lf 139650191573046) (lf 1269901) (lf 1269901)) (node (lf 140200551866527) (lf 950352989393338382) (lf 140200551866527) (lf 140200551866527)) (node (lf 15101305045) (lf 1044928579018129450) (lf 15101305045) (lf 15101305045)) (lf 9187586568371679461560)) (node (node (lf 57727112224777) (lf 112160387203096) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107132035269) (lf 6272523563778688778248) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040927463) (lf 1062977062656868412) (lf 16040927463) (lf 16040927463)) (lf 141304224686305))) (node (node (node (lf 13355786375) (lf 3359063) (lf 13355786375) (lf 13355786375)) (node (lf 132504104607913) (lf 109963645616186) (lf 132504104607913) (lf 132504104607913)) (node (lf 53331750395977) (lf 8781505939988143390732) (lf 53331750395977) (lf 53331750395977)) (lf 7584211023)) (node (node (lf 14295441557) (lf 136349643374616) (lf 14295441557) (lf 14295441557)) (node (lf 1116994424628641944) (lf 9371864829330008408128) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 6510288969) (lf 7010591500505180471332) (lf 6510288969) (lf 6510288969)) (lf 68727329415253)) (node (node (lf 12819095703) (lf 136352327729216) (lf 12819095703) (lf 12819095703)) (node (lf 1441187618913452080) (lf 950356289807319082) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 2089183) (lf 828759092486406192) (lf 2089183) (lf 2089183)) (lf 17114816699)) (node (node (lf 101716168319113) (lf 92369580261406) (lf 101716168319113) (lf 101716168319113)) (node (lf 15772278987) (lf 6789194527430081380360) (lf 15772278987) (lf 15772278987)) (node (lf 108807751488355205487820872) (lf 1153051260133146692) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3178761))) (node (node (node (lf 110512261243017) (lf 3309923) (lf 110512261243017) (lf 110512261243017)) (node (lf 1089973376620322962) (lf 123158724870216) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 8855446076609906966728) (lf 6789194530728616263694) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 1974385)) (node (node (lf 12282159239) (lf 102265856147496) (lf 12282159239) (lf 12282159239)) (node (lf 1126004372998013082) (lf 8265069198701746569292) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 761939) (lf 1153051257985663012) (lf 761939) (lf 761939)) (lf 1135041812513980628)) (node (node (lf 15302197413) (lf 138552156323916) (lf 15302197413) (lf 15302197413)) (node (lf 125907840344261) (lf 116010288382000) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892581) (lf 8707800048277673082928) (lf 1892581) (lf 1892581)) (lf 1153060609606975724)) (node (node (lf 15704875146) (lf 6863008537417445982238) (lf 15704875146) (lf 15704875146)) (node (lf 114912724082885) (lf 6493920523659648335884) (lf 114912724082885) (lf 114912724082885)) (lf 136905372803273) (lf 3408159)))) (node (node (node (node (lf 1204359) (lf 3178809) (lf 1204359) (lf 1204359)) (node (lf 7315365925) (lf 9298275992726942973982) (lf 7315365925) (lf 7315365925)) (node (lf 8707854107422429315212) (lf 765688906493804556) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 9224444023324234301610)) (node (node (lf 7453250302387237781643) (lf 3506553) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 105015642742935) (lf 138553498501216) (lf 105015642742935) (lf 105015642742935)) (node (lf 9003002018649834406036) (lf 936830091722719252) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 132507192074417)) (node (node (lf 1269787) (lf 2031736) (lf 1269787) (lf 1269787)) (node (lf 4228341791) (lf 950352988990685192) (lf 4228341791) (lf 4228341791)) (node (lf 1728667) (lf 8781442906086034505770) (lf 1728667) (lf 1728667)) (lf 13872496543863466164280)) (node (node (lf 57727112241189) (lf 139654620758136) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729796874311) (lf 17181696060) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638241445) (lf 9003074058645175894072) (lf 15638241445) (lf 15638241445)) (lf 141304359002361))) (node (node (node (lf 10000375941) (lf 3424585) (lf 10000375941) (lf 10000375941)) (node (lf 4228177935) (lf 9371873823335123632168) (lf 4228177935) (lf 4228177935)) (node (lf 8781650092566125297862) (lf 828739301277106188) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 139104127590605)) (node (node (lf 1204243) (lf 86871619387416) (lf 1204243) (lf 1204243)) (node (lf 66524279021593) (lf 9298023806540972556346) (lf 66524279021593) (lf 66524279021593)) (node (lf 2023635) (lf 8781415881189735350308) (lf 2023635) (lf 2023635)) (lf 9445818464107209818288)) (node (node (lf 1810573) (lf 113262180548666) (lf 1810573) (lf 1810573)) (node (lf 9371810785588751548574) (lf 950356289404665892) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 14832804045) (lf 140748897353770) (lf 14832804045) (lf 14832804045)) (lf 8523849851)) (node (node (lf 57728185999369) (lf 131951596797976) (lf 57728185999369) (lf 57728185999369)) (node (lf 128107132035209) (lf 6789041405042750504968) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577847527) (lf 1099008059235991612) (lf 16577847527) (lf 16577847527)) (lf 141303956250817))) (node (node (node (lf 11208417415) (lf 3391835) (lf 11208417415) (lf 11208417415)) (node (lf 16107700401) (lf 131953878499386) (lf 16107700401) (lf 16107700401)) (node (lf 12396644407632502292552) (lf 8707800028486463782924) (lf 12396644407632502292552) (lf 12396644407632502292552)) (lf 140203907735787)) (node (node (lf 2080579607) (lf 100066161770526) (lf 2080579607) (lf 2080579607)) (node (lf 34638710399019) (lf 7600977402648716738632) (lf 34638710399019) (lf 34638710399019)) (node (lf 5973286937) (lf 1153022670682914852) (lf 5973286937) (lf 5973286937)) (lf 13724936101522781798484)) (node (node (lf 1302681) (lf 113263120072776) (lf 1302681) (lf 1302681)) (node (lf 141300197744817) (lf 116009885728810) (lf 141300197744817) (lf 141300197744817)) (node (lf 12986944728738600517712) (lf 1153022671488221232) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 2072701)) (node (node (lf 128105521225897) (lf 9371702681051725103134) (lf 128105521225897) (lf 128105521225897)) (node (lf 44535388921925) (lf 828737102253850632) (lf 44535388921925) (lf 44535388921925)) (node (lf 108807751488355205487591464) (lf 8781695128555888640080) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3195149))) (node (node (node (lf 7379454317793297612932) (lf 3359083) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 34638441930791) (lf 139651399532616) (lf 34638441930791) (lf 34638441930791)) (node (lf 1080987069898670280) (lf 7231952417295469838350) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 62129856913489)) (node (node (lf 10330428896601853558792) (lf 113260972589096) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8389107771) (lf 9371954907919625748556) (lf 8389107771) (lf 8389107771)) (node (lf 680011) (lf 1153014974235623462) (lf 680011) (lf 680011)) (lf 8121147447)) (node (node (lf 1368103) (lf 131955220676686) (lf 1368103) (lf 1368103)) (node (lf 125908377247941) (lf 1004417077924724784) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990887) (lf 8781695110963702595632) (lf 1990887) (lf 1990887)) (lf 1153060609204256988)) (node (node (lf 4094042155) (lf 8264979101420431556638) (lf 4094042155) (lf 4094042155)) (node (lf 112713566560397) (lf 1153002877862707212) (lf 112713566560397) (lf 112713566560397)) (lf 9150666052579048063144) (lf 3522847)))) (node (node (node (node (lf 1409359877) (lf 3375425) (lf 1409359877) (lf 1409359877)) (node (lf 4228259883) (lf 105564391079976) (lf 4228259883) (lf 4228259883)) (node (lf 100949364644900102929465414) (lf 8707628891700623392780) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 68727060930637)) (node (node (lf 13758472325) (lf 3375485) (lf 13758472325) (lf 13758472325)) (node (lf 9076653869361651925142) (lf 138555109113976) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 729111) (lf 1153049057888632852) (lf 729111) (lf 729111)) (lf 141303419347177)) (node (node (lf 1302683) (lf 105565330604086) (lf 1302683) (lf 1302683)) (node (lf 8523341879) (lf 950352989259120652) (lf 8523341879) (lf 8523341879)) (node (lf 9224371956932425629850) (lf 828755793951522858) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 141303956300021)) (node (node (lf 31338833174537) (lf 7526983234382605828120) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729259970569) (lf 1062965523690389572) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547845) (lf 936856480001851452) (lf 16443547845) (lf 16443547845)) (lf 141304358969585))) (node (node (node (lf 13221666949) (lf 3359055) (lf 13221666949) (lf 13221666949)) (node (lf 532529) (lf 109963377180726) (lf 532529) (lf 532529)) (node (lf 8781650092016033906830) (lf 855760899175579660) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1135039063399416012)) (node (node (lf 12013723795) (lf 102264782405656) (lf 12013723795) (lf 12013723795)) (node (lf 101717107875993) (lf 9371873833230728282170) (lf 101717107875993) (lf 101717107875993)) (node (lf 2023623) (lf 7010555471708161441828) (lf 2023623) (lf 2023623)) (lf 16577896691)) (node (node (lf 34636696870927) (lf 138550948364346) (lf 34636696870927) (lf 34636696870927)) (node (lf 1581121) (lf 1004407181514620964) (lf 1581121) (lf 1581121)) (node (lf 1810637) (lf 8707800044979138199594) (lf 1810637) (lf 1810637)) (lf 8523833451)) (node (node (lf 128104447402149) (lf 9371783742546483036184) (lf 128104447402149) (lf 128104447402149)) (node (lf 8560226109437932765320) (lf 738665109706276872) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15503777959) (lf 7674728344649111994430) (lf 15503777959) (lf 15503777959)) (lf 9482770504547611443392))) (node (node (node (lf 40134926082057) (lf 3440993) (lf 40134926082057) (lf 40134926082057)) (node (lf 1378164162030911539) (lf 109964048269376) (lf 1378164162030911539) (lf 1378164162030911539)) (node (lf 132505178595533) (lf 1153055654421626892) (lf 132505178595533) (lf 132505178595533)) (lf 140203907735759)) (node (node (lf 3691241495) (lf 112160789856286) (lf 3691241495) (lf 3691241495)) (node (lf 138001528610995) (lf 8265069196502723313736) (lf 138001528610995) (lf 138001528610995)) (node (lf 16711885013) (lf 1062939679261163556) (lf 16711885013) (lf 16711885013)) (lf 139104933028069)) (node (node (lf 15101075615) (lf 136352864600136) (lf 15101075615) (lf 15101075615)) (node (lf 17248559281) (lf 950373881993625642) (lf 17248559281) (lf 17248559281)) (node (lf 15101305041) (lf 1044931877553012784) (lf 15101305041) (lf 15101305041)) (lf 14020088513050675216444)) (node (node (lf 8560118005452542083208) (lf 112160789856286) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 59928820162573) (lf 140746615652360) (lf 59928820162573) (lf 59928820162573)) (node (lf 136904835915977) (lf 1153055658985029712) (lf 136904835915977) (lf 136904835915977)) (lf 3293461))) (node (node (node (lf 1006739467) (lf 3457393) (lf 1006739467) (lf 1006739467)) (node (lf 93696104730989123407757334) (lf 138552156323916) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 679955) (lf 1062927584633257998) (lf 679955) (lf 679955)) (lf 62129722695729)) (node (node (lf 10268893333) (lf 136350717116456) (lf 10268893333) (lf 10268893333)) (node (lf 4362592315) (lf 8855446074954330406990) (lf 4362592315) (lf 4362592315)) (node (lf 614427) (lf 8560118003799113007142) (lf 614427) (lf 614427)) (lf 16712130803)) (node (node (lf 127005875314855) (lf 131955623329876) (lf 127005875314855) (lf 127005875314855)) (node (lf 1026932878649892996) (lf 140751649767472) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7852597349) (lf 1153052358302613552) (lf 7852597349) (lf 7852597349)) (lf 14093884494345342271550)) (node (node (lf 2885984269) (lf 8265006123018195828766) (lf 2885984269) (lf 2885984269)) (node (lf 114912724033677) (lf 738667308729532428) (lf 114912724033677) (lf 114912724033677)) (lf 7449976939) (lf 3326245)))) (node (node (node (node (lf 4630618117) (lf 3506497) (lf 4630618117) (lf 4630618117)) (node (lf 7449485351) (lf 131952670539816) (lf 7449485351) (lf 7449485351)) (node (lf 100949364644899552838074382) (lf 792710504258076684) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 8389501005)) (node (node (lf 5301854223) (lf 3539325) (lf 5301854223) (lf 5301854223)) (node (lf 35737953558569) (lf 9371783759039157452854) (lf 35737953558569) (lf 35737953558569)) (node (lf 974871) (lf 6789149506826970382372) (lf 974871) (lf 974871)) (lf 141303419347121)) (node (node (lf 10671579283) (lf 123157516910646) (lf 10671579283) (lf 10671579283)) (node (lf 140200686117051) (lf 122604942229516) (lf 140200686117051) (lf 140200686117051)) (node (lf 8389402717) (lf 1153022671085568042) (lf 8389402717) (lf 8389402717)) (lf 136904835801273)) (node (node (lf 26940786647049) (lf 100065759117336) (lf 26940786647049) (lf 26940786647049)) (node (lf 99135754527523827993837576) (lf 1099008065611399276) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7449944167) (lf 1062963868517138492) (lf 7449944167) (lf 7449944167)) (lf 141304358904001))) (node (node (node (lf 2617319431) (lf 3293521) (lf 2617319431) (lf 2617319431)) (node (lf 4362477609) (lf 136351656640566) (lf 4362477609) (lf 4362477609)) (node (lf 62127843434573) (lf 1062926485121630220) (lf 62127843434573) (lf 62127843434573)) (lf 7584211051)) (node (node (lf 1243039678052057092) (lf 113259898847256) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 136902151184553) (lf 9298167921729048674362) (lf 136902151184553) (lf 136902151184553)) (node (lf 6510288981) (lf 8781442902787499622436) (lf 6510288981) (lf 6510288981)) (lf 16846315699)) (node (node (lf 10551960982613777367054) (lf 113262583201856) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 11806208975238779568176) (lf 1062972118612672548) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1040479) (lf 9003074050948594499626) (lf 1040479) (lf 1040479)) (lf 16980599019)) (node (node (lf 128104447402121) (lf 8265060162915189489688) (lf 128104447402121) (lf 128104447402121)) (node (lf 5302231115) (lf 8560036922513145774088) (lf 5302231115) (lf 5302231115)) (node (lf 66528037642313) (lf 1153051259730493502) (lf 66528037642313) (lf 66528037642313)) (lf 3293443))) (node (node (node (lf 9740205152083657170948) (lf 3539297) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 133603213631667) (lf 136352327729216) (lf 133603213631667) (lf 133603213631667)) (node (lf 123709085556937) (lf 1153012773601722382) (lf 123709085556937) (lf 123709085556937)) (lf 1144046262788374758)) (node (node (lf 12282175639) (lf 136350046027806) (lf 12282175639) (lf 12282175639)) (node (lf 138001260109995) (lf 9150539933640156676168) (lf 138001260109995) (lf 138001260109995)) (node (lf 15101272217) (lf 8707800041680603316260) (lf 15101272217) (lf 15101272217)) (lf 9298276040563618513108)) (node (node (lf 123158188507288) (lf 116561923440716) (lf 123158188507288) (lf 123158188507288)) (node (lf 46734412128261) (lf 1071972721200316458) (lf 46734412128261) (lf 46734412128261)) (node (lf 9445746397716005191888) (lf 140749300006960) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 139105067245805)) (node (node (lf 483371) (lf 131951999451166) (lf 483371) (lf 483371)) (node (lf 100344827885064449117683724) (lf 1153029265873731592) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132506789388457) (lf 1153055660864077932) (lf 132506789388457) (lf 132506789388457)) (lf 3473689))) (node (node (node (lf 10403029131) (lf 3195253) (lf 10403029131) (lf 10403029131)) (node (lf 105015777091751) (lf 136353267253326) (lf 105015777091751) (lf 105015777091751)) (node (lf 1744981) (lf 8707601874500905631764) (lf 1744981) (lf 1744981)) (lf 13577312605488510795824)) (node (node (lf 10268876937) (lf 1523770) (lf 10268876937) (lf 10268876937)) (node (lf 35738356211743) (lf 9372026969911710318676) (lf 35738356211743) (lf 35738356211743)) (node (lf 1810635) (lf 1153051258119880742) (lf 1810635) (lf 1810635)) (lf 17114783987)) (node (node (lf 126456052383911) (lf 131956428636256) (lf 126456052383911) (lf 126456052383911)) (node (lf 13893181639) (lf 122608297689148) (lf 13893181639) (lf 13893181639)) (node (lf 7315693637) (lf 882806686598266936) (lf 7315693637) (lf 7315693637)) (lf 141304358887615)) (node (node (lf 7315218445) (lf 9371846796239801221150) (lf 7315218445) (lf 7315218445)) (node (lf 130306960629957) (lf 8707601870102859120652) (lf 130306960629957) (lf 130306960629957)) (lf 16846266603) (lf 3359023))))))
set_option maxRecDepth 524288 in
private def p26086 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11e47264f5989f23baa7abc6c30e213d562a1846509b6157a772c6710e25208e3f282ed1dc9208641188209df7216c1768efa907321e441c4f538e761e1a7a8c53b0dde1ce41868f4f8ee63bd42a84f4d9c7e0b9a7a5c4cd1e9316fc3894f038a7e0c6c781454d898e11342a64f4788f6145a7a2c5ad0be13d0e29484630abd123e298848e9e1f205c40f88a310ba1f9442d8f0f02753d0677480cf10be04ec3f7c8230fdd202e445880a9e7f215c79ec88b0fb93cee37d86f70ae53ce62968f269e6f14e479a4ec99d9204ea77dcefb0681226644d88990eb13cd63a087689e67205c40f88a310ba1f9442d813b09da1542762cec511413bfe29d81150a9e214c45180cf061e3bfa780cf010fc93cc621486609e5f1d143a185729e5b11ec3a186c08fdb1fb477d83429e57151c3a383270f193ca623c852f091d3c9e23c848e9e4b0d942454f2381ae3b6a790c51f0a76205c42988970686154c33c87589e3f16243194f1d817603c278dc47909153c6642e885a9e2f38040784f15819e3b6a039c383097901c6038800700e53c4e29587689da717747694f1185420d12741c5a70b123a0a787c4970aa13c3611e83449e0f1e5c37c85470da21b5c39d8f069e171ccc17687569e1314e43b54f078f0a3c1632786530ae53c0e32287749db314fc76c4f019146214a77fc7e502753b662a8885311461f944508ed8908b14fc42247db898a11cc3ed4efd90b63bee42e881e9df313842f387289def1cbc6f68eeb1deb214c779c8a311413bc63a08eef8a6a18b43b54eed8a7e1bd418087729dd714fc37a83190ee53ba626585509dcf1dcc4508ee59146205c1a04ec3860e1504422c51f1d86211444c8495113621542a84ee3818a03040094ee186fe0eea76fce170ead3b7644d88989db7150417c81150275229623984bf090e38646f648458a7e1cbc76187731132226c45247db890e03c4422889b0fb53b6609d849f0ee53b5e3a386f90a8e1e6c18f87869dab169c3c24e179c2e2262769c6f90a8e174c2b987450c9e1e12768c4790db6387c2b94ecf8da21b5c2b94ecd90ba1fb2765c85b10ba223a764c3411d8f1f94762c8a3102d3b0e39787569d831354299848c9d7f14bc1b2848c9d7b0ab426880f29c170f247054ebb810218ea3fcc0590ff2224c3e345b58b6e16d425e4eb98c12197a75bc7471d6b1c143c3472b8b6e1caa759c88f10ba1f82758c59709121ba2757c5890bdd3ab62c486349d57180c754c08103d13a9e04585169d4b138425e4ea38d4a092a750c5ff1d153a7e30181e49d3b1a6c2c485ad037617ba74dc5ad037639d274cc08908563a5e0528049097938c625384a91c61397e3498e5e9d2b1bf4749c4e10bda1c9a748c08703cd3a3e35d8262905721444154e8d8ad6098a745c3f1080a145a744c3ef0a2d0d261a482509d0f12041b14e8589aa12f2741c6850be11cae02881828e471c8c254872a9d0317f431947cf912a1f3a3ddc7bb000939fe2ca863290ff21fc44a88689cfb100c1bd480187fe0fb428b47e3912620023e2c7c50fc522062c786b28edf1b3c05f87c111011d9e3b385010edd39ee2ca816a9cf3169c2f84e778062059273ac04b030139ce2cc81669ce302d47244e6f91261fe2736c42d0a2d39ae2ff86010a2d05ee2b9801302f615cc00987071cd3039c14d44118b321aec0b6800b04c505a60d88e6902d2159c2b484109cd3001c00481810ada079a733c60303cd39960588254900b00240b647bd8f7a2012731c11d05c93986018816c901f2004449880e9cbf0d3c1254e5d8072166c1bb4e218072166c1bc47d7807238823e0c7c10fad396e333824a9cb3163c0b34e578c0618d272ac59502d9394e04081e68823060400681e68817104427f840a9ca3386c0994e4f89aa3936299848e9c971f44414c8831051392635d82649c8f00e42cd81689c8b1834721c08d03d139062cc86bb04ca002c0b64e3f810e18ee30481e68c6f18dc2b4863a815b228c3f240ab815600340564e3d8d761b9271dce3d1c76112421d896e9c7b38ec4aa843f129d38e608c811d04c9377671c8ddc9c7725744b18443129938e66ef86691bc138de04685169c6b0d14719c8891116206a718c5430ab615643c28511085d17d643c88308be717d42b385f29c5f1aa41284bb9832a06245dc4e2d8a8611541e084309c1b15147064e2b8c121982714c60b03cd389e70f865c9c4b0ba4711c74b0e9215ca1dec5a302e50ede1de84a7076d38862cd816c9c3f181c30285169c3b138c0864e1b8232046c0094e1990aa174644d88448b9f17442b085ce9c2f226c42a4e15879210da709c547097a1e0428b4499893e12643b94e118a8a0dfc1e084530861383e2a184591c1b0dfc21a4e0b86fe150c22c84309c131d1c3c4445f8a86117c294855e9c0f1d043b64e058782101a701c7470ccb1afc13241eb8c1207aa331c6650ada198a700c7e511461f626ffc705066137f62a081150e7204f46fdc7731bf31fb442e88aa9bef12f441ec7070ae50b8e0f181e7023a182c306851685c3209c44a883c823f0b8c28a82e081c3038408f814c9beb189c31785729be7134415387109be30bfc6f44def8cde19ac6d34ded8a7612fc28d85509bd726c452f82a1147d37a606b813a9bcf132c2a6407f80fe020c28b4de5806a05b26f1c0b504c5) (q (ReplayFast.packedGroup 6 0x3d646f4489589a62252808c573201f0f1c328842ea01b19442b9500b82420532804c02900d5401e04a8ff89fdf0c647f78eeaa00b1ce4801c6ed0ee53ed63618fb4a003387c21683ca9f3f0a9c7cf4fff86fe10c27fecf891f661da27fdc35d1fc53fe61e284089fef034415380f29feb1bb47a74ff386fa1062425c5c9109621a27f8c5910c65039e1e1851681c7039c0714fef91563fb6766813e9fd713743d6855e9fd313743d1855e9fcf02b442985509fcb1cbc3a94fe38a361b2c6f68e199c32120a7f0cef50aa13f7e3c284210a2d3f7624285d110aa153a7edc6ed1fb31cbc3b948878b2e0dda374c3c1085d1b8e374856b0dc51f6e26286cb0a46121c3ed85d1093e221a7ebc739061637ea7eac3bf08313f4e39d87888f7f1efc4264fcb8f263f2a7e8c793106d3f3e1c888469cd305d47344fc59f8a1c327cec8511f3a3f0c1ad86c309211eee3dd87d49f9b1b2c6f94fcb8e0a3f2639d87869f8f3b2c2aa4fc589360e6a7e1c5bf0e293e863a082e49f3b20bc42885bf0736126c3894f8b8cae3d4639d87848dbb1b743c24f33877e105a787c03706ed3c0e1f485169dff1cbc7814ed38f2e3be2768c6fd0e4d37f61bf83b297730a947c548a5805200b424648a3808e12f244dc36f1e352256293855e81c7038c00948318e9e20c2449c6d31da1222e23c8f9c911314ec79948738a763c3a437c1151f4121b62658efe90cf1e5c76948658a362292431c4c91ea121761898dfc8327064c5dc413d8a8204f22aac53b0aa9106629e8418890f11cc243448388e6120a2a9c53b0aa51dce29f8772828315040a041398a8204e209fc541027d1dd629f8774883f14f420f441d8a7a107220bc53d082d106e29e841a8f8721743e1484b912a212a413c895104d1fce44a87f28943222c250485191162222424c89b109120d644d88348bf7228c2fd44fb914613ea408c8a310211ffe45187fe902b20544364841902a2102416c815105920fe428883e8f9721443e5484f9126213a3ddc8930f75218644988728bf721bc2fd456590ca1592427c8610ac9213643385649097218c2b244fb909a13ea424c84f09f5128642484a08f87212c25040058f8600127e0c6ed1ef71ce408a8f7a8a9b14ec2a64fbf81ae04ee2a0813a8a9f14ec2a74f2589aa14bc79247778a7e1dda6f9c6ef1be537c62a08df0911b151c4464fa389ca3e8a760c4791d813a5615c8e949f7b166471e4fbb8b6638aa704c5471c1138562a28e148d8311ec36040b988fa02e22afc5430abd124623c8490891b11e424644318a8a10c2219c545086510be2a2842e886b151421a44378a8a10da3c6c5470f191e162a387848f13151c3c447878a8e1e1a3c5c5470f153de61918f789e9b1cec7a64f7186423dc2796c6ff1e59117e26d845e81c31524070414d8a9205327cdc00f01953e2e0688de7899614ec0798f3f1bcd3d867d98f8b06ed3d0e27087a10bce1c82774cf610e213b5601380689d67034413b488d8e063b5236ec6dd0daa3c12077c5c501dd21e63118f5e90b715141bf84bc90631dc439787b50eae179c36187268fc3204c3f347dd874a12f2245c5431e850e7e29d8ee910b6215c42e888b111e1f7444640ef88f2015c26882af01de127c24d80f30fbe1f8443c885d1062223c1cf871506b61b0c245488d89a20abc02b85c51f35154629d855081df11e426882af0b8a3acc389849d111a223c43c885d10621f841cf80ef06b602ec2464eb389a20abc02b85c501e63acc3894fb98a82033c09d4fb79d8a0d127dac0bb1e4d3ece39f873d0ae53ec628185150ed920be445882e9f5b18a47d64faf899e03ca7c7c52b1f1d3e6e7cd80f29f5b188c2b94f698a7e1ce47b448a18e262214441c8a30a7e22843b948039106200a7d5cecb0e253ea614e87249f4f1cac25e4fa58e7214fc18686f50ee53b6676c8497092a37ea7d1c6fd05761ca27d0c4c90e720c4c76c4f9f8dde1c4a75ac54906523ad2242c47309093e762458f2506d618d27b3c5411ecd3e6e24f87129f3317f47af448f89ae123a7cbc78f1f2b1be43924f8186ba0e6a75bc5470f1e3ada3f2c3070dda0aac2a080cf09a23e043f247bf800a21443df4f418a823d027c9c0cf01e13e4609183c50a2d37a62a083191bd120de2a38eb681eb228c41b40ef81ea125c0774f8f8f4e3d527c6c809102d123e23c848e9e4b11e47924ebf88f23afa43bc87910ed3e2e31687649f131bec2e987209e9b151c3c786f90f0d3cae3828f4d1e553e1e11d83050689123e36c848e9f0b1e847774f838a6a1daa7c0c8a3102e22143ec83450e2606b40794f7f88b63832764c5411d913df617c80cf06823b1c76d4f4d8e8e0c940908f4d1ef13dee1898dfb8a7e37ea14ac4d105293b9e29f8ee69ef31524072812102993dde1e085169eeb16fc1cd4f73812e04ca7a7c53b0a3e1cbc7a747e58fca228409d84f90ee50a560788eb30e210a4e14984bb052937ee6fd813a9ee31c147a9c5470f2a3d4a7b7c5010a060b927b6c4730d96121a7b5c2ed06813ade1928eb69ed31bb417d8ee69ecf04ec76383449ecb10a40554e4f88f2393a409c89b10253d8e239835d090520264518808910f221c3884f619de62212423c8a3108e12827afc6ff0e0615ca7aec7690ed617f4791c5910c69208e17f88231e453d6e77e83449c9b) (ReplayFast.packedGroup 6 0xacc47e4fb590a23cf47da4f49899211347e38f48a273186430d8a76a1eb43d442a5137948644d6376913386363d3a898c2bf121d44be26880f09f6b13446f98fb501e144b635d912b8b221b82894c6e10b2e1232893c46f1d7e11b286bc3c900253afe26a8ebea18713541dd50bda10e058a857c02f0066123236ec73b10f21b726e0cf5f0f15218e0188e54909b05744268a83056628f415f8a8d10c62a3c0a886e306960d544ee86cb062a37027a9c7330ead379e03e80a8909b0afc48790af12123d4c15986cb224e23f23e0c4cb0aa113be223851f099614ec6f380f1002e0e441cb884709de11dc1ed8615109a1f0405f50af90c624427ebc747063e1e7c3c34f53857e218c0ae82bd05660a744d889ad1356267c4d98afb0dde1b2c861871090c70af40ae82bf10c60acc4cf89ad21ae26840a88993215e26aa431c15d057e0af4159886321ae0544526834b1ea63f5a6f4c511080d274625584b90771218e15f82b310c628fc54390d702a2294485789e090c70afc159886314762744361815113b637cc44280ad21ae410c52549d182a2218c4ed8863056628ec15f80d121ae426c5258fc11511218e15f82b30a3642f4361886321ae054484d8a3313a221bc5214863a17a1b0c15f909b2252146c4318ded10a602b47798de921ae05444e95129a1ae054452a90af13c942f685e9127a18637ca4ecc9d7087a276285ec51b057e0acc86b815114662744437811514863d4c17990bd1f7144963d48eee9ea71e547a951238dea3d3a86bc53906960d5408e874121ad44862e58059223f1f2c435511d885211b288dc43d22330efc20d4af58c8e2bd288bca950b7e29ba88ac6170e661d62889c5710c693efe08a830b1e2f035c78b8fbea2231d143c6510f83c64412886c61f0eb1442e3658a82861b0c3418c89d2a20b4414886910b1a060834605510d83da080c1008c0ea21707d40fb8c1ea20b441465a8bf303f6328a882d10517e2081c652510983da08141008d28a20f07d40fc8d58a20b07c40f78bf6a207357461481fb1a213e6e0038f9aa20300d487fc59902d943f618d831113cd4266004801101953d4e29c909b0e763d4c3b586b721313f5e4ee81151fad2bee2648afaa1f7033c78b8fb8a1f3116c35850f789d6154257dc4c309a227022d5c5ab0b5212f2243c51b090d270e4e184cb15f543d641a83e09faf27745488a4d151a28f44d680cf0dda3f5a879c1f50402344a86ed0dd0a9d3ba63978ee90ee543c63888ecb0a9d43be26888511e7a1c4c24f80f0a1db1d1c87087870d7a378a875c6bb1bc543a61728e29023d439e00481e6a1cb13b42758dfaa1c70bfc06b88890681438608e909086db0db40648ec0a02f3e3c29584630c5a405c77750df856a1bf486050dd9106214a86dc6cb0e2137e618d86451bf23ee27aec73b06963d747a987690ed6189c2c88f5ea177097c37347ab8f5614ac26e90ba800b20b400250d98c0639fa86bcf370ed60b9471ec5911c7943567ac8852a1a7115c21950d19bc6098c099801100160262867c02d06f5433684d85390f2a1cec3b58591063e38247cc8f52a1970acc864c24706b1431e8568550a18b0bcc1ac50c39d9637b2860c7af1df142fe28d854ea17b3c046f64df99bf21dda7aec73b06963d743c450bb8e761be47a6878506963e5c394876b0dae1b442d39094a173169c79750b78976053285ac7290e8a1d0c859c5a70b1615ca80cc311203142c67978784a15f37b4856c30b022a214c0568fbea157145c17390a98c1a02340f350a799460d5c65850a5914e37a2851c11506261ce476c50a18dda1c4284fc56903cd019603280128bcb176c2f28572a13b426c39d87950a721dac2c88f531f321e2284dc7950e7614e43b450998b221b9284bc591212b17f42b95093909a20ac1b0508f8012423a848c74705c9423e29b80951ca142362f68728a1170c847978786a077045481d4ea1878614dc2048407024e3a82844c16b000e0602843c82d0fed42162f487228cb7196c32c85729077164c1bb441d8f0a1e1c31e82f310761072814c0d72051420e323867ea1031ccc27d483b90761fbc09e5045a08a04e283fc59706e541f63cc8f94a0f71fbc4485079911e41de78c8550a0eb1ae437050738e8e1e32838d039026541be05d810ca0db0dfc2174fc59bea3ecc3b24f298a5e3ca424686c306b63f12835c4f507c141a6428882f1f89419e44e8f190aa5419632b878490f318a443c50638a261032830c37d1e65417e27285e905821ca27eec51b097e111c1ae8fdca0bb0de42c9840ca0b7012c0c24e0588ae381282cc3250f19415e3cb86f90e514156780854ea0a71e3c39d90518df21e12827c25f0d8141362f18572a0971394160810ca093166c1bd504790722162822c49d0831410e18581151f7d41062fe8634a07f01140ea503d8b4e198281dc3131f7140e60198376a06f01f404c503588b63ffa819c3e109ea1d4a818c0e50e0a0ca414b502f82ee1c1c2dc502d89aa1b6c1b58f1aa0571c14194878ca03b04743a0901ca05304547eb5027808201aa812c32720471d1c3c34fdf823a1d1c7ef502190721faa039c04900e5407e7d98516a03b1dac3b485170b22180431a501b87fa026280cc6450ee9405e288840d080e00cc1bc501589f21dca809c07f01313d660568ef31bd3))) (q (q (ReplayFast.packedGroup 6 0x23a6a9c4af08f6099414c4c899aa635742408c88a22b0e0c029496d860e0bec4e947bd85f2445238ac041004e01b22b2c44b087e25b202fc7bd0ac9017602e800100bd1c3e38784950e29420608a9080a3ff0be417f8914a3fb031c726515f8e0a1bfc131511585ea0bec4f551078a4a445280bc7a7202d3fee2638ffa9fdf035c7f74fc3898e3f0a56ccacf15b12b462228ad0805300a48af50fd83da441a4e1cafb13850c3618690fc9fc712fc7f14f9f89a23e7a7fbc4d11fed3e962cb8fa4a3f71cbc7764eaf8b4e3aba8aec52922b9452e015914aa0fb021c0f150078a6e401a35fc4dd20f91af635e85710ade198435f878ca09b134c8264fe98a563fa28fcc73905f6400a772c7d91e7a1f14779881b11221ddc77283449db31cbc1838ed8a1af1fb409e4435886a10cc1c390d6a3ef1534226885910ee1a0a381c7030dfe3cbc78287889d0b11e474250018a2e022480051f585da44528b8c1e705cd45962548298857b135c15e4dcf823a0c7c8484dcd8a6645c25e5c4d30a4e3c6a336cdcd1aca19b46e74bbf838605aa5d8c51d22c9064e5d88bcb032632840cf8bbea3e70c4c8f8c77323df127c09d416182c24554107916885b30b6428b51ed8e821daa8f2c70523c947ae08e87410a2d45c626c9170a1eb147421e83bf21ea42fa5e5cbb1179632ec0c68cf4a3d3071458f448d89ae14cc24651e789ae12328f2c0df0979478e072829aa3c30ab489751c98f2e414285ad18b0c6217fc3c24dfd88b637f2826c52709193e96244837896d31b6479b4b518bb24132302c5a70c0a15ca3adc4dd0f321be483e878b216a1e1a3aac75509d61d6a5a4c6190cfd2cd677a8fa4966313ac27c8f40965b2cc459a8b5104022cb259ac1ef16692cc65b48b3103ea2d225b9c007001a026259fd1c9167e08041078b72967f2cc41048b3e9cfb00cc2c98e7ca3bf2d0c5c7820116f1477659d91db96b207d45c14b6596ca07d45c751618a8a150c8b050898b5a06c42c79088a38b078c0f28009238947665d18b8f041e2d0a8ebd1d305cd47560f382e8a3a7020473351d185e23b0a360c6c10ae5473e1a28ec50eed47364448344a3970bac7b44b3583da2cd28e4cb8716d2081459a51c78a3a428a73dc0311cf547162b4816aa38702040f14b1f8b1e00c40b54b1b8b5a05fa58ad1c116362c7c1008b14a3834704598820716694706101820d16d146fe2d6827f02fd46f608a8fb8a377151c2a187b30bd21ed20e5c58f039600ac0b551b98ada18d28dbc8e3236b0be449c51b3808a060a8d8c5b302fd46be0228180a35b01140be51ab808a46a62d68180a34f192c51551a5807a0162814c6f52051468e183830105f6279a8d0c4c70f75467e28d90a2a33b06e4022919b8b6606028ccc03f02e5465e33891958b3e172a053c07d014d42fe25f90be9e033c0409f50558a3a415273ac5b31ce909ce272872884e309cc24f82709c97007c1b08e4b0125464e028804b086146463018e909e6317f42d986891e61463e02c918d905a1f32574c64b0ee9106e323844508352b6656c8ad308822ba2567c44b159d2b4621f844315a12b3e222844d159d2b6621e844715b1462e2fe8630a313135c29886d91e35461e32a8385085d461629783c108ae18ac1b78406a03f14d480f43ab875616340168378a30716242c88720a303131c220854ea2ff131c2aa50198e7240628bec493093a153c780813aa0d313342df9068a2f722a445588391e32105c249854ea2f3131c22690dca2ef307c65a82111ab145d62f18726a2e7180c2ca8634a2e3031c246516f90ee21628a6c5930b2e1d9a5deca1f0b7e28625d8cbbd034206540d68bb0977b45340d3818f177930f661e916f1abd45368a68bb2a2df330c1068c2a995733041068c28987b30f466d8203188530f61008207180530966128d2719aa07b46ab4c25984a07bc1008caa984b32ec0fa8d0a97fb2ff466a8c3d0406355a5fed16f184a08045fe516f841a081c65d516d8cae11a4359516b8a6a18bc3b5406f805201ba8add15b1962306c1068d2ea2b7456c0fd81f51805456e8ad8cdaa2ab45ac8aa8c0f03f22fda8aac1ff22a945ae61f8cd703ee34a28b4d16903f608346565169982e07d45ff51678156014a8b2c4c9089643c28b1cdab1a7a07d46724eaf8d0a3aba0a1c143010a0292784c73b1e1145861fe846ca2bf03fc0344cb7996e457c66e820919a1457e10082051b2532de65b8d61041e35428aec4550abd456e621915983ee34ba8abc1df1a5d45561088ca4858f03cc16351539986300c1058ce6a2a3077c526514f8c1207928a6c19b19393eae26485c11f5615428a5c1c302c945262ca8de4a28f16540b3505b8b66416a8a2c4c90aa11b7636e876aa287106c274854ea2831e243c587031e5d44fe28e854e81471474225854e8143028c050801281e703cc0a888cca26300d42484fc7806a00e42464f5da1aa26d215ec5331e3503ce14e913102ba242c7ae8fc70a3e0af4079884ca27b0c54872c09f027d03ce26488b30aa2035c42988571e7a02b4264847f225e03cc18a80be9ebb24447ae815d121644c47e3891321ab035c37784c9063243943ddd0d50aa102fe00b8fb9027e044c088803d0f7602fa863d0c713413d764268355227a14c47ae513d86aa1cec426853122771dac36e87689f8f) (ReplayFast.packedGroup 6 0x41c629984911c9e2afc838406386d6018c0ed50eda20239745e5417d82fa05fc02785b4910f134c79c888720993a16094851687070e0c74250cb8ad6444a863c20119cd43166c08d4d0402332a1f2c7950ed50f7e1ef84e907c941ee6f9907b208542963ca8ae49dd7199c775459b8b363792845c4c31ed9420608e874705cd419630181e89fcb00d40654fcd895212ac14b4fbf8d721d327aec38300c60ee279fc5690ae21b82775c5c117793b062b485710dbd38060ea922903b52b6e0ae890a85170a3414584bc95831c143c54abf8b22164c24846318ad615c4318486f8a8242021cfc4c3099a2b6a14ac3bf087a192c8bd8776826f04dc486886f052a2afc09b886f052a02ec560839e961b10f489f4abf81762b041348abf1eb92b0606b921d054e3cfc8974295935a243409b886f1f7e035c37780bb09a20a9c14a8b0d1dd62b02586c269157d2b067608b0c957f1e7c18f90ec852b21bc15384d1121a04dc7df80bb052a3bac5604295854e035c377912f052a1f6436180ad2136410c55f4ac1854e035c56090431c0244ba7dfc9ad01760f347df8fcd023a0a9c268910b08f214cc91a8a911dd70c647754fcd8dde0a9c06b82949f7f02ec15384d11f7e2932437c90d026e21bc4854a4381020262520d1c7134121be459921d10a63bcc7e68a43247e2904866886e94873f3426480bb243a215c79e8f93055e0a7452184c91426091c91691369f9b132405d921d10ae3cf47c982af053a214c0568fcd1fca29045198a130f5246f412390c49fcb487442980ad24893f3690e88551dba14747e68fe4a07f3f045194fe5a46e28ca7e6d21d10a63bcc90f84c90176487442b8f3d1f260abc7e6879f0642432c4724fcda43a214c05691d6883f127420f4ec1852a1b0c9174e4d8b3205aa2dec0cf0b7936f618d830f158116962998e4f2449017e13a827704b6169402f4c7d8fd242925cccd2f1a2608046584ae58e761daa559c5330a2d1dbe8a58cda826f04dc48545bd9f822a4229dc6ed153d13be2a2837f1d0911de2998475a25239321c8c30f1b2904de4668137121a22cc63e84c9054e487442b8f3d1f263fdc00b88511be61b0c7cf85770dde035c42980ad0a3a1eec29d84ef0b7a0e44423847308ea11dc3b745bda08616f4559922f15c916f684d895889df487442b88511be63e7c2bb82a70dde035c42980ad20863cf442a88350a3a13243dd8fcd0d8a2e642998fb5095236f42de84ee9b7b291c7eb8a6e98fb487442b88511be61b0c72784c9243a215c4288df310a602b4821851d0f762e643618c7d153648bc52a4c7d8d86426c4884b9990a23f344844849863e38221cfc4c90a3a431a09bc8cd026e22ca1b5d03f03b504de48688fd243a214c056885506d6147409b8849248a0c74481839f11ca49044884849819e290c47f8fc1122504de69d851d0a760f34190879f0e0a1e1c3c5872d0cae11a40558b991b7a31f409b8849077e241a69dc4471205290e91c84c9226a244a437d21f14850dae1b588cc87a31e7c832436b8a3a1c2447e83d10a66393c760836b1a763f9443787090e9e1b8484584c90aa2214c77989b506363f6a7f2d21d10a602b4922921d10a602b436187090e9e1b8484591d71fca48728ebd24314a9422e380856f0f3e422a69dc11d063a04cc91387a90e8234ea1e8c8fd24760f448eb886f8a3a26cc4d08f7110de26d28ebc70911920c7408e87a90a7248bc3a0876b05ca18a412f86e487a3475c4d083d11355475e91c89b523ae26aa91dd21d10a602b447e923b247e4916922903b11fd49164898f71122149063d490caa47f48744298ef3243e48fa91dd21d10a602b4920923b0d96292c921c30f237948ee90e923b1fca244a91dd21d10aa3b7428e83210f3e1c143c3872d2475490691e921d1fca48fe91c8912a47b1b2c4844fe590aa3b7428e8fe4a477187c3a952398f3e20da90fc6ed0636487a91bc733246d40fe81f806aa2db45b435652358a8e1e7c18f87471c1213ec28b864f0cae0f2a8ebc51d0992154442a8edd246934ee8eb876a9a3b347469d523785de443291ac6cb1fcb187c7f24f57853a3d5a919c31f204548c632b873b0f0a21e43b5522f8f523cda916c79f063e0d62915c04500d93866223835d1c32153a8c5c5990dc14446219843706fe11c27f1d18b222218c227dc5470e8e38dc17343d18a4a13242a884731fc61b2c42a8edd10a6150429281150e6613ec1e88752a45301140c25227a0ea1b8412f82e4a44b39742485223888e25528fec4d923f948860ef82d291171354445521f96621dca90ec51d0f81468e79f87c09ef713e409e4a9f819e3dea4f9c2ff05f22a7a3ded1a30f7a27ca90dc2ed1ef9473e11e86ed0c8a0c148e74073879201cc05252198c8e446290bc00700120292909d02108313e367c682749e2f02b477992129d930c1c76484f91dcd3bae06880f11e2e1f6427c8ef31dd548561758f7ca0d713ac83540c38186032400948838dda0c1c1a28f67102e13e44415213860e484680184f91f71483e17d8fb723f148366d8855d1b3d362e6c8855d1b15482e0568ef3027a13e4801520989a20ab43894fc98f263f22903c5d50bbe3cba902ccbd21fa3432901ca610d96296a68ecd1d0e1634fa900cdcd09b2221c8fe4c29985212045f340d981b202e2047c11b0792)) (q (ReplayFast.packedGroup 6 0xdfc8078f470c560d9c7024f478ae6388c7a352d989da153a1b2c53706ca3afc0958408a2871fac056883910a6450a96bc09f03be3182712cf370ed64b5c314856f08f61aec71b8e24a5af1dac3b486290dc949269248408a5ab218c91e52d384ba02e241ec0df09b20dbc25e870110790a5628e829497631b0c5d8470d8e1a1da2968c73b0f223bba381c7030f0d4b3e2c9837aa59b268c1578a16a597059472380c90921416638290589f4b103c01b8fa4a5930bac963c24306854b164398342a58711342aa505d8e22223e442905d111d468e53c8fdd151143ee87d8f9309da468a52ac2eb14a94b0683b881ea0f31bb4450871309d641e2450c6ed11414afe01a8164a57b0aac156899aa573132495c52bb81ae0bfc09f52b9902e207c82ecef31e3241721afc35f0f7d4ade11d834493e70c1c4f952b589da41da88ac17522294ace01a8e4ca5630c0c78652af8b2618ca557c30f155d446621e809f223140ce2b6863295bb2b74226844115e12b7656e844515a93d0628f84c9026a04dc30b844b0a9e40cc42a4ac78a3e3d02555caab1f822b1a956c7e105a5436e26190daa0bb43dc8014f67a0ba102243fc23d131121f617f80d71ecd213e427887c8d9f1b3c43f85caa557148c3658f0aa5531324943885f1042491e4298809015a1bbc15182ff01ae491a953c36f09214a8e264928710be208442a8edd10a6204428f811505f20bb495151f78a3e186412191f6a54b02ec87752a38e660b4c1a181f30eb14a864108342a53f08fc12188f480ff01fc1e5529d809602923f6c7ed0275495e92b865708ba13fc280842f096e1e12830c43b20c14a6e1a19289847a231278bc4c9060e1bb40678f171662214c9448dfaa5331324943529786ca373294ac4ad0a2d4a4e2918f0aa5230ab47be528b847a24321c1c37d120d0db61b683830185203637780d704ea203478c8ecd25154a3e2768df0a51b4934442888f015a3c64945cdf1251313b42a852878a3e1542878c4c921e149e641b92790f712d261218b48a50b0c1c7a752838e5e3b9a940c2a3055a267a91fcb75247d3f5621e8fd4a4ff195c93b46818d0249f60ad890a89070d74241527b85da23fa241c4c30a42120a885cdcd240214cc063910a914b14cc26c9201114a043293cc7b30d2249de382832520e549d629984d9018e4804452927286e7164c1b9523d8a7248f2939c0df056e0432938cebb05cd0cfe11f833ea4df0cac3c3526d95061b2c547525d81be019c15b8e1ca47b047409952118c220f82886c52505e24432904c5251e151336266852106ba120c385839a8d032b6c34092108e1b1b0c38650e589b611642af50718b821c3a71ace350e213f6e3a384fb05ce3ce630683ca973f388c28b4b75860e3f6a340c8b3017f14b41e6925d017e1a049288f3924ba240405f86810e1241c41628b750a5a494411e82ad079a2e7c31b824f1a9941c61928b750a5a4944181823d079a18dc30d824f1ac13f4605690e496eb14b4928890c8d031a0492e80bf079a2dd43338f3896eb1a0492e80bf16ea240279cc7931e6e1d1c296876b0b22150c31a901d0bfa12bc3c24b759fa21c245ba4d8b8b7e3e7a3ecc6091c6e3aec0f38479213204ca340c9010e121f6434082c51b153af691e89109b17199c15683cd0c6e2e7c6c58c758892240a5cfc3cd22711a063ec925d017e1d1c48082ad0e0a0c943c6863d060608f41a2881d10ee1a0448147d9817e240438487d916eb0b1448682ad0a5a04d43ce925716ea027c63a4b8989a63ce25bac52d24ae241a419cb8916ea08245cf47d9817e497441b879d12190ed626d837f08b20ed205fc3cd24ba240441980bf12261d04156811d019e14b43768307225e3c5c83886c3110a1f6479b876d24123af48f0855d0b76015405d83b71cfa04ca1f1c4f507c53b9647886cb11f120ce936925d017e1d0448082ad023a033c268852d079a244c3768307110644bc78b8ee520e21b0c442883323c21db47a59209017618444a8867b0266120404883dea4db02fc480925d122644bc3618f370f4e2432935c30324d308dc1a240bf9202244405f8912a06720d476e9032a4cf0a9c51a52658c220f7a931c79d106d497692e88fea4c31bb4764525f8d8641ea92ed021120131d60558c74a4b71f3c3e4512f855a13443768307225d4966156921b11fd495e3ce865708ba4956718855ea4a71c143c252518f3a3d52927c1ed19b538de71b82e2a49b1bbc1518710a48b1404922524b8d961d5a44cc81909f22262924c5130265491e09f8277043a0d1236ec7410a721e4436e8f36a4232b6c078c13502bd02fe15680cf09a21bb4183872f0ee6484445588850fb23b343888ebd01e21b2c05f5219871216e2838c6ed0a72033c2689211110a1f6438880f10d8602ec838876ca42302b47799210a42b1e4441b46818b7e11243405021855a48520a0c43f013e050481092189c8707ac721811b0a2d491628a81328707038c1c15241855a486a91fc6cb151148ee03e80a5246f001c04c523580fa4892916c31b15212ac61ae8ab0a453037c14d522580820292824c0392091475e1ba83731cba00b42c681daa38f1a243c2517b86ba015c5ef513fa29a0dca89bc03502d544d62c88e56a25f1c4444280ad1de640547dc512980fa0292889c5690ad61d32885c0330265) (ReplayFast.packedGroup 6 0x8dc1a140d98a3e1d62030c913073a05d409b87090a9601843db80d91212146c1f7d0a311fd036629b811d0e823cdc3b5916b0c4e1b9423d86bb05d2093c0f38e3723a600245928e55238101861f2817500c20fbc42980d887df3bcc8fc88fe80c3139c1f280f102ea0e7403080d99bda2422030c5370c5a1d043b686c3060e1bb4264813510a6215442b8ef324161744428877701361c4431e82ab1f56239403080bb090e2422030c11d01b248f404a809700c2004a1cec17501e20f9427384c9073a471c1f7885310aa215c77985d110a22a6c91f851f152a20f488b91f714dd20f65448a9521161b5405d925d14491b56155907087df4a1c6f68b02873b0f940ba891309921bb41838f4f073a37b44bd439d860e13243768f4f10a63bcc9058777013618f47d58df882eb03c40ba8dcd06b647f436184c907de0e74961890c873b215c1ce890c8d9f0d9491e439d889a41a20bac0f107ca139c0ba891323fa1b546e6835b0b2e1b0c94b80c709b2037c26486ed060e0e742a8855509da13ac21c877311563b3409e809b07de110448383c1230e40347d543efa52e240a1cec3070dda13244298857015a3bcc9058851105e400c3bb809b0e2213e431e829d02763eac086849d00aa240c1ce8441120d05d61f284c9238e05d4943899082eb0f94078929723fa373427391c712b60dc423c853723c205d41f78ab70a8a0f0422b840d0c4a3efc28b811b0232004c1c3883c87df37341ad80c70d9d05d68f083e501e24a5c8e3895b0e12152c09b87b3024e0fbc0ba8ab7956e4a8c57c51e187ca03c406392971b9a139c8e3895b06b614dc08e8f9d15021b3e42b882f09b21324220837d0d9e0e742e2805524e623ea0bac54502e90fbe22083eea38f132437683071e9e24428c2d23d1e6e02ec36184869e533ca449d5167970207d45ab5133894611f48568012a1a736bc69681f31ab90dbe34e91c682eb47f46e6836f20ea0d92030c0df215a01840ba84a722cd42b603092729e5311344a2480d88f61b92389c5b31f7637d42b983c10eda165c20740d984ba0362386c11d24e103c609b854b01e11b3e417885109b23ca22d0c7090ee21bb43db870c89cf23f41f2838f871e0a8c26480d705fe2224786438f89924a3415182ff101a1ad406b8889068a4aa43778541248e15446f6855509da139c6f887e910a2202c250871304ee0e3c2bb85a1032a1b3a83dc0cf23c12e6e39983f78a3e4a1c70b875887df14dc23c8dcd23fa0dbc1fb83ef20ea2e6c28b504587824a5421b4eef9dde145a7e0c7411d161d84777c24f16ed217695488fc87cb04dc48043658a6e11e47448dcc826f152c09a815906ca199c09b8fc107ca05644d343e59f820f94376836502b241143d48eef0e8222dc96e885d20ab027c45f4fc186ca05647e0854b026a199c09b89049f830f9482283650f523bbc3a080cf1f8223fa822c3e50dda13248998910a01f026c7d5c3c121a53e7623c85450782115c8c3900e87cb0f946c54f778a8a3dda7a5c0f5015a13e427a90449c9f361c6c881fd1a3d31ee2a283c108ae461c702862b0c4a3d1a1f2c91318f60d943cf854b02b204d433381371c9e14e41f24e4f8f3e393c08e8747063e48cc42490e105ce1bfc32782630022079a727c91111fe04541878ac687cb1cec866909d07ca4b4496b834b0c4607948c24c7b86ca1e7c91c870506423dc43c5865711fe04d40558115061e2b1c63d8df9813e25ca1b2c90d06ca362e0ac88b29a9f244c86a88fc86cb0d9448986ed0992487c6fc92b511552ec626485bf2586113442b92a51f3921b630191d303ce426491e47d986ae076a3aac3fd07e210ba33ed18f06c10db6413886886cb0564459886d06ca05642a5813506da1d54972886d06da1324943885710a21f641b2886d06da033c264928710ae21444298809063e438412986cb0cfa14cc47e86ef054e3ed47a584d512051d5648684c9250e215c428831f21c2094c3aa87d99be623f23aac4c9250e215c428885310121b0c365867d1e4a240c6c588fc8cfb033c48e86ef054e0c5413a436d90da0d9418f81590a9604d43ec92e509920c7c94387d910b221dc1b6875512090db63a390590c7a1c1408e85470d861b2c484890508f214cc225861709f619f42df890306da393a3ecc74720b2151c29b811d0fb20b9a436c365219a24421b2c15911664b8c6a7836510da3eac49b892d122a426c37782a717613eae26490552136427436182f320f646f47d58918a0ab24944b390431f57112c82a486da5c6353c1b28f71126e259c28e844b10d9353e49989891ee2426c92f892086cb14dc6a78fab06ca1e5439d909d07ca0d3474f81df0472344a1b2c4c906ca42b44924fab9a9e13247b892e106c90abe1578faa86cb37b42aa92c312f610e4222895912e60f041b24d4f926e1e547b8909d122a0d2c1a682a70472353a972c13712c53d063a9861712091d5619087050c2e112c264928710b221dc42a8edd0a3e152c7a087530eaa1cb43c6863d040e19fa971c8ff09924a1c970c853015a490a96fc3c108a641b296ec5390c5a0f0422b8e05230e3bbc8a68fb2a5b715148c38f469f4b3afc4ad44618a22103423085150a223e9409952d78e763bbc918895ca30b04d420980ab125a246445e82a725ad403e8c28b9e86cf115c1e091870a8a)))) (q (q (q (ReplayFast.packedGroup 6 0x445442d812b01823b8c6a9808f1c2a05bc0ee863d04650f8e382873b0f221e1431e8657120a14742a8885301ea4464483413b89de04ea1f0c0f107ca0314066873b00c2132408e838f0e0a037c90a832520b20b9c31e81dd120a14742a8885310be1ffc410890d06064a2c9588233053a05bc14d438f871e23f21efc11d0e76151c29c87910dba38921eec06710b904de2a5815e81ab499c4d140cd922603541ef806107ca035409b86ed09920c1c2d080cd07ba1c4436191fd13a10f761ee83df8a3a0fba1eed0d507c2292406390a302eb146c53840cd87ca0c1c2d086ed01aa031429c80610992033438886c3026e47f44af851d0aa2214c77990030e5a2ada09bcf171482269a066c3e5060e168437680d500c2132409b80cd0276257c28e8d3b0aa2428c86e885510ae291c52584f90ba220bc0ba413b818e139a066d0d5019a037c81f41379e2e290454e40d587ca031429c8061026e1c242a587411512035409d87b71e6e1dac308859107ba2a542648dcd018e0d6c91e809112d214742a88855106a0f7c225898a87bb1324384854b0f6e3cdc361928d0e8214e43b585910c221bb418385a10e222a542648dcd018e0d6c91e83e1012214742a8885310aa3bcc41a83e3200504ee48980d5151203143a083e50a72132437683072572168409d9079068a1c442dd86c30eda08d46a783dd056e019c0ed914924b90f7611f88e48277132403080c507ca035454483dd120a14742a88853015a0c1c779900309f204ec06688550ba21d0429c829d0556239403385eb1c3a02ec0958909230a121c24286c306b61db434e83b687bb0c1c2d090d50dda13248fe8dcd018e1b0c1ad923d01221c441f0851d0aa2214c42a8ef3241620d48018777013613d431e8f7f07ba10f448345a18992223a1f0c2ab1472497450d40d5818a1d041f2853900c204dc384854b07c21edc79b876b0d86184406a8a8514f10f861f28a8900c213241f08a790a3a154442f882114f50f862648f170dda0c1c52d851d0aa2214c779920b0eee026c31e8f7f0dda26a206ac4c90dda0c1c82e83070dda3c5c264854b153a26bc28e844b0aa24374429885510ae13e427a87350e6e02b4779920b106a214409d83db07c21ddc2d080d501a615e400f80770c821efa53dca7b24d52a7615689a6951303141f2806101e2047488587410a721324482851d0aa2215441a8a9d15122ade264851d0aa2217c410885710a2215441a88531de61bb418390030e220d141a086c30eda184469d820720d52a76264851d0aa2215c41788550ba220d44298ef31a762a24183900309f245f448484cd12052a5686586e4951314743a08539151229bc8d1844706ba386405d86c3247a1db40489264950b29ec264851d0aa2217c410926a94f70ab44da49a9852a26a252dcf17134d294e25184a51c6d27464b4895f92be146c851892c933f00c4521485d89c6274408640c59222217405d84c90a3e4a1c42a85d11eda267c52992a3018a031c525499f8a3e132442e80bb250e21542e88f6d10ae3cf44298ef3024a04b403081370e12152c52992a916ea41ec53d899f135626d423c8a5a94f7217452992a90a3e132405d928710aa17447b688531de603d403081370e12152c0638a3b150a1d1c41b90590f7218f432b8a71223229ea542cb751511296e2a38747106e0c9482c85170f72195c7ed4a53826e217428f84c901764a1c42a85d11eda152c09a815f018e296a4c8c303027d256e1878a9c914b1d1c08e854705ce38dc75d84af20e5217603081370a9604d40af891112021324943885f10420c0c42e8713120a239492e890324ea3fec484471385564ada273d1fd1eae22921b4c2a305fe0d120bad17d0999031626489a1055a0c0c87d406180c2151c29b81370992152c09a815f13221cec3898a9502ea04ac06380c5024a0da46f6855508722a141e08517081a3d9c23d862f0cb64b7a1b4c0bb0596132442a85d11212121c361876d22923a7c127910482eb13240ba8555087237b454a87130596264427381350a9604dc0af80df00c21c1429b8ab70266143c289840d08123a7c127836914a625dc961895b12a1294e8fe837121fe44121b4c2cb0a6e10e40998513081a3a7c313840901be1c142a58a5315ba49741b4816522092a1653d84451509294e289850f0e76151c26c837114a612f470d87850712198255bc4c902ea15546f68a950e2601844c8873b09ce04d42a5813702be037c382854707ca049c1b2824f12ee4b0c11e844512a225ac17584e316ce216a0bac3e50e260be41758174952b0184968899082eb217c41081748e2701844c884e7026a152c09b815f01be14dc54a8ab70256040409288ff0e0a1cec192905905ca0b9c12f829b0c121c4a55bc4e700c2264447f897b24792a5690a88fe94a714dc8fe91270ec210324c8c3e513224a8c48849918a9604dc03084e709921c244c89287126e20dc3dc854b023a25ec54a49918a9604dc27380610e1226443dc883711fd264642f882109ce152c09b806107ca294c09581250e12264454ac7050a8e14dc41b83250e8e49e483982e70d0e38dc285840c94a7217c410806107ca139c5298a950a6e04ca54ac11d11fd294e4bd8991860608dc1a182f114a525ee38283250e8e1c34839495b89c6216a41ec2eb02e90e760fd8d1282eb) (ReplayFast.packedGroup 6 0x5640b8890f0df21d1c2a3811d0a6e04e41e08f77099a1214181854d0efe08f4777454d82b2093c1218b6a890b147c08e8537090a035c47e44cd82e2243209cc51f0272147c49082ff099904e609c85531bda1534222896b252e253a09cc85311fa035c09c8906899b25bc49080d7013e04fc05688531bda46044bb929712a912163a3854720e60bcc23fcf77095a4114374809b08723c042a941718a6e04741b287470a8e03040b8838f0df21e5c828905f106e1e1c32982f308fe23f406b890911ca12fc14f823b239911fe44991fc871f018448743678cae023a0b8c3650e8e03040ac813506ce1be43cb905120be20dc329865702fe02ac48b893f11d2027c0b88c5e86cf03040ac8061128d0d96060806102b20d94489836708fe2444272854b0f6a0e3c37e82bb0e4a1b0c8e884e50a961ed41c786fd05761c947d1858b090a25142668940890b037c08e853708f224fc2a28f770b56388a1c7c485060e0e3c2ee8ef711f91776397851f123a25dc4b586f51fde45e404d8e1112a1121624289171dee2502242c51f252e3ca42a988531eb228d223fca9714be0e3c5438ded10a62a4c779886c87c34a8442f438fa3fa1b0c8e843719eb2296a1b3c54b0f6a04d4209890f09ca1efc1b380df0dfa0aec7d187250b1629841b890bb0532198c43f838f1aee190c4c4438f837609421b8c4130f6a031c89380ab0cc6093c43f8c6d1aee10546b5436792922624447892486cb244448980c106ce037c1b28159023a14dc03083e1071e139437e82bb1f460dc482f8ef90e4a174c2ee86c321760a640c08485008a2a8449f810d250e25f405d8864871f0184060815906ca0d9c1f0872f023a14dc23f838f10a602b4779870d060e1dd424c863d027e403c53f470d82b2297a1f0c0df121e139437e82bb1f460dc482f87250ba6177436190bb053206044e8804520de21921b3c91306ca03040ac811d0a6e01843df870d09ca0f841b383070e5e26a46f68772935325f425f82f115291c363df811d0a6e11fc1c788531eb228fa1c7cded250e2bcc263838e88ff047429b847f23fa1b0c8e88a1a86cb0d94488449f827a04fc27c849886cb03040ac854b0f660d94386849f05761bf4272811d0a6e25d41e0845704664b6c2ee862b0e4e165c702449f8f7603040ac870d06e20c1c39789a9097e37b49428853093e02b4779813f0eea026c31e8fab120d26a6183872f12fa1dce9438497092a131c3b988ab1d9a25ac09f83c1150125f6183872f10a602b477984990eea25ac09f863d201d1eee060875782b224021b8c11d0a6e11fc8fe80c70d863e7452c851f14c647444d4855310a6215476e82f10eae027c7a543658182056408e853706ca1cb428883e10e1a0dc4489851f12fa3bdc3dd8fef098e2a0604d896b206a25424bec307123a12fc6f6928510a6127c0568ef3027e1dd404d863d1f5625f21b8c94b06cf147c54089171dee0d9c1b8470d8f7e244a1f0d1fd0d8624048e8891286cb03040ac813506ca0ccc38683e112ea25f64b58ef712350f863df897d07c237b2386c11d0a6e0f0422b808f0d0e1c342064a8195022b221f0c3e110a52a8e18d831515492a8626384bf15a92a0677b8aa086e32a8c8d08ac286cb03040ac81350666047406091fd0d8605645408a63060637341b880c70a6e04cc1b2840308362e4c59b820f16fd298e3df8a629503047429b8f9d14b329648e88a80959b17a43944acb90a62ade0568ef30eea1ddc27c91ee952b3b0c36183071e9e22243758fa906812a262cc86e691130c1c40b881f11123bcc78c90f709312a161058bf694f71bec3944a5b90a6154a524c0b51fc9291e2eb8728948344048a4876c94731644373441ba1fe4a9c0b6413981ea02b404f813909ee106a3acc72f0eb1286e5668f9d159527464be87bf86361efa4d7c7412249110622089791d7e255a4d4c4411f4a25f24c8c47d08f6098a4b4c2f1258d257e2a3840d0812164c7a3488f8dea0c1c32184450eee22ac78c8ecd251e154a436ceff1531217614f8344899b13346f64831813e29fa3ffc797106d1f0604f89908f7f1cbc57487131156125c39bcf19250d1c4e3898ae88e6b132c15090e28e2722ac04f8fec8dbb1d047c24419a08e1062320c445013e191c8a1813e81830304030854b026a057c76b890e8ba33c6476687c109da3ee22ddc4cb019e0c6437a87bb166213b46fd40c181821d0409a854b02be047429b8061121e1e945b48f350ed621b417382e9063a0d34747841123be11f4745910489eb1bd46fd44e79df2138441840c1818222cc4888913121a132c94384cd90a63bcc77f448780ae2ee2060c1350a96057c08e853700c2030445989111226243c06784cb0f5e0ad4943848510a6241c18d8fd0890b15141e08457230e08cc7a385dd0c561c8c1f2c597080d030645989111226030447e43e19de602b41f083e381ae44f21f0c925124e1cbc18d8ae8871f0d9c7ce8ade84671d2c328808e8277177439140f1819e04fa066c4cb250d030628f84cb0f75023e2a283c108ae4a54374406181e20f9406280cd00c213241f0838f0e0a037c1f189050a3a1544429885510ae217c05687ff0ba22144417882111fe045417c8edb027a127424f809b2516027c3898345121a241c472829d089604ec48484cd1206138c92e837f00ce)) (q (ReplayFast.packedGroup 6 0x130c36586ed1dd13dae3cc8f5f8df2408a161c7210e4a2d4416148838a62145a3f0c5ab0be10a5618282948c0f033c15688828797181c1e547c38fc21f0a563c115158d3d662b385a70dce1c82513cd03069e34ba4e7c4e1077527264e4830f0622273a4e4c9c90636289a43ac53910e921b62bc886c9eaf04843a3832705cd158e2b18172874b12cc25384b9095a16ac0e883a50be11dde37687769e9701843404f299b6634bc793c22919f93c5e4c88516907b0bdc41e4f0d9c8a180c75381e89e031e74179902313cd3bfe3bd85169def045486b4ef588f60992777d29f11d209044a24ea59d4a278a775c0890151279e8ff82fd05ee279a771c3971c953b662a391e481bb037445145c38b8629aa766c1ff19453b0e2b390329d833b047f84ebd9d7a243a75bd20314bd3a9636589da81b7037c06d832a9c73387c21083ca9c4b1aa41274e0588ba093a6fdc11d05b638da6d4c837123a453c3c245ef8be217bc37e8ea49b3b36a46f78d9d0cd2367a6d4cda11b5219d46d64ca5994a442487e8d02994b32d466b81f3194935de6c38cdb031633f26b5c68f10cd354e6da870b1b55203e0e28e588d1b1a3443342b1829202aa12cc2b1101e09626a7c0170aee0e5c240836306da173263dc10b01f612f2636c2b50dfa0a5a635c4cb1e9d1cde39b889c909f21e43458f508f871ccc17792208d9b13247fa46c9a5820d0a309c49520ed17ee42786cc84ef0aa47be405f819e1344156854105fe1bbc1b4887d1c6a205c40f84f309ee13e408886c90d8a02b440487c300be04fc13b863f0c26089c2fd40e781ce15ca62fc05103012bce17e833d1d8e2bca433c8670e8647225fbd0430e660bb40568f20977b3c1c79b4bb989923f848fc4889902e22244398ef31727125480a4b7f85f64ae496445a98ed21c8c39285a91f652dae37682ad1dcd2da66d88cdb01ef07e469740b381ee02cc0654b4996d61dfc5bb43e588c618b43d3852b0ed61d9c80b851107c92cde315857292a3162439148f18df21e2a26acabf09223c9c20184d52071230646088f100ae2542592c58d06f11cae1e9839506c10a16335841508a1060e25582850e56060c02784bc8be7003400480688b0b45548b4821303fa2fc21d6c71f075a17ca12cc6b504b1058e2c2802102c52c0e2bd816294d309b45344af98316058a0a6c51502992bce04f80d7027d2b7e32b8f5f21612b7626d855e95ab045c0a6413d813e0c0c09e917d242502f605880bc95972f5c1cb8d9a95930e041dc471989c2137423846e18b161c643704ac3878e10da552c00f002202a2550c7470f6129a673787e32332158c12c405d8af20e5c02e918d06c117167758bbd0b8a29a254acd3b12092a1639d87911d692a0601e8a63802a016252dc5750b460e6433a85ca820f0734083806892eb161c3f9816292d725d44b54a59a00242da51ac60b03d1286e50d8ef523f1286e264855493e71b2c89749d189a20ab4388413b8df61bdc2b98ecf027526a632b873b2391262e26e852d0abd25f630185ff05cd0e1e2178433070e02924bdc4e50e4925e637391e70dc125de6598cc9032a327a4bac97512ee08041018c3e92ef25d4613820d22ed25d61078211040a307a4b5c96b12ea2fcc109917692eb0824542496b997a2ffc1038cd692bf1cec29587930ed1250619b92811bd5248637a8276923b182c0f2487b8a7247b243ad2450ed5105e43a887b01ea3c642a9855509d2124c20b489b88f211ec373489385fa3c32163c2c70589223e3a38784911b00542ba83d910db0e5c1b041eb85aa07aa17ac2f51ed5216637c879720bd1efe3a090aa8f7b01140dc81808f77045417c813c893f0c1c24f47738bc2175c797449f9de602b424f470d827e04f424b92d88dd3147c2a946cf8db6135c44d465993e61ef2329c701209d0e7e264839e8c870a9c7da46419c7243422eec5451fbd153629c901c89eb147c76c44998a4a47d223fd2af0811110635d86e68273045477980ad0e7247ca060c0c1027211042a384f525a21d040ac838f0df23adc7a6878f0a9a245c1798f3722d61e144a2894101ae1b4432d84bf0c8224fa220c13900c203040ac844102e21d047c2811d0a6e177432189090a3637b442989131de602b42a28307156e18f4822847f01363dec24c4643929625144a08ded063619622eec13900c203040ac844102e21d047c286430bba194c4ba896b060637b432cc6451595194e06081390e8201840ac84411f0a05c432185dd026a02ac331824f0486027c3238c6a8bbb262c4b78977060e17746f6464382e21d047c2894b128a250449f86431bda214c18d8ab688831d0408e85370a9611044b885451eee08cc27a847b0f6e3cdc8b586e48883263c4a3830708821776429864b156d11066f68979018e4a5c220917f12ad15362a392d1023a1d040ac85370df21e3c79b876b0da237d444682730582040494f8fc1247913d63a0811d018e1b3a119c3c10e8218b422b823318f61db42cb92da899b035c27a4365810e4a720b8c0c7091d04e6488836500c2030448786f90a6e04743a3851f0f7604e406f832520b20aec31e829b0b6613340b883c10cb225ec4af84390aa6216443b8b4882e30d943a3813920b201840608171121e1be419280df05760a6c08e8fbb05cd1216222890682731eec1b280610182) (ReplayFast.packedGroup 6 0x10ba42dc149069a0ccc06f827905620cc40398fa32122097c14684771ef60b5c08e9217021a3874251885b1fbe04cc7bb809890b7056c09785370a72374223bc15b242e01049129235021203fc8478e51247a11dc27e86e310b63eac5399035211634ec6eb8dc509023252848c149069a0cc4199827905621ddc848811d01be15141748087253a0a6425782e2a12305241a68331066609e484887770d6e056c06f80731f46485c1588511218604ac06380ff1dc2448e7b38dd18dc63eac6c68dcb97c229ca6c6c6e31d7a372a5f0c35b076e449c1ea8d8d17c2375c8918dd0a2630e5c5355127986a314462b8bad22470e5c3858a6aa187485c0868fdf244942463bb80df0292485c25481031bc30a6456fcfdf25391dde08e80df0292140409682e9010e378494e9165021909e60a4834d066609e40af82b704911ade08e874110f61a3e8c882e884f30d34127834d029214b42af84a70946262c03982790561177e1a28ec50ee909e6198811d066609e414e8545046a0bcc6fd85df0d5618f448789131f6e1dda2efc68b085e1444174407382920d3471886a50d1e0ac434d86a715be1adc03985dea11727747a58a8ca0f30cac92983308bbf177c124503595062a1c03089da8d6f0f041c3807d0a6e1032039d2170a8a11e444a815f240247f427190350d6e01ca56fc87b066237fc64f45df8bd217542ef86e315be0cac198920724a52b7e3078387078e2b7a307c0870112388c3078adf95be15cc1bd8332a0bf003c00880a4a08b384c1e480a49c630d341274e13809201347188e1294e7275c53b8a73018a29d280ac8d700c225927fec9a713261a044d84e138a8a12f43be8e130846157a7efc00d00fa39426ffcdff065530a637e86f906650b6616d82d8984730a46114f8b8242424279cc65b20a53cce22e852d1fd50d8e1cb83629c871a6c31b4889860e22220c1c4bb0305213e3c8884e80bb006c02e42338a6a08ca6f0c08720f136a63d08ffc88cb1eb42324cf58e0a36a2395c57f0e55161628e858499431be484546e18bfa40520dec1bd237d1ade35b86e0993f1e447c541c78056071a64ec08d1e711b3e29786ce89cf43042734a0b8c12390a230c50108c128163c8923080c7001c031441b8a5e106a27dc12309f527ee26392c292ef4af496647c3861e1f0a329c1150a3e0bb4962437b8e92194a0d5c0ed00b5067629b853306f506460198e7d0806430c41d4189833a06244bb8191033232ea0cec1ab208a06740d28cf48357327c64e81ab194106260c4818f20bd27d62b48fde92df10f44b74713940a282c3658a088bf327ec4fa86cb13f114f62fc877489870c6c3894483898611cc29e837d090537266f08dc90902326a77ec4cb11263bf40514495887a147424a849b0a9e411c7995119835606945d951178df21e5c4474f1185fa3c4288ac52f23cd34ae37c87972049343e2408c90995f34ac6878201195d34266928d09040232a256ac0e515a943f66978d5f03e636c27dac2f71f6942368269101179505361948eb501ca053270cc4e1057e42322c2c4bf1c3105860b08584a1f7130425050f789ba1eb424550e38f2e421286ec537080d43461ae875107b5433e1809122a177143428384bca17314a42af50b78a56157a858c6fd0e0a1eda855ce6b1e3d008e2bb83970045422e26e87990e4111062cc8440a0f3052491241c7838e393283bc07d246e379a838d287092a3f627fec4d71ff941be35e8262a0d714d47bb48938542224a7b0c7a11ec122a6454883920c141a63d3848aa0bf062c6a5505d8a2e0fac8094ac18dfa0ae45604fcf8dfa17a415c87289f8f0ab48e74f9f817641ea68dc0d10dde3e7c7e78ff6959b1e7492b47018e02097c14b4ac189ba1eb456649cfa00241ca232c4dd1eaa11942f38ef90a4e1c8c25b89ce908f0ca45604483908e210c2414cf79f8e43fa639ccf718e6089c68d49cf8766273c2cb90cea02312dc37b9010a0b31bf425e504f881a01f41c341bf837e46aa2e9c6fb0ba61ca25dec6fb0dee1acc84b86b0883b050421f849d083921b600d886c87bf2ef41ef504599ee0684678503f830a07627d7c6f911e242e43c348678df2219c1394cf380ae3eba634ccf318d2089c6814f898a8e46c40be850d20a13d8629c84d723121b642478f890e4216347a180c91ec13ff68c486d90a6245347fe503588b641b2819d1471ce61d9a80ece732595405e298873b227540562c486850c65052e2fe868b0c6902160a58085201f0e1c0554e278a2e1cec713500d8b1a40e2744c0ed002e016a743c0331d12404a534ce6f10d61f348cc85cd054e016a011c0231d0d02c60588a68a00700fc2d1819b02e53fee2c78e6081fb00ac0b24069808603f40344f4583763d127fac82d0f9a016a7f6c05b0f921f34413881506c2186c2e547f590561fd45814ead8d363ab24bac97510d12efe0158bbe9fcb00b441d4fe1802a0f544364fdf8ae21b9a7edc5cd223e016a7e8c1c1228d3f060e087229f7f0f544a64de58b2a37942d24e338ae218e2062c74f01890bd626186cb05ea38cc926464381a2190a7dac2eb24412ade1838ab69f5748041ba4fa989c21bf415c908c9f4b0ab49074039807244c27cec11505da1fb27cbc6f91f2e1cec829878f0da21ca43b585fd16a13dee06384d902193db615182f49dd3))) (q (q (ReplayFast.packedGroup 6 0x25dc1a28a1714ae03bc4d1438786f6417c90b85451e36167406583870a160f241e3842b014a01246fb4387a42e3f7c1c342db828609e416b815b0202156c2ae81070292485c1a682b11cba093c34987a705b614443a4838723163f7c78d909885b709e408082b1069a041c0a1855b049e1a4c2ae811d1ba210bc64a90a905d10b5e080834d0f5a093a15bc5670ad2197a13cc143023a0c94083810100e6052490b834d02be480406f82790f6a1ecc354869f0d2630a427282bb0e4e0adc09582d705b61d24373859902c10b5e15881491ba2022464a8298856f037c0838149218509e60a4810104f21e841cf42798562050c08e81070e8237440a4834d02be037c90b8fab24020c9408080730a8a094485884710f6e0adc2728727218612f43b0812b12c209e45ca8b2107ae2e5a13cc95306ba24220a1c149069a0ac41988dff0286327c12741438286260c0a4834d046a0bcc04d8279028704040a4834d06621e74718408980964a740a180891ba210ba13cc8db128624c41768ef6820f0d34127810702920d34296815f0a6614e409784ff020201cc15886a90d3e1a4c217838720da129c25b808704f21e5c15d872706621ddc220816084f30f7429985390a6e09e480a89091d7a161213cc53707c1041e0a4834d0a5a057c29985390a6e1464281850109fe0404039905f242e0ac404d833306561df43bf8107085e0e1c83684a7010e0dd417482d70d3e445c1ee827907c3255c4a68f4b11a909e6263855110a602b4484827906ba111c6cb8dc303fa34ca1eec52d0a6e0e7e845896085af09443dc82c11d1e1c9a13cc8d712324aec49e4107825a14e429b852d09fa151421386a91c5e31ec23887b907ba3a4c2cb819c8203052482f834d04f23d94080833306561d1c44786ff020e050c052808717c1041e0a4834d02020ccc13c8f650656223c37584af097612a43a383e10562108c21c80730a8a08d41798041020e057c08e828f0a2e146429b8539025a043414e82d708b60e7c384845709b201842a78f5b0bf1136638489611e961c4a22bc39f21e238d44b08f4b13ed0b5e14e811d0e12417c31886e3052237748788a8a820f05241a68101066609e47b2832b111e12bc1588557023a384a080c2b104f204041a68e04820305241a682791eca041c83c83e10e120ac42118545023a0a3c0808f370d6e38f443d428f88f22aca080c14907c20404148828e820305241a6815f04f23d9408392530562109c2a28283056e04041a48c7b09fa183a147c3e10e121b8c0a4834d04f23d940839079023a057c15884230a8a2e9428b812f0eee0b541474107869a09240a4905f020e07040d88457095212ac14c82d70cc9115e0a482790562109c286834d08ae0cc476c8a7288af041c0e081c3029209e4158850d0a020f842118545069a0b643a0824f08ba057c06f870902be3dec861812b0dc60a3c148d26d00c23a92147cc571b6a07ec6a14107856209e42138073020e115c4c781d7051e0a4485d4457820e01cc0a482790a02485c1a6855902be0adc0818adf03ad041e13c8149242e0d34158804108ae04240a482b1069a485c13c804108ae03fc06f81070a02430a22bc15f08b201aa1f0c2b104f2109c0a48f65087201cc1a682f30136115c3c08785111e3d441958e050a1a08d40af8fa31db213641f0894713021a3c42980ad0f7624d21f0c9f113f2282450782ed07c21a3a3c0c457056209e42118149087215141a6809b095e30a46ff87050f02047428b85570a7214cc46f894713021a3c42980ad2576248a347c6e9217e2c02260c4c11ec5115e0a4834d056209e4539845702920d3419980731f4605244f0445782920d34198811d06660ac413c8423084e151422b84790a66145c3478a739c0a057a4c7c281050642ea347c53301be031c26c90bb0506430a22bc149069a0ccc13c80730136115c2ab815f1f46251c4848981131e37b424f885288af05241a68333056209e40398e3108ba115c22d815f1f46183c05d8965150e2a347ee8a6a8c1f05241a68333056209e422e815f01be01cc7d183310d4221ec90b845b08ae0dd421184271eca1514124902f056e1a3c8569273014a070c371859d0c1d1a3e08e84a309520a3428b4279869a09e44804289962241b213cc073069a0ac40a48279051229cc0af868f20da138c588cee107924892539c52d24a91a3e1a6824f029209e4539834d1bfe417c8af8073051204743c0868f0d5529ce0ad8149069a01cc13c82891b1a417c90b82b11ea21e1444785010a22380c19580db085e0e1c1c2807d1e5e3714355862b0b26164412482b7248a03fc539908b1a762c426e2c15b04a20adc14c81b91ef6448a6c6cc291316223c0af8fa30655019e27180671dc118c68c8863117c3098c1744b9d8a6e3d9a588cdcb1b89216e03e812b024e04bc899851688ef2534225895285130d3415882790cae093a13cc149069a0ac4198833304f20a240af88950a5a157c25584a90946047482f92170a8a032c1468f77202604ca146d21705ae3782145c3951f7d0a260a4834d0666037c0398fa301d609e419892170562151408e90910512097c16b828d08ee3dec42d812b025a040c7708dd10516142c5888f671f552c46124818703ae3ef479b8d8d173a2c445f0805c9ba31514256842b0a2d32562a2828b0a16) (ReplayFast.packedGroup 6 0x11ec84b414383923962001c47908fa00ac00141078962128c095810c8003050c58b8107168e2d3c0008b2b10c608245ae4143820e2d1c1038b4e820f000459581431ce6041c58780011656050c8808b29002e061c0d881c1038a2d145a68b5b007e168c0c58b55072e06ac3e38e6f02e609a413684111695062e00087d71655050e0838001165612bc2518b610286062c0e081c5169a2d6c393870b0b362d6c58784ad09462d541dc91308317000495f8b2a82872ca40008b2b02862d340e08e4716aa120423c89088287041c5878b29002e000459584790962128c14e80ed021a050c0c381b1038a2d145ad803f0b4615dc3858d4f16aa38841c68fda8287041c58780ed00022cac23c8e4716aa12044ce8197035e2d148448b5a820f00048a58b2a820700b496741018af6063c2d185ca811f169c08040018002041c1278b63020e1a7c0474001820e00041a98b4c80032d3c0008102820311ec2c49094800304040c58b4f0a1612b4000833916a62d8c0248e25086100060008b4502862d7c8ce8b0f0b660a7423d84ad095e128c04785fd0ae616242c8859316b62d843938b5507721c2c1cb8ac4811f023c5a7418b83162d8a119c68b0bfa19820c5c001168a050c5af85b3169e1a4c33085fd011d050e28584ad0c7a050c09a8b630202062c1198e2f085e02aa119c18b02022d8c1198ea316b508ce256850b0c7a10dc593818b02022d8c717825116ae199c20a8232831704045b1863d00022d1414e850b095a061c0dc81bb16b6167c12a86670cde19a45ab8b5d031610dc133418b8a1a12bc25180490aba1e343db87b50ec21c9a0a1cb630c7a050c1ab82568287050c13c8b6303162c3c0d18283145e19243238a3104aa1a945ad428383162c3c0d1827916c618f40008b450a1a12bc3c6834f05062d6c3528b1b2056272c32389cc8507062c58781a304f2167c72d82548317050c13c8b630c7a00045a2850d235e46b42d68b5b034a062c81589c683172d3c5178647031628c213ccb6300022d140dd8b5b030e06e42cf82550cce19bc3348b5716ba099e25684a30aba11b423783f50771050e31e810116c6050c12bc50b095a389421742558af62d3c23c82548287050c5ad859f034a15ec5a78001168a11e43258645046606e412acb0f00322c0c3fb88150b92172c385838d07320e5c5b08b5716aa41fc1fa808e846706945a78a2b03171a7c047414380022d142d681bb0d4a46bc58781a30c8a469a077c1b92355000600080ef0092041e0818b4e81df2d3c077810384022d1a077cb2700020d34077400381fe032a000c4790002161c2c08b5516ba39f458b820d169d000600087fb0fe62be4010801d165204ac58b400196a609bc0c5847900061f8c3f88001077a05cc5ad856115f2009400c8b5507562c3a000c18b08f2000401f8af916062c3c2c38b5b07562d52001cb4f16a609bc257829d096205bc14d818b0a1e143423d847d05ce099c5a582cd04aa095c001856282030d5c5b140ef849e08c45af869316c5036e0478b3d03fa2caa047c20f03ea2d72044c36105c21142042c1ef187d01ce0398085181607f460f4085842607fc6814073984e34340fd8d5880cf019c101820b03e232b2033c06717fe07b460b406783e608145f8404985620124080807302920d34033815f08b2156c0a1828880cf0ac4024810100e605241a68e2509c6019c72f82888093041c080814900e60ac42a2834d011e02242a5815f009230a427280ef01b60214286877b21760cc41998385009a0b6415d8e23014a1c9c2c8859900fa0582042c101011e02242a5810302920d34158810702be012461484e501de02140a1c693049d040e354847081b712c406f80db0666047477f40ef8a8a142c74c40498292485c047834d0112152c0af9201020e0404158804906621edc3d986a90d3e1a4c3a080850eda0f243618099023a152c09980bb10ca40d2024c149242e023c1a680890a96057c0838101056215143be877f0ef638c435480850a16144c1e4842b014a012425e8103013204ca042c42f010a3742047c10702020524158834d011e03bc0a1824f0ef61dfc1e086a9010a0d9a0a1c3310f6e1ecc08e823281df0ac41e0810702020d340a48455049e1a7c349904e811f0d3404790f7049d023e0a4834d0202023c0778330811f05241a6815f09ca30a4083810100e6050c15d80df064a1c9c0478741051a1ed4095869f08c1023e08e8149069a057c15883c10202485c2a2828f011e3d9472f885b1739023e1a6811d0562041c047824e828705241a68101066603be3cb824e8113041c08082b10a8a0d340a4808906660cac3be877f0ef604746e880ef02be050c546879709ca11c4217850b07923a5a0a1c149069a041c04483330656047407789611e962772077c2b102021dec6e8877f02921574217850b208902261a6824f05b6050c13c82d70202041c0a4921705621a7c3d380890dc611e4443812b0a8a03ba0ebc2a9144103be6fd8160811309e408087a70d261a7c16d814305ae056c2ad855d064a041c0398149242e0ac42a2838706ea11e4443812b01120b640b0408988f2052490b902700e60ac42a2834d046a0bcc28883c90856022407184bd0dd60a0c0eb83c707ba3f6454b8a23136603bc53643dd944a2a6453780ef13690f1e4568821121e)) (q (ReplayFast.packedGroup 6 0x2c14292813914612ffe5768db0977b361c66d8d77034646745eb4aed977a2c1430d8aec938b1a044e24ba586622e925f8c56b0ae218ca3a6c60b0e992f9e8838139112d2f8629d89dc977b186430f8aea972f15ac71944cd899a0d2c5cb44cd9b0e0d446be4319863213325d2c7771b292e66474805712752e5e1aa8d94972b1ebc7e74b6b8f5e0d625b1cd47040633120bbc70702ed2d8611e88dc851b36cc1468c7896bf077c55a4b5d8e16355a1e2c00907892d6e11d88f2884b10943304b57865636525aac6ef054638d21e2c3c51ecd2d4e4fb8406969f234495588e0969b0bcc7e591fe95d32ba43f5465385f2194a1efc79107bd12e656f8946832f142c0cb44b18a8e12e21b1c57906c5060e258818294b7066c52d447f87b211fa232d0f708c91cae00d872a96970034847497589a2346a02fd24100bd1efe08e87be804300844ba4b478df64042433c79710cd065e27f8e38817f03ac05f40b1832e02c24c9c2ad13252ba641c8ae8968b1f5c8464b3782421d1c7bc900124ed2ba61df8ae8966b1e4480b47e185f21fb2140c2810fc12c46588849e95d310ec7f949eb85fa27aa4e5c3011395038655280e09153195c8e440e79c46039a325c43d166a446a24ac64b11522ba214ac64b092a0a52243c447090d2cd6823855294db185c5364b2b9cd618ca4f8c2fb060e27c23bac2d304361dd2594c303164f08dc36445b5888e3e0214dc5b505350a7e14f8a3c964b0aa47c34b218bce13846fe4b1785724212588c225156d06fe37e80df037d0a662da8298961f14d47e24ac3958611aa57fc8fd205223322dac4bd0b6a317a57dcb351bd92be62c48f4495eb08f436449eb860a27aa578c79d091510763c382f3083904f61df843d0279261e46f89870f3a2b340558971013e31e242ec2fd0476217256fc23d130d115e3828747064a115a562c7050652478a559c0851abd2a2e76f92868ecb460c29586d70ec929ce2b78a72950f3cbc828429f853e2872539c5710cc129be1cc8942883b027c20e4a6d889619fa52cc6ed060a4a0a52bc0cf1d9128c644b8758945f28bc325864515e128be57a8afe94571be4512d1832169285e42690c8941f44442364a0d8a22144c1724a0989fe14443b447038b4e1ca2323c6b3080e191c2064387870e1c0a4fcc9f91abe0d346ca49f986a227e22bec2fb05da15f20dfc4e505761c9c08681bf053527fe15d86fd12f50abe37682ae93f30d5c6a849f78c4a2cda4f3cecb2499273e2c785990e4d273661e8845a3a620122fdc4eb258112e61938747024212e425b84ad139e402a2b1c7470ac514662f485188ac704842a48327204a158c704457d8e5e2dac28f84cb108a4a1c7a7885310aa1bc43798ef31dba1dd43ac857d0bee17ea4e5ceed05423eda4e1cc9d05b126d68e1896a9347013425685171ba23baa4cecbd719b6069c6d5498f83fe34ba4bbc97718ce089c6784977842a086462d41d792ee26c40eb8a5e9107220c4c78201040631024c7ccab1ab9220e66c8cc1040e300242dcd09110607d442d48839106334a4adce5521fe1d9a4a1c03f0b464482443cbe7175203b460e42e98e820ba21cec0851abe0e746154085810a34bc1038c1a910734240f78cb890b734940f68d54900b2e64402924f1abd201687981ef19851fde65287f7100a07bc1048cac900b32f40fe8ca28fef3294884820f24091fc60e48b1e8fc71f8c3f88c1d041230c23f8c213040e35323f1cd47185e082c6c047cf81023aac3ddca350ed51ee63a0891c8a43439c0b544c18a4213023dbce9f123a1daa3d9c5a121411dde3bb8dbd062228323c0d1030f0231040f88d2c8f03081c0f78c18810b07c40f78c4280e701cc3c087b303e202123d9c7811a52081c60b47818412082c0f98c0e8eff0874675477d88f2220a09dc4e50ba63b3c09d897a8ef700ac72a47779b7a27ba2cdc5bb1449019e033859a8a6314c4248476d83ca078c2b488048e9333dc78d472183da080c60d46c18d82330a2cdc59b0e420844766472197e607e460547138352332a360cd1303ee30aa35bcd75042230aa354cc03198607c4658468f822a4ab482146658b323982324c1b71cb1191e0198b248c6308d48a9820504063152309c11d05cd183e2da91ae8bf31be43c345f18be2068c0d48cba8be3352c0cf8cc88b93147c24c844b20cd167639d878f0ed5166e0338cbd1a1a07dc61345978686205c40f85779de63c64838412383ce42a40f281230a2d0c264f3857706120c544f6457792b627a22b1c4af14b1156608a82f910e60d022abc5391c0d14663d79085048e2ef439444e3857e2d4439144d997963c3c5c444c5864e3e2a23fc57f003e0d82054c0870151116e182830313fd115e3c686930f0d10c63e487cf012510ae2b391b883d707ac36044278a5e3dda1f0c4d709790f762c781c50be10f1e0db8e748757270c57d84bf098a27121c3c7430e8a3c146e04289a5660a220bbc17705350b8626b82e086eb03cc361908485c30b8436d872086cf2a9470143399c2e1d4a170c58d0b163c6a16dc00b00d90b5e17b82fd14650b3617b89d285630bdc4f8428f89a611d2146d05b19f90a26723859912f10a0e23f863684f30bdc6ca426788fa3bd212bc73905f60d047738613103d09561058b84835711ec30185950ae5062e23d90b282e7) (ReplayFast.packedGroup 6 0x366a188cd95023a0c4469782e70e8e116c0fc830a862336545c68b8f05c613ec040845b18860844185ccdb1cba0652184c52d171a2e3c0248dfb18f234bc15f8db10d160b161168db2857f07e466d81b10437089c67e4197921605741988d5f0272242c0a9815b0a5a065c87280ab18f206a49448b61043620dc7d482bf15bd086e0a9852d21ca02ac63c81a9023a2e345c7830b0e8e145c64e821b1a5d065e1988d5f0272242c162830917ce054c0ad852d023a2e345c7839109ba262c37e82b90e4a1ca42c585d9032e31e42118b9e832f162c08e8b8d171e2e7c08e8b8f0792065c1128db286134a2c6af42c597ce0cc46af81391216054c0ad852d023a2e345c782c506421d1c28b831106120e4646984b9137202fc49e42c597ce04e4485815302b614b408e8b8d171e0c2c3a3851706220b14184c52d06110d7675b8db4866b05744804331921605741274195838607140ca43218666365455189e9062e27f2188c7470f12408c21084a90abd0c2e19b83331b2a0c0c4f54309931630a42ee42c5866e0b144a08d8685a726b41508a3c859b464463c42b18902230209cc139051b054c4854195959636aa0a0cad115ae11245734139828204e40ca4277855223920cac195061209dc146876505610afe0678681055a498453c42b18a5a3d540ad82b115822c12158c15b13310a36296815b1eaa0c441988d950562117414642b19fd60ac44ca88ae84ef0c240ca852d1eaa056c3338acd015631e40d4828d057e2b0482a809f125e09dc47742bf937e24b44c3428d915e0a34560807117ae235402b88ca851b02ac63c88af11ae236446f88d111aa0ab417b8d871b2a0d0413f881719fa03d411890608353234c04f893e832b0e7c5d2815f10b229741848fa316b635ac6af4139832a0504146852502ba1c2433387771b2a0cd486f82b51b0e05644fc834d0352061c58b8b950bd21b0c26b8dab23ae366c4b08499022a15e415f81390e72210c166903b153e1f9c3f786f10de6204c456884b0a7a0b4a166c9bd0982270215fcafd06ba2b8a146c15d032a1ddc4ee8993022a05644fc8985051a46f458587e70fde1ce440988ad0ee906560ae8141059a05640ca830b08d20c842f482bf048e14648b684d706e624246cd895306ba2582190c07117ae230c4a9805711e50c2e37c89a90cae0f4447887430e8a0bcc1a5834d13f213340d485e909c6415c8b684d7147106a60388bd7035223ca0cac6f91df2437c2f384e11c320d4c6d58f891abe33f40ca8a1c859b0574166830b0a7221bc3db868116be34ba185c539084a4292166c15911b626144c98321059a2c24554873306161a3c10d89f886430c841c842cd8d02227a0a0c2cd079e2b6c4c188dd119a050420e87659732281a20ec4dd0a56107446289331efa0a741548f97143d10764af86d1083a033c47f928b0fc1107637c84dd0e761d9482988bd116e196c08a841d117d050652288cd02820cc41c84141919a137439d86f912be1d9436888b9019e25147a682f3127a24a479c8115028224fa46ec3cf15b623744c489991376243a3f0c1150fc126ee3408a790dda26fc06782ad1d9126664dc80cf14be1a0455549898622262450889f1140d26264c48995855a27947b488d0931326544cc82fb23f23b144c4431193fa27b419883111b29237616683cf15b6260c46e89bb019e27145a6892d126a045456f87ec925b4a447a5892c938b0b341e78adb130623744a38f4b127926ee4c189bf11b926e64dc8681137526fe46386811179237645788d30e760c247e592530c7a2374179852b0e761dac308895f0d86262440d881d10a221dc46f8b61055a1c3c33f89bf0872136c85b49bf91aa237c2df88dc9307260c5d24993956a1a0455e4985938a26fa4c1c5390e761dac3b4859106124104929498183ee310a146cf4b15de2ad429d89be8437085410c821b05190f3e0ad83cf02b22e921e7c159059a1cec4c084df0a5642dc3b58b8d0612494c76c85b1079d0c261848b5693030b341cf853909ca414c37c873b0ed6460c820486f8f6e34bc0ef8abc884b27bc74f9156859b10940ac82cc884b0b34212815b13b9109621282cd02b625843408aed1b6226042728a2a884b0b340ad8ba4879f17f421242cd879e0b34292c15d11b50f3e166898502ba260c4bf89311716258434085250c2e441c6d8889710de260437c90b52306164c38c8d9b079e369244fcaa706160a9c266449995622ae2166c98502be28c444f89df059a235c0af88e10c2e36c4512898910323b7424c88d093130d044c988de913f2ab4340889f13120c0c52788c5019e3df478a8f9d053a1f9c76e920909721b0c26e8f94913f2ab444f8303126e045446480cf10fe1fb244fc6171b62289418189350932225c44f80ad104246f494d4aad92c60c0c4b3892d117a033c11e8f9c9463234c0af893d0d0225145188aaf05e6185c6d88b07061e2ab2583c4dd160d2f9e71d846b1b492c1e37c91831fc528c64a486171b6228c45568a258df213745124a31a20e225c05691bd117126164c28a07160e28c45ccc30723692c1e503894b91a6252c189c31312511d662928758960b01c45eb8abb973222e2518c8d105f6238a503c3311b2925964b2835d12ad26160ae8bff0c22281c49889851306236c5f38960940f2c1c5758abb140e))))) (q (q (q (ReplayFast.packedGroup 6 0x2c0a019c023006639ec0da8cfd1abe009c52182151a5d00ce011802714862012011c27b004639ec2ca81b1029600c45218f288047336c0818dab0af626740118da517ae006413d8b8d171e0a141db80330b2606440ce9013070217fc7d98638850b0e6411a854b06620c8423b868b1b3636cc2cf85cb10d2209c43683630a3a12fc475824723a624ec697822b0d91040e13d8b8d171e390c75685390509008e66d827b0a961a84081846d0c6e10ac29c80230bfa052c2c887690e76197a0b1d16f0145008e5eb86370a720a1c6d583110b2245346da87691b361444888807d013200bc6498163210e008a188c6370a722e345c782850c690a1e5c68b8f1d5a0a160938e6a84f7218c422417f803615e48d2911f232d008607f802102fe452c0138a4316d105fe07f8021004e05fa0decd5f030736c41028cda804303fc01081bd0305072e0c38164837b00c452180991a5e01f463c821b0062026400681b102d6159c0c0418381fe0084018817f948643f201ec96f12c500866d880ff0272336c01082051abd008666d8bd71b622e345c781f91a5e02040108187133a06340d18cfd1b0e16b40de91c305c605fc13d8f6e804336c466d81f91a5e020431d8db30b022f5c2a58183071a00f46d28a43005e00cc6498d9b039636ac01082be8397290c040863b0d4e0e8c23690a9049e10dc0a89216807b0e340fc8d2f010218ec6d9858100322e345c78439039631e4706803d082a01643e68841102a08c414282bf19fa187c6d581bb145a14e417141cb810218ec748860d20da41da0c1cdb10b02152c0c18da5148611c401780331926366c01081ca8307020431d81831b3600cc84f837683070c446d98db10cd610e41e9872b14522b4c41686ab0f9a290c143802f1925040e66d8bd7171a2e3c0c3899d031a068c3538cfd1b0e11b423885ad075a060c1bf810309790afe3349194850f06ec0e78cfd1b0e00fc74441cb8cce1a9c34a8dab1b660e5c8ca4103850e05f207fc1cb1b360afc07f802d1caa072c6cd80ff057e040c299802d0b26310c5c68b8f19b630f40fb814b1a5e36cc30191910c7231e41ec823119f90f660228e9f1c361d0471b40ff8396366c3eb81cb1b360afc07f8c3d1886164c1c68cdb17ae07dc0a58d2f1b66180c8c88e571d5a31e43338dab133a15ec2cf83739502447c2e542bf9b62072c6cd8c430fae0afa1aec08705c5072e621835d039600ac1b98d5f041639546d843d78b2a2efa1b9c1cb22960d720e5c1cb18790d761ad80ff18862f5c1ae8d5f187a082c6d88ab322e60dcc1db85eb228d0d765eb8c43003e03fc09c854b171a2e3c0e583d70b2a052c1ae86a10c6e18d429c854d0bfe1804735876908da046c09281171fa239048888c93253a361c6bc8cfd01da02c43ea80bc87af072c5eb8c4301fe0e346d8857f08fe20ac416886b0f9a07fc697816919fa0d741eb8dab0336168c54085cb18f219a471f8db287af1a9c0e2824c86bb0d6c40783b68397310c07f838d171a2e3c66d8587057e36c403c81cb1b4a1a840fb86371a5e153474f41cb87aa392a07fc35d03961dec07f43c987260d8207fc0ff18790dce34c86891b560ef46d9435d81fe357c6218bd70272152c5c68b8f03960d746d284710d321a246d58db303e234bc1de8d9b06e6164c2998f0f248a04cc08e8f0c877b06b40f88d2f0c060e5c2bc919710d61f2c54083919d2231e21aecc430516366c72e8c3c86630cc422592228397310c07f8d5f041636c207fcc4306ba0ef407f869b0d4201e46d58da51fca0c246cd40ff877a0d7462181390a9636c40e58da50d2a11a415f81c3005601c40368047008210dc27f851301fe04ca184c39307ad072e1848db1039636ac4a683930721072e10881cb19b50ef61ae8c430272152c2388da506120cc21aecc43171a2e3c5eb835d077a36c434d86a100f236ac6d2839907ae366c72e83731076336c29983c887af0f541e8c5791c950f2600481f705c634ba1dec66717ae04e42a583bd1b4a1a9c34a8db30792104c23443cf8aea0f6477143c99b562f5c09c83910bee167c2ba801507b20e5c44688251056424c430887110d6193431085cb0b8e1bb428f81af0d8a43c21dec3d7077a25321aec1390a960d742388da486bb310c1ae8079079236ac5eb813907320f3c2258954879f0e6400a8ad3012619bc3e88db310523f846cd8593208101e603c8077059a34ba1e4c5891cae34bc0fb842b07ba336a1aecc4302720d746d843bd872a0e466cd82111cba336a1aec54b08e236941eb833192c611344a643218b2640e2188c399072a36ac8068d9a86130f5c1ea8db11fca366a15fc21119b509be5eb8cdb133a06342c48f4519f9065e13783bc8273242c09c852d057e3d541848d5f046e056c0cb430b9abe2e345c78db121fa082c171808118850c260ae8248857f09346af815d1ddd065e0ae8b048273242c09c8197057e14b47aa815b023a2e345c7830905c602040998c3d21da4262184c2bf1abe43f4042886310090afe2968f5502a604745c68b8f048e0c4418487bf057e36c4350897d0c7222544c5859106b90afe1858d2f057e07fc63c923b18850c2e5c68b8f05c602046218211061624ea188c52d1eaa054c08e8b8d171e0c246ca87bf062236c4350868b0d3625f431c8da51c1236ac2c9845b0726) (q (ReplayFast.packedGroup 6 0x33f4003919a802b008c00e806f004a203c6d583d717ae00841e68041188601e400a803b19fa00fc02e83f51b4a0e64049925b00b1017601083cd004601bc01283d7101e36ac02e804187ae2f5c1e6840323d239ec6cd8dab036207040ca8579003621b467e8d87104a20ac416803f0b4629a2012c01d004601bc3458021171a2e3c66d8025030e2ef40208bd7233a33f40c78dab0b120e947418eaf07620ebc38d8da5097a01d46978981004e01a2020ccdb0bfa1a2c02a818d133a09bc67e85a71d3603fa012ccdb00de0074011802100ee2f5c0428da500ea34bc4c08cdb0806366c2c380250d1609340e88dab217a010203ac06f003a008c0108b8d171e474c733807b188601d429a83ff0dc2366c1848daa810b01bc00e802300422e345c783fd07f2310c8ac807b8bfa1a2c74f81230e821d1c15b863280ef336c037802100aa01dc67e807b1b4a02146978981007e00641e684031b36161c1ca867c810b01bc00e8021171a2e3c8c891d31cce42a463c8c430116046c2c485a7203e1b8203dc05519b601bc01083fd18864564037802107fa310c1fc801d0bfa008c3458b8d171e46447338e9f024631e404587412156046a03bccdb0032015400e806f0bfa008c34580210b6608cc32f83c100ee464c0c08185037620dc6d58e9f1a5e07dc62187f5008101de011806f003a16cc119868b00420ff47988453188631e457c811a80df007401180211b6203dc6d58085027201bc0c38191003a008c037818700ed01be09c8021004600746d880f71b5602140378bd7038601ec0c8ce47081501ee0e180778d2a0932037c021004600746d880f71b5602146218575002a01bc67e80771b4a19d4537407781ee36ac0378cfd0042008c00e8db1010a310c5c68b8f00f631e403b83cf1b360f9c1f98227045e34bc6ca82d9229d01ee011801d004236c407b8dab010a310c71f898e80df0084011801d1b6203dc6d58085188604e40d88e7502d231e4697807b079e01ba042c08519b600c40e5808519b606448a58bd68323021466d83cd007633f40c8819d1b49064675d8d2f044e064463c419d94b621a4413886d0fae366a0c8c6951eca0544127403b80aa16cc0d881811c8e00ec6cd8acb10da006c8c740f78046007407b8c431b62064466d858f038a263c30485208323008c00e80f70203310c1088db081ef36c48f48cdb010b3aec07b4033839e0d4c128401d9b6600cc00e8cfd046231e48c88f28803b02146d58023006600741eb8021079a06c473d8e4700bb310c6cd8acb00f20f4200ec0331b66008466d80851b56007467e805d18f2464469781f718860ff420180411b4a366c415866f072621ac080405d803a33f41188db2808315ec1e683fd080636946cd8025079100766d980851b56167c66d857b0066008c01083cd003a34bc0fb8c4307fa100c6d28d9b0cde00941c98361105621ac11685cb18f201044ce401d810a36ac66d80331b66008c01083cd171a2e3c8c88e9f18f20b2c8e98e672152310c00680750116007408d81b9235e46b42db8269086e06446d2866f061210540498d9b0fa21f4c40088ef1006210416f81a508a235e46c38e65071a017464941918d42093208dcdab00420f345eb899d03220e6456583f51b490216019802302363ca40118033023633f46d991910109046e6d98e9b18f2046c1168d2e82373a742d681bb0b121a6c3018e9f1e3e15cc58d8ecf06f500ce01180211b6200cc08d8d2f03f21dba08dd14b1b622e345c78cdb0422041462140339b6636c40118021079a04e408d8d2f03fe310c01891e91b5615d40ce81cb0065067672381b11e4d046e5eb8db1004600841e6816919fa06746d585750cd2066c019811b1886086c0de8084843700540cd852f1c420e344a141bd971a2e3c1ae411b971a2e3c08d419d901e008a09cccdb1b6207e46978211188600845c78b8d023642a409c90dc8237020408d413981020fec171403397ae00cc6cd411b88020b8a020c1b90082379c96f8714820b0204041c53705c5008e04180230ef62732042c23118f1020e0108537061501be7238d9a80bb041403740239abe00841e68bd70046020c08d8da500ba310c0428603027236ac0d683990722064600a807708622a0209ccbd70042357c01180830236369402e8085027233f410f8db31c7e087463c41398c0616540db852080bb0f342018e7b1b36061c00d8395027236ac33d886d0af201744a1882b19fa21ac0d985cf1b0e354c0769101192504e600d81870fe206dc6c38cfd007e01643e387c91cde209c1b085610b0646646da826904da10446bc411b80420f341fa83fd1b36310c042801b027236cc71f8c7900ee024c3e8882910da36ac08d821d19f904e601083fd18860fd46cd83bd1b56192410f8cfc82371a142d385fd078e06dc74180ff9c221982041cd5f1b62020c1058c42810736c40118d5f21fa3aec6d987d71b3615fc5eb8021079a3fec6d581ad00672b2c436836d057d008e5eb8021037a30f46af8cdb033e00641e683fd080636946cd8587072a0d84402882d0f9a46941664021827203fc0108b8f171a00cc01180270132020c03e811b148634bc0c88da5033a1a2c31b8331085614e47ff8e26833b0b1463c41918066008c013809900fa31e40418a431a5e152c350846d2222467410d41038fe6) (ReplayFast.packedGroup 6 0x15ac2b491471f621d0428c8263063a45c21e4c6990792081c1048c4b18a612045f545198e8247520dec7810a3232240de81f11906120469143c98792084c61145198a32148c61145eb8bd61a9c0fe90d316ba351a353cd111a021c2c68546a199163244103820118fe39dc5f54699991206f41058c911b3212046d7468fa45a2772098c1311d091a16424864f03cd19f630485728c9307bc68e45eb9ada17ac6a640dd81ba1924107821317f500ee33e8cd50076355a33ec67d0402083c6b6467d99c6082465d4679a38a17ba33ac63b02c106268d981888cdb1394393466b9a86321c2408d348c9b14bc88a912b0921192e76186330bfa2a1a1a7c34f046a04043258e9f144d192e32581f51301192e66d81fb180504060808cdb1806084c67341018202083c1068c548c93337c1068c4e8c8715c479f848d0dcd159659c8b3b0a2d00f601e85650c8611144b046438aca2572318d1fd1211188640d8f3d102e3bcc0568fb917263e4a306c4cb0bf73c442fd89ca8bef14046f445efa28e0594018807282c7058c53645eb8e1635ca2eec5610ba30d5c3fb45cf87262f722e3c20f198515de2bb90fd1a2607f46ba45c587fa42e22e1c3c31cd6101a063cdcd018e14cc23c8547023a1d1c74381328b6f13244f392988b5f3bec94345a58bb640ba2c9c0310cca106c2d2451b85a20c1c1a040a3897e146c05145598a3e0bb42ac458b86fa110c7ba458796ea44bc45386c31e7a3e7c5c445838256102a292c2350a4a14f22c0c20903e6349c696870b1a2d15de87e81ef041235021d0c3a1075212f22b0cb690ac2339c0fe8cb08ac307d41078d40886f10dc6b28d6d0cd635ba21bc4370cea19bc6b84437886e359a29ec66d0ce619e46ec45258ce219ec6e9452383de2f942408c128a33081c0fd8c810902341a27fc20d03f6429a275c2131ae9139e0fd8d0489c70ad45b544cd810e42a4714851685bb0b7452944c1936a1fda25cc7d70e91126628f872f07a61d4a198c3311215125e37d8702890f25dc63043e587ca134c834447588ea23fa18bc317090d01962f281db00c6019219cc14f1165028e30b8339014511962ec8a7a862f0c5c2324487924e0c544714483916223ec47b88cb0a76239a23fc6fb09c2291a23bcac524ee39d47bc41758a3a05d223acaff122511c6225890488db179c87c44699216018446644658636233a22dc8cf0d022462229c5c51442170c5494451880e474c20444499ce2392408682db801e0b6a21dc481145d10de3348d6888632eb461a81af18a1109e25486ff08e910961aa87d8884720143e78c3c883b23fc48990191219104e23c842681c3038483743e787ce29d2200cc51186a1c2c62b435d9aa6361a189c96d062506863c881a084670a9c1ae40d5928203520a0c1410465046623e8118804706b4011405980b23972190c403064107ae30481ea87ff1194273413d8a3a04f21fdc19b128504ee3d0813a87e7152459b43e78a3a192a1f0c4b313450a3e293828e877b0c1c1de42d1860e0b42152c2a517a235240cf8cc687bb0f7474f86310d6e454a1eec6c10e421aa21ecc5b30d610f4e44b857711390ef61a182d1902e22240568ef309da13ac8f842598ba2207c1a140d385a2125c069825907790f461508af2879f0c0c57a43c99916358c2408d72878f147c54543bd8a3e1cdc7a943b189da13ac4088fb4875f0ca456a43ad822a1f0c921437786ee24121d3c15b11650dde1bb890e81ef453c07b43a58dde120a00ec01700390e8e18388cc8723054c46643778d02233206ac0d51bd50db64e78e6086270c4c469436588e643ea1b1c64310363db21aec6ef1d650c469588ec70f810c2e30c824312d21fb42768898861323fc92088cc859b054c48788cd1e962412165c7ad121d0b1636189d0857f148c925405792ae015c463428791d63dfc47742858a3a121a137c56704dd09ee2449244807b00f44bf426f8ada18e2136c47b0e8601e43c3423395b22b84575843b15ed046629c81190a2d08be6918c83090234b203cc5470f0601e205bc0b704c105065678140844f01c476a84e1008e0eca10dc5372491084630182111d3d086629c91ea842b0c740f2420396662d9c1018b1c84231d0409141ff80fa406a0fbc5390321072e29c92450ed106f65f48c39090231020d0c8791ea106762c88950832b334469081f7186d0646099811702bd04260848b1a8293012c0a49128804b009465a8bc9034e355a0c2c14906c904262d691a900a20422021c043114501be0378c6882ff00ac72640418e361c7c03487dd008104e601f8a628237140c8314109809e17ba07fc58f1cf102f605e8d9e81f3084461b40f79c1224743c440a588f20f82026d0a9010e0294026842f02a202aa06ecd9f19a6084461d40a582a2029205ecd2503f2334a049c609207901b6296803100da1e0c3ad87f121fe3282042c1271c3e01d203fc10901f212f203dc56f0b5e3d6203cc2d9141501de095812f113625e435c802080eb04bc03f802080df01bc631821518b901be10c877e80db00c4093905c80bb12bc286878480b341241d38894808301b403884e501b900ee1028da6804b00945db81ad19a900960d0819f17a5008e1cb817e804304bc0938516803b03b405e401580460074037802507ae16545eb880f1b5600540c3819b02d6))) (q (q (ReplayFast.packedGroup 6 0x1654440404b8a521e745788463112a137c0129251008e128c2a184a90f0a193c09180531c423984025405388c61e7457884df004a128c2a191050fee049c08d40478a22191c31580da802f001457884df0f3a2b341f288c902a622bc055905505e231e2002caf109be43dc00288c7000a2bc425490f707ca251c4c68fd702ae24d41d688de800b001457884df02ba22e2002c00502ba054c469400582ba04d457884ab0952129c231879d112a14a49288acd008e245c002805300aa025400b4055878a01545ce80370266491408e926e80ab14441f686750f09014e00284630a521e745788acd008e245c25584a9094e401c00b840b081214443c2868b2152441200bc097024e04ac37782a7019e04d405581a9062a03c43f48f3d10163fdc13a823300aa094c0b780b900a6004a002c4630a5249443ce8895026a2bc426f8025159a011c48b82a70956129c25183cd0a8638848038ea10096025c093812b03ae06c48f48e530382070c05581a900a631cc5d78c6118e2316c6378c590026005c1cc81e1007e15e41b080af0009075e09a811b0d5e1acc75d81c9036e02ac0d48486823718ac74580db870e481c3c186b08097102c2048513229204ca023c3e5129204d4566879d19ea498c05581a90cfa318c0ef8928804b009426984db0946057429484630a86092402383c501b6020c882404782ba0924012855b08c6011c73d8b1f0d65011e1f2815d004a156c12484351009010e2d683d880532a9402540258086118c29480db0642009423185290916010c06d811b024a057487b83e50d3e1a5c014807103ae0b242ea8abb07620bc4511402989161a7c882869708c600a402385f31ccd011e1f6848b0d3e441434b86250c5614a42318543077612b41c088011e8e2472012c4630a52122c02180db023604940a98af102ba43dc1f2854305620de431586250d3e1a5c882820300520fb44008047221e17cc01240478a863d1c16f838107760b642f990e880530edc1d9804700510de629483208563118c294804301b60ac4190c40d21520582158c46300e2122c02180db02a62bc40ae90f707ca1a7c34b8025804a169a08dcb4b0266047408d869f221d036e723871a808739dc021812702560254578815d0a520f942a180db08f241345c48e8706420ac43a585f085631ae43a6874881b7010c038815315e2057487b83e5056218ac1bc875303ae036c25b8bcf1b0a2304365890e8ea743dc1f286e28e9309243fb437982ba43dc16442b1808604ac04b815315e2057487b83e506f20b2415845f1849217c239bc67d12921b7e17589368cfb0bc417789288be3079c3fb42b18dc6075c06d82b105e22402158c0711afe2f3c6c282b11919010e095848b08c605742a18042896f1b8c2f840db94c2278c51189b3152e1f9454d40439d7e12dc06d86df0492150c23180431c8e0f9433e46df8a86118c245812b1d7e12dc1f286a5163e19f621a87f68cdb07e45978407967a082459941f983f208041078b7083f32e141028b6681b7150c231848b02563afc25b85290a16101c723866d01b600045c281f9166519b60ae824907ca10d225bce7d0d2e0ecc2568043876e0ecc76a84b7008517c617885f11d6e33322f8c74f05e2083c75b8d8e886b150c040808303ce15c42b490f708f21b7c8e98ebd10650b6e70682db086917565da8201178d124e2ea85f109262eca2f8c20504122eda2eacbcd177608045ea45a791f223a445888cb11ee23ec2c38ee5225d124e1078bc8870b0e142ea902e83a30744128404b80fa012c009448d951212348c543cb8b4e19f21c9c6fd0cd905fe21083ca821b02b442987eb10722c342498fd481134acc0bf810c803f0e4c00f857907aa022220fc797070d0ec62f883b1034e32ca1fcc3f91e050ec60d685f08687045417c883d102e0ec443940f5813e0d0c86b881709ee02b407a841f0f811cae3d08fce8c6318c445b43678fae103a0a6c797108e053475a90310cae0d9a393c2b921c504f65288a7f14ea045409e4721846e0d1a224c15112010a6625f84cb1355062e382854701be216427282bb10ce1e5c82b864f13fe3be40c5844905311a0e48983a3120115d63a08612833715d42d1819b0b9519de2c7880f1cc201ca291c6770a4635840f78d308a47082429146779b2634840f98d508a7b165474045258d0645bc2aa4437886e149433b853c8e37451c20547158d361a7c39147039aa230dc0f88d2087f715e41cb83fa8a4f42640fb43f58f462254293848f0db246247898767006e1cfc1fa888b1075136636c9189229a136237dc9f30b0e2422370c5390f9e21ec89a8f368d8b02b440b885c8d8311ec2b8873d00e9170668191c31d3e1db44b541ed800217040f781ed166517065b381f5165d00ee01d83fd17f908be644822f03e6343c6cc4129933617044d8402f805e04a474590128d531b041068519040e2cbc048896b220a470435486c48d9328745108061138d1b0636086c58122146461e46c181221464101910512d64704354c7630421146673985188d4f1aa4353820703de2e9a354c6c1040e07ec35446c1910e07bc60680ed17c91ade5eb8bc503f62eb2355d0650f751aa668080ed19011a9e5d481fb17811a666c0870b1b4d148e0fe8d048a3340cc8a38e770a3247141ab80728a330594005800902ce) (ReplayFast.packedGroup 6 0x5c48540bf89ca14e43d0813b0ba615a4025c5710095005e00280171225024676e910c80e319543288ece80df08dc17581df0b81001606a890b00de03540ad800502a63ff40a988cd00de001419b890f017e2412037c06f12221e5c07a406f81aa01bc14e8071012217a450e829f0552062c4d6409180de0a7403887970df2035413990570e4626b416984d70d861ffc5418a4d25260bb417b88971b2a02b41948f1513b901c63cb86f90a5a13747f5868d0e5101be04887ff11fe03543cb809103161ffc07884dd0a5a3fac3469057194204f413f8153158249440388acd01561d3c19b82ed00de07943a182890492064c472406f8c9e1a2434a81970eda01ba09ec7970df2107c47885692306166434a819681e303c4526832905da09e2048c0d50122053c0ad885913ba28f44118a4d0e8e04f44548a7c827b035451e8a1d0d8a0f8a048c6f901aa22cc485852d000a2b340a98f0124a2241448388cd1206027c04840f1935a277490d8a4c81ab03c40a780d5053a04fc1638d2b027a066426588b283330b5c2d788fe827b03c40a780d5027e0b1c69583370a9604f20a6c2f10dbd04fe0788f2b01e22a1448880f10652035414e814f11fe0bb409f814d05ee16ba0a6c4cb099226c209fc79704f1035606a88ff05ee04fc06a927b027e03c40a78199250e217c410834103e60a84156890f029a23f20f9c33901e1066626384cb099226944d886f91da504fe19b854b01e2053c06a813d9222151c29c92d10f221edc784862910f23d44502884f1e0a1b0401281f681ab03c40a783df12220f7c0788f57098a0c9c06a84790a6613ec09e813f0c7641ca09fc6ff1bc6066209ec3271eae1c1493f81f281ab03c469583271eae147c14c855110be208409e813f204a41cc32b868701aa07ce7bc84771cd202a206acf57066e035475d87e2827f215c4288d2b098a094c1938f57066e12ec375870522be402c06a800f027e02a442f882110a6202432b82fd04e20d1410f8d88827f28fc86d8a3a827b34ac19b823508ae0354178834681eb1cec29c8f070ed1011e0f68863008d03c6078813d122223340628337060603d4195813f0686294209fc79705e2365207ac2f101e90436482810d120d03d609f91170e8e22a431e8303046e03d4483413f818a243a078c13d1222233406280f105da23fc3ff927f24ee03044188a7f0c7a0f9a078c13d1222233406280f1027e062c487413f93621ffc1a189a081e30c0c0628ac7019a132c12c8b3110a608ec1e380ad0d8603c409f87ff24fe20c209fca510e4e285209ec53907be4b4439d8791140a1dac3b4887906de3c1c09e89d313b20bac6d2413d80c204f2086c3bf087a0c0c04f810d027e1c3424e841883cb1e6482841e196e63b520ebc4c70b69062e3ff818a83a715a432141a985be0b720ccc6f9084d065e0f287f682df006c1fd41578332065a08dc03103fd043e35d8572810b04bc04240db85e20c2a05cc6ff04d901060e98040815f1b4436b804a81232ba407840578caa0e12029c73d1f59012e7d68fb30ed5005e025801700a614b47aa8153000a152c02b80af12ce23844ac8681019e133c4c68f33158225cc492837d012213cc2788318815f014c2968f55120602bc00282cc815f014c00b804b00ae14b47aa8153000a3ccc26e872b09b224244668473099e033c47e8383012314fc37a84a118f9015e2968f5502a6056c29f80050a9623247fe88bb115e3ccc26e872b09b222fc45a890906fa1bd406b836518f9012e0ad88b30722012c48388e5019e0c1c00b80530a5a3d5400282a900ae03c478a8fb9021e13b427b84f9047e0d142ef88191036188420a88351e7a02ec679813312b225344958091242221ea02bc2a9019e1fa479e8cf31205012e029815b0a5a3d5400b800508ba3ccc44a804b00e2242405788f7131a259489f805717bd02be3f28f4b11d9012e029845d112a056c2968f5500e2005c0a9800511c2235c46a8909119644fc8bd4017815e3ccc397815302b6001402588d7117a005c4ae404b80a6054c0578f330a5a3d54384804b0e5e0e8c24a8906815f054c0ad80050a963ff448786fb1199014e165854b00a61a041c8405585d60cfa029c15b02a600140298a710f4e1eb402a8a011406265c15683051dd10156002805314e21e9c3d6830714ea2a747748a7680a71e9c3d6800502a6056c4eb8a75134e161c53b404b82a6056c5358f3313aa1cbc45d8017129d00160ae890121ee243c00283a707ca0ab437681530096295c52c88e080970bc447082370c0d00160028912808f000402381ef03fa2dc2023cb6703e62e12012c0732292441200bc0cf098500160a98017000a1e7456690f707ca011c11a8025131a25c446f83ad05e224d441b83d11245009602384630f3a2b3457884a9000a14a444a8909002e128c1f28543004a012c3c2864f0d16048c2b0404b846a0cdc3968747123a1cdc02582f30f161a2c2b0404b855a0cf440b8819015a3b745a780f1057e37e2012c04715e2137c01284a9094e118c3ce88950a52494471081b1038a012c28887430bee2d4c34585b88097118c29492510f3a225457884df000a00942a184a9094638848038083008e070400b82ad0f0a1a2c727404788c61e7457884a909be00942949251112a128c2a180470f0a193c09180530096)) (q (ReplayFast.packedGroup 6 0x14e409380050dc2218c086823f0a2e095e5c6800103ea2d0211fc5450a1214142a1803d22c22e0c2b281f516b1074e09585910c7217fc31b8b9722561b9c44d81d30a66135c8579039218212d480940b78e3e12f413e80b6847700c415b816c83ff081c0f78c1083ef06bc88c412986ae174401787af004e1d840f69105165a04a42c8912b20ea3a2c5cb412986ae049c882402f8ba2009c1ab91050ec23fc42ff81ed165a07dc017863708062fc42c88978804f05641ab85d1000a057411d8c25220a07dc0f68b2d024e04ac26a890d0466009c31b83fd1d16216c33d866f02521de465781ff1ab504a688980bf1215009e3d287950eba18bc809839f004e02bc0ba842502521b24157890e846707dc7358233165508ee88281f703da2cb42c481271cd642ac119c6350eba3a2a0ffc1f5197d07de3b184050c6d07ce03e80952221078e04a801283bf0adc82041d799ba31141068d9283430e5c436801b1fe9066667c81fb19d9064e854809b06cd062e2b48e6082cf10e401e8e0d066105960b28443089a29f20b2ca67088a299209fc11d0a2e086455040bd817a04fc0fe820f195104fe69b81f519bd04f62ca9136826f360c0fd8c32826b1b8c913856b051d043631b86011e46282202bc52b00ad03d685482d901ad03660fe8c5481af42a448e8ea703c502ae0b2816700163a3200bc0171009027e2b58de28137399c0048e5481233a7c2604075943a284c4e3859b133501c66af84eb185501be29c80578f721daa029c5ef2209012e3a08f171f41005e2bb88630739001600b88cd000a112200bc005120204d400b89110f52012c86692d111fe24140ef8053121614e47848a050f6e068448380ab0d1210f404f8c6480a7005c48880051202012c7b888fd01ae2cd448492d1120a1eac7c78acd12be243c48189070d860e92025c00512022b6c02b88fd12260014480801712221ea40378905012222cc86a890f1b52242429c809b1206012c2b386d700a5012e00289011b5214e448287a900963cec8608f431c3239cc03883530fee441459681ed0ebe39f4590807480e3001448087a90a72012c79d90c106a601c204dc00512020a142c2837511c901c600289011b5214e448487a91e86386473986a90136184487a890700e211b204dd1ed0f9e25aa048c0050ead012e2b6804a80df015c47e8913000a240400b8911135e449447f872d022a0c6202bc0051202005c48887a90a72015c48289af0c5a44943b384610f9e19942b04057800a24046c5891300ae242c002890100de240c86f838e80df015c48584cb0a3a005c4888005120214e43d484470a9e214c056903b11fe1d0408e91ed063a3cd44be82e50c521b0c087858500c21c1c4848f61121d015e0028334802f00144808adb000a240400b89130f3e015c47f82ef061e077c6ca8d2f0eda470c1a783dc80af1e7c08e8747063e373c7eb82e722be00443424017800a240400b88fd0b76362a00bc31b0a3e0fbc0028901063a0304482861f0d9a126448786c30f5e138c15a87151b7d001600280171226015c488809100de026c05fc0c11199026e0028913060a015c488801700fe001448980910a6e0bc40a788b3019a215476e806f1ef20c8c2a4811d0e5e03642cb8b7d0c2208d4266852280df23fc17d82ed0b2e08d40374091802e015c488851f000a244c03f8667120a024447f82fb21460bb45dc83d3119a1d6412b890f029e187430a829d0dfa22cc1ff80cd18d60aa42be890310ae126c37886f3109620bc0eb4091920a015c488801700fe02fc48786fd012237b490e86e9121222cc69d843d01be13bc4834091800a244c00b80571222241404888cd09ea13dc08e851f10a6215424f8ab7106a026c31e8b11021a0ef47bf8903152a03d4885890921a2161207ac017066e04dc048c0051226015c488872f002e053c45980cd0122215205fc0051226015c4888017060a1b3202bc01700fe015c0a780bf01ab0e3c4664057800a244c45980570f42243c15680d501ea241431688b300ae1e8448782ad000a244c3768017099614e470386c30e220c142d040f59166015c3d0890f000a244c37680f5002e01fc28e91451772215c47f885106463de42ba89d1010e1b0c733855680af22cc00b80051226015c48786ed055a04f4482851d228a2ee442b88ff10a20b1479b413d921e00144898ef101ab472c47f405780ae24143168f8501aa025c04a873f12b604ea02bc057120e005c00282951225015e00b8005122636a44848ded10be2084459853900fe015c59288e481eb005c19b8136817f0aec05f40d58c5a1e847c284610ecd02be4f280611531014e3b480530ecd015e3d08b1700ae02ba03fc005002e01fc48988fd121e0c0415192b924d101fe00b800501aa04f426b8479027e005c00280d5122623f448880f523f6147c26384cb1156240c4598f190bce4a5c2a98905087210f44838545168e0dfc03f8ee0827f035400b800501ea04f426384cb0a6640b436d91fd117504f648484bf01e904ee0f3856081eb244c47e90cf122103c636d91fc81ab035407887a1000a0cdc0a7832f0cb2365417588fe81e31e8406a8017000a0cdc19682d7046e365452a82eb146618344d040d58f4236a429c80170a96001419b811d0dba21ec79b86d10c820ba47d08333029e399c8e98526802f) (ReplayFast.packedGroup 6 0x377c3858dda800f05740038005049d001e2968007006600443cc84dd0abe0174032896b0fee0204036808500f601dc0bf80791ed60102042c13d0fee25ac37c854705c21b4c32d81971ebe270c1f582d880ef01b400380650fee1e6426e800522ba38aa036c00700ca1fdc4b580810f321be444781e50e8a07a2032c007006600442cc806503ca1d0c5a286e680cb004426e87990b32157c00380330a8e01948ae84590cb6108472e80b900ee01ca032c01109ba1e64032805d0abe001c019800500da11ac042866500e5021637c8729038e1664304899f193a29cc33080790dce2b2413d85f880db0174003806d032601ca036c79909ba157c2a3806c80cb00442cc805d0f3213742af8007000a151c7d780650bb22a1c042806d00e50216049842100f10196739801080bb1e6428685f905e601745a4800525160cd202cc8b3019e034446740078f32137437c9183002200142a3864b0e7614ac7a690531fd21b448208df50b8a125c2d880070422026c029c1990406081c1068b2e800f014c88282b90582256c003800b00ca0fe425e814501d1010609e8196806714ac2ce40118d7e32844af80050f321be426e8547008200cc02c81c90bb2178c15c8faf1e5e2a1c09e8b5101fe11ec7968261016e003c008838b03d64574042413d8c1217f43fb40ff8f32328402c85d90bc62a1c7d786bf039200cc4af800509ba2d443308f2d22ba0b54042ca2b0fed01660ad80330082328400287990df2137402c81e501fe39e476b88370ad215ac16140598066010465080050f321d1c3a280590f32137428087450e8e1454286803300821afc650895f000a151c3c1834b028e021409e41478a8e42aa07fc00503ca39e474180ff0ad2065a09ec1970656163c14040858a8e051c0cb85ab0b1e2a1a02cc8f11d0603fc0cb40338d7e3284002803280831afc65080050f3217842f68faf06921be40028ca10bc2175c3b987991f5e2a1c02c84dd12be117c515804100e5016671581eb010e382a020c799000a32843b985ed0d7e17847d7834b04a2175c54384dd12be117c51586f90a8e04f43fb80590062000c02083b5010904f604081ea80ff0ce4459813d0a3e1dc403f847511fa233448680c108e20dc209ec51f0e5e1d3c19b854b0ee20e8c1e9813d0dfa0aec4668005121a428c3da88ff12f603043618f40827b0e8c366890e81e721ec4d7800c811b21fc4a440038fae000a031c063163a2c8c1048b1880c7018c12a8b6680c7081c1098b70808f02345d0400389fa011c2878133095a128c01a80030772163c0b64047895a128c02391e922960ee2023c063133e011a031c47d0946018c0188e771cc2163c7ae81e280c7142c25684fd0946103c72a802b0772203c2ca8063000206ac30185db0a4102361048b7680cb0004031c063163a07bc58c406383f607c45b34027827a329c1068278804b054474f812922b50036012800d06ae001431b91351e6e3a7a006c025004e05d429c806322e6399c00680091ca244049178e9e80c7009c61e80f302ea009430181810c6a062401385890b2209048658b1502d604940ac875d06a202340f48fa1016a074c0ed806300ca40220e9cbfd03e61aa448681d3144106661008202811b0024008808d0efa032a0c4c7a5033906060ba87a904d904de0c481f681e703cc09b802706aa30f20b5d2450a7248f4099850f1e1904de01286030b2a146431c4025826e009c01280050c6e1d841ce4025826e009c0128027026e44146f29049029706f4484413d832a07ec13c413786ae009c0a88353069a052c09b826f0c6e091c8ad869b0d16199c2ca83d71c8e04f40b58387248a001c3098181033209fc6024199833210c44e44199988e08a460341378296009c144834d06a605440ac83570a7242742ba823f0bfe17f431181990ed2456c1eb91011c8206c41498c1b18920c34167822b136e2eac5f680ed026d08fe0138357047d0666013828e8297009c1ab814b033214e43b4873f047f456c2ca8519048e18d20ccc14b051207ec1ab8637048e0a7c723813d1bca08fa0a5c34d0b22052c08e857512fa18e20a5c34d06ae16440a59141051207ec1a98151052a0a7c1eb8519027a05ac720826f000e06040cc429f846a13fa14ac34d06ae009c144835302a20a54720915a852b16440a5914103f6456c1eb9101036206661498317003b06646428d191786345405887d500390a3e31b851922b50a261ab8014850b0bbc5cd41ff83fe139a13fcc15174e05bc609427d8e0607fc6104279832a30440fa8bf884e70d4c12c427196822d0c28b426d804e30f2100cb1904022c4a12cc35d080208346678ce90e163392120c88317fa1c2c61e835503e707cc5b1820d040e32ca0f9cc1d185e08045fa41d3848206945f9409981e61462013c02706a602620bac0050c6d02668e98098821b2d041008b768133218c01383551009009e431809923a604344028151004d02661a6810d000a18dc84d85390856054404c83571e6e1da47d9815d02b204ac0ce8abf07560e7c0ba855110a63bcc20e4099800a18dc0868151213614e421590cb06b20574093812b09aa39f48e980270b2a00c42b99041013240dc30081f302ce283c0e98c8f1b46368421d8d96847f19ac48441d383a639ac5b781ef16b1074e00081ef16d904360e9875f0ec2)))) (q (q (q (ReplayFast.packedGroup 6 0x2f5400c8da703b203ec63b8023018503ee0a4818500e501860338bd5005a006431e8061039206cc0fc80d719f5018621c920d003e021c474829d005a356421c88f300c222cc265855510be2084111834080c3007c04388e9053a00b46ac8b85170e03ec085814f1196018428d821f11ee23ec67d86f905763e9a043c02d1ab236c41a882231b25019e00c802d1ab2019c0da8069843e33ea033c0fd003101360e180ee803f007c00c804d17aa061c07e404d9ab2061c00c81ad1cb2369a00fc18701dd006600f801900ce25ac3fb8b85170e062200cc02d009a369c00c8bd51b3e066400286731ab201a40e8404d9b3e19bc0cc401982fe356400f863d170a2e1c00c8103010e41f4854900f024213340848d81039e01341244109821222cc076812d192104260aa81ab1b61040e00f8e9b19f608a4694401999ae00646cf863d1b4e36742bd859f034e0e642e5810310d101961128c76803f007c5c28b87032a31dc1168d28803f335c4b58065003d03be124806986ae36c2032c96b005b01946d8401f98ee30fc31e8d9f082a04245ea80ef1b4e367400f8d99005a01a46c081a5046233ec0dc82db11dd01a60168b85170e073403482db11de063c67d860f075248aa077c10917aa31dc07781ba821331dc6cf8415187e18f40f18da7031a1634084838d02363d140ddc23119f5063661f8d9f1b32102c14583d51c1a2572084cd9f170a2e1c2c681bb030e063467d811b021106ee63b84150c7a2e145c3823119f606ec143810883c715ec2cf866f034e0e641b941798cf606620a0cebb12d504c6339819882371a946d840d79b4e05bc061c7d71b31029e068823d1e220bf47c6400b80160d447b7404f809e4404882860301363fc461e869d0b2218e40298b150a6e42a406b8e3703d61ae42448a388137440402787611879013e02787610135013e027910123a618dc7f88b2d03da0fc42ff8130809f013c04dd1011089013e88085910d3a1d848e98b2d03da030c31c80a7080615bc08d87170e3a013c803809a82371d8488091d3165a07b406180a70ade44aa027c56f03c605e402740c38bfe180409840a7a2021d848e981ed165a164431c83f102621ae42b9409b818628e201ec1ed0041000e01e8627001a180c3118539024e45847358003049e07b2001c4ad0bfa046c0018ac2807b218c0a0803d02a614e42ff85fd0c0209b43138b73014e026a0a0c539024e08ca01ec6270c0217f431185690a7205048368e61024e00f4119c6010c0617fc2b2916723b639aa0a0c86304de189c31185ff0c0215a43018141066214e41308127046615940fa800084df189c31185ff0c0215a4301814106622e04010426d886610bc0938dd08283150c2a28467028239848ee426199c236940fa8d3884ab18640cc40d78a06143c08e80d684a335041098c1a81b307ec06c41df83be41ac331401197c6371c6ed8c5519fe004402041af835e376a120c3cd0341082e004820a842b085414b42358a6a064a10ccf050cb63eea0b5cc99193619a464b40279d3e009a09cc199090a242a04dc199000a24140b38c75087e383c48340798792242202bc7a3046a015c11a800501363fa43d1852b0a861f3c03c83fd095e153204dc2350c063fa400281390dae18d41f4809b02ba150c74f8219049e014a09cc2350f4600141fa85431e2604e40ad909902d501e67f487a30102090403c86d70c060ff431a42419fd21e8c26e87671e260ff48c1842b1f6508d6002815d049e08d211fcc49003b07ec00e42358f46005a115c603044e3c7c76842278b22080a03cc52b00f108362328ece841727d40f342038c0618ca100c273048101c60cb807083ff07147e041f18c560e1a0d1c1a317b636dc1cb8dba8347068c5ec83991b71068e1ca85ce81072cfc3368082833f068c0cf8712834735340d18cbc83df07bc0f841f780e61fdc01890ff0cee07da0fccd591b4e19c46d641f78bd607bc2c086490d3107c686981f11ae507be869820903de34fa0f8c1fd1a2107ae29b845083c71a5c343921913ed052e006800b024645240f183570fae14c40a541458e0607fc13e400b801600145f8400b82463954005914904ca098c18e809b0289078e88086bb0ec22a243eb864c8247048c0a88128824707ac0f18603001a14dc1ab91d3024505960b2819883d70b7c48e4123962a014c09141e581023fe20f1c35703b71fdc4b580810cda2cfc0c440418af201020ebc2bb0725074e00d8397007e1fe480141c788f220320d5c6a5049d066e192927706f60f2c8404199800a24320cbc1970416081c6d8419798aa0824621417f846a05fc3fb8b3f12d606560408189825e0b8a0c0c0811c8a28d4010417f83f2101a0bec65d086d01f625484b880830e5c2d180410b99019e043807d00cd014623f84e10e461c942f086f7161d013e028804f20b205f2013c027032905d629b8f72828f1e4c5724145a48a184a09ec313236e252a09cc741146902e60fe8d431a7a1c2c05c40ffa48a398a07ccb8d1682083c5d040e9825e417205cc1fd0ea219ac58040b79b22084c61a409383c2100c11340858f9e158203dc1d700f6084c1078bf880f703e4668407990f61aaa03bc557220248f2036c533203901961ab8e2480bb1ff440a87fb104e0e5c436861b033501061cb886b0f9604e2019ce4f0023) (ReplayFast.packedGroup 6 0x3044ed400f800a006c097866510c6155c0ac8151023a39842b585690ace3fec0ae801d00620d541ab87b10332004c4c882630c82003c012836d096a009c16f802a806b02fc347402b90c60c5c2914027825e3ddc074817c804b1384035903e8027097437e8ed11d2a39a425391290cbe0174009401d803604bc452401b82ba0046008806d00120d5c8a580150fae091c012801b22920362008c00906ae452c00a880f0fae000408e801d004e0774008802b257e091c020402b869a03fa008c0090002009c0b4811d003a0d4c1ab914b002a203c3eb815914920044012c00906ae452c00a880f0fae0092013c027069a184c92281591491009e1a6811e804b07040d88247030e0d5c00d81dd03f6036435b8061009a302461a8bef001a00fc07682408013000408e801d00ee002200cc7d7082202ac42685330072124404f816c8013000408e801d00c61f5c004807106aa0d443f18159004a00d4880812d004e2834731840f0a0e00140cc9139027e006415e80b318da00ec6b0802b1a8900ee10380af185a00ae13588fc804f00d405a80cb035212e2012c11d0fae04cc07f8533088201e200ec00d229205d472a4009802e01cc0a58351023d000604580010012009c00e80250fae05440618351007600348a4802b0a6e086c0a2869d0eee2fc4034864d037a2a0a01dc0270032021c0cc402b801a45245a59064804b00ec61e401d811600240138001003a00ec66d88051abe3aac1028018803b022c004802700021f5c4318e610cca15a4754812b03de164c1178a82801300740ac8009002a022c01289ac803b000404880ee8013000404580990012218c0188e6112b615a43d28ea903ee2a32004c08b000202640ac89ad0a7200944ad8009006a0072012c15101161e543d28a8d149a16f44ee401d92b61aac01586a68003022c1ab800122961db400a8027013214644ad81b1006200d40a881cb069a390484e8777003a45446084001811600040138288800300941ab853900f600343138b4b03d2000203dc08510e9009e52682ef151d00961ab808b02a20d34095802500f6009c3bb81f10019009609580b1004a0582058c12b06a60d5c04580b70162180c1138f1f0e46080454640b7825602da045c08b0a7203543db80d6816f009405b40d78116035406b8021001a158206bc0d701aa022c8a580990a32256c00a81b1006200d40a881cb069a390484e8293062e08fa06bc0d501ae005a077c7f70042003206bc0d5011614e435587cf0012256c61e40d582a2022c3d280d48117244406b803b0116218c0cc861901dd022e01d835702b2066430c808b01df006417788fe8117066430c80050fae003486c914917e219342468299037a0a14525403b807605440ac835506ae04a42608eab20ca180c0068053162a00240458b4b0a6e001402790992156222c1b5403b82a205641ab8679025213047228eab20ca180c0068053162a022c5a58537000a013c84c90ab0506080c445803b0d9e114a06bc91111fe0bbc00a40c3971a2e3c00b8d5f0302065c74f839c817300545e281fd17c502de1ab806e81630d5c0958100815f30dc6108209188900ce01980b91c9d01ee0b0807b01ee1dda043c619151d01f610485c680d339fc2ff853d06a21e6c3c6807d1d81017621b8e1508dd00be88283fd0fed00860008005049e00bc88287f707e21d740f69105165a0082028c9011226243c0ad81531166181c466402f8002001412788048003177400087410eba14d421180010e820574012835302b205443a0875f0e7a0ff4317875d00ba14d4130802f0b52014439184a702ca18143aa402f805e2a444d68a8d17c22932017c0af1166233447f853b121d000600087f706ae3e0a000c001220a00f40124001a24a14d41f880010a9200bc033c50916ca09c201ec34d0c25000629a803d06ae1da41f8862f0002071c010400187e2046401e853506ae1da41a98097012a004c313815d1d9e0e24010847f07fa128c0008b8d092e07d43aa8165167100f61f8803c80bb017484e834d00cd017602e80678fee44140f685470e76049c7454065864a1c0202ed2d1049d016e0868b8c8083006c020816904a101061a98011816e00442188213035e2f8a008c05d00ca084c73980108037061c0e281b10382010405b805d00ca084c5f18dc71bb633fc008801b072e00fc880805b19321f1c05881d31af609a42084065989a31546288bad181215fc1cb801b007e168c7f6405d80ca084c6268c51175a302401f805d02ae0d34624406597c600440769101193101060068595079a010411a820280831adc60d8d351a3e33bc026886d007e010441281a11cde0a9c8014061989a07ec69a404d9a7a07ec628402d91a20d8c467401f8a56051a00cc01f1b620d446c983571ab200646d68221042e31dc71f8d28803f007c6ac82371201008e348911c803f00646d6824f0d2636c200cc01f0032008c0d880ee803f33ec00f821f1ab1007e0778019005a2f5400f8d9f038a37bc06b402d809a0062011cd59003e04c46cf401f805a35640308d81003e021c01188e90676364c0338cfb01f60192033c01f004636c403488f50d46369c0338bd5003205bc7238d9880d300b46ac801f010e008c11e88e88047021c480802d1ab2006401181b700d1008e0168d5900c2360419d8d9300ce)) (q (ReplayFast.packedGroup 6 0xbcc56a80cd10be208426580e5022e1524095812d00b60054262874724ee3d5c002825d07c218f40528f9b019602a401b8199251610b421481630812241200ac153000a00cc00a405b80ba016a030c4cb164d016e182805a80bb045c1d7800500ba40c402fc29d25160d1a02ec3290a9202d413282671c061af4736902a80b70bdc49c405185e22442027c6c3003a47f414840278d86257c3848ebd0072009a026c8f311ce23ec8cf88ca8087152c340815b11660ab45c480bb20f61f14448870f033224142df8f25120500e60a9890f02b622cc268854b0d862e245e580350332233405d812506b600b41bb907b0e8e104c79287df120e240c2fa858a805b0e44015c90f02b649644594027803201244884019921e056c45984d10a5a00142a582f3003e00d415681530332009c4708541019e1a044b39021126e04743a38325124a010c377836910fa2d5418880a7102e206c27981110d6a25cc12d88511e7a25d400c8807107e113a013c035121e054c0138325121e056c18488b2804f0664179815b1166009c92c852d02b622cc02c802b1212134c016402b855a036c015402785e61d1c01389090d96056c02c88b309a208f406d8b55119d009e08e815b00b222cc156854b004e233c22d83110826246a013c15b116608f402f88cc803f009c00280390472007a013c237003f00d4179819902b622cc48782ad09a214b400f861112be1b0c3c98e35068a1bac40d881d1ea2214443b863d0e1e19fc2df843915ba240a012c0270049012600f895f0b221e4c7e48f991fa5011e27b84e91fce37c2000c00100a1010e000808c8083000409e403f80021a0a01ec001032100ee00091ba807300044a2403580022402019c0010f6900be0cc890b122224142e488fe8057233c17a88d08027105c009402785fe2fda012c65305f2045417687330ab209145638f21015a20440698eda803b00040af401b848617ea00cc4551eee12b45c88b6d009238b200bc001049d00460008010802708f48414011859211da007c001049500263c78008801b0c1c16883448017002c61e910512d61d84113400ba2021f5c005800d0a5e064a006d1010fae002c11a820b21fd002e00b80730ec22fc43268a388013414c39d8f090a721da42c886d10cb50006004800d02460d441aa815d0002002c08e8dcf1f4200143d8400d801a0d4c0048c3d001a0d4c004801b23a60024006835310090036004800d0ac2003c0978009001a02048ec80f905c5003e007800d82ba002c0008011001a002429b811d0266004c866874101e63cdc31786270042013c1a68e63016a43ac35d810f038e1b947bb80c9091205ec0f28f91049a077c23784b30b49004e008800b00120004006815122b6180c0028f1f1fe2096454680c113c100460068009080a474c010815d0002049c0028ec30022004c00c4011801a3c7c00980108037006c0c1807d218d006e6af807d1ae9004e0a88009025600043a587470a0e143404a8537023a38a42b083fd08063fc431990ab04c2124415b91630332004c3378dc88023000429b811d0012006c0088005049a016c8ef8e371009006e1a881231cc5004604a80110ada006c12381d503ce00bc021401b8ada3b0c09d4011800214dc08e801b1ca615841f88010803714dc000811d00330f0c2b885690022180c8ec80f901cd004612b80670a2d002e005835700320094123801b1d8600040ce8e23040600f2005c005004a003400d80190002002408e800b220a101400e83510246047a005cec30c06474c0088f1f00a62c5400580f50246009c70040258012076c01283570012158408091d901f20412012c019048e0d5c004802b0ada119423f8719004a0cc472980bc80570064123835700023b5c004802b16e60544894803321523ae40b38a0f002a33841078dd4806700242b0402b86ae003a00dc019000200243d2801b10f5009627087190662037200dc7a5001a189c01085351e6a083425184a50421006600080090032006c3d280ef00de3cdc8e9809b2479006e0008159003204740028ed70012006c1a88123023e3dbc172850d0a0e00940f9896b1d8642ac5fe8027026e054403a40279f9a08aa012c00100360d440048123023e056400c811d05ca182c283850d1ede0014040802b001a0ff420190ab01260edc0138097034600944d28a19054a28da015c00900360d4400c8cb7000a04ac4868159004e078489c84930d424314076819f1335009e00081511dae00d2012c6fd01c6085200dc00100320474002800906b2006c097801d0cda2cfc07a87f6803b006c00691d307fa100c00881ed165a170a00dd10512d606741014019800a0932008c19d0c65003e08080098012057473b801080130064004800f00360d4400e812f004a03d40238b8c804b2de45c782091745007600c8009001e0d442bb401990c6006a007c34d001300740078025048e285c1ac8b450286002443186ad1d76006408f402582ba0044486801d0066003c0158031004e290c840811f00320d640958159038608ec0124033a3a6184c2ba874b1cfd00ae8f487f106b1009e007801d004e047c00c8359002a04ac01885750fae199420d81ff0066243a00cc2b30031009e040818b03cd009605c8e4f02d603b4459400f801e00760ae8000801f006c7308569001e394c08f40139506) (ReplayFast.packedGroup 5 0x564898391000a243401a88ff02b622cc78a87ef115a4062007c00f11fa009407580150032009c015801c804f00640168027004a00d41508911000e486c498814d0e69006601a802d05fe009c012801501d60064003801c8033009401a82a1002a003c07580591222243c377801d003243841298275101222146f990db00722422013c015119a009401a82a1002a003c075805912260c0448891fb114e202c490872f139608747f74025806a24444598025005e49f44594025802a2334014802724fa00d44888199004a23fa014c029018e2422014d27d005a001406080351bda215441a8853015a12fc488851f001e23f40cc89052516011c6f892bb089600a430b81630a4a0f6c0888113013a167c31f857906bd009e93e815b001e00d400a8911018a233c02785b6801f244401a800f000a009c4868007002a233401f83a7019e036a007c005122200d400a801d01d6242c03f891300661b0c01a89111216147c0078027002a007415d80df09ca1bf42a3803d250e215476e8f0b00620c9493b908100ca48a40bb821901e2273c2c8890910ca02ec82587bd028100ce01a89111216147c0078027002a007415d80df09ca1bf40eb89ff22ea00ec019803d0336053459488cc801f242c00a801d01d600d4488807f122600d448880270dfa005400e80df0576151c01e928710aa3b74002851f09ca003c01b86c301123c2c018832524ee48a414d919b0b6605cc022810712d500f625f84c71212240c23c8dcd07423dea01bc027000a003c01a8911002a00748fe8909097e00dc0a6803104aa2e6a01bc1d70a8e0aec06f84e50dfa0c9493b819b053606fc04789cf025625aa018c0351222147c00a814d12660f3c468402f80fe244a016c0151199009e4878015004e22cc0ad8468805700d40168910804f0054075801d0a96243c01a82ad122223340158377004e24243ed89f30176244c5a5801924ee18ec8404027802a03ac00e88cd006a2444015811d0a960ddc48785871226009c00c883721c2010c2ae8135225a3ac42c140298e621b1c0514015806a054c4858911029e22cc00a8199019a217c4108892802b23f401a8911051a053c45980cd10be20840288015121e0ab4390401580a200541468911029e22cc26580050052140429b902b0c7a06649458163120900a6002803702a6053c459828d1222147c028806105e62b54066885f104200f4018802f0052017c562402f800a00dc0a78153007a00c4459828d1222147c028806105e62b5426580e5022e028423e92d3005e3ddc396825507ed00c604b80311e56005c31b84c0806f1bf40a788b3051a244428f805100c2))) (q (q (ReplayFast.packedGroup 4 0x90c47f82eb00320b1c00f832905ee354200fc00f001a004c0048791002d006e00b8d46803303ac00e8013800e003400a800e8013001c48780eb006a0ab4007800d0e7623fc1758d87058e3ad400e4007806a003c29c800d000e167430890530c7a00244858199120e04e40094015803e0122006c8ff0052243c4898015006a003c39c800d03320064459890b11fa132c776801b01a20a8445389091e7a3c742474019801a00a44878913002a003c0b8814f1212009c012400d8332244c014890f001a003c00c802d12063a5436c8909005637b2016c019122627ec015c8531de6406200dc4bf003500a647f8019122600d45bf819880330054485400d8032053c459800d121e244c00a803511fe0ab4268873905f622844858a1b02f23e9200cc00d121e244c00a8035008200a4468893111ce1f9426482ab0f661b0c00c863080530104489800d121e005401a9005115a20840148909009a0aac02a402992260104006890f200a22b441088a710a200d401488b3164a120a014d1fd0d86066436a88e4804f40a457d88da804b244c00a88cf122a467c48f400d9226005401a890b033223fc472873905f6091400688cd029e22cc13b86450bbd0036007800d233e0aa44848171116500664898015006a242c0cc88ff11ca37b412282fb1eb5) (ReplayFast.packedGroup 3 0x2400a8005121a00d41218000801311a40a788b309a2003c29c8009120600d4156890b033227ec5d885bf089a3d2442b890921de126c428882f073612047e140099166002401a89131f8e0662004c009001a001c2628327001e0f7c2a4811d0a72012c1e080e0801b3cac00340099166003c003803512160ab47ab84c50e121d0429c84b10ac600341d7902b0022097c1f989050332182401185e50946112c11b83bb16f607345b64007801222cc0098007121e053c234400d920a242c47e8efd03310026007800d002600243c8890d000e243c009800f001a00243c8803511fe0bac1568243003603ac003800d006a)) (q (ReplayFast.packedGroup 2 0x1c08e85390aae432c005800d0006474c31a82e90aea1624320832303ae0072006c00d2209002e3a0853900250026003800f0002243c3a085390dba005c004800b0aae0044009ca4125a9004601091d3001b2c54029821080171b5c3b0800b012a3984041802080133cdc43d89cd10c6002a000c709001e) (ReplayFast.packedGroup 1 0x14003800f0e82047429c80170002000c004866500ed002659f87f70cda38da001c76100162732000c001121e005c004800f00ae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26086 : (runProg 6 (evenMask 217) (s26086,get4 s26086 0) p26086).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2071 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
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
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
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
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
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
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h26 h64 h72 h78 h80 h87 h90 h94
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u86 := (R u22 Z1095 22)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z3997 u8 8) u26 26) u72 72) u90 90)
  have u81 := (R (R (R (R Z3998 u8 8) u26 26) u72 72) u90 90)
  have u33 := (R (R (R (R Z3999 u8 8) u26 26) u72 72) u90 90)
  have u97 := (R (R (R (R Z4000 u8 8) u26 26) u72 72) u90 90)
  have u23 := (R (R (R (R (R Z4813 u8 8) u26 26) u72 72) u87 87) u90 90)
  have good : Claims4 f s26086 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3553,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u22 Z1106 22),Z5289,(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z1987,Z6944,Z1987,Z1987⟩,(R u113 Z2713 113)⟩,⟨⟨(R u65 Z226 65),Z3848,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1392,(R (R Z5637 u26 26) u90 90),Z1392,Z1392⟩,⟨Z2175,Z7215,Z2175,Z2175⟩,(R Z2865 u64 64)⟩,⟨⟨(R u80 Z603 80),(R (R (R (R Z4828 u8 8) u26 26) u72 72) u90 90),(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1579,Z5860,Z1579,Z1579⟩,⟨(R u109 Z2316 109),Z7568,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u107 Z3041 107)⟩,⟨⟨(R (R Z985 u81 81) u87 87),(R (R Z4895 u8 8) u72 72),(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,⟨(R u107 Z1818 107),(R Z6578 u94 94),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2529 49),(R Z7737 u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3250⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3619,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u23 Z1156 23),(R (R Z5349 u26 26) u90 90),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2025,Z6974,Z2025,Z2025⟩,Z2755⟩,⟨⟨Z341,Z3880,Z341,Z341⟩,⟨Z1419,Z5665,Z1419,Z1419⟩,⟨(R u43 Z2225 43),Z7406,(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z2882⟩,⟨⟨(R u109 Z660 109),(R (R Z4845 u8 8) u72 72),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1605,Z6074,Z1605,Z1605⟩,⟨(R u45 Z2334 45),(R Z7597 u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3099⟩,⟨⟨Z1002,(R (R Z4980 u26 26) u90 90),Z1002,Z1002⟩,⟨Z1867,(R Z6698 u64 64),Z1867,Z1867⟩,⟨(R u49 Z2578 49),(R Z7784 u94 94),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3301⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3696,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u22 Z1214 22),(R (R Z5596 u26 26) u90 90),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z2054,(R Z7007 u94 94),Z2054,Z2054⟩,Z2792⟩,⟨⟨(R u78 Z486 78),(R (R Z4745 u8 8) u72 72),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1459,Z5746,Z1459,Z1459⟩,⟨(R u43 Z2244 43),Z7432,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z2942⟩,⟨⟨Z750,(R (R Z4862 u8 8) u72 72),Z750,Z750⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z6346 u64 64),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7629 u64 64),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R u109 Z3141 109)⟩,⟨⟨Z1026,Z5042,Z1026,Z1026⟩,⟨(R u109 Z1918 109),Z6806,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2646,(R Z7817 u64 64),Z2646,Z2646⟩,Z3326⟩⟩,⟨⟨⟨Z175,Z3765,Z175,Z175⟩,⟨(R (R Z1301 u81 81) u90 90),(R (R Z5615 u26 26) u90 90),(R (R Z1301 u81 81) u90 90),(R (R Z1301 u81 81) u90 90)⟩,⟨Z2087,Z7097,Z2087,Z2087⟩,(R Z2836 u87 87)⟩,⟨⟨(R u107 Z551 107),(R (R Z4782 u8 8) u72 72),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1513 u94 94),Z5807,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2276 107),(R Z7478 u64 64),(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R Z2994 u90 90)⟩,⟨⟨Z883,(R (R Z4878 u8 8) u72 72),Z883,Z883⟩,⟨(R Z1754 u33 33),Z6442,(R Z1754 u33 33),(R Z1754 u33 33)⟩,⟨(R u49 Z2490 49),Z7663,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3195⟩,⟨⟨(R u23 (R u22 Z1045 22) 23),(R (R Z5244 u26 26) u90 90),(R u23 (R u22 Z1045 22) 23),(R u23 (R u22 Z1045 22) 23)⟩,⟨Z1967,(R Z6873 u64 64),Z1967,Z1967⟩,⟨Z2668,(R Z7852 u64 64),Z2668,Z2668⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3572,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u22 Z1110 22),Z5304,(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨Z1991,(R Z6958 u64 64),Z1991,Z1991⟩,(R u113 Z2720 113)⟩,⟨⟨(R u65 Z233 65),Z3860,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1397,(R (R Z5642 u26 26) u90 90),Z1397,Z1397⟩,⟨Z2201,(R Z7229 u94 94),Z2201,Z2201⟩,Z2869⟩,⟨⟨(R u80 Z609 80),(R (R (R (R Z4832 u8 8) u26 26) u72 72) u90 90),(R u80 Z609 80),(R u80 Z609 80)⟩,⟨(R u23 Z1583 23),Z5866,(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u109 Z2321 109),Z7572,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3052⟩,⟨⟨Z990,(R (R Z4899 u8 8) u72 72),Z990,Z990⟩,⟨(R u107 Z1830 107),(R Z6594 u94 94),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2549 113),Z7745,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3261⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3635,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u23 Z1161 23),Z5382,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2032,Z6980,Z2032,Z2032⟩,Z2771⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3884,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1430,Z5699,Z1430,Z1430⟩,⟨(R u107 Z2229 107),Z7417,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z2886⟩,⟨⟨(R u78 Z702 78),(R (R Z4849 u8 8) u72 72),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1617,Z6182,Z1617,Z1617⟩,⟨(R u109 Z2357 109),(R Z7601 u94 94),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3103⟩,⟨⟨Z1006,(R (R Z4984 u26 26) u90 90),Z1006,Z1006⟩,⟨Z1878,Z6719,Z1878,Z1878⟩,⟨(R u113 Z2603 113),(R Z7788 u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3305⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3719,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R (R Z1248 u72 72) u86 86) u87 87),(R (R Z5600 u26 26) u90 90),(R (R (R Z1248 u72 72) u86 86) u87 87),(R (R (R Z1248 u72 72) u86 86) u87 87)⟩,⟨Z2061,(R Z7015 u64 64),Z2061,Z2061⟩,(R u23 Z2806 23)⟩,⟨⟨(R u78 Z503 78),(R (R Z4749 u8 8) u72 72),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R Z1465 u90 90),Z5768,(R Z1465 u90 90),(R Z1465 u90 90)⟩,⟨(R u43 Z2248 43),Z7448,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z2957⟩,⟨⟨(R u80 Z758 80),(R (R Z4866 u8 8) u72 72),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1656,Z6404,Z1656,Z1656⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7644,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R u109 Z3150 109)⟩,⟨⟨Z1030,Z5197,Z1030,Z1030⟩,⟨(R u109 Z1931 109),(R Z6820 u94 94),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2650,(R Z7831 u64 64),Z2650,Z2650⟩,Z3352⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3794,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1360,(R (R Z5621 u26 26) u90 90),Z1360,Z1360⟩,⟨(R Z2097 u72 72),(R Z7109 u94 94),(R Z2097 u72 72),(R Z2097 u72 72)⟩,Z2841⟩,⟨⟨Z559,(R (R Z4789 u8 8) u72 72),Z559,Z559⟩,⟨(R Z1517 u94 94),Z5819,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2299 45),(R Z7488 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z2998 u90 90)⟩,⟨⟨(R (R Z932 u81 81) u86 86),(R (R Z4882 u8 8) u72 72),(R (R Z932 u81 81) u86 86),(R (R Z932 u81 81) u86 86)⟩,⟨Z1770,(R Z6460 u94 94),Z1770,Z1770⟩,⟨(R u113 Z2507 113),Z7675,(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R Z3207 u94 94)⟩,⟨⟨(R (R Z1093 u81 81) u86 86),Z5248,(R (R Z1093 u81 81) u86 86),(R (R Z1093 u81 81) u86 86)⟩,⟨Z1972,(R Z6908 u94 94),Z1972,Z1972⟩,Z2672,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3589,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u22 Z1114 22),Z5311,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1995,Z6963,Z1995,Z1995⟩,Z2734⟩,⟨⟨Z247,Z3864,Z247,Z247⟩,⟨Z1404,(R (R Z5646 u26 26) u90 90),Z1404,Z1404⟩,⟨Z2206,(R Z7261 u94 94),Z2206,Z2206⟩,Z2874⟩,⟨⟨(R u45 Z631 45),(R (R (R (R Z4836 u8 8) u26 26) u72 72) u90 90),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u23 Z1587 23),(R Z6026 u64 64),(R u23 Z1587 23),(R u23 Z1587 23)⟩,⟨(R u109 Z2325 109),Z7576,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3075 u64 64)⟩,⟨⟨Z994,(R (R Z4903 u8 8) u72 72),Z994,Z994⟩,⟨Z1847,Z6606,Z1847,Z1847⟩,⟨(R u113 Z2553 113),(R Z7765 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3292⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3656,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u23 Z1167 23),Z5414,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2044,Z6997,Z2044,Z2044⟩,Z2781⟩,⟨⟨(R u1 Z414 1),(R (R Z4735 u8 8) u72 72),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1437 u26 26),Z5720,(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u107 Z2234 107),(R Z7422 u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z2891⟩,⟨⟨(R u78 Z715 78),(R (R Z4854 u8 8) u72 72),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R Z1622 u87 87),Z6304,(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u109 Z2361 109),Z7608,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u45 Z3111 45)⟩,⟨⟨Z1016,(R (R Z4988 u26 26) u90 90),Z1016,Z1016⟩,⟨Z1883,Z6779,Z1883,Z1883⟩,⟨(R u113 Z2613 113),(R (R Z7793 u64 64) u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3311⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3756,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1252 u72 72) u87 87),(R (R Z5605 u26 26) u90 90),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨(R Z2072 u8 8),(R Z7030 u64 64),(R Z2072 u8 8),(R Z2072 u8 8)⟩,Z2816⟩,⟨⟨(R u43 Z522 43),(R (R Z4773 u8 8) u72 72),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1489,Z5791,Z1489,Z1489⟩,⟨(R u43 Z2252 43),(R Z7453 u94 94),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z2973⟩,⟨⟨(R u80 (R u78 Z806 78) 80),(R (R Z4870 u8 8) u72 72),(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨(R u80 Z1661 80),(R Z6416 u94 94),(R u80 Z1661 80),(R u80 Z1661 80)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7652 u94 94),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3176⟩,⟨⟨Z1034,(R (R Z5235 u26 26) u90 90),Z1034,Z1034⟩,⟨Z1949,Z6840,Z1949,Z1949⟩,⟨Z2654,(R Z7836 u64 64),Z2654,Z2654⟩,Z3375⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3816,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1381,(R (R Z5626 u26 26) u90 90),Z1381,Z1381⟩,⟨(R Z2101 u72 72),Z7131,(R Z2101 u72 72),(R Z2101 u72 72)⟩,Z2847⟩,⟨⟨(R Z588 u16 16),(R (R Z4793 u8 8) u72 72),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u22 Z1534 22),Z5839,(R u22 Z1534 22),(R u22 Z1534 22)⟩,⟨(R u45 Z2307 45),Z7502,(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u43 Z3011 43)⟩,⟨⟨(R u23 Z941 23),(R (R Z4886 u8 8) u72 72),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1775,Z6478,Z1775,Z1775⟩,⟨(R u113 Z2515 113),Z7682,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3211⟩,⟨⟨(R u22 Z1098 22),Z5265,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z1979,Z6933,Z1979,Z1979⟩,Z2677,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3615,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u23 Z1151 23),(R (R Z5343 u26 26) u90 90),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2018,Z6969,Z2018,Z2018⟩,(R u22 Z2749 22)⟩,⟨⟨(R (R Z296 u72 72) u86 86),Z3874,(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨Z1410,(R (R Z5651 u26 26) u90 90),Z1410,Z1410⟩,⟨(R u43 Z2221 43),(R Z7289 u64 64),(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z2878⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z4841 u8 8) u72 72),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1591,Z6054,Z1591,Z1591⟩,⟨Z2329,Z7589,Z2329,Z2329⟩,Z3080⟩,⟨⟨Z998,Z4936,Z998,Z998⟩,⟨Z1856,(R Z6669 u64 64),Z1856,Z1856⟩,⟨(R u113 Z2557 113),(R Z7778 u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3296⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3684,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u23 (R u22 Z1205 22) 23),(R (R Z5590 u26 26) u90 90),(R u23 (R u22 Z1205 22) 23),(R u23 (R u22 Z1205 22) 23)⟩,⟨Z2049,(R Z7002 u94 94),Z2049,Z2049⟩,(R Z2785 u86 86)⟩,⟨⟨Z455,(R (R Z4741 u8 8) u72 72),Z455,Z455⟩,⟨Z1448,Z5738,Z1448,Z1448⟩,⟨(R u107 Z2239 107),Z7428,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u113 Z2924 113)⟩,⟨⟨(R Z746 u16 16),(R (R Z4858 u8 8) u72 72),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1626,Z6326,Z1626,Z1626⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z7622 u64 64),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,(R u45 Z3121 45)⟩,⟨⟨Z1021,Z5013,Z1021,Z1021⟩,⟨Z1887,Z6788,Z1887,Z1887⟩,⟨Z2626,Z7798,Z2626,Z2626⟩,Z3316⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3761,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R (R Z1278 u17 17) u26 26),(R (R Z5610 u26 26) u90 90),(R (R Z1278 u17 17) u26 26),(R (R Z1278 u17 17) u26 26)⟩,⟨Z2080,Z7043,Z2080,Z2080⟩,Z2827⟩,⟨⟨(R u107 Z542 107),(R (R Z4777 u8 8) u72 72),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1506,Z5798,Z1506,Z1506⟩,⟨(R u107 Z2272 107),(R Z7459 u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z2984⟩,⟨⟨(R u80 (R u78 Z815 78) 80),(R (R Z4874 u8 8) u72 72),(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,⟨(R Z1673 u94 94),Z6428,(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u80 Z2479 80),(R Z7656 u94 94),(R u80 Z2479 80),(R u80 Z2479 80)⟩,(R Z3182 u64 64)⟩,⟨⟨Z1040,(R (R Z5240 u26 26) u90 90),Z1040,Z1040⟩,⟨Z1962,Z6856,Z1962,Z1962⟩,⟨Z2663,Z7843,Z2663,Z2663⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3830,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1387,(R (R Z5631 u26 26) u90 90),Z1387,Z1387⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7144 u64 64) u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2856⟩,⟨⟨(R u80 Z596 80),(R (R Z4797 u8 8) u72 72),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1575,Z5852,Z1575,Z1575⟩,⟨(R u45 Z2311 45),(R Z7531 u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u107 Z3031 107)⟩,⟨⟨Z972,(R (R Z4891 u8 8) u72 72),Z972,Z972⟩,⟨(R Z1781 u97 97),(R Z6492 u64 64),(R Z1781 u97 97),(R Z1781 u97 97)⟩,⟨(R u49 Z2525 49),(R (R Z7704 u64 64) u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3239⟩,⟨⟨(R u22 Z1102 22),Z5274,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1983,Z6938,Z1983,Z1983⟩,(R u49 Z2694 49),Z3498⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3557,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u22 Z1107 22),Z5290,(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z1988,(R Z6945 u64 64),Z1988,Z1988⟩,(R u113 Z2714 113)⟩,⟨⟨(R u65 Z227 65),Z3854,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1393,(R (R Z5638 u26 26) u90 90),Z1393,Z1393⟩,⟨Z2176,(R Z7218 u94 94),Z2176,Z2176⟩,(R Z2866 u64 64)⟩,⟨⟨(R u80 Z604 80),(R (R (R (R Z4829 u8 8) u26 26) u72 72) u90 90),(R u80 Z604 80),(R u80 Z604 80)⟩,⟨(R u23 Z1580 23),Z5862,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u109 Z2317 109),(R Z7569 u94 94),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u107 Z3042 107)⟩,⟨⟨(R Z986 u81 81),(R (R Z4896 u8 8) u72 72),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u107 Z1819 107),(R Z6580 u94 94),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2530 49),(R Z7738 u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3252⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3620,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u23 Z1157 23),(R (R Z5350 u26 26) u90 90),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z2026,Z6975,Z2026,Z2026⟩,Z2762⟩,⟨⟨Z344,Z3881,Z344,Z344⟩,⟨Z1420,Z5666,Z1420,Z1420⟩,⟨(R u107 Z2226 107),Z7411,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z2883⟩,⟨⟨(R u109 Z664 109),(R (R Z4846 u8 8) u72 72),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1610,Z6086,Z1610,Z1610⟩,⟨(R u45 Z2335 45),(R Z7598 u94 94),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3100⟩,⟨⟨Z1003,(R (R Z4981 u26 26) u90 90),Z1003,Z1003⟩,⟨Z1869,(R Z6700 u64 64),Z1869,Z1869⟩,⟨(R u49 Z2579 49),(R Z7785 u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3302⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3707,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u22 Z1216 22),(R (R Z5597 u26 26) u90 90),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2055,(R (R Z7008 u64 64) u94 94),Z2055,Z2055⟩,Z2795⟩,⟨⟨(R u78 Z492 78),(R (R Z4746 u8 8) u72 72),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R Z1460 u90 90),Z5755,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u43 Z2245 43),(R Z7433 u64 64),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z2946⟩,⟨⟨(R u80 Z752 80),(R (R Z4863 u8 8) u72 72),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z6348 u64 64),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7632 u64 64),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R u109 Z3143 109)⟩,⟨⟨Z1027,Z5044,Z1027,Z1027⟩,⟨(R u109 Z1924 109),Z6810,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2647,Z7819,Z2647,Z2647⟩,Z3327⟩⟩,⟨⟨⟨Z177,Z3767,Z177,Z177⟩,⟨(R (R Z1304 u81 81) u90 90),(R (R Z5616 u26 26) u90 90),(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨Z2089,(R Z7098 u94 94),Z2089,Z2089⟩,(R Z2837 u87 87)⟩,⟨⟨(R u107 Z554 107),(R (R Z4783 u8 8) u72 72),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1514 u94 94),Z5810,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u107 Z2277 107),Z7479,(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R Z2995 u90 90)⟩,⟨⟨(R (R Z907 u17 17) u26 26),(R (R Z4879 u8 8) u72 72),(R (R Z907 u17 17) u26 26),(R (R Z907 u17 17) u26 26)⟩,⟨(R Z1755 u33 33),(R Z6446 u64 64),(R Z1755 u33 33),(R Z1755 u33 33)⟩,⟨(R u49 Z2496 49),Z7669,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3198⟩,⟨⟨(R (R (R Z1089 u81 81) u86 86) u87 87),(R (R Z5245 u26 26) u90 90),(R (R (R Z1089 u81 81) u86 86) u87 87),(R (R (R Z1089 u81 81) u86 86) u87 87)⟩,⟨Z1968,(R Z6880 u64 64),Z1968,Z1968⟩,Z2669,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3575,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u22 Z1111 22),Z5305,(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z1992,Z6959,Z1992,Z1992⟩,(R u113 Z2725 113)⟩,⟨⟨(R u65 Z237 65),Z3861,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1398,(R (R Z5643 u26 26) u90 90),Z1398,Z1398⟩,⟨Z2202,Z7234,Z2202,Z2202⟩,Z2870⟩,⟨⟨(R u80 Z610 80),(R (R (R (R Z4833 u8 8) u26 26) u72 72) u90 90),(R u80 Z610 80),(R u80 Z610 80)⟩,⟨Z1584,Z5867,Z1584,Z1584⟩,⟨(R u109 Z2322 109),Z7573,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3067⟩,⟨⟨Z991,(R (R Z4900 u8 8) u72 72),Z991,Z991⟩,⟨(R Z1833 u97 97),(R (R Z6597 u64 64) u94 94),(R Z1833 u97 97),(R Z1833 u97 97)⟩,⟨(R u113 Z2550 113),Z7755,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3262⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3639,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u23 Z1163 23),Z5399,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2035,(R Z6981 u64 64),Z2035,Z2035⟩,Z2772⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z3885,(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨Z1431,Z5709,Z1431,Z1431⟩,⟨(R u107 Z2230 107),Z7418,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z2887⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R (R Z4850 u8 8) u72 72),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R Z1619 u87 87),Z6298,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u109 Z2358 109),(R Z7602 u94 94),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3104⟩,⟨⟨Z1007,(R (R Z4985 u26 26) u90 90),Z1007,Z1007⟩,⟨Z1879,Z6728,Z1879,Z1879⟩,⟨(R u113 Z2604 113),(R (R Z7790 u64 64) u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3306⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3722,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1249 u86 86) u87 87),(R (R Z5602 u26 26) u90 90),(R (R Z1249 u86 86) u87 87),(R (R Z1249 u86 86) u87 87)⟩,⟨Z2063,Z7018,Z2063,Z2063⟩,(R u23 Z2807 23)⟩,⟨⟨(R Z509 u90 90),(R (R Z4768 u8 8) u72 72),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1466,Z5771,Z1466,Z1466⟩,⟨(R u43 Z2249 43),Z7449,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z2958⟩,⟨⟨Z764,(R (R Z4867 u8 8) u72 72),Z764,Z764⟩,⟨(R u80 Z1657 80),Z6406,(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨Z2435,Z7647,Z2435,Z2435⟩,(R u109 Z3151 109)⟩,⟨⟨Z1031,Z5201,Z1031,Z1031⟩,⟨(R Z1939 u97 97),Z6824,(R Z1939 u97 97),(R Z1939 u97 97)⟩,⟨Z2651,(R Z7832 u64 64),Z2651,Z2651⟩,Z3357⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3799,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1361,(R (R Z5622 u26 26) u90 90),Z1361,Z1361⟩,⟨(R Z2098 u72 72),Z7115,(R Z2098 u72 72),(R Z2098 u72 72)⟩,Z2843⟩,⟨⟨Z565,(R (R Z4790 u8 8) u72 72),Z565,Z565⟩,⟨(R u22 Z1521 22),Z5828,(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u45 Z2300 45),(R Z7492 u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z2999⟩,⟨⟨(R (R Z933 u81 81) u90 90),(R (R Z4883 u8 8) u72 72),(R (R Z933 u81 81) u90 90),(R (R Z933 u81 81) u90 90)⟩,⟨Z1771,Z6462,Z1771,Z1771⟩,⟨(R u113 Z2508 113),(R Z7677 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R Z3208 u94 94)⟩,⟨⟨(R (R Z1094 u81 81) u87 87),Z5257,(R (R Z1094 u81 81) u87 87),(R (R Z1094 u81 81) u87 87)⟩,⟨Z1973,Z6913,Z1973,Z1973⟩,Z2673,Z3464⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3591,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u22 Z1115 22),(R (R Z5340 u26 26) u90 90),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z1996,Z6964,Z1996,Z1996⟩,Z2736⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3866,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1407,(R (R Z5647 u26 26) u90 90),Z1407,Z1407⟩,⟨(R u43 Z2212 43),(R (R Z7264 u64 64) u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2875⟩,⟨⟨(R u45 Z633 45),(R (R (R (R Z4837 u8 8) u26 26) u72 72) u90 90),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1588,Z6042,Z1588,Z1588⟩,⟨(R u109 Z2326 109),(R Z7577 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R Z3077 u64 64)⟩,⟨⟨Z995,(R (R Z4924 u26 26) u90 90),Z995,Z995⟩,⟨Z1849,Z6616,Z1849,Z1849⟩,⟨(R u113 Z2554 113),(R Z7772 u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3293⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3671,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u23 Z1170 23),(R (R Z5587 u26 26) u90 90),(R u23 Z1170 23),(R u23 Z1170 23)⟩,⟨Z2046,Z6998,Z2046,Z2046⟩,(R Z2782 u86 86)⟩,⟨⟨(R u65 Z434 65),(R (R (R (R Z4738 u8 8) u26 26) u72 72) u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1444,Z5724,Z1444,Z1444⟩,⟨(R u107 Z2235 107),Z7424,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z2892⟩,⟨⟨(R (R u78 Z722 78) u94 94),(R (R Z4855 u8 8) u72 72),(R (R u78 Z722 78) u94 94),(R (R u78 Z722 78) u94 94)⟩,⟨(R Z1623 u87 87),(R Z6314 u94 94),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7612,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,(R u45 Z3115 45)⟩,⟨⟨Z1017,(R (R Z4989 u26 26) u90 90),Z1017,Z1017⟩,⟨Z1884,Z6781,Z1884,Z1884⟩,⟨(R u113 Z2614 113),(R (R Z7795 u64 64) u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3313⟩⟩,⟨⟨⟨Z139,Z3758,Z139,Z139⟩,⟨Z1254,(R (R Z5606 u26 26) u90 90),Z1254,Z1254⟩,⟨Z2076,Z7032,Z2076,Z2076⟩,Z2818⟩,⟨⟨(R u43 Z525 43),(R (R Z4774 u8 8) u72 72),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1490,Z5792,Z1490,Z1490⟩,⟨(R u107 Z2269 107),(R Z7455 u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z2975⟩,⟨⟨(R u80 (R u78 Z807 78) 80),(R (R Z4871 u8 8) u72 72),(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨(R u80 Z1668 80),Z6418,(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7653 u94 94),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R Z3179 u64 64)⟩,⟨⟨Z1035,(R (R Z5236 u26 26) u90 90),Z1035,Z1035⟩,⟨Z1955,(R Z6851 u94 94),Z1955,Z1955⟩,⟨Z2659,Z7837,Z2659,Z2659⟩,Z3380⟩⟩,⟨⟨⟨(R Z193 u72 72),Z3818,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1382,(R (R Z5627 u26 26) u90 90),Z1382,Z1382⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7132,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2850⟩,⟨⟨(R Z590 u16 16),(R (R Z4794 u8 8) u72 72),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1572,Z5840,Z1572,Z1572⟩,⟨(R u45 Z2308 45),(R Z7503 u94 94),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u43 Z3016 43)⟩,⟨⟨(R Z960 u17 17),(R (R Z4887 u8 8) u72 72),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R Z1778 u97 97),Z6480,(R Z1778 u97 97),(R Z1778 u97 97)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z7683,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u22 Z1099 22),Z5267,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1980,Z6934,Z1980,Z1980⟩,Z2679,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3616,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u23 Z1152 23),(R (R Z5344 u26 26) u90 90),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2020,(R Z6970 u64 64),Z2020,Z2020⟩,(R u22 Z2750 22)⟩,⟨⟨Z300,Z3875,Z300,Z300⟩,⟨Z1411,(R (R Z5652 u26 26) u90 90),Z1411,Z1411⟩,⟨(R u43 Z2222 43),(R Z7291 u64 64),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2879⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z4842 u8 8) u72 72),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u23 Z1592 23),Z6056,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u45 Z2330 45),Z7592,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3087⟩,⟨⟨Z999,(R (R Z4939 u26 26) u90 90),Z999,Z999⟩,⟨Z1858,(R Z6672 u64 64),Z1858,Z1858⟩,⟨(R u113 Z2558 113),(R (R Z7781 u64 64) u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3297⟩⟩,⟨⟨⟨Z88,Z3688,Z88,Z88⟩,⟨(R u23 Z1206 23),(R (R Z5592 u26 26) u90 90),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z2050,(R Z7003 u94 94),Z2050,Z2050⟩,(R Z2786 u86 86)⟩,⟨⟨Z459,(R (R Z4742 u8 8) u72 72),Z459,Z459⟩,⟨Z1449,Z5743,Z1449,Z1449⟩,⟨(R u107 Z2240 107),Z7429,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z747 u16 16),(R (R Z4859 u8 8) u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1630,Z6328,Z1630,Z1630⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7623,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R u109 Z3134 109)⟩,⟨⟨Z1022,Z5018,Z1022,Z1022⟩,⟨Z1888,Z6789,Z1888,Z1888⟩,⟨Z2628,Z7803,Z2628,Z2628⟩,Z3317⟩⟩,⟨⟨⟨Z165,Z3762,Z165,Z165⟩,⟨(R (R Z1279 u17 17) u26 26),(R (R Z5611 u26 26) u90 90),(R (R Z1279 u17 17) u26 26),(R (R Z1279 u17 17) u26 26)⟩,⟨Z2081,Z7085,Z2081,Z2081⟩,Z2830⟩,⟨⟨(R u107 Z545 107),(R (R Z4779 u8 8) u72 72),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1507,Z5802,Z1507,Z1507⟩,⟨(R u107 Z2273 107),(R (R Z7460 u64 64) u94 94),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z2986⟩,⟨⟨(R u80 (R u78 Z816 78) 80),(R (R Z4875 u8 8) u72 72),(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,⟨Z1731,Z6430,Z1731,Z1731⟩,⟨(R u80 Z2480 80),(R Z7657 u94 94),(R u80 Z2480 80),(R u80 Z2480 80)⟩,(R Z3184 u64 64)⟩,⟨⟨Z1041,(R (R Z5241 u26 26) u90 90),Z1041,Z1041⟩,⟨Z1964,Z6857,Z1964,Z1964⟩,⟨Z2664,(R Z7845 u64 64),Z2664,Z2664⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3831,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1388,(R (R Z5632 u26 26) u90 90),Z1388,Z1388⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7151 u64 64),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2859⟩,⟨⟨(R u80 Z597 80),(R (R Z4798 u8 8) u72 72),(R u80 Z597 80),(R u80 Z597 80)⟩,⟨Z1576,Z5854,Z1576,Z1576⟩,⟨(R u45 Z2312 45),(R Z7535 u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u107 Z3033 107)⟩,⟨⟨Z982,(R (R Z4892 u8 8) u72 72),Z982,Z982⟩,⟨(R Z1782 u97 97),Z6546,(R Z1782 u97 97),(R Z1782 u97 97)⟩,⟨(R u49 Z2526 49),(R Z7729 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3241⟩,⟨⟨(R u22 Z1103 22),Z5275,(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z1984,Z6940,Z1984,Z1984⟩,Z2705,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3559,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u22 Z1108 22),Z5298,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1989,Z6946,Z1989,Z1989⟩,(R u113 Z2718 113)⟩,⟨⟨(R u65 Z231 65),Z3858,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1394,(R (R Z5639 u26 26) u90 90),Z1394,Z1394⟩,⟨Z2177,Z7219,Z2177,Z2177⟩,Z2867⟩,⟨⟨Z605,(R (R (R (R Z4830 u8 8) u26 26) u72 72) u90 90),Z605,Z605⟩,⟨(R u23 Z1581 23),Z5864,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u109 Z2319 109),Z7570,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u107 Z3044 107)⟩,⟨⟨(R (R Z988 u81 81) u87 87),(R (R Z4897 u8 8) u72 72),(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,⟨(R u107 Z1827 107),(R Z6586 u94 94),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2531 49),(R Z7739 u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3258⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3632,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u23 Z1158 23),(R (R Z5351 u26 26) u90 90),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2028,Z6977,Z2028,Z2028⟩,Z2763⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z3882,(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨Z1421,Z5671,Z1421,Z1421⟩,⟨(R u107 Z2227 107),(R Z7414 u94 94),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z2884⟩,⟨⟨(R u80 (R u78 Z698 78) 80),(R (R Z4847 u8 8) u72 72),(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨Z1611,(R Z6100 u64 64),Z1611,Z1611⟩,⟨(R u45 Z2337 45),(R Z7599 u94 94),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3101⟩,⟨⟨Z1004,(R (R Z4982 u26 26) u90 90),Z1004,Z1004⟩,⟨Z1873,(R Z6710 u64 64),Z1873,Z1873⟩,⟨(R u49 Z2591 49),(R (R Z7786 u64 64) u94 94),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3303⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3708,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1219,(R (R Z5598 u26 26) u90 90),Z1219,Z1219⟩,⟨Z2057,Z7012,Z2057,Z2057⟩,(R u23 Z2796 23)⟩,⟨⟨(R u78 Z496 78),(R (R Z4747 u8 8) u72 72),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R Z1462 u90 90),Z5758,(R Z1462 u90 90),(R Z1462 u90 90)⟩,⟨(R u43 Z2246 43),(R Z7444 u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z2947⟩,⟨⟨(R u80 Z753 80),(R (R Z4864 u8 8) u72 72),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R (R Z1650 u16 16) u64 64),Z6350,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7639,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R u109 Z3145 109)⟩,⟨⟨Z1028,Z5048,Z1028,Z1028⟩,⟨(R u109 Z1925 109),(R Z6817 u64 64),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2648,(R Z7822 u64 64),Z2648,Z2648⟩,Z3339⟩⟩,⟨⟨⟨Z183,Z3771,Z183,Z183⟩,⟨(R (R Z1305 u81 81) u90 90),(R (R Z5618 u26 26) u90 90),(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,⟨Z2092,Z7101,Z2092,Z2092⟩,(R Z2838 u87 87)⟩,⟨⟨(R u107 Z557 107),(R (R (R (R Z4786 u8 8) u26 26) u72 72) u90 90),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1515 u94 94),Z5816,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 Z2278 107),(R Z7482 u64 64),(R u107 Z2278 107),(R u107 Z2278 107)⟩,(R Z2996 u90 90)⟩,⟨⟨(R (R (R Z930 u81 81) u86 86) u90 90),(R (R Z4880 u8 8) u72 72),(R (R (R Z930 u81 81) u86 86) u90 90),(R (R (R Z930 u81 81) u86 86) u90 90)⟩,⟨Z1768,(R Z6448 u64 64),Z1768,Z1768⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z7673,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3205⟩,⟨⟨(R (R (R Z1090 u81 81) u86 86) u87 87),(R (R Z5246 u26 26) u90 90),(R (R (R Z1090 u81 81) u86 86) u87 87),(R (R (R Z1090 u81 81) u86 86) u87 87)⟩,⟨Z1969,Z6904,Z1969,Z1969⟩,Z2670,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3578,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u22 Z1112 22),Z5306,(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z1993,Z6961,Z1993,Z1993⟩,(R u113 Z2726 113)⟩,⟨⟨(R u65 Z239 65),Z3862,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1399,(R (R Z5644 u26 26) u90 90),Z1399,Z1399⟩,⟨Z2203,(R Z7248 u94 94),Z2203,Z2203⟩,Z2872⟩,⟨⟨Z615,(R (R (R (R Z4834 u8 8) u26 26) u72 72) u90 90),Z615,Z615⟩,⟨Z1585,Z5868,Z1585,Z1585⟩,⟨(R u109 Z2323 109),Z7574,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3073 u64 64)⟩,⟨⟨Z992,(R (R Z4901 u8 8) u72 72),Z992,Z992⟩,⟨Z1837,(R (R Z6598 u64 64) u94 94),Z1837,Z1837⟩,⟨(R u113 Z2551 113),(R Z7758 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3263⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3641,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u23 Z1164 23),Z5401,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2038,Z6988,Z2038,Z2038⟩,Z2774⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z3886,(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨Z1432,Z5714,Z1432,Z1432⟩,⟨(R u107 Z2232 107),Z7419,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z2888⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R (R Z4851 u8 8) u72 72),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R Z1620 u87 87),Z6300,(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z7603 u94 94),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3105⟩,⟨⟨Z1008,(R (R Z4986 u26 26) u90 90),Z1008,Z1008⟩,⟨Z1880,(R Z6730 u64 64),Z1880,Z1880⟩,⟨(R u113 Z2605 113),(R Z7791 u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3307⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3733,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R (R Z1250 u72 72) u86 86) u87 87),(R (R Z5603 u26 26) u90 90),(R (R (R Z1250 u72 72) u86 86) u87 87),(R (R (R Z1250 u72 72) u86 86) u87 87)⟩,⟨Z2066,(R Z7021 u64 64),Z2066,Z2066⟩,Z2808⟩,⟨⟨Z512,(R (R (R (R Z4771 u8 8) u26 26) u72 72) u90 90),Z512,Z512⟩,⟨Z1467,Z5776,Z1467,Z1467⟩,⟨(R u43 Z2250 43),Z7451,(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R Z2970 u26 26)⟩,⟨⟨Z776,(R (R Z4868 u8 8) u72 72),Z776,Z776⟩,⟨(R u80 Z1659 80),Z6410,(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R Z2456 u64 64),Z7648,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3153⟩,⟨⟨Z1032,Z5204,Z1032,Z1032⟩,⟨Z1943,Z6825,Z1943,Z1943⟩,⟨Z2652,Z7833,Z2652,Z2652⟩,Z3359⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3800,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1362,(R (R Z5623 u26 26) u90 90),Z1362,Z1362⟩,⟨(R Z2099 u72 72),(R Z7117 u64 64),(R Z2099 u72 72),(R Z2099 u72 72)⟩,Z2844⟩,⟨⟨Z579,(R (R Z4791 u8 8) u72 72),Z579,Z579⟩,⟨Z1523,Z5830,Z1523,Z1523⟩,⟨(R u45 Z2301 45),Z7493,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u43 Z3005 43)⟩,⟨⟨(R (R (R Z934 u81 81) u86 86) u90 90),(R (R Z4884 u8 8) u72 72),(R (R (R Z934 u81 81) u86 86) u90 90),(R (R (R Z934 u81 81) u86 86) u90 90)⟩,⟨Z1772,Z6470,Z1772,Z1772⟩,⟨(R u113 Z2511 113),Z7678,(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R Z3209 u94 94)⟩,⟨⟨(R u22 Z1096 22),Z5258,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1975,Z6914,Z1975,Z1975⟩,Z2674,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3613,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u23 Z1149 23),(R (R Z5341 u26 26) u90 90),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2006,Z6966,Z2006,Z2006⟩,Z2742⟩,⟨⟨(R u78 Z282 78),Z3868,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1408,(R (R Z5649 u26 26) u90 90),Z1408,Z1408⟩,⟨(R u43 Z2213 43),(R Z7282 u64 64),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2876⟩,⟨⟨(R u45 Z634 45),(R (R Z4838 u8 8) u72 72),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u23 Z1589 23),Z6044,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u109 Z2327 109),Z7580,(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R Z3078 u64 64)⟩,⟨⟨Z996,Z4926,Z996,Z996⟩,⟨Z1850,Z6630,Z1850,Z1850⟩,⟨(R u113 Z2555 113),(R (R Z7775 u64 64) u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3294⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3672,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1201,(R (R Z5588 u26 26) u90 90),Z1201,Z1201⟩,⟨Z2047,(R Z7000 u64 64),Z2047,Z2047⟩,(R Z2783 u86 86)⟩,⟨⟨(R u65 Z440 65),(R (R Z4739 u8 8) u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1446,Z5727,Z1446,Z1446⟩,⟨(R u107 Z2236 107),(R Z7425 u94 94),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u49 Z2902 49)⟩,⟨⟨Z724,(R (R Z4856 u8 8) u72 72),Z724,Z724⟩,⟨(R Z1624 u87 87),(R Z6316 u94 94),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u109 Z2363 109),(R Z7617 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u45 Z3117 45)⟩,⟨⟨Z1018,(R (R Z4990 u26 26) u90 90),Z1018,Z1018⟩,⟨Z1885,Z6783,Z1885,Z1885⟩,⟨(R u113 Z2616 113),(R (R Z7796 u64 64) u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3314⟩⟩,⟨⟨⟨Z141,Z3759,Z141,Z141⟩,⟨(R (R Z1275 u17 17) u26 26),(R (R Z5607 u26 26) u90 90),(R (R Z1275 u17 17) u26 26),(R (R Z1275 u17 17) u26 26)⟩,⟨Z2077,(R Z7033 u64 64),Z2077,Z2077⟩,Z2819⟩,⟨⟨(R u43 Z530 43),(R (R Z4775 u8 8) u72 72),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1503,Z5796,Z1503,Z1503⟩,⟨(R u107 Z2270 107),(R Z7456 u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z2978⟩,⟨⟨(R u80 Z809 80),(R (R Z4872 u8 8) u72 72),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u80 Z1670 80),Z6422,(R u80 Z1670 80),(R u80 Z1670 80)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7654 u94 94),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R Z3180 u64 64)⟩,⟨⟨Z1037,(R (R Z5238 u26 26) u90 90),Z1037,Z1037⟩,⟨Z1956,(R Z6852 u94 94),Z1956,Z1956⟩,⟨Z2661,(R Z7839 u64 64),Z2661,Z2661⟩,Z3412⟩⟩,⟨⟨⟨Z194,Z3826,Z194,Z194⟩,⟨Z1383,(R (R Z5629 u26 26) u90 90),Z1383,Z1383⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z7136 u64 64),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,Z2852⟩,⟨⟨(R Z591 u16 16),(R (R Z4795 u8 8) u72 72),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1573,Z5842,Z1573,Z1573⟩,⟨(R u45 Z2309 45),Z7507,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u43 Z3018 43)⟩,⟨⟨Z970,(R (R Z4888 u8 8) u72 72),Z970,Z970⟩,⟨(R Z1779 u97 97),Z6486,(R Z1779 u97 97),(R Z1779 u97 97)⟩,⟨(R u49 Z2523 49),(R Z7684 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u22 Z1100 22),Z5271,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1981,Z6936,Z1981,Z1981⟩,Z2680,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3617,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u23 Z1154 23),(R (R Z5347 u26 26) u90 90),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2021,Z6972,Z2021,Z2021⟩,Z2751⟩,⟨⟨(R u23 Z317 23),Z3878,(R u23 Z317 23),(R u23 Z317 23)⟩,⟨Z1413,Z5653,Z1413,Z1413⟩,⟨(R u43 Z2223 43),Z7399,(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z2880⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z4843 u8 8) u72 72),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1599,(R Z6066 u94 94),Z1599,Z1599⟩,⟨(R u45 Z2331 45),Z7593,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3090⟩,⟨⟨Z1000,Z4946,Z1000,Z1000⟩,⟨Z1859,(R Z6686 u64 64),Z1859,Z1859⟩,⟨Z2574,(R Z7782 u94 94),Z2574,Z2574⟩,Z3298⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3690,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u23 Z1210 23),(R (R Z5593 u26 26) u90 90),(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨Z2051,(R Z7004 u94 94),Z2051,Z2051⟩,Z2787⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R (R Z4743 u8 8) u72 72),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1456,Z5744,Z1456,Z1456⟩,⟨(R u107 Z2241 107),Z7430,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z748 u16 16),(R (R Z4860 u8 8) u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1646 u16 16),Z6334,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7626 u64 64),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R u109 Z3137 109)⟩,⟨⟨Z1024,Z5024,Z1024,Z1024⟩,⟨Z1889,Z6794,Z1889,Z1889⟩,⟨Z2636,(R Z7807 u64 64),Z2636,Z2636⟩,Z3324⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3763,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1292,(R (R Z5612 u26 26) u90 90),Z1292,Z1292⟩,⟨Z2083,(R Z7086 u94 94),Z2083,Z2083⟩,Z2834⟩,⟨⟨(R u107 Z547 107),(R (R Z4780 u8 8) u72 72),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1509,Z5803,Z1509,Z1509⟩,⟨(R u107 Z2274 107),Z7464,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z2989⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R (R Z4876 u8 8) u72 72),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨Z1742,Z6434,Z1742,Z1742⟩,⟨(R u80 Z2481 80),(R Z7658 u94 94),(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3186⟩,⟨⟨Z1042,(R (R Z5242 u26 26) u90 90),Z1042,Z1042⟩,⟨Z1965,Z6858,Z1965,Z1965⟩,⟨Z2665,(R Z7848 u64 64),Z2665,Z2665⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3842,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1389,(R (R Z5633 u26 26) u90 90),Z1389,Z1389⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7162 u64 64),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R Z2861 u64 64)⟩,⟨⟨Z599,(R (R (R (R Z4826 u8 8) u26 26) u72 72) u90 90),Z599,Z599⟩,⟨(R u23 Z1577 23),Z5856,(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u109 Z2314 109),(R (R Z7538 u64 64) u94 94),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u107 Z3035 107)⟩,⟨⟨(R (R Z983 u81 81) u87 87),(R (R Z4893 u8 8) u72 72),(R (R Z983 u81 81) u87 87),(R (R Z983 u81 81) u87 87)⟩,⟨(R u43 Z1789 43),(R Z6570 u94 94),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2527 49),(R Z7733 u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3244⟩,⟨⟨(R u22 Z1104 22),Z5276,(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1985,Z6941,Z1985,Z1985⟩,(R u113 Z2708 113),Z3506⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3560,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u22 Z1109 22),Z5303,(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨Z1990,Z6951,Z1990,Z1990⟩,(R u113 Z2719 113)⟩,⟨⟨(R u65 Z232 65),Z3859,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1395,(R (R Z5640 u26 26) u90 90),Z1395,Z1395⟩,⟨Z2178,(R Z7226 u64 64),Z2178,Z2178⟩,Z2868⟩,⟨⟨(R u80 Z608 80),(R (R (R (R Z4831 u8 8) u26 26) u72 72) u90 90),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1582,Z5865,Z1582,Z1582⟩,⟨(R u109 Z2320 109),Z7571,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u107 Z3045 107)⟩,⟨⟨Z989,(R (R Z4898 u8 8) u72 72),Z989,Z989⟩,⟨(R u107 Z1828 107),(R Z6588 u94 94),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2532 49),(R (R Z7740 u64 64) u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3260⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3633,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u23 Z1160 23),Z5372,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2029,Z6978,Z2029,Z2029⟩,Z2768⟩,⟨⟨(R Z348 u72 72),Z3883,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1423,Z5682,Z1423,Z1423⟩,⟨(R u107 Z2228 107),Z7415,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z2885⟩,⟨⟨(R u80 (R u78 Z699 78) 80),(R (R Z4848 u8 8) u72 72),(R u80 (R u78 Z699 78) 80),(R u80 (R u78 Z699 78) 80)⟩,⟨Z1614,Z6118,Z1614,Z1614⟩,⟨(R u109 Z2356 109),(R Z7600 u94 94),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3102⟩,⟨⟨Z1005,(R (R Z4983 u26 26) u90 90),Z1005,Z1005⟩,⟨Z1875,Z6718,Z1875,Z1875⟩,⟨(R u113 Z2602 113),(R Z7787 u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3304⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3716,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1245,(R (R Z5599 u26 26) u90 90),Z1245,Z1245⟩,⟨Z2060,Z7013,Z2060,Z2060⟩,(R u23 Z2797 23)⟩,⟨⟨(R u78 Z498 78),(R (R Z4748 u8 8) u72 72),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R Z1463 u90 90),Z5767,(R Z1463 u90 90),(R Z1463 u90 90)⟩,⟨(R u43 Z2247 43),Z7445,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z2952⟩,⟨⟨(R u80 Z756 80),(R (R Z4865 u8 8) u72 72),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R (R Z1651 u16 16) u64 64),Z6402,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7643 u94 94),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R u109 Z3147 109)⟩,⟨⟨Z1029,(R (R Z5195 u26 26) u90 90),Z1029,Z1029⟩,⟨(R u109 Z1930 109),Z6819,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2649,(R Z7829 u64 64),Z2649,Z2649⟩,Z3351⟩⟩,⟨⟨⟨Z187,Z3773,Z187,Z187⟩,⟨(R Z1306 u81 81),(R (R Z5620 u26 26) u90 90),(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨Z2096,Z7108,Z2096,Z2096⟩,Z2840⟩,⟨⟨(R u107 Z558 107),(R (R Z4788 u8 8) u72 72),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1516 u94 94),Z5818,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2298 45),(R Z7485 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R Z2997 u90 90)⟩,⟨⟨(R (R (R Z931 u81 81) u86 86) u90 90),(R (R Z4881 u8 8) u72 72),(R (R (R Z931 u81 81) u86 86) u90 90),(R (R (R Z931 u81 81) u86 86) u90 90)⟩,⟨Z1769,(R Z6458 u94 94),Z1769,Z1769⟩,⟨(R u113 Z2506 113),Z7674,(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R Z3206 u94 94)⟩,⟨⟨(R (R (R Z1091 u81 81) u86 86) u87 87),Z5247,(R (R (R Z1091 u81 81) u86 86) u87 87),(R (R (R Z1091 u81 81) u86 86) u87 87)⟩,⟨Z1970,Z6905,Z1970,Z1970⟩,Z2671,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3581,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u22 Z1113 22),Z5310,(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z1994,(R Z6962 u94 94),Z1994,Z1994⟩,Z2731⟩,⟨⟨Z244,Z3863,Z244,Z244⟩,⟨Z1403,(R (R Z5645 u26 26) u90 90),Z1403,Z1403⟩,⟨Z2204,(R Z7259 u94 94),Z2204,Z2204⟩,Z2873⟩,⟨⟨Z618,(R (R (R (R Z4835 u8 8) u26 26) u72 72) u90 90),Z618,Z618⟩,⟨(R u23 Z1586 23),Z5978,(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u109 Z2324 109),Z7575,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R Z3074 u64 64)⟩,⟨⟨Z993,(R (R Z4902 u8 8) u72 72),Z993,Z993⟩,⟨Z1843,(R (R Z6600 u64 64) u94 94),Z1843,Z1843⟩,⟨(R u113 Z2552 113),Z7764,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3291⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3654,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u23 Z1165 23),Z5402,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2043,(R Z6992 u94 94),Z2043,Z2043⟩,Z2777⟩,⟨⟨Z406,(R (R Z4734 u8 8) u72 72),Z406,Z406⟩,⟨Z1433,Z5715,Z1433,Z1433⟩,⟨(R u107 Z2233 107),Z7420,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z2890⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R (R Z4852 u8 8) u72 72),(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨Z1621,Z6302,Z1621,Z1621⟩,⟨(R u109 Z2360 109),(R (R Z7604 u64 64) u94 94),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u45 Z3108 45)⟩,⟨⟨Z1009,(R (R Z4987 u26 26) u90 90),Z1009,Z1009⟩,⟨Z1882,Z6738,Z1882,Z1882⟩,⟨(R u113 Z2612 113),(R Z7792 u94 94),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3308⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3735,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R (R Z1251 u72 72) u86 86) u87 87),(R (R Z5604 u26 26) u90 90),(R (R (R Z1251 u72 72) u86 86) u87 87),(R (R (R Z1251 u72 72) u86 86) u87 87)⟩,⟨(R Z2071 u8 8),Z7023,(R Z2071 u8 8),(R Z2071 u8 8)⟩,Z2815⟩,⟨⟨(R u43 Z519 43),(R (R Z4772 u8 8) u72 72),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1468,Z5789,Z1468,Z1468⟩,⟨(R u43 Z2251 43),(R Z7452 u64 64),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R Z2971 u26 26)⟩,⟨⟨(R u80 (R u78 Z804 78) 80),(R (R Z4869 u8 8) u72 72),(R u80 (R u78 Z804 78) 80),(R u80 (R u78 Z804 78) 80)⟩,⟨Z1660,(R Z6414 u94 94),Z1660,Z1660⟩,⟨(R Z2457 u16 16),(R Z7651 u64 64),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3158⟩,⟨⟨Z1033,Z5207,Z1033,Z1033⟩,⟨Z1944,(R Z6839 u94 94),Z1944,Z1944⟩,⟨Z2653,Z7834,Z2653,Z2653⟩,Z3373⟩⟩,⟨⟨⟨Z191,Z3801,Z191,Z191⟩,⟨Z1365,(R (R Z5624 u26 26) u90 90),Z1365,Z1365⟩,⟨(R Z2100 u72 72),Z7130,(R Z2100 u72 72),(R Z2100 u72 72)⟩,Z2846⟩,⟨⟨(R Z586 u16 16),(R (R Z4792 u8 8) u72 72),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u22 Z1528 22),Z5831,(R u22 Z1528 22),(R u22 Z1528 22)⟩,⟨(R u45 Z2306 45),(R Z7500 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u43 Z3009 43)⟩,⟨⟨Z936,(R (R Z4885 u8 8) u72 72),Z936,Z936⟩,⟨Z1774,Z6472,Z1774,Z1774⟩,⟨(R u113 Z2512 113),Z7679,(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R Z3210 u94 94)⟩,⟨⟨(R u22 Z1097 22),Z5263,(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z1976,(R Z6916 u64 64),Z1976,Z1976⟩,Z2676,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3614,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u23 Z1150 23),(R (R Z5342 u26 26) u90 90),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2017,Z6967,Z2017,Z2017⟩,Z2748⟩,⟨⟨(R u78 Z291 78),Z3873,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1409,(R (R Z5650 u26 26) u90 90),Z1409,Z1409⟩,⟨(R u43 Z2214 43),(R Z7286 u64 64),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z2877⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z4839 u8 8) u72 72),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u23 Z1590 23),Z6050,(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u109 Z2328 109),(R Z7588 u94 94),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3079⟩,⟨⟨Z997,Z4929,Z997,Z997⟩,⟨Z1853,Z6638,Z1853,Z1853⟩,⟨(R u113 Z2556 113),(R Z7776 u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3295⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3680,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u23 (R u22 Z1203 22) 23),(R (R Z5589 u26 26) u90 90),(R u23 (R u22 Z1203 22) 23),(R u23 (R u22 Z1203 22) 23)⟩,⟨Z2048,(R Z7001 u94 94),Z2048,Z2048⟩,(R Z2784 u86 86)⟩,⟨⟨(R u65 Z446 65),(R (R Z4740 u8 8) u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1447,Z5737,Z1447,Z1447⟩,⟨(R u107 Z2238 107),Z7426,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u113 Z2921 113)⟩,⟨⟨Z738,(R (R Z4857 u8 8) u72 72),Z738,Z738⟩,⟨Z1625,Z6320,Z1625,Z1625⟩,⟨(R u109 (R u78 Z2364 78) 109),Z7619,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,(R u45 Z3119 45)⟩,⟨⟨Z1019,Z5011,Z1019,Z1019⟩,⟨Z1886,(R Z6784 u94 94),Z1886,Z1886⟩,⟨(R u113 Z2617 113),Z7797,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3315⟩⟩,⟨⟨⟨Z161,Z3760,Z161,Z161⟩,⟨(R (R Z1276 u17 17) u26 26),(R (R Z5608 u26 26) u90 90),(R (R Z1276 u17 17) u26 26),(R (R Z1276 u17 17) u26 26)⟩,⟨Z2078,(R Z7036 u64 64),Z2078,Z2078⟩,Z2821⟩,⟨⟨(R u43 Z531 43),(R (R Z4776 u8 8) u72 72),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1505,Z5797,Z1505,Z1505⟩,⟨(R u107 Z2271 107),(R Z7457 u94 94),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z2983⟩,⟨⟨(R u80 Z813 80),(R (R Z4873 u8 8) u72 72),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u80 Z1671 80),Z6426,(R u80 Z1671 80),(R u80 Z1671 80)⟩,⟨(R u80 Z2476 80),(R Z7655 u94 94),(R u80 Z2476 80),(R u80 Z2476 80)⟩,(R Z3181 u64 64)⟩,⟨⟨Z1039,(R (R Z5239 u26 26) u90 90),Z1039,Z1039⟩,⟨Z1959,(R (R Z6855 u64 64) u94 94),Z1959,Z1959⟩,⟨Z2662,(R Z7842 u64 64),Z2662,Z2662⟩,Z3418⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3829,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1385,(R (R Z5630 u26 26) u90 90),Z1385,Z1385⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z7141 u94 94),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,Z2853⟩,⟨⟨(R u80 Z592 80),(R (R Z4796 u8 8) u72 72),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R u23 Z1574 23),Z5843,(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u45 Z2310 45),Z7526,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u107 Z3028 107)⟩,⟨⟨Z971,(R (R Z4890 u8 8) u72 72),Z971,Z971⟩,⟨(R Z1780 u97 97),(R Z6490 u64 64),(R Z1780 u97 97),(R Z1780 u97 97)⟩,⟨(R u49 Z2524 49),(R Z7686 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u22 Z1101 22),Z5272,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1982,(R Z6937 u94 94),Z1982,Z1982⟩,(R u49 Z2682 49),Z3496⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3618,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u23 Z1155 23),(R (R Z5348 u26 26) u90 90),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2022,(R Z6973 u94 94),Z2022,Z2022⟩,(R u22 Z2754 22)⟩,⟨⟨(R u23 Z320 23),Z3879,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1418,Z5662,Z1418,Z1418⟩,⟨(R u43 Z2224 43),Z7401,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z2881⟩,⟨⟨(R u109 Z657 109),(R (R Z4844 u8 8) u72 72),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1602,(R Z6068 u94 94),Z1602,Z1602⟩,⟨(R u45 Z2332 45),(R Z7596 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3098⟩,⟨⟨Z1001,(R (R Z4979 u26 26) u90 90),Z1001,Z1001⟩,⟨Z1861,Z6694,Z1861,Z1861⟩,⟨(R u49 Z2576 49),(R Z7783 u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3299⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3694,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u22 Z1212 22),(R (R Z5595 u26 26) u90 90),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2052,(R Z7005 u94 94),Z2052,Z2052⟩,(R u23 Z2791 23)⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R Z4744 u8 8) u72 72),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1457,Z5745,Z1457,Z1457⟩,⟨(R u43 Z2243 43),Z7431,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u113 Z2937 113)⟩,⟨⟨(R Z749 u16 16),(R (R Z4861 u8 8) u72 72),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1647 u64 64),Z6336,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7628,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R u109 Z3139 109)⟩,⟨⟨Z1025,Z5031,Z1025,Z1025⟩,⟨(R u45 Z1892 45),Z6801,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2645,(R Z7814 u64 64),Z2645,Z2645⟩,Z3325⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3764,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1293,(R (R Z5614 u26 26) u90 90),Z1293,Z1293⟩,⟨Z2086,(R Z7094 u64 64),Z2086,Z2086⟩,(R Z2835 u87 87)⟩,⟨⟨(R u107 Z548 107),(R (R Z4781 u8 8) u72 72),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1510,Z5804,Z1510,Z1510⟩,⟨(R u107 Z2275 107),Z7475,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z2993⟩,⟨⟨(R u80 (R Z828 u72 72) 80),(R (R Z4877 u8 8) u72 72),(R u80 (R Z828 u72 72) 80),(R u80 (R Z828 u72 72) 80)⟩,⟨Z1749,Z6438,Z1749,Z1749⟩,⟨Z2482,(R (R Z7659 u64 64) u94 94),Z2482,Z2482⟩,Z3189⟩,⟨⟨(R u23 (R u22 Z1044 22) 23),(R (R Z5243 u26 26) u90 90),(R u23 (R u22 Z1044 22) 23),(R u23 (R u22 Z1044 22) 23)⟩,⟨Z1966,(R Z6868 u64 64),Z1966,Z1966⟩,⟨Z2667,(R Z7851 u64 64),Z2667,Z2667⟩,Z3436⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3843,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1391,(R (R Z5635 u26 26) u90 90),Z1391,Z1391⟩,⟨Z2155,Z7198,Z2155,Z2155⟩,(R Z2864 u64 64)⟩,⟨⟨(R u80 Z602 80),(R (R (R (R Z4827 u8 8) u26 26) u72 72) u90 90),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1578,Z5859,Z1578,Z1578⟩,⟨(R u109 Z2315 109),(R Z7563 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u107 Z3037 107)⟩,⟨⟨(R (R Z984 u81 81) u87 87),(R (R Z4894 u8 8) u72 72),(R (R Z984 u81 81) u87 87),(R (R Z984 u81 81) u87 87)⟩,⟨(R u107 Z1815 107),(R Z6572 u94 94),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2528 49),(R Z7734 u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3246⟩,⟨⟨(R u22 Z1105 22),Z5284,(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1986,Z6942,Z1986,Z1986⟩,(R u113 Z2712 113),Z3536⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26086 ok26086)
