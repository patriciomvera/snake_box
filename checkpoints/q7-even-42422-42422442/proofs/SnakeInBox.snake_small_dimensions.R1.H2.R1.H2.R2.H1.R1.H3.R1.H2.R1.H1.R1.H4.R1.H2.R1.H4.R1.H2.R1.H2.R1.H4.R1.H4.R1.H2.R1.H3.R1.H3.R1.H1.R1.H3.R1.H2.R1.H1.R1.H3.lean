import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s35043 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326221) (lf 8781496933888400261134) (lf 57349)) (node (lf 31338833174537) (lf 13086703662) (lf 31338833174537) (lf 31338833174537)) (node (lf 51132458639373) (lf 131952938975260) (lf 51132458639373) (lf 51132458639373)) (node (lf 9224444023324234301610) (lf 9372026952319524274228) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 92919001325703) (lf 3408201) (lf 936839987327336486) (lf 92919001325703)) (node (lf 92487031301390908245950482) (lf 1116979577059786768) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1745107) (lf 6641584558137745408030) (lf 1745107) (lf 1745107)) (node (lf 13577380161132188991568) (lf 1062972117002059788) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 1812127763) (lf 3187075) (lf 1071961172301299768) (lf 1812127763)) (node (lf 1107986125593821334) (lf 918844280247222288) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1827019) (lf 819747494782418984) (lf 1827019) (lf 1827019)) (node (lf 16712130803) (lf 1098994318964588586) (lf 16712130803) (lf 16712130803))) (node (node (lf 4093878293) (lf 107213658325020) (lf 4093878293) (lf 4093878293)) (node (lf 1613893) (lf 1116987275789402136) (lf 1613893) (lf 1613893)) (node (lf 16443580645) (lf 131952938975290) (lf 16443580645) (lf 16443580645)) (node (lf 9335178535360133824700) (lf 6936741458422261956616) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1335435) (lf 3326245) (lf 846758097833099284) (lf 1335435)) (node (lf 128104447385737) (lf 1144030866671910996) (lf 128104447385737) (lf 128104447385737)) (node (lf 8707854107422429315212) (lf 98959939239964) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057627309) (lf 8855355999663247949896) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10403029131) (lf 3359067) (lf 8560226090190170095654) (lf 10403029131)) (node (lf 64325524299827) (lf 11543101456) (lf 64325524299827) (lf 64325524299827)) (node (lf 729171) (lf 1144008873956327454) (lf 729171) (lf 729171)) (node (lf 17248952529) (lf 1099000914155307022) (lf 17248952529) (lf 17248952529))) (node (node (lf 83418980840616371656237060) (lf 89620398407696) (lf 8707746011679214305340) (lf 83418980840616371656237060)) (node (lf 34638710399027) (lf 1117009263874179088) (lf 34638710399027) (lf 34638710399027)) (node (lf 8389369941) (lf 9150404808059149271080) (lf 8389369941) (lf 8389369941)) (node (lf 70926621024313) (lf 950363987596787772) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 2080579601) (lf 131952334995484) (lf 2080579601) (lf 2080579601)) (node (lf 6912794631) (lf 7822239225953552613400) (lf 6912794631) (lf 6912794631)) (node (lf 15638257863) (lf 1135006070465789998) (lf 15638257863) (lf 15638257863)) (node (lf 9445881521099733975230) (lf 7674728314962298044424) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 9463472261) (lf 3457327) (lf 6936741473815424745508) (lf 9463472261)) (node (lf 12684992677) (lf 927825091356721168) (lf 12684992677) (lf 12684992677)) (node (lf 8781650092016033906830) (lf 109955995090972) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 69826438094895) (lf 9372081028500401651824) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 112711552835723) (lf 3211625) (lf 9445579735936314867754) (lf 112711552835723)) (node (lf 103915996995733) (lf 112155286683664) (lf 103915996995733) (lf 103915996995733)) (node (lf 1827015) (lf 9371756724247253647390) (lf 1827015) (lf 1827015)) (node (lf 68727597867061) (lf 1062972118612672548) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 3691175943) (lf 10939219984) (lf 8560226103384309628990) (lf 3691175943)) (node (lf 12685058221) (lf 900803493189877784) (lf 12685058221) (lf 12685058221)) (node (lf 942183) (lf 9150539916047970631720) (lf 942183) (lf 942183)) (node (lf 1153058410180968664) (lf 1062972120357503038) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 10773132748219717271556) (lf 900827138461597726) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 99135164195684672269221896) (lf 810734797835190300) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 108807751488355205487591464) (lf 1080980466318344238) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 141304359002353) (lf 6936723446222775697420) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 13355786375) (lf 3440955) (lf 9002857874867945439268) (lf 13355786375)) (node (lf 34637770711055) (lf 116553869918224) (lf 34637770711055) (lf 34637770711055)) (node (lf 5436448785) (lf 954876376337989660) (lf 5436448785) (lf 5436448785)) (node (lf 1144045712696983758) (lf 1062972116733624328) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 927828394254614662) (lf 3441009) (lf 8707908135768241799218) (lf 927828394254614662)) (node (lf 34638441930791) (lf 100059450884112) (lf 34638441930791) (lf 34638441930791)) (node (lf 8120901657) (lf 7822320294045380313118) (lf 8120901657) (lf 8120901657)) (node (lf 136905641205973) (lf 950357389318963242) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 84122774184073) (lf 734173610880778264) (lf 84122774184073) (lf 84122774184073)) (node (lf 12819292319) (lf 8855148807692109463576) (lf 12819292319) (lf 12819292319)) (node (lf 1990851) (lf 139649520484398) (lf 1990851) (lf 1990851)) (node (lf 68727329366077) (lf 1153052361456877678) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 30239724216359) (lf 954870334661230632) (lf 30239724216359) (lf 30239724216359)) (node (lf 8560262142083443769480) (lf 900812289282998300) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 8855486620552901755048) (lf 7527172400960118521908) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3285391) (lf 9445804899425009385484) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 155659) (lf 3277077) (lf 9445669792535699652622) (lf 155659)) (node (lf 57728185999397) (lf 139651063988270) (lf 57728185999397) (lf 57728185999397)) (node (lf 130306155323595) (lf 98959536537628) (lf 130306155323595) (lf 130306155323595)) (node (lf 110016824881924623630630988) (lf 1135007169977466934) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 110512261243017) (lf 3359055) (lf 7231970444888118886438) (lf 110512261243017)) (node (lf 819754100241744018) (lf 92362064068624) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1744981) (lf 8855193846986918133790) (lf 1744981) (lf 1744981)) (node (lf 16175194349) (lf 1004392886386851854) (lf 16175194349) (lf 16175194349))) (node (node (lf 10403094675) (lf 3416479) (lf 1062963868517138488) (lf 10403094675)) (node (lf 66524279136309) (lf 1117002666804314128) (lf 66524279136309) (lf 66524279136309)) (node (lf 2056403) (lf 1116985074618056744) (lf 2056403) (lf 2056403)) (node (lf 17114783987) (lf 1044957721042681906) (lf 17114783987) (lf 17114783987))) (node (node (lf 1302559) (lf 13086605340) (lf 1302559) (lf 1302559)) (node (lf 97926681115943859833552900) (lf 819738698689396760) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906676933) (lf 1080976072298594380) (lf 15906676933) (lf 15906676933)) (node (lf 14093889002893577470062) (lf 846751500763332616) (lf 14093889002893577470062) (lf 14093889002893577470062)))) (node (node (node (lf 7158066364012550996100) (lf 3260711) (lf 7231970434992514236436) (lf 7158066364012550996100)) (node (lf 58827831894059) (lf 1144050657881211000) (lf 58827831894059) (lf 58827831894059)) (node (lf 61028331806735) (lf 1080962874132037660) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104127393965) (lf 9298086866831360507980) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 11476787339) (lf 3318163) (lf 801734195918815274) (lf 11476787339)) (node (lf 33538930286629) (lf 109962706092048) (lf 33538930286629) (lf 33538930286629)) (node (lf 680007) (lf 900806791724908574) (lf 680007) (lf 680007)) (node (lf 7852679219) (lf 1062972117538930708) (lf 7852679219) (lf 7852679219))) (node (node (lf 99516071190661) (lf 89620801110032) (lf 8781587031169715273788) (lf 99516071190661)) (node (lf 94905178124558541550665754) (lf 1135039055815114768) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14832804045) (lf 1080956277062320168) (lf 14832804045) (lf 14832804045)) (node (lf 113643749955258445145505848) (lf 1004417078730031164) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 237593) (lf 138551552344092) (lf 237593) (lf 237593)) (node (lf 15503843527) (lf 1134990677303050264) (lf 15503843527) (lf 15503843527)) (node (lf 16577781927) (lf 1135007169977434158) (lf 16577781927) (lf 16577781927)) (node (lf 2105473) (lf 8781587002582412951560) (lf 2105473) (lf 2105473)))) (node (node (node (lf 10000375941) (lf 3506485) (lf 8781451909986754379812) (lf 10000375941)) (node (lf 15906349229) (lf 1134990677302771728) (lf 15906349229) (lf 15906349229)) (node (lf 62127843434573) (lf 136347495383068) (lf 62127843434573) (lf 62127843434573)) (node (lf 140203907735787) (lf 1004392885984198664) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 918828891447050372) (lf 3342697) (lf 936846584397103154) (lf 918828891447050372)) (node (lf 134702322573461) (lf 136347495284752) (lf 134702322573461) (lf 134702322573461)) (node (lf 1630359) (lf 8855256897381701435422) (lf 1630359) (lf 1630359)) (node (lf 112434676557187077582389300) (lf 1004396186532397094) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 12282175639) (lf 113262784528400) (lf 9445795923012080205892) (lf 12282175639)) (node (lf 138551150149804) (lf 1080947480969052184) (lf 138551150149804) (lf 138551150149804)) (node (lf 1892581) (lf 9372026945722454507560) (lf 1892581) (lf 1892581)) (node (lf 8523833403) (lf 1153044112905076798) (lf 8523833403) (lf 8523833403))) (node (node (lf 10773348927598900822020) (lf 1080971123556745246) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 114912455614601) (lf 918821190502694940) (lf 114912455614601) (lf 114912455614601)) (node (lf 136904835915945) (lf 1135039055815114798) (lf 136904835915945) (lf 136904835915945)) (node (lf 17249067249) (lf 846753699786588172) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 11208417415) (lf 3195197) (lf 8560226089090658467876) (lf 11208417415)) (node (lf 11142328850567594852390) (lf 139646432673808) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 62127843385361) (lf 1144027563506122780) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129856946257) (lf 1004384090159480844) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 927828394254614662) (lf 3178869) (lf 9445804920315730313266) (lf 927828394254614662)) (node (lf 93694038668630720082395158) (lf 1080963973643681808) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16711885001) (lf 9371873817837565493278) (lf 16711885001) (lf 16711885001)) (node (lf 139104664461493) (lf 1004406082405629994) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 118757524684948) (lf 89620398587928) (lf 118757524684948) (lf 118757524684948)) (node (lf 139650796011678) (lf 756688303369289752) (lf 139650796011678) (lf 139650796011678)) (node (lf 1876069) (lf 918833291573428276) (lf 1876069) (lf 1876069)) (node (lf 139105067245805) (lf 9445363544462503018504) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 88859811120682653817520134) (lf 112163273670732) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99740291179273090748661770) (lf 1080956277062172700) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449976939) (lf 9298059832039456702516) (lf 7449976939) (lf 7449976939)) (node (lf 3383707) (lf 8781397854696597929998) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204357) (lf 3490077) (lf 7674584206371291693076) (lf 1204357)) (node (lf 11342766245) (lf 100066497347638) (lf 11342766245) (lf 11342766245)) (node (lf 130306960662733) (lf 112155286683676) (lf 130306960662733) (lf 130306960662733)) (node (lf 13429788191944845590604) (lf 9372062982216054931510) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 900812294652502148) (lf 3375445) (lf 8781496947082539794470) (lf 900812294652502148)) (node (lf 1089971177395601554) (lf 900812289282998288) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 102762089264516544363790356) (lf 810742501530304542) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17248952559) (lf 122605076414478) (lf 17248952559) (lf 17248952559))) (node (node (lf 7748434236364146507923) (lf 3539325) (lf 1153051255569743928) (lf 7748434236364146507923)) (node (lf 66524279119913) (lf 954875276826345488) (lf 66524279119913) (lf 66524279119913)) (node (lf 2056347) (lf 810740295796162600) (lf 2056347) (lf 2056347)) (node (lf 16577781943) (lf 122608163455032) (lf 16577781943) (lf 16577781943))) (node (node (lf 105014031999119) (lf 100060054863900) (lf 105014031999119) (lf 105014031999119)) (node (lf 125908377247941) (lf 6715425574329711493144) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369543845) (lf 1135043457082949752) (lf 15369543845) (lf 15369543845)) (node (lf 14093884496544902529086) (lf 7231970428395444469768) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 2483101701) (lf 3457321) (lf 9445579723841686962196) (lf 2483101701)) (node (lf 128654404575394) (lf 756688302966505488) (lf 128654404575394) (lf 128654404575394)) (node (lf 12322920481182758518798) (lf 100059450884124) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 9298240007368015970476) (lf 9150666037728258162766) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 7453250302387237781643) (lf 3473761) (lf 9445534699940041080874) (lf 7453250302387237781643)) (node (lf 64325255864357) (lf 131952938975248) (lf 64325255864357) (lf 64325255864357)) (node (lf 1777875) (lf 1116979577059917854) (lf 1777875) (lf 1777875)) (node (lf 16577880243) (lf 1004400584444756004) (lf 16577880243) (lf 16577880243))) (node (node (lf 810731505810817156) (lf 11544059920) (lf 9003056046445689634876) (lf 810731505810817156)) (node (lf 33539064504349) (lf 1144052852273938448) (lf 33539064504349) (lf 33539064504349)) (node (lf 1827023) (lf 9150485872852442087464) (lf 1827023) (lf 1827023)) (node (lf 141303956300009) (lf 1071972722408276028) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 319523) (lf 94568940027934) (lf 319523) (lf 319523)) (node (lf 57729259987013) (lf 9298113859841822457880) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642313) (lf 138546787074094) (lf 66528037642313) (lf 66528037642313)) (node (lf 70927023808625) (lf 9445831918823750402056) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 13221666949) (lf 3522871) (lf 936838887815708708) (lf 13221666949)) (node (lf 130303739076749) (lf 11542954000) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535523123217) (lf 954873077803057180) (lf 44535523123217) (lf 44535523123217)) (node (lf 140203907735759) (lf 122604673761288) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 25840603766799) (lf 3260781) (lf 1153019369732112434) (lf 25840603766799)) (node (lf 134702322458773) (lf 98959939239952) (lf 134702322458773) (lf 134702322458773)) (node (lf 729173) (lf 918821190502924318) (lf 729173) (lf 729173)) (node (lf 139104933028083) (lf 1004407181648838694) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12282224791) (lf 131954482479120) (lf 9445804936808404729936) (lf 12282224791)) (node (lf 69823216705591) (lf 6198817661073102192664) (lf 69823216705591) (lf 69823216705591)) (node (lf 1876131) (lf 98967589650478) (lf 1876131) (lf 1876131)) (node (lf 16980599019) (lf 1071979320820219984) (lf 16980599019) (lf 16980599019))) (node (node (lf 125906229502117) (lf 92369915854888) (lf 125906229502117) (lf 125906229502117)) (node (lf 128106595131529) (lf 1116979577059786780) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835899561) (lf 1144052852273938478) (lf 136904835899561) (lf 136904835899561)) (node (lf 17249018097) (lf 8560136003903971360780) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 40133852274697) (lf 3350935) (lf 765703199876530214) (lf 40133852274697)) (node (lf 1974445) (lf 810734797835190288) (lf 1974445) (lf 1974445)) (node (lf 132505178595529) (lf 1144030862041055260) (lf 132505178595529) (lf 132505178595529)) (node (lf 70926084186217) (lf 1004396184787566604) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1140973577) (lf 3309941) (lf 936852081955274808) (lf 1140973577)) (node (lf 93696104730988573316399126) (lf 109955995090960) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1007709) (lf 9298239963929923944478) (lf 1007709) (lf 1007709)) (node (lf 9298276040563618382004) (lf 950373881993625642) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1269787) (lf 1080953530968047640) (lf 1269787) (lf 1269787)) (node (lf 2105533) (lf 7600815246673852039192) (lf 2105533) (lf 2105533)) (node (lf 7047258149) (lf 1144013272942362676) (lf 7047258149) (lf 7047258149)) (node (lf 139104664527069) (lf 7674512142180183867400) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1035927981128999074) (lf 136352529481848) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 15772278987) (lf 11543101468) (lf 15772278987) (lf 15772278987)) (node (lf 16846266603) (lf 9150503893848021368884) (lf 16846266603) (lf 16846266603)) (node (lf 3260681) (lf 8781451897892126474254) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1204359) (lf 3195173) (lf 6936777493816350752788) (lf 1204359)) (node (lf 15637749927) (lf 138549404860474) (lf 15637749927) (lf 15637749927)) (node (lf 8707854109071898132676) (lf 136347495284764) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 130307900154029) (lf 1144046255204073530) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 2885787659) (lf 3490133) (lf 8707718977986822127654) (lf 2885787659)) (node (lf 31339638579221) (lf 1080956277062172688) (lf 31339638579221) (lf 31339638579221)) (node (lf 8117540287063797563540) (lf 927836091842150430) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17248952557) (lf 1004417075643023374) (lf 17248952557) (lf 17248952557))) (node (node (lf 46732801187861) (lf 3441023) (lf 9002866895261339729980) (lf 46732801187861)) (node (lf 11511308765289750364200) (lf 954876376337989648) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 761933) (lf 9371756729744811786280) (lf 761933) (lf 761933)) (node (lf 70926621122665) (lf 129757338239032) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 999903581552427150) (lf 109964249595932) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 8412634141899923931268) (lf 9150395792063801491480) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7986798631) (lf 900818886352863278) (lf 7986798631) (lf 7986798631)) (node (lf 141304358887615) (lf 8781496930589865377800) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 4630618117) (lf 3260715) (lf 747687701855387684) (lf 4630618117)) (node (lf 11611234469) (lf 819738698689216528) (lf 11611234469) (lf 11611234469)) (node (lf 8781650092566125297862) (lf 1080963973643681820) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 69826572574799) (lf 9150666041026793046100) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 81000833945388945089052676) (lf 3195235) (lf 8560136020396645777450) (lf 81000833945388945089052676)) (node (lf 64325524299797) (lf 98959536537616) (lf 64325524299797) (lf 64325524299797)) (node (lf 1777815) (lf 7379508364282998194206) (lf 1777815) (lf 1777815)) (node (lf 68727597867123) (lf 1004407181514620964) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 954862087250813060) (lf 98966985670672) (lf 9445795918614033694780) (lf 954862087250813060)) (node (lf 1423171021246464028) (lf 83565970948120) (lf 1423171021246464028) (lf 1423171021246464028)) (node (lf 1585337443753328720) (lf 9298077839840896450600) (lf 1585337443753328720) (lf 1585337443753328720)) (node (lf 1153058410315284712) (lf 1153037515701092412) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1368227) (lf 819744752982736926) (lf 1368227) (lf 1368227)) (node (lf 57730333745221) (lf 9372080980121890029592) (lf 57730333745221) (lf 57730333745221)) (node (lf 108807751488355205487820872) (lf 1144026463994478638) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 8658067577) (lf 6936714439023520940044) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 2617319431) (lf 3277113) (lf 7674692301558441803812) (lf 2617319431)) (node (lf 61026049810471) (lf 3892543504) (lf 61026049810471) (lf 61026049810471)) (node (lf 5436448841) (lf 927853678659469340) (lf 5436448841) (lf 5436448841)) (node (lf 1144046262788374758) (lf 936823494854443016) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 81605370723237347941498886) (lf 3244399) (lf 9002857882564526833714) (lf 81605370723237347941498886)) (node (lf 1098981675319459988) (lf 1080962874132037648) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 729161) (lf 1116979577060016158) (lf 729161) (lf 729161)) (node (lf 139104664576181) (lf 1062972118746890278) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1677893641) (lf 138551552344080) (lf 1677893641) (lf 1677893641)) (node (lf 34638307647519) (lf 6715326495137909162008) (lf 34638307647519) (lf 34638307647519)) (node (lf 1892515) (lf 113261241024558) (lf 1892515) (lf 1892515)) (node (lf 2072701) (lf 1071984269629177960) (lf 2072701) (lf 2072701))) (node (node (lf 8412490009117514285188) (lf 878301994170105896) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8560262142083443769540) (lf 92362064068636) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132506789159081) (lf 9297978767246163886132) (lf 132506789159081) (lf 132506789159081)) (node (lf 3195139) (lf 9445615748240659480588) (lf 3195139) (lf 3195139)))) (node (node (node (lf 79791760605864921497911300) (lf 3227973) (lf 6936777503711955402790) (lf 79791760605864921497911300)) (node (lf 32439284441139) (lf 918821190502694928) (lf 32439284441139) (lf 32439284441139)) (node (lf 131955422773448) (lf 1135043453861691420) (lf 131955422773448) (lf 131955422773448)) (node (lf 111225898279995991999184976) (lf 950363984375562252) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 44531361882121) (lf 3424633) (lf 1098981670956531768) (lf 44531361882121)) (node (lf 105015642742935) (lf 131948912001040) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810643) (lf 9372080983420424912926) (lf 1810643) (lf 1810643)) (node (lf 2023543) (lf 1062965521945559082) (lf 2023543) (lf 2023543))) (node (node (lf 10671579283) (lf 1144021517937393688) (lf 10671579283) (lf 10671579283)) (node (lf 614467) (lf 819749700382408728) (lf 614467) (lf 614467)) (node (lf 7852564549) (lf 954863188104085558) (lf 7852564549) (lf 7852564549)) (node (lf 9445872513900345131228) (lf 6936723444023752441864) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1384489) (lf 107214463729710) (lf 1384489) (lf 1384489)) (node (lf 59928820162629) (lf 109962706092060) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943819) (lf 8855392017465150701620) (lf 16040943819) (lf 16040943819)) (node (lf 3195149) (lf 7010609502809062080526) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 90117) (lf 3293455) (lf 9445579720543152078862) (lf 90117)) (node (lf 57728185999399) (lf 131952334995502) (lf 57728185999399) (lf 57728185999399)) (node (lf 59928551661581) (lf 136350985551900) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941613) (lf 9372062981116543303732) (lf 1941613) (lf 1941613))) (node (node (lf 110511187370119) (lf 3424585) (lf 1044926379994841126) (lf 110511187370119)) (node (lf 100617462112403) (lf 1134993975837704208) (lf 100617462112403) (lf 100617462112403)) (node (lf 1728707) (lf 6715371534432717832222) (lf 1728707) (lf 1728707)) (node (lf 132507192107241) (lf 1071979316256817164) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3422740499) (lf 3219847) (lf 1098982770468175928) (lf 3422740499)) (node (lf 1107989974220062870) (lf 927851479636181008) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 2056415) (lf 92362869424168) (lf 2056415) (lf 2056415)) (node (lf 17114800375) (lf 1153037514493132842) (lf 17114800375) (lf 17114800375))) (node (node (lf 4093878285) (lf 11544059932) (lf 4093878285) (lf 4093878285)) (node (lf 46734412161093) (lf 1135001674298916888) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241477) (lf 136350985551930) (lf 15638241477) (lf 15638241477)) (node (lf 9445872510601273245884) (lf 7231889363602151653384) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 1597579) (lf 3162407) (lf 936830091722686484) (lf 1597579)) (node (lf 15637749897) (lf 1135039060579942512) (lf 15637749897) (lf 15637749897)) (node (lf 8707854109071898083468) (lf 900818886352863260) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127590605) (lf 9298077857433082495048) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 11476770955) (lf 3391835) (lf 8781695105466144456742) (lf 11476770955)) (node (lf 29140480991253) (lf 98967589650448) (lf 29140480991253) (lf 29140480991253)) (node (lf 729159) (lf 810734797835321374) (lf 729159) (lf 729159)) (node (lf 9445818464107210014928) (lf 1153044109683851278) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 99516071190675) (lf 107212584452112) (lf 9445615774628938547260) (lf 99516071190675)) (node (lf 34638710399019) (lf 1135023662652096528) (lf 34638710399019) (lf 34638710399019)) (node (lf 6241820701) (lf 9371765736944066543656) (lf 6241820701) (lf 6241820701)) (node (lf 113643749955258445950943320) (lf 1004407183125233724) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 253977) (lf 131954482479132) (lf 253977) (lf 253977)) (node (lf 13893181639) (lf 9297978751853001097240) (lf 13893181639) (lf 13893181639)) (node (lf 15638257831) (lf 100059450884142) (lf 15638257831) (lf 15638257831)) (node (lf 9445881521099197104318) (lf 8781532959386884407304) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 10000343173) (lf 3162419) (lf 801730897383931940) (lf 10000343173)) (node (lf 11611185293) (lf 954846689523597328) (lf 11611185293) (lf 11611185293)) (node (lf 1712209) (lf 112155286781980) (lf 1712209) (lf 1712209)) (node (lf 110621361578709332567834702) (lf 9372081032898448162936) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 112711552835717) (lf 3228009) (lf 846774590507515954) (lf 112711552835717)) (node (lf 134702859460787) (lf 113254932529168) (lf 134702859460787) (lf 134702859460787)) (node (lf 2023647) (lf 819741997492781086) (lf 2023647) (lf 2023647)) (node (lf 66528305913909) (lf 1071979317867429924) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10268893331) (lf 13086703632) (lf 9003056047545201262654) (lf 10268893331)) (node (lf 16980091061) (lf 918817891967795224) (lf 16980091061) (lf 16980091061)) (node (lf 942187) (lf 9371900844932887904296) (lf 942187) (lf 942187)) (node (lf 2056315) (lf 1071979319612260414) (lf 2056315) (lf 2056315))) (node (node (lf 10773348927599102173218) (lf 918841536971112478) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 99135754527527676485877768) (lf 819741997224149020) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 108807751488355205353373736) (lf 1117009263874179118) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 17249067261) (lf 9445480640251838119948) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 10134610055) (lf 3506491) (lf 9445579732637779984420) (lf 10134610055)) (node (lf 61027123585063) (lf 131948911755280) (lf 61027123585063) (lf 61027123585063)) (node (lf 62127843418129) (lf 1080977167783411740) (lf 62127843418129) (lf 62127843418129)) (node (lf 1974385) (lf 1071979315988381704) (lf 1974385) (lf 1974385))) (node (node (lf 113259295359110) (lf 3457393) (lf 9003056040948131495986) (lf 113259295359110)) (node (lf 31339772698647) (lf 900819985864507408) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564368585) (lf 8855355976573503766558) (lf 14564368585) (lf 14564368585)) (node (lf 136905641205941) (lf 116009885696042) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 119307280490633) (lf 878288798956634136) (lf 119307280490633) (lf 119307280490633)) (node (lf 17114325175) (lf 9150296712871999160344) (lf 17114325175) (lf 17114325175)) (node (lf 1990819) (lf 819754099771097140) (lf 1990819) (lf 1990819)) (node (lf 114852675792889672658419804) (lf 1153055659991761012) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 88858040197222780681601030) (lf 98967590559796) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8560262142083443753096) (lf 918826688060915740) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9150666052579047833768) (lf 7822320306140008218676) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3318163) (lf 6936714440123032567822) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293461) (lf 6567779561946705330196) (lf 77978150488493595035746308)) (node (lf 57727112224777) (lf 98966985719860) (lf 57727112224777) (lf 57727112224777)) (node (lf 121510062301381) (lf 100059182383132) (lf 121510062301381) (lf 121510062301381)) (node (lf 13429788193594314408036) (lf 9298077847537477845046) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 756688309476966532) (lf 3408207) (lf 7674692302657953431590) (lf 756688309476966532)) (node (lf 1089971177462849698) (lf 810740295393411088) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 64327403610181) (lf 9297915704756752678942) (lf 64327403610181) (lf 64327403610181)) (node (lf 141303419363561) (lf 1004393985898496014) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 12013707411) (lf 3441021) (lf 1153035862406725688) (lf 12013707411)) (node (lf 31339772715033) (lf 1135017065582231568) (lf 31339772715033) (lf 31339772715033)) (node (lf 1728667) (lf 1134999473395974184) (lf 1728667) (lf 1728667)) (node (lf 16577880247) (lf 1062972119552196658) (lf 16577880247) (lf 16577880247))) (node (node (lf 4228112399) (lf 98966985670684) (lf 4228112399) (lf 4228112399)) (node (lf 117111747322053) (lf 1080947480969199640) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906676901) (lf 1117004869317623884) (lf 15906676901) (lf 15906676901)) (node (lf 14093889002893577470014) (lf 936823494652919816) (lf 14093889002893577470014) (lf 14093889002893577470014)))) (node (node (node (lf 1089541) (lf 3309863) (lf 8560136008302017871892) (lf 1089541)) (node (lf 10994736874783047434250) (lf 1144052856904466556) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12322920481182758551622) (lf 1116991671687872540) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 9298240007368016167116) (lf 9150666036628746534988) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 13624270987) (lf 3375457) (lf 6936777505910978658346) (lf 13624270987)) (node (lf 33538930286613) (lf 112161729380368) (lf 33538930286613) (lf 33538930286613)) (node (lf 974919) (lf 918821190502826014) (lf 974919) (lf 974919)) (node (lf 16577896691) (lf 1004393987374891044) (lf 16577896691) (lf 16577896691))) (node (node (lf 117108257235077) (lf 107212987154448) (lf 9445669817824467091516) (lf 117108257235077)) (node (lf 94905178124558541550600218) (lf 1144046255204073488) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16980353237) (lf 1144006672785031208) (lf 16980353237) (lf 16980353237)) (node (lf 113643749955257345633878072) (lf 1044951124644003900) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 237585) (lf 139648916504604) (lf 237585) (lf 237585)) (node (lf 13893165191) (lf 8855355973274968883224) (lf 13893165191) (lf 13893165191)) (node (lf 15503777959) (lf 113254932627502) (lf 15503777959) (lf 15503777959)) (node (lf 70927023841401) (lf 9002947931467330224136) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 11074117765) (lf 3359031) (lf 9002812838871671652388) (lf 11074117765)) (node (lf 15906218125) (lf 1143997876691730448) (lf 15906218125) (lf 15906218125)) (node (lf 44535523155985) (lf 139646432919580) (lf 44535523155985) (lf 44535523155985)) (node (lf 132507192090831) (lf 950352988990685192) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 112161729912970) (lf 3178861) (lf 1044932977064607794) (lf 112161729912970)) (node (lf 103915996881045) (lf 138546786975760) (lf 103915996881045) (lf 103915996881045)) (node (lf 2023575) (lf 9297978755151535980574) (lf 2023575) (lf 2023575)) (node (lf 112434528969722038816768052) (lf 122606687027238) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10671546515) (lf 116559171977232) (lf 9445804930211334963268) (lf 10671546515)) (node (lf 1564735) (lf 1116976278524887064) (lf 1564735) (lf 1564735)) (node (lf 1925349) (lf 9298275998224501112872) (lf 1925349) (lf 1925349)) (node (lf 8255266875) (lf 1062972120760156228) (lf 8255266875) (lf 8255266875))) (node (node (lf 99517413531813) (lf 1116999920575774750) (lf 99517413531813) (lf 99517413531813)) (node (lf 128106595147913) (lf 927828389891653660) (lf 128106595147913) (lf 128106595147913)) (node (lf 128108608430249) (lf 1144046255204073518) (lf 128108608430249) (lf 128108608430249)) (node (lf 141304224751857) (lf 1152998479011184652) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 13356032135) (lf 3244349) (lf 8781695104366632828964) (lf 13356032135)) (node (lf 11142328850567594819598) (lf 756691601501437968) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7583965201) (lf 1080980466318344220) (lf 7583965201) (lf 7583965201)) (node (lf 70926084202601) (lf 1004392886252634124) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 9346855575561) (lf 3195253) (lf 9445831941913494585394) (lf 9346855575561)) (node (lf 93696104730989123407855654) (lf 1116992771199516688) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14564270233) (lf 8855392005370522796062) (lf 14564270233) (lf 14564270233)) (node (lf 139104664330421) (lf 950363986388828202) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 972861642219094152) (lf 810737553325326360) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1564861) (lf 6641584554839210524696) (lf 1564861) (lf 1564861)) (node (lf 7315726437) (lf 927840490828185652) (lf 7315726437) (lf 7315726437)) (node (lf 139105067245757) (lf 6936615357632695353352) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 100616656707719) (lf 131952939393136) (lf 100616656707719) (lf 100616656707719)) (node (lf 13893214411) (lf 1116985074618007580) (lf 13893214411) (lf 13893214411)) (node (lf 7315742763) (lf 9371846808334429126708) (lf 7315742763) (lf 7315742763)) (node (lf 3178761) (lf 9445480641351349747726) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1335429) (lf 3473695) (lf 9002749779680795328532) (lf 1335429)) (node (lf 92919941079177) (lf 1116992774085738550) (lf 92919941079177) (lf 92919941079177)) (node (lf 121510062301325) (lf 113254932529180) (lf 121510062301325) (lf 121510062301325)) (node (lf 139104396091627) (lf 9372080996614564446262) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1138699) (lf 3391829) (lf 9002857875967457067046) (lf 1138699)) (node (lf 1482805) (lf 918826688060915728) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400632852) (lf 819749700785061918) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16175194321) (lf 950362884998135822) (lf 16175194321) (lf 16175194321))) (node (node (lf 1220629) (lf 3359103) (lf 1153055653616320568) (lf 1220629)) (node (lf 66524279119897) (lf 1080976068271767568) (lf 66524279119897) (lf 66524279119897)) (node (lf 9224371956932425629850) (lf 8855247895680004816936) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9372063017957968363702) (lf 122608297689144) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 999886538786652302) (lf 107214597963804) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 117111747289221) (lf 810731499703140376) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449944167) (lf 1144050656337707128) (lf 7449944167) (lf 7449944167)) (node (lf 141304358985975) (lf 7674692286165279014920) (lf 141304358985975) (lf 141304358985975)))) (node (node (node (lf 4630585349) (lf 3162411) (lf 9445588731040941719572) (lf 4630585349)) (node (lf 1053936882281627786) (lf 94568200732688) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 131405666967695) (lf 900819985864507420) (lf 131405666967695) (lf 131405666967695)) (node (lf 9298226494919463764140) (lf 9298239990318203011150) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1155085) (lf 3490145) (lf 846770192461004842) (lf 1155085)) (node (lf 64325255864341) (lf 136350985551888) (lf 64325255864341) (lf 64325255864341)) (node (lf 1827033) (lf 1134993975837835294) (lf 1827033) (lf 1827033)) (node (lf 16846315699) (lf 122606552809508) (lf 16846315699) (lf 16846315699))) (node (node (lf 954846693886673028) (lf 13087637520) (lf 9445777904215524180028) (lf 954846693886673028)) (node (lf 68723570860085) (lf 711652306021744664) (lf 68723570860085) (lf 68723570860085)) (node (lf 2089183) (lf 9298059825442386935848) (lf 2089183) (lf 2089183)) (node (lf 141303956283625) (lf 1071979319478042684) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 352291) (lf 107213927727134) (lf 352291) (lf 352291)) (node (lf 57729259986953) (lf 9298239960631389061144) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642281) (lf 1080976068271767598) (lf 66528037642281) (lf 66528037642281)) (node (lf 8658083961) (lf 6936615359831718608908) (lf 8658083961) (lf 8658083961)))) (node (node (node (lf 13221798021) (lf 3178809) (lf 1071946878650089508) (lf 13221798021)) (node (lf 8707709974640019669132) (lf 3087237136) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7583965263) (lf 1080973869248479260) (lf 7583965263) (lf 7583965263)) (node (lf 140203773485263) (lf 950362884595482632) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 43432789811215) (lf 3309933) (lf 7010609522600271380530) (lf 43432789811215)) (node (lf 846776247694688404) (lf 900818886352863248) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 5973385289) (lf 927828389891883038) (lf 5973385289) (lf 5973385289)) (node (lf 136905641320661) (lf 1004410480183771174) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 12282159239) (lf 136350381572112) (lf 9445831974898843418734) (lf 12282159239)) (node (lf 34638576082975) (lf 774706007527112728) (lf 34638576082975) (lf 34638576082975)) (node (lf 1925351) (lf 100067101294638) (lf 1925351) (lf 1925351)) (node (lf 17114816755) (lf 1153037517043269712) (lf 17114816755) (lf 17114816755))) (node (node (lf 125906229436549) (lf 810740302842593320) (lf 125906229436549) (lf 125906229436549)) (node (lf 128107668971721) (lf 1134993975837704220) (lf 128107668971721) (lf 128107668971721)) (node (lf 128108474212521) (lf 819754092120686644) (lf 128108474212521) (lf 128108474212521)) (node (lf 1157564759124410608) (lf 8707709956493916209164) (lf 1157564759124410608) (lf 1157564759124410608)))) (node (node (node (lf 40134926016521) (lf 3547567) (lf 6936741474914936373286) (lf 40134926016521)) (node (lf 1974441) (lf 819741997224149008) (lf 1974441) (lf 1974441)) (node (lf 132505178579145) (lf 1117024657037197340) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129722695761) (lf 122604942196748) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 44531361898505) (lf 3252619) (lf 1044938474622779448) (lf 44531361898505)) (node (lf 105015642841255) (lf 112155286781968) (lf 105015642841255) (lf 105015642841255)) (node (lf 1007691) (lf 9372026940224896368670) (lf 1007691) (lf 1007691)) (node (lf 9150688575524852891828) (lf 1004417077522071594) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 3959660571) (lf 1116982327987077144) (lf 3959660571) (lf 3959660571)) (node (lf 17181425852) (lf 7822176175558769311768) (lf 17181425852) (lf 17181425852)) (node (lf 7852630117) (lf 900819992575541302) (lf 7852630117) (lf 7852630117)) (node (lf 139104664527037) (lf 6936714436824497684488) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1035920284480454790) (lf 138550009159804) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1679437) (lf 98967589650460) (lf 1679437) (lf 1679437)) (node (lf 15906726091) (lf 9298077846437966217268) (lf 15906726091) (lf 15906726091)) (node (lf 3293449) (lf 846754799298215950) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1335431) (lf 3227941) (lf 7010564470111323176980) (lf 1335431)) (node (lf 128104447402121) (lf 918844280247222307) (lf 128104447402121) (lf 128104447402121)) (node (lf 8117504253868195217548) (lf 138546786975772) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104396091621) (lf 1135043453861691450) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 2885804043) (lf 3359063) (lf 8781505954281794551846) (lf 2885804043)) (node (lf 64325255864371) (lf 1116985074618007568) (lf 64325255864371) (lf 64325255864371)) (node (lf 9003002018649834406036) (lf 1080958479173025822) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16175177937) (lf 1044957718626762766) (lf 16175177937) (lf 16175177937))) (node (node (lf 83417800140907063963435012) (lf 3473791) (lf 9445588753031174275132) (lf 83417800140907063963435012)) (node (lf 11511308765289750364184) (lf 1080977167783411728) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1024093) (lf 819747495050919976) (lf 1024093) (lf 1024093)) (node (lf 70926621122617) (lf 130856849883192) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 8191210140077751713934) (lf 113262784528412) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8412670170696942895236) (lf 9297969744653746339864) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6912794663) (lf 918833285130780718) (lf 6912794663) (lf 6912794663)) (node (lf 140204578889967) (lf 9445579717244617195528) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 2483200005) (lf 3309867) (lf 6936723459416915230756) (lf 2483200005)) (node (lf 11611234445) (lf 83566776221712) (lf 11611234445) (lf 11611234445)) (node (lf 8191291231262545068174) (lf 1116992771199516700) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 69826572574767) (lf 9298239993616737894484) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 9887797105876965343236) (lf 3228003) (lf 8707709972986590625834) (lf 9887797105876965343236)) (node (lf 64324987297813) (lf 100059182383120) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728711) (lf 8855247890182446678046) (lf 1728711) (lf 1728711)) (node (lf 68727329415253) (lf 1004410480049553444) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1237015) (lf 107214463729680) (lf 9003083068043453907004) (lf 1237015)) (node (lf 1423205656064114740) (lf 810731499300290584) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 843877) (lf 9371864816135868874792) (lf 843877) (lf 843877)) (node (lf 1153058410315284696) (lf 1153044112770859068) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1400995) (lf 878301993499017246) (lf 1400995) (lf 1400995)) (node (lf 57729259970569) (lf 756691601501437980) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807751488355205487820840) (lf 1080977167783411758) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 8658067569) (lf 8560027917512914272268) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 2617368583) (lf 3309881) (lf 8560136017098110894116) (lf 2617368583)) (node (lf 34637770743823) (lf 109955994845200) (lf 34637770743823) (lf 34637770743823)) (node (lf 62127843418185) (lf 954875276826345500) (lf 62127843418185) (lf 62127843418185)) (node (lf 1080995317913796814) (lf 950373879711924232) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 113810124955787) (lf 3285391) (lf 9445579740334361378866) (lf 113810124955787)) (node (lf 1499191) (lf 1116991671687872528) (lf 1499191) (lf 1499191)) (node (lf 991321) (lf 1134993975837933598) (lf 991321) (lf 991321)) (node (lf 139104933028069) (lf 1071979318001647654) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3825410069) (lf 139648916504592) (lf 3825410069) (lf 3825410069)) (node (lf 69823216672815) (lf 711652307900809240) (lf 69823216672815) (lf 69823216672815)) (node (lf 1990891) (lf 116559775957038) (lf 1990891) (lf 1990891)) (node (lf 70926889558125) (lf 1071986468652433516) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 8412526037914533249156) (lf 92369915953192) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7969930299079227113608) (lf 810740295393411100) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136904835670185) (lf 900818886352912436) (lf 136904835670185) (lf 136904835670185)) (node (lf 3219847) (lf 9445669791436188024844) (lf 3219847) (lf 3219847)))) (node (node (node (lf 79791760605869319544422404) (lf 3260741) (lf 9445534697741017825318) (lf 79791760605869319544422404)) (node (lf 32439284424723) (lf 927828389891653648) (lf 32439284424723) (lf 32439284424723)) (node (lf 131955422757064) (lf 1144050653250650140) (lf 131955422757064) (lf 131955422757064)) (node (lf 13577380161132323242088) (lf 1004407179904008204) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5435957261) (lf 3449251) (lf 1153024867290284088) (lf 5435957261)) (node (lf 855784546461073558) (lf 136347495383056) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1810635) (lf 94569274654760) (lf 1810635) (lf 1810635)) (node (lf 8523817079) (lf 1062972119015325738) (lf 8523817079) (lf 8523817079))) (node (node (lf 10671579275) (lf 89620801110044) (lf 10671579275) (lf 10671579275)) (node (lf 1614019) (lf 94568201011224) (lf 1614019) (lf 1614019)) (node (lf 7852564517) (lf 1116992774689718326) (lf 7852564517) (lf 7852564517)) (node (lf 9445872513900345131196) (lf 7674593206973476683784) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 31338833174565) (lf 100066497314862) (lf 31338833174565) (lf 31338833174565)) (node (lf 44535388872717) (lf 112161729380380) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943787) (lf 9371900851529957670964) (lf 16040943787) (lf 16040943787)) (node (lf 3244301) (lf 7674692289463813898254) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 90119) (lf 3178773) (lf 8781587005880947834894) (lf 90119)) (node (lf 57727112241161) (lf 138551552344110) (lf 57727112241161) (lf 57727112241161)) (node (lf 100344237589254090412032012) (lf 138550008840220) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68727060930667) (lf 9372080995515052818484) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 92919001325701) (lf 3244363) (lf 1153012772662345766) (lf 92919001325701)) (node (lf 133602945179827) (lf 1144001175226662928) (lf 133602945179827) (lf 133602945179827)) (node (lf 1990867) (lf 756691602709479454) (lf 1990867) (lf 1990867)) (node (lf 141303419363565) (lf 1099000914021089292) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 3422773267) (lf 3375485) (lf 1153025966801928248) (lf 3422773267)) (node (lf 31339772813353) (lf 954873077803057168) (lf 31339772813353) (lf 31339772813353)) (node (lf 1826971) (lf 927833887449923624) (lf 1826971) (lf 1826971)) (node (lf 16712130791) (lf 1153044111562899498) (lf 16712130791) (lf 16712130791))) (node (node (lf 33537050976269) (lf 13087637532) (lf 33537050976269) (lf 33537050976269)) (node (lf 97926681079912863791333380) (lf 1144008873553674264) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241445) (lf 139649520484410) (lf 15638241445) (lf 15638241445)) (node (lf 2089087) (lf 7674611221371986198536) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1335443) (lf 3211559) (lf 1098959680723943444) (lf 1335443)) (node (lf 1044928033423917192) (lf 1144046259834699888) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1695823) (lf 918833285130780700) (lf 1695823) (lf 1695823)) (node (lf 139104127590573) (lf 8855365006862502707272) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 13624254603) (lf 3440987) (lf 9445777892120896274470) (lf 13624254603)) (node (lf 64324987412517) (lf 100067101294608) (lf 64324987412517) (lf 64324987412517)) (node (lf 974937) (lf 819741997224280094) (lf 974937) (lf 974937)) (node (lf 1990771) (lf 950352989795991572) (lf 1990771) (lf 1990771))) (node (node (lf 117108257235091) (lf 10938974224) (lf 8560226102284798001212) (lf 117108257235091)) (node (lf 33539064487979) (lf 1144030862041055248) (lf 33539064487979) (lf 33539064487979)) (node (lf 8389369933) (lf 900812289283145768) (lf 8389369933) (lf 8389369933)) (node (lf 113643749955258445950943288) (lf 950367286131720252) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 253969) (lf 136350381572124) (lf 253969) (lf 253969)) (node (lf 15503794375) (lf 1080947480969297944) (lf 15503794375) (lf 15503794375)) (node (lf 16040911047) (lf 954863182198259758) (lf 16040911047) (lf 16040911047)) (node (lf 9445881518900173848766) (lf 8560226073697495678984) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 11074084997) (lf 3195187) (lf 6936777502612443775012) (lf 11074084997)) (node (lf 15906218149) (lf 1080947480969019408) (lf 15906218149) (lf 15906218149)) (node (lf 44535523156041) (lf 116553870163996) (lf 44535523156041) (lf 44535523156041)) (node (lf 110620845065368920025317422) (lf 1004379691844468744) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 94567463469188) (lf 3260777) (lf 855781789896474674) (lf 94567463469188)) (node (lf 99517816152213) (lf 116553870065680) (lf 99517816152213) (lf 99517816152213)) (node (lf 1826967) (lf 7379517371482252951582) (lf 1826967) (lf 1826967)) (node (lf 68727329300565) (lf 1153044111160246308) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 10671562903) (lf 109964249595920) (lf 9445831948510564352062) (lf 10671562903)) (node (lf 16980091053) (lf 927825091356753944) (lf 16980091053) (lf 16980091053)) (node (lf 942147) (lf 9150666016837537234984) (lf 942147) (lf 942147)) (node (lf 8523849851) (lf 1099000917376532542) (lf 8523849851) (lf 8523849851))) (node (node (lf 10773348921001831055364) (lf 954870333990141982) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 99135754527527676485861384) (lf 86865311154204) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136905372803303) (lf 1135023662652096558) (lf 136905372803303) (lf 136905372803303)) (node (lf 141304358969585) (lf 6936741460621285212172) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 11208351879) (lf 3522875) (lf 8560145024297365651492) (lf 11208351879)) (node (lf 61026049777679) (lf 136347495137296) (lf 61026049777679) (lf 61026049777679)) (node (lf 7583965257) (lf 1117005965339246620) (lf 7583965257) (lf 7583965257)) (node (lf 62129856946281) (lf 1153044109281198088) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 113260302033034) (lf 3482023) (lf 9445777898717966041138) (lf 113260302033034)) (node (lf 65424767508519) (lf 918834384642424848) (lf 65424767508519) (lf 65424767508519)) (node (lf 16711885013) (lf 9371864810638310735902) (lf 16711885013) (lf 16711885013)) (node (lf 136905641074869) (lf 122606955462698) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 84122707067016) (lf 94568939978776) (lf 84122707067016) (lf 84122707067016)) (node (lf 17114325151) (lf 9297870665461944008728) (lf 17114325151) (lf 17114325151)) (node (lf 1597603) (lf 98967589699636) (lf 1597603) (lf 1597603)) (node (lf 114852675792889672658288700) (lf 6936606350433440595976) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 88859811120685952419553314) (lf 107214464712756) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1663051) (lf 927833887449874460) (lf 1663051) (lf 1663051)) (node (lf 9150666052578913616040) (lf 8855337974269622157364) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3350935) (lf 9445471634152094990350) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1106053) (lf 3293467) (lf 738671706507608084) (lf 1106053)) (node (lf 57728185999369) (lf 1135006073083625524) (lf 57728185999369) (lf 57728185999369)) (node (lf 130306155323589) (lf 3892690972) (lf 130306155323589) (lf 130306155323589)) (node (lf 13429734148749317144652) (lf 9371864823832450269238) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 900812293645844612) (lf 3440975) (lf 8560136018197622521894) (lf 900812293645844612)) (node (lf 8929043885775664726162) (lf 819747494782369808) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327135043605) (lf 9371702681051725103134) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192074449) (lf 950352989393338382) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12013723795) (lf 3473789) (lf 1099005860212703288) (lf 12013723795)) (node (lf 66524279136297) (lf 1144024264971190288) (lf 66524279136297) (lf 66524279136297)) (node (lf 2056395) (lf 1144006672784932904) (lf 2056395) (lf 2056395)) (node (lf 17114783975) (lf 1153044112099770418) (lf 17114783975) (lf 17114783975))) (node (node (lf 10551816850382935736334) (lf 107214463729692) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 125907840344261) (lf 1116976278525034520) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443547845) (lf 1117005968829251662) (lf 16443547845) (lf 16443547845)) (node (lf 14093889002893577404478) (lf 1044909887320424456) (lf 14093889002893577404478) (lf 14093889002893577404478)))) (node (node (node (lf 872488965) (lf 3326247) (lf 8707709960891962720276) (lf 872488965)) (node (lf 10994736881380117200906) (lf 83564762955792) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 12322785372643846045710) (lf 1135006070465789980) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 9298240007368016167084) (lf 9298239989218691383372) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 11476885643) (lf 3408225) (lf 8560090984400371990570) (lf 11476885643)) (node (lf 64325524332597) (lf 113261241024528) (lf 64325524332597) (lf 64325524332597)) (node (lf 974871) (lf 927828389891784734) (lf 974871) (lf 974871)) (node (lf 16846332147) (lf 950352990869733412) (lf 16846332147) (lf 16846332147))) (node (node (lf 117110136316053) (lf 92369915805712) (lf 8707908141265799938108) (lf 117110136316053)) (node (lf 94905178124557991190806554) (lf 1135043453861691408) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16980353229) (lf 7822320299542938452008) (lf 16980353229) (lf 16980353229)) (node (lf 141303956300021) (lf 1062965523153518652) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 204817) (lf 139651063988252) (lf 204817) (lf 204817)) (node (lf 8486430125394151096454) (lf 9371864807339775852568) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870068535266164902) (lf 116553870164014) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 70927023841393) (lf 9445669789237164769288) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 13221601413) (lf 3408183) (lf 9445534696641506197540) (lf 13221601413)) (node (lf 103915460010125) (lf 86863432089616) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436465225) (lf 918844280247222300) (lf 5436465225) (lf 5436465225)) (node (lf 140203907735783) (lf 1004396184519131144) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 112161729912964) (lf 3195245) (lf 1071954575231483954) (lf 112161729912964)) (node (lf 134702859460773) (lf 139646432821264) (lf 134702859460773) (lf 134702859460773)) (node (lf 9076798002143725928598) (lf 9371765731446508404766) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 112434676543674628493180980) (lf 950362886608748582) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 12282159251) (lf 116561319460880) (lf 9445777915210640457808) (lf 12282159251)) (node (lf 34638576148527) (lf 1134990677302804504) (lf 34638576148527) (lf 34638576148527)) (node (lf 1990885) (lf 9372062974519473537064) (lf 1990885) (lf 1990885)) (node (lf 17114833147) (lf 1044957723055947856) (lf 17114833147) (lf 17114833147))) (node (node (lf 125906229469349) (lf 1135014319085289502) (lf 125906229469349) (lf 125906229469349)) (node (lf 128107132035269) (lf 954849988058529820) (lf 128107132035269) (lf 128107132035269)) (node (lf 136905372803301) (lf 1135043453861691438) (lf 136905372803301) (lf 136905372803301)) (node (lf 17249050873) (lf 7231970430594467725324) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 7305658333200028598407) (lf 3277117) (lf 9445777891021384646692) (lf 7305658333200028598407)) (node (lf 1417385) (lf 94568603435024) (lf 1417385) (lf 1417385)) (node (lf 114912858317001) (lf 1117009263874179100) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129856913489) (lf 1004393985764278284) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1140973581) (lf 3228021) (lf 855787287454646328) (lf 1140973581)) (node (lf 93696104730989123407855638) (lf 1135007169977434128) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16711884953) (lf 9150539910550412492830) (lf 16711884953) (lf 16711884953)) (node (lf 9298276040563618513108) (lf 1004407181917274154) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 118757524684936) (lf 819744752580083736) (lf 118757524684936) (lf 118757524684936)) (node (lf 17248542909) (lf 6715371531134182948888) (lf 17248542909) (lf 17248542909)) (node (lf 7852597349) (lf 1080962878159061044) (lf 7852597349) (lf 7852597349)) (node (lf 141304224719085) (lf 7674485120582419595272) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 127005875298439) (lf 131954482970736) (lf 127005875298439) (lf 127005875298439)) (node (lf 15772262603) (lf 1134999473395925020) (lf 15772262603) (lf 15772262603)) (node (lf 7449960491) (lf 7822338320538517733428) (lf 7449960491) (lf 7449960491)) (node (lf 3211529) (lf 6936741461720796839950) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1597573) (lf 3490079) (lf 6936741465019331723284) (lf 1597573)) (node (lf 128104447402149) (lf 1135014320695902262) (lf 128104447402149) (lf 128104447402149)) (node (lf 130306155323533) (lf 116553870065692) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127639757) (lf 1117024657037197370) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1006739467) (lf 3424597) (lf 9445579733737291612198) (lf 1006739467)) (node (lf 33538930286643) (lf 927833887449874448) (lf 33538930286643) (lf 33538930286643)) (node (lf 134704470204565) (lf 94568603664414) (lf 134704470204565) (lf 134704470204565)) (node (lf 16175177961) (lf 1004406080526581774) (lf 16175177961) (lf 16175177961))) (node (node (lf 46731190542357) (lf 3383707) (lf 8560145037491505184828) (lf 46731190542357)) (node (lf 66524279021593) (lf 1135019264605519888) (lf 66524279021593) (lf 66524279021593)) (node (lf 1810525) (lf 9150395800859894513704) (lf 1810525) (lf 1810525)) (node (lf 2039929) (lf 122609505796152) (lf 2039929) (lf 2039929))) (node (node (lf 999903581552459926) (lf 10939219996) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8412670172896167502018) (lf 7379508360984463310872) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047274535) (lf 819754091852234798) (lf 7047274535) (lf 7047274535)) (node (lf 141304358985967) (lf 8560136001704948105224) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 1409392645) (lf 3195179) (lf 9003056024455457079316) (lf 1409392645)) (node (lf 1053936882281627786) (lf 83565970915344) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 131405532717199) (lf 918834384642424860) (lf 131405532717199) (lf 131405532717199)) (node (lf 9298240007367613317292) (lf 9372026966613175435342) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 42333143965709) (lf 3514795) (lf 7010609518202224869418) (lf 42333143965709)) (node (lf 33538661720085) (lf 138550008840208) (lf 33538661720085) (lf 33538661720085)) (node (lf 1777863) (lf 1144001175226794014) (lf 1777863) (lf 1777863)) (node (lf 9224480056519836713138) (lf 950362886474530852) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 954862087250813074) (lf 10939121680) (lf 8781713131959281877052) (lf 954862087250813074)) (node (lf 68723570860061) (lf 756688302966538264) (lf 68723570860061) (lf 68723570860061)) (node (lf 1826975) (lf 9371846801737359360040) (lf 1826975) (lf 1826975)) (node (lf 136905641238745) (lf 1099000917242314812) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 417827) (lf 89620801241118) (lf 417827) (lf 417827)) (node (lf 57729796874309) (lf 9372026936926361485336) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129453998121) (lf 1117004865827602478) (lf 62129453998121) (lf 62129453998121)) (node (lf 8658083953) (lf 6936642381429482881036) (lf 8658083953) (lf 8658083953)))) (node (node (node (lf 1105927) (lf 3211577) (lf 1098968476816965668) (lf 1105927)) (node (lf 34637770743847) (lf 98959536390160) (lf 34637770743847) (lf 34637770743847)) (node (lf 5436465169) (lf 1117002666804314140) (lf 5436465169) (lf 5436465169)) (node (lf 140203773452495) (lf 1004406080123928584) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 43433863553039) (lf 3342701) (lf 8560136024794692288562) (lf 43433863553039)) (node (lf 1098981675319574692) (lf 918833285130780688) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 8120901717) (lf 954849988058759198) (lf 8120901717) (lf 8120901717)) (node (lf 136905641320629) (lf 1004417077253636134) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 6715326495144419672198) (lf 136352529055760) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 69823216705583) (lf 711652307095502872) (lf 69823216705583) (lf 69823216705583)) (node (lf 1990887) (lf 11543199790) (lf 1990887) (lf 1990887)) (node (lf 17114816747) (lf 1153044114113036368) (lf 17114816747) (lf 17114816747))) (node (node (lf 6641602578041397330052) (lf 878300894658461736) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 119311039013001) (lf 1144001175226662940) (lf 119311039013001) (lf 119311039013001)) (node (lf 136905372803273) (lf 7527091336166825705524) (lf 136905372803273) (lf 136905372803273)) (node (lf 3162371) (lf 8781496932788888633356) (lf 3162371) (lf 3162371)))) (node (node (node (lf 79790579942186610048679940) (lf 3178821) (lf 9445498668943998795814) (lf 79790579942186610048679940)) (node (lf 16107536552) (lf 86865311154192) (lf 16107536552) (lf 16107536552)) (node (lf 114912791199944) (lf 1135039055815114780) (lf 114912791199944) (lf 114912791199944)) (node (lf 70926084186193) (lf 950362884863918092) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 5435957263) (lf 3375481) (lf 1062952873400696888) (lf 5435957263)) (node (lf 105015642841239) (lf 113254932627472) (lf 105015642841239) (lf 105015642841239)) (node (lf 12765696388744587329562) (lf 9298275992726942973982) (lf 12765696388744587329562) (lf 12765696388744587329562)) (node (lf 9298262528114529304756) (lf 1044951123436044330) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 3959676955) (lf 1134996726496591896) (lf 3959676955) (lf 3959676955)) (node (lf 565315) (lf 94568200912920) (lf 565315) (lf 565315)) (node (lf 7315693637) (lf 918834391085056054) (lf 7315693637) (lf 7315693637)) (node (lf 139104664395965) (lf 7010501413119470108680) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 8486322021408760414342) (lf 138551552737404) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 42336231399437) (lf 100067101294620) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726059) (lf 9371864822732938641460) (lf 15906726059) (lf 15906726059)) (node (lf 3326217) (lf 1071934784022183950) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1597575) (lf 3260709) (lf 7674647256766074994708) (lf 1597575)) (node (lf 11342749833) (lf 1135019269370642508) (lf 11342749833) (lf 11342749833)) (node (lf 8707800064226900869260) (lf 139646432821276) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104396091597) (lf 1144050653250650170) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 5033517067) (lf 3424599) (lf 9002866883166711824422) (lf 5033517067)) (node (lf 33538661834789) (lf 1134999473395925008) (lf 33538661834789) (lf 33538661834789)) (node (lf 9002984002601856041108) (lf 1116987276192055326) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17248952553) (lf 1062972117136277518) (lf 17248952553) (lf 17248952553))) (node (node (lf 83418980840614172431630340) (lf 3506559) (lf 7674728343549600366652) (lf 83418980840614172431630340)) (node (lf 94300641405253634983526424) (lf 1144027563506122768) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 761885) (lf 7379517376979811090472) (lf 761885) (lf 761885)) (node (lf 66528306077753) (lf 140751649374264) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 2080612369) (lf 116559171977244) (lf 2080612369) (lf 2080612369)) (node (lf 8412670172895966150788) (lf 819738698957897752) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040927463) (lf 954862082686615598) (lf 16040927463) (lf 16040927463)) (node (lf 140204578824383) (lf 7674701293364533772296) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 4630683653) (lf 3326251) (lf 7010510435711887654948) (lf 4630683653)) (node (lf 15906218155) (lf 900803493189845008) (lf 15906218155) (lf 15906218155)) (node (lf 8781650092566125297806) (lf 1135007169977434140) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129856700463) (lf 9298276037806919712880) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 9887797112474035109892) (lf 3309923) (lf 8781496949281563050026) (lf 9887797112474035109892)) (node (lf 93091568025198314593337364) (lf 3892690960) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 2023635) (lf 9150395795362336374814) (lf 2023635) (lf 2023635)) (node (lf 64329148440629) (lf 1004417077119418404) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 3691192343) (lf 100066497314832) (lf 9445804925813288452156) (lf 3691192343)) (node (lf 11658900734477227950108) (lf 819738698689249304) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 827459) (lf 9371873823335123632168) (lf 827459) (lf 827459)) (node (lf 1121531563521933528) (lf 1044951124778221630) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1466531) (lf 89620801339422) (lf 1466531) (lf 1466531)) (node (lf 57729796874249) (lf 94568603435036) (lf 57729796874249) (lf 57729796874249)) (node (lf 108807456308923179341512744) (lf 1135020364117164078) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 8658034801) (lf 9445471633052583362572) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 9597689991) (lf 3359035) (lf 8707709969688055742500) (lf 9597689991)) (node (lf 61027123585067) (lf 112155286536208) (lf 61027123585067) (lf 61027123585067)) (node (lf 44535388905489) (lf 1080976068271767580) (lf 44535388905489) (lf 44535388905489)) (node (lf 1144046262788374734) (lf 1004417075240370184) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 113810124955783) (lf 3342703) (lf 8781505960878864318514) (lf 113810124955783)) (node (lf 34638441930803) (lf 1135006070465789968) (lf 34638441930803) (lf 34638441930803)) (node (lf 729113) (lf 1144001175226892318) (lf 729113) (lf 729113)) (node (lf 139104933028053) (lf 1153037514224697382) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 31337759285257) (lf 139651063988240) (lf 31337759285257) (lf 31337759285257)) (node (lf 69823216672799) (lf 7379409281792660979736) (lf 69823216672799) (lf 69823216672799)) (node (lf 1925315) (lf 136350985551918) (lf 1925315) (lf 1925315)) (node (lf 70926889558077) (lf 1099008066416705644) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 8412526040113556504708) (lf 107213658472488) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8560226109437932765320) (lf 819747494782369820) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9150666052579048063176) (lf 918833285130829876) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3227907) (lf 9445777877827245113356) (lf 3227907) (lf 3227907)))) (node (node (node (lf 79791760605869320014209030) (lf 3293509) (lf 846767993437749286) (lf 79791760605869320014209030)) (node (lf 92484965266054652776169490) (lf 954849988058529808) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1728595) (lf 1144052852273938460) (lf 1728595) (lf 1728595)) (node (lf 13577380161132323242064) (lf 1004410478438940684) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 5435957257) (lf 3473785) (lf 1044939574134423608) (lf 5435957257)) (node (lf 1107989974220161190) (lf 138546787074064) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 2056413) (lf 918828893258481704) (lf 2056413) (lf 2056413)) (node (lf 8121147447) (lf 1071972721200316458) (lf 8121147447) (lf 8121147447))) (node (node (lf 86871821664394) (lf 107212987154460) (lf 86871821664394) (lf 86871821664394)) (node (lf 1630403) (lf 954857689203769368) (lf 1630403) (lf 1630403)) (node (lf 6778560549) (lf 109962706092090) (lf 6778560549) (lf 6778560549)) (node (lf 9445872513900345000124) (lf 8560036922513145774088) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 22542605918217) (lf 107214597963822) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928820162573) (lf 113261241024540) (lf 59928820162573) (lf 59928820162573)) (node (lf 16846250155) (lf 9150666023434607001652) (lf 16846250155) (lf 16846250155)) (node (lf 3260685) (lf 8560136005003482988558) (lf 3260685) (lf 3260685)))))) (node (node (node (node (node (lf 155655) (lf 3195157) (lf 9002947934765865107470) (lf 155655)) (node (lf 31338833158153) (lf 139648916504622) (lf 31338833158153) (lf 31338833158153)) (node (lf 114912724082885) (lf 139649520484380) (lf 114912724082885) (lf 114912724082885)) (node (lf 68727060930637) (lf 1116992771199549494) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 110511187370117) (lf 3457357) (lf 7010609516003201613862) (lf 110511187370117)) (node (lf 133602945163411) (lf 94569274605584) (lf 133602945163411) (lf 133602945163411)) (node (lf 1728659) (lf 7600815249972386922526) (lf 1728659) (lf 1728659)) (node (lf 132507192107217) (lf 1153044109549633548) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10134659219) (lf 3391869) (lf 1044949469739221048) (lf 10134659219)) (node (lf 31339772813337) (lf 1080973869248479248) (lf 31339772813337) (lf 31339772813337)) (node (lf 1728715) (lf 1080956277062221864) (lf 1728715) (lf 1728715)) (node (lf 16712130743) (lf 122607492333618) (lf 16712130743) (lf 16712130743))) (node (node (lf 85837127663780156267462668) (lf 10939121692) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 97926681115941660810297348) (lf 810731499300438040) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443613413) (lf 918844286689706056) (lf 16443613413) (lf 16443613413)) (node (lf 70927023726655) (lf 7674647250169005228040) (lf 70927023726655) (lf 70927023726655)))) (node (node (node (lf 1597587) (lf 3227943) (lf 7010609506107596963860) (lf 1597587)) (node (lf 32438747488267) (lf 1135043458626453624) (lf 32438747488267) (lf 32438747488267)) (node (lf 44535523139599) (lf 954862082686615580) (lf 44535523139599) (lf 44535523139599)) (node (lf 130307497500845) (lf 8855365009061525962828) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10403045515) (lf 3490139) (lf 9445795906519405789222) (lf 10403045515)) (node (lf 64324987412501) (lf 11543199760) (lf 64324987412501) (lf 64324987412501)) (node (lf 729111) (lf 86865311285278) (lf 729111) (lf 729111)) (node (lf 8255348851) (lf 1004407180440879124) (lf 8255348851) (lf 8255348851))) (node (node (lf 117110136283283) (lf 13086457872) (lf 8707800054874742849596) (lf 117110136283283)) (node (lf 34638576115755) (lf 1117024657037197328) (lf 34638576115755) (lf 34638576115755)) (node (lf 8389369885) (lf 954855485616898088) (lf 8389369885) (lf 8389369885)) (node (lf 113643749955258445950812216) (lf 950373883201585212) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1946361873) (lf 136352529055772) (lf 1946361873) (lf 1946361873)) (node (lf 13490512007) (lf 1116976278525132824) (lf 13490512007) (lf 13490512007)) (node (lf 16040911015) (lf 1116992771199516718) (lf 16040911015) (lf 16040911015)) (node (lf 9408965512754617893054) (lf 8707800026287440527368) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13221568645) (lf 3227955) (lf 7674647265562168016932) (lf 13221568645)) (node (lf 12684992653) (lf 1116976278524854288) (lf 12684992653) (lf 12684992653)) (node (lf 5436465229) (lf 131948912001052) (lf 5436465229) (lf 5436465229)) (node (lf 110621361574202983892762670) (lf 1004380791356112904) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 112159649513604) (lf 3309929) (lf 882803388063350834) (lf 112159649513604)) (node (lf 134702322573477) (lf 131948911902736) (lf 134702322573477) (lf 134702322573477)) (node (lf 2023623) (lf 7527091324072197799966) (lf 2023623) (lf 2023623)) (node (lf 68727329169461) (lf 950352991003951142) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10268893319) (lf 112163272884240) (lf 9445669822222513602628) (lf 10268893319)) (node (lf 139100905971885) (lf 954846689523630104) (lf 139100905971885) (lf 139100905971885)) (node (lf 106994141370981130044981282) (lf 9298239969427482083368) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8389615675) (lf 1153037515835310142) (lf 8389615675) (lf 8389615675))) (node (node (lf 88255274414891845003001860) (lf 1080953531370700830) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 128107132035271) (lf 900806791724777500) (lf 128107132035271) (lf 128107132035271)) (node (lf 136904835915977) (lf 1117024657037197358) (lf 136904835915977) (lf 136904835915977)) (node (lf 17249067257) (lf 9445498654650347634700) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 13355835527) (lf 3178813) (lf 9445588739837034741796) (lf 13355835527)) (node (lf 61027123585039) (lf 138546786828304) (lf 61027123585039) (lf 61027123585039)) (node (lf 5436416017) (lf 1135020364117164060) (lf 5436416017) (lf 5436416017)) (node (lf 70926084202605) (lf 1004380791624548364) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 113260302033030) (lf 3506545) (lf 9445795913116475555890) (lf 113260302033030)) (node (lf 34638307680295) (lf 954863182198259728) (lf 34638307680295) (lf 34638307680295)) (node (lf 14564368537) (lf 8855364983772758523934) (lf 14564368537) (lf 14564368537)) (node (lf 139104664461525) (lf 950362886877184042) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 972861642219094152) (lf 107213927677976) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 140200551833759) (lf 9371657641756916432920) (lf 140200551833759) (lf 140200551833759)) (node (lf 8929278100447367282850) (lf 900818893063913524) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 114852675792889672121417788) (lf 7674476113383164837896) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 88859811084653856798556166) (lf 112161730093132) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5302231115) (lf 954855485616750620) (lf 5302231115) (lf 5302231115)) (node (lf 1925227) (lf 9150485879449511854132) (lf 1925227) (lf 1925227)) (node (lf 3449251) (lf 6936723447322287325198) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1138821) (lf 3391773) (lf 6936714443421567451156) (lf 1138821)) (node (lf 10920940896786378440712) (lf 1135014320561684532) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 114912724033677) (lf 109955994992668) (lf 114912724033677) (lf 114912724033677)) (node (lf 13429788193594314408012) (lf 9298276005921082507318) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 900812294652502150) (lf 3457359) (lf 8707709970787567370278) (lf 900812294652502150)) (node (lf 1089970077883973778) (lf 92362869374992) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 102762974726248130400632900) (lf 94568603566110) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16175194345) (lf 1004396184921784334) (lf 16175194345) (lf 16175194345))) (node (node (lf 12013756563) (lf 3506557) (lf 1153049056546455608) (lf 12013756563)) (node (lf 66524279136281) (lf 927853678659469328) (lf 66524279136281) (lf 66524279136281)) (node (lf 1663131) (lf 6715425583125804515368) (lf 1663131) (lf 1663131)) (node (lf 17114783927) (lf 116011093688376) (lf 17114783927) (lf 17114783927))) (node (node (lf 105014032031887) (lf 100066497314844) (lf 105014032031887) (lf 105014032031887)) (node (lf 117111478853765) (lf 1134990677302951960) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443547813) (lf 1135020367338766414) (lf 16443547813) (lf 16443547813)) (node (lf 14093889002893308969022) (lf 7010609499510527197192) (lf 14093889002893308969022) (lf 14093889002893308969022)))) (node (node (node (lf 1409359877) (lf 3424553) (lf 9002857866071852417044) (lf 1409359877)) (node (lf 94569476931722) (lf 711652306021711888) (lf 94569476931722) (lf 94569476931722)) (node (lf 12322920481182758551566) (lf 1144013269854748700) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 8855504637150434525356) (lf 9372026965513663807564) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 13624500363) (lf 3440993) (lf 9002812842170206535722) (lf 13624500363)) (node (lf 31339638464533) (lf 116559775957008) (lf 31339638464533) (lf 31339638464533)) (node (lf 12618104419557378146326) (lf 1080950779504082974) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 16443662515) (lf 1004396186398179364) (lf 16443662515) (lf 16443662515))) (node (node (lf 117110136283269) (lf 107213658325008) (lf 8781695117560772362300) (lf 117110136283269)) (node (lf 1548349) (lf 1144050653250650128) (lf 1548349) (lf 1548349)) (node (lf 138553297895628) (lf 8855337967672552390696) (lf 138553297895628) (lf 138553297895628)) (node (lf 136905775554793) (lf 1062972120223285308) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 303139) (lf 756694358199435294) (lf 303139) (lf 303139)) (node (lf 1646665) (lf 9150539907251877609496) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 136347495383086) (lf 1908841) (lf 1908841)) (node (lf 8658083965) (lf 8781695088973470040072) (lf 8658083965) (lf 8658083965)))) (node (node (node (lf 11074183301) (lf 3424567) (lf 846766893926121508) (lf 11074183301)) (node (lf 130304812884133) (lf 92361661317136) (lf 130304812884133) (lf 130304812884133)) (node (lf 62127843434569) (lf 927851479636181020) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507192058063) (lf 1004400582565707784) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1171471) (lf 3244397) (lf 1098976173398360114) (lf 1171471)) (node (lf 134702859460757) (lf 819754091852234768) (lf 134702859460757) (lf 134702859460757)) (node (lf 1777753) (lf 900806791725006878) (lf 1777753) (lf 1777753)) (node (lf 112434676557187076642734132) (lf 1004406082137194534) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 10671546503) (lf 131952334995472) (lf 9445795929609149972560) (lf 10671546503)) (node (lf 34638576148511) (lf 1143997876691763224) (lf 34638576148511) (lf 34638576148511)) (node (lf 1876163) (lf 9372080988917983051816) (lf 1876163) (lf 1876163)) (node (lf 16980599027) (lf 1062972121565462608) (lf 16980599027) (lf 16980599027))) (node (node (lf 99517413499013) (lf 1144021518340046878) (lf 99517413499013) (lf 99517413499013)) (node (lf 114912455598217) (lf 1080950779503951900) (lf 114912455598217) (lf 114912455598217)) (node (lf 136904835899593) (lf 1144050653250650158) (lf 136904835899593) (lf 136904835899593)) (node (lf 17249050865) (lf 7674692288364302270476) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1122313) (lf 3309885) (lf 9445831934216913190948) (lf 1122313)) (node (lf 16174653609) (lf 86864505847824) (lf 16174653609) (lf 16174653609)) (node (lf 132505178595533) (lf 1135023662652096540) (lf 132505178595533) (lf 132505178595533)) (node (lf 70926084202577) (lf 950352989259120652) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 44531361898509) (lf 3277173) (lf 882808885621522488) (lf 44531361898509)) (node (lf 93696104730989123407757334) (lf 1144014369366392848) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 761931) (lf 9150666011339979096094) (lf 761931) (lf 761931)) (node (lf 9298276040563618513076) (lf 950367284923760682) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 118757524668552) (lf 954852741401444376) (lf 118757524668552) (lf 118757524668552)) (node (lf 2105535) (lf 756688304174596120) (lf 2105535) (lf 2105535)) (node (lf 7047258181) (lf 1116991675178090548) (lf 7047258181) (lf 7047258181)) (node (lf 141304224719037) (lf 6936642379230459625480) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 819747502366670982) (lf 136350985904248) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 13758980235) (lf 1144006672784883740) (lf 13758980235) (lf 13758980235)) (node (lf 16040960235) (lf 8855355988668131672116) (lf 16040960235) (lf 16040960235)) (node (lf 3227913) (lf 801718802756026382) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1138823) (lf 3178789) (lf 801722101290909716) (lf 1138823)) (node (lf 11342766217) (lf 131952334995514) (lf 11342766217) (lf 11342766217)) (node (lf 130305886822541) (lf 131948911902748) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127639725) (lf 1135039055815114810) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1812045835) (lf 3473749) (lf 8560145025396877279270) (lf 1812045835)) (node (lf 31339638579237) (lf 954855485616750608) (lf 31339638579237) (lf 31339638579237)) (node (lf 9003002018649834406084) (lf 900814494077878302) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 141303419347153) (lf 1004407180038225934) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 46732801155093) (lf 3408255) (lf 8781505966376422457404) (lf 46732801155093)) (node (lf 11511025036863824265240) (lf 1144026463994478608) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 761941) (lf 9297969753449839362088) (lf 761941) (lf 761941)) (node (lf 66528440393785) (lf 127558314950712) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 999903581552459918) (lf 13086703644) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 7822338331541218279556) (lf 8855247886883911794712) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7449927719) (lf 98959939239982) (lf 7449927719) (lf 7449927719)) (node (lf 141304358985919) (lf 8707709954294892953608) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 2483134469) (lf 3244331) (lf 9445831925420820168724) (lf 2483134469)) (node (lf 128654337392778) (lf 810731499300257808) (lf 128654337392778) (lf 128654337392778)) (node (lf 131405532684431) (lf 954863182198259740) (lf 131405532684431) (lf 131405532684431)) (node (lf 1957999) (lf 9372081009808703979598) (lf 1957999) (lf 1957999))) (node (node (lf 9887580933094851559428) (lf 3162467) (lf 7674692304856976687146) (lf 9887580933094851559428)) (node (lf 64325524299813) (lf 139649520484368) (lf 64325524299813) (lf 64325524299813)) (node (lf 2023641) (lf 810734798238023710) (lf 2023641) (lf 2023641)) (node (lf 2007157) (lf 1004406082002976804) (lf 2007157) (lf 2007157))) (node (node (lf 954862087049461892) (lf 13086605328) (lf 9003074060844199149628) (lf 954862087049461892)) (node (lf 68723570810909) (lf 94568200765464) (lf 68723570810909) (lf 68723570810909)) (node (lf 1056849) (lf 8855355982071061905448) (lf 1056849) (lf 1056849)) (node (lf 9445854497302812360920) (lf 1153024867290472508) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1351843) (lf 878300893987373086) (lf 1351843) (lf 1351843)) (node (lf 44535120437257) (lf 9298275989428408090648) (lf 44535120437257) (lf 44535120437257)) (node (lf 66527500509225) (lf 1135019264605519918) (lf 66527500509225) (lf 66527500509225)) (node (lf 70926889590897) (lf 8559955859918876213260) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 1006706695) (lf 3227961) (lf 1153011673150717988) (lf 1006706695)) (node (lf 25841409253391) (lf 100059182235664) (lf 25841409253391) (lf 25841409253391)) (node (lf 62127843434513) (lf 1135017065582231580) (lf 62127843434513) (lf 62127843434513)) (node (lf 9372026984762366017742) (lf 1004407179635572744) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 43433863667727) (lf 3162479) (lf 8781496953679609561138) (lf 43433863667727)) (node (lf 1098981675319574676) (lf 954862082686615568) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 5973385241) (lf 1080950779504181278) (lf 5973385241) (lf 5973385241)) (node (lf 139104664576213) (lf 1044957720237375526) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1253401) (lf 138549404860432) (lf 1253401) (lf 1253401)) (node (lf 69823216705567) (lf 6641539518842936737816) (lf 69823216705567) (lf 69823216705567)) (node (lf 1892547) (lf 112161729380398) (lf 1892547) (lf 1892547)) (node (lf 1144052860663513322) (lf 1062977070374420584) (lf 1144052860663513322) (lf 1144052860663513322))) (node (node (lf 8412526040113757855906) (lf 819747502097350696) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 128107132035209) (lf 94569274605596) (lf 128107132035209) (lf 128107132035209)) (node (lf 136905372803241) (lf 9150404814656219037748) (lf 136905372803241) (lf 136905372803241)) (node (lf 3187075) (lf 9445579719443640451084) (lf 3187075) (lf 3187075)))) (node (node (node (lf 79791760533807327459983364) (lf 3195205) (lf 801731996895559718) (lf 79791760533807327459983364)) (node (lf 1466419) (lf 900806791724777488) (lf 1466419) (lf 1466419)) (node (lf 131955422773452) (lf 1144046255204073500) (lf 131955422773452) (lf 131955422773452)) (node (lf 70926084153425) (lf 1004406080392364044) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 1140957193) (lf 3408249) (lf 1071960072789655608) (lf 1140957193)) (node (lf 135801968418983) (lf 116553870163984) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827037) (lf 9372062969021915398174) (lf 1827037) (lf 1827037)) (node (lf 9298276040562678857908) (lf 1044957720505810986) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 85231410240267290920763402) (lf 1135014318682636312) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 581699) (lf 810742501127651352) (lf 581699) (lf 581699)) (node (lf 7315693605) (lf 927841590339813430) (lf 7315693605) (lf 7315693605)) (node (lf 139104127525053) (lf 8781388844198808289288) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1035927981061849222) (lf 98966985670702) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 59928551710733) (lf 11543199772) (lf 59928551710733) (lf 59928551710733)) (node (lf 16846282987) (lf 9298086853637220974644) (lf 16846282987) (lf 16846282987)) (node (lf 3178765) (lf 1152999578522812430) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1204363) (lf 3309861) (lf 9002812830075578630164) (lf 1204363)) (node (lf 15637749925) (lf 1144026468625399884) (lf 15637749925) (lf 15637749925)) (node (lf 8707854109071898132620) (lf 819754091852234780) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104396091565) (lf 7600977402648716738632) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 9597722763) (lf 3490135) (lf 9445588740936546369574) (lf 9597722763)) (node (lf 33538661834773) (lf 1144006672784883728) (lf 33538661834773) (lf 33538661834773)) (node (lf 9003002017000365523092) (lf 1135001674701570078) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16175145169) (lf 1071979316391034894) (lf 16175145169) (lf 16175145169))) (node (node (lf 83418980840616371454885892) (lf 3539327) (lf 8560172059089269456956) (lf 83418980840616371454885892)) (node (lf 11511308765289616048152) (lf 1080980466318344208) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 6241820749) (lf 7822239234749645635624) (lf 6241820749) (lf 6241820749)) (node (lf 66528305946681) (lf 140752454680632) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 253981) (lf 116561319460892) (lf 253981) (lf 253981)) (node (lf 5302198343) (lf 7379517368183718068248) (lf 5302198343) (lf 5302198343)) (node (lf 16577798375) (lf 1116991671687872558) (lf 16577798375) (lf 16577798375)) (node (lf 9445881521099734106334) (lf 8560145008904202862600) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 4630814725) (lf 3359023) (lf 9445480653445977653284) (lf 4630814725)) (node (lf 95119232770189) (lf 918817891967762448) (lf 95119232770189) (lf 95119232770189)) (node (lf 8781650092566125265038) (lf 1144014369366392860) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 61029808201775) (lf 9372063014101892137072) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 9887797112474236461060) (lf 3178857) (lf 9002857878166480322602) (lf 9887797112474236461060)) (node (lf 103915996995749) (lf 109955994992656) (lf 103915996995749) (lf 103915996995749)) (node (lf 1728663) (lf 9297969747952281223198) (lf 1728663) (lf 1728663)) (node (lf 68727597867093) (lf 1044957720103157796) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3691241495) (lf 107214597963792) (lf 9445831947411052724284) (lf 3691241495)) (node (lf 1423205656064065564) (lf 83566776254488) (lf 1423205656064065564) (lf 1423205656064065564)) (node (lf 876647) (lf 8855392010868080934952) (lf 876647) (lf 876647)) (node (lf 1153058410315186392) (lf 1044957721847988286) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 1351717) (lf 107212987383838) (lf 1351717) (lf 1351717)) (node (lf 99135754527527676485877828) (lf 86864505847836) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 108807751456828358694338600) (lf 1144027563506122798) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 141304359002361) (lf 747674507715854348) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 11208302727) (lf 3391803) (lf 8781496945983028166692) (lf 11208302727)) (node (lf 61026049810447) (lf 113254932381712) (lf 61026049810447) (lf 61026049810447)) (node (lf 7583965261) (lf 1117004865827602460) (lf 7583965261) (lf 7583965261)) (node (lf 1144046262788341966) (lf 1044957718224109576) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 86871016292486) (lf 3375473) (lf 9445588747533616136242) (lf 86871016292486)) (node (lf 31339772796967) (lf 1144013269854748688) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120901705) (lf 7527172388865490616350) (lf 8120901705) (lf 8120901705)) (node (lf 139104933028021) (lf 1153044111294464038) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 3825410057) (lf 107212584484888) (lf 3825410057) (lf 3825410057)) (node (lf 69823216607263) (lf 7526983234382605828120) (lf 69823216607263) (lf 69823216607263)) (node (lf 1925283) (lf 138550008840238) (lf 1925283) (lf 1925283)) (node (lf 70926889492541) (lf 1153051261945249900) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1368103) (lf 954855490918711336) (lf 1368103) (lf 1368103)) (node (lf 8560262138234951729288) (lf 92362869375004) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9150666052579048063144) (lf 954862082686664756) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3252619) (lf 9445795892225754628108) (lf 3252619) (lf 3252619)))) (node (node (node (lf 79791760605869320014209028) (lf 3342661) (lf 855775192826708006) (lf 79791760605869320014209028)) (node (lf 92487031319406406334308386) (lf 1080950779503951888) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 696403) (lf 756691601904173086) (lf 696403) (lf 696403)) (node (lf 13577380161132323209296) (lf 1044957718492545036) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 3422724115) (lf 3506553) (lf 1062953972912341048) (lf 3422724115)) (node (lf 1107989974220161174) (lf 139646432919568) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1810587) (lf 810740295393460264) (lf 1810587) (lf 1810587)) (node (lf 8523800631) (lf 1071979318270083114) (lf 8523800631) (lf 8523800631))) (node (node (lf 1946329101) (lf 92369915805724) (lf 1946329101) (lf 1946329101)) (node (lf 1663171) (lf 1080958478770372632) (lf 1663171) (lf 1663171)) (node (lf 15906709733) (lf 113261241024570) (lf 15906709733) (lf 15906709733)) (node (lf 9445872513899808129212) (lf 8781397851398063046664) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 57727112241189) (lf 10939220014) (lf 57727112241189) (lf 57727112241189)) (node (lf 59929625468997) (lf 116559775957020) (lf 59929625468997) (lf 59929625468997)) (node (lf 15772246187) (lf 9298239976024551850036) (lf 15772246187) (lf 15772246187)) (node (lf 3293453) (lf 8707709957593427836942) (lf 3293453) (lf 3293453)))))))
set_option maxRecDepth 524288 in
private def p35043 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6146ba8fa0a2b3047c8d18fa106763dc4246858519fa3e1c0db81d7057e07640258f671f2606146c5800f0af206c48ab8f85013246b41f9862f0aa6179c2f785df1f521c5412c86cf045623a4419c9011065455e2fa82349c4f3e4c2bc8f8b1f5a1d7438d86cf11da37563ef886b067d362e7b38fa10d2a35d67d3842308062fea67ec1b106763dc408f8f8b01fe1aa416f828110861f5c43a88e919fa468c7d083750af200f424686cb070e1c5438e871b075e3e947d6869d0bc533f67c582df03621aa419d8f7101fe0a0442187d710a607e410f8fa50e3a0c768ae831c8677047c7c581b7009e0cec7d3858b03b207740fc8211043e0a4c16582c505a23dec7d28f931f0e3eac0d8859505be15b43548d8b0eb21d747d686990c5a17bc2fa8fa91f0a096419281e504fe209448188448677013c08f8f8b036e0cec7b38dd505260b2c16282d11f263e1c7d58761036a1aa42b98d8b03b215242a585851f4a1c7436488e90fae208c4218d751ef637c413f832519fa3e126f8c2db03e135d60da820305be35d26c5c6a9036a362c7c54dd586763d9c027811f1f1606dc0ee81d50a9a163c1088fab1ef637547c28df105363e1c0859157026e04c40a484e702d937c6062809f1eda095c6a84dd5823e06dc8ac833b1ece33f605182328677180c027811f036e02cc19d81dd03aa464c2a685850b22163c1088fa10846100c7138fab1f163e9438e8df11ef63e1c16f91911ba90cee19d8f85009e047c7c5829305960b141688f931f0e3eac3b081b50d5215cc67e91a31b1707e4108821f1ef63e9416f871d0d9223a43eb8823108635d61f18007050133f67d58f870166180c08f8f8b036e3e84211840319fa0764108821f1ef63e9416f871d1aea362c8c8c707060212e439e4cfd823e3e2c0db85490a9616140e68fa519fa080c7bd81f31cb7005c119433b8132396c19d82cb1f25396e0598603009e047c7c581b703ba15342c8858f1f423eac2018423232235a2211c42309f6107208fc1b7048a090412182391f4e3e4c7b38f85234a469c7d08591023e09b40ed411fa34e3e842c882451f4e09047c982431ece08e47c291a5013217ac149833b1ee2047c7c382c71f5615cc7d587611ee200d40c280990bd6396c8d78611017a46c646987ff91521ffa8d7c18506f60fcc1cc839d09c6126c2958a67035a05945a6411f806a06141bd809903660c9407f822d10661f5c3fb8805017a047c1f9848907390cee14985eb03660b141688f871f560c943b0822d10661f5c433833aa34f090c7b382391f0a02641228fa70bd606cc1208f930aea100c01c91a7235a3e1c192822d10661f5c3fb88cb017a18440c287611ee20b447d551ad80720dd416282c71ee23eac0c2848d017a0e248d5c7fb235323cc43c51a784863d9c01c82451f4e100c2ba837504823e4c11c8f85234a02642f581b3036e469c0ed854d0b1e3eac3b086111196233c3eb87df106621e41168389064a12347c38e271ee1469e1218f67007209147d384030aea0dd41208f9304723e148d280990bd606dc0fc8211043e3dec7c58fa50b2a469c3eb87f710a621d446580bd07120e14308860d030a122419b85b11ee20c7c0ab8138a34f3e9c7b384030aea0e041ba80990bd606cc7c98823106622dc073822b045a151c7b68259064a1a947d48f87051e006400f810b01c63dc421a81850556107461251a5813217ac0d981b7002200ac02981cf009e3e847b883750aea100c0c280bd0fee1fec3eb87df106621e41168389064a12347c3919b1f55074e0278f7100963d9c015800f06ea06dc2a585690b16163c0e98fa71f56100c246838910f21f7c3fd88cf04663e142f58099017a18440c2875906923e4a8d1c1b700a616440ec51a181323d9c049919f8486355e02580c493cf355c4f3825904ca3e147b680a9045d467646785ff91e6206a057c5ff015e08d28cdc6af051d464e8c98f711f16466614c82b31f0e3eac8cbc58f232b1abc147801103b9464e02781dd0a9a163c7c58fab23230a6c7c38e2782160a3a45dc7df1176151a70fcf6d1f5202a42fd82328c63183422dc8331202232a22bc289051600442a681dc889f18c42a5863481cf06cc02d825703cd0396072801701cd111622b8e27089e116c2228b1a88af115c2278b0708922c0a22bc4571c42112c712445788c6115c70f518f95b62c843638b2c9c4f11a422e84511c4d113e5878b13089e2c028c6c0590b2a079a7d1cd471a8a1afc69f4f83815217d411b4d5b96ea354408b8d5a8bcb179412c8fa9076a3e8a2f2cf85076a3e0a2f1c5e50a92178a8bbc53122ed462e051823b018946262fd865a9cf339e473d84cca30f17f4119516ba2d6066c8c2c17b00510f8e2ca81e887bb0f8c25a83dca30717e42fb8512a30313ac0b6517f915a170e48488928b83170c29d85c0a2fb2424456440587ce10128bdc1b7037208928bcc53107460fac236843aa2ef0e8c21f517587d610628b9c6b3051d197e2fd82368cbb197c2a9865ca2e313b40b6416f82e60cc4194416582de12e40b2516f8bd6182a8b6c5930bda19128b5c14b02f2066a8b4c61522cf188c2b351658c2e18942b3516384f20bb28b0c4e1061e1c9a8afc19502f204c28aecf7102b63e2a8adc0a1014a144a8acc55f0a96013c0ee515782160a328aac1af0389) (ReplayFast.packedGroup 6 0x159c0148711045b054c181411f836e163c35781dd00220a3208ec1b7023e3e2c19d8f71023a0a4c8cc41d3904a240c41a411d86763dc408f8f8b036e0b8c10891a31f42074c19c82e51f0a04747ce82bf03b200340f981ef0b460b6c1798fa51f0e15bc07f822d064a3e4c1668fab091a1c7435483b1050108b608f82e305ca3e14108811d1f3a06dc15f81d9001a07cc2d38fa90bda07bc1798f8700963d9c04c82db06720cec7b88543108e1f7c41b822c823b0b8c19c821103a60b7408e42bf86763dc42c78fab023e0b8c10891a30b0a0f744298f8b1f4a1c742b4854905ca3e1419c81d31f4200f41ba81b703e207cc02a80651eda026c1f182bf1f3a0bcc7c380ff0d52002c365833d0fa90f8e16d833b1ee2163c7d5811f05c608448d1858507ba214c7c58fa50e3a15a419c81d3023a3e7417983e285cb08440db82e48673084408f81b703663e14172c2e503b2152c11842e5801a003c0f9855304650b7610881d3023e06dc15f8f85046208bc2a5800f03b10afe1918327057d074e08f91a31f4206dc0eb81d303a9047608f82e3042206dc08e800f002e07642a481f2857f3e1c15f8f92823b0cec7b8811f05c608448d18fa105ca3eac24685791f1606dc08e804b03b216142c58fa51f4e1c7416e83391f260afc1f1cf870d52150c1d8c6cb10860cf648088e886733dc424685791f161d8436788eb0fb621548ae831a85bb15241718211036e37c208ec33b023e0b8c10891a31f1606dc08e82db05ba3e1c15f8f931aea162c0ec800d03dd04767b3833b1ee2047c171821123463e841728fab091a15e47c5811d057e3e4c6ba81850b1618d419e886b0fbe23b436787150e3a3e942d186950bbd04767b88fab091a00f47c380ff0a86210c3eb880502390b96171821106763dc408f8f8b036e163c0ec81d700960b1c1668f671f0e3e4c0c280ff06420b7413e88430fae219c19c42e386763dc408f8f8b036e3dec0d882e31f56163c1d88f9d05c20b947c982cd03ae07740fc821f001e00447d2859507c60ffc0f288250fb621142a1919b1f0d150e07f827c87ff09542a18f8487c7466c7c3832707fd0b961d88f9d05c63eac2c7811f036e0b941908f87058e4652172c11f1ef60ec41728f8506763dc41f18f67030a06dc7ce8bf10a87098c1308e1e87c73dec08f8f8b07623e7417082e31f56163c0d8833b1ee206dc02580a303b207740fc821f058e3e947c3859501fe09f442287db104a079413182330bf63ea21d8c2e31f563dec0d8833b1ee2047c7c583b11f4e150c7c983e31f0a1514015804b00a63d9c7d08423030a02642ba84031ad246b405e8f870fee03fc16f83250fae210c13e454585c63eac1d885431f263e9c1f18f850bd6163c7bd81b106763dc408f8f8b036e07741638f8701fe0b7c192827d108e1f7c41b91a104590f8e1718fab0762163c7bd81b106763dc408f8f8b036e17940ec81dd03f2087c1638fa51f0e03fc16f822f012602a40518f6d1ece016c01a83e3104a1f6c3ec88450016151414045e59f4e06dc007804b00a608cc7b38fa1084617ec20189e71f51150e7d3858f023e06dc16681dd0096014c7b38fa10846115e2018d6887ff08bc7c243b187620dac7c943b1823e06dc1728f85063b17d411842e585c63eac19d811f22ba05945bb82c71f0e0c945bd42e39ef60cec7b8811f1f1606dc67e8f87063a0b6c1708f9d05ca3e4c1718fa5043e16148d181d91f42012c2468f67030a0dbc71342e3823e33f47c382db1f160b847ce82e51f260b8c3ae885a85c7047c7c582030b2a1c742b68cfd1f0e0b6c172833b1ee2150c2df83af10a61b3c47487d710460b8a172c1b7057e115a171cf8b0e3a15b419d8f71040616542a185bf075e214c36788f10fc6202c47787e110f616ec17282e305c221a41dc83b11f410ee61bd80530b220e621d8c33b1ee20ebc429811f1f16080c2b68e5906ea0e0401e83b907620e24257889b113a1fa43f388ab111a24642f28fa707fe19c429c45e591ae22dc33185950ada06c42c5862f0bce17bc2fa85471f523e142f286a70cd6039c3c5864707ce10b2434c33b1ee20fcc4348fa106ea00f41c448699f263e2c1708f9d06763dc44348fa7082e3d9c01a818522ba0482434c67110b70dbc7d64853891212347d0880786f6014c2c8839a8a87047c7c5871d0ada33f47c3833b1ee206dc46087db10d2233447586cf0d92122424685431f420dec0298591073a07741f982bf100e18447d348079f26105c7b38185067d0c767bd833b1ee23e2c42d81f9043e3e942b6871d0b2a201c244848d1f420dec029859107360ebc2df88c50fc2216418e48079ef6216c10f8fa51f161c740fc81b106763dc418c885310aa1f5c3ed8823100e0f8c000800702390c7618e8f8a90b70cec7b8811f1f16468c7d083750af200f42468d8b1f4a1c742ca820322b21b3c3ac885b10461f5c43a88bf071216ec1f986630c0e113c7d3485b9f16080c0d883e3000e216a08ed15d0239216e7b88f8b0632457442d811d0fc6202a8acc20311d61f6c42a83188c6b3d9c2c58fa10af2047c0db87590eba3eb434c91570c6a3e141f980992359362e19d8f71023e468c7d0857919fa3e1c0db858503b2075c007804b057e3d9c7c981851b1635d48ab91591f0a1d6404c863507e646b26bacf671ee2)) (q (ReplayFast.packedGroup 6 0x49fe15982bb209d49f61e584cca4f7054417f51bd8d8e46f243cc60d0fb71f6c43c5279828a46028dec47f0a4e0cdc8de52779132243a93ac5850bc146f63b28119237949ce0f09094a4e31c0c39d873f0daa46b2937c0a702f949a626d87b924d149b618686fd0e4d49ae37d87ab0e8a149c19b86c124d3241c3b248f791ee1c8a933c12d24494996232867ea3fb06dc8fe52638ea21d3c2b3526189fe14443c0488391f6220a91cc6df2471497e39488f512272454489878aa4bb1c1c92dc6df0e7546d63a483510dfe1e2a42fd1b510bd4966383873ea4af1d241a8816ea4ab1b7c39c5253861a1bf4394449b89ce126a7d4c53506ce3ea2248c47f0921238647c88fb11c147de27291f699ff33fc35352518e7e1684266524f8f7e4936381873aa4731f2c91c4f7f85aa3dfc16b449b8dd6126a925c47f0226124a7bfc04f03b1226645a88989eef3ebc7bb81ff1efd222648a8888a4931b7c3be52458df649128abc1bb22ad491e1ad9234a48b18ec33f878f2392237a8fbc48123ed490e25384a505dd490623f84d502321b0c2918492892f120424b515989024562471c8e511c548fe25c84cb0e7548f638285c50e6d48ee29987bf0e061e8291cc6a724721cea8fbc6dd23ed126e240852b093548e630d861323dd48de3e591c6a46b0784177484191ca2102919c4810935241e39382fd85fa241a918d21d0e4d049e0978127005148be1f58512a45b049401442fd921223da17dc2fb09960bf2408c811116a243a915c7470d8248a6199876487870f0c39152278e1e4832912c1492447139c0b4520d8a661f0c906522188fe1afc249521f886603928e7c4ff09ee473a90ec5c311ed486e2758168a4330bb41949217909a4856484885ea38b1d148e2484b922a212a3f4c7e91095484e8e488f4a4231c243868566a41f246c447c8e5111d48363a687a0a4171bac295877ca2c71bf41849162a4131354293847f0d7e1d940c0849282df09e40b7449b825a126a903c4df0b621ca2902c4d908ca14e2901c5a30bc10f0e25583c2a4031c1c39d51ff8b9a159c30987510ef147f62c281d6a3f714d41b091f900ba06628fcc53506c247448ae81790051107623f84d10a7212442218381083947de295849aa3eb048c01451f38a221df28f8c2b72099213e47d884ea3df1c14380856691db23cc47651ed8a660d943d08511032947ae3aa87530acd47a624287530d69479e240852909354796240849a892f0e2c24b51e38afe18b28f0c481092d22ce45a88b299ff14b42f7868319fd02460858288811f023c0068090a35b17348d647418b3a15fc3a051df819602d47eb51dd8daa1b8c2b351db8b021bd28ecc7c706ca0dca324c6490c9a159a8ebc4ed02d1475631d878ca3a70c1c17651d18a6a0d848e7c15103292f5e27691a6950f2f5c0d58a8690a321cc42851cd89d2175439f4893a36a224a8e5c8ab2393245448951c78a5a18743bf51c58dfe0d743c551c3869a437a8e0c3a307c146fe4848906a37b242c8dc8492912b22543b288fb121546ee13c82bc9103224c4848880a36713b48d951b991f622528dbc907236b242448b51b3828a05a28d7c59d0f3d45f68be8906a35b1c0c29985c50ace1d54324879ea34f05240b451a589021b848c18566a3431b4436d8566902b22d440a480f9212203a47fc8b3116a23fa8ccc1490e1e0bfa8cbc7450ec9465638191938dca4646272873aa2bb05ec0ca41c5807e07128acc52907161262411c079104624043f54fad8b5616a42664fab8bf619627d4c70f0f410a3e2b687190b75043e2ad855f021e0a3a7d3c55f0aa6017c0f94fa180923e768ad80c49f17163424a86f69f0f15fc2ef4f858b02177a67fc57f0c5d33ee67d834119fd230e170859711853dee390866b0b753dc62d38658819b161c3be40cb8196003c0664f6d89d213327b3c4ed02d5396e2d385fb1cb607da72cc6950afe168c10c85de9c4f028c1174e1f837a0bcc2d1821903e123560de88d49be316343774dd58e361b226c5c5ef04a535d634785de9ad317b412f809b04550a460de829099fb168c10c83e290db236c43649e7946223c60d58b3491df06a452748eb8b3a1962474c1a717b9235608582c9233521560d785710e42070c18c881912062152468c09b04ae08aa466c70709d2176c39e481b9baa206a461c1af03f6098c0f2489b9066205a43ec8a910f9223619c881690f7060c05b486981da2942433c0a30bea08d611d82349087199442143a7874e00a242dc0990179214e1ba848d070d211e0858845837a0a3a421c5e90c1520d62c085e08e831a0c2f047398e7212dc3a0482791e6230a405c5ef0c591fe648187f8900b14b43be47e9922a23d23f3c83705ba039a3f2c3630cb11f8e2ad86588fab1f5400547e183620b7c13f47d98fb2002a3efc19101bd1f6e47988ce873b0dec20b839c8faf0dd42bc848d07111e0e0db804f059607723bdc90110851a9e3bd84fd0f05191e1bd839c8c6b01ac26646318f3219622f2c8d10a8b1f842a245a58b3a17822a2c86d03060cfa2a1c59d0bbd10de43d83ff91b623ba1d8c5eb0366026420183b087c701940f943b18c6208aa19ec1b7232d0cee3f288d48673240441142e3836e014c2c881da85bb1f7c413406786fa019c21b85a507590afe2f885f30a2507b62b3802903da) (ReplayFast.packedGroup 6 0x4a7a9b5d1bf0ec94da631d878ea6cf18ec33f53658afe1a9a9b1c5af0d014d863a291bc9027204c218535f8e920d543c5535d8f9e0d0c9adc6df26af4d5c3535359814608ca946c05f25194d5e34a87389b0f11842338d86a6ab011c323535386fe144a9a8c58f0dd94d3e1c0841aa69b1f448e6534b8ca210e29a4c6c724514d1e38387c7267e0d8c39f87a10f4a1b8c9a2c59d23d54d0e2ce85810acd4d061aa91d4a67f1f1c92652298e8e48a2450c8a110fa0e122e9c70f0caa4cea1c6c5d3071a0f6299ec5db0e7d4cee1b191eb0f414ce643f8820a66f19543298566a66b47948f0877902564cce2c48398a66305ec06d8192a65f033c0c9532d875a1332443c1192061101628f8405110e123a995d21d0e454ca62aa86eea64f16341ca4911865221964328910a64b0fbc21053238d5a1bba990c14701194c7e04f80c4a63b0c24393531b874610e298cc14902d945a68b492630ef14c5e0448164a62b19443cf52878c364a1a989c3e711094c46287841ea61f0134986c58d07354c2e27693098bae1cfa958c51709a211641c192b0a60f175c39c53058736162420f51ff8f9647fa981c06503ed4c062db9252a2eb11bc8ba52ff819e469297ec7bf0e9a4bee381879ea5f31bfc95545d18ba2159a1e1c883114e0f0a97bc5910c8d4bd6265816ca5e7223c45852f1828a05b2977c3a308ed4bb62f7862ea5d70e0435b91e0a5d30d9c0ca5231a462124a973c04d07314b06960891aa5cb10ac9078788a5c7132c0ca52e18a42045c3638492a5bf0544387836705fd4b762868420a5b71c3c1b387a6a5ab1bec96a4813911e204a96cd2630a25492e35b924aa5af4b4c1ef52d58c721e22969c4c70e7d4b46023804108454b3e02480c4a59b1c2c14286b4a59713cc3c452c98ace4b1e1f8864b08714b1648b91bf24d14b0e270831324d54b06447842ea57f1d1437d8788a57b007c09848818aaa1bb21e2c3c51102123a953c14d254d4aee2fd8232a5731d2437d87b30f154ade1d1843aa00b035480252b5808e0e5a1e1c6bf0b620f0a945c5870c59225e24b838b2515221e4438896a2ff145c361917ea56710c4907878ca56312442e192af915a14e2956c6fb25571d143c552a98c0e19f2953c28302214a962c683988def0fac21c46f18dee1534378517f8a7245fc24952a382960442950c5a703ed4a7e30186a6a53b1d243c5527f8e1e1e82938c583073149a62938747066a1d92116c1eb0459491e3038678a2c31ee435f9160a48b014c2c881dca3f71d343cf51f987ce10aa8d6c2c5042a0c028d2c3eb0875463631d835b0f1d45ae2ed83dca2bf1c1c39e4e5b87460f62713c043008e126248ac061099924261c891e09207161c2c48737098e0f62480c6d3234923ee276927091f3146c93448f38f624912472c15123f123760a891fa90ab082442a48db8a6a45aa46bc53522bd234637f924691931f148d648bd857249fa0e2c57d03890c760dc831c908715ac42148b98476389a45bc1bb063908d60dd8234916b06c446848a98376396a439c205231908c60dc823083c706c40f14281836a0a0213fc1b504fd09f60da827c83cf06c40f341e583620792115c1b304550e161ba8384870f0dd41c3438986ea0e220e1c1af038507260d781c8892711fc249448f88fe123a0e3c1af038d07060d781c090cb21cc432489d916a22723eec8b50fb9002e479800a8fdf23cc3f7485791e6215a44fc903113d1f6648187d890ef240c43b481992062062443c8e5110d20c64728830895f23ec257482f91f620ba453c8fb11f12036484880c910b2454442485d922a217241fc915107d21c643888dc914b21c4464487f90e221fa0bbc8a902ed200e45488028fe722a43f9485991b62162404c8db1011151e48085468fab24043ea48a39202235a2a3c8b70a8d228645e8546913f22e42a344f5914a13d244ec8a709e9221645084f4901b228c27a44af913a12ba3eec89f095d0fa644283e882ef20340bb400b8fba002a94dc59503d306c40f4449789c614a424b5299828a06528b0c6fd22c146be29991aea4b313b492c515d8a6a4572048c1bd01211f5e01e87d69ad306cc6b443e383720f8a7c1c1bb1f05466e0de919a867b0b1c19e411f858e047a8c3c1bb230d45ce0de91728cbf06ec32f41dd836e07720edc1b703b50e561bd839487370dec1cd46b5890a1ad2088c4870221075e0db81d683b306dc0ec41d5836e07520fac1b903e907de0dc81f6845f06ec11741f3837207ca0f8c1b903e107be0dc81ee893f120424f44998902126224ec48109390e5e1bd839687330dec1cc443b8a6210ea1d6c37d075908de0dd8236a52f06ec1184233837608ca21ec531087910e62988438887f14c421f44418a6211023d3c5330f4d1e7e299879e8f4714cc3d1428d837a0a32144c1bd05110a2e0de828aa47b05248b841998a6a06620c9c5350325065629a81948f4314cc3d047a58a661e9291dc74d2475489e1b19226a3d31c248f448678376219a67ec1b919f902be0dd80ae85cb08e417251ff8e761ce491e870123fd066e29a819aa52b0e94266529387d6107a948c5d50e6d065e29a8196a51f484c393528d8082022a945c76d08454a262aa85de85df04f417751af8e1a46ba943c61324214a162658168a50714c41d184cca50301bc39e85af0789))) (q (q (ReplayFast.packedGroup 6 0x16242c686a6a843314c2d98be0a83f2fa42d88be0a6b317ec9ac541d9532506e0d58be896f32fd40d48b78a8330d340f09096a82f10ec32d541585b2504e0858290a82309d40638252a81f136c22f940ea4231a0c7c3510b8036007490851098b160762883d107221619c4884540f8f7a1c9aa05c1a5177950260cf8cd4a7cb2b640d58c28a7932a2c0d58bdaa6f324fc0d58992a66b4f240d681a314e9075e2c781d6a41b4d942ef46e78f861b9c1b9516783562a32865d0cb147206a452b50cb835a06ac59e4c3983562b82574cc3903562ba2858d3790e5142be52c81a5178942b60cf90a9835629d280bc085010200a2373c3450dce2fdc7f7c1ab154d1b9e37383450686489c4f2827917e635760d58aa2971330ac62482791875278e10e81d48dcf1f0c1a2874d0f461b9c3bbc5fb252d1b9e91383430f864f941a2874d0f4648ec3738777150e35bc6bd8305218a42a45c48d5c8eef1b9c90684b7244e0d0c3e193e5068a132c3a687a3247635bc3bb816d010a02044f14d759892356e0d58afa93c727c44f79407278a457401447778eee2e041838d7a8eef43148548b89171a06b45644719803e04da373d20d0e1a489c4f181f10dcd1c260d58ab08dcf1b9c4f1920d096e489c1a187c327ca0d14265874d0f4648ec0b68169008607543848a87061a2792384d0d120ee410c54381ff21961a3c2f183d70a6e4322373c9e3244e0d0c3e193e5068a4834386874d0f4648ec37381350e121ddc38c8d5b202d1c6691387c30e9a1e8c1a1834527ca1ddc38c4709a16242a4390871b215a42bc2c08d748dcf1f0c1a189e32476489c38493e5068a4834386874d0f4614ac3bc86e71fde1ddc85890a90e4235d485647778eee2e248624fef868a2dd24f1d22706861f0c9f283450e9a1e8c4f18feea2b7456c9ed80c496eb2fc40d48b749fdf09cc86290d121522e243de8d6d958e06ac60b4b8984aa096c83b93031fdd278e13989e316ee0c246048b8783562ae25bbcabb0356302a4f1c9e3061227965fa81ab1549278e6b689e31ac60d343de90de93c730840d58ad08eef1ddc189830f1ac51dde5bb830916f11c6638c830f06122e1a38ccb8906263652384c7c30e9a1e8c1a2868904ea1f0c3a687a30eee1dcc90684b7244e0d0c9f28345099648ec4f1816d02d2088c04480850e3227bc3849335026e4f14a0347098bde1c3438484b70c46459c4f2837b2803478409b49e38e9a1e8c2f793e52476502409a940b2802278c0ee940da81a503c82582b32015503e15882af203d503686790170576410aa05c57f0e322e04871c1a918051c6638c90d121d61c7487247198e32438c38d90ca8e331c8438c90cea81312dc9f091e10b122792a03cc03033e32724f2c025004e48424f1c9e513c64842a02c58b03ad500e0248136a803004c00a9210a607169c98153ff8b3e1c4a9fed3fd08c211ac5d553fd948a117c51f53fb83562cea9bac7a30f4a1c348f545d98bb24dd29fcc1ad14a94a7637d929ca7ef146429c53f58a32117c29c53f381ba036c01453f1809a4fbe04f80c6a7db013c0298498a7d7155c2ae865aa7d3152c32d53e783ee1c342d387a6a7c347849f091e4a7cb0a2c35986b10f414f8e8f291e102164f860288130a7bf3eb40fb53dd875610ea8acc4e322b14f6e024804d09314f66931877ea7af4f140cc8197029e46129c3c04b270d4f563a38764a7a7027c07153d18b7a4f3e4528820a79b1d2409c53cb897213241ef53c996b6069451d53c7834a28b28e3c7cf238d4f160bc814b03294ce699c8384a54705e495151678bde459a9e1c52d0c521dfa9e0c1ab148d0af69208119066209e415e53bf974609e45d453bd8b7a01e49ddc7f3118d4ee692b885f23694ede2198476a76b1ecc5b353b38c3e1dfa9d8c119205d4ebe37e86fb187d4eb625b84b923d94b8e27f84fd06ca4b8c9d5c3650f414ea63a386070ecd4dde2ad862e9027035c409818c90931ee428d9376857b212415e53a78bfe1fea8ddc84923754e9637e86fb1c254dde3609376a74717742aa86f2a743013c9cfc58f03b94e769ce835f06aa330a9cecca506ae368a9cdccdd06a20d7465353998b6223ca703d3991c0e38441aa8da6a73333746d7834f196133761ac834d06b633729cbd2130e514e563c791cb0a710f1e1e983c709994e4e2d0859f09994e4628b8492975f13745d7521da43a124a9c7d36524c52ed65da81a319e5380e9c28e030f6a37f29b2c58126c947c63de8cf29037206c0e1491f923e4e3c8f890daa71f0a841529062923f41bc48f913ea71b145c2358138a71718dc2218438a7131bfc09cc1390a714e1e2c5825103b94e163de87b31c014e0e29a853306d14e0637d86fd15dd33d628b923096c72d8c67a4f639ebe1d847b1537fa4ee465a9bec6c315b94dee360928f8e8a4a3c3c547278e4e4de647f853896c706b40d28b6299eb291c0d18a80880b0e0c20241a1976e33d40d08b2c923f0a74875485190a2247a424c899109146ee19991ba9bb31b0c3608bb09baf375c35f8dd8a6ef241c9155217827a09e41a886ff24ae485c1765375874611c41f05373811205248c053718baa4d3439c84c70dc60f849aa83d88dd31ba435351758c3a45d29b7c35d06be354a489c707269904e648988aa826b04e40088134a6db1afc393529f8d6e) (ReplayFast.packedGroup 6 0x32bc31c9456864714c4299853504e236ac6df865d06ae32b465786391e660c8c77f54639ec63b4272fd46316713926724820d040e3afa724ce5f04123922a37c04301193c2e1b78f0aa8c7068c5df4f1f85e63d8a785cf0b28c61d6440d8f1f28de528ca4f8eb71d8608f41258eaf294239aaa51c23d0496529aa4fc81b03f207ec103823d0496528ca2ec4c3098a14d425982f305a60b542c3949f02da3954727945d1c99527e02f804303e6527c045546f90363d74a528ec5a8de3b12a52c75b0eb207e426181fb040e3aa417982d31cca017c02181f301161524a4fc5550b46419409686ec9ccb399472a549380be07ca78fd4a5293e3b14a498f1ea94b08f412594a7294a39ac7578eb729423b0aa53cf111e363b94a508e72a94b07e410481fb040e3d8ca51cedb1d9e39b476494a1830603b412f8a52a93f51bca498f5d9eba3c42a49c1f9041207ec1038f631d5151be75b875f1d813d8e0f881ef0b46017c72f4f0d80be07ba785c23928c63c2c79d8f331dd2097c3d78dbe9e17091411c84c50a6a12cc3ad82c705a205a4785875f1e0a51747864f0b8a6a3c2c77d4e659cc21d7c7324f3580be1d762d181f28eb71d7479a8f3b0eb63cba7aecf190ebe3c7a3aecf630ebe1d747ae54638a6214cca314ea99d9e3b7c3af8ed8990f1ebc3d98d4a903709b47548341103614c429a827106de0394a4f8c871d2a524c7514c87990e51baa4fc5310a66197429a80e5153e2a245358a951532341406b8e9e9a0b18ec31c8d04a93b060c799549b81da02da754c26d1d515266075805700e93aa675485310a6a52640728a8928de3a5aa4ccea90a6a45bc74b9499190e29aaa4cc53101a2035c54a4ea98a663aa4a4c835f06a634aaa4cc5330a6a32341aa8c84990f14c429a80d501a2321aa4bc25d04b63a7aa4ac7af1a99524e0c184c30a6612cc5f787b30f5e2fac8238bec83db130c26281ec850b1cf43e941ed85fe0a0c14281eca9233acc7488ecb28b2523e4469470a91b15ec35486c8a9174e9c05b4f5f9eaa3b147af8f6107fa19a42f4944aa91307cc00e8566a90f0164a3d5485842e520e02f94738b4e07ca40dc3411035519e02c81e881d314c429a805d01d13d2e7978e950aee51c444681c29cfb01740714e798b2616f240dd4670526130426184c509663d2c73e881710420ce419d881b047a08ec73b8e811cf215dca418e6d28e63a0c2f4947506de3a1aa41c23b0a6214cc8b78e6728e2518c741547180b60994a3d516f8a6214d4072481b8526519c73e88210676205c4198f4b0a6214d440d8e7b1dda3c8c1258f410aee45bc7a18d6901ca3a5a8b7c5310a661974331869122de39c63af8f4890370a4ca338e7d10420cec40b88330a6214cc29a826d04e20dbc0728e710cba3d847418f33049651c47ad85770ebe067c40d4e719ce217b46b48ea31cce3a541258e9d0aee51d2738ce711dd23c141258efb0aee52062f494758cce1d7c3054f4b8a663d2ca3a826d1a5551d6a40835f28e952067a5853504da32127a5cf4b06aa51d61368ea89e9714cc7a5853504da32327a5c35706a609b46864ea98a6614d4742cd031a1a0d5c63f4e7d835e07140e081c3006200ec2b8857b0aee51d4754824b1cfa391473494811d093aa67308ea91eba3d2ca40c495287d51f629885330d121972a3acf57049639faa33d46728ea51f2a3fc15f00e951f675785310a6614d4136827101ca19747448ec304be51bc544547b8b2e079a6dfc5310a6614d465a8dbf01a62b32a3cc217060536ae2988535194e36ac0698abca8ef18642b35475a8ce08ec73554738a6214cc2fd85a70cc150ce3729432a8e314d42998c8d0a0613dc3d487af0efe322aa37c5310a6a31fc0698d04a8db2294416546b97da067c64554698472090c7385467a8d2519a5a8d46b16a206b4535546b834606945185469839614d40cf81ab14d5519e0e5853528cb2eec0d28a4ea8c709c432e546182b62cd2a2fcc85033e2f7a785cf0b28bb0c9499a545b8b4e0f8aa2cc0370381515e7998e830a6a062c076818314995156298853501520194074506589da1cfa7cfc2ab055e41827bacc01033e326a175c2eb0412081c7cf44ad86aa0d7c64a42eba0ca08347ba42e985d612b4174545385aa1254169545180720e148d580b8a89f00c48aa544d80d6019421d544b8aee511ca24d19d0c194f462c9857127a2511a343c5ef0b4e1a1c219865aa88f00dc8aa53ef879e0ee290bc87f0fe941461839216a08f1f3492d50238c821e32216c39f089a10b217ac2f52046414415190c8a03b01049f75011980a06a45c142f585ea4074157904685eb0a5c14c9010821b043417a828ca88b17bc315544388f610e2a20c4e50a561b748f0464f8c9e0ea421c52ad8f564ab296cc52d25b150fe1e88583008e0e6aa19c4ed025a479ca19849ca87b15fc2c38736814f04240538028a87713649f3c51b0a714d063a49340a5e701949f3442b88a618e4a1c8789094a12ac29c92f3085550e648d891d111e22cc21584a30a7150de26c8465027150d635487e0a8671c1c0a4873d02d60e66023858307a20e62a18c1e106b641faa17c31106120c4c5b6542d83522d82a15c2710cb150a60d589329f1b24bc0d589809efb3e340fd82071ef93e367c681fd2105509e47188b0a84b14ac2968646a847)) (q (ReplayFast.packedGroup 6 0x1dfc3ad42f391720a4c0fc82f30a6214cc139865d0a6a039473984f706de07b428184c5096622dc1b4877f05b60c8c111816d10aa21bc73b8e810ebe21b2437c1ed1d0e52744378e629d0f13dc281877f03da0a4c4368e871d8a3d2c7544e8789ee140c3bf886d03063994437c15f166d21567438f3b1d463d8476f818304ca21ba191c4f70a061dfc14981f90a6214cc32e853501ca39cc26184b3044a1cfc75980891d7a0c8c7af8e8686470c8c42a4ebd8a62140427b83cf084211da191cebd064539ce73994911e350c8e29885330cba3d6433783229d7b14cc33b87211d7738f475bc7af1c7d215614988549d670a4c298850109ee11e420f84451eaa21567a68ebd10aa3c52179c217043209cc1b788b91d660bcc9c14eb3898a12cc0b681ed0a060b4c16a8eb30b0e17d4119862d001e007c90581329d6713dc25984c30e7e13140b685030efe3acc028858d092a04cc376801f0ab608ca759c4b309861cfc262816d0a621404260853509ee10841ef8477088a3d547a68f150e422d8a45cc1bb11713ac6300856690e706c4439475b8eb621b2755c05f01153a3e9e785ba9d173a2c7478ebf03f63b5a747c20304123aaa745cecb1e2e07fc7594e8980964422741c54b03b139fe051822e9ce31614736c04b03b139ae2d181f09cd316141108e51808a0762724ce491ca23aca730c81f0fe601d2728ce5104163c5a72fc7f3103d39762a9862e9caf30dc622835118e1393e0c181811cd121b64368535033e38a60d48b649c4714c428084f708860fe420c8e29089a388a722c3d70b49387e1eb808c9b7f067c66c43b18aea0ec26dec5eb045507b61a081ec9b57068c5a44bb58f6a3722437c5351cbd21b629a8b4d1073068c5e9481b903645bc744481b83f207ec10482071ec645bc745473383f23c4c75c81fb0412081ca31460f8c7236f22f2c5a703e115166e785058f7a372a191c5330a6a2ed419186410f66371a191c5310f6638c20f6c73310360a4c29885330a6a45bc0f68e9504e2197479983231dd2097c7a243238a6214cc32e8f331e2208e411e823b1d6e39140fd8ece84cf0cfc05b87ff10dd07b62a281b922de1ccc40d81f9052614c428285010a6609c432e860f10da099c78d8ec3039e090c0f680b11eb20834731805f03de07cc04585570052048c9534267a2de1514436829310361ccc307827104ce07b47578e4704be0c8c6d58eb9064a387c75841ed903607e42d181f3003a005c00681f10a6214cc32e81b90a0614040e882450bbe18048ee94891ce207b2133d16f0a8a21b4149881b0e66183c1388839048609141338e9d1cce3a6c2f2884284cf0a4c40d873322de1514138860f10da20e4122850309ee51d4133825f28d23bdc7768efb06de19943bf818318e920e629885351d5e20e4723486d8526206c399860f0a6214cc138865d03f206fc72386111c9e21b410482071dee097c1918dab1e7e0c9478f8f0890db14c429a8ee51073097c6b48dbf1b7620e431c886d195a067c19f4e4f903614c429982710cba18440fc85a303e6017c72782071dca097c1918dab1e260c9470f8f069c9f393412f83231b56395c1928e1f1c9d18460fc86111e35183e298853304e219740fc8239047a08ec3078f1b1d86184610482071eb23cd4731460f83f239147608e6b1cba17942f488431d7e168c30786110cd215a42ba8ebd0bc20f3475d4e5d8a620fcc1fe84771d7939162988e451e3239cc2f48577006e0724410833b0c220fcc1fe84771e2939160fc85310412081c722805f03e6168c73f8f57006e17a42bb81c910420cec30883f307fa11dc7a64e458a62391473080370bd215dc0e48821067618441f983fd08ee3972723c1f91d223a2410482071d363cd47234545a2de206c14985310a6609c432e8e6d0a8a08e496694751d22517474545458526206c298853304e2197473687331d0651d47488e8f0bda151474581fb1cce090c7444545813208ac2a28838a8eb14c429a8f449d073a7c76d8eff259a090c1228e831eb617ac45a883910da527419f4e6d9cda3b2474f8edb04ae3bfa764cec904ca09647474ec99d16097c7644e6d847208f411d92cd292e3a2c7558ed91cda099c2bb85e9006e3b440e4836f10423b7c19d9474a92f0994748945d83f63a22966cedb1e3607ec7614f0b898613141814ea180ca07ba738c5030a6614d496683688e6709c47388759103607e429885330a6a197478580e51d2a3a7c3998ea30ebe3a74122823d1d123a3c12e82591d2e3a2c7488209040e51747b147338eb214cc1b787d31d2e3a44a4b8e8f047208f47448e9d04121d8474d87331d4131a6298853318d218f463b54578f5e372a785c5351e163d0656381a5195d3c2e29885330cba14d40728e9f1e1632d431c8cac9e1714c4299865d0a6a039474f8f0b0c7206945664f0b8a6206945614e718a6214d478594571e463d047388f4304e23d166df8dbb0c722b0c0d28cac9b7714c429a8ac7195e034c6dd4e718a6214cc32e86891ce13d0678594571e463d1440d4e718d2239c47a0549f8bd218327a2c7590a6214cc138865d1e86099412f8ed11dda0b9411e8eb91e821d843af8f451e921f4c789873304123cfaa2bc5310a66527c133825b04e2197477f823b28ad527e29885330a6a09c41918dab1b7e197411d8357195a) (q (ReplayFast.packedGroup 6 0x1f4000807e894b1c94252872a9da70b6416986af05213b464dc89bb00513b3e37d87490c724b92215c7b508553b2e29293a89d93136c8bf49038afe240a47dc7c511f5388e2fa8e229d8b0a6ca1a4ec38dfe46320a5c14b03253b061598f9e975f136c5d743e9a73a1e149cd437986f20fa2751c3431d45327628b8c9c892b163424a4ebf842e4a3275ec59d2421278e02289e29d73054497444d789ae4b820e2c1af03890c7611e831c916f08f445b4eb385a24e823c5c6fb0f153abe90284651162238c34049078df6241c8cb4ea985b20b4c35786ec9d4f43d47e4840321dd3a8e3e68e9f8dbe1a9a4f4c9e913e9225636388949d37134429086bf0f72225644a849293d327a430389ec9d2f245c8df87629d2b245c8df91969ccb3ddc732820d0416414a748c7030f8e4192745c37b0ac2153c273849923c204b43774e878eae144a741c4ed267d05860b084cc9d0350348128297202539fe2da94189cf719642204e77843a0762739c5110efd399e31e8639141139967d790a303fa41aa731c19f1309393e28c940e9c9b0dec1be84eb07bd363e0cf81a5124d28a600a80230189273e299848306fa26de38789b693970dec1bf852d0c3a10824bcc37f06fa4d2a4b1c7a90ace1ef43dd87b512c625e42b389cb145226b46c7819f139d3926276925c9b1f009c36f873906860dcc1b0829105aa363c6c9c21f1efd289e10f8e709397364c37383651396067c4d349638ace1ef44b149c589da120c1be8707136f052426649638f6a1eec3d4896312f3289c51589a90e06067c0d489cd12ee05148f649638cc61ea400a837f0906009c01189790a66489c373874d051a0d940be82370a2614ac296813712c625f44d387030346257c276816520ca1cec3ba87711ac2088ca0849638a561b9c1b292270f52067c0d489cb137e26dc4e289bb12c61c0c1988279023213b480c87750e7525e63da837b002a009c51489ad288204dc0cf81a9139e46cc4bc4e4782a20c0a711c23d0c5d372e1b191989b270d0c36f837b2882005401392271b220a4409982d69b231b7c276924e9b1f1b7c16a8d8d848a1a9a6c2cd851b1a414c14e90f69b1b0a5c14a905e9b0b412486682a921ad35860ee826d03b508d605182349abf1f1497d4d59a88a18ac2f8879e993b134429c4c8788c64aa224ac495073517462e485d098d316742fb8566976b02a495d475f895a2d4a3adc19f14d912b60d68a6c873b068c59b42f3809a16241ce42c987a2106a142c1ab179d068616482f3050a07b43ad836f176a45bc75181a1095a31a2262c22304e912b68b78ea31d223a5428184c309ee12cc256869b0d3e1dfc74e8e9b0e7e1d7c3908d90895b45bc6438e9f1d46130c29984b304ea085c1118ec90e7e18446b041a1a2de3a8c29885030982131427b84b302da14dc74c8c871d3e068413a847908ee1054207877f07be12b410c8ec883433a8c7488e950a06130c29a84f709661a6c34f877f1d3a3a6c39f875f0e420682643c5310a661a4c32e4c698a6e3a625dac5310a6a31a45da80e51ccd31a6298853501ca3a525dac1ed0a6a060c5bacbbd10d30694528475ba2de3a5a399c31f02ae2d8a2a2c5450c231ecc3da8dc6895b12b42998bb51ba112b629987af0f76372a179c28503da14c429a82f306de12b40678531098614cc25987330c22097c7648ee51e0a1d6c39f8ef70e4236343208d928eb7168c10c881b03e62a1c757805f040e3932308ceff04ae3b6c3ad881b04323b0c3088a869037168c108858503b200340f9475b9e363d8429884c30a6a12cc7ac873f0e42363406b8c9c8e6714c4299865d28fa09cc349868f150e1d6c39982571dca080c77b475b9d16520c724473389ee140c3bf84c10966468c1ec87331db23aa476a8e231da51cce29885330b4e1d6a179c1ed050a14c42998eed05e63ae4399825f04ae3d0c76885a704221d6e0f98661001a3a0a399c5310a6a12b2179c1ed0a6214d40df82f3095b356464780d315410bce0f685310a66097c12b8f431da219742d382730d1e19845438fa71c910a160f688b7050a0bcc1b942c983da14cc29a82c9191e35841ab8d54859307b42998535059212b465042c983da14cc1af83531b090a1617981ed098a12cc643828502d20b246af8f231e263a9c727815b166d0b2617981ed0a6614d4785945516ea206c99a84ad06a63282142c2f303da140c2618533098a13dc25987331e160bfc11792970592005c2a9878103e609cc10c82848e67321c17981ed0e6609cc29a853101ca206c3ad8d8e903739ec7918e97030621a23adc5310a6619740c5936f1cce3a5474f8d61030631a2399c2f303da1d6c54387331b1e062c8b7881b1d211d6e0f6875a9b1f14cc29a8ca1191e0d6c6494d5f8a6614d45bc8b7506b20d6c6504c8783da39fa55aca2f03562cca42ac19f03464f1a3adc22f252e003c74142f38eb60dbc42a82e505e607b428184f70efe2ad47628a871eba081c7328fa7252d2ad642a82e528aa0bcc0f685310a6a2a1c6af8c9f1b1e035c723486f815208ba42ac1ed10aa003c117485589ee0dbc281875b0efe07b41798a8710aa21b47ae8ec503f63aa2436cab50356301242ac1ed03b2152c94b475b83da22da191cc871a9d0bce9c182f30966130c1b784c5043a05b410881ed0a0613dc18088b7058e) (ReplayFast.packedGroup 6 0x436415490cea9ef53dc830829721f153de14a829d20a9389622a8e24a99306dca648d60a9eb0c140f0827920ed53cea6d8368895722248e484aaa9e30d841b954ef83c209aaa62c7050e02159c8d094c4a9db13b439d54eb808a3582a74c035030a02da806d00d054e4152996cfad26593a7e2fe9296868f0d1c74f4e5b88da396a989c5192625539e0848130a597120424286f486b31bf41868358a0d31c3c3d344ab886210bc25592ca9bef119422c844d1bfe37cc8348df6a9cb1c3c11b85fd0f3d538e0a28198a9c300b42b5840329bf0eec1c254dda042409415b900ca9b713b40a4923d17ae1c1ca6cd259240223541118f350601535e38187c52615212626d8848a6a34d4416b54d582da017c10b81f2a90705248c0808711b93a5e28d84db0df61edc95681391d2e24643399482a9a7054c17f4ee582921c1c77254d18b9e171c8f554cf8f964732a66c01b0042037a484c6e109ca2422481c4e912054e462689390891f1344247414b82f2052a20ec5170839456e240915aa6e313a49b843c389a60f0aa1bc7b5286d33d626a8cf4878b134c1e2533b8e1e4cea712c46b08ce3892969c4e525a5532e35786f4a5a71f3436e9200977312d49694bb397662ee244ac51b09a22252a64c0150acd3ade3a28766851b121c242828c9c0b2c9c3dd8b2c9c033adc70287bb1c013ade3da87af1bfd2ece3da87af176538d618588d09c6738cc3dd87b51c6d38ce71a87af1c65390e72187bb1d6d390e71e87b51c850eae1f583aaa3cf13948f351ad8e0e0b5439c873b0b0a12e42748301235a480aa63c637269553162e68738a9870d7c95654c18a3648aa6e0cac508d637029a9c48326a54d469a882d2a97f108421183eb08f152f628d9196a97745f43b3448f8a2e123aa5cc487090a0a42237c3eb08de107a917c531245d0e4e1c98498a96f456446a8496a96b45e42ee54b390ee23029a5c3eb08da4c6a850c70f06c61e92834c3eb08de4d2a7d2cfa520d207f485054b18b623aba995d32b092552be1d484cc9eff14647bf521d89b6145c361921d282147a68f48648a95b1d2492f52538b66494aa55c013004a04c2a54d36f22f54bd60188577038d1256028849490e312dc97a482d90e220b2932c5b124c9497e37d925ea94f013c0ea54a5a84e19fa5b8cb6901ae2dc2a51c0cf22f152862d9867ea93b0c4493552358166061a1acc13f06b248d279fc6c11e7d525e0248132a923154c31654899232520e4538722a69f22cc44c8539091e110c9a744a586221292a3ed2ad112648429e7c521279d51d61c5841aa8d3243c4599204a8c70174014536d89aa4db2980c4df26012c5601881c696172c8c585838316294c16982841aa8bb02140948164a8ab46c430654458a9e00a2a1acb3703962cd2a10c06501bd507e08992118a424842252c5b709494c8e48588a728210e46378850d09fa4c8c1c885870831481e28d872789b61c9a6f8c4991be247921dfc5b109be229c1df84ab240d50461889410a4e316c493845d981121762a0cc71125294b8637d817506ae1d24970878b122e246490a88a70e460ab414d8328a82b0b743fd54118b66129278ad11d08063f3a71dce3b1e2a37fa1d3c37d074d4bae54b86bf15391cae3fc87ec877f229c441872b25d60efaa07d3370f3d4f3e08b8894904721cc02c8822a78f1afc3b253a98e1a1e9a8fcc3e71112221425491f8a743012c7b053298a924ca29ced0f9056a41529cdc91124514e5e2a785610ddd38ee78a86c31c754dee7d681f48c57152431553778aae15843898f049d0f15842ae837f1d0d4dbe2a885590bb94cd62a785570bb939ee2ab837d0aba0dfc73d531d86d20dca98ac5510ab2177a918c4d524614bde04f92eea437486c04652ef80ba037a974c30305f61c2c42252e580a64bda27ac4af09e94b8637d874906ae497a966d1af24194aee02781da865b0f5c2f141b5836606d419652a9a82a0b52953c09f01bd4a3637d878b0b664e5a942c1ef03e201a47d64f598a9a4dda68fc7c31eb12e865d08315061e347a938c5b31a5948861e69270a4231354910518d807e15f41c3887d103e0712315c5530c552e865b9830d174145fe25b84b905fd1ab63568756a2df01740454e978e8a3a5a884c36324fd433637e86fb1a45156e2a5855b0dd9428e3a387451a5541ae2c782431cd9414e122844ea0930bec181814d10893d8e11d8f629f5f163402686469f3f1c3c3d24e979d2e4ab27bfc3e7088e1904a1c878e9eef111c9fb41dd8b1607727b1c0a301913d862c781da9ebf1bec9bd4f5d8b0e1bb21d5c3ab08813d663a6877e9eaf056c74d4f199e3224127aac7c926293d361aa81389e970d5c94e4f458e92118409c4f4387be4bbc1ee4f3f8dfa4c72791c0410606085c78fc05f01193c6e2c786ee887b10f422083a308f53c668e492ac9e2f138c9414f158d7e1b046fc4f1384961dfa788c459160d07360e682d882cf389c0b34f0b85fa1292784c5b10b662a42783c00d001e037a782c37d0906133277fd4210b6e507a77dc51924093bde7c3857f1cb904460a181109ddb12c425f81689dd312dc942406d828e01b2772c1bd03720c0276fc4bd090a21141804edb87c20f6c2c186469db30174020808c9daf245c90a83289dab11fc28f880c8e4b26744cf802880ff264c4c7802880fb))))) (q (q (q (ReplayFast.packedGroup 6 0x10c46e8ae725f2217c92b47cb8e8e48ac3608905273624448e48ae704ee1e2c1b091991649030e57b87cb164254a45308aaf2a1a2c943a484db0df6147409c9535162214b49ee80c316314f762298271163d030ea868b250e92136c37d851d027254d45888629088625344a583eb083e030c060953906622b5ca9b8123005203749ee55398166543459287490f16245c40784db0df6147409c95351622110c0b98187022654de1f5814502d2059425a84eb087609b476c553588be2c7ca71c271155d4a1e943868923f51f2ea9494e31236238c48b92152a562c9427687cd15ee25344a5814502d205b402188dd15ce1f2c58f863b14c2495c56b8ea324aa180c2d7867a8f97252c4a6814509da05b40b4804311ba2b9ca958b2515ee1f2c56b925714c154ce1828a968f970d0c3e54f479e8e4a1484f54e3aa562c9427687cd15ee25344a591b526824d7c5738b1f0df2052492e930b2a520d849f5819886170c341858b212a56290a194c747066a05cc194523986d60dc488251d58e8a4752811c64107ce50e481147cb89da48e21a3c61f0f960d1a4c5c98b29c554c603581f2aa5f23243a98d5eaa5b1bf442449118e8e24443b2539b8e8e09e4199939aaa57378ca94ca7d2a4f067c53044ab895622aa2cfc77d0e721cec2cf9262aa4b1f3486d9063052e43eaa91c14701064602a90c6e32a3f15fc39c54ad86aa52b2a47c44727ee4c4c45548a186ea2282147c671051d1f9e3f388b4a9031c0c3d24eb18906121428385091d6110de2bc843690a7160c1cd46cf87f20edc1c24437891a214c21b86cea0c31a7c1e385e2a09705242759418a03f15dca4081c9a33a0722805d48f038d0aee06280a103250ad600b800f01190a7e14f82b505760adc14e901e857329540d28bc0853f402c14f9061054e411214fc29f0572412a805d00b201e0a8480942bb856a4064152902e856b0aec15a82a321b14ed69da951d8f661ee459853b5834a06b49da551b802e003c04555198cd2527a8c5c041231537be3548280900700cc6f7807881b3026c6b480d9100620eaa8bc571038d263616f898caa2b07ec0e3551383ce0014115419b8a22066a1d3c4eb074e00a404183daaa231eb4643550f8b86044c9c8550d86ca1b9aa85d1c9268154263d68d44aa0f01749e95445953606ac5f553eb86c2054494c81791b364ba425b83e305fe1554422532182d24c840b253b18d2a178a08dc0ff02354e169038f4308f5485e7cd83bb2245481e274847aa1630fc42204fa98032007c0714dffa606169c07293eb0cba196c7d4854b23d537ee201944a8c5718ac7c34df98d8e4ec26fbcdf70f7a1ee46a34895866622526fbcd450f76352a6fac7b90f6631f2641c19f1905308e3dc8c229bdf397c0e24ded833e27226f4c4db216137963dc86c10dfa481a6eec7b90f7a31d2612c0a9046d308e3609206941f1eec70a4a0d80be07da4c6c3390ef6519c2a08280821f15bc1dd807d242e0e12033c10f1bba019c25b8de3028a0d940ca84ff278a1b9c6cd8ee9002a3a2c09b498b9b360652087c067096e05141b28195131626346cd40679bc6541c612810f028a0d940ca86e723da1f240338a0d1852262c4c68c2d183e309c28d86fd0d7e23fc61184eb1b3523fe26d85b1240a23fc3914a0d9bc6541c1b28145032a14443d3863723da1f2461286e71bca283c5068dff0a3a136c6f688b111c6366c25a84eb1bd237dc2d8867e9bdb14e42358adc9bcb37740338365028a06548f687c91bc6541c61281ab1bc937ae48788b319393796293893b15ae2b6435f9269121e22cc6cd920509d62b4a033c14506ca065428887a70a1613fc8ae93c50a6a139c0b384cd00ce0e9c6ee898a9bc705143e3870323d937868f68ddf896e366a6eec1ab1271376e2768d9b82da05a402e8043014d36660db944503b535c60228d198b0a076a612cd710f661ee46124d179a2e1b9c68c4c259b321b9c6128c2e9b3330b40d58adc9ae30d949c282710f6635c2612c1ab15bd23962438481026d043e0a291d106c213fc287851102f605e40cc92e9037201944729509290600a4a85804302da21c425a82ff108a466c0878555184a0dcc7d481f304da09cc0718349270a19643bc8d99087130963d491d1028a0d840bd817903324ba403281b911ca5424014950b008621c40b684cf00a2012408994830a22143c27f8c250f861f3c6ed8d9b083610846ccc4430c064f946cc8c271bc61474a584d99993a22c44718517296219f46f5863b1b31366e6f68de11bba37d46f785170df61d24a1b83551b35376e28c8ddb1bbe378c6fd8df90df61d24a1b83551b39376e28c92b11bb637ac6f286fb0e92117c09c83551b31309634b8c252a1e308c6f18ddb2a1a37a2a87c7a92562309c0d58ad6984b37b46f98c251bba54363a383351d351a5e20d84210d0e1a5c3d387d2aa1747440bd8179028a0d840cc92e900ca06e4472950900523ba40b282ff010a21142aa83e2aa13158400a8845026e3ba417f48e5828a0d840cc91d102f24ba403281b909fe059c472898d035624eaa83cadb035630aa0b3c4e70256059aa82c6af051506360ba813f069e063295dc2d12575540e02b802d01d601e2a80c56b0b2a0ef433985bca9ff15bc43994fd870a53ee43b8824a9f3003c071523389ce48caa7bd4f72096) (ReplayFast.packedGroup 6 0x179438691fa93df27bc3dc89f293e327d43dc89f0a7af06640cb84cb0a224eaa8f2c1f11d4207bc2ab800d27ad2e0e011802702fa4d4a46bc4712635147e5c187b91701117628f845c871f138c8f091e5071e235aab4cc030f66301aab3c6d30c911de615f8778aacb15fc341862c9bdf0a6c6f7528b8bde1a2494555638bde1a243175221881e4882a36c6730e3a0ef410685c0a3fb0574017807a9f3b16542de946d01cd1dd602b80330aea0edc36780f323f91dae3b587751f395586020931eaabf0ce446387f528ce16fc187807a931b03fc4c6555d84460f4415a52038432480a73bc0451ced556e0239332aab30fec07c8b00a77716fc9dd807aaaaf39a439c5555a9661702aa9d45d0051554635b84e523c94b5e27492d6aa9f33f439c53b38f9e0d149d952db9d72144496d554d8e0e13b492c88350e75552e387830288a30e7c2288430a567190495944ab89563272a1cc4d12713145c9c4488988aa1904557878f09e250e2216c7b309b61134279842d1112223c455891b0a7213c43c544f389b61bec27984ef02714a3e35f86fb251d552627286e5267d479e37291e6aa8f005c06355458bb654d2aa1c52b0a2520460b28ee907ae419226fc811030d101626f86bf08095506382870122c954fe3729232aa7b4e4c2f0553b89d21782a07c4e90e064cfc39f86e30daa5344a07553989d21cfa811c519088e408aa9bc3550c821d243c8553589d20f82a99c4330cb93216642835306aa3232642cc8506be34aa95dc58f257554ae54c87b5153d54a626683cb02d9549e54481ab17b1538ea718355151e544e0d58bdea9c72a7ca6fc1ab17dd53760de81b905f500262b794de800b002400282df0502532e2a081e880070014001949181ee51fa43dc0f710f522d62cb85ed04b2544a29fc3391066039c29f88b4a7bb130425a84c909764e4c11183cb0bc14ea685c908d04ae3ff29cec1f10bca4ea29bec529071610629b1d13d2182096484a52318d8648c299ec7af165d4b3638384ed24b21cec2c094ca8d671acc28952c381124602960c1430246475a89dc7cd1d461ce43019362814302840635137803600840715131a26e44ec3329130a4ef088c0b2527382920c0c0b6816900be51ba664ccbb19ae09e466451fd90fe1fd403b518fa35602f271ec3bb28a126de29989b69c7716d45844915828e245271cc549292133a68c78ce9018537f62bd8b149b4738ec71e8dfd0d8e38e2173c32704aa0b9c6d14ce98d7e4df2673cce719d218f46794ce78c8218ec6734e9f9d3e1ddc3cf4f6d8bc2177c3838f6ca3db1394295859ea3ab1afc9349277242145f687d906303f642528b9c68f2a5d41160bd81928dd30b44374504386c20a4276bced70e421c6c8984ed7a27e1c748994de1840e080481d4b25a11607ec82c4b238e9a4b3245ed4dd117a4e7215bc2b720850a8615094f696432c8414d82b120892c8682782a521852c7e10f91fc96330d8c387919922e61e82582c53306c61c3c26685090f41117622e838307891ba60b2827304e2394230dc61b0dd12bde83285811d052b9e276933c95af1a34a974387805e15b41dd848d070e52cc2df4ac58aee511a557c64101aa4b043c44a978f6a1bec47f4a7d8e0e0bfa4a6c14905fd252e3e69254902746dc76547cb83c2421a1a3c39f1025030e8ea952714fa030c59287cb068e1f1c59086e71646146c3d494e3163e25344a59299028a14440cc8d9b096e13ac3d38b050c6e11949028a618b6252923e5c0c3164a0d94a94434794c2030c592894d12961f2c58c830b86ca051494c8de10331030e061830b0f5e1ed43d98b23163e2c841a38aae948745f49fb430b958a2bdc1aa8aaf1dae290c1858a6081872bdc56b80c315ce2c7c8ea952b164a1ed45628355152e29826edcddb03312b9e57380c32a4e29f41b08a610f961f44383814929da4194985830305fe17140f980192335030e590952914c2030c3e5c1a91485030e3e58b2315ee2b5c573927323da2c94562835501851f2e57b8ad715ce49cc8f68b2514c2147419881732586290c3e58355158947b626d8a610a3a05444a6894b2a1a1c3c591922b0352243c52191ed1166520c3e48539160a119458f52738f721ecc591950d16492b9e56b8af715ce549c53e8a6102e60cc49398b21061254b4591950d164a1d241a887b3162149ce56b8af714c20cc48ea952714fa051457382792a5613b48eb816d164a0244021874906a21bfc92b8137242a4f1448b8791158a18ec58f836b218609cca9951d594863b5e0d48a60962309e476b91b486172a5c1858ad6952f030c5918af7066a2c42185c30b164254ac5928af701862c8c19a852727ba25344a58a970fa22c7c8ea819f123a29f44598145240a475c58281230252548c014836f22b92a5e0f684ed04da3ce454b94db15ce4a14939430b95ee030c59183350a4e4f7438a830b164a4ab448b9215237e0ca4915926904ee2b5c35b82d50396074454b8271163e18ec2d987d3227a150c899430b82e62c8c19a852706162b9c0a483630e1e466488d90ed060609dc3e4832912222c7c431871d1166445490285a3160a13aca6a430b866a2c641b290ed04da0c2c54b53dd81862c8c57b832f0682298456b8b1196222c660cf8a7c962305cc293894d129605143e58b212a5613b48eb8b2502da)) (q (ReplayFast.packedGroup 6 0x488e3d592ad0d7e4b128e3c14506c20d941a591c723ce488c60c8c1d130e26245298c1509b61ecc9d787490a2e04e422a846708c2304c6078c1123eb45e4a9184eb24f2036c0b4804323e9488e13891ff83562a828f3c12d2445471e1a591cd04e22ddc8e38bf0a3a70c2487d4b8794122ddc8da8917237e2e1c60c8c1b298230225c3cd93170d473656681ab1839471e0d58ac915721ecc6c951bba2ea28d40d58b38a2eb06b4871c1a914a5431e0d68a52878b0f141388bf0a0a30d841b2834b15762b3455e87af0352364c51a8ab9025a46ca1e2c3c50fa20dac139836106ca431c0a284ed02da46cc786827103562b3455e8a890f5e0cd48be8eb32aad0f161b5836106ca438c0d58abb159a2b2c8b883c52102414455c43c5a2e21f44139814509da05b48d985c500864d5c36d86dd026e0064012802702f202349318193246e3ea423883c4a2e31f449ad50e383562af2864cabd03563032863c1a9210306ac51a507783562b2a282c7b30a0940e63da8c1c941328243d987b91ba128266e787af1b99280660e8c1714022f62502c1a9181928063a4928c93fb1eac94749f986f627f45008a0913124ddc4fc94411b261ebc502486190c246e42495011861a302a0acc1592042057c7b7415982b605647c44fbb83c241fa5a9c7cd0dbe3a8c1a187392a422d4a7dbc6fd061a37a26b7c30d060a35ba7acd0e5221e0b7c8524e63830606047db4e359f76060c82d4d9382e61d241988b109b0f1f3c4f54d7f88a618e4255413d86a204f26bcd1b517ed04f637f813d236935de3839308827b214409e827923a5359ea94873c893b04b424e4d5d825a479a64dc14513e702248b8488d911a513a202c0b508092376ab792b502c91dae25b879e88bb4fb49cf4395898e1c0496441f58c6a4cb209fc1f503560e5409f8ab70f6a2ac21cac9f3192a1ea422e94ed0e021c1c39c84ed1aee326c2ea93070b9a2a1c3b5893312622a8c5528aa9136247fc18280c30a5a2aac1ca8aa705160e0c13c90c68ed706ac0fa445d83ea04fc6bc81f51aee357464d81f513e61b7422e84c18356030a22ec1f50d6e27cca148c9509da04649c8889110ba067c0d58a6d12620514553816d23ae495c02188dd15490fb66c38aab08b22aa21e2c5d51afd07d66c98c9513e613b46bb8c9b0f5226144c18bf313622ffc0fa930729da1ce490091ff150e1c042e685d517ea0a2c2968bf717f20e5413c830517f60e0c86341f583ea364c64d87a913e6325427685c5130a260c8d086130db6498c1e2864b07e2180443790b0878b364c64d898513e6260c4d88a51192a13b46bb81a5177a05148eb816d008604dc0848fa9032507d66c98c9b0f5227cc64a84ed0b8a07d44c289832342184c36d92630d6e26c45ff851714a2131c25d84c120ca533c98585af17f22a1c039845d078a2fec1c0852d07da471c6b38421075a00343b54d93827e301c3da8c009aff13b46c9906483eb35fc22181f49b27131c39c83d907c21b7436d93549aff29442338bf883eb326c3d489f3192a13b42e28d77027e47342ea84c70e0e1c0439c83e10db639dc0448083150e07d46038bf317ea0a2c14e8bf093e704fc4f94d7983562ada6bbcc9b027e35dc36f89f29aef04fc6bb89f3aad206ac4f94d778f52326c1a18c9524aa4d6ca7684c510e1217e37f874924ae217c3c84d6b84363cd26b3c52d22e935961b581989ac724540464d5582922354180429d83c20c14a18903920ee0dac14e907c9aa30524a49816c9937326c4364147828e05b22e2c7050b8a1cfa0ebc2cd03ad09ae0f0835b0c8203541354ca19942067c6034c9b827e1ebc64ccab70356301a3bcc13d1c69130e295848128821b748fb873923220dec2c180512956130c382870129ce159c9318778992b27d4648cb37180b06ac5194b539b260b52402c74f100a3d624fac1a9035a29424f9cab70f662aca4f7c5550e2227b642282fe93d70d0ca7849b38cea43d24d8c52b09ca1b748ff496792ce324a09fc13f2a1a25964d88964857b1b0c18482bc9363067c4344967833e2fd24b2cbbd0a3f06ac536413f827e40444f989f50f520c2c60244ad86d61b9a1cec1a5018500260198008827f1d6409f839d0a3e1ee4871439d827e1ea438187bb073a12b44b293ab06ca5204347859d13d627b48f58581275a49324b2c9b1136645cc64d44ad92ca1c0c3d4873f275a12b24b2c7030f522d4c4f7896712ca45cc5bf439d827e0e723afc39d0ebd2b5e00e802702aa3c1226bc6c7022e135c18391ba93e30d8c18149efa75a1cfa445c70309d2534439f46af9bc23de21a3c2db03c20c1413c957120ed04fe09f87b90f521d644f789f10616501a09fcde3068e04fc4d8819f13050d1e6f18e63136504fe38187a929da1adc57b8de309da3a449a283632ae60d2ca6b88fb2a5e47344648ad7150e55c40eb86370ca21b4c357813f1926325464c8c91192e1134864413f827e358c6a98d771ae635e406b839f089a10c417a950f111504fe09f8d551afe35946be81e1060a1134840413f8a6e05d409f90c91aa235ac1a38d66a19309e418290c8aae7378c3dd8f74a68b1c0ca4093450f4154be381952f20c955c629985e5250a142497d556f80a20e5aab6c1a914a155ae0d48bf6993f2acc0d58c02873b067c1ce4c05993e067c602470d83e2) (q (ReplayFast.packedGroup 6 0x11fc3d487cf0f92367c4e0892702e6523a4e0cd9f09120fcc29784d508fe120c22584050a6a3a1c0b8948e936f03844e084e71b1e26dc3e787c91d1613dc27f88f713d126de4e080e1136e139c4f489cd81c214d40a2950d26ee0d846d349b793823a2c27389b709fe13dc97188f6938313044cf48f7a3a223da202c97d1256270420289cc943b15742b085650aae153c50e4a2194421afc5154a1d8f72258c5114a159b3e285450e8a2b06a21ecc81149fb8f6627ea444c7b30df604e427985171112030a56bc6bf0cc127e6375813091ef05149bb485f8a523a2a310c4730c424df217ec6bf26da0bf493447258e9a2e0a330c765237e23da1e2c6291d4503861e280e10cc206ac4af4661835a0f12218c7c7002a009c21391950261109e38187c70a660dec272849909fa1e849d5836315ad0a8e151940d05360a9480643c581c2248c0d4892681c325241bd855d0ac2009c0118557003a13b407082db0522364c4f485351bc6051478286f9078a249c4ae81730e920d44218879110be245c49d8bd9018611fc268880d03ee038c33089f9084e04e43d78b5312b110c66f1895d129219041768da6878b27a46f180270ac2038416d8291129215740118557003a10c46d383c503ee038c33080d513f2190439249f99fe23fd416f8fe8886327a407089491bc610c4392c1ab135910c621881ab134510c61a8874908aa13b429a81451e0a1be46f18d9305b60dec00a855d0ac2009c2b280230aae153c00e89630c7235b409c891b0356128c268888f0e4a10c45ec80d513f127a66c789b7925606ac4be4657a1360b7c88042b7a9ee195c15b8b208caf53dc1568b2081c313b44a4855d09060df40118557003a35544f48657136e27143838b871b52038411b86611b5a11e46b8844d08aa114c5834dad8112176c7264d719ea23a647798e6704be36ea32bc949002a157401380230aae007449f845504e62ba40d28ed11bc6051417686572586038c7338d7093d335549bc84ed12920dec00a837f0aba1584241802706fa008c2ab854f003a05244db89c50e0e2e1c17f84f701c2211482381ed0cc203146d4862d084211dc4f48f5b1d3a10a47a74da98fa24c2a6d3c023003a051407181989b4b1f1ca404d55802a009c011801d1aaa24fc0d5807e9aab15840138557003a05244e2870717ae07cc1808845058206826a8c7d109da1c1c5eb8d511aaa48024e1c19f138627346d0c3351d95364e28d8d92943f05d40b9897c8943114c50f8a2b1b3e26b40b9833526263b2c2508a429b3f1d243a38a2a9b3b472c64e4d938a3a145c6074d7188f240126b6c7490c721e32607c37b002a009c011801d0e4a51044d44bd98dca1276273849c854750347408299054641524cdc2211ae125264cd81ab12912d4e0138561052215941a186df1d464aa41228b52970f1c1c5c34b8d8f5e4ee25c3c53502a23c12560c5090a061332305c5e90aee182c8ce944e940b06ac5954a0189fe39ca4ffd38f0efd27ee3de8d4893ef14ac8f0489d809e0b2c0ea407d81fa0ef403e4611847239da20ec51b1bd64d22176c365239a0f146b686110f5e0d2c1b090c90e8e146c48f82ed126e24d455d8ac914a61bfc8da81a91b2605cc19a9051286e245c48e8a351572030c55f85c3237e22cc0a291d7258204a423f8ecb0ece044ca91889d15422b04301802907ca030420e42ed8c221ebc1a5836121921d1c28d891f08d606ac6058c19246e1bfc8da81ad027250dc48c8b39094e303c427814523ae04b49618c0917b209e418282ec923f18441e2836106ca0d2c3dc8a05219247343a3851b09b61c543ac86fb286e3a5c5c3917502721afc235845f1b8228d455f8ac1120704b48ac4611878a35b44818611123e0f141b08365069646ec0a2849b219214144fb81ab15762b346c98ab893ef141426d8c1d181630243a4830924be28042d892c3181d247e1e2836106ca0d2c6d88dd1159637249d287490f6a136c23581390a3a306a308c90306c20d941a58a050c2236c46e68dd1159636a43da81ad171e05148eb812d1836364c6d04611878a0d841b2834b123e36bc5648da71b9e18440d68b8d0936367a48fc52b06c20d943e686dd23ee51041bd89fb0efa508c3a7941323da06dc50387b5123e514c4fb49fba8820dec36e87cd0a560d2c1a191910e72130c43887010e0a160c1cc9169140e27ec4ff89f7130e1ed46c94a05878a35b2481c3c51ada0d948e68361069628143da89031b622b2c6d4929d1b89240e3da83611b3a240c6d68da52276369a481c343088611ac22f8465126e24d45648ac1157e1f3475186df0a5a13a4481859e9b5b1ed496291b51b5a36bc89dcc9d0dbe22c4471913aa58b246c48e88e3116632746e1928f8dbe44ea6cec7b506c20d2c9478d971b2a367455c929d8e921bfc268938ca51f0d843da834b21924a3c55d8d9314a54a3e864874906c21ed41a5846b035648de60a94391815281626d9237140a438e0d680c2940b1bec3d8834b0a2e28143a4813908d6438a91bc4db219248dc06181ab182948de1a587b1253a246445387490df60d8491b8abb146a145ca1b9253028a2afc9618a88a46f0d2c3d8929d123a22cc2358c9c9b3f30646c98d9e96d32da454451c7826e0034a7c4b6996d2069c5ec43c5878a43227afc7ab1ebd0f168dd83c5238d) (ReplayFast.packedGroup 6 0x1341468ef105023bd4a1f88531c960ebc018805902be01ea146c04d090248842078ef51f5e0e5c2ca8f01075e1c742df428189020bcc77c804d0b2a19cc2de85bb075e1c749868f0083c707ec0e181fb09020a02015c1fb03be120425e84bf060607940f18825103200ac140c57d0aee3bbc77c82f328b239ba015c1e3105221644128819097a12fc0ef830303ca3bac17081fb0902121ca8a802b00763a9418b827f82ae04ca0f1c4bd097e077c18181e51dd60b840fd848103c61dec40b827f253607a477a853b2a2a00fc0188eef287e392a13fc1fb0902000402c95152a2e392c2be827d9dea50fc77741e585260a5c1468ee083c73bac4618efd05c212f425f81df060607ec28585090a0e13e40f181e528ce09847258e8d11e24bdc90f8e6f1de203ec539819f06a629620f1c27d1dce3bac17084bd097e077c18181fb0a16142428384f90a8209fc77082810fc2001c0f1835506a60dc43d088f1199909fe25e84bf03be0c0ca5c427d9dd60b8425e84bf03be0c0c0fd8485090e0aa41488ee1064209f413f800729953a7e0208483090e027ca314e9d83fa00c4157815d1cc25452416c59728e220b4322498d931a1faa74cc58725953a5e2a4854b0cb13886233846b1c413a2600e802301bd3a1e275808923813a0622f846b160139ce7398fd9228e0ff48a44e7b876e5562739ce73229e0fec7ef4e7387f2100c7ed48bd917a39cc760900f056240ba590cc790d8e31b2150c2a1164253da65ecc2b15b6067465e42b78032007c06f42a185420ada6c5c6591f56362a739c8bd1d820aa415690129cbf00c40e08e5f00f5074e2f68259290e074c1154e67805a393607c80789bff042c0994989876a26a249bc9370356262218cc31905b60a426f6c09f0866019407144378d264eda01ec03d086d1f063e0928681b3097c06c4deb806653fa087c033021d373e3a28e969b8b06e46ff48ff8f7a23fa6e0c7bd243926a601f89a89b7700b4a4c4db186ca4f5a6d7c1492a9513ce3d984f29b5b1c3c74f46cf8aea1b3a6d3c2a52919364e3dc94c095ef1c0c57b4d8f861254b250ec487143927362be89cc9ae317bcab24d558f564afa5a9ce7b01c1289e1218a2684a3094474449098a5224224bcc97901c128de268934e94570d147894a2989aa4caa512c7d126e10f0e3db83c28ba7174c8504a238f7a52c2510c4831d0d287625f8ede942b1ebca5e49f98a424d224e6c03f07111e263c48451a41e11424e5c67f284e32724e1c2df21bd18d69c181f700d218d24e0c7050b4641924dbc15d00f526a62be933903892666176836892fb15dc8aa495f92be4e9c562495f806e0ff407780ba929306b44a4485f90be29140d58b4890bf06b442f49498352299a4a3c947123e28da4a3d3fb123f06b40d48a54872714a41c948f18a6a144c25f819491df1bfca1b488f8aee513a42fc1a914c51d5e4fd8d4489e313c42a7c1ad11e113c64778a3089df2a4c54a8449153112860a892e8893f056c18b44998a9a4a22217c4ed25e110ae26891bc880b4e5c098849e87cf14641f38745085503860708997073f06ac4a140e181c20e7c4aa839f01c206ac4d3439f8942252407084050a9e268c1cf89a908a6136c28d8539130a22bc4538015004e008c00e842f00fe494c1368980885f12844a480e1080a153c4d1839f1352114c26d851b0a7222ac8e48757135a15742ab865b25b627a21cfc45309b6217c4558539193a145427884ef1b1e267c392897d135a14d431c92d51d9e246c1cf888f133210bc24c84e3019e05140cc836126ed217e8e48757135a54342b2cd8f12f9128625081a90356248a250c949080a153c2b2851d09b6114c29c88ab23921d5c45691bf01c2247c4a38a2b094249a442f8a20928f247c28e8949080a153c26d856508a614e445691bf0b8603844af885f0a9e251a4afc91f0a3a2524202854f09b615942298539115a46fc2e180e113860d9494c84ff1d16251e0d5895901861d1c904491f94462524202854f0aca147426d84530a7222ac8e4875703562572392c5330e491d5e3a492d48acb10140d589508a9f15742b085650aae153c4b18a1d0f66268c512950d1bd910163ab8405123e06a4491491f83561d5a392d50d0e491266271852b06f60054013849913f247823abc40512be06b449344478df610b626d87490f663d32202c9e9080a111c6d381450a6a03844a4834b123e0d8406a937709d606ac4cc842d1359101620280e1128e363c495844712ba1d5c47bc9cb04e228a23abc92710be2564061922306aa24da223c023003a1f245a944059b1e101427580e11292111c493892b02e614d44e684db0eae256427f87470f723a2ca47847f0185111e20284eb12920f9c07089e90a6a27343ab84ff02e23a2c26d81ab088e26a44cf8ed50f7222b47bb475791ee112e1b29298888f1d243a389ad2a1a26a2202cd8f13d210144a483f308ea26dc4e08447004600740a280e3089606640c9891f09fe144406a93b3027e4022202c9b7129227046aa83f308ea111c225848901c215742b0854f0a5e1bb420287570a6a05149a98d710332247c1b080d5142a1afc8034d71831e369a6aac94907e611d4223844b00460074511840516a70d9407193d6944754344f4444786f624ac4a284470706451c3dc87b312b254344ae49c189aa)))) (q (q (ReplayFast.packedGroup 6 0x57c5b342478a16142425e8ea106de47443d38c8c837f040c13f8281037e392c10382a91a7a343431f863d1a92091c34e8ef48553040c13f82810c6e142425e828c837f040c13f82810c6e00ec0028ec70a1212f402f94930b463bd410481bf051b0dbc3d341bf837e34f4686863d1a921a8434c8ef108522a1c74693d304a50a0631b80051d8e142425e84b11e061e7c14094930b463bd439f82090e423532140c03b1dce3c0c31b8509097a1e7c0828e4b0062081c80f8d3d1a1a3be431e8d490d362a7c22a8ef084ff04140028ec703f2085c10c8e4b1dea00c42b885932a2e2084452827f1ef63c0a13fc0051d8e085c72581030c6e142c2848507097a12fc27c84b102da057c1b787a711e22d9a123c1051c9600c4a8b8821114a15c401d81bf090212fc25885bb0b7a1c741d783bd07763c047788eef0d424c349938495009a1034752816b04a605745bf41df82be0c5a081c637020a00147638507097612f425881031dd60dbc78181df088233f477a873f0ae2082439085930cd616eca2288c1042e206458a8e4a83bf040c775836f1e060014763850b097a12fc25881df03264744176806519fa07bc320863b1dea1cfc13987211c61077e0818eeb06de3c0c3c281df19ce078e138813e83bf12c41b78f03097a14dc3d987b51de232c4657869f0e7d040e31b850b097e0d2c3c38f03032a040c1aa81df195a18e46578271191d077e01d8ee7000a3b1c28384bb088233f477a94210412027c63f8e6f04da060c5f841038c6e141c25d8ca70c8218ec6698cd70d4210e201dc1df0902121c08180490266091c98f803b059e3c04160850b0a1212f425f837106d6064c78194ed1dd61e8417f871b1c0d077e0028ec70076040c7768ebf1c96081c2858509097a12fc258834306e20dac78187a1032a2d449da82190e7e2d8a081c03b097e12c473781031c96077c0f18ea502d605747378ea502fe079607b8a2c83c73bd472584bd097e12c41678f010e7a1c740b680f702be291a0efc1031c96081c7378037007604140028ec719fa3a3402b809503be057c6dd41df835e1fac3f68819038e37f429e8f010faa0b0c1678ee101fe3a92081c0051d8e017c10b8103000a3b1c01d821700be06e428585070906121c0ef82cf008600a40f18cfd0161078e78084bd09623bd439e871d2889077e7378ea51dda05fca304121877634c201dc1df1d4a056c0ef8eed000a3b1c01d8e4b00be041410b8b6b020708243ae8ef48077077c7528105000a3b1c25f84b100de081c0ae816b16d600ec10c8f01097a12c477a873d0e3a2e6201dc1050962077c25f806f02d63a940ae82070076001476381031df24bd440f87f3024239bc0f18e8d00ae03c403a41e380de06e42418487097612c4032809f005201347778cfd1dea0f7c1dd8b948243041410381031df24bd440f87f30962077c25f806f02d63a940ae8b6b000a3b1c0598dbb02423a3413781e319fa2e5c2c68ef50ce24b2c3b78f0283c73bbc2be81051cde00dc10381c7103e21f40028ec71df2538467e8ef483bf120409a84bf0962121c09b804302d904860818ef91cde141c27c813f1e061dbc965858d1dde108422b4105890a0a4c15782971d4a211c77041038ee63a62002c1df000a0a4c50e81e4800b07ec24081e3103e1fcc002857d0aee15ec2b88eef1df23c0477a82f3287e39bc725803700b203dc03c8075075e057424a8ea4800b1214243800505b60b7c1488ee08057105423d40079e0612f42588ef50e7e1c843994005800a39bc0f1881d10b207ec2408487093e0c5c7528157292d00160f1827f1dde00fc40f87ff103a0ffc42c8809102e1dec19c802b03f606fc1408007000a3b8408182db0902127c18b8ea502ae010c6ff4103837e07ec01581e3102e0ce43bd881f0ffe09fc777803f0502207440483ff000e0014a5c8ee0800b060c16f81df097a12fc13b830102063a9402180050902121c05e8bdd186e04cc04483831865040e1978487022606147698c1e800f21f477380071e020a3477081031d4a056c0bf811a8207010c16788e4800f3b9c1a5847d02423a941548ee105be37bc3548ec50206001c08281e90b360e242cc848b0fba218c19587471baa0db4781438987120fd420086cd0d961d1c38b871f09e90aa6242848705822112090c15b02fe1234090428d890a121c16188448503078c13f8eef007e207c3f981fb0a82392a13fc821114a207c3f981fb037e120424382811cde00dc154828d072e392c02c80f71d3a01d413f8ea4872f1214240943f1dea16541cb8ef10a760ebc2de85bf0cee19cc38a871d1e063be4780876d1eb914ee283848109f214ea1cbcee70a12120427c83cf072e4c342068f011df2094c147c7810ec221b2146c81f0fe60a0473782a91042229401581fb09020a343f08e4b287e0f3c95a8ef5261a0e6c20685951e0215242a58ef90e3a0a3c2dd8f030cc619943188efc8fc300dc0fd854180b25242154c04700a2392c752805901ee3a72146c2811cde00dc0fd8ef1051a011c0288e4b1d4a016407c8e9c851b3bc47378821114a207c3f98507090213e41468ef50b2a0aa41d7853ba60a0e5a154c5bd0b7e198c33b86730cda1c747818ef91dfa3c043b785870492202a146c481287e214c72583af00b23932140c821114a207c3f981fb0902) (ReplayFast.packedGroup 6 0x406c180c34d171d0b6e3a68511033e3ae45b242ad8e9a1e7428892990553067c147c1ab1505042e6d78b192332042c146d48502c90a063a68511185a0a041468cbf253206a45cd428d8e9a067c61642818e9a30b41b2819f197d09fe16f909484fb06a45c942678b021cfa123c58f23d5084e2738df083eb149c0b984df24d107a67c490f91f161bbc78d858121de413c87983bb041646320ebc6c121f107263a984ed038305248cc884702d106fe14b90628363095c12f909083171d4c3aa85090a6605242769259111654bc2e893932a9906160fa830282d7048c5f94121826a221a08fcb7d0d7e2e0208dc57703921832082d455017d040e283848109f24b9440383cd083d01ee2428483268500ee44d8dbc805f084ca494007a96616f2001c0031d5a121424381031c9600bc12182411cde3b9c003821103963b1c7718845143a3b8414a82df01ee2b3a003c0031d5a00bc1228ef904823b9c1218e6f0206392c28484f900763c043c08761000e03dc54e400780063ab401782411dce091477c803b1e021d8477182ad0206392c1218e6f005a06dc25e84bf096208041068ec71dea33f42d185851d1a001c07580950bbe1cec73581f3001a076c1b782ff058a099c0c28ea480773b8c0818e4b00063ab401782431cde00b41208ee7097e12c495d8ea502d60aac0c2815d167650d41638201041a3b847638ef5023633f44048e8d0ffa03ac01d402f8206392c0018ead097e12c403d8eb31d4a00bc0eb906b1dce39bc0c28ee302d605740828b34805f040c72580031d5a01ec7598ea5005e07e4108821f1d8e3b8c77a80590b2a048477783bb136e1fac19c81e905b60b7c08f8ee0824301640018ead1d663a940178481100e49141d78293058e26dc4c68ee080f7040c0018ead0a12120425d84bd09f212c4780818b024207e4108821f1d8e3b8c77a873d0ada1c7403d92e5100e16441f08783081a3b9c1478ef880f73bd42ca8e4b00b2000c75684bb09623bbc1ef8033077616fc45f88c706721fcc0f4807b060e0b7c6f382c51dc104860018ead009e3c0472584bb097a12c48d181d91dde3b8c2c28ef50e7a0f7c38e820d0241062e77181031c963a9401780031d5a120425f84b102ba05ac0c581f90422087c7638ef500b216542b6871d070e3bbc40383af2775062e0818e4b02ba000c756848123463bbc2468b73020b08041068ec710363bd2081c10500ba000c7568045043a022c77680031d5a0114082805d043a02340db8e9f1cde3b8c28484f925763c040c58241048a3b9c3c08ef9055a1d840c188e50ae60cfc53382c510d603ec77088ed1de21aa41eb81030d91062e0018ead043a041495d8f01036e3a7c7378ee30a0e12f427c84b11cee39a48d1889d0b163bd439e8eef08423b9c77c871d0806060c62f41059dc6000c756821d0a1212f427c84b103164aec78081051cee39a444e85490b163bd439e8ee70f023be438e87611a96080ca498ec6820b000c756821d03164aec7808ee3008a06dc28585090a0e120c240848709f2090c120824501623b9c3c08ef900520ab43b0805f020a3b1c77c8e6f1dc6000c7568507097a12fc27c8eef0842100c6f982c506023b8416f8e0a83173a3477180031d5a011410e81b70a16141c2418481090e12f425f8ea50316090c12082451cde02c47738ef9012a00d40c2802900aa017c76381b1037e3d8416383011dc20b7c07f8bdd1322002c10187fb1dea02f4a1f84031ddd06fe77c8ee70a12120427c8f010f021d845f68c6f0406123413e418b9d4a3b8c0018ead008a087424084bd096239dc73491a30b1e3bd47778f010e7a123438e8d4104063b1c7768eaa820b4b9440383cf083d00ee04a94e8800f1a543478eb08007000c7714005877637aa001c105000a3b1c0dc84850906001c77e85a7290a392c0188207000617bc2b385690afe161c0e38ef51e02207438e885902be0c7a001c0051d8e001c77e94851c96081c01881050382207442c8003043206fc73540038076001476380071dfa52147258031040e3b9c08281c1103e1ffc3f98003103a0ffc42c8ef9031612142438ef5048e3bbc13f8f010e3a1d846d383191dc1000e7738e6f000621ea13fc48109623ebc026840f23824c32123c0051d8e001c77e94851c9600c408282070382207c43e8ef9077653843678e6f1de237b4746805701e2200a0f2c0f100f1062e0028ec7000e3bf40c58f03027e12ec25f84b104da09c42f28b050cb9077e34485ef0cb5062e0028ec7000e3bf4a428e4b040e169c348865d0cb61e640c541bf85b6077a0c5c50b0a12141c24084bf09f212c43e187c711e253542ad8b5116c63c0410c81038e3a3bd2003c0070206062431b803b1dce00147638509097a12fc258836f1dd61e9c0c58e8d19fa3bd410481bf042e392c0b6942102be027c737818303c906fe0c48c851a1a0d5c6814007820618dc0028ec70a0e12ec25f84b1000e086467e8d6b1d1a1104725816d040e057c5b840079e06040c0c481051dea15c410485930e4219ac2dd88c510b2001a081c637000a3b1c2848507097612f42588103037e110467e8ef50412091c781879f0e7e1c843358d4d04e638fa123c637037e040c28484bd051a001476384bb0a0e110467e8ef50412091c10b8e4b0a16142428384bf09f212c41b7816d11e2)) (q (ReplayFast.packedGroup 6 0x1d343a187bb0856120c26b870f06c605240e089f105fe13ac27388470de233846768165089a072226bc48d1b1e12560d58a80891b06ac539448382761eec08b82130642067c288844b0a4e1d0c7418e9109da1adc0e09269120a243c42e88b3240a06ac241816f069a29ba241c9b913765344662439788be290c7654321822e144422581ab033e29c20c5c533138a068c0c5879d23310aae00792bc84fb1edc91542138426045c288827d033e335c22581a9174909f609d8117091a120c1cb827d092a0cdc29385110e861b043dc83210eca112c27381c1055512560cf849489770df40708e890ca211021cbc1170356067c0d483968907123408b813b0356067c0d484bb092a0e5e2418753137e26f41cb8b5a897714443a187b9064210ac2258cd4892b14445d3844b19b1123608b851104fa12345c9427d8352045a109c1170426125424f8cb71bc609f224ac495093f067c08b44958276045c19b813b0f76084c08b85270e8606ac0d48495137e26f45ad8e831d221adca68876528d2333a24ac2130907378c51d4213822e14441098483091b112c0cf8cb68907084c13e8116842704ec08b87bb04260c840d48ba686430cdc29385110e861b040d484db0eca067c4858b5b114e3ae479f8b9c84271eec3a9874d0a2213f42258321121e0aac44c83632332211c1098dbf24825022190c7bb066e149c3a187650d8236fa155c90b114e36fc26d8f3f033e330a0e4c6c10f76146c2d89205221a40d445682ab26d5045e0e4811706422cfa226c21b0bc50e5e4648e908643144422590ae855b069452c41c982761d4c288832103920a2c1cb844b055a1594226870309da1f1c241898f134236a44c3834712fd120e3e384ed1d221d4c3aa85d11192305c5f4834715d10ab6288839708960724190813b055a113474187c71b4a1adc1a583330a361eec9ea890f11664814241939b131e264c4458c32890705d450f897b11162f1a226c44d1b1e11f65e883ff834a2992156c511072e112c3a981c9051604ec190879d0f2a0ab41ff44578d824c8c6c943ff8f760ffc226cbc30803069452b43ff9b1e0fd460c42ad8f2a1e74288839708961d4c0e4828b064204ec3dd83ff13d20ab21cbc75303920a2c09d83210666045c59e82791b1e2d2c3e3839716921eec86d84010f3a0fd459c440186d636921cbc117064204ec0e48b3d1b1e2d2c2008da506ca0e5a200c1c9022e2cf4190813b16720d3413c875305160ccc3a6879d21a60f7e13883488393045c2888eb903920e5e42a8b3283930d8c190813b0a1a042c0e081c90f521e5425a84cf09d6139c1cb851b07be107429c8c6d115a46fc6c943df888611942298439189d0e5e1b1870f02920bfc13b81c109ce13ac25a810b0f921e543d481c90a223ae409d832106661d342868bcf18d6368c62981750a3610744888443089a0d4c21c8c1287130d8c085c10b21410d66a5d85388643144408b8b3b08960ae2183c7e906b107063a983630381068e38187530e9a14cc14592cd0632062a08bc3bf022e14440d681a30641045e1ef93f90276045c3a9828b07120d941cb830704f206b4529834d21890e5e0d68a5687130e2426b81a317850e261cb87c70e06055c3a98389086213940d18bcf11921cfa1ffc98707ea263a1efc1170f8e4fe409d85110f76068c1ef801b037a00840098025130e25ec75c807f06ca0fd21efc11727f21f1c09d87bb0e860ccc26e93cf03460ffc27281570862146c1ef86b70eca243c45992050a724fd42298401178e2f2c5e494d10716396a200c7c70e0614cc1b2831929010ffe3a98511182a2f3475c8365051630dc1fac27923850f7e3e3870323210efe0d68a58872f068c4bd438983462f3208bc91f022e055c09d87530e9a144428684fd062e0c4c0d681a307120e5c1b28301032a4f140cb86ef0b1a16042c384b90996053c6f88131001e4f6c713842127960efc3e487a50ca2038a1dfc6c1077e30c46238c430dfa393a1dfc7b91b1e364c5748c351866242c22f83be872f2f0c6c78bc487131444190ceb914990c5e0d68a648603144427e8195278a12e49f0411782ae04ec3a9874d026a1bc4180828b062e045c61d8b8916420c1c86741178d820c4c08b90cf186e09e462243178ea60a2c3a686f102761d0c6108c2b184e307c37e830f0f721afc47c9113219e1e5c19091028603144418081a31d722f02180c13b0602144418b81a31d722f1218bc7b909ba14443a18333279e068c75c8bcc860314440d18eb917a1045e18981170d864092133c4b904ce48fa09dc13b0e9a0c044a48b4c860304ec3a6851108960b6e5e981a514cd0ab63a994811d222bdc634428184f20c24862413b8a2204ec2258280851f0c241474281833e0a02147c7bd21a10a063a6828e827706a415682810e9a14445d4819f16ca0d946d28bb705b62e8c18b884d032a04ec1809162862f1d345d48743242a0c040b742ad8e9a06a41568317070f067c5b243178ea6144418b8eb905150c5e15681a90f361e74140874d24f62e8c9df874d055a06a418b8bb7175205cc14083310f3a14443a183090dfa065409d830124310cfe0d58a48862f0ab43a681a912ea25dc3cd87950a660c5c18cc51109fa13948c8873f0b3a240218bc2ad0e9a06a414082db277e2e8c3a9828b17521e7409a8bb10232) (q (ReplayFast.packedGroup 6 0x1a763dd8d4e8d331a646a287b51bee1b9c6a6469993f61b9c6fb4661869a2dba328c7b10f6e345a31fc50d0f3a110231cc6290a5a52fa318c0d52565177e8da8599866a204a2b9c7ab2a1112e62b98bdf0e8a146c3d784b9236610bc02181450b3204944bf8bdd17b6166c1a891b506660bb448b8b11237e05c491481930d6e0174014946f01b6125c5f2902317c516663a2851b0f5e12e48d9811317b622545f344b9a366044c276814523ce2f7c5ee8be706a21bfc8da84d1149e245c09c84610b8611ac22a846717c612445f48be517c20e0425c45738b3215b4851853b0c62177ca2285732366044c3d7814523ce18e48da91668c7305cc19a851b122e247440785c3237e22cc0c38767035602cc30180c309a2124464e838107f6110c2118a928c6315b42b985df22ce2e349e445df83562a7a2cdc1451bb64a622ccc56d0a7605142cc91670a7605142b6859909b6166c2ef8d8f2791177e68d8d111a560c24935459ba14615cc8669167028a479c3dc859b09d605a408985bfa3aa13022cdc7590b3606ac975459b866a136c3dc851b24d21984482890f239222cc44c91b50a72350c2cd8d348b33136c3dc90cd0a36428c5ef8bdd17de363c1a892ab02722f6c48b891923ce170c4538be724221afc089848f0e4605a41da84eb17c115b629d81451bc6112c1b281990ada26044bf8bdf17d62f7428d86fd1b1e2f6c8f3830b1b362f9c3e484eb0d7e2fa447f8be08adb14ec6f185990b7e51142ef8d1b1a221bf4184856c8bbf05146f18365033251140338d8f22cd16fe6f19445028a479c29383650332112c2df8d1b13ba276c6948d270dfa366c35f84eb11fe34922dfc14523ce0d940cc844b02f205ec3a383350b7e4bc40b481131d36010c02e89e113be00a22dfc14523ce1d646f18df70a4e0d942258511096e13ac3d386370bbe49a42df890f0dfa22cc68e920515d1177e3ac8df70d7e3e8c6969271240a1194a5245bf866a1d1c26d852724d219840d5890f1166226429c8f091a7e34bc2cdc3b5091d166629d857b828a0d940cc844b0a221f249d687a30ca2038489b8d9a8adb15b42b9c1ab151d15b60a283650332212403345698232124a29dc55b0a7629aa2b2d2150651156e0c4819f28c9150629e945f0a82363ca35454199062f7229ecc81033e2f6a29dc1a503562eea27ac5292649137e14595050d6253b226ecfa9238d135e22f92468993405c0b244b98baa396a14dc2ed25310a5e14b829b20dd127e27487030f8a4a42093c12722b1123625e918323dd120e2e88738889b13b492d4427858e3d8220fc665293d0f7e2ba803907090f6e05480e2872f15c41059154871301640fe8078864f17b412c822a8633152472e42ab840a09641554301813207f40e942f58a6614c432e42e78da21ad2159c52d083d0aae0168822854f1394266429f8a524a4a124c585043e1782031c0630fbd084e29b82f483d3161410f85de83af09b409f41c9958e11846d941978a5a106a0cac4e907b5062e3bf852d018d056e0fe88028277341c2358a88826b13445d741178f760e5a024c049022e0d8ca6e41178316012408b8135035225aa09ac18b009252ac1ef81170276084c0b985270e8613f40d4813512e225a44b6896f0f760d346c7939b2aa225ca09ac1a90d8e046421593910f7622445c58ae910ba1132098d23920ce0a5c86f40498092072208fc7530e1e412485085a703e600640a989ec8093062c08b813b04260cd43a987550e9a14441b282490f2a1e4c3e38371032a4f1475c819709922114612804926520c0409a811f128e0a7c10f82110b59047e8f2811f0262434c86b9079218642ac80c825d05c20acc6eb8ba11b8504c60ad8327204e43b4098908682b7405483990b302630a9c16f815b1721047e86c909322320b9c85f40498426045c09d833506ca09241b88753278a1d542888197184a06540a784b91d721f1c0c5874d09fa07dc08f8489071237c418091eb02621adc78d85810b0e010c024822503d2094c5bc8d6f150d047e28882491d720d94109811702760cd41b88753278a21143aa87c70f2a0f7c0c5874d026a1bc408f8947054637e45d081d6823f04d4136885f128e0a7ca64821f0b1608748988159023d099e13685e084930d941b981c186ca0f7c0c58213022e04ec3a6851109fa14cc1a4824904da09049d68195278a3ae40cb84cb029e1e941338135055604c49f080e3002a1adc32a843323d60c642c0894710be0a8ca1787b7220e07043399110854706a49e0426786ca14440ca84cb0f4a1d4c9e28845275a062c3a6842704ce0a8c4a344278ea61d3427e85331be2109c18c426789961bc413386f487bf1d343e481c906ca0f7c1b9444d869a05ba202d31f001a4f4a1c4c027002a0dec2024347833e0c820e4c49f03910c860d48b568393062c08b81a9035628ba0c5c1c90642062c288844b022e04ec10987530516067c1c48d8f092a1f24288844b0ea614343818e9109da4c2c25d88c9135e0d1c4da4389833e1444225848c8393062c3e4838883833c2c93441a386d645f20c5c3210a22112c109811702761d4c3aa819f0392271c4e481c119de1f1c74884ed031617440d18ae919120d1c65741c1833e144422587431b1e136c3dc8ae9237a07042738cea839304ec08b82130642067c288844b0ea6) (ReplayFast.packedGroup 6 0x554a3c5c7c906151e1e1b184ed0f8e4d1c3614785888203823c1c46d1d0d1dee3e686df247e1dea3c0c3650d851dee3e6870724ba4d7436f8ea30e720c0c274952124051dbe26d88888ed7130462d4765849609d23a9c15106c21c1c1818a7d23a205e40cc87cd13d6466caa7460f8c1e38dc31e8dd08c1f18ec30747439f36418c10591328d57468435342b1a166095c7f942a58d561c4a14bc29721a2413415890ea852f0a5c82b82a5222507760ee939f0d4d1cce02c859527791c8e1be837f08720382051c0a310ce461c3bf471f8ace1c2e295874f0dae1df235ac4812a850a1e2b1870b00520a1c35a471b8026009409b471989da17148d094c529d905860b188e502c11bbe3da8c288d9f006400681368d9b06a45ad46cba3de1cea364c7b527e90aee020956105751ab6117886f015a064a22ec52b248a11744fb431386262b220cbc0e327a60fbc0cb46838bde1a0c47546998d32365c1a88d948d330d541ad8dd28d0311ac6f4403b813200ec562466186be3032328c00f0e31186626f856d89da48022a7c549110113c600f8a8689df1f1c361834106e509062d19493048112ae1b18dae87071c0ca9c42fb8b3a54ea14dc76b25090a060b481431da509060a4923d2302178a0e0c2fb0b4e07020c0c70f02a2060418141ed8a1241a20c0d2db28b6066209dc46b0d01030602e80e501c605ec94c951a803f09b427886ef003e09c4136813b030207b406082812a5507b60a2854f1f1a07b454c845308ca2a548fa8a9083db11aca0d4181828a153c7c683652a1a112c0cc85111b3612dc3d3945b06061b22060c13b003e1bbc0a291e704da153c7c6834104e207b4a6f941b030249e427595232906021c7868169024600a40bd915d01824cc414d819306de0f6c32e8d05019e3f849b1818317ce12ac5f241ed95322a2454780c3153e36749a0418184da153c7c686ef04e2537c0c0941b04820dbc0f64241aa4e166ca719399288907b6136827128360604a6f801f0dde05148f381ed06820dcc1a582ed273218eca2291b3085e13b4a37805d0326142c48a86f90f1e247445981ab193a2f9a0c0c1ab17c104ee00f86ef028a479c0f6834104e209b4277847b11ba0604120813b05020e0a09dc1450a9e3e341b2950d23b2112c0cc9513288a178c2888d9b096e1e9ca2d8303027615b48a08d470b6234ca1c1c14523ce13bc46e81810c3211ec2a78f8d0706194433091b3085e04a4a3780c700ba3f6c07690088ca30dbc2cd87d2870705148f384ef11ba060423d838306de1f34a9394450bc6538c328914087073d4c1c18661a88a178c8a6865183563bfa1c1d25509da3a8c2bf953c85031bbc00f834104e209b43d489fb0ca253c4a228ea30dbe113438082452551060623d8a4f151e030c5498a9105020e0c88e833503022a74958950d2a55186623d814502f6457499882b508960a6c0c9836f088a10bc06794450bc618644fd8a991e124532277c14523ce153c7c6927909d6548c0438169024600a40bd915d2662112c14d819306de11dc32e80cf0c322a64a958a9f09de18ec8a84619a9be06ac1408be917ce2f9431d87b50955153e4bf81ab125913d63dd8bb289731eb42ef401f84da007c29d428f93f6511208fc5290a6a05ec06083ef09ea144c31486190d59007e13684f10a9e047c1b2836104e209b400f952b151e2a7c54693b9149d007e2a7811f05da0d941b0836b06de09c41368f8d003e537c0d58bdf17d22f741478bed1b1e12e4a22428f8c7606ac2358bdf17ba09e49a0891b123a238c459867d193a180c5f386a72a0a1b741479444803f09b47c681450a9e047c176836506c20dac1b7827113f6511426f91d70e3610bc3808705008615cc150872f0ca21b7436d8137003e00948b292630316362ca0e8d850cce18ec3358d2b1a4609e4870465183562fa45f687ad17dd15ce95d899b0e71153e13693c88a8315543f1453d8e8a3a543c542af8a9e293a140c2411532117c549424188d6118469b41c183e207cc38794d2823f09b429d826d023e4f249e2834f051209b4a93837104da090454781c115190906a89824103830d340e0424183562f720e0c28104f2511486987cd06620ccc5f6413baa4e1b2c1a688e916d9047e138826d06e609041a281c102760d3c29e811f0d9e0abc1fac3f51a9235343db8d4e87eb15cc6a387b11a95047e08f927e855f48e4833813105620abc8a288d5206504ee1b9813b07ea344c4e98d0f1a2a19446888541069a4f148f29239213e0a244e143f58d320dcc1fa8a8d13b2275c6908bdd0a824f1414481310d9a069c18589e687eb0dcc29d93c5051204c41fa86cd13ba276c5ef830b0352198209dccfb1a12340418486fd0275070613681c129b60d3c5a841c184da0dcc0e0824104e21c7c380828b0a761b0c278872313aa274c2cd472386e604c47c6952b0b3606ac4bf471f84da1bbc278871b8a6a13b421790652366051402188e52a52358a38bc17312211bbe136853a83831b0c0e086cd0e0e0d3c642811f0f410d3e9e28151033212844f783e283830dcc68181c11a02536c5b441c193a20d441a78d0d18fe070438187a08d9f3214742413b827634246118d0a8d9b1b341aa834d1a451b3668d835b1a551b2ea9394e30dce1b262b68a9d03562fb2361c70300921e82354c54f2a55)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3092069c0d314be035c52940d381a2034c60949c7a90a42524e2c8b721811f7e38192070fbd270e10c9094937729a431d8a5293732ce431d8b4e936f43ec831917d040e52147cd49b58df61d1456b49afa36a35ec7a58c9289a71d142698d831b021bec2d88ad68acb46d41a88564933f0dbca6d499d938255324c8d1b725f1226e27394d48d8f1b1c6ec8bb68c3305cc44d445d8f9a13b436e845d0c320a5a4c6d4f306e526066cd8198829b4f8c9f0814d14f925fe95d816492f30dbc87d44e189c225de2d994ac92eb0fac9be49738fa235da41ac15106c21c1c8e793c5106a0bfa4b8caed27722bf24b7c57322f90bc618682f092db11b432e496ba78a466a4b4c74723791ff61b094dd0a6a1ff24afc4e71d16366a4a6d4ef003d24b61ad853c82430484061453d8a4e14f248fc3090a45130635b86bf24661302480c6fb26d2484c92948f382460a0c95148f1819614a48ad48ed912a421a475c5b700e6083a474c52924650fbe00783ee8e97078417442298e9608a4195446988d20f0a1f7c3ef2609148e2918119246123769b98a6a91371d2444d47ad8f9a1eb220fc56b083d06061b3818091b702544af48d789aa27f2466c2052a010e5e018839687bf100c1ef42e78e020b9a464c7c715ed04ae273812a8dd3163c37448c589d654a2461cf491e8d22ee28b8a36872b1c141ca489d8f8e503a44dc351162122560dc91e4900b20143534889a05605fc7e848878d6e1b049198a70910300a406d88da90f710a4132882c90d705148f34853a7722cba3e2c61d08e61f049be47118a621c44a5747c187de45641c58473024a0e9a3c2c7c10d3625e2369c37d06fe1e12324d0f72166097c7f945cd8f8a1c0c2e686e50da619243ca473d95d22b6459593b915f11cde43283288e2f149c38b449f8e061f143ca849f0b9a559a370c4ed0dca04b46ae8bd902ca3ba439e45cd89ca1b842e6873687271b94429412b82560e4a429d23f0dca04b45ec8d5d1ece0e6439c484d8d2644aa39ec3990e79061638384e5090223340c248499b6e382c0f08d38908f10ec070442d8c0e10b241ad19b27c520a627286dd249d1f763839192857f0afc31645d9a6ee00a2169c2d305a90e8627585d88283051429a9331073a1f74014400b801622ec0a083a1095d208e383894c903b14b48b447e1833e28ba3eec47112291ede822802885a7492c1694797899a3eb4a9847918b0617823bac73b106a1cfa3b5d37f09251cce2bf9202823700fc08d46278c4e51da119c233001e076238cc70f06ce391a33ec59d27d2150a325c041056a031a309cf8921ea43bc87887751fe514960c58252897707847e044a386fe12ea246d33701c911c6285819288c74234338908e88930ef4399442d88be19f21ced33101ba00a2178c1e12486494a084c4491b4218f48fc890481871e5c260899f133a0e745e68145085a46cc217804305e231ac3e880c318de1c643a886131d46194409b80190212064c7d4864b07e2180446b822f04da51ba061c48d0ed610b4260839d179a1e5c622899f133a166c1b080c31bc631c461b86ff0e920bc463584610a321f44176834b0f5e46d47bf8139122e318426c91bf18a211c43f042f1885a13041ce8bcd0f2e31144cf899d0b360d840618de318e230dc37f874905da0d2c0a2848d0ed618ec23187911232246c48e884f11c622cca888c6f0f6a3bec364928f18a2129c61389f304f22f9c0f082f0885b10b426087dc885b1304636839d179a3114246876b18d6128c637950d18e2146422f86fb0859128e2608c6b0f2e0e745e68c45091a1dac29287470f6e207461b86fd0946136c22f8c711cae04e240ec4c118d612343b586070a4a1e5c1ce8bcd133a267ca418a2318a111c62388a24902716cc479480b86c2361c404c273069d200e19a886c8ffb27142cd45658aca245a3f5d1b726810a368db8f4a82170524387836313e246647cf810b051a0dca3f4c00d2a8d1f8e38187dfa87a356221ec43d08ed1e063e387808ef70d843bd479b89f614343be4799809244223cbc4c10fbd188e176859a8b3f0d0c29686df1d46188c2cf4451aa6e190406a84508edf11a49cc43598a361d1c19983588c630524276923d0e0e2f5c3e694d8891b1e6c260848d0fba31ac31887bb18de1e945ff46318fba31ac24687df0f2e128e4ce899f028a54341b292991bc60664637851118da366c25b84eb0f4e314431b846514c250ea246c7dd18d631c43da87e3186e46d448d88e31cae438c5a38749018611ac60a9367091a31b43b7879918c112363ee8c6b18e21ed43f18c37236a246c471846b0f2e438c5a38e57182a4d9c2d7863b123a22cc42081450a6a1d244ce899f236610bc02184a318de14b43e6928f20ca1ce461384df026e1b6c13c8179091a43a2251c6ff0a3650ec09c8c5109464b0c3188be718c2528ca7747e38f2e438c5a38c710fba31ac4ce899f06c2520c2cd8c5118da119460a8355273110b62168c148b8b1f442e247e1986e309c26f82792452434435b8305260e2f9a3efd0e3168d1f761388bfe851b0b04146478789da3b944e787868fab0d1409f45c5a4b2175c27685c51aa11eb6296874d068649223d2c52d068a18a468f47a386aa4ae23cdc4c118891e662d785b10b6631443c18be68f2f0e745e647958092357a3c9c14522ba) (ReplayFast.packedGroup 6 0x32404b869b08f60f3c8918a4322660f541d98fd7006e273c11e90c10e4e44f417c90031ad220ec3ff949a8193025c7cd83890b160914ab1913d07663f5c18c912b0e4603e41bb83af0af2448c97291a309c6087c10883e1226642541d282ab019217d48604319812e0e242c582450d36414c31785f106324b9490592448633025c34d83890b160914ab184af20a60c6401e913d1e8612dc8fd83b91376298a1dcc0970766272201ec759043e092458f81e903b2468c1d782930e2a1b7c0279123227e00f481843899f36025c83185472256160c7eb89cf077244cc2c683af0712448c2be85b887733e6c2a3912b0b063f5c07c8097139e0ee4831458d8d2a05da2c1c3b3012d151e7cd90630062025c1d98fd7095e0e24891857d0c1112be04b869b08f50ee6018948b072d0ece12580ca86ef0ee489183fb076e3132064c58b036e1c7c3194097819244e47eb809722560ff44f8409781923f5c89c8097148644cc1bb9063043a01149f79123080629741d983af13b90ece046805d13ed0dde04b8a43226603247eb913906ee0ebc4f683cf13ba448a1bbca432266110c23d86630d2644f44f585930bd206bc2b5806f158a4f44a258dfb102e208426c9123067622949fb8047254a210c2dd88af227e220c35c83c106ee151a082c3cb2265025e0648fd71f3644e404b83af020a400c0758a5d0806448c1e69133079600b4a8187ed0ff2275a082cf9b076644cc08283cb841a43ea082c097075e44e41d991330ad610dc89e858d117e228c2c986650bd204141e5847718022fa4212823904224d8c32243cb9f3603247eb827101ee294204bc0c91fae44e404b847a87673e6c0648fd722721a7c50f83cd13b504160648fd71f3644e40828097143d088680189d70ff617fc4e98ac4820b03247eb9139075e0414257912283cb1a3411040c9a272032c11d82432182418c0f2901d00822764063864b014a032489583b3079644cc0ff89c710590f2e89583990796448c21d83f918b2115452e43b3949e11845f140c993a203220f2c0cb0486418c11d90c11f360ecc018912b0c8e223c40b881f10661fcc2c1900300ae35a489e869308f60ebc0f245838196090c831888f1042229440b8833067215dc11d90c127e210dc891913d0b0622d423d9095075e33f42c69132905b15c48959003227a19b421485ed04be45b446c882713d6164c41685bd212a0ebc10b82b480ef1fbc03b49d1948627ac89940c980823d8c86085770bd6290c89980c9075e0f3c8918727038a44f441088a50b190326521913300823d8c860847b0d2644f42c980c91db20234801805f0fce4252064c0411ec6430410b826f212a03243f389d094871a7c1eb847a946f010470f4a1d87f226a20bbc17708c2388250dc05703c9191e83189d31f3516363328e788b07198c34f8693226644f41dd8e788767418c7cd8a1b2246274c02684430aee3e6c018888f103e20843f9833b114a0ecc32385830b1a44cc89f946d21f5191e0268f9b25ce191c1d784e300f2015402b80592006425467e91c127a50ece230846b1ec60ecc3064a1ba0c63e6c1db83f913a626a205bc0b708c202f21c4d0631fae3e6c01683af071203e48958609079a15c489943899fae273c831802d016e1fec2ff87ef072e44cc50d900319fa0e2484a4a1ba0c63f5c4e99502820b418c7cd802d075e041489583cd22661d0c1cb881f0ffe275c8018437227a19949e84105a0c615dc7cd802d01f20ff408280bf227a1fec2ff89b722a927862c582451ced27761ef887d11a615d4321841f012a44f421b9002914308e45da42f993d617b479c8f3b038a205c19c8833116a08ac84a825d042e0f8c750911b05f23eb2393c437290a400c84a81ff0a7e205c0e246438072463c1c24579848a273c7cd8381075e44ac1ee85b90d2a087c58f857920a63bdc36f913e8c1703dc05f4609939e1824899839713ba207a304c69b139e15fc71190c10c1202dc3fd85ff13a6513a304c0eb08ee400c2198cfd13c116e607c83fb28a112be8318f9b0072100c1ef89a910fe1d0c0fe8801212a275c67e900288eb0ed41c242218b3a088493a43b38bd643020bbca1d08be3c42082c0bf2362546204bc6631f360414895869f0d2644f404b842508e904062b584031c79025e2f491330b2615ac7cd8f370b72448c1dc90630e86223ca25860b27a2205c40f88210a320fdca1d84d90766228c45288ab115e190c32285bb23921bec3a28447298612bc4428101012e05da2dcc5e90b2615ac01684030776538450d887510fa228445188d3118e190c30485bd0b721bec28d820d0d721c9a082c0f907fa04145804a25840243ea082c3fd01f2198c01683bd076e44cc891868f077244f483185e90aee04124e7c099012a273c8604a1f88f644ac07c83fd143b2c4c2328b0093fb0ff41fd91392ab6448a4fdc695226527de076900293e303ec52e49ed87fa100c89583cf224527264e48fd693d7082487d49e781ee3f5a4f0d13d06024252038ca4f166a01c45f049dfa2fa007a4eac8370bfe27524eec7ff01ee02da4edd123080603dc52e49d9a27243042f581f90446087410b913304a6425480e85950fce400a4ebc09501d602da4eac88f13a7081c87d49d1813e400a2fec21d043e17f24e7cf832005272607b8f9a8bfb485c89940d78bfa)) (q (ReplayFast.packedGroup 6 0x25c01a8071212a03fc7eb859d0d1e44e405f90630b0a087c1248233218208d418ccf9b03ca0be61e88422846b025c1f98059005a08d43fd885a846708e42fd8232846b0ebc8d487ef07be399c89183cd225502fe04b803500e2425407f8fd70b3a1a3c89c83f3006e2b1440f87ff074a02fc05e90c1012a46248018433053e44ac21180f9287e3e6a07fd139144e26dc513906300ee43042bb859d0d1e03fc801853f102e223c0e28f9b2246088c1e8879081ff289c83180ff225643ec0d98f9b044613c20d9c031289e207c3f9815b80b203f4a3f40ff944e418c2ce868f07e63ce479d840f2a66104c219921f2246038489b865b1352152c8c183af031e4d142ee40778bf608d2038c0350b3a1a3c04b8f391e76521467e82191f3617940f9806b00d23db42a585851d2e196c38783eb289a45e43cb906109da26dc0384035812e0fcc89e803502b627847cd8077226603fc84a8205000e3f5c4e7802d0366400c7c19363000a521c8918825081a1fe489580f9017106ce01680eb05f1001e2c98f9b07e6105420b912b2246485c336856f000e002207fc077226600d40ad89e11f360914108825123463f5c8919217139e15bc2dc8319225501de01a815b13c23e6c2c58245227a025c1f98a27043e3f5c0ec91a3139e00b4027912320620c9c8608077212a4d8c02c80ff104a2894a4340ff83660dd443b87d90fae03fc89f833d21b501de0ad8035048a162c10f81d9009e40c44f08f9b144e3f5c01689cf0d2a025c1f98cfd2406400c1d7805701da43ec05c815d00ee1fea193c15b006a09142c5821f03b2003c8ab403f8ae20fcc20a84172256448c01f847486331a6c13a41e7a266025c1f98f9b0e8603ac05b83bd242e103489541af8afa00fc0fe8059076e53f4a3d415ba0c600d404b83f302b644cc2b881e7218206bc84a81ff06323f5c1d293a7288d0c661f98415082e0c6489541af806a08ac7cd81af042e27ac543422b812e0fcc1cb881f0ffe21f41d280090455079e831815b035e079c01a422ba246105c7eb41e7a0c644cc2b8809707e6219c8ab8fd7012600dc05e87fb0bfe27ac8aa415ba0c606bc01a809702b643040f3917d006a15fc34a913d012e0fcc67e920320060ebc6b48837107646a43ff83a51fae105c891803f0afa0e120f3d0c1227a2a1c11182191f3642549b18301290e3f5c412841710320714891415ba0c606bc0ad8d6b044645f4543415b806a418c0d78f83200644f47cd803102b63f5c4eb87fb05ba079c0fe831d2129079e54394711385056e01a8f832006015c04b8415082e0e248959123212a03cc1db815a835f00d489e809707e6092c11e8fd72182273c2f683a50ff61fdc2ff8833045635a49b1900319fa0dda064c3db2129016e02d85770bd20fcca3d8825035e448c064840f0cd244aa0d7c8770b2e06bc1ba803f139a227c80584890d7a1a9414991db227d03262078099225621ec8014099809a4c7a01ad13d2272025c1f980352266107c46588330192079c7cd83b9212a0f848608d69064e400c04c8fd7048655821f0c21d04722a1c1edc20321f50ee6022821d1e723cec172805f218235a480183e322de0234786814909d63eb20f3c0c9227a025c1f9841f11a61ffc46791a911960ce4004912303ce4254102887328e24d8c801823910dd079e04b83f304220b948d190c104863f5c04c802d0179032689e809707e6107c46987ff119e17fc46588330672418c1cb8f9b019243046b49003074a3f5c0f3909503fe22d21d2c03710b5079e10b805d27a64d2c76c40c9812e0fcc20f88cf0bfe418c1cb8f9b11960ce433285e9019242540ff8ac528e23f5c801823b2ac1032683183971f36025c1f982171f4e08d47eb89eb289500d689c913d012e0fcc0648a270b0a087c7eb81e71f36266c30890c101323cd484a832710761ffc05e8035007240c489192bb287e0f442949233011d079e5138fd7227a025c1f9802d0772087c1728239212a289454340c9a27244f404b83f320c6079c7cd80c91fae00dc1d283b9a182026405e87f7106635a46de900319fa4d8a1d2d063012e44f489c81e71f3603247eb803707e635ac1109003012a02f43fd85ff22fa2b12110c22300ba02a497783db269651bc046808f25a21a7c8d9832c8193088c83185770bd20fcc8c590c1019242542cb8221200645f43f342218aee017476c8a37075e0f4489591232a3200fc3ed8384819333f40649003225635a422d951883cf418c2bb81e71fae0e941109094874b00c404b83f303fa513c40f87ff0c150886831803119fa08820f3c577227a0e9486083b9212a4d8c02c81fd0b2e22340f343b999fa400c4ea8d68874b15dc11d8389212a07f4a278817067251c41ccc86f20050e2611d821913a62a1a18cc98922450be6a38941501710aaeab090028437017404641e587ae0792064c05f043628da05bc02d012a540c39580b8812f025c06489e1055644ac17c83af20c6025c06483b31fae00dc4e780b70ff617fc18c912307320dde899857113d6511a18cc57d07f6190a17cc09701920ecc7eb955b13fa448c6268465076a27ec62e42aba0c60aac52890630556032404b869b08f60f3c89183d50792290c899847707663f5c4e782f9086e27da17cc44f227a0be422090b109f61434066862e85f33e0c17c90c08557) (q (ReplayFast.packedGroup 6 0x3daa1fdc5831f310ed61da911f077a3e4206cc0d9224203641fd426184c217f2304d11f2112080c87743b5876a0edc7ca42b1856241f22ffd12520b2082c7c9400380063a4c12b8ecc84c309847f382551fd90986130825b20e517f67fc908704ae42d22fad0412076095c7f145dd8bba151a2f8c5f120b63dcc106904e8be317c410382091f2917c6879820b1f1117b689790b904be3ff22eec20303fe413a2cbc5971b6d03b607680f71ed516f61f18f070a9207622ddc1f103de152400681d88ad73f547e082591f89102e2b585bb0816423a282c0d9224e14147e943fb87f63f4a2ddc56b01ce08142dcd12d08063f422c9cd090f72342a123c70325f61ce45dc85ad048d16362c9858c8b2f1ebc6dc4591a3de1cfa2c6c57104163a3c1cb45839f0235a47b545799f023e6412f8f6a8adf09647bc42a789020a9a2b5d11f1f22081484442638ad6098c8488255217915ae85a911704b2421a2a3d08d2076082483e426384c60974839450587f64482129c253027d036678a83fd07f23f3202bccfd0b46524c7ff8f9700ae10a407980d8836306c4848907304be3f9a262d129216e097c12c8ffb19fa422a0d8c4c50362096480044c5a17a09947f644bd97da306c0f08c3c895f31dc3d98c7288eb1b7c7b0445b98321ecc60e4449982e1eec60d440b88063f020eace7103aa07643718738880f422c1fc908887c316142a143b9959a1ebc56541e783ce3a9a1d2ca4b0f5e29221c4cdad11510e160228eaa86ef38ac3dc8e2c867b0b8c29686a70efe4e8496e43278a5a4f6218ccc1b0f72306216ecb2b0f5e2ca2155c4bd0a121e7a11acac90f722b2a119d4571b9101c60388d4684571cfc39c84e50b1e0b4437a41e7838a057407341c5a05a3ed42019028838737d463d87af18f106ee63987b918e9056e53287b314d1040663b87af18e9039e7b28f9708063e42064d51d267a2cb205fc5051b8d02e68d091ef0e7e12d42d640b79b8e1ee46e440afa9a202b6046808f09da245204bc7b318ed024e59387b3165501e675d87b90f66390203bcb290f722c9a038c7af1a9100fe1da8a1c807b15dca24888e806f0eec4d44035a4c6062a011c03500e21a242f7802313c209142c58f9b0c5a00dc899803d03f208140ec9095001a51ca01ec03500e21a2401182450b1617bc3168037226627847cd809707e600cc7eb89cf005a02fc84a8059007a103489580f9077a02e43958078807b025c1f9803500e2008c12289e11f361a242c585ef0c5a00dc89980331fae273c89192170ade03dca2840378b3a00f2019c9e11f360fcc20b8a2704a2448c89982110bfa15bc0198009212a43ec43a887d10fe01642ca955e804700d44db906300e200d404b83f300463e6c04990c1007e3f5c01b83a50ff617fc8aa81c50ae2448c899822307a21d0201fd485212a418c1258077200602b48998595007e53ec07340ad8d12131203bc24b2ac1008e8318071012e0fcc037803100ee425405b912b004643040568fd7074a1fec3f7815b21f502b602c803107e6105c891857d076e0e1443f87f501fa01e2011c071006a025c79c8f3b037608f47c1886722ae02bc8018fd7004602b40f3857f0b3a4b646b840b7a0c601c404b83f3081a10548918fd70afa024c86083a5274e513a049c8b700e101de831806f006a01c404b85a703be0fac03b944d03e60864899831d0456430203bc071006a169c0ef8689012e1054343846d1fae400c39981e680e300d40389133012601dc04980710209024e0498097006a44e40389133000215ac1f980b71f36521410e8045212a1654064912b084619cc2c88611218217ac3f3860d2006233c02e8827011a0ebc2de40c9a90a425410e8693017a400c06490c101ff17ac3f340c9847209d205ec6930866487ca998365018102de04b8035227201c489980011fae15ac01680b7212a02f4895867301f2112205ec071226602dc84a8595012e00d489c80011fae00b404983f3017a400c04a80eb01721fec16e80e7218208e43bb40bd806a1a4c04b913900e244cc0008fd7005a024c1f98f391e76487ca9988a12182216c3fd82dd235221cc00482552246446c203840b031e1e7428940b7812e00d489c8071226600047eb802d012615ac1f9821128b6179417290032182026c07589d70bd6040405b880122460ebc19d82e3100e18343ee85b12889024e0389133006a418c049874303fe271a049c097006a44e4038913300023f5c01b83f3158a207c3ff83a5017a4304049865e800300041e580779f36521406440018002418c1218077218215ac07f8f9b290a087484a91a3224609d4331869322560ed47ce82aa81ff0004831824300960fcc05f9095038644ac07f90fa838701dc86083f3081e448c0028257263e400a07fc0590b2a23341de88bf1182231c19c88770fe6519c00491fd05be448c81890db058a491205fc06f0b4e0844a2d81f32346400c02a9123242e0024019887f0fea01e4079884d04e9000603b90c10bd60fcc05f8f9b290a42540ff9485212a165403b90c10bd615ac3f3900300ba4f4c219912b0ce6183446588cf067217fc413897d038616ec00091d3253502fe2b583f3072e207c410887d0676002430691230ce6103c8954071806a025c347859d00e2425407f80bf046609245128318846702fc4db8034817f) (ReplayFast.packedGroup 6 0x165c0868165080e059481c82b101ce2d0c0d68a5c81cf039c0f381c504022cec14c907888171a3422d80b51b6a1ec46dc40418b2e1a4c21b83e10fae118c205804118211a4e0b28693080f05640bf81c5080d1a4e0ad845b0c8b03dc2b745e7856a1a9c2fa81950b1e01ec0f180030c8a53ac52186df003e179c25787f51d4d191615a86a7032a4aec03d81e30006007c23d8597095e204442f44af8bce12bc05a80928b2f3f047e482011ec90ad603d800304a606542cb93c30ea2072411b8647079e0ad22cbc19500f6078c23d864707ae192a29bc44108f106560f1827480f7078c001859700e204fc32282390a6e01ec32187fb0bf2065421183d10d2608044d990f08d27047433a8f96832b01ec0f185970c8a01e40ca82e325ca0e4c0eac1d509e917e68478675211517762ee8255040243b20eac7bb1291065609f800303c6165c32282390a6e01ec321859d285619743fd83a30bf23a5c0db8079032a0114a75916f00ba1574960802901b6263203dc1e3027e000c2cb8645047214dc17a865d1d2e01e403882dd04661a4c211829f2526201c0ea805309f20e8c8bc807b0e7e54d439c916f25763ba203dc1d50b3a0f4403d81e115d248047b68151257605243f6469382021fe405a84611f9d14de30682dd0a6e08ca33ec59d1b1519160ff80708beb0b8c37592e48bcf38ac3d98e2e8b2f1a9c0f18003027e007c0ff858f2576165c2f386df05c653ac282816502b20cf420345e78a8622322cbc01f03fe08e4353858f0c1a165c36f94eb0b8f059442f4597812602fc29bc64501f615aa203cbab0f6a2eb218cc1ab07490ace2cb88490f5e34ec0f08e0c83ff14dc35e41d589ca13a440341c989fa4b720c8c52d278614341598421079e011c439808c823713fc98840e98b1e1ce2052d073216608047c040a3a2e6091a03dcfc11ef203e48454041911208147b2817f1edd000e45c8002807f14b4051403586c62ba2001c03f000609d412189de800700fc0ea8243014a000c76c901d2a0e4bdc1f9846d2696007c1b9864b06ca0d8417686f50b3a0f4457481e12856423c81d907d2112179c182811a800700d4052804103aa090c01f80e90a66000c130807b0d721a7c38187a10a12151c37a83d7015901ee49b8533016e280c38187a10a12222c056400381d214cc02082430c96007c001884d0dea1c0c1eb8a37011e02b423c801b10e63a0c329807a80070d8c2998ae903221c0c0e480030bea0ac40f080ad060a423c83983d707a217ac203811b2111072618c8448815f1c0c29986d303624bec1558a03015d06462f1832d016e0f440d886e322f219f2074c2430c9603a40d8818b84661eec3da8dd081d33a5c2e34035814a01040ea8243007e280401a809f1db24074a83916f25ee03a429283a30f4a11b437b84eb2532064428487510c964e4c32c403583aa007c052804103aa090c01f80350e9a1e940c5864b2aba216c37a86e3039100d60ea8243007e00d40ff431983562b1a01ac6a70db6075401f8b53014a090c32585c7036200d418c87b5140d171e72285f8863306c4501803483ff192c4269365017e150c0d840718d3a01c2052c1d50486191a01ac6a70e5e1b6c02080a5031600d428485030b8e02b2052c6a70db6029415a85c70d56498c30041d5807e09d203cc7d900f100fe45c803f0486012c98f81d5212a430480182570486468c8918a27226644e40658d5707e6000400286a31f3611cc15a41d5807e090c025906b0d4e4c7c0ea81ff113e1a4c0d883191b6222860d5819f14dd227e01f8243144e012c98f906b0d4e07540ff8db10a76223629b887da11643c410191248fcf083484641ff838606ac064403f90fa1a3c34981e3227242548609063226644ac2f5859503fe000401f87e722464fc4801487f832605e409b487d84e2078c011936323fd21ee29b864490ef01a47b6450790e60f341e384f90a0e21d6210843c90e711e41d5847a90b70f5c15a469d8f6a1a72426c6f5065a07f2413c5a7104e07ca421c9c110771cfc274808e905b52148508f0c904f005c32f4801a67e1ce427487fb8b0a16923fcce2f0f5e38b23fbc0e5243e4a4a3facfc104063f4217cc54703fa023c1eb82f88fdf056427a47d78fae118a3f6c159148a06945b047db8f7629223ecc7bd1c851e463c887d88b433cbc3338f32898f131c2d087748fb344b4333912e8faf4ea433890bb04ae3ffa3cfc2011f291e7687a867121e51e46335867122690a6e850829a87eb0fd42f882f78b461d7473583d31f0a01a43cb82f705420b5470047338bf217de2d3945b0bca07cc1b1870f00d61e8428685f7282d1cae2f8801e8e4f01e46fb90a11cd617c238fc0411e3d1bd635e867520ba423c0fd90f48393072435e46e38d7a0ac42fa81fb211e3f9c20380f516251af659290f08d731eec68545f98b3a197432c8e970bf24adc2d246af88f6171c9c246a58f7a381234fc7bd0f763732346c7bd1591192e2a3801e8c8f07f400f4645a11642dc12c912883fb07f4357907c83fb19140fe8de1209d19167b981fb1f11190e32191270ce24492321c6750cee44b2306c60d2252199c893460d8cde19d489a460b87d651322fecbb92a8917767c082551f1d15be7c0856f1f31091e0db82468a8f151c2ee90f303f6416a2c1c54903e503be7c98f6501de)))) (q (q (ReplayFast.packedGroup 6 0x2b0403c877f09ee02c20d9c03f0e5604fa0a9d19f1cda005c2c14111a4b227040fb40ff8efe02c627c8fac807f000c2d1821900b6524c01f405b944e086467e85a303721a3c17a85e50eba054c006801d00d61ccc3f4805b0e1e4cec1b187a1160a1604284804907a645fc83082d90fba26746ff405b9d2e19748bc85a4807f289c001821919fa168c0dc86d3027e09c43ae8e6b001a005c03490a101da00ec03c86670b4218343838f31078e21ca01dc003043239ac850875d0fd201a40358a2719fa168c01f80b105ba016c01d40eda6ca498c292405b800633f410c875d075601a40358e6b0da6168c0dc80f300b6104c4ff823301aa38ca02dc4c51e523c9c02d40bd958e2c6c3208b2a81633954729857900b73db49b28232807f2fa405e80b080773f8c1038ff28007070489c800304da00ec899805b218200fc33287772279016e84a859504da09cc0fc803f0cca19cc89e912b21f603fc8019533243e1c641b2911b04aa0b846a9403f84da09cc38480228077000c13682730382425489c81f9043e088c8318f9b21f600ec860803f1fae07941cc403b8aee04444479003102e06cc19c8833225622d489e80ed2a66487c7eb83650076095488d403fa2724d64065803f227a21bc801826500b5000600080ca83cb2b1440f87f30ffe00c446d80bb225507561768a6e83932b243d98acc8383075c00140098776555400441bb833e29fa05dc09501d6540c05d83af07e611ea08ecb27035631ca08ac0311cc2223a088c53f102e223a07dc0fb1f9e03ac7fd40fb81f203cc7d940ed88661012073c005224502f605e86a714021b7c36e92fd0d6e344c0618d4902324e44448885d033e32248e88d2924ae2ba206cc0451ec102fe19187b9292902f6038853b06ca5202058cdf716461d5a057ca9b0f722a7201fc03f01950296397873524fa02b201ad1ab0175000e2788003006a425405780a5016228947cd90fb040644cc06c8fd7227244ac1fe899b004605fc07d903125760b1486d91ad05be2ba4572846508460f4457140a5806a0292057c035015e029684a8a251f3645f40529094815f000c01a8fd7212a44e45128f9b016202bc2c2832d07c2178c308912b227a0f4486093630cd20ec489140b1806a45f2052c0a5015f0f6c89940a584e239a2020c0ed1f6603c47b24035817e00d402081e30006029405780b1008a02f405b8d19232a50fc06c860d0bf2108c2828801084e039c1b181c081cf1eec42440d98436290a058c2530a8e1bd442d82370cbe1d5497d40af8082029401a81e3000602c40748239017a02bc1b940bd8e063a4441d40af86ca01140db899b232a50fc05781e50846141467181a5162502be381853305564bec05780ad1d12222a05bc4750d4d02c602080a5006a078c001854704a607fc42f83d710b623242f08553046d029601a804103c60294058804504ea08e405b869f01b2190c3c880bd0fad036619683e10c1902de0db86a716461e942c78f610c861e4423b86d90caa194c4b140b1909a151a052c1e3014a06ec0d58076814b000c0f18041006a029413a8239008a06dc3538a012a1a347c59187a50b1e4aec7b0842709f6509436c80b710be27a4088933701ca11dc058887d074e05da05bc74d23f618048858ee9011502962a3832d1646178c35e83d101b2108c1bb4035817e00d408a81b70082078c001859701ce079c33a86670b0a07241f088010b3a1c0c95d80a5016e1b0c3d086d50eaa258a05bc36502ca05643ed80f701da487c08e40a581ce079c2c28667039204fc95d859d07c206dc913950d0da21b7c3d289631ec20b8c0b286531e0e05644a3847701da28e41828612806b078c04d81150082078c01a885f12fe3a0a01ac0030b2e045402081e3038a06ec03b80b5027e0ddc11c80b7014a075401a907d0fce3de201ac1e1006a17720eac5850a86178c13181b126960d9407241c58d4e4aec2e3411583fa02fe0f1809b803e09d203dc1d510bd010605f81e3008201e438a807100f607141008221008a03a411c821b0e721e443ce846325763d8421386e5017a080c815829321aa030c9d48ffd225a42e416f8449013636f408a883710ae0c6a10dc04503ca0f5c23c808d04360eaa074ce771cd203a2110c07b0006078c0208071017e0714100807904a6151c17c83d709da11e426382750cfa0fac1108440840307f407386670392079c4b687fa83cf039c338879d0f3e118a0e2c1e30082043608081ab05b902fe0f1804100f201c403d8003017e07149f78a4308f60f54304873f0e0e04343ce8463040616e4159410d8466043425d8ae8838b01ec0f1804100e202fc001859708f604343dd81c48393424487b82011f31071603c81c512924aec27a923f230107160b287ee821b04043fc80b505b9039e8478f97040243d205fc1fd1486151a020c07b03c6000c35382b5032a08e402093c3067a072437586df100e007c23683cf079a165c32e87910126191405f40418bce0ad40ca82390d4e163c03d8003008253ac52186df0f221e74231801f086e080c3eb840b1fa101060ca801f0bce01ec0f1819508ee14c423d83a3056a1a9c2fa82392576163c001859700821b4436f86dd240e4e1435780c30e5e53243a883f10efe180427c8437099a039c1309039021a1ed46dc410d816a071408c8ab881cf) (ReplayFast.packedGroup 6 0x91434d81d9280a1c8c006800f22e21ce45dc80ef01c60e5496385ad23b903be0d8802d077103b634a800081bf175c2ea808c819b4954a0240b9a4aa4e1a05bc2450b1614cc15592fd25f613f428882bf0d2a1a6c391824680ef1a9403b409583ae025400080030163091413a409584e60004001869b0e4609142c581b703b20034007809501be02c41b293748163000404a869b00060004122858b03b2003400780df29e20dcc43d8998812b000400180950d3627840db81b1005a08d43c281c8812b09cc1284093804a05f2001c1d70005023e3de8b6280d31eec59840638906174405c405b8cee19bc8974057887a00dc27d850d019900fe3688804806f18bc2f9843c802f161ca8f40038006026c00180010d3621eca9340038a8e07f401b801700020dcc0ff800307ae216c02e808f28de018c8eb40378a8e00dc00b800127623e1c2a9803f00f2478c31591af0c8e13f4286832d059100fe00b8b2303fa0cb443d8544807b024c3da87bd165d00de00080170ec900d620a83b2802f000434a8546800715fc9ee8a4307ae102429b400180060004172801720c600040018035006e169c136827307123eaa01bc017000608648999139227a17a4332803c8003000401b8663002e44e479d8f390006084401f913d290a3e6c01d913309e2005c1e5403f8422198c79d8f390cca00ec8994001802e418c01b86632272000c01a81f90432085c8998f9b0cca19cc89e912b04da00047eb81e5200610cc6e24037800600dc1088037002e44e486085eb0006418c01ec1f90046085c13682731f362ac401e83f323bd00de00180172272430401a803709e23cec79c90fb007644cc106803f1f3500ee2c2802f805e39aa01bc5eb04e2468c40d805702a6448c8998f9b1fae53842ba840310f100d600b9063002e000c27890fb040e08247cd8f352265005e0eb8016805b03ec0774017800600b44138016805f168c3ae806b10ed005e01780171e5a3cbc001802d05ca09d411d80350b4633f46b5875d1cd63e5c0358069214200ec7b6860d26ca1604283887307ea12dc9004017800600b4413802f027e005c01ac003005a00d43c88003005a007c11d82e5006e42842f894930b52016c04a92591075025603c8191095d016e7e88fb904123f2201bc01f000600b41728f0d0be1005e001802d1cd61d7400b94e500d201ac6b58cfd0b4604fc11d802f05ca00dc01d86670b421834798850710e63db4383936505ed00ee001802d1cd61d7400b94e500d201ac6b58cfd04760b9400f803b10e60f3402d87070a0e13dc280887480b7168c9068726807710fc07d80bd20be081c87b40379ca639547b6854b046d00d61f18553184900be1388003005a00bc0018035005900be01781f2806b154c118402f802e08ba016c02d000600dc129803b006a44b402d8f97005e007a02dcf2d1e5e084401fcf0d2926011402f83852096023201dc0370006094c1088194806b078c0168f2d1e5e000c01b82530422168c0f4824909d200fc2f2875d0e0e01a43cb402f841a43d2016c03704a6000c108802f0b4e516c2f281f300d601a402d81e305ea00b400c800d006a00ec338809524b2217a04ac0b500ed00ee7e890b91ffa03ac01d86a50e0e496415381330fb643cc0ae902a80772b1c16e825b06c6445201ac1e3000600dc1298211005e169ca2d85e503e601ac034805b05ea00b400694850d4e489c05b92bb0082024c0ad8671111100b6124803b075e040c7498e751e4a0f7c04a80eb005a100c01a405b800600bca42803704a608442d385e503e601ac0348e551ca604fc138803b1f2a19c47b2801d001a516c0dc805b01620d8c99d870f0f42074402440b180820b7202dc6a7244e02dc2c78327095d00ee2c28f6c805f000c01b8253042200ec3c8813f005e01bc0f1801f00b60f8c75085550b524284058820d01fe03b416e40ff80de000c01b82530422016c1f185550b523a8485080b1041a1e4435392bb1f924084076817f14c503b607b8fc8816300dc1298791016201e4080822b111102c601b80030162094a02dc0370f22016c10680b50c922b1a05ac06f0081016e7e88ffd0bda03ac563402f8076000c01b82530422078c02d805f070a011404684eb005e3c3441685490b5616a40a4925929d62b0403c81a101fd016e0f1803b0f22000c01b825304223e547b2805b1d4242840868003016308440e2405b9f320fec2bc883d158e305c19d80b5083d015e1088e770a92524a01dc03704a6000c01d8271007f06e42d185851d6208443ae8e6b001a01ac0348d1903423db201dc03704a6206c0014037807e000c09f824320ba00dc0fc8219042e09bc89690f51f2e0e5c3908031103e20843f988a50076015c6f68fff14360ebc1dd847b081e448202bd12d0c86449c1de85c0807744b489a87910b1900de01f813f0486417400182710076169ca4281f31f2e1fa402d83f3016244b4207820b006e448201dc03f027e090c82e803b225a007c10490f4807700fc89a90bb027e09c41218f2d1e5e000c0dc85a319fa1b4c7ff825f0eba015c7359493001a005c03580690fd20eac89380ed1eda11e401d85cf0d3d06ce387870c8163169c0f985f70c16197201fc003007e08441218152807f000c01f81e3027e09b40d98ebf0e3e20b4a498f0d09d6052492c85ab0b52)) (q (ReplayFast.packedGroup 6 0x4d8ca43830110563f5c3f9809f01964b3c20b84152062448c89583b723f900262bf95631ae21674341852d2a1a1d340ef922f056e49ba002c003212a3e6c000900304da0024002912b01e6008400b9133077a00ac01b8257138900de5638abf08a645e4561402b800644ac7cd80012ac6032c2c48fd722460f7473d4021800644ac801913d04ca10a45638ac308ca45dc55f4005801209b40019003212a3e6c00080212266001489e826500d2015c227400580063e6c84a826d001200848999003000200ac1f9840d116e448c00290c0805709b405140218006400c0fc8059000215fc10f90fb20c600c400b913d006e0994a438415081a20944158fd7224620643f980eb0afa071c1898074802f15fcab1859d296a077a004c003200642547cd8009225603cc00b91330bfa2ee41de8b071d02114c8d28b02802f000c80180231e72000430185af0bb601c42e4804b002e09b42f795630d0635c40ef874d2a1a025401f922f0042024a004c001002e000c87d826d200607e484a8f9b001244cc11287391d6640c40ae802b227a00dc132806987e61034073402b800644cc7cd80012ac601a41f9840d1fae448c075810e8013000c87d80590046000430185af043e176c831847b005610442068fd7224603ac2be8e9d20620024038d13d04ca2b1c55f851d1d5d00262e4826d0bde1a0c6b88725007e1eb4a20871a8007000c03882170012524c2d58f0d00025214045869b015e0d8406080b50c9d022e001800900e2085ca4985ab1e1a521404580af06c2030421c80b58a1e4742057c0e5284202ac21c408b80060024038821700a620b403c800104ea18a414780651e1a022ca4989e119fa11dc23d83d5015e1c42045c15102923c1c04540af9e563ad41048f0e80e30024000800300ca02d403886890d3609cc13883e31d4215242a985ab0c661bdc07280e302a20d848ae4071816a02bc001800919fa075ca2d8ea1214201c205ac1e3015e00240018cfd03ae516c0778103000600240eb945b01de3a840578cfd24b217c435440af80060024000800f84220f8c2d585530b1609140ec800f28b60194057862d0c661a6c37b80e2815f084412285bb04ea202c2de405b8aae07da020c5ef0b4e19641b19302805b17bc7b840098012000c10b8fa700022784020882d00a601e450480bf04e24a5c02f82170eba52140164053a92616a402f875d022220ea020c00100a6000c0048217290a03bc369805f0eba3e9c00089e104ea08f40a9828f0a8a00b607b85ed04121922004c003000200240eb80b7016a3964020869b015e00b402d886704a202e42c994450e421922057c0010012075c05a80031cb2010405b80cd015e09c485085bb0be1033605f80c900f21a6c05c8251005902d60f180b4817317fc07e80f51ed502d605b86d303ae0024001800104ea092c11e8245016a4bec07f872a816b062c03180b50af102de0eb8009000202dc3448041808201da05bc1d70006169c0f9801d0bca00042f781b90d12077c32c80170ba5016e7fe8f9501e64492004c00100a60024001800103ae016c020c7650081016e01e92270e190026000800900a7187c09f40098002014c3b280530e2a000c00081f9002e043439c8bb90da21b7413682f3016e45ac02580b925fa10fc06683f30012389402d4009a23a3e4c004912480b7016c1da8b06819b11147c98ffb224a44a406680f1017902e60dc85ef0b4e077c99b865880a700040eb8003017203ec13a86250372012c30b91ef048a00b439c873f00a617c43b484b10966169c14d952a81f7000400181d7017206e413a86290c4a185c9c2920706f6164205cc1b90b4615fc3ae8e6b0bc2003400e806b26764b4c27480fb0d06185430b80571db502de05c838325ae2d4c20680b700ad02e65dc81b908f611e430a84090882169c32c805324760d8c05c41538372005c02991ef1085043610c800280e317c403841038be20a3a004c0cd001103fe0dc85a30afe53442f040f781ee417a07dc1b90b4601ee2f084e900f503de7f1825f208103be0d991fa81db169c3f285e4819b016c33591288173007495040b7837217bc2d38e970a82159a01fc03f0ba2014e8d087388007000c02986890001001612b80048147558c2c58224812b13ec3b8843b096a4932029c0030002075c13a824500a63af4325405383ae09d40298001048a07fc00f4053800209d4122809500a6000c3ef864b0b3a1d0423681de812b00040eb8275048a192c314801f0c8e290c0ff406380c60b7203dd1a10d95014e0eb805280d310549c2858925d9014e00080030bde014c034807b012a192c0298274812b162c12280cd0c5901ee0008683000501a6000800300a63af413a82450c95014e00086890005012e1be837f108d000e00088b7000600044f080950002000c05b800100060914034805301460254025873903163acc2b7856b02b203dc0b283a48097000c00082450096062c98f81b080d3014c05180010006162c122821f03b2013c0b2807a80c71ed403440538146025400080030b1606dc07680ef0172495439c8bb91ac21b44006800f002a014c03192d70c2a17cc23d8439088a038c8929129005a19ac05e40ef81da087c00140ed8002000c05880a3812a000c0db80ed29020d9425180a281db03b40008003012a09cc128858b036e) (q (ReplayFast.packedGroup 6 0x51e469241058146040e0d481ab147503f607d87450062146c19780570682499c06180fd280e01d435f91a7152e373c275835706aa32a207fc19f150103f693380c309a205243a287af0a360d848e891cf0332143c64f80750d7e4f1c0b291a7121e558427588b3117605dc29c40078e8a1ebc7ab800681f7004c1a08c98813b02745a780f38356292a04ec1a9035a29a2018c031013903be0cf86cc813b0d0404e8bf681470efc59f409d86823fba018c0a3068203bc018809d1ee902be0578dab179d02be0cf942c813b00c41a0832f0ebe1b84061896709a2045c3d787470a361bfc8da8351286e04e448e844308a6205401c8bbd17f62fe45fe818d07464bfa01cc51b0f5e0d443a384d10dfe04e4235875a80631ebc1a0851b065e00c457491b5122e247440785c3237e22cc75b86030072051421791b30dc2044c06184d1193a1244221838107f2027462e82bb084502763018173030e02cc2118d88807300e45a481ad14c500e61a081a916fd00c61a0832f00ae46cc37081130186279426881170f5e1d1c28d86ff236a0d4409c891708d6114c8df8eb70c0a2944005d1b5122e170c2488375242a203c48c83510dfe1dac36286bb08fe1d1c0b98565015e061c0da803104f6027401c800b06f103be00980f301dd03e60d58a8481e70d0400980f3180e06ac1b5895b12ba166a079c3410026301c1a0801303522e12051c0a301e603de07b819f055903de8548bc481e7028c0098079068203bca038f750682259c26d86fb0e8e146c8da83511232373c09c88a70d7e494c061875f150e04b4038931702ed03be1a08ca08147004c03c80a306820cbc07780f11b061d1428d8b7b028a01d48f38169018613ac2698d7c81e3312c0d58afe81df0d04ab540a381460d044f240a38146004c03c87470a360cbc07780f1236a245c8df811d278e217c43580c281e3281463b40ef86821d1c28d832f19320d4437f91b5122e46fc8cb8ecb193e136c09c846b146601c455540a3868227d2009c0a300ae3a0c16780ef00261c0c9a68da909da4c82077c0570682028c7488e83059e49dc13a40ed833e06ac49440138026005447d40eb890213943cb40e788a618f44e540e58dca13948af40cd90aa032e55a81ad0352293205fc0bf070e2d3205fc1a9107102ee387836711e608b43c940b9861a4c042db807311fa20c410740b782e61d1c2938108816b0d9c38c88f3030207ac3c940af88fe148440640a38682015c43680a318060d044c18985065e2fdc0578c010f162dd2057c4db0a3604fc08b8bfb00e24f5448788b30a7211ac52840718d6e1afc03840a38682028c0d58ab28147067c1a080a30af6147a051c19f0682028c29381ab14da2ac44998931154a0d94225814503321bf427f8d9b098213ac47f8aa881470d041b18dcb0e1e052400e828303560d8ca6e8a6d1266025204dc113025a16fa04ac14906c645742648180812706ac57e408b833e125203ec4eb06ca112c0a2898080eb044c0968e9b018501c647480c280d323fc57840578682015c02cc9f5166d015e1a08c05034e55b2025c6fd123d010656e8afd057a2bb201fc74702e6221201bc7ab0a7900d637d845080671e343c787450e921bfc70440318e920caa017c707234e052400e402b8e920d4494640238dfa0bba00ec2c105fd005e290876a801f14849e34009908209a2003c5210d7e1354483400589aa26d2000c00504e609c454380030002001434a913307963e6a002c00500060004003800919fa003c3a1809a8013000c7cd80012006005c0018001116e430400480031f360414003800500063cec79c80010afe00ba004c0032006002489e825f000e2a22004c007000a06e400180010bde169c413802d01da196c0f985e5218209d488d801d048a096c2e98a890afe1d0a003c00500063e6c0fc826d043244cc0048023005644f400389e6805709b400180010bde1a1c981802d008244ac913870f01f24a2c31687a11fae012404f92cf0399008e001800100123e0c860826d004600ac89e8ab1154218ec12e8ab72236067c1b28a6c80570024001800521f60864899826d1f3600042f78687260600b48959227077a4a2c31687391dae16241ee8b088013000c7cd80012006002400bc0f301d644ac01a8fd68013000c8018f9b000a08448318219226607e40008017227a002418e90c0804319b405e40098ae2000c12f800900422b1a00bc0032006001410c91330422418c2b8826d03f23e6c00085ef0b4e00b432d838921820024895802b077a00dc305825b03ee0d8c88d40098062000c00080351fae511c40f87ff0fe602ea002c0031f36000484a80050d121a6c1398695227a44ac89982050066400c7c190c126c6002400b8fd6806709940798a888013081400180330001001600280030012425200bc00300020944125931f0196418c02683f3035e448a004c0031f3613c40018a24800b000c84a8f9b000207e40028f8304da43040049133002e44f40038fd70067273c0e940218cda44aa003c0030002001c065401780063e6c00280092266000413681f90046005c895802b07e643ec11280fd02be00cc03e810f1fae1fc4891817f10b2491481882931d663b5c18f4017aa66487c219950d1c72077a004c00300023e0c860826d03f2425402c8f39043e43ec8318009227a) (ReplayFast.packedGroup 6 0x28f478b8a40826b030c09a91b9121606ac08189f91491013602682010f52002c18c84c3040508160a883610a6a1394383897301d703ac181404d820a07fc10781ab0402082c29591d10a220854100820b0a56292c1028a47040e28f4271853509020544a0c89231242002c1b0838f0dae4744288885f19220d148b2877f009a28d2103d1d10a221bec28e820710be08569d98c94840f1d241039436841f06ac52593b91471082e10281ab03fe0cc45248a4b148e1b0401b820786aa28d2102c20109ca07fc00581ab013a4ee441a8a38840308040824203835602743d98a46840308040ff833100061f5418c42018186041426881ff12d206ac04e8a49277228e43a98a470df6490444891c926be28d20ffc00b128d07963e386c2826b1474061813503ca15a20fec4650b6237a20fac42b018507ce31d835b0cae43720f5c4ff23e507a63a687bf25fa1df467f873883372b2c59687a315f9053e0f48b2e801706a40d5800b04e228ca005c1ab0352002c64a81eb147609b41b281f303de3a849ce814f033507ce1b286e701be292451a8a3914620cd41a687ca83d732541368181001507a657d91b515d500fe293803e8077085401d41e78f7a49920f2c4890d8d06be1bf81ae834f23dc0d341df81be4aa20ecc0df1da5075e3da8d7e80470c3c01141d181be186a0e6c0df2415072606f82d6838f037c16c41c581be0b520e0c0df069106e63a782e6836b09cc54341b38f9a167a08fc481023d06c68d38280835f04ac3e041a782561f120d0c0df05a505860218160832b090473541918e0a4942003c00726a106360038ea883170cd438b417f8ac20a1a0bec7bb09ad057e19a81f480570c34015411b9c321ecc70a400b8016217a079c30d0e95002e0d4811b01e6002c04e908109b61c54099815f04da3242079c7b50139002e08d800b02fa4204079851d278218ec36f92551d4616bc341860322a605fc1e293fd22a219e423d83cd11ce51048a588b30186122c29c417f8b5e18ec33d8eaf04ea237c2ed91c91d862e7a0bec77b2781046e0d4811a829706ac561411b801642040a5811b013a1f343d481ab148e136c136815e8237052c0059081013a0d84a6e8103009b05441b087cd0a3a06ac4918a47088e110c22993fd148214b431483eb23a24f140cc811b083201341ce414b8296002a0afc1ab148e28e4518815d86b624020a5d0810f9a03cc28e8a3317022dec23584468017217c07881a90016052c8408133013a1eec0d58103192a03f451c8a4709b6240400f414b8016420409987bb01be32540d5810314720cd400f826d03c2000402990948267037ca78400b8352002a08ec7bb0859002e3e9811d192a040c84083350e8e05cc3dd851d01be06ac04e8a391d860d6c37f85650bbe245ca1b8277147e48548df8a3d04524f5435b82d705aa125c08981cf018604cc268800b029610947d4411d835204720acc46b08ca2bc208ec36102a21c1c1818c95210205441b080df013a040c0cc863b066a0d54136945b222d03de26d8900806718ec01940f183520cfa001c7a9000502661f5846d22f24a4c04c841881bf0d0c003405785520b6a018c19f1505001e0038030805f41dc60d401d828a4b043db4013828a262a003c007003a03da003c007002600740784007800e21ac02b4007805e030c197801d000e003e3a287af01be31246188c0d001e0d6c4c840df8f5e06ac5708afb157a1afc4964007865e0074003814509a21d143d7851b06c247446ba819922ba143c0078075120a243c0b491c9116612d40718d55271614e2003c103167e06a40038c48805f00bc06f8057820a00761a0802f0026015c00e8ca1068204fc3a3851b065e0474a0384db00ea05644d78917123a46fc4598a15001e14e435b807101860fb4273849d262e468c543836b06e2057a0acc74700ea04fc93391a7018613ac007815d120a243c8e488b31e9632742338a6c823b0d0409f84ed0fa2171408e81590bae0dac543815f87d2056a0aecbf9033e325a00ec057068200bc0098c9906820cbc06f801d193e21ac0618145027e1d1c03a800f02d2241448784eb239222cc8da8c9d154a119c6b9401d81be05141a08747065e0d848e8801d239e143c15d8c9f10d6030c0a2813f00ea1afc0078169121e13ac45988bb07da327206fc1450fa2037c6b2415ba20a230c0fd906682b30b341658739247e39a47b340df885e46cc08e805d0252037a07cc0f902a7067c0d28a6881f303e45ea411da0ca1ce41678ee8822322845df81a514a504361aa835711422efa00ec14910e200740b24109828a0aec967816481fb0d441aa8b7681c70384071806501f753746ef8302805f00bc018c34110d900be08480fd01f61d143d78031065e499c01780c3021a04446238bcf18e60a340074111821a043e0cf81ab14fd043693380c309a205243a287af0a3623cc1b0915d29ba04344d18c73290601d44da84c91dfd04361b094dd029245744799267018613443d7851b03562be45938951013626d4a4184c9160e16dc54c410990be03f601880fd021200be2768bd7005e0b3c1b6856c821304241a0875e821300c407e870702a20d840cc8a7d06060b0c1b8954e81fb00c407d80fd020a05243a287af0a360cbc93380c309a235d403a86bf136a05948d38ee9152e373c2d984eb0696))))) (q (q (q (ReplayFast.packedGroup 6 0x5148f38165030604a4091851d06964604055816d096a12c4064829302ae008402a806d832601b48c240558a3a002c0ab8145000a005c14987d301be0dcc8f380c923020594000816d09620d2c05581230252030c03c81830d5a008413a81f905da033c1ce84050cba05fc7b48fc71f863f8411381d2804309d40fc87d300f214d410882190042064c27f851102f63e840148f691f7a015408a8e5f1566288c5584021873a101498184791fba3f840108fda819306f42a881b70ac61bb40e240ad8aaa153c0ef409583e624e202fc4850e0204cc0564017801646cc2178043000a005c14988e500be03241038331000602544ad87b5129d0256217834509da051429a827501024f7c1b580948193017c002800b2366005c1498091085e010c27681450a3a03840f9801300c607e41b5801f0f9a0a4c0ee952506622a9a031c53500860a4c47287cd0322044c2b982970d6e1b7436d91a1014a030c09b9263177213449c8801902f2170ca378193115a137429c83f10886144ca1283d880bf018c02f409f86d6000a02fc00b236610bc021801705260014276814501c205c419b818f018604940f98013013e064c0bd80290102017c13a836b06de25bc00f409f8016001400b80e109da07cc0098623236605c40c780c3024a10bc021829311ca051402e809f04da14d49ef81c1019107ce4ad8941277224f204fc535028a13b48d9842f00860a4c472805d26f60494070801306d6027a0c7c4d1042905c64b88b3081c3257449f93b91285027e06482ec812b4f1404a40178016001400b8203085e13b400e8062802f002c8d9842f008613b400281450a6a147400b809111ca027c3e681b903222b3c56f93e512762b4449c87490dfe0d448da8623286e246c31d8ad310822a8c4f9834522ca4f24500932f29dd027e00b800b236610bc0218005028a14745678adf27ca24ec568893915ba12e43a486ff06a246d43118ad5286e245c48d863b15a646fc42089f324d24f2435b94ef092e033c43f4017801610bc2768005002e00768238ea30dbe1c044f081de802f14740058005028a479c06184d1236610bc021811309da14d400b809f16a606640c9801d069613fc0b8850b0a1e05ec0418061122a1be4382870101c210ec220844308f618dc32c8e970a724e542f7839b115a2cc457f8421101e0cd491a40e1801600148d98113028a479c06184d1002e188c217804308f202dc98281090c4e1064987880703bd02de268851d02ee14e445588ad2392170c2488b0b25562c745958aff016e2c5a04fc00b000a46cc089814523ce030c268851d002e4b0406f842f008613b429a805d01c227cc0f9834b05da027c27c93df015603261b780a8815725744a8893f1286367c4778944813f063c02e84d10a6a2884014839d0156027c23c80c907de05dc29c88ad0b8608740d041f3a58210bc10b8094802f06dc2b1895b1282255c0ef83350d6e005a070c00b085e0174002814523ce46cca3792c101be010c29a81ef012a0bb40c781f30152155c51080e10a5d02a6014839d0152027c32e936303063f847e382591f8507ce0058005258210bc02e81ef06de0252070c55d01c219649a5419b8e0a4a520bfcaff15f2075c57a413389da1b543808d66819314d482184850d6502562cd85570ac2157449b895d12a224fc14880758cb207ca002c1ab001600146e591d10a220d840a2818122121f24a6e91cf0ffa0664a86895f01861ea49b984ab00ca1c3c287915d278a01d4422919b19d202ec2b0817f023202549c8940300a2170c34b88ad02ee327205dc06715a101d6005800506c20604255950d29ba1ff405d821712b225544a18165066a1d1c03a4005801647440a283610332473ca6e87fd000a04cc405895f018606ac08c84d1052603246749391112247240cd821592d24d8457f419b83362cc2107c14506c24f1425089ef113504ce00581450ffa0d849e28005052645740cc91cf29ba474428e81ab041e00540b38013018612d4267917f0232211401e850f01c6150421c84430a723b244558b2f164e2b24a858afa800b002c0a2836103324f143fe80050f5204cc4f784a11c0609cc1f14005801605141b0915d0332473c9e294dd0ffa474428e81ab042a202c4af80c301f62b7c49d8ad115b62b74a4191d5066a001456981130b6e13249e440fba3a2143c0a2836122ba066409986910d4209cc39180e301f6193c1f14215828a0d84a6e87fd0416083c00a9483008e2b7c9f28ad115b62b4c23284471571011e0a2836122ba06648e88129008d083e8e8850f028a0d848ae8199278a53743fe80e3073a155c1be855d126e25744aa86590872110c2238942808f143c0b48ee902ca12d427583031e460174a42821701c6023413a9443008e18e2105c36103324f143e9813306e627bc25081c104da0f8a005c1a90015046e198811b0f6a1ef470e420795fe1ed457c420395b21ed456f42019c261ecc70741ff8d6e464209acad115be2b649a08ab8809b0c246f2400b801601341b2950d03ca04d40ff8ba90f722e9a0ffc04d0016012409a87a906ca44240ff4135820a04d4005804d06ca07fe0f2950d03fe06ac5248a471b1e28e209ac1050016013402491090f921c3c0a881ff2a1a0d940f28135090214740d5885f1492291c13e84db121e22cc29c920508a6) (ReplayFast.packedGroup 6 0x51429a805d05da0dac1b78f0d00da020c04384eb26ee05a402d80d913c21a9a02dc113001600140158017007a025439e814522fa016c06181250229016e268805b0662370457d406d8bc601b405e910f214a064c0fd81eb01b241b202ec075001600140158017007a02540a28535278a06648ae805d018e021c27585d8818f01d40058145033200ac0028017007a015439e802104ea0d1405ec05d0bc601b476c946f1cc62222050c49927fe231203ac00b000a00ac00b803d00aa1cf4010814502da46040b284cf09ce178c0368091007a015439e8275068a01d41b78001221e439414a805b80b62b3a03ad3c5112a500c09b8f7d009e38d2036cf091c750196025885280b702dc56f8adb12022ae202aca8b151e2a349dc8a9e805b136c4bb402b80aa09b400b803d0a3a002c0028021028a479c061802d00aa00ac5958af915d246d448c884f122e170c2688351164e037c54c8f0d158e078418680f320fa09dc1928183034241c411f8fbe805709b401e8f0d003e00ac5778acd15fe2cbc0f0834d061a41fc01bc36f210900ae268803d006e037c0a2802b00da0d2c1b78065122e246448e85c3114e22cc90280750106021c27580110226048c02d939103261adc0f5407595c6494c584406d828a4f140cc805d0022044c0b1812928de016c0099341128100ae55e8abb00562b22032c14f27024da202dc0cf03ae134448b891d0b8622cc24885390d920e04221805b073a0e8c98a83d880b7065c58740559562002c0a282752586005c00280550696010455b4055801605140cc8275005a002c0a2821d000a4f140ec8ab7042e51748f380c3019e075c0508065037a15642af80751279010628e8aa715662aa43a49381286d00460b484eb011a004402281d8805b01541368ab1002e002c0a2918100aa52a406f8041000209b455b837305da0594091812902da12d4258803d004214d431d80a116a6064c03684ff0a2228040168fa103063f8202ac00b01be01041b982ed000200840a291e70186059409181292302005c01e84d1000a178c01b8275003e016c0c9806100aa02a405e894f073902a631d863d12b60e7458e406181be0b446c6405b803e037c00084ff0a2228ac030405584ea3a8473281830cba3a5c2198055266210d41cd824b018e14b420c4041808209b455880df0042002c020836f2532059402d82d124c2180c0db8145033209b48c080170a3a02845868a23165d028649980a080b701041368ab71562002c0a2804106de0664067826d23ce030c0b281230252075c03280a9044a45ec02d40a980160514020836f033209b40b29181002e16bc99a936f015101960058145126a24dc1ce814a80b70014032805b014102a60058145024604a41ce8017007a479c06180a101ce2c72036c14500d902860058129024605148f380c3019e0e740eb8aac8083002c0b280df00420104168836f04ea4a6412292608083002c0b28129024605148c08017007a479c06184d101be0084002851d06de09d494c8199112a007c01b8041073a06f42ac855f12b624f44a780751269010628784ff04ea178c01e865d08f2399405e8041260a05dc29c8fa511563c2403cd1c9029d010628784ff04960284930930d083100de49b895d127e250c1a8895d12a224fc4aa8901125d0086020800b000a005c03c802102661f4c0a28037012202a49618171038243ec86d8223043a085c0df816082e309b40544161959e2b6456d8ad30b623d62054c04100160514002801700f21f4c01080370086058c09980a902c20dcc1768275015a45f411c8d611d2e4d8a0b0c1450a6a00dc0b19377026607040ab804311ca058c127824d05c6076c2a4854d0e26058448a946f079239cc2118af3162e2b9430c8ad482af0dac0ad801303e602da01bc13302d2139c0618ce90de240dc08c8add159e2b7c5688adb06a200da020c01700f200843e98040826704cc56e833515a104ce19b8170816f1a6456f40ad8a6a3a84238928481574aec171804f280102a65458a8f151a2a6c6c78a9c8083001400581450a3a05b48c08165099e139c08980c319d21bc47d884931122170c8e488ad029e14e4020938114520ef40c78ad280c3060c02a40218016051401080ab04da018400c80110246486a030c00b002e1f4c06f8373000a0084055826d1e1a05148f380c905da0d2c06180790a6a04cc089816302524ddc054819309fe142c287817b0052020c03089150df202b4121880713c252fc23d843b016d02b605682a50e261ac40e240a980ba02a2099c00b01be09b40a291e7000a05a40ec84eb039e090c40389e1011a01740c984ff297e05dc23d912b03063f6a055c0210016005c3e980df06e60bb40a291e700f21ab413a821d042e02ac091818d1d2e4d8c4018aa6815714740058005002e1f4c06f83730696051496180ab28ba008410b808123ce03241768079022b00a40bd80a9032500860058005002e1f4c0a291e70192037c1b9834b00f214740b6918102ca000425a80ab024604a40c1802104da007c2f18055048602b40f8806d0016005c3e980df06e600841368005028a479c03c8001018605940c1801f2302178c02a8243015a07c409481230a3a0d2c05580c9019e0e740bf865d066a39943078b2880ab3da47e5820d1fb9008600b87d301be0004005800506e6)) (q (ReplayFast.packedGroup 6 0x490444891c926be32ba036c069000a29c4537924111264d02034c0051501019e0cf8005150a014c0b980390186134423f80050a3a1d24540892b125229fc37d806714e60d448da93cd244650dc48b89190552110c229845f14ee20344538a7b14f213aca91917907460f94929853114d64c5ca2e92c31d0e0e3405384bf0b964b62033c005150229fc061814914da1bec3a4817308fe001428e8a6f26820d542238917244650dc221845308be20341548a7714f629e41f2918122f24c6c296862925ee1fda01cc19f007201960028a748073067c0298039018613440028a71150a4d849dc8a830c6229ca02ec005035228ba02dc005285900e600290ad00a613b406184d1000a00e43e6844d1c921be407c86df0032001428e819f125629cc53f81b306a229e422f93cc8073001407c819f00a6030c002851d00b62a0c53f803914ee481445591c92682044201cc005033e134419a811714f2037c9a591790c6e033c02e8a7306a246d401c891b1082007ca778a6e80bb0e8c29884ed02921c1c266810d1e720dbc7904039800a00e202dc19f000a29ec53f8453193a22ac8e4810d1ad901560028a2e80a700140d487e0809f23fc94f8a22809b18ec9ca404192060102022c4592875010627581a708e614a41c58497035e106c1c8862111e100be13b8564804f457473e81988043111c49b4019837a06dc0e240118e6249f2005d20508ca16d4a524007804e0deca208136800b001c002857b00150016008800b000e378ca86800500321ee43de8e168033283c70d40058022001ca86800500160064010802f018601044a08a1714222864235804c8083051422584ff1bc654341b2895f033100be08c804b1d922ba42358ae08043004400580071bc654340a280211416479c0644021801605140038365033200840d580ba80430064008800b000e0d9422584ff2a1a00841cf801309d6024c37e851d098206ac0348af8804300440028c388033004400580071bc6356a008c01103c6002c00380111bc654340d580768023002c0a2800706ca066400880670356112c27f8de32a1a008400c804b1b1e030c4ab895e8033002c0a2800706ca066400880670356112c27f8de32a1a2cb44a980188043002c0a2800706ca066400880670356112c27f8de32a1a001449e802115da257c26d8969018500860058145000e0d940cc844b09fe378ca8680051c1e284c00cc74712be07d2008c1ab0016051400383650332112c0bd81790a22378ca8680050a3a037c8f38373018603243e4801100321bf4010801f25e60c3417e802f069a3eea010c51d0016001c0d5836501be05148f38de32a1a03241b987c9000a112c0bc817b0022006400580070356112c0bd81792a1a09d443689330136132200cc14506ca0664067844b0a22378c5938955002612dc27587a7161218dc9028ac91156327c1a6883f129900460a291e70192010449f816503b21324022805a801b0cc43ea8002800f001c0f1800c801f08043dc82010f5e3842003c1ab001a09c4553800d001e1f3c0058005035609cc00380550042014c0a2827100223c3415d89e3193e4e0400c8aa302ae0c44273852301850046006800f0f9e002c00281ab04e6001c02a8053028a09c40b6816509ce529c04880c30d9e194402e81ef0212327c00c836b02622a8a007c00b000a06ac0068273000e0154010809500a609c40a28133001e070406184e725e202b400989e306de45f2003c1ab001a09c4553800b01be003400387cf06e60bb40e8814523ce030c26881ab00a609c4139800500223c3415d8e51193e06d400cd17d03063f2c1868aa4802309c48c08ab7156606d45528aa9061a16dca564007801605148f380c30356014c006827304e200140038113009e2b8457e8afb15fe2a3c37f86bf061a33d2003d1e702ca004400c81d91ca21534148800680a7002c006814504e209cc002851d09da46cc21787d100a603a403280950042015426f815722fa04cc0318aa280cb002c21791b3008600343e8827101d209cc00281450a6a147406f91e725824d7402f837301860a440ef834b09a2068435b889123724724485886d24d22b8497c8afe80b706641ce80c0801f06ac099805b15fa003c57f405b8356017402d806515be2b6c9118adc80bb06ac07e80b700ca2bba02dcaed15d6488c577404f993e026c436404195d6026c576400d83560032015c11b1c05005e05085e2801b001400581450a3a005c015803d0e7a025402d92c300420034176804100ba0204042806d02d2044c048804f01860494014817b2662064c32e80a906d608746c2404f8a3a1344027406d8a3a133c27380c30232013a02ec0050016051428e816d02ca133c27381130186013e027846502b20194571404f8a723b2403c88aa80832b7c5688adb15a61194223400d801600140158017007a008402d8095028a4f148ae800d0026058c264402181c224ea006c00b00b605148ae8005004200ac00b803d04da04240cc93c505124a6428784ff25861cf428e816d02ca12d426784e70226030c09b84dd001a0144027805d156e01b41128041054216049d14041816e0102036c03d260607dc21c85490aaa110c3798539054222ac8e4813480bb0dc455182970d6e1dcc9c894bf0b8605dc957405b80ea002c002802b002e00f402a873d0042) (q (ReplayFast.packedGroup 6 0x4aa480490f8e1b0c1a59109000a10c402d81a916b225845ab816f093e218c459805c80cb00140d48b5e80b71d1c002805b03520d1c5ac8b5f02de21946d04039800200c427280050072067c4de89bf00da173499f403980621f1c00095490092442438186c309ca006c2408005033e33444de89bf198602fc74884df014e46bc3f18cd70c6a181c88890e705be429a018c04b033e00c400281e3007100fe254803e806300c4029c005055100c60cf81ab000a2a14002801b0062014c0328a71171a29ca032c7d100021394002891324021adc934890f116606a42e2805d96be01145ae40538fa200041c9805c8063014c018800500ea019457493b919e50196002806519ca333465a8da104f2337439b4065800a2e340498599198d00c638381a900021394002803114fe0cd4002851d00ca1364902811711563394a858caa80cb00145428149000212040028065250629e41f38a7a80cb337c65487eb1b4100c6002803080a70004029800503521b845b38b5916be12e45b04053800250cc00281a9006302bc5af8da1120a4724050401b83560014154806500a600c400d80010a5200143dc80770a6601245c1808901fe029e2e68e8281130014076407780361ebc00280f880cb006c00282a9000a1eec0dd4053800200c400d8d5d03c601da018c19f010a006c0008529000a1ebc3dc87bb150229fc494892b150a2424aa480bc8037067c032819f000a2a0c000805309ce006c2948005006202245398d8f14e2037c919812d0dd206c2044c0310002014c00d84db0a52001428e9267244a044c494888724d2057c487890b016622cc45385390886022453b81af28e9022653884a504e629aa018c0530036000429480050a3a00c453f888714e6363c37e8a7111fe04b48ac8a768063000402984e7003614a4002851d24ce4c6453f888714e209f4487890b1166229c902941114ee022453540258f921e6200dc19f000202ec053800515021f243819549094601243ca8f55221200c43ca864d0e0624242998529017a006c01294ab02aa45641d682a6817b1e5427285cd27c647a205dc0a70176001405e819f14e902f600084812a9207943e3804922121c0c27280bd1d2246bc31a8e83033e1adc000812b1212001454181730696001428e8335122249a4664890f116648140608ae70a76076c0d140c199724e6c66240bd800a02f407740bf800a1b3205ec19f010a05cc000954903ca0d2c3e3804922121c0c002851d03520d1c5ac81ff2735029e05380bb000a03e40028053215a0004294953f000a067c53893b90b8a29ca053c0a70177067c03440a7800a029c0cf8a84814f067c05340b789ca0532053c00514ea001402e8a830002001405384970d6e49a448291c914fe4d0453740a7800a29fc19a80010a5254fc0b984e5000a147405393b914ee29cc26c920508ca489445688af06b2044c40791bf1106180c0c3922901661adca5f83810e0e4a0498c40a79972481445591c9014e32da033c1f9061a07843869084802b019c8f88cf6800f005400340b1a9da550435340a98dbe252c75181c7043e02c2053cca326823302050cb5b16aa2d9c9a08b6081370c340f088ea812b267c0a4870709da208c1818bd711aa06548af40938e8a0fa4047400183560002047c78d25f218ec65240678f661ed46774039807233e43da8cf080731eec3d78cf28003067c000800504e229b2018c68f1d21003695d80d902c900060cf806500021ea401c8031009244240618005011e2ba4006819f19760af4677400d833e019c01c8e830d6e00c40f2834b011e00043d480492212030c26880050a3a32ec664800d02322184194408f80021eec0cf800d8062000404a800d00eb001453840678062000401c8005015e1eec0788005068e0cc425680028063000401c8005006201d4033808f000a1ef46df408f800a36440cf806c80eb00c4081406d99ae1eec66d40318002037c0018039000a0cd40368031033e2a043de8a7e806300146c8803080db0004002806d011e02ba036c00101be000c19a8039000a01d405f404b800a42b2000c001033e0192000c19f000a29fc0008039018600140368093244e2a04538804b14e5024e061800501262a0a036c06d0072000402480c3000a1f1c74188c91d22079497d85af01260254368892b1252075499b80e714f502560028a8281271344002896914e101b600080390126067c0618005054601b4042922703522d5c0258b588127067c3e380c3000a01b404284ad01260cc41904093800a06a40908b56810b0014714406d89a200140d4896916ad0006036819f000200e406184d1000a021491386e706962a045378a7314da1e9453c93f5115622bc42588a705e209b453540878b660c34887408580a6000406f80c309a211fc002851d15022a0c04d86bf066a045c9348a79120a243c01f88b311320f9429c9205091e110c2298a77070229ec2759317074610e40d883e11cb501e61368c8a800300e4029819f1d061adc3c38e91119236443e380df02e6001428e892b12522a0c5399345066a0d2c00090fb122235ac13f40758e061f1c06f92fd12961b7c823859d26ca07a4274826680cf067c66b40398072019c036c19f000a29fa033c7b5033e00145424039833e019401c80c300ce067c0028a8500d2001437d806d1976) (ReplayFast.packedGroup 6 0x146c13881e1210a425476e830500820024960805f052241ec19290750472071481f80a504123d62004c4df185e4f9483d92f90c760c94004891a8083312c52c8c4718421bfc31d846b0dc24e5426880c28023014c21791b30086051427680ad0a6a0dcc94c93c503324574013850b01ba01fc046809f03c24a0c008872d0081014e49b89870c45010683f909711da42741048761207a091484c401381f20fa4009402d801e13bc1b5802c80632ba4a7a8c28805b003c6f18271005a00c43dd8bce80631eec029402d801e1f1c13884ed09de55c46f1933f005a04440188bc5179e2f0c28d846b03c2421484a830517824b0437086d501860a442688c9d20f622b419285c320ea08e40d04031801e13bc13881a5005b3a442d787c709da55c41a5933f0d6e23243818de314b22494526892714ae294c531817503c2146c84a939b14aa4b0437086d501860a44073907b14be0c9444e933720ea1dd497d83a901ae18fa009c745005a06945df8bcf00262f0a016c745149a295c5298a630dfe471428d863b286e246c52d884111c653bc08e80cf01a645e452e40138a3611ac04786ff0272246425384d1109e234406183050dc22f02007c01f001e004c0168361003611f2016c0130036003ca6e814914ca269c01681c3034a2f448e791d10332520c105895f18aa03ec0618467010a30aa016c18100a9004e007814900260604138820a8027003c009801b00ae0d8c85781c306c6146c01681a5177e01745ea402d89b60d8c1a5814914d2010493380c328fa02fc08985b702d213ac52d40138036004c0168057006229345df8bd50a360176223846b04e22f3a018c03104e2014a020ca5314aa0c4402e40318386198c3e9837301be0694018402d80ae003c01680128063115c52a402d82161ea43e4870f0956372c2998149032a00c49398eff09ce00b4061852102220d4c5268bcf178e01cc9028469115d00c6255952309d651cc0f68030805b3cf487e87970622139c15c80c30d7e450c2a782c729260baa009c01b215d003e00f801b018200b46188bc31816051429a8c3d0a3630ec26d898f14ae264c03e801302d20d2c1b28113275e30fc007844728fa30d4235846701862ba40208c3280fb1ee428d84db131e264c27384eb018630cc0398467088e14e461f88af0f160f0c574402d805a09c401c402d818200b45e88a65006f312460c834d03c200dc1b28c7b236a2464427807d10d62e24615830505d101f663d91b5123621041358c65123a22cc1a680c3193a118407a846718be53bca638c54806f312460c89a5134e2254009827109d6178c6398e7f18a900b618680c1006e00b45e984bd1836136c1a680b906ca31f40ae827118e900b60608037061a1bf413880e10a6a051401680af00fa078405c836f06ca3c748428017015a443c2758efe8173225483f407d861a01f2057c30d069a01f628d80af182d00b6492892714c600b428d81fd14d201f452d4037861a29644ca8997181a2f140f080b91882548c27581ef006e004a060c55b01d209c400d8039034a062406040e9833e0ffa070cbd30a362f3c5268bc30b6611ac7db40d986ba01ba064cff71fd607ec7f240c7aa464a9c8bc40c194c6011452b40bf8df61afca4492ac801f003c7a240798e922cf41a8807880a31f341a287590186303c24084e50a561b74a2091f70e161df435393e1295601448b285030c524ccc083819a80f3134403c40bd817a298a03cca2d16922cf403c846b271102f652b8a2d0f6a04f2016ca63005a294a05dcc1d03c230fa011c1e1069a008a059c1ad1695029e28d806d0dfa029c42f40af8dfa029e2d9868080bb29a41aa805c814306b45a6405d94ce29a4532805d14a9027e04f834d06b6312a04fcc0d06a2307204bc3650199024e52b8089835a2cf2042cc79083a312203ccb490f6a2d3a03bcb49168226e4005407591c21ca2037cabb06be29ca032c7af00ca431a036c317169501a61ad80f680cb1de41ad885125f1017626d8f5e80b7022c23e4055834a2f42029c1a514c5012e229846b14bd01260cf8400808b136c088830724a500fe01f8c7b0f6a31ca01fc7bd012d00e66ee8c790f7631ca018c1490a661c3c3cb84aa805f1c1c075401b80a6006c002819f009600bc0d481ab006200fc02a8049007229c46c78a7280731ee426d8005004a00e45388a8514ee527446e40398e8e0cd428e8045115622b4457880f237e220c01c876680ab06ac26d8335000a016c024c1ab000a29e201fc7b909b60cd4002851d00ca2d5c08b922b1b1e2d844828b59239200945b386fb26be2d52018c031000a022a01cc45909b20004273833502e6147498c922500de044c0c3840307ee00fc1e0402f80960cd40cf80310036000400280df035206ac01c804900aa139c09681b100ba29cc017830d14d6072c536402f8dfa0cd406f80030e8e001447c90fb0d6e1f240e4802f1509017626d8a7900b7045c53f4049835606a4000800524ce28ba01cc1ab00d100c60008481000a1394018954900921f1c3618703221200e40cf8ccb19b632fc65980851d22137c8d7863529ea01e44364039800200c43e395490d8600e419a801b013e0004aa480490f8e4bec31b86c32212067c02d8e831d221adc2d7868f24d22434471834b0316001466481ab02fa29e202dc19f0e8e)))) (q (q (ReplayFast.packedGroup 6 0x9b44c78c1f016246848b280630ea214543bf40238c763b0c0f0829d123641ec6108841064a09a200bcc3f189653d4617400f8012002c31883450f9a09b41b9801f001e09c400b8023006601140008bce80670d2c01180450002030c5df8bc317aa134428b86ff0099008e27687cd1b221c3402988290002044415c8bc329ea2f1200bc0090f9a0d144958929149a02c436e80008017002c00482710066001400b802318e6268c4d0803506c209b41a7885f006f05441b0915d03324f1402491d0806b09c442f800504e2305c574835b0df626844d18145188e4d7c48c891d114e20bc42788b3006e2fa49618c5308ce00d42238c9d18c61454061933109ce059c0b48039245900de0048271000a311c57484db182e0d140fc81e1061a03cc04d926d017209dc13c8c530d6e25e49f29279038a0c94786823920e1008e0198005001600241388023134e269401b836102a247449e2819922ba06b4136805d169500de0058033000a008c0d68b4b003e001461d81f9006d008e005846b002e00cc002800900aa0d8400f826d069e06b402380c309362ce40118b3e808f00241b081510332033c0d6826d069e4f14a6e800504e2013c0eb89371672011c6094055802e002c019800900aa007a02fc46d12e9015626d800500be030c02a8c0b24a623d48e491b51819015637d84db08d6001431d815d00aa307c24d808880bf16cc37d846b0a2e013c8088de8802f00cc00280092a1a002c13889ad1356005c1b0815123a24f140cc915d04da0d3c0d68b4f0093038c023c0470739005e0198005001209c4a8680490186007c2408c3f18f631dc29a81f9017616cc186809d028a139c00b80ad2105012601980050012543461f8c7b09b6002c1388c7708d6327445788a724a6007a019c00b001e09c414280330016003c024800f022211ac0d5801f10260d545e240558b6652841888074809f18ec2358c9d1162238ca50801e80970d6c0264033801e0024138803319de33cc65792270f862ba4033801e80670024019922701f100ce00780330093022c5e840338016003c0048271068a03e43e1801f04da2c8c04381ab1785002e024800f001209c41a2800b003e0dcc0ea8033000a0d845328a6300d2295a019c009068a0dcc0ea834b003e09c45408a7f149a1bec40980010a3a013c221845308be29dc53d8a79019618a4063829e80170124025800f001209c40198055000a05441b091d1124a249c9e2801f03324574136800b00bb038c9f9804727d501565408a7f149a29bc53a86fb000214741aa8749088e50dc065844300a900ce024800f001209c4019800514ca294c5318a5700d2007a019ca8114fe2934537803309b61bec31d80010a3a06a49ca8a2f0886119402ac45308be29dc53d8a79018e225a024c04b001e0122025c00f0012543491387c31502007c539806714dd0126542800514d1003e004818900aa003c1a287cd06e60da4a6d8854808b4b4c1b4400f81d20694022800900aa054c37d84db031209c4066819f0222298c52c800f26d2246c48e88e311661b2452e852d0c52012429d937314b611942d88c9d25c2030c24d82b88093298c31d881303ce110c0258a5b018e4a4a022c1a504e2007c02e818901d20114024405d833e298a02ac009068a09b400f82710f86489c02a805f00ba1c0c97e87c3244e1c340c4924f208e1b4436d806500da0344088406d819200340664065a99a3a24246405fa44e1f0c02a870d00ba015c0cf8a5280bb13b442a40578e06489c92790470dba54140008a5514b253d452b4055964603a40c4805515d2019c7a04055810e0122026c46b0099014e14595050d621cea020c2a1012222f201cc081028d00ce06c8a6f06b601ba016cf191b2500460a8820a801309b4004400f86ae1982004c01f003600240168271020200443da8c7c80130024002800e80470d54409400b94b229a45168a6314a6299418a84e0801309c4019802d00460024066836102a24744105850b0e0e0c0c0d6853514ce146c5318797137613a40058a5a806709c40118009005a2d3428d8a2d034a2ccc8e8850b06c2054429a820b0e0e0c0c03b84e90f2d00b6004802303020332011c023005a001429d402d8046002415740238012432c011800904e2006c082885f013a1ed41a891b51236247442088e3116600b404e885f0f6a28b45a6846b28762d0459c89b904d653bc6438b45019e45e45a1402d80ca2522011c0230012025c277402384e2002400d809300da217c01c810509b6494c47a884b004601b41868039014e0282011ca53004628b2007c0cd0013007c007800904e20252004c01b0012306c61e8a67001e13b41388c7508d600b463e87b51d86246c48e884111c622cc1359367193a069463385b501862f4c62b886b028a46cc21780ad2a4630b49988043012204946cc829c805b003c6f18056802713b400687390e76266c4384009805a003c004801304e20042009c27109da004c8d9842f06d6010c0a280df25324f140cc915d004e13fc06e807f0156027c1b8815a801300b4138800900231eec0804009801e09c401684ed00260514056805300220d2c1b7800f085e46cc02181450a6a09c428d800914ae30fc574803308d618ec48d891d0016238c4598c33190e19fc64e9523186a16bc061838b0e72049408f807e8013) (ReplayFast.packedGroup 6 0x2fd40d281ad177a2cdc998842f23ae28340218bf72826002c5fc89f301062a1c01494f502d5002e09f8bf10012300c3818c070df229445fb935f123a22cc3828701130a260c26c8467287632749fb886d01862fec3e689090dba2072004ca51130a260c004800b180e21a45de81ad06162cda005ca512816002c0008bf480172fc426d800714a204fc1ad8bf7236a246448d891d114e210447188b30016300423593f524a64d9c3b781ad17f62a1c2d78bf90f062cda005c35b000e294409f81ad166e0514998800b27ce14e464e93f710da14540618bfb0c3a04ac062846e801729440d68b37000e118423380f517f62fe49a583a10c6e53bc543400989b6294409f800917f611849fb88ab239200045fa800b1af2301a005ca51281604fc0008bf509b629440048bfb08c24fdc3e1886d0f923004303844f1162238c45691bf0a320d945f88bf702761d1c1a687630e3a43fa004c00714a200045fa800917f24d2c236800b10da003c3e486850d16301c5f8805f06b6030c0d688d7166e0c347438a86801f002c4368007269618dc236917900022fd426d8a51130a260c09f8c0108d64f9c45788b1034a229c4718bbd1e7e494c33f80db01ba2fcc54385af024e3a1c0619161166d002e0008bf50dfa136c0038a51027e1f0c3e7852d180e300404c876d092e030c5f88517009500260008bf514a2119c0d68b37001221b43e187cf180e30045fb83510ede2fc2004c00117ea1bf426d813f0a364f9c45788a726023cfc5f9807111fe06d4600400797e22ff452881ad166e06945de8009000e300a004ca5101aa04fc6f187fd17ee301c5fa87490c821bfc8da878912362fe44208c9b04d62a1a003ca5117fa2fc40a2813f17ee136c22a800117ea1bf41a68007180e54341b2886d004e363c9f38bf3115a479c2e180c3283e0592003c4550e9213cc5574001800e00049138009001618c401f8005033e0052005c0010012202c91380070c62016c3d980f8801300049138007019a00143a9809d0f6602cc0054007800e000c5ba800f000f0014001805900021d4c008800904e6001400393730186145c0098c73188e298c6298467088e305a009c00926e60014009846b08ca296a009c0010022001c0618753001209cc0028c9d1156472400980351831004e00880070186145c00280130042265a009c001000e030c64e88ab239200441b093c502a24574004827329ba0014264803702263b2400e4011800200149138003180d0026009800110160042003c15123ce083a000c001000621b2000c003027e001c0618001000600244c1898514a22fdc00c8c0108d6006c20e8c0717e602d400b4019800e0004001800914a2006400b401b800e00040018bf714a2030c2358c9d115647249a08bf080330d8407d88088013001c00080088023000c13a4007800e00440018019000a03ec02c4019819a499c003c011000e1d64001802500362fdc5f98c03180e00b41aa8bf08023000c00980050022294493380168023004c00280070a36000c5f98c011806136c5fb833304fa045c4878bfb002222cc96f9205296e2fe2008c7590021005e0d68b368027000c4b2400f800600360d5875a800f001c10280070b8a0332003c00d06c2054453e800712d60d843fe91cf016d00363ac801b0013000c5ba400789ca1c1c24086e501ca0064003853506c205445c38a7d06061334141806b005e00ec0c281c7025e2202003d4330199000e1388003001a00cc0038003001a1d4c0044007801a001c4a380092a1a000c00280230209001e0038009068a09b4006950d00061ea426f800f003e0dcc00982ed002e00140184017800a005c3da829d15d10036066800d0006001c3d494db005500c63778c2e801b000c00492fd0e060034751894b208e09b431282fa801b03340048003105200040048003000e1ea4913826d0e1a0d1400f84ed09be00c497e88c91d2216943a691af03723a0c00687030f4a14cc01e803909f21dc44628143037220a497e89e90572468499b85fb08ee094ca018212807b06944bd40319052015c0008a52800709c400480032a1a00c400340038006016a015c0070f5200241a2931c800709c4003800300560054018c005007d00ae0018007007a067401f40038012001c3d480030e9a0734a86802b00021ef45e7402b834a002400387a900061d340e680010f7a298a001c009000e0d140018271006200ac01880092a1a022c00480072a1a09c43de810e806309b41388041000e1ea4004803f2a1a489c3869505003e11f485787bd0062305a020c00700120d1400187a90d4e187c0209227005600fa020c009068a001c3d486a7048a187c0208e032a1a1ea40f58e030e9a1e6c29986b5197a00043de8c2880731d341a2877f0e4a459201acc732682312200ecc0926823082005c00514c9001e005801d000e00ce00487cd0ea609b413886df1d4602a44a5801900c2189430b81df0aaa158403d40078016001c004801d2a1a1d4c00280a3128e008e0048271013a0a4c05e8051035a01e200ec0070199003e4e081f0800f0024005863109da0d143e68373069609b400f8271001e5434002814505da46cc21780ad003a15cc8be84df002e001c14e802327c9001e00584ed00121f340078535028a46cc21780430c620074472819109be06e40038005068a)) (q (ReplayFast.packedGroup 3 0x300c4c289830a3626c4436400b80162fcc5f8800117ea003c603835b0dfe29440038bf909b20024601813f009a06b428b851b166e030c22e886c80172fc40008bf5001e301c1ad86ff000e2fe426c80091806294409f800b180201340d685150a2e2cdca9f80c2801700246018bf100022fd40078c0706b61bfc528800717f2119c26c800b027e1f448c980c30a2e04e43a2935d10d9003e5288009180606945de878114a206945de80df0012476460140078012300c27480070746002c2988a51130a260c0d281ad177a2cdc0a2842f2366133402184870281002e5f880091806001c52889851306132c38087070e0a) (q (ReplayFast.packedGroup 1 0x2fd437f84d9027e2fc41ad80090186145c005400997e200045fa800f180e0d6c37f8a51000e2fe423384d9027e0024005d3cd17ed00260058c010012) (ReplayFast.packedGroup 0 0xc0008005001900060078c0714a2001c5fc84670002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35043 : (runProg 6 (evenMask 217) (s35043,get4 s35043 0) p35043).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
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
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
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
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 57] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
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
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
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
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h48 h72 h78 h87 h88 h92 h93 h96 h112
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u24 := (R u88 Z1201 88)
  have u32 := (R u96 Z1625 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u48 (R u45 (R u43 Z2383 43) 45) 48)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s35043 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3380,Z7142,(R u1 Z3 1)⟩,⟨Z997,(R (R Z4380 u87 87) u93 93),Z997,Z997⟩,⟨Z1961,(R (R Z5098 u22 22) u78 78),Z1961,Z1961⟩,⟨Z2731,Z5649,Z2731,Z2731⟩⟩,⟨⟨Z175,Z3653,(R Z7525 u92 92),Z175⟩,⟨Z1278,(R Z4781 u72 72),Z1278,Z1278⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5195,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2866 u24 24),Z6088,(R Z2866 u24 24),(R Z2866 u24 24)⟩⟩,⟨⟨(R u1 Z417 1),Z3866,(R Z7745 u92 92),(R u1 Z417 1)⟩,⟨(R Z1410 u92 92),(R Z4868 u72 72),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2319 109),(R Z5328 u87 87),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u107 Z3028 107),Z6442,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u16 Z683 16),(R Z4128 u78 78),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1731,(R Z4963 u22 22),Z1731,Z1731⟩,⟨(R u113 Z2550 113),(R (R Z5460 u22 22) u93 93),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3209,Z6809,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3496,(R Z7248 u92 92),(R u65 Z29 65)⟩,⟨Z1031,Z4692,Z1031,Z1031⟩,⟨Z1994,(R (R Z5116 u78 78) u93 93),Z1994,Z1994⟩,⟨Z2776,Z5792,Z2776,Z2776⟩⟩,⟨⟨(R u65 Z225 65),Z3733,Z7552,(R u65 Z225 65)⟩,⟨Z1314,(R (R (R Z4799 u22 22) u72 72) u87 87),Z1314,Z1314⟩,⟨(R u43 Z2210 43),(R Z5221 u22 22),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u88 Z2886 88),Z6164,(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨Z485,(R Z3974 u72 72),Z7778,Z485⟩,⟨Z1467,(R Z4891 u72 72),Z1467,Z1467⟩,⟨(R u45 Z2335 45),Z5360,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3070,Z6570,Z3070,Z3070⟩⟩,⟨⟨(R u16 Z782 16),(R Z4174 u78 78),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u43 Z1804 43),Z4996,(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u113 Z2604 113),(R Z5519 u87 87),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3260,Z6863,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3540,Z7414,(R u65 Z62 65)⟩,⟨(R u88 Z1132 88),(R Z4744 u72 72),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z2048,(R (R Z5139 u78 78) u93 93),Z2048,Z2048⟩,⟨Z2807,Z5871,Z2807,Z2807⟩⟩,⟨⟨Z283,Z3794,Z7604,Z283⟩,⟨Z1339,(R (R Z4818 u72 72) u87 87),Z1339,Z1339⟩,⟨(R u107 Z2235 107),Z5246,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2959,Z6336,Z2959,Z2959⟩⟩,⟨⟨(R u43 Z532 43),(R (R Z4006 u72 72) u93 93),Z7803,(R u43 Z532 43)⟩,⟨(R u96 Z1556 96),(R Z4912 u78 78),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u49 Z2496 49),Z5405,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3104 u92 92),Z6616,(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩,⟨⟨(R Z904 u22 22),Z4220,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1859,(R Z5060 u78 78),Z1859,Z1859⟩,⟨Z2653,(R Z5573 u87 87),Z2653,Z2653⟩,⟨Z3292,Z6950,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3593,Z7459,(R u65 Z118 65)⟩,⟨Z1165,(R (R Z4762 u72 72) u78 78),Z1165,Z1165⟩,⟨(R u48 Z2064 48),(R Z5172 u78 78),(R u48 Z2064 48),(R u48 Z2064 48)⟩,⟨(R Z2839 u87 87),Z6016,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R Z348 u72 72),Z3828,Z7723,(R Z348 u72 72)⟩,⟨Z1365,(R (R Z4838 u72 72) u93 93),Z1365,Z1365⟩,⟨(R u43 Z2252 43),Z5279,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z2986,Z6406,Z2986,Z2986⟩⟩,⟨⟨Z593,Z4054,Z593,Z593⟩,⟨(R u96 Z1604 96),Z4933,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u113 Z2518 113),(R (R Z5430 u22 22) u87 87),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3176,Z6708,Z3176,Z3176⟩⟩,⟨⟨Z941,Z4292,Z941,Z941⟩,⟨Z1888,(R Z5079 u78 78),Z1888,Z1888⟩,⟨Z2677,Z5617,Z2677,Z2677⟩,⟨Z3324,Z7035,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3417,Z7162,(R u1 Z12 1)⟩,⟨Z1004,(R Z4420 u87 87),Z1004,Z1004⟩,⟨Z1972,(R (R Z5102 u78 78) u87 87),Z1972,Z1972⟩,⟨Z2755,(R Z5661 u93 93),Z2755,Z2755⟩⟩,⟨⟨Z187,Z3680,Z7532,Z187⟩,⟨(R Z1301 u93 93),(R (R Z4785 u72 72) u87 87),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨Z2155,Z5204,Z2155,Z2155⟩,⟨(R u88 Z2870 88),Z6112,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u65 Z437 65),Z3875,(R Z7755 u92 92),(R u65 Z437 65)⟩,⟨Z1417,(R Z4873 u72 72),Z1417,Z1417⟩,⟨(R u109 Z2323 109),(R Z5337 u87 87),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u107 Z3037 107),Z6516,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z724,(R (R Z4136 u78 78) u87 87),Z724,Z724⟩,⟨Z1756,(R Z4967 u87 87),Z1756,Z1756⟩,⟨(R u113 Z2554 113),(R Z5484 u22 22),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R Z3232 u47 47),(R Z6839 u92 92),(R Z3232 u47 47),(R Z3232 u47 47)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3503,Z7258,(R u65 Z34 65)⟩,⟨Z1057,Z4728,Z1057,Z1057⟩,⟨Z2006,(R Z5123 u78 78),Z2006,Z2006⟩,⟨Z2780,Z5821,Z2780,Z2780⟩⟩,⟨⟨(R u65 Z232 65),Z3756,(R Z7578 u92 92),(R u65 Z232 65)⟩,⟨Z1318,(R (R Z4804 u22 22) u72 72),Z1318,Z1318⟩,⟨(R u43 Z2216 43),(R Z5226 u87 87),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u49 Z2902 49),Z6220,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z499,(R Z3982 u72 72),Z7784,Z499⟩,⟨Z1489,(R Z4899 u72 72),Z1489,Z1489⟩,⟨(R u109 Z2360 109),(R Z5369 u93 93),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3077,Z6580,Z3077,Z3077⟩⟩,⟨⟨(R u48 (R u16 Z790 16) 48),(R Z4184 u78 78),(R u48 (R u16 Z790 16) 48),(R u48 (R u16 Z790 16) 48)⟩,⟨(R u107 Z1827 107),(R Z5010 u93 93),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2616 113),(R Z5530 u87 87),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3264,Z6871,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3569,Z7441,(R u65 Z66 65)⟩,⟨(R u88 Z1136 88),(R Z4749 u72 72),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z2052,(R (R Z5145 u78 78) u93 93),Z2052,Z2052⟩,⟨Z2815,Z5972,Z2815,Z2815⟩⟩,⟨⟨(R Z296 u72 72),Z3800,(R Z7691 u92 92),(R Z296 u72 72)⟩,⟨Z1343,(R (R Z4823 u72 72) u87 87),Z1343,Z1343⟩,⟨(R u107 Z2239 107),Z5254,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2968,Z6352,Z2968,Z2968⟩⟩,⟨⟨(R u107 Z548 107),(R Z4024 u72 72),Z7829,(R u107 Z548 107)⟩,⟨(R (R Z1570 u78 78) u93 93),(R Z4917 u78 78),(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨(R u113 Z2506 113),Z5414,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u45 Z3121 45),Z6628,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R Z908 u22 22),Z4240,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1870,(R Z5065 u78 78),Z1870,Z1870⟩,⟨Z2663,(R Z5582 u87 87),Z2663,Z2663⟩,⟨(R u96 Z3299 96),(R Z6992 u92 92),(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3599,Z7474,(R u65 Z128 65)⟩,⟨(R Z1170 u24 24),(R (R Z4767 u72 72) u78 78),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2068,(R Z5177 u78 78),Z2068,Z2068⟩,⟨Z2843,Z6036,Z2843,Z2843⟩⟩,⟨⟨(R Z352 u87 87),Z3842,Z7731,(R Z352 u87 87)⟩,⟨Z1381,(R Z4845 u72 72),Z1381,Z1381⟩,⟨(R u107 Z2276 107),Z5297,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2990,Z6416,Z2990,Z2990⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R Z4066 u87 87),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R (R Z1624 u87 87) u93 93),(R Z4938 u87 87),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨Z2522,(R Z5435 u22 22),Z2522,Z2522⟩,⟨Z3189,Z6730,Z3189,Z3189⟩⟩,⟨⟨Z960,(R Z4340 u22 22),Z960,Z960⟩,⟨Z1913,(R Z5084 u78 78),Z1913,Z1913⟩,⟨(R u49 Z2682 49),Z5623,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3341,Z7092,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3456,Z7196,(R u65 Z21 65)⟩,⟨(R u88 Z1016 88),(R Z4470 u93 93),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1983,(R (R Z5107 u78 78) u87 87),Z1983,Z1983⟩,⟨(R Z2759 u22 22),Z5706,(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R Z193 u72 72),Z3707,Z7536,(R Z193 u72 72)⟩,⟨(R Z1306 u93 93),(R Z4790 u72 72),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2177,(R Z5209 u22 22),Z2177,Z2177⟩,⟨(R u88 Z2875 88),(R Z6132 u92 92),(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨Z455,Z3879,(R Z7765 u92 92),Z455⟩,⟨Z1428,(R Z4877 u72 72),Z1428,Z1428⟩,⟨(R u109 Z2327 109),(R Z5341 u93 93),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u107 Z3045 107),(R Z6536 u92 92),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z767,(R Z4143 u78 78),Z767,Z767⟩,⟨Z1774,Z4979,Z1774,Z1774⟩,⟨(R u113 Z2558 113),(R Z5506 u22 22),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨(R Z3237 u47 47),Z6849,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3512,Z7264,(R u1 Z38 1)⟩,⟨(R (R Z1090 u87 87) u93 93),(R Z4735 u72 72),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨(R Z2021 u47 47),(R (R Z5127 u78 78) u93 93),(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨Z2784,Z5847,Z2784,Z2784⟩⟩,⟨⟨Z244,Z3761,Z7587,Z244⟩,⟨Z1322,(R (R Z4809 u22 22) u72 72),Z1322,Z1322⟩,⟨(R u107 Z2226 107),(R Z5232 u87 87),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u113 Z2934 113),Z6308,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z3990 u22 22) u72 72),Z7789,(R Z506 u78 78)⟩,⟨Z1525,(R Z4903 u72 72),Z1525,Z1525⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5387,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3083,Z6590,Z3083,Z3083⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4194 u22 22),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1840,Z5045,Z1840,Z1840⟩,⟨Z2645,(R (R Z5540 u87 87) u93 93),Z2645,Z2645⟩,⟨Z3269,Z6883,Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3579,(R Z7447 u92 92),(R u65 Z70 65)⟩,⟨Z1140,(R (R (R Z4753 u22 22) u72 72) u78 78),Z1140,Z1140⟩,⟨Z2056,(R Z5159 u78 78),Z2056,Z2056⟩,⟨Z2821,(R Z5992 u92 92),Z2821,Z2821⟩⟩,⟨⟨Z308,Z3814,(R Z7696 u92 92),Z308⟩,⟨Z1353,(R (R Z4827 u72 72) u93 93),Z1353,Z1353⟩,⟨(R u48 (R u43 Z2243 43) 48),(R Z5260 u93 93),(R u48 (R u43 Z2243 43) 48),(R u48 (R u43 Z2243 43) 48)⟩,⟨Z2973,Z6372,Z2973,Z2973⟩⟩,⟨⟨(R u107 Z557 107),(R Z4036 u72 72),Z7841,(R u107 Z557 107)⟩,⟨Z1585,Z4921,Z1585,Z1585⟩,⟨(R u113 Z2510 113),(R (R Z5418 u22 22) u87 87),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u109 Z3139 109),Z6664,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z927,(R Z4258 u87 87),Z927,Z927⟩,⟨Z1879,(R Z5070 u78 78),Z1879,Z1879⟩,⟨Z2669,(R Z5586 u87 87),Z2669,Z2669⟩,⟨(R u96 Z3308 96),Z7004,(R u96 Z3308 96),(R u96 Z3308 96)⟩⟩⟩,⟨⟨⟨Z159,Z3613,(R Z7491 u92 92),Z159⟩,⟨(R u96 (R u88 Z1242 88) 96),(R Z4771 u72 72),(R u96 (R u88 Z1242 88) 96),(R u96 (R u88 Z1242 88) 96)⟩,⟨Z2081,(R Z5182 u78 78),Z2081,Z2081⟩,⟨Z2851,Z6052,Z2851,Z2851⟩⟩,⟨⟨(R u16 Z358 16),Z3848,(R Z7735 u92 92),(R u16 Z358 16)⟩,⟨Z1386,(R (R Z4850 u72 72) u93 93),Z1386,Z1386⟩,⟨(R u45 Z2300 45),Z5308,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2995,Z6426,Z2995,Z2995⟩⟩,⟨⟨Z618,Z4106,Z618,Z618⟩,⟨(R u96 (R u88 Z1666 88) 96),Z4945,(R u96 (R u88 Z1666 88) 96),(R u96 (R u88 Z1666 88) 96)⟩,⟨(R u49 Z2526 49),(R Z5442 u22 22),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3201,Z6758,Z3201,Z3201⟩⟩,⟨⟨(R Z984 u87 87),(R Z4360 u22 22),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u109 Z1930 109),(R (R (R Z5088 u22 22) u78 78) u87 87),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2712 113),Z5629,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3355,Z7125,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3489,Z7239,(R u65 Z25 65)⟩,⟨(R u88 Z1022 88),(R Z4546 u93 93),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1990,(R (R Z5112 u78 78) u87 87),Z1990,Z1990⟩,⟨Z2770,(R Z5749 u93 93),Z2770,Z2770⟩⟩,⟨⟨(R u1 Z200 1),Z3713,Z7542,(R u1 Z200 1)⟩,⟨Z1310,(R Z4795 u72 72),Z1310,Z1310⟩,⟨Z2203,(R Z5215 u22 22),Z2203,Z2203⟩,⟨(R u88 Z2881 88),Z6148,(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨Z478,Z3883,Z7774,Z478⟩,⟨(R Z1435 u32 32),(R Z4883 u72 72),(R Z1435 u32 32),(R Z1435 u32 32)⟩,⟨(R u48 (R u45 Z2331 45) 48),Z5351,(R u48 (R u45 Z2331 45) 48),(R u48 (R u45 Z2331 45) 48)⟩,⟨Z3063,(R Z6556 u92 92),Z3063,Z3063⟩⟩,⟨⟨(R Z775 u80 80),(R Z4156 u78 78),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1780,Z4988,Z1780,Z1780⟩,⟨(R u49 Z2590 49),(R Z5512 u87 87),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3246,Z6853,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3522,(R Z7401 u92 92),(R u1 Z42 1)⟩,⟨(R u88 Z1122 88),(R Z4739 u72 72),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z2043,(R Z5134 u78 78),Z2043,Z2043⟩,⟨Z2795,Z5857,Z2795,Z2795⟩⟩,⟨⟨Z269,Z3767,Z7600,Z269⟩,⟨Z1326,(R (R Z4813 u72 72) u87 87),Z1326,Z1326⟩,⟨(R u107 Z2230 107),Z5238,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2947,Z6320,Z2947,Z2947⟩⟩,⟨⟨(R Z511 u78 78),(R Z3998 u72 72),Z7793,(R Z511 u78 78)⟩,⟨(R (R Z1540 u22 22) u32 32),(R (R Z4907 u78 78) u87 87),(R (R Z1540 u22 22) u32 32),(R (R Z1540 u22 22) u32 32)⟩,⟨(R u48 (R Z2456 u47 47) 48),Z5395,(R u48 (R Z2456 u47 47) 48),(R u48 (R Z2456 u47 47) 48)⟩,⟨(R Z3100 u92 92),Z6598,(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4206,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1851,Z5056,Z1851,Z1851⟩,⟨Z2649,(R Z5565 u87 87),Z2649,Z2649⟩,⟨(R u48 Z3276 48),Z6937,(R u48 Z3276 48),(R u48 Z3276 48)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3585,Z7455,(R u1 Z91 1)⟩,⟨Z1161,(R (R (R Z4757 u72 72) u78 78) u93 93),Z1161,Z1161⟩,⟨(R u48 Z2060 48),(R Z5165 u78 78),(R u48 Z2060 48),(R u48 Z2060 48)⟩,⟨(R Z2835 u87 87),Z6005,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z323,Z3821,Z7703,Z323⟩,⟨(R Z1359 u92 92),(R Z4834 u72 72),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u48 (R u43 Z2247 43) 48),(R Z5265 u93 93),(R u48 (R u43 Z2247 43) 48),(R u48 (R u43 Z2247 43) 48)⟩,⟨Z2979,Z6388,Z2979,Z2979⟩⟩,⟨⟨(R u16 Z576 16),(R Z4044 u72 72),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1589,Z4925,Z1589,Z1589⟩,⟨(R u113 Z2514 113),(R (R Z5424 u22 22) u87 87),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3158,Z6680,Z3158,Z3158⟩⟩,⟨⟨Z932,Z4268,Z932,Z932⟩,⟨Z1884,(R (R Z5074 u78 78) u87 87),Z1884,Z1884⟩,⟨Z2673,Z5596,Z2673,Z2673⟩,⟨Z3319,Z7021,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z164,Z3635,Z7513,Z164⟩,⟨Z1255,(R Z4776 u72 72),Z1255,Z1255⟩,⟨(R (R Z2100 u72 72) u112 112),(R Z5190 u78 78),(R (R Z2100 u72 72) u112 112),(R (R Z2100 u72 72) u112 112)⟩,⟨Z2861,Z6070,Z2861,Z2861⟩⟩,⟨⟨Z366,Z3860,(R Z7739 u92 92),Z366⟩,⟨Z1403,(R (R Z4855 u72 72) u93 93),Z1403,Z1403⟩,⟨(R u109 Z2314 109),Z5312,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2999,Z6434,Z2999,Z2999⟩⟩,⟨⟨(R u109 Z657 109),Z4120,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z4954 u22 22),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2530 49),(R Z5448 u22 22),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3205,Z6797,Z3205,Z3205⟩⟩,⟨⟨Z989,(R Z4372 u87 87),Z989,Z989⟩,⟨Z1955,(R (R Z5093 u22 22) u78 78),Z1955,Z1955⟩,⟨(R u113 Z2719 113),Z5639,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3373,Z7137,Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3388,Z7144,(R u1 Z4 1)⟩,⟨Z998,(R Z4406 u87 87),Z998,Z998⟩,⟨Z1962,(R (R Z5099 u22 22) u78 78),Z1962,Z1962⟩,⟨Z2734,Z5651,Z2734,Z2734⟩⟩,⟨⟨Z176,Z3654,(R Z7526 u92 92),Z176⟩,⟨Z1283,(R Z4782 u72 72),Z1283,Z1283⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5196,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2867,Z6092,Z2867,Z2867⟩⟩,⟨⟨(R u1 Z420 1),Z3868,(R Z7746 u92 92),(R u1 Z420 1)⟩,⟨(R Z1411 u92 92),(R Z4869 u72 72),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2320 109),(R (R Z5329 u87 87) u93 93),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u107 Z3031 107),Z6446,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u16 Z685 16),(R (R Z4130 u22 22) u78 78),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1742,(R Z4964 u22 22),Z1742,Z1742⟩,⟨(R u113 Z2551 113),(R (R Z5461 u22 22) u93 93),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3210,Z6811,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3498,(R Z7251 u92 92),(R u65 Z30 65)⟩,⟨(R u88 Z1034 88),Z4716,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1995,(R Z5118 u78 78),Z1995,Z1995⟩,⟨Z2777,Z5794,Z2777,Z2777⟩⟩,⟨⟨(R u65 Z226 65),Z3735,Z7558,(R u65 Z226 65)⟩,⟨Z1315,(R (R Z4800 u22 22) u72 72),Z1315,Z1315⟩,⟨(R u43 Z2212 43),(R Z5222 u87 87),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2887,Z6168,Z2887,Z2887⟩⟩,⟨⟨Z488,(R Z3976 u72 72),Z7781,Z488⟩,⟨Z1468,(R Z4892 u72 72),Z1468,Z1468⟩,⟨(R u45 Z2336 45),Z5362,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3073,Z6572,Z3073,Z3073⟩⟩,⟨⟨(R u48 (R u16 Z784 16) 48),(R Z4176 u78 78),(R u48 (R u16 Z784 16) 48),(R u48 (R u16 Z784 16) 48)⟩,⟨(R u107 Z1815 107),Z5000,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2605 113),(R (R Z5521 u87 87) u93 93),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3261,Z6866,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3553,(R Z7434 u92 92),(R u65 Z63 65)⟩,⟨(R u88 Z1133 88),(R Z4745 u72 72),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z2049,(R (R Z5140 u78 78) u93 93),Z2049,Z2049⟩,⟨Z2808,Z5872,Z2808,Z2808⟩⟩,⟨⟨Z292,Z3795,(R Z7688 u92 92),Z292⟩,⟨Z1340,(R (R Z4819 u72 72) u87 87),Z1340,Z1340⟩,⟨(R u107 Z2236 107),(R Z5247 u93 93),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2962,Z6340,Z2962,Z2962⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4008 u72 72) u93 93),Z7810,(R u107 Z542 107)⟩,⟨(R u96 Z1558 96),(R Z4913 u78 78),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u49 Z2499 49),Z5407,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3105,Z6620,Z3105,Z3105⟩⟩,⟨⟨(R Z905 u22 22),Z4224,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1862,(R Z5061 u78 78),Z1862,Z1862⟩,⟨Z2654,(R Z5574 u87 87),Z2654,Z2654⟩,⟨(R u96 Z3294 96),Z6958,(R u96 Z3294 96),(R u96 Z3294 96)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3595,Z7460,(R u65 Z125 65)⟩,⟨Z1166,(R (R Z4764 u72 72) u78 78),Z1166,Z1166⟩,⟨Z2065,(R Z5174 u78 78),Z2065,Z2065⟩,⟨Z2840,Z6020,Z2840,Z2840⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3829,Z7725,(R (R Z349 u72 72) u87 87)⟩,⟨Z1368,(R Z4840 u72 72),Z1368,Z1368⟩,⟨(R u107 Z2270 107),Z5288,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2987,(R Z6410 u92 92),Z2987,Z2987⟩⟩,⟨⟨Z606,Z4056,Z606,Z606⟩,⟨(R u96 Z1605 96),Z4934,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u113 Z2519 113),(R Z5431 u22 22),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3179,Z6712,Z3179,Z3179⟩⟩,⟨⟨Z957,(R Z4318 u22 22),Z957,Z957⟩,⟨Z1889,(R Z5080 u78 78),Z1889,Z1889⟩,⟨Z2679,Z5619,Z2679,Z2679⟩,⟨Z3326,Z7073,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3418,Z7191,(R u1 Z18 1)⟩,⟨Z1005,(R Z4426 u93 93),Z1005,Z1005⟩,⟨Z1980,(R (R Z5103 u78 78) u87 87),Z1980,Z1980⟩,⟨(R Z2756 u22 22),Z5685,(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R Z188 u72 72),Z3682,Z7533,(R Z188 u72 72)⟩,⟨(R Z1302 u93 93),(R Z4786 u72 72),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨Z2169,Z5206,Z2169,Z2169⟩,⟨Z2871,Z6116,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z440 65),Z3876,(R Z7758 u92 92),(R u65 Z440 65)⟩,⟨Z1421,(R Z4874 u72 72),Z1421,Z1421⟩,⟨(R u109 Z2324 109),(R Z5338 u87 87),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u107 Z3041 107),Z6520,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u16 Z732 16),(R Z4138 u78 78),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1768,(R Z4975 u87 87),Z1768,Z1768⟩,⟨(R u113 Z2555 113),(R Z5485 u22 22),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R Z3234 u47 47),(R Z6842 u92 92),(R Z3234 u47 47),(R Z3234 u47 47)⟩⟩⟩,⟨⟨⟨Z35,Z3505,Z7260,Z35⟩,⟨(R Z1065 u22 22),Z4732,(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨(R Z2017 u47 47),(R Z5124 u78 78),(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨Z2781,Z5832,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z233 65),Z3758,Z7579,(R u65 Z233 65)⟩,⟨Z1319,(R (R Z4805 u22 22) u72 72),Z1319,Z1319⟩,⟨(R u43 Z2222 43),(R Z5227 u87 87),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u113 Z2921 113),Z6296,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z500,(R Z3984 u72 72),Z7786,Z500⟩,⟨Z1490,(R Z4900 u72 72),Z1490,Z1490⟩,⟨(R u109 Z2361 109),(R Z5372 u93 93),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3078,Z6582,Z3078,Z3078⟩⟩,⟨⟨(R u48 (R u16 Z792 16) 48),(R Z4186 u78 78),(R u48 (R u16 Z792 16) 48),(R u48 (R u16 Z792 16) 48)⟩,⟨(R u107 Z1828 107),Z5032,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2617 113),(R (R Z5535 u87 87) u93 93),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3265,Z6872,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3572,Z7442,(R u65 Z67 65)⟩,⟨(R u88 Z1137 88),(R Z4750 u72 72),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z2053,(R (R Z5147 u78 78) u93 93),Z2053,Z2053⟩,⟨Z2816,Z5978,Z2816,Z2816⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3810,(R Z7692 u92 92),(R (R Z297 u72 72) u78 78)⟩,⟨Z1350,(R (R Z4824 u72 72) u87 87),Z1350,Z1350⟩,⟨(R u107 Z2240 107),Z5256,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2970,(R Z6364 u92 92),Z2970,Z2970⟩⟩,⟨⟨(R u107 Z551 107),(R Z4026 u72 72),Z7831,(R u107 Z551 107)⟩,⟨Z1572,(R Z4918 u78 78),Z1572,Z1572⟩,⟨(R u113 Z2507 113),Z5415,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u45 Z3125 45),Z6640,(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨Z920,Z4244,Z920,Z920⟩,⟨Z1873,(R Z5066 u78 78),Z1873,Z1873⟩,⟨Z2664,(R Z5583 u87 87),Z2664,Z2664⟩,⟨Z3301,(R Z7000 u92 92),Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3601,Z7480,(R u65 Z130 65)⟩,⟨(R Z1173 u24 24),(R Z4768 u72 72),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u48 Z2069 48),(R Z5179 u78 78),(R u48 Z2069 48),(R u48 Z2069 48)⟩,⟨Z2845,Z6044,Z2845,Z2845⟩⟩,⟨⟨Z354,Z3843,Z7732,Z354⟩,⟨Z1382,(R Z4846 u72 72),Z1382,Z1382⟩,⟨(R u107 Z2277 107),Z5299,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z2991,Z6418,Z2991,Z2991⟩⟩,⟨⟨(R Z615 u92 92),Z4070,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u96 (R u88 Z1653 88) 96),Z4939,(R u96 (R u88 Z1653 88) 96),(R u96 (R u88 Z1653 88) 96)⟩,⟨(R u49 Z2523 49),(R Z5436 u22 22),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3191,Z6739,Z3191,Z3191⟩⟩,⟨⟨Z970,(R Z4354 u22 22),Z970,Z970⟩,⟨(R u109 Z1918 109),(R Z5085 u78 78),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2688 49),Z5624,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3351,Z7094,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3464,Z7200,(R u65 Z22 65)⟩,⟨Z1018,Z4502,Z1018,Z1018⟩,⟨Z1984,(R (R Z5108 u78 78) u87 87),Z1984,Z1984⟩,⟨Z2762,Z5707,Z2762,Z2762⟩⟩,⟨⟨Z194,Z3708,Z7537,Z194⟩,⟨Z1307,(R Z4791 u72 72),Z1307,Z1307⟩,⟨Z2178,(R Z5210 u22 22),Z2178,Z2178⟩,⟨(R u88 Z2876 88),Z6134,(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨Z459,Z3880,(R Z7768 u92 92),Z459⟩,⟨Z1429,(R Z4879 u72 72),Z1429,Z1429⟩,⟨(R u109 Z2328 109),Z5348,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3047,(R Z6540 u92 92),Z3047,Z3047⟩⟩,⟨⟨(R Z772 u80 80),(R Z4144 u78 78),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1775,(R Z4980 u93 93),Z1775,Z1775⟩,⟨(R u49 Z2576 49),(R Z5507 u22 22),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3238,Z6850,Z3238,Z3238⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3517,Z7271,(R u1 Z39 1)⟩,⟨(R Z1091 u87 87),(R (R Z4736 u22 22) u72 72),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2032,(R Z5129 u78 78),Z2032,Z2032⟩,⟨Z2785,Z5848,Z2785,Z2785⟩⟩,⟨⟨Z247,Z3762,(R Z7588 u92 92),Z247⟩,⟨Z1323,(R (R Z4810 u22 22) u72 72),Z1323,Z1323⟩,⟨(R u107 Z2227 107),(R Z5233 u87 87),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u113 Z2937 113),(R Z6312 u92 92),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z3992 u22 22) u72 72),Z7790,(R Z507 u78 78)⟩,⟨Z1526,(R Z4904 u78 78),Z1526,Z1526⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5388,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3089,Z6592,Z3089,Z3089⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4196 u22 22),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1847,Z5052,Z1847,Z1847⟩,⟨Z2646,(R Z5562 u87 87),Z2646,Z2646⟩,⟨(R u48 Z3270 48),Z6892,(R u48 Z3270 48),(R u48 Z3270 48)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3581,(R Z7450 u92 92),(R u65 Z71 65)⟩,⟨Z1146,(R (R (R Z4754 u72 72) u78 78) u87 87),Z1146,Z1146⟩,⟨(R u48 Z2057 48),(R Z5161 u78 78),(R u48 Z2057 48),(R u48 Z2057 48)⟩,⟨Z2827,Z5994,Z2827,Z2827⟩⟩,⟨⟨Z309,Z3816,Z7697,Z309⟩,⟨(R Z1354 u92 92),(R Z4829 u72 72),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u43 Z2244 43),(R Z5261 u93 93),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2975,Z6376,Z2975,Z2975⟩⟩,⟨⟨(R u107 Z558 107),(R Z4038 u72 72),Z7852,(R u107 Z558 107)⟩,⟨Z1586,(R Z4922 u22 22),Z1586,Z1586⟩,⟨(R u113 Z2511 113),(R (R Z5419 u22 22) u87 87),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u109 Z3143 109),Z6670,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z929,Z4262,Z929,Z929⟩,⟨Z1880,(R Z5071 u78 78),Z1880,Z1880⟩,⟨Z2670,(R Z5587 u93 93),Z2670,Z2670⟩,⟨(R Z3311 u112 112),Z7005,(R Z3311 u112 112),(R Z3311 u112 112)⟩⟩⟩,⟨⟨⟨Z160,Z3620,Z7492,Z160⟩,⟨(R u96 (R u88 Z1245 88) 96),(R Z4772 u72 72),(R u96 (R u88 Z1245 88) 96),(R u96 (R u88 Z1245 88) 96)⟩,⟨Z2087,(R Z5187 u78 78),Z2087,Z2087⟩,⟨Z2852,(R Z6064 u92 92),Z2852,Z2852⟩⟩,⟨⟨Z360,Z3854,(R Z7736 u92 92),Z360⟩,⟨Z1397,(R (R Z4851 u72 72) u93 93),Z1397,Z1397⟩,⟨(R u45 Z2309 45),Z5309,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z2996,Z6428,Z2996,Z2996⟩⟩,⟨⟨(R u45 Z628 45),Z4110,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u96 (R (R Z1674 u80 80) u92 92) 96),Z4946,(R u96 (R (R Z1674 u80 80) u92 92) 96),(R u96 (R (R Z1674 u80 80) u92 92) 96)⟩,⟨(R u49 Z2527 49),(R Z5445 u22 22),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3202,Z6784,Z3202,Z3202⟩⟩,⟨⟨(R Z985 u87 87),(R Z4362 u22 22),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1943,(R (R Z5089 u22 22) u78 78),Z1943,Z1943⟩,⟨(R u113 Z2713 113),Z5630,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3357,(R Z7128 u92 92),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3491,Z7240,(R u65 Z26 65)⟩,⟨Z1025,Z4589,Z1025,Z1025⟩,⟨Z1991,(R (R Z5113 u78 78) u87 87),Z1991,Z1991⟩,⟨Z2771,(R Z5750 u93 93),Z2771,Z2771⟩⟩,⟨⟨(R u1 Z206 1),Z3716,Z7543,(R u1 Z206 1)⟩,⟨Z1311,(R Z4796 u72 72),Z1311,Z1311⟩,⟨Z2204,(R Z5218 u22 22),Z2204,Z2204⟩,⟨(R u88 Z2882 88),Z6152,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨Z480,Z3884,Z7775,Z480⟩,⟨(R Z1436 u32 32),(R Z4885 u72 72),(R Z1436 u32 32),(R Z1436 u32 32)⟩,⟨(R u48 (R u45 Z2332 45) 48),(R Z5352 u93 93),(R u48 (R u45 Z2332 45) 48),(R u48 (R u45 Z2332 45) 48)⟩,⟨Z3065,(R Z6560 u92 92),Z3065,Z3065⟩⟩,⟨⟨Z776,(R Z4164 u78 78),Z776,Z776⟩,⟨Z1781,Z4989,Z1781,Z1781⟩,⟨(R u49 Z2591 49),(R Z5513 u87 87),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3248,Z6855,Z3248,Z3248⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3524,Z7402,(R u1 Z43 1)⟩,⟨(R u88 Z1124 88),(R (R Z4740 u72 72) u93 93),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z2044,(R Z5135 u78 78),Z2044,Z2044⟩,⟨Z2796,Z5858,Z2796,Z2796⟩⟩,⟨⟨(R Z270 u22 22),Z3769,Z7601,(R Z270 u22 22)⟩,⟨Z1327,(R (R Z4814 u72 72) u87 87),Z1327,Z1327⟩,⟨(R u107 Z2232 107),Z5243,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2952,Z6324,Z2952,Z2952⟩⟩,⟨⟨Z512,(R Z4000 u72 72),Z7794,Z512⟩,⟨(R (R Z1541 u22 22) u32 32),(R Z4908 u78 78),(R (R Z1541 u22 22) u32 32),(R (R Z1541 u22 22) u32 32)⟩,⟨(R u49 Z2490 49),Z5396,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3101 u92 92),Z6600,(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4208,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1853,(R Z5057 u78 78),Z1853,Z1853⟩,⟨Z2650,(R Z5568 u87 87),Z2650,Z2650⟩,⟨(R u48 Z3278 48),Z6941,(R u48 Z3278 48),(R u48 Z3278 48)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3586,Z7456,(R u1 Z100 1)⟩,⟨Z1162,(R (R Z4759 u72 72) u78 78),Z1162,Z1162⟩,⟨Z2061,(R Z5166 u78 78),Z2061,Z2061⟩,⟨(R Z2836 u87 87),Z6006,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z341,Z3823,Z7704,Z341⟩,⟨Z1360,(R Z4835 u72 72),Z1360,Z1360⟩,⟨(R u48 (R u43 Z2248 43) 48),(R Z5266 u93 93),(R u48 (R u43 Z2248 43) 48),(R u48 (R u43 Z2248 43) 48)⟩,⟨Z2983,Z6392,Z2983,Z2983⟩⟩,⟨⟨(R u16 Z577 16),(R Z4046 u72 72),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1590,(R Z4926 u93 93),Z1590,Z1590⟩,⟨(R u113 Z2515 113),(R (R Z5425 u22 22) u87 87),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3169,Z6692,Z3169,Z3169⟩⟩,⟨⟨Z933,(R Z4270 u93 93),Z933,Z933⟩,⟨Z1885,(R Z5075 u78 78),Z1885,Z1885⟩,⟨Z2674,(R Z5599 u93 93),Z2674,Z2674⟩,⟨Z3320,Z7026,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z165,Z3637,Z7521,Z165⟩,⟨Z1266,(R Z4777 u72 72),Z1266,Z1266⟩,⟨(R (R Z2101 u72 72) u112 112),(R Z5191 u78 78),(R (R Z2101 u72 72) u112 112),(R (R Z2101 u72 72) u112 112)⟩,⟨(R Z2862 u24 24),Z6072,(R Z2862 u24 24),(R Z2862 u24 24)⟩⟩,⟨⟨(R u16 Z368 16),Z3861,(R Z7740 u92 92),(R u16 Z368 16)⟩,⟨(R Z1407 u92 92),(R (R Z4856 u72 72) u93 93),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2315 109),(R (R Z5313 u22 22) u87 87),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u43 Z3005 43),Z6436,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4122 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z4955 u22 22) u93 93),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2531 49),(R Z5451 u22 22),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3206,Z6800,Z3206,Z3206⟩⟩,⟨⟨Z991,(R Z4374 u87 87),Z991,Z991⟩,⟨Z1956,(R (R Z5094 u22 22) u78 78),Z1956,Z1956⟩,⟨(R u113 Z2720 113),Z5642,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3375,Z7139,Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3412,Z7160,(R u1 Z8 1)⟩,⟨Z999,(R Z4416 u87 87),Z999,Z999⟩,⟨Z1965,(R (R Z5100 u22 22) u78 78),Z1965,Z1965⟩,⟨Z2736,Z5652,Z2736,Z2736⟩⟩,⟨⟨Z181,Z3665,(R Z7530 u92 92),Z181⟩,⟨Z1284,(R Z4783 u72 72),Z1284,Z1284⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5197 u93 93),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2868,Z6096,Z2868,Z2868⟩⟩,⟨⟨(R u1 Z423 1),Z3873,(R Z7747 u92 92),(R u1 Z423 1)⟩,⟨Z1415,(R Z4870 u72 72),Z1415,Z1415⟩,⟨(R u109 Z2321 109),(R Z5333 u87 87),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u107 Z3033 107),Z6448,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z688,(R (R Z4132 u22 22) u78 78),Z688,Z688⟩,⟨Z1754,(R Z4965 u22 22),Z1754,Z1754⟩,⟨(R u113 Z2552 113),(R (R Z5463 u22 22) u93 93),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3211,Z6812,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3500,(R Z7255 u92 92),(R u65 Z31 65)⟩,⟨(R Z1039 u92 92),Z4720,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1996,(R Z5119 u78 78),Z1996,Z1996⟩,⟨Z2778,Z5798,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z227 65),Z3737,Z7560,(R u65 Z227 65)⟩,⟨Z1316,(R (R Z4801 u22 22) u72 72),Z1316,Z1316⟩,⟨(R u43 Z2213 43),(R Z5223 u87 87),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2893,Z6182,Z2893,Z2893⟩⟩,⟨⟨Z489,(R (R Z3978 u72 72) u78 78),Z7782,Z489⟩,⟨Z1471,(R Z4893 u72 72),Z1471,Z1471⟩,⟨(R u45 Z2337 45),(R Z5364 u93 93),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3074,Z6574,Z3074,Z3074⟩⟩,⟨⟨(R u48 (R u16 Z786 16) 48),(R Z4178 u78 78),(R u48 (R u16 Z786 16) 48),(R u48 (R u16 Z786 16) 48)⟩,⟨(R u107 Z1818 107),(R Z5008 u93 93),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2613 113),(R Z5526 u87 87),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3262,Z6869,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3555,Z7435,(R u65 Z64 65)⟩,⟨(R u88 Z1134 88),(R Z4747 u72 72),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2050,(R (R Z5142 u78 78) u93 93),Z2050,Z2050⟩,⟨Z2810,Z5956,Z2810,Z2810⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3797,(R Z7689 u92 92),(R (R Z294 u72 72) u78 78)⟩,⟨Z1341,(R (R Z4820 u72 72) u87 87),Z1341,Z1341⟩,⟨(R u107 Z2237 107),Z5249,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2963,Z6348,Z2963,Z2963⟩⟩,⟨⟨(R u107 Z545 107),(R Z4016 u72 72),Z7817,(R u107 Z545 107)⟩,⟨(R u96 Z1560 96),(R Z4914 u78 78),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u49 Z2502 49),Z5412,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R u45 Z3108 45),Z6624,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R Z906 u22 22),Z4232,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1863,(R (R Z5062 u78 78) u93 93),Z1863,Z1863⟩,⟨Z2659,(R Z5575 u87 87),Z2659,Z2659⟩,⟨Z3295,Z6962,Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3596,Z7463,(R u65 Z126 65)⟩,⟨Z1167,(R (R Z4765 u72 72) u78 78),Z1167,Z1167⟩,⟨(R u48 Z2066 48),(R Z5175 u78 78),(R u48 Z2066 48),(R u48 Z2066 48)⟩,⟨Z2841,Z6028,Z2841,Z2841⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z3830,Z7726,(R (R Z350 u72 72) u87 87)⟩,⟨Z1369,(R Z4841 u72 72),Z1369,Z1369⟩,⟨(R u107 Z2271 107),Z5291,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2988,(R Z6412 u92 92),Z2988,Z2988⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R Z4062 u22 22),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u96 Z1608 96),Z4935,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u113 Z2520 113),(R (R Z5432 u22 22) u93 93),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3181,Z6722,Z3181,Z3181⟩⟩,⟨⟨Z958,(R Z4320 u22 22),Z958,Z958⟩,⟨Z1890,(R Z5081 u78 78),Z1890,Z1890⟩,⟨Z2680,Z5621,Z2680,Z2680⟩,⟨Z3328,Z7081,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3447,(R Z7192 u92 92),(R u65 Z19 65)⟩,⟨Z1009,Z4462,Z1009,Z1009⟩,⟨Z1981,(R (R (R Z5104 u78 78) u87 87) u93 93),Z1981,Z1981⟩,⟨(R Z2757 u22 22),Z5686,(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R Z190 u72 72),Z3683,Z7534,(R Z190 u72 72)⟩,⟨Z1304,(R Z4787 u72 72),Z1304,Z1304⟩,⟨Z2175,Z5207,Z2175,Z2175⟩,⟨Z2872,Z6118,Z2872,Z2872⟩⟩,⟨⟨(R u65 Z446 65),Z3877,(R Z7761 u92 92),(R u65 Z446 65)⟩,⟨Z1422,(R Z4875 u72 72),Z1422,Z1422⟩,⟨(R u109 Z2325 109),(R Z5339 u87 87),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u107 Z3042 107),Z6532,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z750 u47 47),(R Z4140 u78 78),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1769,(R Z4976 u87 87),Z1769,Z1769⟩,⟨(R u113 Z2556 113),(R Z5491 u22 22),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R Z3235 u47 47),(R Z6843 u92 92),(R Z3235 u47 47),(R Z3235 u47 47)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3506,Z7261,(R u1 Z36 1)⟩,⟨(R Z1067 u22 22),(R (R Z4733 u72 72) u78 78),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R Z2018 u47 47),(R Z5125 u78 78),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨Z2782,Z5833,Z2782,Z2782⟩⟩,⟨⟨(R u65 Z237 65),Z3759,Z7583,(R u65 Z237 65)⟩,⟨Z1320,(R (R Z4806 u22 22) u72 72),Z1320,Z1320⟩,⟨(R u43 Z2224 43),(R Z5228 u87 87),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u113 Z2924 113),Z6298,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z501,(R Z3986 u72 72),Z7787,Z501⟩,⟨Z1492,(R Z4901 u72 72),Z1492,Z1492⟩,⟨(R u109 Z2363 109),Z5384,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3079,Z6586,Z3079,Z3079⟩⟩,⟨⟨(R u48 (R u16 Z795 16) 48),(R Z4188 u78 78),(R u48 (R u16 Z795 16) 48),(R u48 (R u16 Z795 16) 48)⟩,⟨Z1833,Z5035,Z1833,Z1833⟩,⟨Z2626,(R (R Z5536 u87 87) u93 93),Z2626,Z2626⟩,⟨Z3266,Z6873,Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3574,Z7443,(R u65 Z68 65)⟩,⟨Z1138,(R (R Z4751 u72 72) u78 78),Z1138,Z1138⟩,⟨(R u48 Z2054 48),(R Z5157 u78 78),(R u48 Z2054 48),(R u48 Z2054 48)⟩,⟨Z2818,Z5980,Z2818,Z2818⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z3811,(R Z7694 u92 92),(R (R Z299 u72 72) u78 78)⟩,⟨Z1351,(R (R Z4825 u72 72) u87 87),Z1351,Z1351⟩,⟨(R u107 Z2241 107),Z5257,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2971,Z6366,Z2971,Z2971⟩⟩,⟨⟨(R u107 Z554 107),(R Z4028 u72 72),Z7836,(R u107 Z554 107)⟩,⟨Z1583,(R Z4919 u78 78),Z1583,Z1583⟩,⟨(R u113 Z2508 113),Z5416,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u109 Z3134 109),Z6656,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z924,Z4248,Z924,Z924⟩,⟨Z1875,(R Z5067 u78 78),Z1875,Z1875⟩,⟨Z2665,(R Z5584 u87 87),Z2665,Z2665⟩,⟨(R u96 Z3303 96),Z7002,(R u96 Z3303 96),(R u96 Z3303 96)⟩⟩⟩,⟨⟨⟨Z139,Z3602,Z7482,Z139⟩,⟨(R u96 (R u88 Z1238 88) 96),(R (R Z4769 u22 22) u72 72),(R u96 (R u88 Z1238 88) 96),(R u96 (R u88 Z1238 88) 96)⟩,⟨Z2076,(R Z5180 u78 78),Z2076,Z2076⟩,⟨Z2846,Z6048,Z2846,Z2846⟩⟩,⟨⟨(R u16 Z355 16),Z3845,(R Z7733 u92 92),(R u16 Z355 16)⟩,⟨Z1383,(R Z4847 u72 72),Z1383,Z1383⟩,⟨(R u107 Z2278 107),Z5300,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z2993,Z6420,Z2993,Z2993⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z4074,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R u96 Z1655 96),Z4940,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u49 Z2524 49),(R Z5439 u22 22),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3195,Z6742,Z3195,Z3195⟩⟩,⟨⟨Z982,(R Z4356 u22 22),Z982,Z982⟩,⟨(R u109 Z1924 109),(R Z5086 u78 78),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2694 49),Z5626,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3352,Z7098,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3465,Z7218,(R u65 Z23 65)⟩,⟨Z1019,Z4508,Z1019,Z1019⟩,⟨Z1985,(R (R Z5109 u78 78) u87 87),Z1985,Z1985⟩,⟨Z2768,(R Z5747 u93 93),Z2768,Z2768⟩⟩,⟨⟨(R u1 Z195 1),Z3710,Z7538,(R u1 Z195 1)⟩,⟨Z1308,(R Z4792 u72 72),Z1308,Z1308⟩,⟨Z2201,(R (R Z5211 u22 22) u93 93),Z2201,Z2201⟩,⟨(R u88 Z2879 88),Z6136,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨Z472,Z3881,Z7771,Z472⟩,⟨Z1433,(R Z4881 u72 72),Z1433,Z1433⟩,⟨Z2329,Z5349,Z2329,Z2329⟩,⟨Z3052,(R Z6548 u92 92),Z3052,Z3052⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4146 u78 78) u93 93),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1778,Z4982,Z1778,Z1778⟩,⟨(R u49 Z2579 49),(R Z5509 u87 87),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3239,Z6851,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3519,Z7285,(R u1 Z40 1)⟩,⟨(R Z1093 u93 93),(R (R Z4737 u72 72) u87 87),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z2038,(R Z5130 u78 78),Z2038,Z2038⟩,⟨Z2786,Z5849,Z2786,Z2786⟩⟩,⟨⟨Z262,Z3763,Z7597,Z262⟩,⟨Z1324,(R (R Z4811 u22 22) u72 72),Z1324,Z1324⟩,⟨(R u107 Z2228 107),(R Z5234 u87 87),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2942,Z6314,Z2942,Z2942⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z3994 u72 72) u87 87),Z7791,(R Z508 u78 78)⟩,⟨Z1529,(R Z4905 u78 78),Z1529,Z1529⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5389,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3092,Z6596,Z3092,Z3092⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4198 u87 87),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1849,Z5053,Z1849,Z1849⟩,⟨Z2647,(R Z5563 u87 87),Z2647,Z2647⟩,⟨(R u48 Z3272 48),Z6908,(R u48 Z3272 48),(R u48 Z3272 48)⟩⟩⟩,⟨⟨⟨Z88,Z3582,(R Z7451 u92 92),Z88⟩,⟨Z1159,(R (R Z4755 u72 72) u78 78),Z1159,Z1159⟩,⟨(R u48 Z2058 48),(R Z5162 u78 78),(R u48 Z2058 48),(R u48 Z2058 48)⟩,⟨Z2830,Z5996,Z2830,Z2830⟩⟩,⟨⟨Z310,Z3817,Z7700,Z310⟩,⟨(R Z1355 u92 92),(R Z4830 u72 72),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u43 Z2245 43),(R Z5262 u93 93),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2976,Z6380,Z2976,Z2976⟩⟩,⟨⟨Z559,(R Z4040 u72 72),Z559,Z559⟩,⟨Z1587,(R Z4923 u87 87),Z1587,Z1587⟩,⟨(R u113 Z2512 113),(R (R (R Z5420 u22 22) u87 87) u93 93),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u109 Z3145 109),Z6672,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z930,Z4264,Z930,Z930⟩,⟨Z1881,(R Z5072 u78 78),Z1881,Z1881⟩,⟨Z2671,Z5590,Z2671,Z2671⟩,⟨Z3317,Z7006,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z162,Z3632,Z7500,Z162⟩,⟨(R u88 (R (R Z1250 u72 72) u87 87) 88),(R (R Z4773 u72 72) u93 93),(R u88 (R (R Z1250 u72 72) u87 87) 88),(R u88 (R (R Z1250 u72 72) u87 87) 88)⟩,⟨(R (R Z2097 u72 72) u112 112),(R Z5188 u78 78),(R (R Z2097 u72 72) u112 112),(R (R Z2097 u72 72) u112 112)⟩,⟨Z2854,Z6066,Z2854,Z2854⟩⟩,⟨⟨(R u16 Z362 16),Z3858,(R Z7737 u92 92),(R u16 Z362 16)⟩,⟨Z1398,(R (R Z4852 u72 72) u93 93),Z1398,Z1398⟩,⟨(R (R u45 Z2312 45) u47 47),Z5310,(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨Z2997,Z6430,Z2997,Z2997⟩⟩,⟨⟨(R u45 Z634 45),Z4114,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z4952 u22 22) u87 87),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2528 49),(R Z5446 u22 22),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3203,Z6785,Z3203,Z3203⟩⟩,⟨⟨Z986,(R Z4364 u22 22),Z986,Z986⟩,⟨Z1950,(R (R Z5090 u22 22) u78 78),Z1950,Z1950⟩,⟨(R u113 Z2714 113),Z5631,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3359,(R Z7134 u92 92),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3493,Z7242,(R u65 Z27 65)⟩,⟨(R u88 Z1027 88),Z4644,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1992,(R (R Z5114 u78 78) u87 87),Z1992,Z1992⟩,⟨Z2774,(R Z5751 u93 93),Z2774,Z2774⟩⟩,⟨⟨(R u1 Z213 1),Z3719,Z7544,(R u1 Z213 1)⟩,⟨Z1312,(R Z4797 u72 72),Z1312,Z1312⟩,⟨Z2205,(R Z5219 u22 22),Z2205,Z2205⟩,⟨(R u88 Z2884 88),Z6156,(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨Z483,Z3885,Z7776,Z483⟩,⟨Z1437,(R Z4888 u72 72),Z1437,Z1437⟩,⟨(R u48 (R u45 Z2333 45) 48),Z5354,(R u48 (R u45 Z2333 45) 48),(R u48 (R u45 Z2333 45) 48)⟩,⟨Z3067,(R Z6566 u92 92),Z3067,Z3067⟩⟩,⟨⟨(R u16 Z779 16),(R Z4166 u78 78),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1782,(R Z4991 u93 93),Z1782,Z1782⟩,⟨(R u113 Z2602 113),(R Z5515 u87 87),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3252,Z6857,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3525,Z7403,(R u1 Z44 1)⟩,⟨(R u88 Z1125 88),(R Z4742 u72 72),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z2046,(R Z5136 u78 78),Z2046,Z2046⟩,⟨Z2797,Z5869,Z2797,Z2797⟩⟩,⟨⟨(R Z272 u22 22),Z3773,Z7602,(R Z272 u22 22)⟩,⟨Z1330,(R (R (R Z4815 u72 72) u87 87) u93 93),Z1330,Z1330⟩,⟨(R u107 Z2233 107),Z5244,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2956,Z6328,Z2956,Z2956⟩⟩,⟨⟨(R u43 Z522 43),(R Z4002 u72 72),Z7795,(R u43 Z522 43)⟩,⟨(R Z1542 u32 32),(R Z4909 u78 78),(R Z1542 u32 32),(R Z1542 u32 32)⟩,⟨(R u49 Z2493 49),Z5402,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R Z3102 u92 92),Z6610,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4210 u93 93),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1856,(R (R Z5058 u22 22) u78 78),Z1856,Z1856⟩,⟨Z2651,(R Z5570 u87 87),Z2651,Z2651⟩,⟨(R u48 Z3281 48),Z6945,(R u48 Z3281 48),(R u48 Z3281 48)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3589,Z7457,(R u65 Z115 65)⟩,⟨Z1163,(R (R Z4760 u72 72) u78 78),Z1163,Z1163⟩,⟨Z2062,(R Z5168 u78 78),Z2062,Z2062⟩,⟨(R Z2837 u87 87),Z6008,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z344,Z3825,Z7709,Z344⟩,⟨Z1361,(R Z4836 u72 72),Z1361,Z1361⟩,⟨(R u48 (R u43 Z2249 43) 48),(R Z5267 u93 93),(R u48 (R u43 Z2249 43) 48),(R u48 (R u43 Z2249 43) 48)⟩,⟨Z2984,Z6398,Z2984,Z2984⟩⟩,⟨⟨Z579,(R Z4048 u72 72),Z579,Z579⟩,⟨Z1591,Z4928,Z1591,Z1591⟩,⟨(R u113 Z2516 113),(R (R Z5428 u22 22) u87 87),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3171,Z6696,Z3171,Z3171⟩⟩,⟨⟨Z934,(R Z4272 u93 93),Z934,Z934⟩,⟨Z1886,(R Z5076 u78 78),Z1886,Z1886⟩,⟨Z2675,(R Z5600 u93 93),Z2675,Z2675⟩,⟨Z3321,Z7030,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z166,Z3639,(R Z7522 u92 92),Z166⟩,⟨Z1275,(R Z4778 u72 72),Z1275,Z1275⟩,⟨Z2102,(R Z5192 u78 78),Z2102,Z2102⟩,⟨(R Z2864 u24 24),Z6076,(R Z2864 u24 24),(R Z2864 u24 24)⟩⟩,⟨⟨(R u16 Z371 16),Z3862,(R Z7743 u92 92),(R u16 Z371 16)⟩,⟨(R Z1408 u92 92),(R (R Z4857 u72 72) u93 93),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2316 109),(R Z5319 u22 22),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u43 Z3009 43),Z6438,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R Z4124 u78 78),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z4960 u22 22),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2532 49),(R (R Z5455 u22 22) u93 93),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3207,Z6801,Z3207,Z3207⟩⟩,⟨⟨Z992,(R Z4376 u87 87),Z992,Z992⟩,⟨Z1959,(R (R Z5095 u22 22) u78 78),Z1959,Z1959⟩,⟨(R u113 Z2725 113),Z5647,(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3376,Z7140,Z3376,Z3376⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3413,Z7161,(R u1 Z9 1)⟩,⟨Z1003,(R Z4418 u87 87),Z1003,Z1003⟩,⟨Z1970,(R (R Z5101 u22 22) u78 78),Z1970,Z1970⟩,⟨Z2748,(R Z5660 u93 93),Z2748,Z2748⟩⟩,⟨⟨Z182,Z3675,Z7531,Z182⟩,⟨Z1296,(R (R Z4784 u22 22) u72 72),Z1296,Z1296⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5201,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2869,Z6100,Z2869,Z2869⟩⟩,⟨⟨(R u65 Z434 65),Z3874,(R Z7754 u92 92),(R u65 Z434 65)⟩,⟨Z1416,(R Z4872 u72 72),Z1416,Z1416⟩,⟨(R u109 Z2322 109),(R Z5336 u87 87),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u107 Z3035 107),(R Z6496 u92 92),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z696,(R (R Z4134 u78 78) u87 87),Z696,Z696⟩,⟨Z1755,(R Z4966 u87 87),Z1755,Z1755⟩,⟨(R u113 Z2553 113),(R Z5473 u22 22),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3220,Z6833,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3501,Z7257,(R u65 Z32 65)⟩,⟨Z1056,Z4724,Z1056,Z1056⟩,⟨Z2000,(R Z5121 u78 78),Z2000,Z2000⟩,⟨Z2779,Z5819,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z231 65),Z3739,Z7563,(R u65 Z231 65)⟩,⟨Z1317,(R (R (R Z4802 u22 22) u72 72) u93 93),Z1317,Z1317⟩,⟨(R u43 Z2214 43),(R (R Z5224 u87 87) u93 93),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u49 Z2898 49),Z6204,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z495,(R (R Z3980 u72 72) u78 78),Z7783,Z495⟩,⟨Z1477,(R Z4898 u72 72),Z1477,Z1477⟩,⟨(R u45 Z2339 45),(R Z5367 u93 93),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3075,Z6578,Z3075,Z3075⟩⟩,⟨⟨(R u16 Z788 16),(R Z4180 u78 78),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R u107 Z1819 107),(R Z5009 u93 93),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2614 113),(R Z5529 u87 87),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3263,Z6870,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3557,Z7438,(R u65 Z65 65)⟩,⟨(R u88 Z1135 88),(R Z4748 u72 72),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u48 Z2051 48),(R (R Z5144 u78 78) u93 93),(R u48 Z2051 48),(R u48 Z2051 48)⟩,⟨Z2813,Z5960,Z2813,Z2813⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3799,(R Z7690 u92 92),(R (R Z295 u72 72) u78 78)⟩,⟨Z1342,(R (R Z4822 u72 72) u87 87),Z1342,Z1342⟩,⟨(R u107 Z2238 107),Z5250,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2965,Z6350,Z2965,Z2965⟩⟩,⟨⟨(R u107 Z547 107),(R Z4020 u72 72),Z7822,(R u107 Z547 107)⟩,⟨Z1563,(R Z4915 u78 78),Z1563,Z1563⟩,⟨(R u49 Z2505 49),Z5413,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u45 Z3115 45),Z6626,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z907,Z4238,Z907,Z907⟩,⟨Z1869,(R Z5064 u78 78),Z1869,Z1869⟩,⟨Z2662,(R Z5581 u87 87),Z2662,Z2662⟩,⟨(R u96 Z3297 96),Z6970,(R u96 Z3297 96),(R u96 Z3297 96)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3598,Z7467,(R u65 Z127 65)⟩,⟨Z1168,(R (R Z4766 u72 72) u78 78),Z1168,Z1168⟩,⟨(R u48 Z2067 48),(R Z5176 u78 78),(R u48 Z2067 48),(R u48 Z2067 48)⟩,⟨Z2842,Z6032,Z2842,Z2842⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z3831,Z7729,(R (R Z351 u72 72) u87 87)⟩,⟨Z1371,(R Z4843 u72 72),Z1371,Z1371⟩,⟨(R u107 Z2272 107),Z5294,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z2989,Z6414,Z2989,Z2989⟩⟩,⟨⟨(R Z613 u80 80),(R Z4064 u22 22),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1617,Z4936,Z1617,Z1617⟩,⟨(R u113 Z2521 113),(R Z5434 u22 22),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3182,Z6725,Z3182,Z3182⟩⟩,⟨⟨Z959,(R Z4338 u22 22),Z959,Z959⟩,⟨(R u45 Z1892 45),(R Z5082 u78 78),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2681,Z5622,Z2681,Z2681⟩,⟨Z3333,Z7086,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3452,Z7193,(R u65 Z20 65)⟩,⟨(R Z1014 u24 24),Z4464,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1982,(R (R Z5106 u78 78) u87 87),Z1982,Z1982⟩,⟨(R Z2758 u22 22),Z5705,(R Z2758 u22 22),(R Z2758 u22 22)⟩⟩,⟨⟨(R Z192 u72 72),Z3684,Z7535,(R Z192 u72 72)⟩,⟨(R Z1305 u93 93),(R (R Z4788 u72 72) u93 93),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨Z2176,(R (R Z5208 u22 22) u87 87),Z2176,Z2176⟩,⟨(R u88 Z2873 88),Z6120,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u65 Z449 65),Z3878,(R Z7762 u92 92),(R u65 Z449 65)⟩,⟨Z1423,(R Z4876 u72 72),Z1423,Z1423⟩,⟨(R u109 Z2326 109),Z5340,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u107 Z3044 107),(R Z6534 u92 92),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z764,(R Z4142 u78 78),Z764,Z764⟩,⟨Z1772,(R Z4977 u87 87),Z1772,Z1772⟩,⟨(R u113 Z2557 113),(R Z5492 u22 22),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R Z3236 u47 47),Z6848,(R Z3236 u47 47),(R Z3236 u47 47)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3510,Z7263,(R u1 Z37 1)⟩,⟨(R (R Z1089 u87 87) u93 93),(R Z4734 u72 72),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨(R Z2020 u47 47),(R Z5126 u78 78),(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨Z2783,Z5834,Z2783,Z2783⟩⟩,⟨⟨(R u65 Z239 65),Z3760,Z7586,(R u65 Z239 65)⟩,⟨Z1321,(R (R Z4807 u22 22) u72 72),Z1321,Z1321⟩,⟨(R (R u43 Z2225 43) u47 47),(R Z5231 u87 87),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨(R u113 Z2928 113),Z6300,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z505,(R Z3988 u72 72),Z7788,Z505⟩,⟨Z1519,(R Z4902 u72 72),Z1519,Z1519⟩,⟨(R (R Z2381 u78 78) u112 112),Z5386,(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨Z3080,Z6588,Z3080,Z3080⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4190,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1837,Z5044,Z1837,Z1837⟩,⟨Z2628,(R (R Z5539 u87 87) u93 93),Z2628,Z2628⟩,⟨(R u48 Z3267 48),Z6875,(R u48 Z3267 48),(R u48 Z3267 48)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3575,(R Z7444 u92 92),(R u65 Z69 65)⟩,⟨Z1139,(R (R Z4752 u72 72) u78 78),Z1139,Z1139⟩,⟨Z2055,(R Z5158 u78 78),Z2055,Z2055⟩,⟨Z2819,Z5988,Z2819,Z2819⟩⟩,⟨⟨Z300,Z3813,(R Z7695 u92 92),Z300⟩,⟨Z1352,(R Z4826 u72 72),Z1352,Z1352⟩,⟨Z2242,(R Z5259 u93 93),Z2242,Z2242⟩,⟨Z2972,Z6368,Z2972,Z2972⟩⟩,⟨⟨(R u107 Z556 107),(R Z4034 u72 72),Z7839,(R u107 Z556 107)⟩,⟨Z1584,(R Z4920 u78 78),Z1584,Z1584⟩,⟨(R u113 Z2509 113),Z5417,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u109 Z3137 109),Z6660,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z926,Z4252,Z926,Z926⟩,⟨Z1876,(R Z5069 u78 78),Z1876,Z1876⟩,⟨Z2668,(R Z5585 u87 87),Z2668,Z2668⟩,⟨(R u96 Z3305 96),Z7003,(R u96 Z3305 96),(R u96 Z3305 96)⟩⟩⟩,⟨⟨⟨Z141,Z3603,Z7488,Z141⟩,⟨(R u88 Z1240 88),(R (R Z4770 u72 72) u87 87),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨Z2078,(R Z5181 u78 78),Z2078,Z2078⟩,⟨Z2848,Z6050,Z2848,Z2848⟩⟩,⟨⟨Z357,Z3847,(R Z7734 u92 92),Z357⟩,⟨Z1385,(R Z4848 u72 72),Z1385,Z1385⟩,⟨(R u45 Z2299 45),Z5307,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2994,Z6422,Z2994,Z2994⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z4098,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R u96 (R u88 Z1660 88) 96),(R Z4941 u93 93),(R u96 (R u88 Z1660 88) 96),(R u96 (R u88 Z1660 88) 96)⟩,⟨(R u49 Z2525 49),(R Z5440 u22 22),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3197,Z6755,Z3197,Z3197⟩⟩,⟨⟨(R Z983 u87 87),(R Z4358 u22 22),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u109 Z1925 109),(R Z5087 u78 78),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2708 113),Z5628,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3353,(R Z7118 u92 92),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3488,(R Z7238 u92 92),(R u65 Z24 65)⟩,⟨(R u88 Z1021 88),(R Z4538 u93 93),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1988,(R (R Z5111 u78 78) u87 87),Z1988,Z1988⟩,⟨Z2769,(R Z5748 u93 93),Z2769,Z2769⟩⟩,⟨⟨(R u1 Z199 1),Z3712,Z7541,(R u1 Z199 1)⟩,⟨Z1309,(R Z4793 u72 72),Z1309,Z1309⟩,⟨Z2202,(R Z5213 u22 22),Z2202,Z2202⟩,⟨Z2880,Z6140,Z2880,Z2880⟩⟩,⟨⟨Z475,Z3882,Z7773,Z475⟩,⟨(R Z1434 u32 32),(R Z4882 u72 72),(R Z1434 u32 32),(R Z1434 u32 32)⟩,⟨(R u48 (R u45 Z2330 45) 48),Z5350,(R u48 (R u45 Z2330 45) 48),(R u48 (R u45 Z2330 45) 48)⟩,⟨Z3056,(R Z6552 u92 92),Z3056,Z3056⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4148 u78 78) u93 93),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1779,Z4987,Z1779,Z1779⟩,⟨(R u49 Z2588 49),(R (R Z5510 u87 87) u93 93),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3241,Z6852,Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3521,Z7292,(R u1 Z41 1)⟩,⟨(R (R Z1094 u87 87) u93 93),(R Z4738 u72 72),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z2041,(R Z5132 u78 78),Z2041,Z2041⟩,⟨Z2787,Z5852,Z2787,Z2787⟩⟩,⟨⟨(R Z268 u22 22),Z3765,Z7599,(R Z268 u22 22)⟩,⟨Z1325,(R (R Z4812 u22 22) u72 72),Z1325,Z1325⟩,⟨(R u107 Z2229 107),(R Z5236 u93 93),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2946,Z6316,Z2946,Z2946⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z3996 u72 72) u87 87),Z7792,(R Z510 u78 78)⟩,⟨Z1538,(R (R Z4906 u22 22) u78 78),Z1538,Z1538⟩,⟨(R u48 (R u16 Z2455 16) 48),Z5393,(R u48 (R u16 Z2455 16) 48),(R u48 (R u16 Z2455 16) 48)⟩,⟨Z3099,Z6597,Z3099,Z3099⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4204,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1850,Z5054,Z1850,Z1850⟩,⟨Z2648,(R Z5564 u87 87),Z2648,Z2648⟩,⟨Z3275,Z6912,Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3583,(R Z7452 u92 92),(R u1 Z89 1)⟩,⟨Z1160,(R (R Z4756 u72 72) u78 78),Z1160,Z1160⟩,⟨Z2059,(R Z5163 u78 78),Z2059,Z2059⟩,⟨Z2834,Z6000,Z2834,Z2834⟩⟩,⟨⟨Z320,Z3818,Z7702,Z320⟩,⟨(R Z1356 u92 92),(R Z4832 u72 72),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u43 Z2246 43),(R Z5264 u93 93),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2978,Z6384,Z2978,Z2978⟩⟩,⟨⟨Z565,(R Z4042 u72 72),Z565,Z565⟩,⟨Z1588,Z4924,Z1588,Z1588⟩,⟨(R u113 Z2513 113),(R (R Z5423 u22 22) u87 87),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3153 u93 93),Z6676,(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨Z931,Z4266,Z931,Z931⟩,⟨Z1882,(R (R Z5073 u22 22) u78 78),Z1882,Z1882⟩,⟨Z2672,Z5595,Z2672,Z2672⟩,⟨Z3318,Z7008,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z163,Z3633,(R Z7512 u92 92),Z163⟩,⟨Z1254,(R Z4775 u72 72),Z1254,Z1254⟩,⟨(R (R Z2099 u72 72) u112 112),(R Z5189 u78 78),(R (R Z2099 u72 72) u112 112),(R (R Z2099 u72 72) u112 112)⟩,⟨Z2857,Z6068,Z2857,Z2857⟩⟩,⟨⟨(R u16 Z364 16),Z3859,(R Z7738 u92 92),(R u16 Z364 16)⟩,⟨Z1401,(R (R Z4853 u72 72) u93 93),Z1401,Z1401⟩,⟨(R u109 Z2313 109),Z5311,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2998,Z6432,Z2998,Z2998⟩⟩,⟨⟨Z639,Z4116,Z639,Z639⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z4953 u22 22),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2529 49),(R Z5447 u22 22),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3204,Z6790,Z3204,Z3204⟩⟩,⟨⟨(R Z988 u87 87),(R Z4370 u87 87),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1953,(R (R (R Z5091 u22 22) u78 78) u93 93),Z1953,Z1953⟩,⟨(R u113 Z2718 113),Z5636,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3372,(R Z7136 u92 92),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3495,Z7246,(R u65 Z28 65)⟩,⟨(R u88 Z1028 88),Z4648,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1993,(R Z5115 u78 78),Z1993,Z1993⟩,⟨Z2775,Z5789,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z221 65),Z3722,Z7545,(R u65 Z221 65)⟩,⟨Z1313,(R Z4798 u72 72),Z1313,Z1313⟩,⟨Z2206,(R Z5220 u22 22),Z2206,Z2206⟩,⟨(R u88 Z2885 88),Z6160,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨Z484,Z3886,Z7777,Z484⟩,⟨(R Z1439 u32 32),(R Z4890 u72 72),(R Z1439 u32 32),(R Z1439 u32 32)⟩,⟨(R u45 Z2334 45),Z5357,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3068,(R Z6568 u92 92),Z3068,Z3068⟩⟩,⟨⟨(R u48 (R u16 Z781 16) 48),(R Z4168 u78 78),(R u48 (R u16 Z781 16) 48),(R u48 (R u16 Z781 16) 48)⟩,⟨(R u43 Z1789 43),Z4993,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2603 113),(R Z5518 u87 87),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3258,Z6858,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3536,Z7410,(R u1 Z45 1)⟩,⟨Z1127,(R Z4743 u72 72),Z1127,Z1127⟩,⟨Z2047,(R Z5137 u78 78),Z2047,Z2047⟩,⟨Z2806,Z5870,Z2806,Z2806⟩⟩,⟨⟨(R Z273 u22 22),Z3793,Z7603,(R Z273 u22 22)⟩,⟨Z1338,(R (R Z4817 u72 72) u87 87),Z1338,Z1338⟩,⟨(R u107 Z2234 107),Z5245,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2958,Z6332,Z2958,Z2958⟩⟩,⟨⟨(R u43 Z531 43),(R Z4004 u72 72),Z7796,(R u43 Z531 43)⟩,⟨(R (R Z1545 u22 22) u32 32),(R (R Z4910 u78 78) u93 93),(R (R Z1545 u22 22) u32 32),(R (R Z1545 u22 22) u32 32)⟩,⟨(R u49 Z2495 49),Z5404,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R Z3103 u92 92),Z6612,(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩,⟨⟨Z883,(R Z4212 u93 93),Z883,Z883⟩,⟨Z1858,(R (R Z5059 u78 78) u87 87),Z1858,Z1858⟩,⟨Z2652,(R Z5571 u87 87),Z2652,Z2652⟩,⟨Z3291,(R Z6949 u92 92),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3591,Z7458,(R u65 Z117 65)⟩,⟨Z1164,(R (R Z4761 u72 72) u78 78),Z1164,Z1164⟩,⟨(R u48 Z2063 48),(R Z5169 u78 78),(R u48 Z2063 48),(R u48 Z2063 48)⟩,⟨(R Z2838 u87 87),Z6012,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z3826,Z7711,(R (R Z347 u72 72) u87 87)⟩,⟨Z1362,(R Z4837 u72 72),Z1362,Z1362⟩,⟨(R u43 Z2250 43),Z5277,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2985,Z6400,Z2985,Z2985⟩⟩,⟨⟨(R u16 Z582 16),(R Z4052 u78 78),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1592,Z4929,Z1592,Z1592⟩,⟨(R u113 Z2517 113),(R (R Z5429 u22 22) u87 87),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3173,Z6700,Z3173,Z3173⟩⟩,⟨⟨Z936,Z4290,Z936,Z936⟩,⟨Z1887,(R (R Z5077 u78 78) u93 93),Z1887,Z1887⟩,⟨Z2676,(R Z5602 u93 93),Z2676,Z2676⟩,⟨Z3322,Z7033,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z167,Z3641,(R Z7523 u92 92),Z167⟩,⟨Z1276,(R Z4780 u72 72),Z1276,Z1276⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5194 u87 87),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2865 u24 24),Z6084,(R Z2865 u24 24),(R Z2865 u24 24)⟩⟩,⟨⟨(R u1 Z414 1),Z3863,(R Z7744 u92 92),(R u1 Z414 1)⟩,⟨(R Z1409 u92 92),(R (R Z4858 u72 72) u93 93),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2317 109),(R Z5327 u87 87),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u43 Z3018 43),Z6440,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u16 Z682 16),(R Z4126 u78 78),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z4962 u22 22),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2549 113),(R (R Z5457 u22 22) u93 93),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3208,Z6803,Z3208,Z3208⟩⟩,⟨⟨Z993,(R (R Z4378 u87 87) u93 93),Z993,Z993⟩,⟨Z1960,(R (R Z5096 u22 22) u78 78),Z1960,Z1960⟩,⟨(R u113 Z2726 113),Z5648,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3378,Z7141,Z3378,Z3378⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35043 ok35043)
