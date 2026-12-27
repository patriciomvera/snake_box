import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s14265 : Store4 := (node (node (node (node (node (lf 77978150488493595035746308) (lf 101717040857240) (lf 9445746397716005126304) (lf 14227767312)) (node (lf 1171471) (lf 1630279) (lf 1657386792662138960) (lf 819754096281436212)) (node (lf 12550627467) (lf 44535523155985) (lf 3211529) (lf 950340894631034892)) (node (lf 1958059) (lf 5973385241) (lf 3539287) (lf 936836692819181580))) (node (node (lf 9463472261) (lf 4362510381) (lf 15906709733) (lf 7822320290746845429784)) (node (lf 15944596496389) (lf 7969930299079227113608) (lf 134705476960436) (lf 100063611715638)) (node (lf 15033704606) (lf 114912858317001) (lf 3359007) (lf 950352989795991572)) (node (lf 8929061900174174208146) (lf 680011) (lf 3482023) (lf 9003074034455920082956))) (node (node (lf 13356032135) (lf 12819325111) (lf 1908841) (lf 524316)) (node (lf 954862087250813060) (lf 100344237589254090412032012) (lf 2056315) (lf 918836586081779770)) (node (lf 1368103) (lf 102762974726248130400632900) (lf 3424567) (lf 950352991003951142)) (node (lf 828761849185206420) (lf 2056347) (lf 3408255) (lf 1062942981286101034))) (node (node (lf 2885804043) (lf 1663171) (lf 62129722662989) (lf 10603724830)) (node (lf 10330573028832560988168) (lf 100949364644900102929465414) (lf 9408965512754617893054) (lf 116561655005256)) (node (lf 1044936279761125512) (lf 974871) (lf 3391821) (lf 1044949469739245648)) (node (lf 9076653869361651826838) (lf 1827023) (lf 548928) (lf 1062957274937262148)))) (node (node (node (lf 1138823) (lf 102816351084699) (lf 1876131) (lf 10200907800)) (node (lf 10671480971) (lf 13490512007) (lf 16443662515) (lf 12080119860)) (node (lf 1302559) (lf 62128917192783) (lf 3457297) (lf 950357387305697292)) (node (lf 1958031) (lf 8120901705) (lf 3408225) (lf 6272631652368769122316))) (node (node (lf 11074117765) (lf 1564735) (lf 15906676933) (lf 116558433779736)) (node (lf 46732801187861) (lf 8560262142083443753096) (lf 8523800631) (lf 112162400469046)) (node (lf 352291) (lf 114912791199944) (lf 3490079) (lf 116009483894820)) (node (lf 3557187605) (lf 614427) (lf 3375481) (lf 1062937482922655764))) (node (node (lf 13745036271621) (lf 17114325179) (lf 15638257865) (lf 14227767324)) (node (lf 3691241495) (lf 130305886871749) (lf 16846315707) (lf 139650460008506)) (node (lf 1499303) (lf 134704470204565) (lf 3375425) (lf 950363986388828202)) (node (lf 1499191) (lf 6510321693) (lf 3539327) (lf 140749435043890))) (node (node (lf 13624254603) (lf 97926681079912863791333380) (lf 15906668748) (lf 12482723884)) (node (lf 7969822190145161576596) (lf 100949364644899552838074382) (lf 17249059040) (lf 116561923440716)) (node (lf 12550758539) (lf 2023641) (lf 3359055) (lf 1099008065611399276)) (node (lf 66524279136309) (lf 12986944728738600517712) (lf 109955994845200) (lf 1062977066146562152)))) (node (node (node (lf 1089541) (lf 1126004372998013082) (lf 7315726437) (lf 98966247473176)) (node (lf 10035389073414974177288) (lf 57729796874309) (lf 13724918087124272316468) (lf 113261777895476)) (node (lf 10551960982613777367054) (lf 44535388905489) (lf 3375385) (lf 950367282910494732)) (node (lf 92487031301390908245950482) (lf 14564368585) (lf 3539297) (lf 7674611223571009454092))) (node (node (lf 13221798021) (lf 35738356211743) (lf 15369543845) (lf 8053424156)) (node (lf 117108257235091) (lf 13893214411) (lf 16577781943) (lf 900822184887844922)) (node (lf 1466531) (lf 1728595) (lf 3211559) (lf 116011631378500)) (node (lf 3825639461) (lf 1810635) (lf 3473785) (lf 765703206855852070))) (node (node (lf 110511187370119) (lf 140200551833759) (lf 16040960235) (lf 983068)) (node (lf 12282175639) (lf 130306155323533) (lf 14093884496544902398014) (lf 13825065024)) (node (lf 1368229) (lf 9002984002601856041108) (lf 3547567) (lf 1071972721200316458)) (node (lf 93696104730989123407855638) (lf 15101305045) (lf 360483) (lf 1098979474886524984))) (node (node (lf 1155085) (lf 112713432342661) (lf 69826572574799) (lf 113257751363628)) (node (lf 1269787) (lf 8191291231262545068174) (lf 3219847) (lf 116562057658446)) (node (lf 7315234859) (lf 1728663) (lf 3490127) (lf 1062937482117349384)) (node (lf 35737953542169) (lf 1585320401457315920) (lf 360464) (lf 140753864228980)))) (node (node (node (lf 4630585349) (lf 4362559533) (lf 7315693637) (lf 7379535382582227583000)) (node (lf 3422724115) (lf 99135754527527676485877828) (lf 134706416615636) (lf 12080578612)) (node (lf 8191210140627843072142) (lf 62128917192777) (lf 3490073) (lf 116009215311886)) (node (lf 102816485367955) (lf 14564270233) (lf 3342697) (lf 8707691942095406694412))) (node (node (lf 4765048839) (lf 69823216705591) (lf 7449927719) (lf 900819985864507420)) (node (lf 954846693886673028) (lf 1679437) (lf 13872496543863466164280) (lf 1144016568389730362)) (node (lf 10773348927598900822020) (lf 1990867) (lf 3162419) (lf 129756533358700)) (node (lf 64324987297813) (lf 2056403) (lf 3219847) (lf 828755800662409258))) (node (node (lf 13490004101) (lf 565315) (lf 16846282987) (lf 819741997895434270)) (node (lf 1253401) (lf 8117504253868195217548) (lf 141304358985975) (lf 917568)) (node (lf 1351817) (lf 680007) (lf 3342663) (lf 1098994319904112696)) (node (lf 7010591510958326464662) (lf 778319) (lf 98966985769012) (lf 1071961175657136190))) (node (node (lf 9463480452) (lf 7822338331541218279556) (lf 17114718439) (lf 917548)) (node (lf 10671579283) (lf 1712209) (lf 3326211) (lf 139652204838996)) (node (lf 7315234829) (lf 9076798002143725928598) (lf 3424597) (lf 747685508469276684)) (node (lf 12416639157) (lf 141302345375905) (lf 109955995140112) (lf 8707908131370195288106))))) (node (node (node (node (lf 1106053) (lf 1531963) (lf 942183) (lf 917520)) (node (lf 17043571204107) (lf 5302198343) (lf 1657386792527921232) (lf 100067638165556)) (node (lf 837756402512576650) (lf 53331750412361) (lf 3293449) (lf 116009215295500)) (node (lf 1564839) (lf 6510288969) (lf 3391835) (lf 1044923083876270092))) (node (node (lf 10000343173) (lf 4362510365) (lf 16443580645) (lf 900803496411463704)) (node (lf 29139004497941) (lf 8560226109437932765320) (lf 2023543) (lf 12214337590)) (node (lf 15033704600) (lf 123709085573325) (lf 3408159) (lf 950360686377500692)) (node (lf 8929061901273685835922) (lf 1007699) (lf 3506545) (lf 828750301896310798))) (node (node (lf 7305658333200028598407) (lf 105015911309471) (lf 66528037642313) (lf 13422362652)) (node (lf 1237015) (lf 100344827939109294114947084) (lf 8523833403) (lf 112162668904506)) (node (lf 1324114369164140578) (lf 102762089264516544363790356) (lf 3506487) (lf 1062965521677123622)) (node (lf 1098979476296319140) (lf 9224371956932425629850) (lf 3441023) (lf 1098971778305130538))) (node (node (lf 9597722763) (lf 1613893) (lf 62129722466349) (lf 1144001175226941470)) (node (lf 88520954912905) (lf 100948774286038799349235726) (lf 2105598) (lf 123158724870216)) (node (lf 1400875) (lf 103367511432038938879508502) (lf 3440973) (lf 1062965524495695952)) (node (lf 1515577) (lf 2089183) (lf 1597504) (lf 1044949473497514064)))) (node (node (node (lf 1204359) (lf 855786745484361882) (lf 1990891) (lf 6715425574329711493144)) (node (lf 10671480967) (lf 15503843527) (lf 9224480056519836713138) (lf 900818889574252596)) (node (lf 10551960965571011592206) (lf 53331750412305) (lf 3522833) (lf 950360685840629772)) (node (lf 16040419471) (lf 5973286937) (lf 3440993) (lf 7674584201973245181964))) (node (node (lf 13221601413) (lf 35738356244535) (lf 15906676901) (lf 10201464856)) (node (lf 83417800140907063963435012) (lf 1663051) (lf 17114783987) (lf 116560447045686)) (node (lf 417827) (lf 123159329751244) (lf 3522847) (lf 116009618112550)) (node (lf 7852171315) (lf 1007643) (lf 3408249) (lf 1098966279941685268))) (node (node (lf 40133852274697) (lf 140200551866527) (lf 15638241481) (lf 15033171996)) (node (lf 10268893331) (lf 130305886871693) (lf 16846250171) (lf 13422362688)) (node (lf 1368199) (lf 9003002018649834406084) (lf 3440961) (lf 950367284923760682)) (node (lf 34638441930803) (lf 6241820749) (lf 10939269148) (lf 855785095008075832))) (node (node (lf 13624270987) (lf 97926681115941660810297348) (lf 1957999) (lf 524332)) (node (lf 7969822186296669536392) (lf 131405532717199) (lf 2105568) (lf 123158993305676)) (node (lf 15772115115) (lf 1777815) (lf 3408207) (lf 140753327775852)) (node (lf 35737953558553) (lf 12986944728738600517712) (lf 229392) (lf 140753058922600)))) (node (node (node (lf 872488965) (lf 1126002723126591642) (lf 7852597349) (lf 819738699360550936)) (node (lf 1225023080250851340) (lf 44535120437257) (lf 13724918087123332661300) (lf 116560312827956)) (node (lf 8191075032088930599054) (lf 62128917192781) (lf 3408153) (lf 1044951121422778380)) (node (lf 92487031319405306755432466) (lf 14564368537) (lf 3178857) (lf 8560054939110678544396))) (node (node (lf 1006706695) (lf 69823350956087) (lf 9003074085041038983332) (lf 360476)) (node (lf 99516071190661) (lf 13758980235) (lf 66528440295481) (lf 918836583665762362)) (node (lf 1351717) (lf 696403) (lf 3309863) (lf 116012436684880)) (node (lf 3825639445) (lf 2056413) (lf 3506553) (lf 1062940782262845478))) (node (node (lf 13490004103) (lf 17114325151) (lf 16846266603) (lf 17046683676)) (node (lf 10671546515) (lf 130305886822541) (lf 14093884496544365527102) (lf 14227767360)) (node (lf 1515687) (lf 729159) (lf 3195205) (lf 1098994318964588586)) (node (lf 93696104703966975552176150) (lf 15101305037) (lf 1335340) (lf 140749837697080))) (node (node (lf 24740957921293) (lf 125908377215173) (lf 140203773485263) (lf 13825065004)) (node (lf 2080612379) (lf 8781650092566125297806) (lf 3260675) (lf 13825343566)) (node (lf 59926403964941) (lf 2023623) (lf 3539279) (lf 1098966279136378888)) (node (lf 66524816023605) (lf 141302345474257) (lf 12080021520) (lf 7674611236765148987428)))) (node (node (node (lf 2483134469) (lf 4362559517) (lf 7315693605) (lf 102264782405656)) (node (lf 7748434236364146507923) (lf 99135754527527676485877768) (lf 134706416615604) (lf 139650057355316)) (node (lf 8191210140077751713934) (lf 53331750363153) (lf 3522841) (lf 950352989393338382)) (node (lf 133603213615283) (lf 761931) (lf 3375473) (lf 1153025967607234572))) (node (node (lf 10134560903) (lf 69823216705567) (lf 6912794663) (lf 918834384642424860)) (node (lf 954862087250813074) (lf 44535388872717) (lf 13872496543863466033208) (lf 7527172404258653405242)) (node (lf 12148056197) (lf 1728659) (lf 3195187) (lf 130856044986478)) (node (lf 99517816152213) (lf 1728667) (lf 3416479) (lf 882798996190953514))) (node (node (lf 13490135177) (lf 581699) (lf 16040943819) (lf 9371765731446508404766)) (node (lf 31337759285257) (lf 8707854109071898132620) (lf 9445881521099733975230) (lf 983104)) (node (lf 1908901) (lf 778263) (lf 3408201) (lf 1062965523287736382)) (node (lf 9076653869361651925158) (lf 1040479) (lf 12483584058) (lf 1098982773421408318))) (node (node (lf 112159649513604) (lf 8412634141899923931268) (lf 16040911055) (lf 983084)) (node (lf 10671579275) (lf 44535523156041) (lf 3514795) (lf 116009215262728)) (node (lf 1400999) (lf 6510288981) (lf 3359063) (lf 765699906978791436)) (node (lf 101717107974297) (lf 9445746397716005191888) (lf 8053587984) (lf 9003074050948594499626))))) (node (node (node (node (lf 1138821) (lf 4228341811) (lf 1925349) (lf 17046683664)) (node (lf 17043571204103) (lf 98531217785703672605851654) (lf 7852679219) (lf 102266661453876)) (node (lf 1946329101) (lf 62127843434569) (lf 3326217) (lf 950350790235832332)) (node (lf 1564815) (lf 8120967257) (lf 3318163) (lf 1062937482385784844))) (node (node (lf 11074084997) (lf 4362444829) (lf 15638241477) (lf 109961363914776)) (node (lf 46731190542357) (lf 8560262138234951729288) (lf 8523817079) (lf 1144014369366474806)) (node (lf 303139) (lf 123709085573321) (lf 3440927) (lf 1062965520469164052)) (node (lf 1482805) (lf 679963) (lf 3178869) (lf 140748226936846))) (node (node (lf 1122313) (lf 140200551866551) (lf 13282160193960349040712) (lf 13690830876)) (node (lf 2080579607) (lf 100344827939109294114897932) (lf 17114816755) (lf 116560715481146)) (node (lf 1324114368157466630) (lf 102762974726248130400632852) (lf 3211583) (lf 950357389318963242)) (node (lf 1098977826827436180) (lf 6510321749) (lf 3473791) (lf 140748898172970))) (node (node (lf 10403029131) (lf 46734412161093) (lf 15906717924) (lf 12080021548)) (node (lf 6789122479188201341064) (lf 100949364644900102929465358) (lf 17249059040) (lf 13422690376)) (node (lf 10994736873683535806474) (lf 1777875) (lf 3490125) (lf 1062977069569114216)) (node (lf 35737953558581) (lf 1826975) (lf 139648916504640) (lf 1098992669026058320)))) (node (node (node (lf 1204363) (lf 1126004372998078634) (lf 1925283) (lf 810731500105793560)) (node (lf 13892837519) (lf 8486430125394151096454) (lf 2007157) (lf 109963242962996)) (node (lf 10551960982613777399830) (lf 62127843434513) (lf 3178773) (lf 950363984375562252)) (node (lf 1466419) (lf 8120901657) (lf 3490145) (lf 8707601870102859120652))) (node (node (lf 11074183301) (lf 35738356244511) (lf 16443547845) (lf 139648178307096)) (node (lf 83418980840614172431630340) (lf 5302231115) (lf 17114783975) (lf 12214730806)) (node (lf 1351843) (lf 123159329751240) (lf 3178789) (lf 116009886548010)) (node (lf 64324987412517) (lf 104576584825608356753915930) (lf 3424633) (lf 765702107344224292))) (node (node (lf 9740205143286557491204) (lf 12819292319) (lf 128108541542600) (lf 8053981212)) (node (lf 10671562903) (lf 130306155323589) (lf 2089087) (lf 13690830912)) (node (lf 12282290311) (lf 8117540287063797563540) (lf 3506497) (lf 1044951123436044330)) (node (lf 31339772796967) (lf 6241820701) (lf 1335324) (lf 936849888300892216))) (node (node (lf 13624500363) (lf 117111747322053) (lf 69826572574827) (lf 13422362668)) (node (lf 7969822190145161576584) (lf 131405532684431) (lf 3162371) (lf 13691125836)) (node (lf 3020251173) (lf 1728711) (lf 3440975) (lf 720652915320127496)) (node (lf 66524816023607) (lf 1585320401457348696) (lf 86864371630096) (lf 140753327358060)))) (node (node (node (lf 1409359877) (lf 9224227823600260169882) (lf 7047258181) (lf 819738703118647320)) (node (lf 1225023080250851336) (lf 57729259970569) (lf 134706483601589) (lf 123157382692916)) (node (lf 8191210140627843104918) (lf 53331750395921) (lf 3424537) (lf 1062965519932293132)) (node (lf 102816619602099) (lf 15101272265) (lf 3211625) (lf 8707628891700623392780))) (node (node (lf 2617319431) (lf 69823350956063) (lf 7047274567) (lf 98960341893148)) (node (lf 117108257235077) (lf 15772278987) (lf 66528306077753) (lf 954865381221597242)) (node (lf 10773132750418740527108) (lf 1745107) (lf 3326247) (lf 122609506451536)) (node (lf 7852204085) (lf 1810587) (lf 3539321) (lf 140748629737510))) (node (node (lf 10268778629) (lf 4362592313) (lf 15906726091) (lf 10603560990)) (node (lf 10671546503) (lf 130306960629901) (lf 14093884494345342271550) (lf 15033172032)) (node (lf 1908903) (lf 974937) (lf 3342661) (lf 1062965522482430002)) (node (lf 93696104730989123407757334) (lf 14832804045) (lf 548908) (lf 936853186835775550))) (node (node (lf 42333143965709) (lf 117111478853765) (lf 17114718443) (lf 14227767340)) (node (lf 3959660571) (lf 8781650092566125265038) (lf 3285391) (lf 123159530176596)) (node (lf 3020201997) (lf 1630359) (lf 3375445) (lf 720657313635139596)) (node (lf 66524279119897) (lf 141302345474209) (lf 12214255632) (lf 8707628904894762926116)))) (node (node (node (lf 2483200005) (lf 3959857181) (lf 7852564517) (lf 83570937298968)) (node (lf 1220629) (lf 99135754527527676485861384) (lf 134706416484532) (lf 837769590544482358)) (node (lf 123705863954585) (lf 62127843385361) (lf 3391773) (lf 1062965520066510862)) (node (lf 133603213631667) (lf 1007709) (lf 3441009) (lf 1153035863212032012))) (node (node (lf 13355786375) (lf 69823216672799) (lf 16040911047) (lf 12214255644)) (node (lf 7822230218758660702340) (lf 59928820162573) (lf 13872496543862660726840) (lf 109963645616186)) (node (lf 15369412773) (lf 1744981) (lf 3277107) (lf 134154579869812)) (node (lf 134702322573477) (lf 2056395) (lf 3359103) (lf 936842191719497770))) (node (node (lf 900803497552822404) (lf 1614019) (lf 15772246187) (lf 837756396404949022)) (node (lf 10330573011789929414664) (lf 8707854107422429315212) (lf 9445881521099197104318) (lf 17046683712)) (node (lf 1515657) (lf 974919) (lf 3424585) (lf 950373883738456132)) (node (lf 9076653869361651925142) (lf 778271) (lf 524323) (lf 140750240350270))) (node (node (lf 13691363466) (lf 8412670170696942895236) (lf 17114718415) (lf 17046683692)) (node (lf 12550660251) (lf 53331750412365) (lf 3547567) (lf 950352988990685192)) (node (lf 1564843) (lf 5973385289) (lf 3424599) (lf 828750301762093068)) (node (lf 12416639129) (lf 8302034753247350751392) (lf 524304) (lf 1153035866164822072))))) (node (node (node (node (lf 1204357) (lf 3959840811) (lf 1990885) (lf 10200776728)) (node (lf 43432789811215) (lf 13893181639) (lf 16577896691) (lf 98964100087860)) (node (lf 10478164980977407000588) (lf 44535523123217) (lf 3375377) (lf 950352989259120652)) (node (lf 1958079) (lf 6510288921) (lf 3375457) (lf 140748226920460))) (node (node (lf 10000375941) (lf 3557138461) (lf 16443613413) (lf 113259898847256)) (node (lf 46732801155093) (lf 8560262142083443769480) (lf 8121147447) (lf 109963377180726)) (node (lf 319523) (lf 123709085556937) (lf 3473695) (lf 1098994317488193556)) (node (lf 64325255864371) (lf 1007691) (lf 3195253) (lf 765699907515662356))) (node (node (lf 13745036271623) (lf 12819325087) (lf 13282196222757368004680) (lf 13825064988)) (node (lf 3691192343) (lf 114912724082829) (lf 17114816699) (lf 12483231802)) (node (lf 10847144912192639614982) (lf 102762974708232082422267924) (lf 3350935) (lf 950360687853895722)) (node (lf 1098979476296204436) (lf 6510321741) (lf 3506559) (lf 1062947379332612146))) (node (node (lf 11476770955) (lf 46734412128261) (lf 15906717900) (lf 12214255660)) (node (lf 7969714099905612644488) (lf 100949364644900102929432590) (lf 17249059040) (lf 139651399532616)) (node (lf 10994736881380117200906) (lf 1777863) (lf 3539277) (lf 1071986467847127148)) (node (lf 31339772813337) (lf 1843297) (lf 10200743952) (lf 140751448309840)))) (node (node (node (lf 7158066364012550996100) (lf 1126004372998078618) (lf 8929278100447367282850) (lf 810731503863889944)) (node (lf 9346855575561) (lf 1646665) (lf 66528305913909) (lf 112162266251316)) (node (lf 10551960982613777399822) (lf 62127843418185) (lf 3195157) (lf 1004407179904008204)) (node (lf 92487031319406406334308386) (lf 15101272277) (lf 3514795) (lf 6789167508031340363788))) (node (node (lf 13221666949) (lf 69823350956091) (lf 16443547813) (lf 10603446300)) (node (lf 99516071190675) (lf 5167996939) (lf 17114783927) (lf 12214796342)) (node (lf 1400995) (lf 123159329734856) (lf 3162407) (lf 116010826072120)) (node (lf 64324987412501) (lf 1810643) (lf 3449251) (lf 140748495519780))) (node (node (lf 10268778631) (lf 17114325175) (lf 7449960491) (lf 917532)) (node (lf 10268893319) (lf 114912724033677) (lf 14093884496544902529118) (lf 113257751363648)) (node (lf 15503646887) (lf 9003002018649834406036) (lf 3522881) (lf 1062965521945559082)) (node (lf 34638441930791) (lf 6241755165) (lf 1597468) (lf 1062950677867495480))) (node (node (lf 7453250302387237781643) (lf 125907840344261) (lf 69826572574823) (lf 13690830892)) (node (lf 7969822190145161560200) (lf 8781650092566125297862) (lf 3195139) (lf 139651667968076)) (node (lf 3020251149) (lf 2023635) (lf 3457359) (lf 765699906710355976)) (node (lf 66524279136281) (lf 1585320401457348688) (lf 8053424144) (lf 140753461575790)))) (node (node (node (lf 2483101701) (lf 4362559541) (lf 7852630117) (lf 100065759117336)) (node (lf 1225023080250834952) (lf 57729796874249) (lf 134705544077493) (lf 12080513076)) (node (lf 8191210140627843104910) (lf 62127843418129) (lf 3473689) (lf 1098994316951322636)) (node (lf 100617462112403) (lf 15101272217) (lf 3309929) (lf 9002776796880513089548))) (node (node (lf 2617368583) (lf 34638576148511) (lf 7047274535) (lf 12080021532)) (node (lf 117110136316053) (lf 8634004080183119200394) (lf 13872496543863466164312) (lf 12482773050)) (node (lf 10773348923200854310916) (lf 1728707) (lf 3195179) (lf 127557510103144)) (node (lf 7852171285) (lf 1728715) (lf 3187075) (lf 801734202898137130))) (node (node (lf 110511187370117) (lf 175926223028280) (lf 15906726059) (lf 6863008537417445982238)) (node (lf 12282224791) (lf 8707854109071898132676) (lf 115457101795695841518534718) (lf 8053981248)) (node (lf 1515685) (lf 729111) (lf 3211591) (lf 1062965522885083192)) (node (lf 105015777091763) (lf 794719) (lf 1597484) (lf 1044939577892864062))) (node (node (lf 42334217707533) (lf 125907840311429) (lf 140203773452495) (lf 15033172012)) (node (lf 3959676955) (lf 8781650092016033906830) (lf 3293443) (lf 14227996756)) (node (lf 7315234853) (lf 2023575) (lf 3391829) (lf 738678309214519308)) (node (lf 66524816023577) (lf 141302345441441) (lf 12482723856) (lf 8707691958588081111082)))) (node (node (node (lf 4630814725) (lf 3959791645) (lf 6778560549) (lf 10201071640)) (node (lf 15944596496403) (lf 8560262142083443769540) (lf 1103514964915290292) (lf 9371783759039157452854)) (node (lf 10805821592) (lf 62128917192721) (lf 3440925) (lf 116009215361044)) (node (lf 8929043885775664726162) (lf 761883) (lf 3457393) (lf 8707908114877520871436))) (node (node (lf 13355835527) (lf 11732696719620923932726) (lf 9076870068535266164902) (lf 12482723868)) (node (lf 954862087049461892) (lf 59928551661581) (lf 13872496542763149099064) (lf 7600977394952135344186)) (node (lf 1026919682161262724) (lf 64327135043605) (lf 3359031) (lf 950352990869733412)) (node (lf 134702322458773) (lf 1663131) (lf 3383707) (lf 1044928582776586282))) (node (node (lf 2885787659) (lf 1630403) (lf 1941613) (lf 9371783745845017919518)) (node (lf 10330573028832560988180) (lf 1695823) (lf 9445881518900173848766) (lf 113263120072776)) (node (lf 1908921) (lf 581655) (lf 3457353) (lf 1062965523690389572)) (node (lf 9076626847213796245654) (lf 1843423) (lf 1335360) (lf 936856485370658884))) (node (node (lf 13691363460) (lf 8412670172895966150788) (lf 1657386792662171728) (lf 819754092523339828)) (node (lf 12550627475) (lf 62127843434573) (lf 3178761) (lf 1062965519663857672)) (node (lf 1400975) (lf 8120901717) (lf 3490135) (lf 882793497290637324)) (node (lf 12416622745) (lf 9445746397716005191840) (lf 13422362640) (lf 1153035866567475262))))))
set_option maxRecDepth 524288 in
private def p14265 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x9f204dc33b01350f7e1ef840087f70f7c1ff43e187be0ff21a8c3df07f50d3619a834c856f0cd41a8426184c20ada13cc25d04f10bc61f082f0851b097c14642f387c20bca177c3e105dd0bd61f082f485ef0f8417b44e187c6138226ec3e309b9068609881a0834704c40d1419f8262067a08cc3e50231044e1f28112822b0f9408a411787ca045a26dc3e309b5137e1f184de91cb0e5447248bd848622f2245c4ab0915202e1ca880a8d430f94350411b87ca046a05ec10b07520b8a005c00b017920061c383d701c2225c40048d3814e234a473c3e1050e0de2472c3df07a60c9c1fe45658b1e1592430c3e3098e21822adc55b053116361eb858c8abf16841ae855f0535238e066868087db0f5c1f648e186ea0a9a46fc0e10a3212f245bc1fb016e22da46ec3dd018a043242ac85504ad16fe04e888a8abb16bc2ae45bd8b7e0f6c2de84d091b7130c1ed82390952134246cc3c9098603d411d886390c60d5c1aa80ee91af01d43c048d5894e12f2424c3e504a221221a1c3330685234e247886691630f7445848d18ad2141a45cc3cf1171233e09681c289ef00042c284f690a7091442948cd879203cc44ec3dd1139232e06280de900f0f7411e880691670f8c4594551904a145a285c5510a1515a62df85689193008403c451b8a360f6417285510ae521f61ef811d10f9231e199837f0152123c1e6834486970cd41a548c580ea0c04049484f866a213a2cfc5a10b3d214e0ca88528a7f14fc2df88c38a92095a451c3811145214e0fd8852869f0cd41a748c188fa204240dc23b01df0f6c077451d871a147228ac3cf00ea145440d8106917f22bc25d48bd87ca035c07e811a9177110c14d48b980ea041a425c3e3048a13ac425485b870a183c247885a8a3b037c28c84ba83b714742dd85aa83b307641bb81da81df03bc08648b781a222d61c980e890db0f9443648b3848a212a458c10d10af215c12b4875848a21d2457c81d0b5522b624784ba8a7314e40e848ab8b7e14fa29cc5390a7d15ee2df857b06c522a625584ad081d21c61d588708a9f15442a748a78b8a15be2d0856e914b012c07048a3814a037a450c07d113f01d43c3488f80ea1e12440c38507920fb2106c20d111d1a061f2824b0d010d3e05b834e90df0e24411c44309790676411819c87d30e0c18c83e8833b09041078211033a21ba06ec04b01b921ae1c1831b07d516361e4886a8a4315242a685bf0b1e14842c688810219210e19a8842913b21ac0628591021a14ae2a8852a8a8316bc2a0489b87920e1c435889981be225e2c588958b5e14520c6c247031a083a449c5490a9a16fc2c785210b1a04341cf83ec90ab21542de489187ca21f61238850898b21f4290448b86721314245488f87c6131c12584e0911b0cd41ea834e91170cd41a7434b84da0d2a444c42108c9221e19a834a910b163c2c6488390ba144a440c35707d921fe23a8479081d218e1ed886290fb16fc2c3486387da161c2df85210b7a218a433c3810666219a43dc58d0b1e153243cc58710ef16fc2de4875832a0772439c3db095208cc268487187b612a411e84d090df05ac207486d8486035c340486b870e0fb2434c3dd045a03dc0864577853a156e2bb85bb0ab5219e1a280df10cb15dc2dd851290c704341b084d090c3092426d485f81a203a2294c58f0a5121762dd851c90b712ec42cc58d0b1e16ca42bc52110ab16fc2a4485381a212bc0ee4851819a1a02234c3df08d1213e1ea826d069921360fb838d01c1212e2638849895e136a28cc5b300ff163c28c407d80fa001403f4847885a126a422c44f02cb01840b2484387a20d3a420c2ed0a590b2e16582d5078520fe21b844685130a24007483d87220de209ac125026911462288464906b040407f800e8a7316fc2d444ed89da0002277c127039a063a169c4ef000109fe12e82d304fd14be2db853889fb13f428d445584ba09fa176c5b70a5d00fe12f803f05da10f4146445388a611541e1453d825a10bc244813f000e067a29bc5b90a6d13d627a853c89e314dc2788531106909ee12e8031086209ea41dc40b08c920e612e8031086209f20a1c127028520de298853b8b7214ea234c3d1071e0ff2233c467080a11a241ac129006e0512419c507106316fc290482f884a11323ffc3630a4a16bc2be449f837a127a3fec7fd04aa1ffa416c035086e0512036c06d078520ae2528829897a095c413c5ad0b5e152a412c5a10abd1c3e03380788e1b1c3438783789047132c264840e88b71a8408d82a981f6003a151c2a906ce0a8a22cc45b08b20f0a410c39901d5207e1cc80ec903b16ec2bb4579879a0d0c0838579103716bc28f48198a3a16ec2c44817855a0b022b8c1570eed13ee27d8570902b07fc05b80ea86b70d841ad84d090270f8414382b106420bc2408c3df064a0a1c17a480f850e0f7c19282f0901b131c26e480b87be0c9c1e983fa90130f8c25784c709c208360c5821081df1344294858f0b8d0396077836b01c9082e10683c104151a8606980f902351a1e1ee80f30c291a0607e81148c3b0e340f784ba8c2b08c4403460f87ae0dec1e283ec83cb079434086a103ce1a1a0f2c61d0c2a0794307468183e207ac340480781920432402c3d7063e0e1c1f84803878e0f5c18a8801870e0fa2034c06500d20f0a09bc125026d) (ReplayFast.packedGroup 6 0x130c11785be8917066c24544d388e225bc26942eb866a20f2035c3c300d60baa43ac4af10e9263e02d83f0931b0e3c1e888868f230f4c1fd478b8f161e42268c23b021b13441b0810c826704cc0bb878c931712bc0688378931307dc4b8498787a20d321a4c34904b922761ce83ab113907060e384270382122424c427f805610a413f49858376083a416c17b087d049e093882c93071ae41074981890a064a4bfc0f711b91ae60be82128cc71ae433148df84761a7232ec0c511bd124624284908caf08d4119822f0cad08e611e82390cb91ae611b86b892fb00d40a34871806e05123fac1fb01d9051621c81448a6b03cc1e4810686f70dec43841358afa14d200dc01b02691fce1cb83fa826f005c09b430385060c0c171407b811a22f2010c02100f51e561c1819089df1214277478b82de05b43c547918f2205d43f9478d8f1a05bc0ba87f48f1b1e540b6878c92f701d404b47778ef605b43bb494780d223fa25ec947097925e6027800e804f01a4013807892ef0f441c783fa92eb0e141f6494582720e6c1f54943805601ee031807a912f0e1c18d804b0322225c4784937805a00c41a648238192129c1c2823d128a24dc1f644598ac2225422c45b9870a0c642dc8822909f0e441a5884f091a02744a145518a4e15bc29283dd12e90a761c68443009603842a8829c92eb021c141855907420b8a4b9c47d04f925c61c680de8b870e342e14459871a116430a496f874e0b8222cc45901bd250e253894292db126c216834c92d70bd41798375077e046a4b4c391109d009e013802b06990aa64af8119022e035415449678052253a4b2c0fd022d258e1b58375054910d630a88590b19000621a800092c3062c08d495f81f2034c08a495d89520742404c0f91011256e28185968b1f031c2c749299252149226ec3bd09b9256607f819e9137035444d462186fe0e243104957871a012c47848bf84ca22fc1a0400b8006002a4aac02d12a710bc09f4951873a0fb21a2c3cb0689253e215813e91332264401494d891e0f2c2e3494b84ca0d0a4a4c4bb128f21641f54945873e0e740774943818e1472314c48f0c51250618f83ee927f016c0fe80d1103d0306051858e8177030400380ba927b02942c7493b805201e249cc21d0cd124de47b858691e70744455851090e30f141f5486386ee046a2e1c04b088623ca27cc5c310e1112e07b823b0986218a02cc029027d014e0298059001d1126224844b081d000627c8000926b216430a493388fa19ca137c44b04de0a7a489c087122604e2498c16b042111de043810a88e711dc239840e900f03cc403492f81e60432496c8310ad2246648c810a925714ac2da481990320fb2494c5610975249e26384e0924b0dcc153492381a203b2490c28705dd247e1b4837701cd09e6015827885b7097421482da8117046c044c0890116003a262c4c507d52476218845492370ddc076491986be0b8a48bc23701ee203248ac47105ca04e41af89138752042a488c263091a221a487c37305ed243606381ef1145146e06280870a36037a2bbc265079615dc1a145c7917e0d122abc3db018e12a42ab85c7099d242e17088a7099d242644a80bc920f0a0c04380bd0aba0a6a482c09d0699240e1298901898e136a47fc02700f123f61d384ce91f70eac26848f982d2084247bc83110ee21c6438880691eb12bc12784da91e723c428c88d480bb03f408d4023804601722b6c263053d02f6292856d017916fe25284d088b312342df42eb88b20bac13048d583de2352159c2b305b123c606381ef01c123be14182e291db109c23248eb818a03cc08548e987920fb407988bb8b0e20c4085455b879609942ad834289f713ec2d148af850622ea44dc0d3001d224e1df82f6910322bc1a0486b85620bba250c28305c9127625084070939214615682e2902b0ea4171480981a6026a2d0c3cf014a228c13285a08c3b05240f045b78b6e03822ddc031086204fa2dbc8950b6d16e642c81908b6f162c0c845af9062161c0c845ad855a0b822d3c3c90c3907660a48195832a07622d0c86506851666143829e807b00f41bc40bd87b202f22c7c3d7113516161eb88928a430f5c290445b87ca116a2bcc3330af1160e12088088b030f5c43544d787ae22020b2c12702c90fc61c98814821f0f74087419187ae0fc2095c12b0321063e095818e832704ac0c94145824e05120b3c12902cd09a612c826884d70964135434786660d1a171c3d905c50d16199834486830ccc1a043ef87ae0fba268c3db09a1042e1ee810a82230f7408844d387b6134a267c3db099d0ba61ed84d685cf0f6417442e587b20b9a170c3d905c104e61ec82e4824b049409c45578b1e155a169c5b905a515fe2dc85a68aa716e42a9450f8b72143a284c5a10a1115662d785588ac316bc2d643ad8b760eb22a3c5bb0ac113e62a384f88afb151c2cc45558a8e1552281c5850a0513b62db84ec875b160c1d643638b020d8a2acc57d06c5155e2bf8362850b155c14244f98ab20a12000c4f9000113ce27980009037129426180f71035211621b8147824e051a1f4c3d707d12036064810d87ba043230ec38707d70f5c1f5434b87220f541a544d587b6135230ac4a70c3914f61ee861488030f9442843ff825221121fec1bd0a7909f61f1880c827f04b409f425d84ba)) (q (ReplayFast.packedGroup 6 0xf8c12284af01a2249c1bc843d051a01040fe81e082ab120427d82e481c300fc0f9825b01c212740aa82010fa2123c314840b0d55055612d88e5007e038431081f3048a12bc493846b05220a242218155063a1f8c0af87cc852318840f982f906460a4422184810b46167403f8561097206dc465862882ab18040aa85e68523188431285ff0dbe1b84062848f014e219c1cd851a81c30f4c47281f308d20be4191834701c2102c2f386250522189a070c6a70bea185c06280e0868f11a417c838f03e60914257892708d60a2422182990b3a1202144c2230c85096e01c82230c89055624780a704b612e201fc1f3007205541cb86ed11ca0f4c1f082f906461b9430186f3010e0a44356803f066a1274144873c8523021c1c484a7046203242a88110807f0f8c12284af01a2249c1bc803f03fa1e8a0aac1f300721bb4472815508d2127431086f70c561b9405388cb0a2613f440e85b505121f941a382910971055617c83230c0618ac37286f3018a150201cc1550072197a0ebc34d108e222a0aac4bf007300e41f38385078e0fb42c3883102aa1684343863682ab088c01c83c7070a0fb42c388ab0b1615840aa81f307ce10ec27287d30c7a194c252823509761f740d581d70f9110ee01c83c7070a0fb42c388ab0b1615840aa84ef0c7905560f98385094e10ea01cc03910a21a544bb84e30072214434a846905f218dc1e8838f0d2e17cc346853902aa1a0a29cc1ed0d0e0a6429241558d2e1a342218245095e249c235869103c607dc12a86110fae055429c469188d20be41e8838f0532167444045f385f203cc19285f30d2201d41568087012624b428348518446214214cc4430712158414c835d10dd21461108632909b088c325403980721a7e25f865f8c6e086c34244bf842e088c31f403990a200e41e3838507da161c41883e7097e088c34385a18d0613bc2adc4e50d3608d412087dc89df0f9c42544bf8c6e00e424e81f3091e216c25384ef0c7900e601c8850861f07f43e8403980720c3c1bf865f0d3e1a3430881f7018a1682187c0390cbe03cc11186950d1a0e5c34b884d061e0dfc068855b097e02740fe80e890af01d42bc465f8c8618dc0f9865f0c9d00e642880390d3e18dc30880a501e603144c4851310ba22e42f9469f8d3e088c30340398072214634982230c9100e601c848f0c6e03cc49f884d8d061fc60f6860b84620324458403986fe24fc01c86370d061a1c25381ed125100e606c82230c7a00e42f545c783da07cc0fb860a8b5707b40fb861689df0f9c27787f085fb0bf4428443b8462032421d81d089df212c272443b835612ea1e5c6e10d560e2422184a709dd08f611880c9010e215a0eac4af048a10ea0d4c23d11bd00e611881ed094e0dfc1e588bf0192129c1ee837f0796171c25d85a90b5620c4455881d022207540e88087035200e2036c06d0785157e2af8694908703242de4829895e091449346f5923e264a2afc48f0de913be118882880ef0c5c03b84ef05851176192847d0abe0ef44904261872a0c941a8406d898e01b4108845d04c11f3e18088168cff110c2164567871e210a144c7cf0d2d097e12f828889df024c285856683eb07d40f7867e897f0f2c221894b09de20741ae85ab10dd06560fc814903290a662b0855d097e244414c419383ee03140c9483784ca1b120c9c4a70462064c2a582568abf12bc12784e08a83012c043828312122132161c31700ee118c16145199066024a241c08111810a76241855f0a2d038614e80e104c612344c640e1871a012c22180e10a3212e2242c4a703da12ea210c4210899064e0fb8561112a15042168615131221340e881d5090a02640c98837024d147627584da881708c425380c5081606dc0d588f312e1102e25380c50c2a1474205488188860c3c24047cf891e1bda29cc0d103c114760d485388a1f00c448e41c78276071a27cc02d129d096e12d85b2887711f4493440b818a14721a2c3450f9d1016202840b09310d163d480db0ee10d0625784de84cf1224440425b80fe232a055c52509f100e61998345068215ec04c8267007210ec055850f04b522660638898910310bc24d42f385e60bdc143832e80db0f8c263806d04211a7e0fa88d28ab7078c0f980ed01d21a4c022809d0ab5197e24788808caf08c4116869e8aef195c2bb865e91a725341b088d290af215c088482b846a16f41ab882a91bb031425288dd0b7f20c443b85be933303dc11688b091a70f2c46948dd83ee0e342d48511097606dc4c445bd894a08d412b88b10a920eac2de45bf846a16fc1d588dc8cbb08bc42a883c832b09040ca4483871a1972162c31700ee118c16284830acb15942d149978d12123c36947fb8fee12d43fd419988c611fa065c17d02f6078204dc1990196026a4cac0cf008515de1168576932713ac43048ad86fe22b24c8c33307960eb23fac0d10fe912e625c8355097d156e18784430ab522061e5837f0886099444084be8c3b093c25780d103fa18724c3c05b03fe03924b2c24712c925be1ca832507c125361c680a7129923c606b824d023123561b383e08cb70f2c4a54577845608bc32d455b86fa15da277c37d0ab508e61198238834f069c277442d871a2352142c38d11e1096e12d8284869310b41a44621871a18824aac38f130d06fe0df8954907b) (q (ReplayFast.packedGroup 6 0xfba1d5c3ab0b0d0d562a4853d0a4221dc1aa88fa8bff091c10740df818e07bc06f45f790c61382278c18902350456091811481df086c077416589e205922fac21b0cd10a863c6817902e21e22056c099015904ae0e6812a8043250c01082a08be70f0408d45e784a611f4046896a8b8f0e2c45245bf8732097c0078051054116de046812311e110ee2b4883101e610ea24dc42309350ad615a82f68b5f11c41d545a381e622ec1f744bd870a12f229ac3c90a6a21742c483ee8b43092c07e890104fa0ddc4b0412b85da14bc4be840302550fa61c2844307d2216425b4415882a049c2cec2690aa614c2036c24b01fa131c1f1806c80d701ac431429b86ae0d7c14d420d81fa131c106434f87260d3a2ccc7330e6a0f0a2b3c19110f220f2242c853023d06461c28190875715a443b81388523027414843a987260f544b6888c86c3171c0f242e986421662173c3c7062a0fba172c8d1118904e6172813906ba23f20b3c30b0736161c2b38166821f0444087835f06c20ea41d582e7114e0ba2214c08701e6042c29385091189004e0098411057e0a5413443ed87920fb21cdc569106212121a9c527085215bc1a982e482cf0fbc0c8839b02cd115604388310ad207d411484df08d611522bbc5af12fd0b6e16d857686fb0df432d445983de1162013c335004d16160f7884e8aa30c1c2a8406180c20b622b9c90f09bd134607b88771062130c268416786ae059a2b3c39f07dd059e04381670271150e23e8540889f021c185854307de08a42c384e1106215a4235844e8a7323dc29c455f861607d22adc31b0f29150e18583ef03ea161a2a0c249124d14f611a85490a9a161443b888512a20d6a29cc58707dd135619d8339033d134e26a835d09a514de4098189056107d62b48831010e0444087835f102907a60fa860d03d2184a25fc1ff097d14a60f6823104ad147606281f71331146e18f819089f707b41c280c90462161412b44ef8296265225fc05b104112ee0f786a2891f0c6c02585b6889f113c24744b98aa61652247c30b1225121604384559226113e1af82e4887b11f4158c2b10642248221dc2ad010e2462214c527106215bc2c38944884f0f2440c8534881b05344ca430f83fe0c3a205c36912350a2641a828887ff10a422a43cb8f8a05c43f64347894e07b41a34349891a1212017c02f06910de6132863a86970c640c843478d0e24ac437409b815e026a16dc2350cad0a46246856684b704c4097820a848b087435b4201849209f20fcc429084e221a0c9c1950d45059e2b9852b021503be10f866a80c310a42324039881a1192011c1f90071002e00580ef099a008c03081ff04b607b412240618b5616f406280c90c2d008e07784cd0016080445b893f00c20e5c055809d004606540b38193103620f41ab85c1103a086c32186490cb619120c9c6bd0d8a18fc0c986c3071203cc42b41678bee086c2f5406181de08d426684e50fba05243da817d030e06143e287ef0f4a018422788710a6214dc0b3821907fd080616d81f70016080416d81f705210b6e00581f901de133412dc4e30fa5064e35e88370d85026e07f809a81df03bc12d8192851b0b6c16c40ef832603bc30e828d03ee064c148c2190c110a360c980ef032608b4005824f0521064e0c981ed051a0916122863c861f015405980e4851b064c0fb800b051a0654364428d80161874100c1950c35064e0c9820101e6182c1224201840206540054201832608943344193851a194c005820103250a661d8880e8327002c0d28607032618f2148c1f90f950a3600581950c7d096e10d825b0c7a03244cc428991f2003a12dc1ed0c790806100863f049207fc3e54245844a199a100c2310c7903be10d865281c312bc127851c815707ec42f403f83f221d201cc149095e093c0f0400b801600fc34d80390d2a208c34186370d2a1a6c46c855b0d09029e1c28235094a03142df889d0b0e038407740398072002c347803f07a6029c1448610814f002c01f825b0d261a6c0fb80c50b7e1444451863680470f4c144400b807e002c2728023046a1f7410b884d1046088c31f82410c79008e01f8244801700fc05583d3051200fc055825b093a239410088dd0df21b9c302848f014e012c3d587730016008a055c1f3007e00e437784a5046a085c361828d093a1ba424788ad0fb6158412080ab0d510a3601f825a8513138c3f9425b89c625da100c49d03e600fc3168629046a085c3e887db0c36090410042458446194a01fc03f047b18dc112866483a30f4c19188d510d506ae19183e082ab0e5c1f0403f897e00fc0f98039047a212c0e88389109a091411181ab0c7a129c0648154848b08c44c984a30b721ab20e8c48f091a07cc122838504b6129c11880c9035605560e88543110a14a40aa425b8d521aac1a586a6848b123437586e30696157a11ec03f03e608f425184af0446192c1c284bb0b5216cc418888507da0e7c29e863c847b00fc4c941558a7a03861cf83ec80830e144a4403f897e00fc070839704b623941e983e105f20c8c020849d02aa07cc11e84430512152c2b083cb091e12e20aac1f3048a12bc493846b051a110c187848f0c021bc4141808702a90a360f986e1091e0c3a020c1f3008208f414c854b051307cc12b8231044618f211ec5ff0dbe08f43534041866a) (ReplayFast.packedGroup 6 0x11dc48a846b019219f44148666868b17c40708677063e19e217cc66b0cea18cc17c835e85670acc2df42f9819a0b8c4c7866c85c717c407086770ab618cc33582e303fe0d7a171c2e30caa19ac17c8667019a038433b85f10b22142c2c5856106360e0c1c9834501d601141a3888d069219ea1a3c6330be225ec33743458cd618cc05b835e85f3038433b85f1063619ec33580630cca0fec2b383f280c7018c33542e381c218cc08481210b0e20c40878667053b1a1c335410f916e1994111866a81c319ec3358633021e0a7427180e106ad043e2f8810f0cde19ac319807500fa19ec08e8655068a199c30e867d09c608d42fa82410f35043e319866b0cf60b8c32a810f0cda202c17c867d01c303841a2c1ed0bdd0be626684e2821f0b8c32a83d3072e043c1a8866b068a19ea087c2e30caa17c4335867b05f20c8c33c8673068e043c1fd8666868b19e4271834701c10b8e335811d053a0b8c271429d872e0f82070c61d0ccd029e33585f10c121954053829d0689029e33580c50be207dc1c68677014e123c33e84c701b203841188666853b0a7433c420d844608321fdc61d0cf90fce0ca866887d70c3408743e18c6617c41fd83d3114219ba1d2c8770ad211c418684d286bf088c33240d9818a0364418892f0c6503662f8858701b219dc402867881b303640848345823e002a1a0c67b03e608360ca8664826f0ddc06880cd0cce195448b8669098e15042278932801719b409b866b041a0d7c005839711ca01f42f88341068a25bc1f0867305f2043c33c434591ca0fcc1a2400b86be002c33543458cf217c41a2866e86bf18cc3358655112217d2106c66d026e083433e863306af19ac32a82e391c617d2106c8e50cde042433585210cd608341d882e3064a0a1c178818912410b8e339830105c508361cb896f07c20be4084820d0a420b8e171800b801618c2171c08708520d7c171420d801619c2087c23508e204e4043810e826f04dc336411781fa1a041258377041a045a1a7c08d12c904de304867911ca04da0f8c841024d04de03e866b08ce19bc31985f100ea223c23081370efa07ac0f886670cca065409a41378ae2057c0a9815d0f061de43b68127108204da1a2c31711ad0d06472866f00fa227c2f842978aa215641d2847681bb0e2c06e427b84a20d02134c087060e0a0c06289090b8d097649b895284b30e2c02589068387056c0e141739106228a09fc10b0b0e0d5c1f541358cd204ae10d86328253168417240998cfa094432a4063844618ca02fc393110d00be2bd8506802705c402f87ad0026055c3dc401380c61eec017828f00be1eb422f815902a21dbc3d88019006a026400981bf037a0694134409980be1eb40ad87bf02a21ec421b80630f7605643b787c3036a05cc25a869880c7017c3d6806302b21dba031c1290f72017c3d68031086204fc0d2802f051e018c3e181bf037a1e9c3db801501b602640a887b1006a0962094c05f02ae1eb2031c05f0f5a018c0a887b080c7105c02f87ad005e0a3c01a80630f4e005406d804d0a0a15f40ad87bf096a20fa056c0990255018e20b805f0f5a00c4218813f005e0a3c0dd87b7039a056c3df84b5086e04d4422402f80be1eb422f80630ede056c0a881570f7e1ec43dc8411086e04a43dd84310062097409f833d034a00bc3e184b5015a06ec3db81cd092625f417685a4815b00c4218813f005e1f0c25a825d04f60f541a787a701b6188c14b87bd059e1572017c1a5006210c412e833d005e06f43d387b7002a036c04c80ad02561432094c05f0f5a056c3df81510f6210dc031876f006a055c3dc8019052a04a40d281730f8606fc0de82698f4e1edc06d809904b3013409584fe82e7069414a8411096a09ac22387a70b2a06ec2bf84910f6d04a622f805f0f5a018c0ab815b0f7e1dbc14a87b900261f0c0da84b50d15018e02f81590f59017e22f861a80b302644c0402580c601e2009c1bf085e254c02c801100620094134861702b605440ab80130f821ea43f085c90fd20d143d9812900be096421b8035009a13fc17684ed12fa02640e483fd0f8d004e0b987a70f761efc3dc87b1052a004c06d80350aaa141402642698eea1e143bf876d02b605440ab84190f061de43be8295086e00d406d804d0a0214142a9857d04d2118c222455d8aba1dec0b887848c3705dc0b687c08c2f1dc40b9876e8c2705bc0ba87ac8c23111c4ad804c826b04d4223460d82de1f122e4c7e9052a1f822aec17902de1f02295c7eb096a1f4a14ec0c5071a07dc221831d00960a742e34527809607dc18e844304ae152c2ae889505370a6c2e3445b8112116a291c0c708b104e629585c90a4e15bc043847102710d6e2e0852309860d6c434460583ee19721d5c1230242033402e437b87560dea2b9c93512e90d0e052834289bb13742b94107879a02940834603879e01d43e745bd816612fa188c0cd048e017213cc28f04ca0c443c082790fbd015602a80ea877b03140fb85bc85cb03f4263824b04210b8e15682e505c50dd6129808d09c20ef41e082f706ea046a2f7c0f30c150856098812f0429068619c81a08a4314842f7460187c6262a2f6c40511d914f64cb86da8a43002c2f644b98bea19aa07dc0fb022509ae00a8413052a0cfc13584b9088d0d761ae84ce83570f4c0d543138626)))) (q (q (ReplayFast.packedGroup 6 0x6b61128000834b09c44b141a18a3621ec12b406b898e03f41f2824b120601ac13e418f83da210a0bac87303d621520b9c90b0742155a0aec5db0b9a086c2ef41538cbe1a22083c0f3018a05cc083400d81120aa2003c00d000e01e2093c479095a1502087c0c5070e043a02cc0c9055d00ce253843503de10b404f8285006613cc27b84f50a66016409381d2814b029428a88a282931624173406b86de01aa02ac1ff00a9050e0ac82cd1072056c1534141892e222a092c4250846221a071c11d0fe50186030846681770cec0d040ad848e022a00bc017057e1d8a00dc01b0ec901363928769067e1d7a00dc769096a1d5a00cc12f06720cdc22b842b081d005e15d82bc802b0cd41b68365054a0a9c167850e8023005c37e80110e7e00640df8721002a05440ab815b0e821d1c3a68035086e006c3a5829504e613fc1768147039207341fe8744803700d4008873f037e1c8400a8335107216ec14781a5037a09cc05687448033005c008873f066a0db41b28753003605440ab815b0e821d1c3a68413096a00642878839054e0b34167874f0e0e00760bc800080331d3421b86fd006a004439f836d06ca1d2c1528019052a111c2c9859705da140c0a3804d03ce073434581bb0e89006e008873f0036055c3a3401b802e1bf4390801500221cfc19a80db02a2056c3a0874d006a10dc20984b504d61d2c41c828f0c21005e00881590e7d0046008874702a61d040af874d01761bf400e841d002e006c0f88124817700440ae874681730a54159401d8ea6007419a85ec803b0be4000401b80221d1c19a81a5035a06e43a2872109aa07f405d401180221d040c183bb0772084419c833b003605240d1401b8e9209540f1836f06e21d140ee820503961a72008c1b1002214b4176852f01c500460088335083e106c3a5874f04fe1c1c0ba801a802304940088017003a1bf439080b90e59038e0a081e307760ee419c833b06de0dc4071821103c21d240d181cf0e8a050c1028403031d038e0c281870e3621c43a840b9866a0cec07180b885f305dc0b6874e815b02b427f42bf857e1d7215ec2bd0ebd0b8e36582650da50ad611a83548567006420a42af8792168a06fc38d01bd0a8e02784ee835f0e041a14059835e0162150c48709350a7618b819885370e0c1a541a9846a06a2087c3c9021d0a463058257073e15344428940829f053c0f0427381b60132136c3290f220cb2073c39900ae039a12fc47d06e90966129847d011a13741ba84d90bed046e23e80cd04a602341ba811b04a30dcc44942378b9e178c11285d684470e5c08f420f80e6024a106c4a7018e15ea0ecc18b05c904e6186813882cf0eac4b2413f88e212a42674137879203cc185808706a60e6c09f413583d6171a099c2511092035c2f9412b82660a82087c4c5125d03861e9835081b3031412c40a788a6222204cc0b7116901c6184847106f501b611983a51185018e25381ed10de209c2944049854e0a8c138825e808f012c221831d10de16c42d9882500fe0a6a000c66b0002199c0958669041a18ca020c3bf05ad002e06b8022800317c4000865500e21824063867b03de029c3348917046e149406c88950b8d000600080630cc9000633d80710c12002c33b838707ae17c406385d50ba2129c0f788970cda01b433a8585072219bc1e38803062a22642c38589097a2004020809d0a8e0124023848d056e098c31980750c06027c16083a1055e00042bd406d80e21824005867703de031c49e8632801717c403886090bae174c33d838d03de19ac00586330132152c10d866901fa19e42e1866d04ae0e5412382330cfa131c172820f0b4205ac0cd83f907ea179c33983d9021e0384140806d0cea24341e68513103a11242b6834280db0cd4036410f80e2182419983310cea01b62c2806c81c301c4304867b03de0e3425380c706c615ec27e85a9114625c430a82910ce9026603886090cf607bc06388950b8e228c3368675072a0f4422c400b80e2182433d85f10016170c33c40718cd60264333807101c219dc30781350cfa161c43b8873074e236c3348569021e195406685d70ba6091c02e86330102023411186730cca0c0c04d866d0b7a022209ac10f0caa04d412580fd098e038410884eb0b41026607086770cd6043c32a867b068a04dc12180990ace19a209bc0710cf6038433b860f0b12207431988c70cca07ec0ec84b8821f038433b80710be2183c2c381370cce043c33981670abe11ac335822d046a19a4414867c821f04dc33380e10cee01c40878669078a112c1fd410f826e043c33341378c6601c407086770c1e161c418829c821f01c407086770c1e16442a7866b03aa19f411a834104ad01c62f880e10cee0be432a80710cde0c541738587021e19cc21d8632821f038417c812100e219bc07086770be20be432a82e70cea161c09b867d11ee199c0878632826f0be432a813701e618ca09bc5f105f21954070867700e219bc1738587106219d41c982e30cda0a1c19a86010cce11f406483c7026e239c2c4885d0bae174c085808105ee0ad431983b1115222e4139890480e319d4171866d12d218cc05b866512720be432a867505c619b431980f301c219dc1e48969016202d404e83d504da17c42eb85d3068a0fbc29a858700e220c42b482b3064219e43398167010e) (q (ReplayFast.packedGroup 6 0x5640a887370df602e4395401f807a05b400f8010807b05dc009c03d00261ce200fc07d05a20cd413f82b907760ee41db83af00ce06040bd88c90df6166439887290e76007c39541778e7205dc39443098f3e12d43d043078e621c7c19f873c801f0dc41b6833b001d05b60b68728850b0a143c981790ff10a160b8816f0f3d08f611e8634844f08cc12b85490a9a21dc442895110e5024e3f681770f5d0076049801d08fd08861e38312815b0c1c05641a1844e0882077c1ff0341030606080ee826304c4244828480930e5402441e183c20bfe0d682fe83c3088431b404383c2190a007c043001d0c0e0dd84f8860301a449d42ff844e1a22111c35104460f7a17ec4bb0c3d09160f285ea82a71a7c0a982450c810ade15b821280130d9400442fb88fa09f217cc28f0a810bae124827c85c30e1c2bb42d98c9606b436a42378856114210fc21f046d0a760d680710da908de32082190c7d03ee14e80870a0e2312074c53f04662572057c00300f20adc0338210811303340ff805501d202f4057808901f6003a0b3c23702cd024611b809080a308dc0284049846e012205ac2370169079e11b81e6811708dc04542cf846e226a144c23705110ade11b8834854308dc239428f846e22a2142c237081d003e11b800e8073102401c40b1846e02c2110c2210c8109f6275827c81df03bc2e585d9044e0002135c23d0d11076616880e0833b1ad435882650d65065e1df83b5064e0b62095c12b0001059e12080f90339053623d828e8233179c08c83f9059d03be0d685cc81db0fe419740dd8c261dda02fc3d500bd02f602780ec8163131c41a8210815b021c05e40a3818a0372048c39307e201544bc407187ce01c417681d902cd01c604881ad0bca01c2048c2ed099a01c4123825a80e306b436e81e5014603341f281ad00e20e4c17680fd06220a14040823701620af436884d70616161c2c485910ad2151c28580ad01de1b2c4b486cd00ea0bf430180910502098c02282eb054a0a8415b40ef866a09ac18180ef0d9902b605680a281df0aac1ea83a909920f0a038c0a301de06b403886d880af06b435b405180ae065c066824d029a022422d837300a210320f2c1ad0bf9034e0d685de818304c446740a381a60be40f282e105e6028c1f381ad01810be61f3812305c221b40d6824485c3034c17041d786d212ac0eb427b8b0622f2060c21d0182163c061827b0d390b860d6868883c306b436540df835a1b3206ac1ad0d45034e1f382ed04f603541b5824701a60654179858d0b1622542b083c9035a1b642f182bd0d4615cc48680df0cfe12340dc809d0d96222c0f082e085e706b430f42ed835a0b9e335821f835a087c35b427184e21502170c3b30511040e1e084f080cb019408141e586c20792019c03301bd05360fd814c83cf0c840f34279857209e20e9c31d03a5050e0a1850e811308dc04442db899624c202bc39900ad0ad6187800c821b08d42a482b5106221dc1cf839d02190b5e36e81ad0ca501c635b8311050a020436980710da107861c881e0859f094c23e808d09b9036636585fd01b2187a059c24912e5015e0fd80d10166015c07542bf898618fa14bc3dd0192129c3ff8916817b0a0c1c483dd0192129c14b80bc857b19440d686da8577191c0d686d085671b640d6864e855b19840d6862e83530b6c0d440d98db61b4406c866084d303cc04384771066083a06cc283060e0f641c680c5010e09a406c80bd09660a5a0f7c2ad08e207ba11dc5f9035a17a20f4c397124507960f481e4827304e440341a98352198c352423984721b720e3c335038d08e611d8660835306a411c865885630c340fa42af861a16ba149c0c5070e23a20a2c6d7035a1932081c007020500261b880ea8007000c0048078807b019c49d403b807600f2020c3b50081044e24e8432806b0474089401f883e007c01a82930b3a0512089c0cd022508ee11d82350d6d0aa6327800108c61912153c407107509760d683cf0d990776156847105fe0f6c1d6856b0b820d7417041c783f207720b9c3930b76097402f414f8db2118c3664021864a0a1c13080210f390456182838b095211c4141817281f312c40a740d381a603e408a40e78166039a0cbc0af032e20220d0c0b3038d02b607e80cd046e026c056839300a9009e03e83d5004d014e0f681a08093112419380530091038e1e984e301c5044e08980e2853b0c0421d4267837a099a13cc33d04f10a2612d8288841b0e34106429984760d6a06cc30701b1012e0258307012d0496092844c84d70ab414c41d989d60764135429184620a4214cc2fb11dd09d61058959042108962458215844a15020bac23302e902d607e8247042a022a058c0b1016a02220f0c275056d07762298464829b033412681dd03c2065c0a6845a84c30a64130428f864621aa142c08d062109ee07e8247022909de13b82d684e70474471405581660152138c0fd0496131c0c08210835f0f344518865035d0036129895f046e003208cc25304be02341bb811884df13ac26f426b849609f2112c23710fd044e1da8112843713a403e878683e313ac13d41678496059a0f7c29d0aca0b0a0f3c2b1050e09bc23941d3871a012c45740ed819e03b20a4c85d0291073e179832a8397023447840dd814603720d0c385034106e632481b18da6) (ReplayFast.packedGroup 6 0x47c0398083006f00dc03e84670f09020e084811f035a06ac47280d880f301e408f8083010b06b4032408385ca092c018837702fe017203cc117055900ce0918117055a06b430f824500e606b410184cd0bc2177436a82bd070e03140d6842707da0a4c466809f0142161c2c58083010a0b4c4558561112a1514019823e8077033c01d80ea80e30da4492406f89861ada02fc0090601016636a82b3063e190403882ad00be0aec043805900be0aec15986410daa01c4156813708e20b5c235807880bf1b54159831f0c8201c415683c900de1b2c2c0858b0ac2225404486a300be187c08780a304521a2404581930471022e23e84af04dd022636a8641079201bc36585810b0e20c403882ad01e6201c406891705ae08a417d86b680bf017c23e8079895e093c137405f81a21b2c15986410daa01c409082ad07920b5c27388d90fce1adc1978241057a129443783e903c6123429580f9105e017c0ca853c80df1b54159831f0c8201c41568121079201bc30f807905ae14e449f86a280f301bc30f82870daa0acc18f864100e20ab423e807905ee020430e805980b21a8a03cc43d0d9a01bc30f86d502920ec421e86cd0c821b5403882ad01e622e404e80790d1202a410e86d30d6e075c2a140798c821b540388121130d01be36a82b3063e190403882ad021e169c1148587106223ac04088130d9a01d4037847d09d61372037c0710242086a032c68903420002030c2cf011501361688466807b0ddc1b488c911fe03aa018c24904b6049c2a08475006208940988181041500de0a781ad055100c6430899307f20fdc1fa82490a8211d426383e304e2060409e811f042207fc1dd83bf006207e40308947038100c610883bf04b604ac03e8277015d00b62fd86cf061a0512012c11d072e022200fc09b03fe02f4187828880370a1400d82bd003e05e40b787fa803f0c240b88796803712d415e4019825e05ac17c4017802e05e40b8878e802f1fdc0b78798802b0054094821e802b01f41e98015058e0c8c40580170302061c00c84c7043d00661f184db11ea0da41bb836f095609b403483c300f2047c032805504e9005e100821e802b01f41e980e107be0da41b58397023e094c26f810309b5004606985cc801305b4004800f843e0002004c0010012007c004801702b2006c19a8015107204b41dd83b90052259c0a88025001e019c10981bd060d002609683b9001200440148187015d004600481810021002600b836d06de002401480110032056c41640118036005c000842b066a005441c83bb07720ce40088213093e05bc38880370e0100260ab801702b2006c004812d07760ee41b6836f06ca056c0a8843f003208440c2803d024601f408f81d905ca138a00dc0170036000427c81bb005a0eec1dc870f0426087a00dc01702a200b40ac812d006200f40c4812d002e05640168151006200f40c2836f002e00040a88371025a00b400d80310022055c27c81bb03be0ee4270804d07760cec1b8808b035101361b6836f06e20d940b7870c807b0eec1db803c806305440ad836d06de00640c0843e803713e40dd83bb07721ae44c24017866a0cec00b801b006100f6037800e8063005c19a8015107201340de80b9006200040b8803d0021013619d8339002e067c05d8157025a0eec1b8804d085e059a026c08f04d500de19f87168063005c19a801510720ce4018804d085e127a018c3350676006e01681bb017d005e05a875502ae1d5c19a801510721d7c1db83af00620b741b78371002e00440bd81df0e86073400d810506f218e200dc17b0e86055c3ab8001037e006c0e6818102fe1d9c38e8439006e051c298853b034e05f4102875a802f1d540ab87570e2a0cd400a88390ebe0edc1d782dd07760ee41b68163040e084c0ce82550ed61d6c39c80ed030a005c17887630d761afc18286c0816b0544000836f06e2055c0ef83b7075e0cd400a883900620b7405a80cb01b607340bc8335002a20e438886a904ca1a9a06dc1790e15032e0bc8708816b05e438240318062000401e8011016a06fc0b8815702b600f400881b50ea902d601e801102b6055c19a80151072056400480b50ebe1d5c39287550eca1bfc14a80db040e186205ac171000100f6014812d02f6019c0bf8159001d00c61dd83b91305006e38b81790ed1005600a803d066a10c419c8498802b055c00d815b0062000405a801102b200540bb40b586de0dc4065403186da0cd41b281430079006e00d84d503760cec19c81a306e212fc0d8803d00620ee419d83710e5e02d408f41b1857a16ac17e401b807a0cd41b6836f06e20d940d885bb0286070c0a887570eaa006c0ef81b30e8506d600d82070d8d06c60d88001007a16ec0bc81c302b2005438541b1807a0dbc1b880010b76070c0ac8151002a077c0bc87170e121c4c0d887048367073435741b1839a12d4357417782e205bc38a416d866a06e2082c715020a1c9205cc001017205b4026817702f21c5a0b6c3350c9102e605c816d02ef01340bc8701067e1c420b6c335036102e639381050e2d023e047872703661d62047c1b5036e1c8a01ec15b06da0d940ac82a4803f0cd41b683650e0605e40b787390022050c0ac817f0df61c64047815b0df61cc41b683650e6e0a9414a823a80270cd403e82b9003e004c13f873102b6))) (q (ReplayFast.packedGroup 6 0x1a7c04a80450fe9009e00d81cb055a19041de82bc803f190400c82d70036004c325801d03960ab411a801f004b090427187dc803f006c1cb81ab0c8a03441ed86410c7e0afc07b84d1053215d434f81fb013202ac324809d13220df4155880f0085007616b801b0c82004431e801d055a0d3c31f82bf042e05d411e80250c0d0076320863d031e0af200cc0130c960acc15e86410036046423e82ad03a2191418b80190c7e20a4124863d0462018c3ea83250085006632080f70a3a181c30e87f10c79004e32083e70032004c00a82ad08fa007c1598641003a00cc31e401d802611f4414800e80270acc00c8013063e0f9c320801b05ae13a43f382550fba061c0c2818302fa1fbc3d287b50f8a11bc23681650796013401540138086156c2c8854f07060f9c3208257003a0b5c0168013044e0ab42db863c803b190400a82ad052208b431e81d50c7d006629b82b30c82191400e860700320b5c01d82210b22153c18f864104ae00a431e8231004e0ab2014c60707ce190425785b70a860ab4014863e8033181c1c383e70c82006431e803b002616dc156403b83ee0af200ec2b30c8a08842c8854f0b12151c1e3831f07ce190400d801d05ae13a43f3802d04aa1f740c38183030a05f43f781cf0f6a1e943e2846f08da0aac1618164805b006c3208257002608a411782ad080218fa00ec5910a9e161c41883e70c82046c23e82ad003a095c00fc229045a09f431f401d83c6016c08d82ad00361904205881f0a86030c434863e80370acc15e801d05ae190400f863d0466006c01682ad023a0914029864a805b007c31e801d05ae063c320401f803e010c00d801d05ae190415e8245005a0ab408e864b09ca0c6c2b3863f048607f43fe803b00f60aea01dc2df065900b6320801d05ae0af400f80430566110c41581f3047a065431f82190001007e1228641003a007c15682d70036048427182b310160fac32282bb062e0c9413081fd030a1ff200fc01b0c82004402888510479007600d801d0c3a18f200ec01d0c96006c32082b3003e0ab4122802d0c7e08ac019c053057900b6129831105ca062c13e401f803a192c0168640803b006c320811d048a0ab415e8231019207b4159825700c6152402188310562044424182ba8037003c01982ad003a18f4303864101fa00ec16b8175003e006a01dc0fd098e00ec17240338212047a00ec01d023d008e0f08000803b008c45e80fd048a020403d858305760b5c1598471055e0c34283859b0039008e3208033023e035c011869e8067190431f82d70c0e181415e401784ba00cc0d68123057a047c00a8395048a0fe41fa805701ea0bcc0ae80df01aa0bf403a8317018e029436985230a3e158c45c809d11160d340a0849504c6205c16086d10556005a019c033000100ee129817f030217da01cc4e3101500b627d82bc805718343c340178542248200ac017002a00ac30f811d00ca004415a400b80161a8a015c0170db61b64021802b01ae1a8c33f85b300fe255c2fe402b802e1b6c02186d900ca17f42e180230d45005e01681ad002e00ac31e402d80860af40d68015005a06b415e80170456010c10181530c9e17ac29386070b9a0ad2016c11d0bd6181c2e182b28057080c0058152802b010c00a81ad057a13ac16c82b3063200ac31e81f1026611ac040829b0b0e15a42508027057500ae2538038802f00ec01680fd00560af40d680430c9617ac00b827b0c79005e0d682730c0e005c28b882502320aec0e982b2807700b401582bd035a010c1f382b309d622cc481863d094600e60f685b8805b00ac0d6863e80571adc320800380060002013c08d004d00a611682e0804f097c12c847d04a1007e260818c803708cc0f580c701d100660f58226802f031c09a4015853a1902009c235021a095a004c28b0299001e07e8247042100161868268800700cc009839700060bfc04d84c7049206040bf854106ee0dcc02a82a30511000e001803300260e5c26383e3000a0f44003812b03f200e415381c70492187410a80ff020209d41bb8090800f0f440b980b700290016001803300260e5c002812b0012056c0ab8017000e006a00ac15702b20e5c07580e506ee00c2003c12d098e0f8c202849d085e099c0df813b051e00ec15b40058bda0bfc001803300260e5c0d683e303fe03bc24580c1000a098c1ff82cd05920f4c0aa828d037200c40f3805b00e20ddc1b780eb02b6029c04e878b01e200b41bf857900e617f2002c03303fe0304077800300260e5c2638249024e119c05882110416033c0a5804f032e03ac210830302c1000e0198013072e131c1f18007000601f4013801f002a0924144861d07f200ac002821100820a9c2f680ef04e90016003801300fa09242638003051200ac00283e300660e5c01383d300be06042a0801906ee0dbc01e80550052057c089402980ce23fc1f184c7002600cc1cb802700fa0f4c02f82cb0bda08240e282fe803f00cc0098397098e092400f82fe802701e40018007007e048400984c704920a2401484eb0125004e03c807d007e04840098033098e0f8c16a894700d2232437a4079807e0484041807901ba08dc17540838aba01e60c082ea807f00cc139829c806701e401981ad01060dac1c781b903ca01cc30f8065057a041c01f84ba8107079403c80330212) (q (ReplayFast.packedGroup 5 0x1602c8244800709140048003055a004c0d6800b0d460324159800d087a0aec002866a801b004c0d686cd00ea002400182ad00161a8c06480f308520c5c15d847d1022020428c810a8013004c0d6800b0d46000c15682bd008602b415d8009001a003c1fc80b305cd003e00981ad0d9a01d4007400d802606b400486cd00ea010c006846904f21b4a006c013035a0024366825d0006002c35182ad057a010c05682bb08fa0acc00682ef05ea0aac04080770001003600981ad00ca0dcc01882e68013004c0d6800300161a8c15682bd008602b415d847d0566110c18e838900ca0f4c004832310d607441b38373050200c435b829706661d8409281b8801712bc0098003035a002c00682bb0a860b9a006c013035a0b7c30e80d88017004c0d68003055a019422e82bb0016239424282e68017004c0d680fb0d99000e00981ad00ca002c00681c9002a0af400981ad00ca187c17e800300220acc3668075002e003e01b80008007004c0d6861f018e072415e82fd002a202c366800f0da6029407a80030d6d003e00a880b07a201ac0074011818e0e5400981ad064e16143698333121a06bc28884fd04c616d4216844105d20a7c15d828107b20832006c015002606b40328011023a0334073800c800f004c00c808500260b5c12281ad0d4604e4156830d000e1adc03780f511b617142b7801b01c60b5c00981ad0c3e045401c8042803711c40d6825d0d9a16b41ac81dc800f004c0d686a30002004c0d682d7048a04e4156887d0c3e091c186847100e6006c00384c1027e04542e280430a12167c1ca820f012e06642408081008a1b34220805d064e238200dc013048a04e41568247003605fc350401b82d2004c1228073035a04e4156887d0c3e031c12380fd09520c34238801100c2006c09f81150b8a010c284859f041e025c0cc8481010201143668441034a017200dc0fd048e05a40088013048a01cc16d81ad10fa187c1ec839d074613040f785ff0d9a066c02480430506012c1c5802e8033004c00f82ec8027091400c82d700260aec1598641003618f403681ed0579006e00982bb0566190400c82d707d60ab4238801b10da18fc117824d11e206243ec401980320ab400d8117001d006600982bb0566091418680190c7a12bc15e801d0c9613ac0c884550b0d007615e8013057619041598245061a006431e801d045a18fc00fc19500450076043801b0c8207d42a4850704ae02540f181f7008a07a430340198c8208c40fa85490a520af2009c2450566006c32080130c96006416b801d03960ab411a80270c0e0e5c00f81ab0102191418b80250c82006c31f84d10a0e) (ReplayFast.packedGroup 3 0x566004c0d680050daa000c16b82bd094a138c1228007057600040468261006a010c30f804705fa01ec1734001802606b400286d50006001c15d84e300020f4c19182228003004c15680f3035a091400286d50006001c15d84e305ae0af425286cd062e01d400480430712110c005800104c625544c6809d091a22e40ed84b68003004c0d680050daa000c271800705760914366831700ea002415e804308860974000400b857a004c0d680050daa000c271800705760914366831700ea0024021844304ba0b8c000c2c5000100261ca8020800b004c0d683e70009000e0018013035a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14265 : (runProg 6 (evenMask 217) (s14265,get4 s14265 0) p14265).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 51] [40] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  intro h16 h30 h62 h64 h78 h84 h87 h88 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u86 := (R u88 (R u87 (R u84 Z1228 84) 87) 88)
  have u96 := (R u88 (R u87 (R u84 Z1232 84) 87) 88)
  have u72 := (R u88 (R u87 (R u84 Z1233 84) 87) 88)
  have u120 := (R u88 (R u87 (R u84 Z1234 84) 87) 88)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s14265 := ⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z1462 u96 96) u124 124),Z2485,(R (R (R Z4892 u62 62) u72 72) u126 126)⟩,⟨Z300,Z1784,(R (R Z2865 u24 24) u64 64),(R Z5595 u124 124)⟩,⟨(R u109 Z664 109),Z2053,Z3352,Z6034⟩,⟨(R u88 (R u87 Z1178 87) 88),(R u43 Z2246 43),Z3724,(R Z6926 u16 16)⟩⟩,⟨⟨(R u65 Z62 65),(R u30 Z1530 30),(R u113 Z2549 113),Z5023⟩,⟨Z470,Z1885,(R (R Z2998 u124 124) u126 126),(R (R Z5669 u96 96) u124 124)⟩,⟨(R (R (R Z827 u72 72) u78 78) u96 96),Z2076,Z3460,Z6182⟩,⟨Z1305,(R u45 Z2306 45),Z3830,Z7032⟩⟩,⟨⟨(R u65 Z130 65),(R u87 Z1609 87),Z2628,(R (R (R (R Z5155 u62 62) u78 78) u96 96) u126 126)⟩,⟨(R Z511 u78 78),Z1965,Z3105,(R Z5728 u120 120)⟩,⟨Z936,Z2176,Z3575,Z6350⟩,⟨(R Z1354 u94 94),(R u109 Z2327 109),Z3882,(R Z7328 u16 16)⟩⟩,⟨⟨(R u1 Z206 1),(R u113 (R u65 Z1723 65) 113),Z2746,(R (R (R Z5275 u62 62) u96 96) u126 126)⟩,⟨(R Z590 u16 16),Z2017,Z3263,(R (R Z5805 u62 62) u126 126)⟩,⟨(R u84 Z1039 84),(R u43 Z2224 43),Z3672,Z6653⟩,⟨Z1411,(R u109 (R u107 Z2419 107) 109),(R (R (R Z4583 u62 62) u96 96) u126 126),(R Z7379 u16 16)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z1509,(R u113 Z2510 113),(R (R (R Z4964 u62 62) u86 86) u126 126)⟩,⟨(R u87 Z340 87),(R u107 Z1819 107),(R u113 Z2928 113),(R (R (R Z5615 u62 62) u96 96) u126 126)⟩,⟨Z724,Z2057,Z3395,Z6058⟩,⟨(R u88 (R u87 Z1184 87) 88),(R u43 Z2250 43),Z3759,Z6933⟩⟩,⟨⟨(R u65 Z67 65),Z1572,(R u113 Z2554 113),(R (R Z5045 u62 62) u126 126)⟩,⟨Z478,Z1889,(R u43 Z3018 43),(R (R Z5685 u62 62) u126 126)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z2098 u72 72) u120 120),Z3465,(R Z6234 u16 16)⟩,⟨(R u30 Z1313 30),(R u45 Z2310 45),Z3858,(R Z7184 u16 16)⟩⟩,⟨⟨Z152,(R u87 Z1613 87),(R u84 Z2664 84),(R (R (R Z5181 u62 62) u78 78) u126 126)⟩,⟨(R u43 Z531 43),Z1975,(R u109 Z3150 109),(R (R Z5752 u62 62) u126 126)⟩,⟨(R u87 (R u84 Z967 84) 87),Z2201,Z3614,Z6418⟩,⟨Z1360,(R u45 Z2333 45),Z3886,(R (R Z7352 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z227 65),Z1754,(R (R (R Z2786 u86 86) u120 120) u126 126),(R (R (R Z5462 u62 62) u86 86) u126 126)⟩,⟨Z614,Z2022,(R (R (R Z3315 u96 96) u120 120) u124 124),(R (R Z5826 u62 62) u126 126)⟩,⟨(R u87 Z1082 87),(R u107 Z2229 107),Z3680,Z6694⟩,⟨Z1417,(R Z2456 u64 64),(R (R Z4759 u72 72) u78 78),(R Z7388 u16 16)⟩⟩⟩,⟨⟨⟨Z35,(R Z1516 u94 94),(R u49 Z2523 49),(R (R Z4989 u62 62) u126 126)⟩,⟨(R Z375 u16 16),Z1849,(R Z2968 u62 62),(R (R Z5636 u62 62) u126 126)⟩,⟨(R Z749 u16 16),Z2062,Z3432,Z6074⟩,⟨Z1278,(R u107 Z2270 107),Z3764,Z6965⟩⟩,⟨⟨(R u65 Z71 65),Z1578,(R u113 Z2558 113),(R (R (R Z5099 u78 78) u86 86) u124 124)⟩,⟨Z489,(R u109 Z1918 109),(R u107 Z3045 107),(R Z5708 u96 96)⟩,⟨(R u113 (R u65 Z876 65) 113),Z2102,Z3500,(R Z6266 u16 16)⟩,⟨(R u30 Z1318 30),(R u109 Z2315 109),Z3862,(R Z7307 u16 16)⟩⟩,⟨⟨Z176,Z1617,(R u113 Z2708 113),(R (R (R (R Z5190 u62 62) u78 78) u124 124) u126 126)⟩,⟨(R u107 Z548 107),Z1985,(R Z3234 u64 64),(R (R (R Z5772 u62 62) u96 96) u126 126)⟩,⟨(R u88 (R u84 Z1016 84) 88),Z2205,Z3620,Z6438⟩,⟨Z1383,(R u109 Z2356 109),(R (R (R Z4361 u62 62) u86 86) u126 126),(R Z7360 u16 16)⟩⟩,⟨⟨Z247,Z1770,Z2795,(R (R Z5491 u86 86) u124 124)⟩,⟨Z618,Z2044,Z3320,(R (R Z5841 u62 62) u126 126)⟩,⟨(R u30 Z1104 30),(R u107 Z2234 107),Z3686,(R Z6775 u16 16)⟩,⟨Z1425,(R (R Z2460 u16 16) u64 64),(R (R (R (R Z4811 u62 62) u72 72) u86 86) u126 126),(R (R Z7397 u16 16) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u30 Z1521 30),(R u49 Z2528 49),Z5003⟩,⟨(R u1 Z414 1),Z1858,(R (R Z2993 u124 124) u126 126),(R (R (R Z5650 u62 62) u124 124) u126 126)⟩,⟨Z775,Z2066,Z3437,(R Z6106 u16 16)⟩,⟨Z1286,(R u107 Z2277 107),Z3800,Z6997⟩⟩,⟨⟨(R u1 Z104 1),Z1585,(R u49 Z2588 49),(R Z5129 u78 78)⟩,⟨(R Z507 u78 78),Z1943,(R Z3074 u64 64),(R Z5716 u96 96)⟩,⟨(R Z907 u20 20),(R u109 (R u107 Z2140 107) 109),Z3553,(R Z6278 u16 16)⟩,⟨Z1327,(R u109 Z2323 109),Z3868,(R Z7322 u16 16)⟩⟩,⟨⟨(R u84 Z183 84),(R u49 (R u1 Z1688 1) 49),(R u113 Z2718 113),(R Z5248 u96 96)⟩,⟨Z565,Z1991,Z3238,(R (R (R (R Z5784 u62 62) u96 96) u120 120) u126 126)⟩,⟨(R u88 (R u84 Z1027 84) 88),(R u43 Z2216 43),Z3651,Z6562⟩,⟨Z1407,(R u45 (R u43 Z2393 43) 45),(R Z4430 u96 96),(R Z7374 u16 16)⟩⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),Z1779,(R u87 Z2831 87),(R (R (R (R Z5504 u62 62) u86 86) u120 120) u126 126)⟩,⟨(R u109 Z657 109),Z2049,Z3327,(R (R Z5862 u62 62) u126 126)⟩,⟨(R u30 Z1115 30),(R u107 Z2241 107),Z3710,(R Z6918 u16 16)⟩,⟨(R u84 Z1441 84),Z2481,(R (R Z4859 u72 72) u96 96),Z7623⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1466,(R u49 Z2496 49),(R (R (R (R Z4899 u62 62) u72 72) u120 120) u126 126)⟩,⟨Z302,(R u43 Z1789 43),(R (R Z2866 u24 24) u64 64),(R (R Z5596 u62 62) u126 126)⟩,⟨(R Z665 u78 78),Z2054,Z3357,(R Z6038 u16 16)⟩,⟨(R u88 (R u87 Z1179 87) 88),(R u43 Z2247 43),Z3735,(R Z6927 u16 16)⟩⟩,⟨⟨(R u65 Z63 65),(R u30 Z1531 30),(R u113 Z2550 113),(R Z5026 u124 124)⟩,⟨Z471,Z1886,Z2999,(R (R (R Z5670 u62 62) u96 96) u126 126)⟩,⟨(R (R (R Z829 u72 72) u78 78) u96 96),Z2077,Z3462,Z6194⟩,⟨Z1306,(R u45 Z2307 45),Z3831,(R Z7058 u16 16)⟩⟩,⟨⟨Z139,Z1610,Z2645,(R (R (R Z5163 u62 62) u78 78) u126 126)⟩,⟨Z512,Z1967,(R u45 Z3121 45),(R (R Z5730 u62 62) u126 126)⟩,⟨(R (R Z958 u20 20) u23 23),Z2177,Z3578,Z6386⟩,⟨(R Z1355 u94 94),(R u109 Z2328 109),Z3883,(R Z7330 u16 16)⟩⟩,⟨⟨(R u65 Z221 65),Z1731,Z2750,(R Z5276 u96 96)⟩,⟨Z602,Z2018,(R (R (R (R Z3312 u96 96) u120 120) u124 124) u126 126),(R (R Z5809 u62 62) u126 126)⟩,⟨Z1042,(R u43 Z2225 43),Z3674,Z6658⟩,⟨Z1413,(R u109 (R u107 Z2420 107) 109),(R (R (R Z4584 u62 62) u96 96) u126 126),(R Z7383 u16 16)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1513 u94 94),(R u113 Z2515 113),Z4979⟩,⟨(R u87 Z343 87),(R u107 Z1827 107),Z2942,(R Z5622 u124 124)⟩,⟨(R Z746 u16 16),Z2058,Z3399,Z6062⟩,⟨(R u87 Z1190 87),(R u43 Z2251 43),Z3760,Z6940⟩⟩,⟨⟨(R u65 Z68 65),Z1573,(R u113 Z2555 113),(R (R (R Z5052 u62 62) u120 120) u126 126)⟩,⟨Z480,Z1890,(R u107 Z3037 107),(R (R Z5696 u62 62) u126 126)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z2099 u72 72) u120 120),Z3467,(R Z6238 u16 16)⟩,⟨(R u30 Z1314 30),(R u45 Z2311 45),Z3859,(R Z7186 u16 16)⟩⟩,⟨⟨Z159,Z1614,(R u84 Z2670 84),(R (R (R Z5185 u62 62) u78 78) u126 126)⟩,⟨(R u107 Z542 107),Z1979,(R u109 Z3151 109),(R (R (R Z5759 u62 62) u96 96) u126 126)⟩,⟨(R u87 (R u84 Z968 84) 87),Z2202,Z3616,Z6422⟩,⟨Z1361,(R u45 Z2334 45),(R (R Z4150 u78 78) u96 96),(R Z7354 u16 16)⟩⟩,⟨⟨(R u65 Z233 65),Z1755,Z2787,(R (R (R (R Z5471 u62 62) u86 86) u96 96) u126 126)⟩,⟨Z615,Z2038,(R (R (R (R Z3316 u96 96) u120 120) u124 124) u126 126),(R (R Z5830 u62 62) u126 126)⟩,⟨(R u87 Z1083 87),(R u107 Z2230 107),Z3682,(R Z6698 u64 64)⟩,⟨Z1419,(R Z2457 u16 16),(R (R (R (R Z4766 u62 62) u72 72) u78 78) u126 126),(R (R Z7391 u16 16) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z1517 u94 94),(R u49 Z2524 49),(R Z4992 u96 96)⟩,⟨(R (R Z377 u16 16) u24 24),Z1850,(R Z2972 u62 62),(R (R Z5641 u62 62) u126 126)⟩,⟨Z772,Z2063,Z3433,Z6082⟩,⟨Z1279,(R u107 Z2272 107),Z3793,Z6966⟩⟩,⟨⟨(R u1 Z89 1),Z1579,Z2574,(R (R (R (R Z5100 u62 62) u78 78) u86 86) u126 126)⟩,⟨Z499,(R u109 Z1925 109),Z3061,(R Z5709 u96 96)⟩,⟨Z883,(R u45 (R u43 Z2103 43) 45),Z3505,(R Z6270 u16 16)⟩,⟨(R u30 Z1319 30),(R u109 Z2316 109),Z3863,(R Z7316 u16 16)⟩⟩,⟨⟨(R u84 Z177 84),(R u87 Z1618 87),(R u113 Z2712 113),(R (R (R Z5192 u62 62) u78 78) u126 126)⟩,⟨(R u107 Z551 107),Z1988,(R Z3235 u64 64),(R (R (R Z5777 u62 62) u96 96) u126 126)⟩,⟨(R u88 (R u84 Z1020 84) 88),(R u43 Z2212 43),Z3633,Z6442⟩,⟨Z1384,(R u109 Z2357 109),(R (R (R Z4362 u62 62) u86 86) u126 126),(R (R Z7361 u16 16) u64 64)⟩⟩,⟨⟨Z261,Z1771,Z2827,(R (R (R Z5492 u62 62) u86 86) u126 126)⟩,⟨(R u45 Z622 45),Z2046,Z3323,(R (R (R Z5848 u62 62) u120 120) u126 126)⟩,⟨Z1105,(R u107 Z2238 107),Z3688,(R Z6777 u16 16)⟩,⟨Z1426,Z2475,(R (R (R Z4836 u62 62) u72 72) u126 126),Z7417⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u30 Z1522 30),(R u49 Z2529 49),(R (R Z5010 u62 62) u126 126)⟩,⟨Z455,Z1862,(R (R Z2994 u124 124) u126 126),(R (R Z5652 u62 62) u126 126)⟩,⟨Z776,Z2067,Z3439,Z6118⟩,⟨Z1287,(R u45 Z2299 45),Z3826,(R Z7015 u64 64)⟩⟩,⟨⟨(R u65 Z116 65),Z1588,(R u49 Z2591 49),(R Z5130 u78 78)⟩,⟨(R Z508 u78 78),Z1956,(R Z3075 u64 64),Z5717⟩,⟨(R u84 Z923 84),(R u109 (R u107 Z2141 107) 109),Z3555,(R Z6282 u16 16)⟩,⟨Z1341,(R u109 Z2324 109),Z3875,(R Z7325 u16 16)⟩⟩,⟨⟨(R u84 Z187 84),(R u49 (R u1 Z1694 1) 49),(R u113 Z2719 113),Z5257⟩,⟨Z579,Z1993,Z3260,(R (R (R (R Z5786 u62 62) u96 96) u124 124) u126 126)⟩,⟨(R u88 (R u84 Z1028 84) 88),(R u43 Z2221 43),Z3653,Z6614⟩,⟨Z1408,(R u45 (R u43 Z2394 43) 45),(R (R Z4546 u62 62) u126 126),(R Z7375 u16 16)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z1780,(R u87 Z2832 87),(R (R (R (R Z5506 u62 62) u86 86) u124 124) u126 126)⟩,⟨(R u109 Z659 109),Z2050,Z3337,(R Z5966 u16 16)⟩,⟨(R u88 (R u87 Z1175 87) 88),(R u43 Z2243 43),Z3716,(R Z6919 u16 16)⟩,⟨Z1442,Z2482,(R (R (R Z4865 u72 72) u96 96) u124 124),Z7628⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u30 Z1467 30),(R u113 Z2507 113),(R (R (R Z4903 u62 62) u72 72) u126 126)⟩,⟨Z305,Z1807,(R u49 Z2902 49),(R (R Z5606 u62 62) u126 126)⟩,⟨(R u30 Z688 30),Z2055,Z3359,Z6046⟩,⟨(R u88 (R u87 Z1182 87) 88),(R u43 Z2248 43),Z3756,(R Z6928 u16 16)⟩⟩,⟨⟨(R u65 Z64 65),(R u30 Z1533 30),(R u113 Z2551 113),(R (R Z5027 u62 62) u126 126)⟩,⟨Z472,Z1887,(R u43 Z3005 43),(R Z5671 u96 96)⟩,⟨(R u49 (R u1 Z840 1) 49),Z2080,Z3463,Z6218⟩,⟨Z1307,(R u45 Z2308 45),Z3842,(R (R Z7067 u16 16) u64 64)⟩⟩,⟨⟨Z141,Z1611,(R Z2651 u20 20),(R (R (R Z5170 u62 62) u78 78) u126 126)⟩,⟨(R u43 Z519 43),Z1969,(R u109 Z3143 109),(R (R Z5741 u62 62) u126 126)⟩,⟨(R (R Z959 u20 20) u23 23),Z2178,Z3608,Z6406⟩,⟨(R Z1358 u94 94),(R u45 Z2330 45),Z3884,(R (R Z7331 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z225 65),Z1742,(R (R (R Z2782 u86 86) u120 120) u126 126),(R (R (R Z5441 u62 62) u86 86) u126 126)⟩,⟨Z612,Z2020,(R (R (R Z3313 u96 96) u124 124) u126 126),(R (R (R Z5812 u62 62) u120 120) u126 126)⟩,⟨(R Z1065 u23 23),(R u107 Z2226 107),Z3677,Z6674⟩,⟨Z1414,(R u109 (R u107 Z2421 107) 109),(R Z4586 u96 96),(R Z7386 u16 16)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1514 u94 94),(R u113 Z2517 113),(R Z4981 u96 96)⟩,⟨(R u87 Z346 87),Z1833,Z2946,(R (R Z5623 u62 62) u126 126)⟩,⟨(R Z747 u16 16),Z2059,Z3412,Z6070⟩,⟨Z1254,(R u43 Z2252 43),Z3762,Z6942⟩⟩,⟨⟨(R u65 Z69 65),Z1575,(R u113 Z2556 113),(R (R Z5056 u62 62) u126 126)⟩,⟨Z483,(R u45 Z1892 45),(R u107 Z3042 107),(R (R (R Z5703 u62 62) u120 120) u126 126)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z2100 u72 72) u120 120),Z3488,(R Z6242 u16 16)⟩,⟨Z1316,(R u45 Z2312 45),Z3860,(R Z7294 u16 16)⟩⟩,⟨⟨(R Z165 u20 20),(R u87 Z1615 87),(R (R Z2675 u120 120) u124 124),(R (R (R Z5187 u78 78) u120 120) u124 124)⟩,⟨(R u107 Z545 107),Z1981,Z3211,(R (R (R Z5766 u62 62) u96 96) u126 126)⟩,⟨(R u87 Z979 87),Z2203,Z3618,Z6430⟩,⟨Z1362,(R u45 Z2336 45),(R (R (R Z4182 u62 62) u78 78) u126 126),(R Z7356 u16 16)⟩⟩,⟨⟨(R u65 Z239 65),Z1768,Z2789,(R (R (R Z5479 u62 62) u86 86) u126 126)⟩,⟨Z616,Z2041,Z3317,(R (R (R Z5833 u62 62) u120 120) u126 126)⟩,⟨(R u30 Z1100 30),(R u107 Z2232 107),Z3683,(R Z6715 u16 16)⟩,⟨Z1420,(R (R Z2458 u16 16) u64 64),(R (R Z4769 u72 72) u86 86),(R (R Z7394 u16 16) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1518,(R u49 Z2525 49),(R Z4999 u124 124)⟩,⟨(R (R Z378 u16 16) u24 24),Z1853,Z2982,(R (R Z5645 u62 62) u126 126)⟩,⟨Z773,Z2064,Z3434,Z6086⟩,⟨Z1281,(R u107 Z2273 107),Z3794,Z6967⟩⟩,⟨⟨(R u1 Z91 1),Z1582,(R u49 Z2578 49),(R (R Z5117 u78 78) u96 96)⟩,⟨Z500,(R u109 Z1930 109),Z3067,(R Z5711 u96 96)⟩,⟨(R Z904 u20 20),(R u109 (R u107 Z2129 107) 109),Z3506,(R Z6272 u16 16)⟩,⟨(R u30 Z1320 30),(R u109 Z2317 109),Z3864,(R (R Z7319 u16 16) u64 64)⟩⟩,⟨⟨(R u84 Z181 84),(R u30 Z1626 30),(R u113 Z2713 113),(R (R (R Z5220 u62 62) u86 86) u126 126)⟩,⟨(R u107 Z556 107),Z1989,(R Z3236 u64 64),(R (R (R Z5781 u62 62) u96 96) u126 126)⟩,⟨(R u88 (R u84 Z1022 84) 88),(R u43 Z2213 43),Z3641,Z6518⟩,⟨Z1385,(R u109 Z2360 109),(R (R (R Z4363 u62 62) u86 86) u126 126),(R Z7371 u16 16)⟩⟩,⟨⟨Z262,Z1772,(R u87 Z2828 87),(R (R (R Z5497 u62 62) u86 86) u126 126)⟩,⟨(R u45 Z628 45),Z2047,Z3324,(R (R Z5855 u62 62) u126 126)⟩,⟨(R u30 Z1112 30),(R u107 Z2239 107),Z3707,(R Z6901 u16 16)⟩,⟨Z1429,Z2477,(R (R (R Z4847 u62 62) u72 72) u126 126),Z7419⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u30 Z1525 30),(R u49 Z2531 49),(R (R Z5018 u96 96) u124 124)⟩,⟨Z459,Z1863,(R (R Z2995 u124 124) u126 126),(R Z5653 u96 96)⟩,⟨Z810,Z2068,Z3452,Z6154⟩,⟨Z1293,(R u45 Z2300 45),Z3828,(R Z7026 u64 64)⟩⟩,⟨⟨(R u65 Z118 65),Z1591,(R u113 Z2613 113),(R (R (R Z5136 u62 62) u78 78) u126 126)⟩,⟨Z509,Z1959,(R Z3077 u64 64),(R (R Z5723 u62 62) u126 126)⟩,⟨(R u84 Z924 84),Z2155,Z3559,(R Z6286 u16 16)⟩,⟨Z1342,(R u109 Z2325 109),Z3880,(R Z7326 u16 16)⟩⟩,⟨⟨(R Z189 u72 72),(R u113 (R u65 Z1714 65) 113),(R u113 Z2726 113),(R Z5258 u96 96)⟩,⟨(R Z587 u16 16),Z1994,Z3261,(R (R (R Z5788 u62 62) u96 96) u126 126)⟩,⟨(R u88 (R u84 Z1032 84) 88),(R u43 Z2222 43),Z3654,Z6630⟩,⟨Z1409,(R u45 (R u43 Z2395 43) 45),(R (R (R Z4581 u62 62) u96 96) u126 126),(R (R Z7376 u16 16) u64 64)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u86 86),Z1781,(R u87 Z2833 87),(R (R (R Z5508 u62 62) u86 86) u126 126)⟩,⟨(R u109 Z660 109),Z2051,Z3339,Z5978⟩,⟨(R u88 (R u87 Z1176 87) 88),(R u43 Z2244 43),Z3719,(R Z6922 u16 16)⟩,⟨(R u84 Z1447 84),Z2483,(R (R (R (R Z4866 u62 62) u72 72) u96 96) u126 126),(R Z7758 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u30 Z1471 30),(R u113 Z2508 113),(R (R (R Z4919 u62 62) u78 78) u126 126)⟩,⟨Z309,(R u107 Z1815 107),(R u113 Z2921 113),(R (R Z5614 u96 96) u124 124)⟩,⟨(R Z693 u16 16),Z2056,Z3392,Z6050⟩,⟨(R u88 (R u87 Z1183 87) 88),(R u43 Z2249 43),Z3758,(R (R Z6931 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z66 65),(R u30 Z1536 30),(R u113 Z2553 113),(R (R Z5040 u62 62) u126 126)⟩,⟨Z475,Z1888,(R u43 Z3009 43),(R (R Z5678 u62 62) u126 126)⟩,⟨(R u49 (R u1 Z846 1) 49),Z2086,Z3464,Z6226⟩,⟨Z1311,(R u45 Z2309 45),Z3843,(R Z7175 u16 16)⟩⟩,⟨⟨Z146,(R u87 Z1612 87),(R Z2652 u20 20),(R (R (R Z5176 u62 62) u78 78) u126 126)⟩,⟨(R u43 Z522 43),Z1973,(R u109 Z3147 109),(R (R (R Z5750 u62 62) u124 124) u126 126)⟩,⟨(R Z960 u20 20),Z2179,Z3613,Z6410⟩,⟨(R Z1359 u94 94),(R u45 Z2331 45),Z3885,(R Z7349 u16 16)⟩⟩,⟨⟨(R u65 Z226 65),Z1749,(R (R (R Z2784 u86 86) u120 120) u126 126),(R (R (R Z5452 u62 62) u86 86) u126 126)⟩,⟨Z613,Z2021,(R (R (R Z3314 u96 96) u120 120) u126 126),(R (R Z5816 u62 62) u126 126)⟩,⟨(R Z1068 u23 23),(R u107 Z2228 107),Z3679,Z6690⟩,⟨Z1416,Z2435,(R (R (R Z4749 u62 62) u72 72) u126 126),(R (R Z7387 u16 16) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z1515 u94 94),(R u113 Z2521 113),(R Z4988 u124 124)⟩,⟨Z354,Z1837,Z2962,(R (R Z5630 u62 62) u126 126)⟩,⟨(R Z748 u16 16),Z2061,Z3413,Z6072⟩,⟨Z1276,(R u107 Z2269 107),Z3763,Z6961⟩⟩,⟨⟨(R u65 Z70 65),Z1576,(R u113 Z2557 113),(R (R (R Z5071 u62 62) u78 78) u126 126)⟩,⟨Z488,(R u45 Z1899 45),(R u107 Z3044 107),(R (R (R Z5705 u62 62) u124 124) u126 126)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z2101 u72 72) u120 120),Z3498,(R Z6254 u16 16)⟩,⟨Z1317,(R u109 Z2314 109),Z3861,(R (R Z7306 u16 16) u64 64)⟩⟩,⟨⟨(R u84 Z175 84),(R u87 Z1616 87),(R u49 Z2694 49),(R (R (R (R Z5188 u62 62) u78 78) u120 120) u126 126)⟩,⟨(R u107 Z547 107),Z1982,(R Z3232 u64 64),(R (R Z5771 u96 96) u124 124)⟩,⟨(R u87 Z980 87),Z2204,Z3619,Z6434⟩,⟨Z1365,(R u45 Z2338 45),(R (R (R Z4184 u62 62) u78 78) u126 126),(R Z7358 u16 16)⟩⟩,⟨⟨Z244,Z1769,Z2792,(R (R (R Z5486 u62 62) u86 86) u126 126)⟩,⟨Z617,Z2043,Z3319,(R (R Z5837 u62 62) u126 126)⟩,⟨(R u30 Z1103 30),(R u107 Z2233 107),Z3684,(R Z6766 u16 16)⟩,⟨Z1423,(R (R Z2459 u16 16) u64 64),(R (R (R Z4810 u72 72) u86 86) u124 124),(R (R Z7396 u16 16) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u30 Z1520 30),(R u49 Z2527 49),(R (R Z5000 u62 62) u126 126)⟩,⟨(R (R Z379 u16 16) u24 24),Z1856,Z2992,(R (R (R Z5648 u62 62) u120 120) u126 126)⟩,⟨Z774,Z2065,Z3436,Z6094⟩,⟨Z1283,(R u107 Z2275 107),Z3799,Z6969⟩⟩,⟨⟨(R u1 Z100 1),Z1584,(R u49 Z2579 49),(R (R (R Z5125 u62 62) u78 78) u126 126)⟩,⟨Z501,Z1939,(R Z3073 u64 64),(R (R (R Z5715 u62 62) u96 96) u126 126)⟩,⟨(R Z906 u20 20),(R u109 (R u107 Z2139 107) 109),Z3519,(R Z6274 u16 16)⟩,⟨(R u30 Z1326 30),(R u109 Z2322 109),Z3866,(R Z7321 u16 16)⟩⟩,⟨⟨Z182,(R (R (R Z1650 u16 16) u24 24) u64 64),(R u113 Z2714 113),Z5247⟩,⟨(R u107 Z557 107),Z1990,Z3237,(R (R (R Z5783 u96 96) u120 120) u124 124)⟩,⟨(R u88 (R u84 Z1026 84) 88),(R u43 Z2214 43),Z3644,Z6554⟩,⟨Z1387,(R u45 (R u43 Z2383 43) 45),(R (R (R Z4364 u62 62) u86 86) u126 126),(R Z7372 u16 16)⟩⟩,⟨⟨Z263,Z1776,Z2830,(R (R (R Z5501 u62 62) u86 86) u126 126)⟩,⟨(R u45 Z634 45),Z2048,Z3325,(R (R (R Z5858 u62 62) u120 120) u126 126)⟩,⟨(R u30 Z1113 30),(R u107 Z2240 107),Z3708,(R Z6917 u16 16)⟩,⟨Z1432,Z2480,(R (R (R Z4857 u62 62) u72 72) u126 126),Z7593⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u30 Z1527 30),(R u49 Z2532 49),(R (R (R Z5019 u62 62) u96 96) u126 126)⟩,⟨Z460,Z1884,(R Z2996 u124 124),Z5662⟩,⟨(R (R (R Z824 u72 72) u78 78) u96 96),Z2069,Z3454,(R Z6170 u16 16)⟩,⟨Z1304,(R u45 Z2301 45),Z3829,Z7027⟩⟩,⟨⟨(R u65 Z127 65),(R Z1594 u23 23),Z2626,(R (R (R Z5146 u62 62) u78 78) u126 126)⟩,⟨(R Z510 u78 78),Z1962,(R Z3078 u64 64),Z5725⟩,⟨(R Z934 u86 86),Z2175,Z3572,Z6298⟩,⟨Z1353,(R u109 Z2326 109),Z3881,(R Z7327 u16 16)⟩⟩,⟨⟨(R u1 Z200 1),(R u113 (R u65 Z1720 65) 113),Z2734,Z5267⟩,⟨(R Z588 u16 16),Z1996,Z3262,(R (R Z5800 u62 62) u126 126)⟩,⟨(R u88 (R u84 Z1033 84) 88),(R u43 Z2223 43),Z3656,Z6638⟩,⟨Z1410,(R u109 (R u107 Z2409 107) 109),(R (R (R Z4582 u62 62) u96 96) u126 126),(R Z7377 u16 16)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u86 86),Z1782,(R (R Z2864 u24 24) u64 64),(R Z5588 u96 96)⟩,⟨(R u109 Z663 109),Z2052,Z3351,Z6014⟩,⟨(R u88 (R u87 Z1177 87) 88),(R u43 Z2245 43),Z3722,(R Z6925 u16 16)⟩,⟨(R u84 Z1453 84),Z2484,(R (R (R Z4874 u62 62) u72 72) u126 126),(R Z7807 u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14265 ok14265)
