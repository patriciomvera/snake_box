import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s35611 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3547567) (lf 57349) (lf 57349)) (node (lf 1351843) (lf 774698309066784784) (lf 1351843) (lf 1351843)) (node (lf 34638576115755) (lf 837764096744439852) (lf 34638576115755) (lf 34638576115755)) (node (lf 2056415) (lf 6272631650169745866760) (lf 2056415) (lf 2056415))) (node (node (lf 79791760605869319544422404) (lf 3277117) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 15637749925) (lf 819738703118647320) (lf 15637749925) (lf 15637749925)) (node (lf 106115691405471) (lf 837769594302578742) (lf 106115691405471) (lf 106115691405471)) (node (lf 7986864231) (lf 9002812825677532119052) (lf 7986864231) (lf 7986864231))) (node (node (lf 81605370723245044522893318) (lf 3178869) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 7449468943) (lf 102262903357468) (lf 7449468943) (lf 7449468943)) (node (lf 128107132035269) (lf 950349690455752712) (lf 128107132035269) (lf 128107132035269)) (node (lf 1080994218402152620) (lf 9003074038853966594068) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 954862087049461892) (lf 95668451377198) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 64324987412517) (lf 1144019869072605214) (lf 64324987412517) (lf 64324987412517)) (node (lf 132505178595529) (lf 1004406082137194534) (lf 132505178595529) (lf 132505178595529)) (node (lf 112434676557187077582389300) (lf 7010564482205951082538) (lf 112434676557187077582389300) (lf 112434676557187077582389300)))) (node (node (node (lf 1335431) (lf 3375385) (lf 1335431) (lf 1335431)) (node (lf 125906229469349) (lf 1144019868133081104) (lf 125906229469349) (lf 125906229469349)) (node (lf 138001260109995) (lf 7822230230848925761582) (lf 138001260109995) (lf 138001260109995)) (node (lf 942181) (lf 7010609499510527197192) (lf 942181) (lf 942181))) (node (node (lf 6198790635083801870468) (lf 3375437) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 129205167055019) (lf 1080947481775046680) (lf 129205167055019) (lf 129205167055019)) (node (lf 140200551833759) (lf 900825491073204282) (lf 140200551833759) (lf 140200551833759)) (node (lf 66527500509225) (lf 8707601871202370748430) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7600770206283894702214) (lf 3473791) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 131403384938639) (lf 113258019799068) (lf 131403384938639) (lf 131403384938639)) (node (lf 13893214411) (lf 1004384090159480844) (lf 13893214411) (lf 13893214411)) (node (lf 132507192058031) (lf 9002776810074652622884) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1253401) (lf 131954281570416) (lf 1253401) (lf 1253401)) (node (lf 12685058213) (lf 6715389554328785485864) (lf 12685058213) (lf 12685058213)) (node (lf 1728659) (lf 1062965521945559082) (lf 1728659) (lf 1728659)) (node (lf 17114783927) (lf 8781695107665167712298) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 4630683653) (lf 3260711) (lf 4630683653) (lf 4630683653)) (node (lf 88859811120682653817520134) (lf 837753097467166744) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 68723570810909) (lf 954858786567913518) (lf 68723570810909) (lf 68723570810909)) (node (lf 1990891) (lf 6567680478356856487948) (lf 1990891) (lf 1990891))) (node (node (lf 13624270987) (lf 3359063) (lf 13624270987) (lf 13624270987)) (node (lf 4094009381) (lf 105564390883356) (lf 4094009381) (lf 4094009381)) (node (lf 97926681115941660810297348) (lf 112163071918156) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1080992019110232232) (lf 8781713106670514438158) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 79724123619464) (lf 12886237212) (lf 79724123619464) (lf 79724123619464)) (node (lf 1369119578441187344) (lf 9371702681051725103134) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 130306960662733) (lf 1004406080526581774) (lf 130306960662733) (lf 130306960662733)) (node (lf 7584211053) (lf 8707908128071660404772) (lf 7584211053) (lf 7584211053))) (node (node (lf 12550627475) (lf 6641512492847125954576) (lf 12550627475) (lf 12550627475)) (node (lf 11437512784544503480342) (lf 810740299956912168) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 9002984002601856041108) (lf 1062972120223285308) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8389500989) (lf 9003056040948131495986) (lf 8389500989) (lf 8389500989)))) (node (node (node (lf 2617368583) (lf 3277107) (lf 2617368583) (lf 2617368583)) (node (lf 22542605918217) (lf 711652312329994264) (lf 22542605918217) (lf 22542605918217)) (node (lf 1564735) (lf 105565196845108) (lf 1564735) (lf 1564735)) (node (lf 7852564517) (lf 8707601870102859120652) (lf 7852564517) (lf 7852564517))) (node (node (lf 95117487743109) (lf 3228009) (lf 95117487743109) (lf 95117487743109)) (node (lf 130304812884109) (lf 837768490630152220) (lf 130304812884109) (lf 130304812884109)) (node (lf 13490512007) (lf 1144026463994871884) (lf 13490512007) (lf 13490512007)) (node (lf 9224444023324234301610) (lf 936842190913880084) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 46732801155093) (lf 878296496611885096) (lf 46732801155093) (lf 46732801155093)) (node (lf 102816619602099) (lf 810734802667208734) (lf 102816619602099) (lf 102816619602099)) (node (lf 1504245711217672206) (lf 1004400584444756004) (lf 1504245711217672206) (lf 1504245711217672206)) (node (lf 132507124957392) (lf 7231970444888118886438) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 999903581552459926) (lf 6198817656675055681552) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953493673) (lf 1144006672785539112) (lf 12953493673) (lf 12953493673)) (node (lf 2023623) (lf 1099009165928333422) (lf 2023623) (lf 2023623)) (node (lf 1040509) (lf 8707908141265799938108) (lf 1040509) (lf 1040509))))) (node (node (node (node (lf 155655) (lf 3326217) (lf 155655) (lf 155655)) (node (lf 1351717) (lf 783705508053106704) (lf 1351717) (lf 1351717)) (node (lf 105016045559979) (lf 105564660006956) (lf 105016045559979) (lf 105016045559979)) (node (lf 1728667) (lf 8560027915313891016712) (lf 1728667) (lf 1728667))) (node (node (lf 92918464454791) (lf 3326271) (lf 92918464454791) (lf 92918464454791)) (node (lf 1400875) (lf 837753101896597528) (lf 1400875) (lf 1400875)) (node (lf 140200686117047) (lf 105565331095606) (lf 140200686117047) (lf 140200686117047)) (node (lf 15638257863) (lf 8707709956493916209164) (lf 15638257863) (lf 15638257863))) (node (node (lf 87420906365063) (lf 3252619) (lf 87420906365063) (lf 87420906365063)) (node (lf 61027123585067) (lf 12885884956) (lf 61027123585067) (lf 61027123585067)) (node (lf 128107668971721) (lf 1004396184519131144) (lf 128107668971721) (lf 128107668971721)) (node (lf 1080994217999302828) (lf 6936723459416915230756) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 3691175955) (lf 98966986260532) (lf 3691175955) (lf 3691175955)) (node (lf 64325524299797) (lf 927828392710619166) (lf 64325524299797) (lf 64325524299797)) (node (lf 114912724066449) (lf 1062972118746890278) (lf 114912724066449) (lf 114912724066449)) (node (lf 134706416615604) (lf 7010609518202224869418) (lf 134706416615604) (lf 134706416615604)))) (node (node (node (lf 1597579) (lf 3408159) (lf 1597579) (lf 1597579)) (node (lf 125905692565637) (lf 9371864802941729341456) (lf 125905692565637) (lf 125905692565637)) (node (lf 9224227824150619963546) (lf 6863008546213539004462) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 942187) (lf 8707709954294892953608) (lf 942187) (lf 942187))) (node (node (lf 7379454317793767399558) (lf 3539277) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 8633913990596238000266) (lf 1143997876692549656) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 9371810785588751483038) (lf 1144019870951653434) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 108807751488355205353373736) (lf 8781397854696597929998) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 7600842271574514024582) (lf 774698305241579536) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1071952929991475342) (lf 131949717749788) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8634004080183119200394) (lf 950352989259120652) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 140203773485231) (lf 8707664933691781955620) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10268893321) (lf 13087801468) (lf 10268893321) (lf 10268893321)) (node (lf 16443154597) (lf 7822194198753371848744) (lf 16443154597) (lf 16443154597)) (node (lf 1531270608053633044) (lf 855781791305809970) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1693419988264583272) (lf 936852088531943474) (lf 1693419988264583272) (lf 1693419988264583272)))) (node (node (node (lf 11074084997) (lf 3195179) (lf 11074084997) (lf 11074084997)) (node (lf 127005338443943) (lf 83570937004056) (lf 127005338443943) (lf 127005338443943)) (node (lf 95509714816837451367415836) (lf 95665834098734) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1990819) (lf 6124985642184786214924) (lf 1990819) (lf 1990819))) (node (node (lf 1155085) (lf 3391835) (lf 1155085) (lf 1155085)) (node (lf 7315365933) (lf 92367298560028) (lf 7315365933) (lf 7315365933)) (node (lf 125908377215173) (lf 113262583578702) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315742763) (lf 6936714443421567451156) (lf 7315742763) (lf 7315742763))) (node (node (lf 114358941221000) (lf 13087211548) (lf 114358941221000) (lf 114358941221000)) (node (lf 1369155862459121680) (lf 774706005648179230) (lf 1369155862459121680) (lf 1369155862459121680)) (node (lf 121509793800333) (lf 1004392886789505044) (lf 121509793800333) (lf 121509793800333)) (node (lf 925807) (lf 6936741474914936373286) (lf 925807) (lf 925807))) (node (node (lf 1946329101) (lf 684626316519211024) (lf 1946329101) (lf 1946329101)) (node (lf 16577388723) (lf 9371783751342576058408) (lf 16577388723) (lf 16577388723)) (node (lf 1540295949250248726) (lf 1044957721847988286) (lf 1540295949250248726) (lf 1540295949250248726)) (node (lf 8523735103) (lf 8707718990081450033212) (lf 8523735103) (lf 8523735103)))) (node (node (node (lf 11208302727) (lf 3408183) (lf 11208302727) (lf 11208302727)) (node (lf 57727112241161) (lf 756688308335345688) (lf 57727112241161) (lf 57727112241161)) (node (lf 34638576082975) (lf 900818889842688052) (lf 34638576082975) (lf 34638576082975)) (node (lf 15638241477) (lf 8560036924712169029644) (lf 15638241477) (lf 15638241477))) (node (node (lf 774698310208405636) (lf 3195245) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1062952877763674252) (lf 98964099989532) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1646665) (lf 1080980466855444564) (lf 1646665) (lf 1646665)) (node (lf 68726792233005) (lf 7010564470111323176980) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 83418980840616371656237060) (lf 92369916493864) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 133603213631667) (lf 819742001653530654) (lf 133603213631667) (lf 133603213631667)) (node (lf 114912858267791) (lf 1004410480049553444) (lf 114912858267791) (lf 114912858267791)) (node (lf 16577896691) (lf 8781496947082539794470) (lf 16577896691) (lf 16577896691))) (node (node (lf 2080612377) (lf 864777999537651728) (lf 2080612377) (lf 2080612377)) (node (lf 864791196094234776) (lf 7527055302971760164908) (lf 864791196094234776) (lf 864791196094234776)) (node (lf 14564368585) (lf 6936606350433440595976) (lf 14564368585) (lf 14564368585)) (node (lf 1024121) (lf 9003074060844199149628) (lf 1024121) (lf 1024121))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260685) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88253503491431971867082756) (lf 810727105817378832) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 103916399648923) (lf 954857687056285740) (lf 103916399648923) (lf 103916399648923)) (node (lf 9224371956932425629850) (lf 8560036922513145774088) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 84122371432581) (lf 3195205) (lf 84122371432581) (lf 84122371432581)) (node (lf 90068884478223274941366282) (lf 105563317829656) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 105015911309487) (lf 927841586850152502) (lf 105015911309487) (lf 105015911309487)) (node (lf 16040911015) (lf 8707745985290935238668) (lf 16040911015) (lf 16040911015))) (node (node (lf 113810124972175) (lf 3539321) (lf 113810124972175) (lf 113810124972175)) (node (lf 105015105904807) (lf 109959216431132) (lf 105015105904807) (lf 105015105904807)) (node (lf 8560262142083443769540) (lf 1004407179635572744) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 69826438094895) (lf 8707610890496253411364) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 10268893319) (lf 107214598504502) (lf 10268893319) (lf 10268893319)) (node (lf 12685058227) (lf 1080950780041494558) (lf 12685058227) (lf 12685058227)) (node (lf 941365585509941392) (lf 950362886877184042) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 134705476960436) (lf 8707709972986590625834) (lf 134705476960436) (lf 134705476960436)))) (node (node (node (lf 1089541) (lf 3195173) (lf 1089541) (lf 1089541)) (node (lf 8412526037914533249156) (lf 1080943083728535568) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 33539064504365) (lf 9371765740242601426990) (lf 33539064504365) (lf 33539064504365)) (node (lf 1925349) (lf 936856483759947784) (lf 1925349) (lf 1925349))) (node (node (lf 2885787659) (lf 3457359) (lf 2885787659) (lf 2885787659)) (node (lf 4094009387) (lf 105563719712796) (lf 4094009387) (lf 4094009387)) (node (lf 12953567420) (lf 1080966173204283450) (lf 12953567420) (lf 12953567420)) (node (lf 132506789388489) (lf 7010609502809062080526) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 139279) (lf 89620399226904) (lf 139279) (lf 139279)) (node (lf 3154485265) (lf 139646433460252) (lf 3154485265) (lf 3154485265)) (node (lf 114912724082885) (lf 1044957718492545036) (lf 114912724082885) (lf 114912724082885)) (node (lf 9372026984762366017742) (lf 936852087592419364) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 14563877001) (lf 131954482544752) (lf 14563877001) (lf 14563877001)) (node (lf 134702322458773) (lf 864786797241417768) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704738771093) (lf 1004407183125233724) (lf 134704738771093) (lf 134704738771093)) (node (lf 17114816755) (lf 7231979458684443410482) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 13221601413) (lf 3326251) (lf 13221601413) (lf 13221601413)) (node (lf 127005338427527) (lf 6641539518842936737816) (lf 127005338427527) (lf 127005338427527)) (node (lf 103916399665325) (lf 864793395116589108) (lf 103916399665325) (lf 103916399665325)) (node (lf 7315726437) (lf 8707529812508821061644) (lf 7315726437) (lf 7315726437))) (node (node (lf 42334217805837) (lf 3514795) (lf 42334217805837) (lf 42334217805837)) (node (lf 95119232770189) (lf 94566053412892) (lf 95119232770189) (lf 95119232770189)) (node (lf 7822338331541218279556) (lf 131954281250928) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16846266603) (lf 8707601874500905631764) (lf 16846266603) (lf 16846266603))) (node (node (lf 10403094675) (lf 810737553727979550) (lf 10403094675) (lf 10403094675)) (node (lf 63225610018867) (lf 864786796570329118) (lf 63225610018867) (lf 63225610018867)) (node (lf 8117504253868195217548) (lf 1004406080929234964) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 925801) (lf 8707628905994274553894) (lf 925801) (lf 925801))) (node (node (lf 10478020865789331144716) (lf 837748699420655632) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 105015642841255) (lf 7822320299542938452008) (lf 105015642841255) (lf 105015642841255)) (node (lf 2023641) (lf 1062972120760156228) (lf 2023641) (lf 2023641)) (node (lf 140204578824383) (lf 8560172059089269456956) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 13355835527) (lf 3359035) (lf 13355835527) (lf 13355835527)) (node (lf 7046766601) (lf 9371720692151699734552) (lf 7046766601) (lf 7046766601)) (node (lf 69823216672815) (lf 8855392017465150701620) (lf 69823216672815) (lf 69823216672815)) (node (lf 15906676901) (lf 7010528436916257636364) (lf 15906676901) (lf 15906676901))) (node (node (lf 918828891447050372) (lf 3342701) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 4228243499) (lf 918834384642424860) (lf 4228243499) (lf 4228243499)) (node (lf 57729259970569) (lf 1144030862041382996) (lf 57729259970569) (lf 57729259970569)) (node (lf 110016824881924623227781164) (lf 936852086518677524) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 99516071190661) (lf 918828892922937388) (lf 99516071190661) (lf 99516071190661)) (node (lf 8929043885775664726162) (lf 837756400163045406) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8781650092566125297862) (lf 1062972118612672548) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16577880243) (lf 9002866883166711824422) (lf 16577880243) (lf 16577880243))) (node (node (lf 1946361873) (lf 6346436645261274316816) (lf 1946361873) (lf 1946361873)) (node (lf 105565331456152) (lf 7379508371979579588652) (lf 105565331456152) (lf 105565331456152)) (node (lf 1007643) (lf 6936615357632695353352) (lf 1007643) (lf 1007643)) (node (lf 3195139) (lf 9003083092232709718120) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1335429) (lf 3178773) (lf 1335429) (lf 1335429)) (node (lf 88255274414894044026257412) (lf 918839886764146704) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 105015911276715) (lf 94566322470956) (lf 105015911276715) (lf 105015911276715)) (node (lf 2089183) (lf 6936777487219280986120) (lf 2089183) (lf 2089183))) (node (node (lf 92919001391241) (lf 3342661) (lf 92919001391241) (lf 92919001391241)) (node (lf 129204361732267) (lf 954846691940007960) (lf 129204361732267) (lf 129204361732267)) (node (lf 140200551866543) (lf 1080963974449463350) (lf 140200551866543) (lf 140200551866543)) (node (lf 1908841) (lf 6051198666989325418510) (lf 1908841) (lf 1908841))) (node (node (lf 96217938911367) (lf 3441021) (lf 96217938911367) (lf 96217938911367)) (node (lf 131404458746027) (lf 112158508154908) (lf 131404458746027) (lf 131404458746027)) (node (lf 8560262142083443769480) (lf 1044951121154342920) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 110621361578709332299202606) (lf 7010528450110397169700) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10671546503) (lf 102265521111098) (lf 10671546503) (lf 10671546503)) (node (lf 103915996995733) (lf 1144001175227400222) (lf 103915996995733) (lf 103915996995733)) (node (lf 696403) (lf 950367284923760682) (lf 696403) (lf 696403)) (node (lf 8523800631) (lf 8707718980185845383210) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1409392645) (lf 3326245) (lf 1409392645) (lf 1409392645)) (node (lf 56628540153895) (lf 711652306021744664) (lf 56628540153895) (lf 56628540153895)) (node (lf 68723570860077) (lf 1080969475363045422) (lf 68723570860077) (lf 68723570860077)) (node (lf 1925351) (lf 1098992667415445512) (lf 1925351) (lf 1925351))) (node (node (lf 11476770955) (lf 3424597) (lf 11476770955) (lf 11476770955)) (node (lf 24741897609229) (lf 1144001175226662940) (lf 24741897609229) (lf 24741897609229)) (node (lf 1663171) (lf 1144016568390221882) (lf 1663171) (lf 1663171)) (node (lf 1080992019110461640) (lf 8707709957593427836942) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 79724190736521) (lf 107213658325020) (lf 79724190736521) (lf 79724190736521)) (node (lf 7583686673) (lf 864783498035396638) (lf 7583686673) (lf 7583686673)) (node (lf 112713566560397) (lf 1004393985898496014) (lf 112713566560397) (lf 112713566560397)) (node (lf 9372026984762097385646) (lf 9002857874867945439268) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 3959676955) (lf 139651063988348) (lf 3959676955) (lf 3959676955)) (node (lf 65425170161703) (lf 6862999535715749363752) (lf 65425170161703) (lf 65425170161703)) (node (lf 134704470204565) (lf 1044951124644003900) (lf 134704470204565) (lf 134704470204565)) (node (lf 16846250171) (lf 9002893911361545863218) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 7231862348606289805445) (lf 3326257) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8486322021408760414342) (lf 7526983234382605828120) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 105565801365684) (lf 900825490670551092) (lf 105565801365684) (lf 105565801365684)) (node (lf 7852630117) (lf 6936714439023520940044) (lf 7852630117) (lf 7852630117))) (node (node (lf 81000834017453136196747268) (lf 3260771) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 130303739125901) (lf 105564793585692) (lf 130303739125901) (lf 130303739125901)) (node (lf 1630279) (lf 139650862661756) (lf 1630279) (lf 1630279)) (node (lf 16040943819) (lf 8560036929110215540756) (lf 16040943819) (lf 16040943819))) (node (node (lf 7748434236364146507923) (lf 89620801880094) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 92487031319406406334308386) (lf 864790095105261598) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 8707854109071898083468) (lf 1099000914557960212) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507057856721) (lf 8560090982201348735014) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 87421577519247) (lf 1080943082922541072) (lf 87421577519247) (lf 87421577519247)) (node (lf 12282405017) (lf 1080956277599633448) (lf 12282405017) (lf 12282405017)) (node (lf 1728663) (lf 1071984269629177960) (lf 1728663) (lf 1728663)) (node (lf 1148555359906676926) (lf 1044949475376562236) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1122313) (lf 3522875) (lf 1122313) (lf 1122313)) (node (lf 11342766217) (lf 783709906368053272) (lf 11342766217) (lf 11342766217)) (node (lf 11732696719070832541742) (lf 98964368982068) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 9003074085041038983332) (lf 9002776796880513089548) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 43431850270727) (lf 3260783) (lf 43431850270727) (lf 43431850270727)) (node (lf 3154436111) (lf 100063880069148) (lf 3154436111) (lf 3154436111)) (node (lf 128107132035271) (lf 139646433460344) (lf 128107132035271) (lf 128107132035271)) (node (lf 132507057823949) (lf 8707718968091217477652) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 810731505810817156) (lf 94568939749420) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 33538661834789) (lf 954868684722700318) (lf 33538661834789) (lf 33538661834789)) (node (lf 8781650092016033906830) (lf 950352991003951142) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727597867093) (lf 8781695105466144456742) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 303139) (lf 9371702673355143708688) (lf 303139) (lf 303139)) (node (lf 34638710399019) (lf 810742499248603180) (lf 34638710399019) (lf 34638710399019)) (node (lf 1810635) (lf 6936642379230459625480) (lf 1810635) (lf 1810635)) (lf 3293443))))) (node (node (node (node (node (lf 90117) (lf 3178761) (lf 90117) (lf 90117)) (node (lf 1368227) (lf 6641611572038928285712) (lf 1368227) (lf 1368227)) (node (lf 94905178124558541550665754) (lf 837764097012875308) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1826971) (lf 6567779555349635563528) (lf 1826971) (lf 1826971))) (node (node (lf 79791760605869320014209030) (lf 3326269) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 128104447385737) (lf 819738703387082776) (lf 128104447385737) (lf 128104447385737)) (node (lf 140200686117051) (lf 837769594571014198) (lf 140200686117051) (lf 140200686117051)) (node (lf 7449927719) (lf 7231970430594467725324) (lf 7449927719) (lf 7449927719))) (node (node (lf 87420906365067) (lf 3228021) (lf 87420906365067) (lf 87420906365067)) (node (lf 34637770743847) (lf 1144016568389681180) (lf 34637770743847) (lf 34637770743847)) (node (lf 114912455598217) (lf 1004392885984198664) (lf 114912455598217) (lf 114912455598217)) (node (lf 8855504637150434525356) (lf 9003083046053221351444) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 954862087250813060) (lf 107214061666350) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 64324987412501) (lf 900806795214782494) (lf 64324987412501) (lf 64324987412501)) (node (lf 114912858284177) (lf 1004407181648838694) (lf 114912858284177) (lf 114912858284177)) (node (lf 112434676543674628493180980) (lf 936846590436851754) (lf 112434676543674628493180980) (lf 112434676543674628493180980)))) (node (node (node (lf 1597575) (lf 3490073) (lf 1597575) (lf 1597575)) (node (lf 125905424130181) (lf 900799098364952592) (lf 125905424130181) (lf 125905424130181)) (node (lf 7010609527555859234970) (lf 8855247898978539700270) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 827459) (lf 7231970428395444469768) (lf 827459) (lf 827459))) (node (node (lf 7379382255801213173892) (lf 3391821) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 6862972516324592599178) (lf 9372026936926361485336) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 140200551768223) (lf 954868686601748538) (lf 140200551768223) (lf 140200551768223)) (node (lf 108807751488355205487820840) (lf 9002749776382260445198) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 7600842263877932630150) (lf 107212047613968) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 131404458745999) (lf 116556286296092) (lf 131404458745999) (lf 131404458745999)) (node (lf 15772262603) (lf 950349690724188172) (lf 15772262603) (lf 15772262603)) (node (lf 140203907735759) (lf 6936777502612443775012) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1677893641) (lf 12886237304) (lf 1677893641) (lf 1677893641)) (node (lf 12685058197) (lf 6862963506918730334248) (lf 12685058197) (lf 12685058197)) (node (lf 1744981) (lf 1071972721200316458) (lf 1744981) (lf 1744981)) (node (lf 16577781943) (lf 9003056036550084984874) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 4630814725) (lf 3309863) (lf 4630814725) (lf 4630814725)) (node (lf 88859811120685952352403462) (lf 105563317043224) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 68723570745373) (lf 954858786836348974) (lf 68723570745373) (lf 68723570745373)) (node (lf 1925315) (lf 6936615359831718608908) (lf 1925315) (lf 1925315))) (node (node (lf 11476885643) (lf 3424599) (lf 11476885643) (lf 11476885643)) (node (lf 3020201997) (lf 900812289282998300) (lf 3020201997) (lf 3020201997)) (node (lf 97926681115943859833552900) (lf 112163071950924) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1080992018976014504) (lf 6125057704176870785044) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 936828446616682632) (lf 112163272884252) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1369155862459154472) (lf 6420241643651337650206) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 121510062301325) (lf 1004407180038225934) (lf 121510062301325) (lf 121510062301325)) (node (lf 7584211053) (lf 9003056033251550101540) (lf 7584211053) (lf 7584211053))) (node (node (lf 12550627467) (lf 864774701002719248) (lf 12550627467) (lf 12550627467)) (node (lf 12819292339) (lf 819747499211669544) (lf 12819292339) (lf 12819292339)) (node (lf 9003002017000365523092) (lf 1071979319478042684) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68727329366077) (lf 9003074055346641010738) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 2617434119) (lf 3424565) (lf 2617434119) (lf 2617434119)) (node (lf 57727112241189) (lf 9371657641756916432920) (lf 57727112241189) (lf 57727112241189)) (node (lf 34638576148527) (lf 105565196877876) (lf 34638576148527) (lf 34638576148527)) (node (lf 6778560549) (lf 9002749775282748817420) (lf 6778560549) (lf 6778560549))) (node (node (lf 112709673787525) (lf 3309929) (lf 112709673787525) (lf 112709673787525)) (node (lf 846771849111306380) (lf 105565196288028) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15503843527) (lf 1080977168320561230) (lf 15503843527) (lf 15503843527)) (node (lf 68727060930667) (lf 8707628896098669903892) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 46732801187861) (lf 1080956280485314600) (lf 46732801187861) (lf 46732801187861)) (node (lf 133602945179827) (lf 9371756724247253647390) (lf 133602945179827) (lf 133602945179827)) (node (lf 1504262753983479822) (lf 950362886474530852) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 132506990739664) (lf 936852087726637094) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 999903581552459918) (lf 6346391609265000529936) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953493657) (lf 1144006672785571880) (lf 12953493657) (lf 12953493657)) (node (lf 1630359) (lf 5239505895649074839560) (lf 1630359) (lf 1630359)) (node (lf 1040505) (lf 8781695117560772362300) (lf 1040505) (lf 1040505))))) (node (node (node (node (lf 548871) (lf 3178765) (lf 548871) (lf 548871)) (node (lf 29140078370853) (lf 783705508321542160) (lf 29140078370853) (lf 29140078370853)) (node (lf 105016045559963) (lf 7527172396562072010796) (lf 105016045559963) (lf 105016045559963)) (node (lf 2056395) (lf 9002749773083725561864) (lf 2056395) (lf 2056395))) (node (node (lf 92919001325703) (lf 3350935) (lf 92919001325703) (lf 92919001325703)) (node (lf 32438747504683) (lf 9371783742546483036184) (lf 32438747504683) (lf 32438747504683)) (node (lf 106115691307167) (lf 1144019870683217974) (lf 106115691307167) (lf 106115691307167)) (node (lf 15638257831) (lf 8781496932788888633356) (lf 15638257831) (lf 15638257831))) (node (node (lf 96216999387271) (lf 3375481) (lf 96216999387271) (lf 96216999387271)) (node (lf 61026049810447) (lf 12885917724) (lf 61026049810447) (lf 61026049810447)) (node (lf 119311039013001) (lf 1004400582565707784) (lf 119311039013001) (lf 119311039013001)) (node (lf 1957999) (lf 7010510435711887654948) (lf 1957999) (lf 1957999))) (node (node (lf 3691241495) (lf 107214464319540) (lf 3691241495) (lf 3691241495)) (node (lf 64324987297813) (lf 927828392979054622) (lf 64324987297813) (lf 64324987297813)) (node (lf 132505178579089) (lf 1071979318001647654) (lf 132505178579089) (lf 132505178579089)) (node (lf 134706416484532) (lf 7231970447087142141994) (lf 134706416484532) (lf 134706416484532)))) (node (node (node (lf 1335443) (lf 3473695) (lf 1335443) (lf 1335443)) (node (lf 6641602578041397330052) (lf 954842293893496848) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 9224218816401005428890) (lf 864791195690647598) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 876611) (lf 8781496930589865377800) (lf 876611) (lf 876611))) (node (node (lf 7379454317793767399556) (lf 3359055) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 8633913991695749628042) (lf 756691601501437980) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 9371810785588483047582) (lf 7822320309438543102010) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 132506789404873) (lf 6936741461720796839950) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1187857) (lf 107212584484888) (lf 1187857) (lf 1187857)) (node (lf 1071961176664260750) (lf 1144046255204073500) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1679437) (lf 1004396184787566604) (lf 1679437) (lf 1679437)) (node (lf 140203773452495) (lf 9002812838871671652388) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10268876937) (lf 139651064529022) (lf 10268876937) (lf 10268876937)) (node (lf 16443154581) (lf 774711502937882664) (lf 16443154581) (lf 16443154581)) (node (lf 1531287650685304852) (lf 1004407182454145074) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 2056315) (lf 8707709977384637136946) (lf 2056315) (lf 2056315)))) (node (node (node (lf 13221568645) (lf 3244331) (lf 13221568645) (lf 13221568645)) (node (lf 127004935774343) (lf 83571205439512) (lf 127004935774343) (lf 127004935774343)) (node (lf 11658900734476825231388) (lf 1144009971320422446) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 1597603) (lf 6272559594774731063308) (lf 1597603) (lf 1597603))) (node (node (lf 24740957921293) (lf 3490139) (lf 24740957921293) (lf 24740957921293)) (node (lf 7315234829) (lf 783720896249823260) (lf 7315234829) (lf 7315234829)) (node (lf 117111478853765) (lf 116561118429268) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449960491) (lf 7010501419716539875348) (lf 7449960491) (lf 7449960491))) (node (node (lf 1204243) (lf 10939760668) (lf 1204243) (lf 1204243)) (node (lf 1369155862324903952) (lf 6641611579735509680158) (lf 1369155862324903952) (lf 1369155862324903952)) (node (lf 130305886822541) (lf 1004393986301149204) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584194665) (lf 7231889380094826070054) (lf 7584194665) (lf 7584194665))) (node (node (lf 4093878293) (lf 711647907975233552) (lf 4093878293) (lf 4093878293)) (node (lf 12819292327) (lf 105564391538728) (lf 12819292327) (lf 12819292327)) (node (lf 1777875) (lf 1062972120357503038) (lf 1777875) (lf 1777875)) (node (lf 14093884496544902529086) (lf 8781505966376422457404) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 13355786375) (lf 3424567) (lf 13355786375) (lf 13355786375)) (node (lf 2751766537) (lf 756688308603781144) (lf 2751766537) (lf 2751766537)) (node (lf 69823216705583) (lf 7822338320538517733428) (lf 69823216705583) (lf 69823216705583)) (node (lf 15638241445) (lf 8707610877302113878028) (lf 15638241445) (lf 15638241445))) (node (node (lf 918813498284261508) (lf 3244397) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1062952877763625100) (lf 98964368424988) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 57729259987013) (lf 1080980467123880020) (lf 57729259987013) (lf 57729259987013)) (node (lf 110016824881924623630630956) (lf 8707664924895688933396) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 99516071190675) (lf 107213659013160) (lf 99516071190675) (lf 99516071190675)) (node (lf 133603213598867) (lf 819742001921966110) (lf 133603213598867) (lf 133603213598867)) (node (lf 131405666967695) (lf 122609506484260) (lf 131405666967695) (lf 131405666967695)) (node (lf 16846332147) (lf 9002857875967457067046) (lf 16846332147) (lf 16846332147))) (node (node (lf 253981) (lf 711647914015047696) (lf 253981) (lf 253981)) (node (lf 105565331554472) (lf 783720901484331052) (lf 105565331554472) (lf 105565331554472)) (node (lf 14564368537) (lf 936825697433911304) (lf 14564368537) (lf 14564368537)) (node (lf 1024113) (lf 9003083068043453907004) (lf 1024113) (lf 1024113))))) (node (node (node (node (lf 1106053) (lf 3293453) (lf 1106053) (lf 1106053)) (node (lf 88255274414894044227608610) (lf 810727106085814288) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 138001394393267) (lf 954857687324721196) (lf 138001394393267) (lf 138001394393267)) (node (lf 14832804045) (lf 6936741458422261956616) (lf 14832804045) (lf 14832804045))) (node (node (lf 92918464454789) (lf 3227973) (lf 92918464454789) (lf 92918464454789)) (node (lf 90068884532266470469812234) (lf 7822338305145354944536) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 105015911309471) (lf 954863184614424630) (lf 105015911309471) (lf 105015911309471)) (node (lf 16577781927) (lf 8707908114877520871436) (lf 16577781927) (lf 16577781927))) (node (node (lf 113811198713999) (lf 3187075) (lf 113811198713999) (lf 113811198713999)) (node (lf 96218744414351) (lf 109959484866588) (lf 96218744414351) (lf 96218744414351)) (node (lf 7969930299079227113608) (lf 114358336774152) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 110621361578709332567834670) (lf 9002758795676143108132) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 12282175639) (lf 100066497888310) (lf 12282175639) (lf 12282175639)) (node (lf 12148170917) (lf 1080950780309930014) (lf 12148170917) (lf 12148170917)) (node (lf 1080978823360118928) (lf 1004406082405629994) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 2023543) (lf 8781496949281563050026) (lf 2023543) (lf 2023543)))) (node (node (node (lf 872488965) (lf 3227941) (lf 872488965) (lf 872488965)) (node (lf 8412526040113556504708) (lf 79173159682064) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 33539064504349) (lf 864793394713935918) (lf 33539064504349) (lf 33539064504349)) (node (lf 1990885) (lf 1044949471886901256) (lf 1990885) (lf 1990885))) (node (node (lf 2885804043) (lf 3490127) (lf 2885804043) (lf 2885804043)) (node (lf 3020251149) (lf 1080950779503951900) (lf 3020251149) (lf 3020251149)) (node (lf 565315) (lf 1080966173472718906) (lf 565315) (lf 565315)) (node (lf 132506789388457) (lf 7231970431693979353102) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1140957193) (lf 107212585271320) (lf 1140957193) (lf 1140957193)) (node (lf 7583686701) (lf 6346436652957855711262) (lf 7583686701) (lf 7583686701)) (node (lf 130306155323595) (lf 1062972117002059788) (lf 130306155323595) (lf 130306155323595)) (node (lf 9372026984762366017710) (lf 8560136017098110894116) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 972861642219094152) (lf 131954482577520) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 9002857884217955877012) (lf 7527055300772736909352) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134705007206597) (lf 950367286131720252) (lf 134705007206597) (lf 134705007206597)) (node (lf 17114816747) (lf 8707718984583891894322) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 11074183301) (lf 3178801) (lf 11074183301) (lf 11074183301)) (node (lf 6715398561535624495238) (lf 6715326495137909162008) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 106115557138605) (lf 8855274923874838855732) (lf 106115557138605) (lf 106115557138605)) (node (lf 7852597349) (lf 6125057699778824273932) (lf 7852597349) (lf 7852597349))) (node (node (lf 80999653353768227677749252) (lf 3162467) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130303739125925) (lf 94566321848348) (lf 130303739125925) (lf 130303739125925)) (node (lf 8412634141899923931268) (lf 1144046259633373296) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906726091) (lf 9002749779680795328532) (lf 15906726091) (lf 15906726091))) (node (node (lf 12013707411) (lf 105564056305694) (lf 12013707411) (lf 12013707411)) (node (lf 32439150206995) (lf 783713204634501150) (lf 32439150206995) (lf 32439150206995)) (node (lf 8707800064226900869260) (lf 1004407180440879124) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507192107241) (lf 6936777503711955402790) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1302559) (lf 105562780172304) (lf 1302559) (lf 1302559)) (node (lf 105015642742935) (lf 7822338313941447966760) (lf 105015642742935) (lf 105015642742935)) (node (lf 1777815) (lf 1099000917779185732) (lf 1777815) (lf 1777815)) (node (lf 140204310388927) (lf 8707746011679214305340) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 11208417415) (lf 3391803) (lf 11208417415) (lf 11208417415)) (node (lf 11342766245) (lf 864786796167675928) (lf 11342766245) (lf 11342766245)) (node (lf 69823216672799) (lf 954862085371232308) (lf 69823216672799) (lf 69823216672799)) (node (lf 16443547845) (lf 7231889365801174908940) (lf 16443547845) (lf 16443547845))) (node (node (lf 918828891648401540) (lf 3162479) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3154468879) (lf 927841584031383580) (lf 3154468879) (lf 3154468879)) (node (lf 1477237857281687620) (lf 131949717815408) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 132507057873101) (lf 8560136008302017871892) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 117108257235077) (lf 918828887084392492) (lf 117108257235077) (lf 117108257235077)) (node (lf 8929061900174174208146) (lf 837756400431480862) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 8191291231262545068174) (lf 1071972720797663268) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16846315699) (lf 1044949473900167206) (lf 16846315699) (lf 16846315699))) (node (node (lf 237593) (lf 6420223621556246741008) (lf 237593) (lf 237593)) (node (lf 105565197238424) (lf 7527082324569524437036) (lf 105565197238424) (lf 105565197238424)) (node (lf 1558312546783019034) (lf 936826796945555464) (lf 1558312546783019034) (lf 1558312546783019034)) (node (lf 3219847) (lf 9003083094431732973676) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1597573) (lf 3227925) (lf 1597573) (lf 1597573)) (node (lf 99517413531813) (lf 1080969473349779472) (lf 99517413531813) (lf 99517413531813)) (node (lf 105015911211163) (lf 1144008871808794668) (lf 105015911211163) (lf 105015911211163)) (node (lf 1826975) (lf 936846588155150344) (lf 1826975) (lf 1826975))) (node (node (lf 110511187435657) (lf 3408201) (lf 110511187435657) (lf 110511187435657)) (node (lf 102815948431499) (lf 954846692208443416) (lf 102815948431499) (lf 102815948431499)) (node (lf 140200551866527) (lf 100063880609846) (lf 140200551866527) (lf 140200551866527)) (node (lf 66528037642313) (lf 6936642382528994508814) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 113810124955783) (lf 3383707) (lf 113810124955783) (lf 113810124955783)) (node (lf 131403384971407) (lf 1144026463994478620) (lf 131403384971407) (lf 131403384971407)) (node (lf 8560262142083443753096) (lf 1044957718224109576) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 140203907735787) (lf 936842191987621924) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 12282224791) (lf 107214866939962) (lf 12282224791) (lf 12282224791)) (node (lf 134702859460787) (lf 1144001175227432990) (lf 134702859460787) (lf 134702859460787)) (node (lf 1745107) (lf 116012436766762) (lf 1745107) (lf 1745107)) (node (lf 17114783987) (lf 8707746001783609655338) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 2483134469) (lf 3162407) (lf 2483134469) (lf 2483134469)) (node (lf 88858040197222780681601030) (lf 756688302966538264) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 68723570860061) (lf 105564794191918) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990887) (lf 9003056017858387312648) (lf 1990887) (lf 1990887))) (node (node (lf 13624254603) (lf 3473749) (lf 13624254603) (lf 13624254603)) (node (lf 59926403964965) (lf 774711497837576220) (lf 59926403964965) (lf 59926403964965)) (node (lf 1613893) (lf 954873085050912840) (lf 1613893) (lf 1613893)) (node (lf 1080992019110461608) (lf 8781496933888400261134) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 114908697059469) (lf 98966985670684) (lf 114908697059469) (lf 114908697059469)) (node (lf 3020234769) (lf 8855193846986918133790) (lf 3020234769) (lf 3020234769)) (node (lf 130305886871693) (lf 950352989393338382) (lf 130305886871693) (lf 130305886871693)) (node (lf 9372022478413690945710) (lf 8707718976887310499876) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10671579283) (lf 684626310076760080) (lf 10671579283) (lf 10671579283)) (node (lf 11437260579116744491030) (lf 7379508369780556333096) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 9003002018649834406084) (lf 1044957721713770556) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1144052310303654074) (lf 1044949474705473586) (lf 1144052310303654074) (lf 1144052310303654074)))) (node (node (node (lf 1105927) (lf 3162419) (lf 1105927) (lf 1105927)) (node (lf 8486322024707295297670) (lf 7822131139562495524888) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 105565801365676) (lf 918839889180065844) (lf 105565801365676) (lf 105565801365676)) (node (lf 7315693637) (lf 7010501415318493364236) (lf 7315693637) (lf 7315693637))) (node (node (lf 81000834017453136398098436) (lf 3342691) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 103915460010125) (lf 1080959575597105180) (lf 103915460010125) (lf 103915460010125)) (node (lf 5302198343) (lf 1080976068808933452) (lf 5302198343) (lf 5302198343)) (node (lf 16040943787) (lf 8707610881700160389140) (lf 16040943787) (lf 16040943787))) (node (node (lf 1220629) (lf 107212987924510) (lf 1220629) (lf 1220629)) (node (lf 92487031301390908245950482) (lf 7822230222052832739358) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1695823) (lf 1004393987374891044) (lf 1695823) (lf 1695823)) (node (lf 132507124990184) (lf 8707664934791293583398) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 105014032031887) (lf 79172890492944) (lf 105014032031887) (lf 105014032031887)) (node (lf 12953510057) (lf 1080956277868068904) (lf 12953510057) (lf 12953510057)) (node (lf 1827015) (lf 1099005866588143720) (lf 1827015) (lf 1827015)) (node (lf 1148553160883421374) (lf 1062963873886076988) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 40134926082057) (lf 3178813) (lf 40134926082057) (lf 40134926082057)) (node (lf 15637749927) (lf 810731503863889944) (lf 15637749927) (lf 15637749927)) (node (lf 11732696719070832476190) (lf 1144013269855305780) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 1892455) (lf 936846588423585804) (lf 1892455) (lf 1892455))) (node (node (lf 43432789811215) (lf 3285391) (lf 43432789811215) (lf 43432789811215)) (node (lf 7449468967) (lf 105565598990364) (lf 7449468967) (lf 7449468967)) (node (lf 114912455614601) (lf 1004379691844468744) (lf 114912455614601) (lf 114912455614601)) (node (lf 132507057823917) (lf 9002866873271107174420) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 954846693886673028) (lf 810743594935025710) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 33538661834773) (lf 1080969474289303582) (lf 33538661834773) (lf 33538661834773)) (node (lf 114912858317001) (lf 1004396186532397094) (lf 114912858317001) (lf 114912858317001)) (node (lf 68727597867061) (lf 9003056034351061729318) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 319523) (lf 6420241635954756255760) (lf 319523) (lf 319523)) (node (lf 33539064487979) (lf 9371756731943835041836) (lf 33539064487979) (lf 33539064487979)) (node (lf 2056413) (lf 936830095480487944) (lf 2056413) (lf 2056413)) (lf 3318163))))) (node (node (node (node (node (lf 155653) (lf 3227913) (lf 155653) (lf 155653)) (node (lf 1400995) (lf 864786795630805008) (lf 1400995) (lf 1400995)) (node (lf 94905178124557991190806554) (lf 918839888643194924) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1728715) (lf 6936714436824497684488) (lf 1728715) (lf 1728715))) (node (node (lf 79791760605869320014209028) (lf 3162431) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 15637749897) (lf 9371765728147973521432) (lf 15637749897) (lf 15637749897)) (node (lf 106115691372719) (lf 9371783759039157452854) (lf 106115691372719) (lf 106115691372719)) (node (lf 16040927463) (lf 936852085981806604) (lf 16040927463) (lf 16040927463))) (node (node (lf 96216999387275) (lf 3277173) (lf 96216999387275) (lf 96216999387275)) (node (lf 25841409253391) (lf 116561118134300) (lf 25841409253391) (lf 25841409253391)) (node (lf 128107668906181) (lf 1004393985495842824) (lf 128107668906181) (lf 128107668906181)) (node (lf 1080994218401956012) (lf 6272640672762163413028) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 1237015) (lf 98966986227764) (lf 1237015) (lf 1237015)) (node (lf 33538661720085) (lf 918821193724297246) (lf 33538661720085) (lf 33538661720085)) (node (lf 132505178595473) (lf 122609506500646) (lf 132505178595473) (lf 132505178595473)) (node (lf 134706483601589) (lf 8560090984400371990570) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 1204363) (lf 3522841) (lf 1204363) (lf 1204363)) (node (lf 99517413499013) (lf 900799098633388048) (lf 99517413499013) (lf 99517413499013)) (node (lf 9224227824150620029098) (lf 810743598491795502) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 876647) (lf 936852085713371144) (lf 876647) (lf 876647))) (node (node (lf 7379454313395251101828) (lf 3440973) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8633913991695816810658) (lf 83571206193176) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 7084410014100092207262) (lf 105565599498298) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 108807456308923179341512744) (lf 6936723447322287325198) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 7600842271574581174410) (lf 878288798419763216) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 855780147877691534) (lf 116556554731548) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 13758980235) (lf 1004392886252634124) (lf 13758980235) (lf 13758980235)) (node (lf 140203907735727) (lf 7010564478907416199204) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1261021641035644936) (lf 13087801464) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 16443220149) (lf 864785697729773608) (lf 16443220149) (lf 16443220149)) (node (lf 64327135043605) (lf 1071979318270083114) (lf 64327135043605) (lf 64327135043605)) (node (lf 1144050111280365750) (lf 9003074050948594499626) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 9463472261) (lf 3326247) (lf 9463472261) (lf 9463472261)) (node (lf 100617059377319) (lf 918817891967795224) (lf 100617059377319) (lf 100617059377319)) (node (lf 11658617006051033448476) (lf 1080959576134516782) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 1925283) (lf 9002650696090946486284) (lf 1925283) (lf 1925283))) (node (node (lf 13624500363) (lf 3473751) (lf 13624500363) (lf 13624500363)) (node (lf 7315234853) (lf 1080956277062172700) (lf 7315234853) (lf 7315234853)) (node (lf 117111747322053) (lf 1144026468424073292) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925227) (lf 6272631656766815633428) (lf 1925227) (lf 1925227))) (node (node (lf 114358941237388) (lf 116561319460892) (lf 114358941237388) (lf 114358941237388)) (node (lf 11216124825265393434640) (lf 6641602572536254922782) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 130306155323533) (lf 1044957718626762766) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584211049) (lf 9003074047650059616292) (lf 7584211049) (lf 7584211049))) (node (node (lf 837756402512576650) (lf 8855121781696298680336) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12282388647) (lf 7379535391378320605224) (lf 12282388647) (lf 12282388647)) (node (lf 581655) (lf 1098994320172548156) (lf 581655) (lf 581655)) (node (lf 14020088513050675347516) (lf 7231979464182001549372) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 9597689991) (lf 3506485) (lf 9597689991) (lf 9597689991)) (node (lf 2751782921) (lf 6346436649659320827928) (lf 2751782921) (lf 2751782921)) (node (lf 34638576148511) (lf 8855337974269622157364) (lf 34638576148511) (lf 34638576148511)) (node (lf 15906709733) (lf 6272640659568023879692) (lf 15906709733) (lf 15906709733))) (node (node (lf 112711552868493) (lf 3342697) (lf 112711552868493) (lf 112711552868493)) (node (lf 1062952877763674276) (lf 918833285130780700) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 13893165191) (lf 113258020143182) (lf 13893165191) (lf 13893165191)) (node (lf 59930564993069) (lf 9002776801278559600660) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 83417800140907063963435012) (lf 92369916461096) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 133603213615283) (lf 6863008537417445982238) (lf 133603213615283) (lf 133603213615283)) (node (lf 1504262753983447054) (lf 1004406082002976804) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 1990771) (lf 8560136018197622521894) (lf 1990771) (lf 1990771))) (node (node (lf 999903581552427150) (lf 6420178585559972954128) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 12148088985) (lf 6641611587432091074604) (lf 12148088985) (lf 12148088985)) (node (lf 2023575) (lf 6124949611188743929864) (lf 2023575) (lf 2023575)) (node (lf 1040497) (lf 9003056046445689634876) (lf 1040497) (lf 1040497))))) (node (node (node (node (lf 155659) (lf 3195149) (lf 155659) (lf 155659)) (node (lf 55528894308389) (lf 6862999522521609830416) (lf 55528894308389) (lf 55528894308389)) (node (lf 138001528627387) (lf 900814491796176940) (lf 138001528627387) (lf 138001528627387)) (node (lf 1663131) (lf 6936723444023752441864) (lf 1663131) (lf 1663131))) (node (node (lf 110511187370119) (lf 3547567) (lf 110511187370119) (lf 110511187370119)) (node (lf 90067113590792198824411146) (lf 918839887301017624) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 140200686117039) (lf 900819989085880374) (lf 140200686117039) (lf 140200686117039)) (node (lf 16577847527) (lf 9002857861673805905932) (lf 16577847527) (lf 16577847527))) (node (node (lf 113809185431687) (lf 3408249) (lf 113809185431687) (lf 113809185431687)) (node (lf 61027123585063) (lf 139650862661660) (lf 61027123585063) (lf 61027123585063)) (node (lf 128107132035209) (lf 846751502306869256) (lf 128107132035209) (lf 128107132035209)) (node (lf 62129856700463) (lf 936839992964333604) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 10268893331) (lf 837769597188259894) (lf 10268893331) (lf 10268893331)) (node (lf 11363716799950764785684) (lf 954849990474891294) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 132505178546321) (lf 1099000915765919782) (lf 132505178546321) (lf 132505178546321)) (node (lf 1103514964915290292) (lf 936852087995072554) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 1597587) (lf 3490079) (lf 1597587) (lf 1597587)) (node (lf 8412526040113757855906) (lf 954842294161932304) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 9224227823600260169882) (lf 819750797746552878) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 106994141370981130044981282) (lf 9002857859474782650376) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1138699) (lf 3408207) (lf 1138699) (lf 1138699)) (node (lf 1417261) (lf 810734797835190300) (lf 1417261) (lf 1417261)) (node (lf 9371806279240076607646) (lf 954865383637680186) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 132506789404841) (lf 8560054940210190172174) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1140973581) (lf 1080971123154092056) (lf 1140973581) (lf 1140973581)) (node (lf 1071961176664227982) (lf 8322482204) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 59928551661581) (lf 950362884863918092) (lf 59928551661581) (lf 59928551661581)) (node (lf 140203773452463) (lf 7010609514903689986084) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 119307280490633) (lf 112163273277516) (lf 119307280490633) (lf 119307280490633)) (node (lf 103915996881045) (lf 9371720700947792756776) (lf 103915996881045) (lf 103915996881045)) (node (lf 12544308434414017740820) (lf 1044951123972915250) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8389615675) (lf 8781496953679609561138) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 10000375941) (lf 3260715) (lf 10000375941) (lf 10000375941)) (node (lf 100617059360903) (lf 1143997876691763224) (lf 100617059360903) (lf 100617059360903)) (node (lf 106115557187765) (lf 1144009971320455214) (lf 106115557187765) (lf 106115557187765)) (node (lf 8929278100447367282850) (lf 6936642381429482881036) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 42333143965709) (lf 3539291) (lf 42333143965709) (lf 42333143965709)) (node (lf 59926403915789) (lf 810742494416699420) (lf 59926403915789) (lf 59926403915789)) (node (lf 125908377247941) (lf 116561118462036) (lf 125908377247941) (lf 125908377247941)) (node (lf 7181262891) (lf 936838892378947604) (lf 7181262891) (lf 7181262891))) (node (node (lf 3422724115) (lf 13087244316) (lf 3422724115) (lf 3422724115)) (node (lf 1466419) (lf 6715398556030482104350) (lf 1466419) (lf 1466419)) (node (lf 130306960629901) (lf 950352989795991572) (lf 130306960629901) (lf 130306960629901)) (node (lf 7584194665) (lf 936842192121839654) (lf 7584194665) (lf 7584194665))) (node (node (lf 4093878285) (lf 756683904920027152) (lf 4093878285) (lf 4093878285)) (node (lf 12282290327) (lf 105564391571496) (lf 12282290327) (lf 12282290327)) (node (lf 1827033) (lf 1071979319612260414) (lf 1827033) (lf 1827033)) (node (lf 140204578889967) (lf 9002866895261339729980) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 10134610055) (lf 3506487) (lf 10134610055) (lf 10134610055)) (node (lf 7046766629) (lf 774702706844860440) (lf 7046766629) (lf 7046766629)) (node (lf 69823216705567) (lf 918833288083767348) (lf 69823216705567) (lf 69823216705567)) (node (lf 16443613413) (lf 6567806579146423091212) (lf 16443613413) (lf 16443613413))) (node (node (lf 7527046280383705464964) (lf 3260781) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1433647) (lf 1144013269854748700) (lf 1433647) (lf 1433647)) (node (lf 40136939708425) (lf 116556555026516) (lf 40136939708425) (lf 40136939708425)) (node (lf 110016382146554406048989228) (lf 9002812830075578630164) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 117108257235091) (lf 1144021519011135528) (lf 117108257235091) (lf 117108257235091)) (node (lf 6863008549520194945170) (lf 864793393640194078) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 131405532717199) (lf 1044951123033391140) (lf 131405532717199) (lf 131405532717199)) (node (lf 16443662515) (lf 936853187238281254) (lf 16443662515) (lf 16443662515))) (node (node (lf 253977) (lf 711647914283483152) (lf 253977) (lf 253977)) (node (lf 105565331554456) (lf 6862999537914772619308) (lf 105565331554456) (lf 105565331554456)) (node (lf 14564270233) (lf 8559919828922833928200) (lf 14564270233) (lf 14564270233)) (node (lf 991345) (lf 1099005866386817128) (lf 991345) (lf 991345))))) (node (node (node (node (lf 1138821) (lf 3326221) (lf 1138821) (lf 1138821)) (node (lf 88255274378863047984037892) (lf 837748703581650960) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 103916399583387) (lf 1080958476622889004) (lf 103916399583387) (lf 103916399583387)) (node (lf 14832795852) (lf 936842190108573704) (lf 14832795852) (lf 14832795852))) (node (node (lf 92919001325701) (lf 3260741) (lf 92919001325701) (lf 92919001325701)) (node (lf 102816082665643) (lf 918817894920978456) (lf 102816082665643) (lf 102816082665643)) (node (lf 140200551866551) (lf 954863184882860086) (lf 140200551866551) (lf 140200551866551)) (node (lf 15503777959) (lf 9003056020057410568204) (lf 15503777959) (lf 15503777959))) (node (node (lf 96217938911371) (lf 3219847) (lf 96217938911371) (lf 96217938911371)) (node (lf 131403384971431) (lf 1080976068271767580) (lf 131403384971431) (lf 131403384971431)) (node (lf 8560226109437932765320) (lf 116012436488200) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 110620845065368920025317422) (lf 6567806592340562624548) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10671546515) (lf 107214598537270) (lf 10671546515) (lf 10671546515)) (node (lf 12148170901) (lf 9372026940224896368670) (lf 12148170901) (lf 12148170901)) (node (lf 1080978823360086160) (lf 950363986388828202) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 8523817079) (lf 9002857878166480322602) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 2483101701) (lf 3260709) (lf 2483101701) (lf 2483101701)) (node (lf 1368103) (lf 1143993478646005776) (lf 1368103) (lf 1368103)) (node (lf 68723570860085) (lf 837765196256067630) (lf 68723570860085) (lf 68723570860085)) (node (lf 1876163) (lf 1062963870396416008) (lf 1876163) (lf 1876163))) (node (node (lf 9597722763) (lf 3375445) (lf 9597722763) (lf 9597722763)) (node (lf 7315234859) (lf 86869471903772) (lf 7315234859) (lf 7315234859)) (node (lf 1614019) (lf 102262903865402) (lf 1614019) (lf 1614019)) (node (lf 128108474212521) (lf 936852086116024334) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 139277) (lf 107212987154460) (lf 139277) (lf 139277)) (node (lf 3154452497) (lf 6641584558137745408030) (lf 3154452497) (lf 3154452497)) (node (lf 114912724082829) (lf 1099000914021089292) (lf 114912724082829) (lf 114912724082829)) (node (lf 8855513644349823500462) (lf 8707709969688055742500) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 2080612379) (lf 13087244408) (lf 2080612379) (lf 2080612379)) (node (lf 1499191) (lf 783718702192640040) (lf 1499191) (lf 1499191)) (node (lf 121510330671253) (lf 116012436914236) (lf 121510330671253) (lf 121510330671253)) (node (lf 17114816699) (lf 8781505960878864318514) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 13221666949) (lf 3211569) (lf 13221666949) (lf 13221666949)) (node (lf 8486322024707362447522) (lf 6862900447727854010392) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 864795044787683500) (lf 837768494790950964) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 7047258181) (lf 6272631652368769122316) (lf 7047258181) (lf 7047258181))) (node (node (lf 81000833945388945089052676) (lf 3195235) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 103915460059277) (lf 810743593928343580) (lf 103915460059277) (lf 103915460059277)) (node (lf 8412670170696942895236) (lf 12885917816) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906726059) (lf 6567788569145960087572) (lf 15906726059) (lf 15906726059))) (node (node (lf 12013723795) (lf 89620801847326) (lf 12013723795) (lf 12013723795)) (node (lf 63225878454323) (lf 783713204902936606) (lf 63225878454323) (lf 63225878454323)) (node (lf 8707854109071898132620) (lf 1044957719029415956) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507192107217) (lf 7010564480006927826982) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 4228112399) (lf 900799095143366672) (lf 4228112399) (lf 4228112399)) (node (lf 9076653868811560468630) (lf 927833890268758056) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728711) (lf 127558315802728) (lf 1728711) (lf 1728711)) (node (lf 1148555360443678942) (lf 8781532987974186729532) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 13356032135) (lf 3440955) (lf 13356032135) (lf 13356032135)) (node (lf 92919941079177) (lf 8855220865286147522584) (lf 92919941079177) (lf 92919941079177)) (node (lf 69823216607263) (lf 1080962874669400116) (lf 69823216607263) (lf 69823216607263)) (node (lf 16443547813) (lf 8560054939110678544396) (lf 16443547813) (lf 16443547813))) (node (node (lf 1171471) (lf 3211631) (lf 1171471) (lf 1171471)) (node (lf 7449468971) (lf 1080963973643681820) (lf 7449468971) (lf 7449468971)) (node (lf 1477237857281687560) (lf 1144046255204139120) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 132507057873069) (lf 8707709960891962720276) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 117110136316053) (lf 1080958476085649452) (lf 117110136316053) (lf 117110136316053)) (node (lf 8929061901273685835922) (lf 9371783745845017919518) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8781650092566125297806) (lf 1071979317867429924) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9224480056519836713138) (lf 1071971071664439334) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 237585) (lf 756683910288834576) (lf 237585) (lf 237585)) (node (lf 1531963) (lf 8855247897879028072492) (lf 1531963) (lf 1531963)) (node (lf 1827037) (lf 6051198663690790535176) (lf 1827037) (lf 1827037)) (lf 3252619)))) (node (node (node (node (lf 1138823) (lf 3277077) (lf 1138823) (lf 1138823)) (node (lf 95119098552453) (lf 105562780925968) (lf 95119098552453) (lf 95119098552453)) (node (lf 138001528610987) (lf 1144008871808827436) (lf 138001528610987) (lf 138001528610987)) (node (lf 843877) (lf 8707664918298619166728) (lf 843877) (lf 843877))) (node (node (lf 110512261177481) (lf 3424585) (lf 110512261177481) (lf 110512261177481)) (node (lf 129205167038635) (lf 9371900836136794882072) (lf 129205167038635) (lf 129205167038635)) (node (lf 105015642808479) (lf 1144014369366933558) (lf 105015642808479) (lf 105015642808479)) (node (lf 66528037642281) (lf 6567779558648170446862) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 113811198828687) (lf 3408255) (lf 113811198828687) (lf 113811198828687)) (node (lf 105015105872015) (lf 1080977167783411740) (lf 105015105872015) (lf 105015105872015)) (node (lf 5302231115) (lf 1062972116733624328) (lf 5302231115) (lf 5302231115)) (node (lf 132507192090799) (lf 8560054952304818077732) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12282159239) (lf 102265521143866) (lf 12282159239) (lf 12282159239)) (node (lf 99517816152213) (lf 6420241649148895789096) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728707) (lf 1044951123436044330) (lf 1728707) (lf 1728707)) (node (lf 16577880247) (lf 1044949474168602666) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 4630618117) (lf 3211559) (lf 4630618117) (lf 4630618117)) (node (lf 88859811120685952419553314) (lf 774702701744455704) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 33538661785629) (lf 105564794224686) (lf 33538661785629) (lf 33538661785629)) (node (lf 1892547) (lf 5460875833932270125068) (lf 1892547) (lf 1892547))) (node (node (lf 10403045515) (lf 3490133) (lf 10403045515) (lf 10403045515)) (node (lf 33538124898317) (lf 783718697226534940) (lf 33538124898317) (lf 33538124898317)) (node (lf 46734412161093) (lf 109964048662600) (lf 46734412161093) (lf 46734412161093)) (node (lf 8855486620552901755048) (lf 9002857862773317533710) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 114908697059465) (lf 100066497314844) (lf 114908697059465) (lf 114908697059465)) (node (lf 7583670289) (lf 756691606870229022) (lf 7583670289) (lf 7583670289)) (node (lf 130306155323589) (lf 1004396184921784334) (lf 130306155323589) (lf 130306155323589)) (node (lf 1974385) (lf 9002866882067200196644) (lf 1974385) (lf 1974385))) (node (node (lf 10671579275) (lf 5829855753602429288464) (lf 10671579275) (lf 10671579275)) (node (lf 11437512784544503578662) (lf 7822230227550390878248) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 8117540287063797563540) (lf 1062952873400885308) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8389566573) (lf 1098992670234017842) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 1006706695) (lf 3195187) (lf 1006706695) (lf 1006706695)) (node (lf 1384489) (lf 8855148807692109463576) (lf 1384489) (lf 1384489)) (node (lf 103916332548268) (lf 954868686199095348) (lf 103916332548268) (lf 103916332548268)) (node (lf 7315693605) (lf 936838891842076684) (lf 7315693605) (lf 7315693605))) (node (node (lf 95117487743115) (lf 3178857) (lf 95117487743115) (lf 95117487743115)) (node (lf 130304812884133) (lf 95665565057052) (lf 130304812884133) (lf 130304812884133)) (node (lf 13893181639) (lf 112158508515404) (lf 13893181639) (lf 13893181639)) (node (lf 16846250155) (lf 9002758786880050085908) (lf 16846250155) (lf 16846250155))) (node (node (lf 29139004497941) (lf 1144021518340046878) (lf 29139004497941) (lf 29139004497941)) (node (lf 92487031319405306755432466) (lf 8855247890182446678046) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 61028197556239) (lf 950352990869733412) (lf 61028197556239) (lf 61028197556239)) (node (lf 1085498367919587536) (lf 9002812839971183280166) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 105014031999119) (lf 79173158928400) (lf 105014031999119) (lf 105014031999119)) (node (lf 12953510041) (lf 9372026945722454507560) (lf 12953510041) (lf 12953510041)) (node (lf 2023647) (lf 1099005867393450088) (lf 2023647) (lf 2023647)) (node (lf 9408965512754617893054) (lf 1071971073140834364) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 79790579942186610048679940) (lf 3195197) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128104447402121) (lf 810731504132325400) (lf 128104447402121) (lf 128104447402121)) (node (lf 11732696719070564040734) (lf 1144013269855338548) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 7449944167) (lf 8560090967907697573900) (lf 7449944167) (lf 7449944167))) (node (node (lf 43433863667727) (lf 3342703) (lf 43433863667727) (lf 43433863667727)) (node (lf 4228243471) (lf 1080966172666970140) (lf 4228243471) (lf 4228243471)) (node (lf 128106595147913) (lf 1004380791356112904) (lf 128106595147913) (lf 128106595147913)) (node (lf 132507057627309) (lf 1044949472692207636) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 954862087250813074) (lf 95668451344430) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 64325524299827) (lf 105563720450078) (lf 64325524299827) (lf 64325524299827)) (node (lf 132505178595533) (lf 1004400584578973734) (lf 132505178595533) (lf 132505178595533)) (node (lf 66528305913909) (lf 8781713119864653971494) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 352291) (lf 7527046280379342618640) (lf 352291) (lf 352291)) (node (lf 33539064422427) (lf 819749698234925100) (lf 33539064422427) (lf 33539064422427)) (node (lf 1810587) (lf 9002677715489687502856) (lf 1810587) (lf 1810587)) (lf 3350935))))) (node (node (node (node (node (lf 90119) (lf 3293449) (lf 90119) (lf 90119)) (node (lf 1466531) (lf 8855220860888101011472) (lf 1466531) (lf 1466531)) (node (lf 105016045559987) (lf 105564659974188) (lf 105016045559987) (lf 105016045559987)) (node (lf 2056403) (lf 936838891573641224) (lf 2056403) (lf 2056403))) (node (node (lf 84122371432583) (lf 3277119) (lf 84122371432583) (lf 84122371432583)) (node (lf 1044928033423917192) (lf 837753101628162072) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 106115691372703) (lf 105565331062838) (lf 106115691372703) (lf 106115691372703)) (node (lf 16577798375) (lf 8560136003903971360780) (lf 16577798375) (lf 16577798375))) (node (node (lf 113809185431691) (lf 3309941) (lf 113809185431691) (lf 113809185431691)) (node (lf 61026049810471) (lf 131954281152540) (lf 61026049810471) (lf 61026049810471)) (node (lf 128106595131529) (lf 950352988990685192) (lf 128106595131529) (lf 128106595131529)) (node (lf 1067481769849749676) (lf 6567788577942053109796) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 3691192343) (lf 107214464286772) (lf 3691192343) (lf 3691192343)) (node (lf 64325524299813) (lf 9371864810638310735902) (lf 64325524299813) (lf 64325524299813)) (node (lf 132505178579145) (lf 1044957720237375526) (lf 132505178579145) (lf 132505178579145)) (node (lf 134706416615636) (lf 8707664936990316838954) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 1335435) (lf 3522845) (lf 1335435) (lf 1335435)) (node (lf 125906229502117) (lf 918813496874467344) (lf 125906229502117) (lf 125906229502117)) (node (lf 9224227824150620029082) (lf 810743598760230958) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 942183) (lf 8560136001704948105224) (lf 942183) (lf 942183))) (node (node (lf 7379454317793297612932) (lf 3457357) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8633859947400709554314) (lf 1143997876692516888) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 9371810785588751548574) (lf 105565599531066) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 108807751488355205487591464) (lf 8707610878401625505806) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 7600842271574581174406) (lf 878294295977984016) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1071961176664260774) (lf 131949449314332) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 15772278987) (lf 1004393985764278284) (lf 15772278987) (lf 15772278987)) (node (lf 132507191861423) (lf 8560090981101837107236) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 10268893333) (lf 12886237308) (lf 10268893333) (lf 10268893333)) (node (lf 12148056213) (lf 7527046293573482151976) (lf 12148056213) (lf 12148056213)) (node (lf 1531287650685304900) (lf 1098994318964588586) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 8121131113) (lf 7010609522600271380530) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 10000343173) (lf 3162411) (lf 10000343173) (lf 10000343173)) (node (lf 96218610196615) (lf 1080947480969052184) (lf 96218610196615) (lf 96218610196615)) (node (lf 11658900734477227950124) (lf 1080959576402952238) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 1990851) (lf 6051198665889813790732) (lf 1990851) (lf 1990851))) (node (node (lf 7453250302387237781643) (lf 3359067) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4094009357) (lf 92367030124572) (lf 4094009357) (lf 4094009357)) (node (lf 125907840344261) (lf 113262583545934) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449976939) (lf 6567779561946705330196) (lf 7449976939) (lf 7449976939))) (node (node (lf 114358941237384) (lf 10939727900) (lf 114358941237384) (lf 114358941237384)) (node (lf 1369155862459154448) (lf 774706005379743774) (lf 1369155862459154448) (lf 1369155862459154448)) (node (lf 130306960629957) (lf 1071979316391034894) (lf 130306960629957) (lf 130306960629957)) (node (lf 7584211049) (lf 6567806593440074252326) (lf 7584211049) (lf 7584211049))) (node (node (lf 15944730714125) (lf 684626316250775568) (lf 15944730714125) (lf 15944730714125)) (node (lf 12282388631) (lf 837761897721184296) (lf 12282388631) (lf 12282388631)) (node (lf 974871) (lf 1099000917242314812) (lf 974871) (lf 974871)) (node (lf 2089087) (lf 936853188714676284) (lf 2089087) (lf 2089087)))) (node (node (node (lf 10134560903) (lf 3522869) (lf 10134560903) (lf 10134560903)) (node (lf 7046766631) (lf 8855193843688383250456) (lf 7046766631) (lf 7046766631)) (node (lf 69823216705591) (lf 900818889574252596) (lf 69823216705591) (lf 69823216705591)) (node (lf 16443580645) (lf 6936723446222775697420) (lf 16443580645) (lf 16443580645))) (node (node (lf 112711552835717) (lf 3178861) (lf 112711552835717) (lf 112711552835717)) (node (lf 1062944631225090188) (lf 1080962874132037660) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8486430125394151096454) (lf 1144027563506466894) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129722466349) (lf 6936777493816350752788) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 83418980840616371454885892) (lf 107213658980392) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 102816619585683) (lf 864791194616905758) (lf 102816619585683) (lf 102816619585683)) (node (lf 114912858300559) (lf 1004407181514620964) (lf 114912858300559) (lf 114912858300559)) (node (lf 7852679219) (lf 8707709970787567370278) (lf 7852679219) (lf 7852679219))) (node (node (lf 8191210140077751713934) (lf 6641539514444890226704) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953395353) (lf 6862972516317008347180) (lf 12953395353) (lf 12953395353)) (node (lf 9076798002143725928598) (lf 6272523563778688778248) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8389599345) (lf 8781713131959281877052) (lf 8389599345) (lf 8389599345))))) (node (node (node (node (lf 548875) (lf 3244301) (lf 548875) (lf 548875)) (node (lf 55528088969221) (lf 8855247882485865283600) (lf 55528088969221) (lf 55528088969221)) (node (lf 103916399648939) (lf 8855355984270085161004) (lf 103916399648939) (lf 103916399648939)) (node (lf 2056347) (lf 936839991085285384) (lf 2056347) (lf 2056347))) (node (node (lf 110512261111943) (lf 3178821) (lf 110512261111943) (lf 110512261111943)) (node (lf 90068884532267570048622626) (lf 105563317796888) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 140200686117023) (lf 918834387595395126) (lf 140200686117023) (lf 140200686117023)) (node (lf 16040911047) (lf 8707718963693170966540) (lf 16040911047) (lf 16040911047))) (node (node (lf 96217938927759) (lf 3449251) (lf 96217938927759) (lf 96217938927759)) (node (lf 61026049777679) (lf 1080973869248479260) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107668906121) (lf 1004406080123928584) (lf 128107668906121) (lf 128107668906121)) (node (lf 69826438324303) (lf 8560036937906308562980) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10671562903) (lf 100066497855542) (lf 10671562903) (lf 10671562903)) (node (lf 11363716799950764670996) (lf 954849990743326750) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1080978823360118984) (lf 950357389318963242) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 1103514964915290292) (lf 8560136020396645777450) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 7158066364012550996100) (lf 3178789) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8412490009117514285188) (lf 1080943083460100112) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1548349) (lf 819750798014988334) (lf 1548349) (lf 1548349)) (node (lf 1892581) (lf 936853185225015304) (lf 1892581) (lf 1892581))) (node (node (lf 1006739467) (lf 3440975) (lf 1006739467) (lf 1006739467)) (node (lf 3020251173) (lf 837756396002066460) (lf 3020251173) (lf 3020251173)) (node (lf 12953575613) (lf 954865383906115642) (lf 12953575613) (lf 12953575613)) (node (lf 128108608430249) (lf 6936777490517815869454) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1140973577) (lf 107212585238552) (lf 1140973577) (lf 1140973577)) (node (lf 3154485289) (lf 139646433427484) (lf 3154485289) (lf 3154485289)) (node (lf 1495237412451287052) (lf 1004406080392364044) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 140203773255855) (lf 7231970443788607258660) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 14563877013) (lf 116561319788628) (lf 14563877013) (lf 14563877013)) (node (lf 134702859460773) (lf 6641611585233067819048) (lf 134702859460773) (lf 134702859460773)) (node (lf 134705007239381) (lf 1044957721042681906) (lf 134705007239381) (lf 134705007239381)) (node (lf 8523833403) (lf 9002857882564526833714) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 11074117765) (lf 3309867) (lf 11074117765) (lf 11074117765)) (node (lf 127005875364007) (lf 6198817661073102192664) (lf 127005875364007) (lf 127005875364007)) (node (lf 106115557187757) (lf 819754096281436212) (lf 106115557187757) (lf 106115557187757)) (node (lf 1876069) (lf 936830095748923404) (lf 1876069) (lf 1876069))) (node (node (lf 42334217707533) (lf 3318163) (lf 42334217707533) (lf 42334217707533)) (node (lf 103915460059301) (lf 105564659351580) (lf 103915460059301) (lf 103915460059301)) (node (lf 8412670172896167502018) (lf 131954281218160) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040960235) (lf 8560027921910960783380) (lf 16040960235) (lf 16040960235))) (node (node (lf 10134659219) (lf 756694358199435294) (lf 10134659219) (lf 10134659219)) (node (lf 32439284441139) (lf 6862972508620426952734) (lf 32439284441139) (lf 32439284441139)) (node (lf 8707854109071898132676) (lf 950362885400789012) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 925805) (lf 8560054953404329705510) (lf 925805) (lf 925805))) (node (node (lf 33537050976269) (lf 810727101253779472) (lf 33537050976269) (lf 33537050976269)) (node (lf 16577388711) (lf 1144019869743693864) (lf 16577388711) (lf 16577388711)) (node (lf 1777863) (lf 1099000917376532542) (lf 1777863) (lf 1777863)) (node (lf 140204578889919) (lf 936856487249608764) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 11208351879) (lf 3522871) (lf 11208351879) (lf 11208351879)) (node (lf 57727112224777) (lf 774702707113295896) (lf 57727112224777) (lf 57727112224777)) (node (lf 34638307647519) (lf 927840487338524724) (lf 34638307647519) (lf 34638307647519)) (node (lf 15906676933) (lf 6936741460621285212172) (lf 15906676933) (lf 15906676933))) (node (node (lf 918828891648401546) (lf 3309933) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 3154468903) (lf 837769590141796380) (lf 3154468903) (lf 3154468903)) (node (lf 57729259986953) (lf 1144030862041350228) (lf 57729259986953) (lf 57729259986953)) (node (lf 110016824868412175078228012) (lf 7231970434992514236436) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 117110136283283) (lf 918828887084204067) (lf 117110136283283) (lf 117110136283283)) (node (lf 8929061901273753084066) (lf 8855274911780210950174) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 131405532684431) (lf 1044957720103157796) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846348531) (lf 8707718977986822127654) (lf 16846348531) (lf 16846348531))) (node (node (lf 253969) (lf 9371657637358869921808) (lf 253969) (lf 253969)) (node (lf 100067639099544) (lf 864790096044785708) (lf 100067639099544) (lf 100067639099544)) (node (lf 1007691) (lf 8707493781512778776584) (lf 1007691) (lf 1007691)) (node (lf 3187075) (lf 9003074085033454960744) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204357) (lf 3162383) (lf 1204357) (lf 1204357)) (node (lf 88255274414891845003001860) (lf 837748703850086416) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 138001394393259) (lf 1080958476891324460) (lf 138001394393259) (lf 138001394393259)) (node (lf 1827023) (lf 8707628889501600137224) (lf 1827023) (lf 1827023))) (node (node (lf 110512261111941) (lf 3293509) (lf 110512261111941) (lf 110512261111941)) (node (lf 96218878664843) (lf 918817895189413912) (lf 96218878664843) (lf 96218878664843)) (node (lf 105015911243935) (lf 1080963974181027894) (lf 105015911243935) (lf 105015911243935)) (node (lf 9076870068535266164902) (lf 9003074034455920082956) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 113810124955787) (lf 3416479) (lf 113810124955787) (lf 113810124955787)) (node (lf 105015105904783) (lf 112158239719452) (lf 105015105904783) (lf 105015105904783)) (node (lf 8560262138234951729288) (lf 122609506254856) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 110621361578709332567638062) (lf 6936741473815424745508) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 12282159251) (lf 107215270133818) (lf 12282159251) (lf 12282159251)) (node (lf 16443154611) (lf 86869741076510) (lf 16443154611) (lf 16443154611)) (node (lf 1080978823225868432) (lf 1004407181917274154) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 8121147447) (lf 8560145027595900534826) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 4630585349) (lf 3309861) (lf 4630585349) (lf 4630585349)) (node (lf 30239724216359) (lf 1143993478646038544) (lf 30239724216359) (lf 30239724216359)) (node (lf 33539064438813) (lf 9371783754641110941742) (lf 33539064438813) (lf 33539064438813)) (node (lf 1876131) (lf 1071971069651173384) (lf 1876131) (lf 1876131))) (node (node (lf 10403029131) (lf 3391829) (lf 10403029131) (lf 10403029131)) (node (lf 33538124898341) (lf 86869740339228) (lf 33538124898341) (lf 33538124898341)) (node (lf 1630403) (lf 1144016568390189114) (lf 1630403) (lf 1630403)) (node (lf 132506789159081) (lf 8560136005003482988558) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 139273) (lf 92369915805724) (lf 139273) (lf 139273)) (node (lf 7583686697) (lf 6862945487022662680606) (lf 7583686697) (lf 7583686697)) (node (lf 130305886871749) (lf 1004392886386851854) (lf 130305886871749) (lf 130305886871749)) (node (lf 9372026984762365821102) (lf 8781496945983028166692) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 3959660571) (lf 139651063988344) (lf 3959660571) (lf 3959660571)) (node (lf 34638307680295) (lf 783718702461075496) (lf 34638307680295) (lf 34638307680295)) (node (lf 134705007206549) (lf 122609506680892) (lf 134705007206549) (lf 134705007206549)) (node (lf 16846315707) (lf 9002866889763781591090) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 13221798021) (lf 3244337) (lf 13221798021) (lf 13221798021)) (node (lf 8486285992611741450374) (lf 864778000074522648) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 864795044787683500) (lf 837768495059386420) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 7047258149) (lf 6567779557548658819084) (lf 7047258149) (lf 7047258149))) (node (node (lf 81000834017446539126980612) (lf 3228003) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304812884139) (lf 819750793317302300) (lf 130304812884139) (lf 130304812884139)) (node (lf 8412670172895966150788) (lf 139650862661752) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16846282987) (lf 6936723450620822208532) (lf 16846282987) (lf 16846282987))) (node (node (lf 12013756563) (lf 107212987891742) (lf 12013756563) (lf 12013756563)) (node (lf 92484965266054652776169490) (lf 9371729702649489375262) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 8707854107422429315212) (lf 1062972117538930708) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507192074449) (lf 936846590168416294) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10551816850382935736334) (lf 918813493921284112) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12953510069) (lf 954855488033030184) (lf 12953510069) (lf 12953510069)) (node (lf 2023635) (lf 1062977070374420584) (lf 2023635) (lf 2023635)) (node (lf 1148555360443547838) (lf 9002893916859104002108) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 7305658333200028598407) (lf 3506491) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 128104447402149) (lf 783709906099617816) (lf 128104447402149) (lf 128104447402149)) (node (lf 11732412989545260630046) (lf 1080962874937835572) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15369543845) (lf 8707628891700623392780) (lf 15369543845) (lf 15369543845))) (node (node (lf 43431850270731) (lf 3244399) (lf 43431850270731) (lf 43431850270731)) (node (lf 4228243495) (lf 100063611633692) (lf 4228243495) (lf 4228243495)) (node (lf 128106595147973) (lf 1144046255204171888) (lf 128106595147973) (lf 128106595147973)) (node (lf 130307900154029) (lf 9002857866071852417044) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 117110136283269) (lf 94568939716652) (lf 117110136283269) (lf 117110136283269)) (node (lf 1482805) (lf 918839887703670814) (lf 1482805) (lf 1482805)) (node (lf 8781650092566125265038) (lf 1099000915631702052) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2007157) (lf 8707908129171172032550) (lf 2007157) (lf 2007157))) (node (node (lf 204817) (lf 756683910557270032) (lf 204817) (lf 204817)) (node (lf 34638710399027) (lf 810742498980167724) (lf 34638710399027) (lf 34638710399027)) (node (lf 1810643) (lf 6567707497755597504520) (lf 1810643) (lf 1810643)) (lf 3285391)))) (node (node (node (node (lf 1204359) (lf 3293461) (lf 1204359) (lf 1204359)) (node (lf 125905692598437) (lf 105562780958736) (lf 125905692598437) (lf 125905692598437)) (node (lf 102816351084699) (lf 6862999539014284247086) (lf 102816351084699) (lf 102816351084699)) (node (lf 876645) (lf 9002812823478508863496) (lf 876645) (lf 876645))) (node (node (lf 110512261243017) (lf 3457353) (lf 110512261243017) (lf 110512261243017)) (node (lf 102816082649227) (lf 1080947481506611224) (lf 102816082649227) (lf 102816082649227)) (node (lf 140200551833775) (lf 1144014369366966326) (lf 140200551833775) (lf 140200551833775)) (node (lf 62129453998121) (lf 6936714440123032567822) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 6420178585566483398790) (lf 3441023) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 131404458746023) (lf 113257751363612) (lf 131404458746023) (lf 131404458746023)) (node (lf 7181295691) (lf 1099000913752653832) (lf 7181295691) (lf 7181295691)) (node (lf 140203907735783) (lf 8707628904894762926116) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 6715326495144419672198) (lf 107214866972730) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 134702322573477) (lf 6641602578033813061672) (lf 134702322573477) (lf 134702322573477)) (node (lf 1990867) (lf 1044957720505810986) (lf 1990867) (lf 1990867)) (node (lf 17114783975) (lf 8707908131370195288106) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 2483200005) (lf 3227943) (lf 2483200005) (lf 2483200005)) (node (lf 88859811084653856798556166) (lf 810731499300290584) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 68723570810925) (lf 1144019870146347054) (lf 68723570810925) (lf 68723570810925)) (node (lf 1892515) (lf 6051171644292049518604) (lf 1892515) (lf 1892515))) (node (node (lf 11476787339) (lf 3539285) (lf 11476787339) (lf 11476787339)) (node (lf 59926403964941) (lf 810740295393411100) (lf 59926403964941) (lf 59926403964941)) (node (lf 97926681079912863791333380) (lf 109964048695368) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1049465172316979368) (lf 8560145012202737745934) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 114908697043081) (lf 107214597963804) (lf 114908697043081) (lf 114908697043081)) (node (lf 7583637521) (lf 756691607138664478) (lf 7583637521) (lf 7583637521)) (node (lf 114912724033677) (lf 950362884998135822) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856946281) (lf 1044949473765949476) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12550660251) (lf 6198790635077291409424) (lf 12550660251) (lf 12550660251)) (node (lf 11437512784544503578646) (lf 8855247895680004816936) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9003002018649834406036) (lf 1062965523153518652) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8389566525) (lf 8781695112063214223410) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 2617319431) (lf 3227955) (lf 2617319431) (lf 2617319431)) (node (lf 2751782949) (lf 711652312061558808) (lf 2751782949) (lf 2751782949)) (node (lf 105565801316524) (lf 1080969475765698612) (lf 105565801316524) (lf 105565801316524)) (node (lf 7852564549) (lf 8560027917512914272268) (lf 7852564549) (lf 7852564549))) (node (node (lf 112709673787531) (lf 3211625) (lf 112709673787531) (lf 112709673787531)) (node (lf 130303739076749) (lf 95665833492508) (lf 130303739076749) (lf 130303739076749)) (node (lf 15503794375) (lf 1144026463994839116) (lf 15503794375) (lf 15503794375)) (node (lf 15772246187) (lf 6936741465019331723284) (lf 15772246187) (lf 15772246187))) (node (node (lf 46731190542357) (lf 774711505823563816) (lf 46731190542357) (lf 46731190542357)) (node (lf 92487031319406406267060242) (lf 810734802398773278) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1504262753983479878) (lf 1004396186398179364) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 132507124990160) (lf 7010609516003201613862) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 999886538786652302) (lf 1143993478645252112) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12282306713) (lf 92367299215400) (lf 12282306713) (lf 12282306713)) (node (lf 1826967) (lf 1099008066416705644) (lf 1826967) (lf 1826967)) (node (lf 8523849849) (lf 1098992670905106492) (lf 8523849849) (lf 8523849849)))) (node (node (node (lf 79791760605864921497911300) (lf 3244349) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11342749833) (lf 864791194214252568) (lf 11342749833) (lf 11342749833)) (node (lf 106115691405487) (lf 864793395250806838) (lf 106115691405487) (lf 106115691405487)) (node (lf 7047274535) (lf 8707664920497642422284) (lf 7047274535) (lf 7047274535))) (node (node (lf 81604190059559036492267526) (lf 3482023) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 7449600047) (lf 102262634922012) (lf 7449600047) (lf 7449600047)) (node (lf 119311039013061) (lf 1004384089891045384) (lf 119311039013061) (lf 119311039013061)) (node (lf 1080994218402152652) (lf 1098992668220751892) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 7822230218758660702340) (lf 107214061633582) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 29140480991253) (lf 105563720482846) (lf 29140480991253) (lf 29140480991253)) (node (lf 114912858316945) (lf 950362886608748582) (lf 114912858316945) (lf 114912858316945)) (node (lf 68727329169461) (lf 6936777505910978658346) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 417827) (lf 8855211853688846254096) (lf 417827) (lf 417827)) (node (lf 67624059232299) (lf 819749698503360556) (lf 67624059232299) (lf 67624059232299)) (node (lf 1827019) (lf 6125057697579801018376) (lf 1827019) (lf 1827019)) (lf 3514795))))))
set_option maxRecDepth 524288 in
private def p35611 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x383c33f90890512386c12e83770402422c3728e3720ba08cc318864f0ce219dc33a82a91c6a38c471c82c90d8e12cc3b38e250c5a102446a8e2f0fe60edc41e823ca0bb0ddc84582ad050238cc1398e0f0cfe42241448e1b04ba0804027822300a637ac6fd82cb058e0e0c0a68e351c4a38e436a82a9081238bc1db8789047a1d94420905d06bd1b961bb908b055a09cc70790890512386c12e82010db60a9c18d83191be638bc03083b7047620ec41e87ef0fe6223c46e87f110ba235437282330062013c02b80531bd638c46fd80af0966053400846e5850238cc1398e0f0cfe0a2470d825d0c9e19c433b86751c6a38c471c874d09661d9c351862d06be1df437280050985422e1568201002a02e41198deb0ce20b2c71a50898512386c56782730d85421e37690858a5614b436c8e30959f0bb41bb8201159e38bc13982811c1e0bec17c8e371be61b6c05f82ab054e102410f82d11c4a0dec1be8dfb1c720b4c838ce331a2a345c71a90710e9a4212838c483090205243b18733023e18ec346806d20e21e32842ce351c4a1d8c3e08cd0a0e316c42dc85e70a2a12dc038856f0d1e139a567c2f704e6383a144c37704020a246fd805320e208cc3198acf1ff1420e15a82c9174f2e9c70a4acf82a60ddc56750818d920a3a83fc3c31c5d41c612e82ad20e2385413982810d8638cc835884720fb1fbc429907b8ea20d0a835c2ad20d541e670a86c305e20f44717506d9c2a0ab412e906ca0e30a246fd815300a60ddc1009071159e0db2838c2d31c6a0ab40a9805304ba080420c829b1c5e41c4323802f00b609cc1408e0f1c660bdc33f874d047e41de1a190739076244c429507182a6014c1bb82011ff22b3e1ef817885130ddc1448e15159e0b3c10f9072959f0ddc1008acf0c6218cc33a8e39071238942078373004a0aa2567c377040208cc00a8017159e0dcc32082a8959f08041bb823320d2013c6f5840f1c4a073c1c48e3920ea0f6c5675069809e37ac00a8201058e0b2c7128e3520a3103c828428986ee0804838828920630acc15a8deb1c6a013c338823285130ddc83483b520e20a04719828904e61b0c707825d040241dc31986710cee088c81883711c6a38c429580250d921d34296828f1bd6211c07687ef0256214c1a2507786ee41d471c86530cfe080411980170062013c02b83711bd638c432084b3207214ac29687071c6941d610086750eda08cc00b8370a0e30a2412e8377055a087c13982811c1e1b0c719867f20ea38d436486510e9a0a3c42387ef11ba239c351900f0ef641c283ac37705ba41ce712838920e338e4837c76d0f1141a6144825d20d20ab4836c2730502383c3618e330cfe08f441e87f3109241ae832828f1bd61b2416f8e34a0d30ddc833c28904ba080413982811c1e1b0c719867f047a20f43f9884920ca37ac02782330ce238d436482b5051d419605882b30519418e41e9061922a212282fc14d06ad41763fb8860a0b708f482cd04b06ad0af60e780b1057a1114146904f10f5415e25a80570cee134a82ac5a30b4a38c4829c4b500ae19dc26a50518daa0aa240fc7fb103d413e4898846a09b08f41ac904b907a245442e4559803a0a9a2a9c5590bf2154a824c8cf1025411e4848892a08b1db41b950438402015c33b822ea083013c074503f91d640f64848832a077197401f821892e32fcc4b8837f1c0e08cc116828104e625bc7194c058dbe03141544be982a61db42078372974f103c7124973817e1a644b882330c6219c41538e3506361d343ae8c0e92df2fa4707869904ce2e9c5f9867f05da25bc4b88973002e00c4027805700a637ac3848e311bf6195481c8e150636301281cc0b1206e1fbc41d8847047a0a341da834f07ea0db470d50379016223c06c81630985301671b87470ec2303a5d3c267174e0f846024be99c1e25c45f486c3206b0be417d8df31c6e02fc819c6db054d40c632786711c6a1b243a6828f205f1bb4423891311cd27f61b6836f002e18cc11947099bd637cc0a1812d13f91c1638286310e1140b60fe8061060a08fa093c6690d710496092801d024d40ae3b6839f0f1940a67038e25070a37ea3a2c74520513fbe5088a2b0efe28ca3a2c7450e823fba814c7451fe13fce3d3902893c7017c33f823e8e9707544f147458e961d147f950298e961ef46795027818a1842705c0bf0daa0aaa704c6910d9e1cea5f3c2b107f62f9a44fc8ff113d1b0e70782ef1c291b06361862f0d8137f6133825f1c1137d66fa8dfd06fe382a6fac383070237d2812c50509ee179a811c6dd054d1dbe2f386110ede19343d987a4a04310ac80fc7b90f6e193228dc1bd005d145628d85cf0a291b6625a85b90ce6135a36bc6d90dae1842354c917116d1a9e354861d0d4d407628e852e8f9f18642f387cf0c211ffe3ff88b2a037185c26e85210af615ca80cc7b50fb1405e290854ea02b0f9c59e50139c1a0bdc71047398db60aaa39bc7390c721cda808c1b70866100a212c41501860aa2211c4250c1e108a807c6c90dd540360ca81bb03cd402e190825aa013199c35c5007837e0782802c34f077d400e2f085d1013e145a800c987130a19327ffc1b301320faa05dce370e8638d205bc0b7017618427fec6450c62014c1194ffb83fa0c241fc828e9ff3054c1b84ff783f208527fac04d01d5) (ReplayFast.packedGroup 6 0xd4482282d305ba386c70a83fb1c4923561bb835504020a4c11880531bf6013c6f58031002e1c24156896f1c6212cc5d9828907ea197c1c183891c3638941b682cf05ba41e470a8e35207202c42968291209e40da149c709055a0d545d98289040219c41498e1511aa37ac16d8e2507f6425470d48d58e120ab41aa8671052638543358e331c6a1d3433a8e39207208a4327862f06ee25bc71884b31766080401e80b10a5a1bb447388eb0fde1fd442388930522130c17686c30b46169412b8dfb003e0602384c35506ee0804116822b0ce2013c71a8c0f0e110d565678bb305120fd41bb820106aa19d4119801700a641146fd8e1b06f6389446a8e15080238bc4b8c4af08ad23561008bb305120fd41bb86750466005c8228e1b00a637ec0278deb00ae005415486d51c6a0b2c4b84355850238cc5678bb30512080471c83551c3642247129095071238547fe8dfa86ab0a04719865304e6383c33f8acf04ba2ecc144837704020d541a783831bf6014c11986710cee38d471884b31ffa385436186c9047a18b441e891511a93ff61bb8ffd00a62ecc14483f504020aa405c908b12e542265678bb305120fd41bb89fd06ee2b3c5d9828907ea0f6c22a49fd840227f2567c25d17660a241fa837704020ab45678e152112386c13982811c1e1b0c719867f212a389416d82dd1bd638d405886c90ca21d348318291076a211c1b787ef0eda23744738e390d461dec807509587ea0ddc1fc8e2f07860dbc1b6876d02a638e41c48dfaa1132b3c70a82ad17660a241a783fb1c4a0b6c16e8deb1c6a02c43649062a10b13a426a50639c2a097413982811c1e1b0c719867f047a418c1484acf843a0ab412e8bb305120b4c16782d11c6a38946f584352112386c1bd8acf06fa0d3c6fd8e3904e60a048428e0f1c6619fc11e86510e9a211437887fd8ffa23c2844cbb3051209741fa8377040242540a98dfb071238e43b6827305020dbc7078e33076a0f0c844509597660a2412e83f506ee08041b683b504e60a041e18e0f1c664226717867f0e9a0bdc84c5067922620ea5d9c1fb1c1e09cc0fe8e1506ee08045d982930ce20b4c1164bb383fe386c0fe8e1504020ab4834822a85270d443848bb31c710a261bb820105120a4c156822d045619c40278e35181f0b2c6f5429386ee0a2410082930ce208b411882dd00a638946fd838906f638e48378e1a85270ddc144896f1c6212cc1008e3506a238e432c90390e122ecc70a8c0f046200c402780531bd637ec058852d206e413c1494c0f85120d4471c87091766385481c8e350cb20ddc4b78e31040218cc3358e330e9a303c6f582db1c4a0df41c487c31c3637ec8078ff911ce41e43f7884720d5303e058852d205e0a4a4b7c20100ae19dc118470986a238e471a83770402410c116822b1c6218bc3358013009e014c7198deb0aa637ec3a6852d181e1c241c1896f0eba386c1e2900aa0730d4471c8e3506ee080436286c70d9238dc70a8bb3208608ac7188015009e0a9c6f58553063614b43844bb39c6a0ddc10082cf05a238946f5837d0712386c6fd805302a608c4319866b0cee3fe41b98e331c62154c1e283c3052a14b47078bb31c5d0d4671a8377040219d41168231002e006c018804f00ae014c6f58e310aa637ec296902b06a21b1436386c91c6e38541678e2506f6386c3b6904506e2193420c8295078a1a147178e0f1c662ece13382f7176540ae71a87fb8e7a1d3405d8e330dcb1a1435d43519c6a196c29684b30cea1bb447588ef0fea1fec44988130986168c0b180d9016238541678e2506f640ac70d4289a1120a2470d825d06ee09cc1408e0f1c6619fc3729039043e087483382cf05a60b447128e3506f60df4328874d1bf638e41a89095001612cc315823f1c6220ec36c87ef0a56239c376435186a2426284ac2811c6638d43a682731c1e19fc12e9095213341dc11e50978fde424284ac2811c6638d43a6865104e6383c33f825d076e38bc84887ef1076234c31686c50d8e38dc849823f00c237ca849c281040202fc18b9071055542464298342a0cf40e437282811c6609cc707867f21120a2470d825d1c2a41b4835835110921fcc41e823f0016419c71a865111b5419e1398e0f050238cc33f825d211240e470a906b10921fcc41e823f0016001c000884b0fea235c42387ef0512386c8368351043e1b941bb82dd05be38946f5837b06fa37ec71c9067211f38c4846c5b90f21419e429880b0caa18b4362905d20ce04d406b50678a561bfa82ec73d068540e637282811c6609cc707867f21120a2470d825d06ee080482e8015002e00c402780570446014c6f58e311bf612cc32a837b0706389471c908d1c2a419c832903906a2212c295852d0fea38d446b862d0d8a1c1a846c14d1c621954259867f12e21b541548707081214ac71783b7047a20ec41e87ef0fe6223c42e84c306be168c3b2878c92e338c46f58e350aa614b44b8505d8dca0a0471982731c1e19fc84482891c3609741bb8201046618c432786710cee19d471a8e311c721d34259876706fa389446d8e1512e602e415480e9081204ac7178345076e215c11e90318fea20fa4b9c201046619dc71886711c6a37ac2a9852d12e61c2246dd0810d92214431687fd11b51b961bb8201055a1b948188e148dcb0ab41408e3304e6)) (q (ReplayFast.packedGroup 6 0x13c05c82330c6219c41538e3506321d343ae8bf492030a4c1398e0f03f60a241d483a71c7237ec3b3814d06b923766f58e3301aa0a244b98bed00a610246fd8e2511b3073c56647f792020a4c1398e0f10f60edc7178449050238cc0fd80d504ba0a2410f821d059e0b4c168821b1c4a38d46f5874d0ca21fdc6fd909105da2b9417c82fb05360a746f98e3720e238e43b387c306ba1e0c0a585a3030121ee2248293050238cc1398e0f0cfe07ec06a825d051208041ac905f06ae188431487671bf6002471c80530762090433a823310760b4c16887ef1c6a37ac473874d210d112614982811c6609cc707867f03f6097442e87f3107a112471782f7076e08f2224c29304ba09cc70782811c6619fc42e87f3107a206442d87ef11ce237406a82890402112457282f905f610246f98e371c4a02fc36d82a7043e0b4c168821b1c6a37ac3a686510d4a13a43fb8dfb212638e43e186f10a5614b482b8e308fef21ec0e7844488930a4c12e82731c1e0a04719867f10ba1fcc41e881910b61fbc06a8289089238e41d48be505a638d43a6909083bb077408f4449852609cc707885d0fe620f40fd825d050238cc33f823f00c237cc05f800b103221843fb88d910b61fbc473887b10a6035414482010ca61d9c31686c5054e0b3c16982d11c4a38d46f587c30e9a112437880cd068920660fd82ed047a08fc1db80611c5e0c5c6f940d5852609741448201055a0354318866b0ce219d47198e351c720b2c15a82c91bd6385471280b9054e0aa417683f52106102470d8e2f03fe1d9c1398e0f0cfe0edc82640d5855a080406a8e25058e37ac027823310320ea471c4819855a035471282c91c6a0ac470a86d504020b1c6f5804f046602e415483f5213e38c485282930512197c139828107260e9c70785151c3637ec0fd90550ece05341ae885b0fde2064480816708861e0a852c041074e37ea84fc04f0a9603c206ac2ad04020354018888081ab0ab410080d51c6a0b2c84f50a38dba1842850c90911d50356156820101aa427e6f5804f1101422e02790698402220282dd073069141660988df29017168c2d28e310a8f12d41aac54b09ad090e259865f0b4a130a06ac2ad213237ec149825d051208041598e150daa0d5471c83af0466422c3839069054e0aa42958e1b05da0fd420481ff029a38bc12180d5025a37cc18d83131c6e383c34183b720b5035684c8dfb075e0a240e480d4848707fc1768007015e37cc18d83131c6e383c34183b720b2090a06ac14d03fe03542a3880b0b461fbc3c7885b0eca0d7284cc20100a60eb41194355855a0acc70a82010daa0d54440c3a10465151e0b380d51036242440745378a8e14dc30843558566385415682890402005402b9069055238c470d83f50966197c2d281ff0ece05341ae885b0fde2064447816701a2130a149c20105260ab41aa822f045a013c6f582c710030e847124355852619c471a82cb059237ac7128351874240aa149c3551c4a0d4471c82930062013c6f580571c62014c6fd87bf10012096489885a9003073c144844b0b4a21fc44087f50fee206c4088167001a41e23fdc80110490a4e1aa8e2506a238e41448201213237ec1498e350cb21f0c3a790a10726386c0ff8767029a427c3f7885b06ba0fec70a90a3045e0b446f581cf0072112c48388830ffa1fea851c66b044e1d8c60b50a1840208c463b866b0ec5241e3c18167103e241a3fdc293213237ec1a88e390b46169471884b50ff5427e1a88e3906aa38941498e350f86196484c8dfb0512239c48087830b46169471884b50cee1fee26b852b0ff50a4e84c8dfb06aa38941a88e3905120804338822f04620b4c1c98e150526386c0fe83fb0ece05341ae906b10be242442550398f0614ac81c509d8d8e19f4375862d11ce244c469509984020e9c4b782310cd619c471985150ec6426284dc31f1c5d426671a874d074e0a246328bbf0d4231d25d4cba90e0a184c2e15095863a37ca844c68b0d7541e609a80d2a073168c2d284d71c6140de25a84d6a05f01d42f347fb86a238e41aa8e251c6a1f0c32c87fb0de1225625984c30f06225447d890497e71bac46ac343176623a21aac3a106a238e4144896f1c62197c46a866b0ce238cc71a874d205637ac2a9852d17e60b3c70a829306a940ae100804f05b608aa1aac6c903fa02c4296835491ab0d4471c896f1c62197c2598201045a08c416782db05ba00c40298e15052637ac71a8dfb03fa02c4364852d0b4a0a4426188471226223a1a8c2010cea0d4446a8e25075e0b3c1164ffd80de095a607c80d1767245442a4ae585da080417d82f91c6e37cc05f8738959f094c12a801d0c720aaa46ac3510e120b4433a82d3040223546f58e350512015c11280531c62154c6fd852d039e2b92384c67504021c221a8c67504020d44384c3a904590d4633a820106a21c24174804f11ab0ea411847099c2a0d4471a86c90cea40ac14981fd075e0b6c4b78deb1c6202c4296865b06ab40bc14843519c2a19d410082dd1c4a0d441fa83fb1c360e7c822801704610d461d483508527385436182f3052601bc6f9435185be37ac16e8e251c2a07f433a8289040208c400980531bf60af4149ce1504020bb436182f504ae1a4471b428984020ddc5d9828907ea0d5438482ad052608c400b88d51c72) (ReplayFast.packedGroup 6 0x383c149825d089238540fe86c3050238cc33f88d710921fcc41e823d076e38bc8168df3108e1fbc42980d512e30c8c46d48d79c1e0a4c1408e330cfe11243618e1501aa097414488d715aa0fd41fd84011c4a38bc1d0897095ab07f4147828d0c52001c006823f20960d7246bc4491c2a07f483588d707f602c471282db1bd528360fe883b108e08fc003829092f704d46f5480d922a2032440c011007237ea110c7c31c71002e44082211c36002c012801508921b0c7078e1503fa0a4c12e820105020e4c71982330cfe18cc11e83b506e122061108e1b001602b400a84490d8638540fe80d5040220f43f9884905221b2471a8671072608ca110c00b015a005422486c31c2a07f406a8201044220f43f98849051a0a441fd86c91c4a38d43388880844302b44bd822108921b0c7078e1503fa0354149825d047a40b41db8df31c5e0a041918e331c6e1d1c36582911003425c423400b9c1e0a4c40084490d8602b40058e1b11ae21243f9883d108e1fbc42982211c1e38540fe80d50526097411e902d076e37cc7178281064638cc46dce370e8e0d0a46bc4491c2a07f406a906b05220fec3648e2505ba38d2005c0ad08921b0c7078e1503fa0354149825d11b625ec0058e3505d21b2405a82911be6212c818902c801725ec46d8e250526086c10f8221015a009422486c31c1e38540fe80d504ba080468a8d17140608f411f902d076a002c6f9836d06e202f41fa87b7085219043b2876d051a0c8c71c884b1c6e1fd436588d70c5a194c32f8e331c6214dc82b86b70dfd280e149821b089238540fe8201107a1fcc4248ad492f7383c400829291b70a4c056802508921b0c70a81fd01aa0b7471a86c9052221243f9883d11b60ed483148db85ba38d4149821b08921b0c7078e1501aa0974100836d06e20fd43b2876d1c72196440081fd047e002c46d4221815a009422486c31c1e38540fe80d505260a241008221043625ec1408e330cfe280c5068e2505ba38d436486510522418c42583b50fea0dc446b87650c59283650182930442086c01284490d8638540fe8201141a2b5683583f507f241fc1b64a0d85260a0471984490d860a24110821b01aa097442387ef10a641743a88c229407383c14982811c6619fc110821b043e02b401484490d8638540fe80d504ba0a241008e1b12ea38941fd8c1f051a070c8108849109618ec3f987f5107a217c11f800906ba27ee3b387891c7125d614982811c66086c22486c31c2a07f406a825d05120b6c16e8deb1c6a1b243a686510522211c3f7885311ce0d1437680cd15a924a624487328443383c1498221100319fc1408e32873b1f0c71a4221815a112470a81fd01aa1b0c11083f5051a21243f9883d05122f94707829304ba40b46f980b5074e37ec4008deb089238540fe82890579088622486c3044237cc06a8131028e27ea110c4491c2a03541448be5016a37ac1108e2517ce386c1ce8dfb039e2b2a110c29301aa0a245f28221213237ec0e48aca91bb03541448be5089238541d083931c4a2f9c70d487b85fe0d0a224c0d50526097410082730502383c71981fb0cfe11241fa8ae510f61b6c49482d11bd62374155831b1be60184096823f12e720ec48988530681237649482d110f61b6c46e829304e6383c14b80bf15cd24a643d86db11ba11241fa8293050238cc06a82010552005405c897290f70a4c1398e0f03f60a0471980d51c6e1d1c43d821b07420ea41c98e251c72386c329876711ba1b5471a875d0f8625d484e48dd8742389422483931c360fdc71783a71bf60534149821b07ea0a0471982731c1e19fc0fd80d504ba080415282a910320c5c05680b9107a37cc0a18deb0fe60184096892900721fc4008487b85260a047198e370e8e11241fa80d50512080443d8bf50eba19c436a8233002a0aa243dc293050238cc71b874704e6383c22483f515ca0a2416782d305a2389471a90350eba37ac43d8e1b07ee38bc18b8df311b3050c0968a0e90f70a4c1408e330e8e1b1c1fa8293050238cc32880d504ba0a241008c5f17e60f6c3e1836f0eda38e2224c29304e6383c2248e1b072621ec46c88dd05a640d246cc2930892386c1c9887b050238cc71b87470512236416982950eba314a46cc293050238cc43d8e370e8e112470d839301aa0a241008bed17ea103c3ae8e250ce208cc02780531bd623646fd487b8892386c1c98293050238cc1398e0f0cfe07ec06a825d0db621ec6f9806105f208fc41d87ef10a6280c50683430e7a1d3471a904d8ce21c02506cdf305120b4414a8deb028604b45064a0391ba0b44573487b8db60e4c14982731c1e0a2410080bf06360a9c39c82d1083237ac71782f70fef052409a8a0288931124480829304ba09cc70782811c6619fc3fb87ef1076206446e82d3206a1b6c168887b15cd40d614982811c6638d43a682731c1e0a2471b875d05f6308a573cdeb051237cc0a1812d05f2280a43dc29304e6383c224890104ba0a04719867f0fee1fbc41d881911ba0b4c3b18293050238cc1398e0f0892240412e867f0fee1fbc41d881911ba0b4c71a874d059e3894168821f10f60edc717828915ce424c71c87c318ed2b9e6f58e251bf6073c57348dd81aa0a24100903517c91fde2248901052609cc707887b076e38bc1408e3301aa0a2410087f711ba))) (q (q (ReplayFast.packedGroup 6 0x193c3c440d98016381c0fc842f0582036471c83970eda0d3471a865d0426085481480431c6219cc2dc878c869b081c3b683c7072e002c70381f91a2a345c33681550422085481486630cae3fe47188e33079212d402a85b9204a13520aac66d0016381c0188043007e00ec7188dfb1bd612d42dc835481b307e433083870425018e707834d040e002c70381f91076211c4ba815506ee0e541c883971bf6389471c803f05820844419890911d61b8c06c8e1513f60ffc1fc83fd073a1efc0058e0703f200fc108883511f624143308d130dde0a4431286290d9a08f411f878100c61e5c1df85f310d2245c46446ef8016381c33081f9000e02c411f8deb0c4e19fc3c18e330b4a1994718805110150e760058e070cc20b0471a87c30e9e403a06cc00b1c0e07e471282c1007e0844419890911d6198406c86db0daa0e7457240d98016381c0fc8e25058200fc10888331212203c418891510aa1bbc6f581cf01a637cc05f82a905560bac18d8e370d060d0c11f8747000e38cc33280d88ddf002c70381f9058200fc108883511f62414419890911d620c448a88550cc202e415482ab05b238d43e18ae5063637cc0308341047e04ac31286270dde1e0c29585a501d601447184ae59c6a38dc05d897b8d8e1baa069c0af025a034a371c00b1c0e07e41608dfb007e0844419890910fe20c448a88551c72211c7078d1507ea135c4fd8e351c2a1b54371866f0cca38c41438343088a169439e81cf1bd60b645d44975910a211c41d82070016381c0fc83b512ea0f0c11d867b0c3a18943418e2f0002001c0308e371be625ec10a82911062385448a86db063602fc42a82ab07ea0d0c23c873d0f8e1cca4bdc2070016381c15682c305820abc6f58e251c2a02e4207831b0545055670782070016381c0aa836d06e218cc320876d1c722b940058e070cc20fd442381f913f638542078e25070e084c4188833122a242442a887f06860d0426b873d1c6a1c0416c897a93f7211c41d828f051a1894003823e8dc70fd41a184450e7a073c38082d91bd5135e1fa800b1c0e07e48408e15081e38943e1844682ab211c70782070016381c0fc8025002e00b40a5815702aa054c6fd803f0dc627ec1b786330c821d943b987710eda38e4330838b042e20cc41a890911f623ac40e890515ce2cd41548b451c4a0b5c71a84d70f7a1e0a26bc00b1c0e198468a8d170b46169471884d509ae40942958e330e9a1bb25a2c00b1c0e0e2c3308b451c6a1f0c81c86ee968b002c703838b007e345468b82d91bd6073c0b385a30b4a38c429b84d6966b002c703803f03f20e2c3308217106a23ec482881d108e20ec70a8a0d051e0a443418007016202cc71b823b1bd637cc59a8b451c4a0b9440587830876059a5a2c00b1c0e00fc0fc838b0cc2085c419890911d60b8471a874f0f7a403a59acd1717ca0c8c717846503c22d12573c00b1c0e0ab415782a91c2927ee0058e0713f62b9616082af174d27ee1fa800b1c0e37ec01f81f9051e38542078e2520520844419890910fe072c22246e38016381c0a98dfb007e005c01288471076383c0fc861f0c4a08f411f800700c237cc4fd83f5140638542078e2520520b0410b883110662454484885510fe0d0c1a08445088e04ac0e78deb0dc603a416c8e34940707e4157828c93f7187c362800b1c0e054c6fd803f02aa055c012820703f2345c1b786330c761dcc3b8876d1c720e2c10b8831106624544848855101e27ec71a8a03050e2ebc5dc80d91c2a1b2c71b83231c5e11940f08b3493f71b1436489fb15ab0aac70a4a038016381c1c586c51a2a345c50182ab1c2a1b2c71b87530e6a15bc2f386b9204a17a471885a51841280e0058e07007e07e430f8217106624244078831122a21543628d1701b2385436582af1c6e0a341918e2f08ca119c3eb81e116c503660058e07007e0aa416c82ad05ae37ac71281cf01b20d0c295873d0dfd27ee36486c71c2a0c6c71b49758016381c0fc83b5078a383c12f823c878f0e5c1e3815506e125c639e86ba920317a42f348dd8cca1aea46bc0550b720602440c64d0dea1aea3fbc7f31c611fd603a82588fe7002c703837f070237ec71c87ef80aa1b62149c3770406002c7038e2520520de41c38e1b1c720f143b68ff880170a4c139800a88930a44007862c8513242447040d583860704017400b8526097406a84491c2a383c36182811c6619fc005907d1419002e3f7839301aa0a240058bef05121fbc1c9800b01aa0a4c1408e3307b62fdc83a87a71c7118ae0fe83f90579002e2248e150d9638dc3648e350c561fbc7078293050238cc33f86c303fa097416e82df1c4a37ac05887f5001638bc1918df300c240b441e8a030fe6052c0a987f11101002e149821d0fde0e4c70782811c6619fc00584490d8638540fe825d051208041fc906b20da0af442483b51bf61fcc0a98ff9107a191c11f805b005d1fd66f587ef0726112436182890fed1fbe7078e1b052609742248e1503fa1b0c1408e330cfe235c42487f3107a08f41db8e2f205a37cc42387ef10a6035446e89710526086c10f84490d8638540fe8e0f04ba0a04719867f1c36235c42487f3107a08fc004800710961fd442f828912ea38941fd835d0eca27ea46ec8d710961fd442f84490d8603541448ad517ca23741fa890095ab) (ReplayFast.packedGroup 6 0x244c1918a0d1c6d1fde22b8e1500160abc703445780c6386c0058e07040a0c6471b8683103220ec48988e7105e115c16182c1058a37ac7128e3508122f9a22bce3700c6386c0058e0703f2084c1bb83791c4a102425784571c6a02ec32e86c70dda085429580430fed115e16b84568427002c70381f90422084c0188043007e00ec32e86611c6237ec6f58e351c72152c36c4be78daa02e416c82a897cb0c8482c4bb3976620c25d4c68b17512ee63368706975f002c7038d151a2e2eba1cec0c30c2103ce103839c81df03bc00a80f2975f198c32e8e311c6a015429b86d88ab31a4436d855904b52ea6037825a974f19cc3c44a0d8d9628325b1ce371be62b56365830b01660a42482c061060a07e45b1823f0c3a1894109890515a92d8e0fc883b107a244c48a882f1092084c30f8ad4969707d45214b4583ea28ea59ac1f313992b560598305052128361838683141925ee03a825692eb12cc29684c292e3184405b853901e12416827882e8ddf004c08f46e3840e0e5c3b683708d9b233c44b45b5a0ce20ba26bc6650e06112631c86ba87ff03c41b5c53b0a9a18421b2caad03da28fa1aac04d02f10d363e48712851b1cfc4bd40d989c200ba031c2070016381c0fc8d151a2e018c12e825f04da383c71983c50d16096400e801f00e603641b6837506ee0e541cb86330c821dc46fd8e3915ce00fc3308219106e1afc46784e9204a225c71881018966169426040d98016381c031825f1c1e09741e2820704da38cc345825900de37cc03980750046007c12a82ed03f2345468b83f501b20dc41bb839507220e5c6fd8e251c7200fc33081010582385410c82a1105e20cc326891312121994423887f09ae38d2080c1f9055e02cc146884b121220cc10c40d98c661dc41b285e707de17b435f4063840e002c70381f900c60f1408083f507fe0bb43668e15055e03641aa86ef04b2389413d8391069a104c71986e30c8e1d941b5876d1c7216d44178913108e234c5018449016638dc1908df28b6b002c70381f91a2a345c1098215071600c4021803b1bf600bc7188deb016e16d40c046e38016381c15782ed040e07e47fc86e31bf638dc01f8321042a37cc41780b31226211c14643558016381c31d86910d1638dc71986570dc503661fa8d151a2e004c00f807500e601bc06c8df30ee21db41b285e706aa38e2366c06302020ffc176800b1c0e0c542078e371c4a0b04366873d01761d1c719866511b309ec84443ff87ea0f14103800b1c0e0ffc06c825304b609ec3488e331c6e195c3a386e31c2a103c20c8e251c5e0b0417f86cc8dc7081c0058e0703f20abc17a86cb051e212c4848833042608541bb803f1ff237ea06cc3f5078a081c0058e070026007400f806f06e237cc1bb8391072e389471c80d9105e20c44198913122a2424423885510fe1b8c70a82f3101702cc50146e38016381c16084191c5e0bf426b83411c6a04ac0968deb05b203a21ffc3f5078a081c68a8d170c760dac3b8876d06ca096c71c801300ea01cc03785e71be60d5470a840f0832107c1498e2f03ce0bf40ea8b4a86ab002c703866103f20bcc15780b3051a212c484883304260e2c6fd81af02f1040603183c5040e002c70381f906aa0ffc371878115ce0aac70a880b0c761d943b6825b04aa38e400f805b00de09ec330836d1be638cc1bb839107c202cc1098e25105e20c44898915108e205c4698855140611241fc8e371c5e4174252873503a6156c080480b87fe081c1e2878115ce0d541b783750722007c712825304b609ec3488e331c6e1d1c3664781840e18e4320825b003e0dd2371c06307fe0f141aa820711b21e0400f806f048e0db41ba8df3072218cc3208e2515ce03644178913108e202c70a86e312e21b3246cc06307fe0f141aa82070c7218ec348868b15ce0dbc71b8e3307221d1c3668e24901702cc1e3478180c60f141aa82070016381c0fc825904f638cc3718e15055e1bbc712839106de0db43b681531c7237ec01f838b042220c448a885520f51126365867d08911bbe0058e07055e0f1410380d9105e244c42383c7016637cc805831d1c6e38bc3658ffa8dc738cc03183ff078a0d540058e07062a0c4c71b87470dc6389416086cc8dc738cc71b87471be6081c0058e0707220dbc1b686410eda054c1548e391bf60b5c16a838b0eba23646f546cd81b21b0e4188bb306850ffe1e28355040e002c703801d004a02b41b68375072a0e4431d8dfb1c4a096c01f82c101b220bc41989131212211c40783c71c2a0c4c05c8df31bd60ff60e780d2878f002c70382c103f20a4450186cb07f2426c71b4355840e0bb41aa839d803a009412d863b06e90d56176820706aa096c00f806f06ea37cc32082f315a90d5617686390d220aac71b82f51c29018e1038e0f00c60bb417c86c305f60bdc6f98e371c5e02fc36d84190555018e70782070016381c0fc8d151a2e018c489882f01b238941c88355069a085401880010006010c01f803b1c6237ec6f584b502a605e40c081af034e16d41ce86330ee61dc405b85e7005e138403884d30a72184420881c506da0f0c0f2439d82a6081c0058e0703f23fe41b983b507ea103c11d8e15107a4184146434d8722002c70386611c721db41a64355840e002c70382ad05860abc1628deb1c2a38d405c9050869b)) (q (ReplayFast.packedGroup 6 0xe0471c80bb08ae1a2c13d86670d762f943af44578016381c71a865d00c6386c1c08e3906fe37ec1a981f91c6609b43a68457121220cc42f88e1042a00c4002804306be38c431384b50ce616e484286a488af38d4719874d0016381c13682ed10ae0d0a11ec0631c36002c70383811c720d4c1078e2f05da07e41db825f09ee38cc32b867f0a0a08f4484883b107a23ac4898915105e217410a8005008605541af8e311c6a18a43f9874d08ad13de0318e1b041e38bc1db800b1c0e0de471283811c720dfc6fd8377017604ac1768d151a2e199c27b8e350f221e242db876b026a37ac170804d016e03a227bc25f0cba1d3c28283431212215a1a0c00b1c0e097c0318e1b041e38bc1db835305da07e4109882f122620ec42d823b00120d5a106c825105d03fe41a821881770d4c1078e2f05da018c70d800b1c0e07e407f8df3041a383c19083131c6e3854365828f1092245442a8341068e0974136873d017508361db825f0682215c484820d0a0911de339908c817738cc05d840d8d16237207fc2ed0016381c07f8341068e097412f826d0e7a383c719868b0e9e237471a40ff881a0d4c1078e2f05da002c703885710a624244898833102e2214109825d04be09b47078e3304061a2c0ea847b08ee1f241da8e3704b20c5402d8e15016603fa206c353041e38bc17680631c36002c70383811c72075420688531226211c442847b08ee1f241db8e371c1e0c544058e14881b0bb40058e0706820d1c12e825f04da1cf43a48e0f1c6638dc34884018cce1aea1a9c20f1c5e0bb40318e1b0016381c20083f71c2a38941a98315062638dc6f9840d1bd6050c161812d09ee09741368e330d16188c05d86d90ede114c1a3875f10a607543e48a0f12260d3c442847c8edf083c71780631c36100470a8353062a0c4c20681430016381c6f582c31be604b427b825d04da38cc34586231c6a197405d803b07ee38941fa82ed03f20d1c42b8909106608641bb84588e9719a481286be8db31d7c4ff46239be638bc0318e1b0802385410283f71c4a0fd468b86d505ae1094154801d04b20f340f3874a89ef083c71780631c36100470a8353062637cc2068deb025a002c703803b0586050c1fb8e2503f213dc10a865d0cae38d471982d704f627c227bc20f1c5e018c70d84011c2a0d4c1898df3081a37ac09680af0016381c01d82c3062a38dc1fb8e2505da20c4419891512122154407834501ae1cf405d87470a561b5416b8e330cca1c0a206c20f1c5e018c70d84011c2a0d4c1898315040a0fdc71283f50016381c5f3876f1c6a02ec362865d058a1034419890911d61bb429582d5028e03ba206c20f1c5e018c70d84011c2a08141fa8be707ee38943b786390c620d4c18a840d0016381c1368e3304ba1b62206c00b1c0e083c71780631c36100470a820507ea2f9c71a82c50cba0fdc712876f0d8a0d4c18a80bb05da235427b4353841e38bc0318e1b0802385410283f71c4a0fd4176800b1c0e07e470783b704be0d4c6f9831b1c6e1a0c11e883b1226239c417840d1bd62f9c3b78e350d8a197416284f6881b002c703825f00c6386c0fc82c30076084c10a837706fe0e0432786631bf6423c71c43538016381c707825f00c6386c1078e2f076e0fdc71284011c2a0fd417681f901ea0184196823b0db620ec41e8913122a20bc3f8840d04260d4c3b78deb007602bc10a862300211dbe10280b905aa0aa2206c2050016381c1618ae7017237aa106c6210c3a07e441f885f047a08341ac4293907e1f2448488f70e25083e0058e0705263854157820e852710340058e070622097c707420f881a002c70381f9041e2424425825f1c1e0c7c18e8b62841f083c42f8833081a09740058e0703f2097c1368e0f1c660c7c18e868b1c6e37cc56a8851111623c41498e3515ca1ef471c86670db31d7c35d429380c6386c0058e0703f20a4c71c83810ece0864002803f00760d746fd8deb07f6389425783a305c2117a149c3cb0016381c0fc815504320ddc14984af07d5083e42f840d04ba018c70d800b1c0e07e43108661041a38e41078dfb029a0d6c1ae83b507f6389425783a507d5083e0058e070cc238e432e8e350cc638c4206820f0c3e0bb40fc80550db214ac2a58deb01620a4442788cf1026035c206800b1c0e097c09690951c1d10360318e1b0016381c0fc840d1c1e0c4418f831d1c2a38dc6f982af0d962b5442588511212222c41988f104260ddc1bf83811bf638e427b864f0cc6423a27bc0631c36002c7038213070238e41bf8dfb03f20854018804302aa38c471a80bb0db2115e29586ec881b0bb40318e1b0016381c0fc84571c2a103471a865d0d920aec40c837706fe0e046fd8e3909ee0d3c282890910960a440018007042a16d411d450583f220cc41f8215000208ea27bc00b1c0e0aec32e81f91a2a345c84089fb1096244c484882f107e08540188001008600ec11f823b1c6237ac33d867f076a12d433985b90db2152471984d5030614e40c0850509ee069c01581510edd103622b8e150016381c15789051c4a1fdc206840b07ea115c70a82ed00c6386c0058e0703f220644fd837f0702244c6fd8e39105e2ebc0aa8214920b115c70a80631c36002c7038379056e20623fbc7f710320ddc25784589033115c70a800b1c0e084c482882f1be6) (q (ReplayFast.packedGroup 6 0x280e60387e9181120fe100883e913b243c44e4827911a209a4ffc58d120927ee0c7809b0365217e484885e93e31ebc233884c92f7063c30d810f028e077c04380910376146a107c61b0942083a3fcc0e3005d16a62cc85a88023004446787f892c31994326495f813616340a342138c32084a48fc1b303260faa40cc4dd103124162f6809b0292051c05a80f100a2013428989038bc606ca45ec8d1117922ae48d88aa8c43081431048f988e20f02478c61911e123de2cc81630efa16aa2ddc59b0b750d362cd834c91e31c943ec48ed9eaa3dc41c08f0a86bf126c30c835e9167186c1af486b8c36401a2f7c86d10d6234448788b3123e158c2f787ca878308dc1e048e18bf617f421344478c36111a109c4950425236e1d183f291ab15ac09248c18d52243245cc091010e00ba3b7cabb0ede07cc5d283dd14c922de23281b9077e22c6201889790d221ce48b88729113011407647298e5221ba43fc91b11821722437c79b0f3e1932430c92110bb23fc458476f95761dbc0f58b3290b71e5c802476f8ede174c5d285d110b6205c5d6476f95762e945d0885b175a123c30d895f12c207cc0fa8a6513e2063c1af81e103ca0d4c5d181bb021e04241518b9d04a600bc231809103660f8c3b78b9f069e3d541778f8090b71f8c5d5484d869e4042424c61b0936401a30fd01f0c3d211e2cf86108c3f1244213842906d2187a2bbc5850aed20fe335822c9067186c419483b8bba1794419c481200d20b6487886a9047242448148198e4615c240bc619091e1f5c30781e090271ecc3d8864c901701340bc802501e1200e2cf87b10ee91fde30c87b509361f722dfc59b0c2616fa3fac59b0b7d16ee26285ba8fe7199438047f18b3616ea3b7c15306d902ae30c84a30e4a1f6a054c0a9002602aa396c7290e5a19323b2c6670f1d1d2e1b084268db31c6c38f864c890f186c243819b03c1189e0de810303bd188e446886e8c431b54153461f85421932282c34f071913de45b8917113511de48788b8888f124c0cd9006888b1a143ea43c791a220b21afc18f200d0d4e0de81e0842b010c10a434d8c2613142de434181720c54819428f80fe20ec4898802847b1a5434985e684431b6c39942138f6a083e3d087d682ab194c3d386a28177080c34a87f480c7080c1f583cf0bce1a544bd400d8a9a03c2001c0631c36002c70381f91a2a345c1a98003055a0abc16282c30582385471a8deb1c4a081436a8be70172109420b836b000a37ec01f837f029a003405d8217105e244c42d835d0ece2ee471c40bb9a2e34540058e0700060b1471a82af1c2a0b0471282ad040a1b5421282c31bd62f9c20b836b0c9e1c1a006c00b1c0e000c1628e3504da38cc1568d171a2a0abc70a82c11c4a081436a8425058637ac5f3841706d619943834005809a03c2001c35305da018c70d800b1c0e07e405d823d0682383c0018e3304da084c4178913108e216c002835d001a280c1af4005847a002c70380031c6609b41098831122a21544178913108e0d04707835305da07e4314828f1c2a0c5446d4003847a002c70381f902aa000c32786690432010c7184003847a05541a9820f1bf6000c0318e1b0016381c0fc822106ba001410c86630cc238c471c83ab08ed08860318e1b0eca1d9c71c80ff87561e22001c0bb047a0554109833f01fe38941a08e0f02560bb40058e0703f2218447d88ed109a088430f82190062000c01d83c71bd6385405c80e9062a0b6471b86c71c69088611e83411c1e02ec095835305da002c70381f9051e38541898df3025a37ac02680b901d203ac16c852b1c6a1974376420f817608f40aa8213067e0d04707827b0d160d4c1078e2f05da018c70d800b1c0e07e401f814d2076086471a861d0c3e18841ae886111f61aec47c8753069a38da0aac23d0682383c13d80ff1c4a1a2c10180bb02560d4c17680631c36002c70381f9105e20cc4898909108e216c43f8445088e08840aa8dfb029a073c82f835d1bd60ed43b2862904b20a3c009801d0046385407482990c99055607f8e2506a608f4419890910fe111c1108837119e225c1a08e0f04f61a2c0058e070f821efc71a8e3902aa0eac23b87910d7e38c42d184e90966198c260435f9c2a0c4c82c42218cca199c1108e3486b3234441140ff80c6386c1af8e390ece002c7038661047a0d04707827b0d16080c05d83530a0a09ec34580631c36002c70381f91a2a345c1da83cd079e0d643a588611c6223ec02180fe86bf08f41a08e0f04f61a2c1d286670d7608f41a08e0f040602ec1078e2f1a2e04d40988deb1be60c840378e370ebe09643e482e1079e1f6c5fd423d817608f4707820306be0ed427b868b04f6141612c806f20b113de0318e1b0016381c1bc8e25017604ac1a982ed03f238cc136865720f6215c4298909122620cc42382150062000c01d8a031bd6385416a8457817203a21afc23d1c1e018c70d800b1c0e0de471283811c720dfc6fd837706a60bb40fc845702aa19b427b8e3304da195c10a882f106e244c467884710b6225c23b87890f2238c432087650b4612cc1af84c3001a14ac501870705ae385227bc66d02aa0d4c1078e2f05da002c703868b04f61aec35f84770f221d4c2748e310b4638dc25986630f92130423c88991116222222bc23d1c1e018c70d800b1c0e) (ReplayFast.packedGroup 6 0xb0c2f881d088e33bec5308aa9150629bc0df87c908e20abc0f18f0314f20c6c77250979dee11045309095890212c2849c48b021e0792848c5d10ba6205a754c34f08660e32614c5fd0bf6123c6f98b75891e1f5a5b2c7250eb513d626d84f494cb29942d54b4f8316119442d4b4d8b5622f645e838c8517118c1458f808f2b1e5c3ca8c9e95171fa43f18cb892230bf417f82f71d51242e48582af05860b04737490b921639541638f16921b0abc16282c11f21242e15982b11cb121fe15782c31cf11fee02986a98cea08ca277c4ef0d5211d42358b648d532d342368c2889df13ac2338473169d13ae237846308e22dd20d2c59909d622d445f86a910fe1fec48681a509de1ea2410c7e3151516b602a903689d716642d6890b034a20843fd887f122213aa485c4ed09e221fc48587a88a13142427c85e6a11f1a2434385e6a11b2d1c0f68a6c9f570b147d550898fca31d2843c67105be08ca841c61b0c3212b2840d083210116a625e85a8a10b1df4509508383ee07bc52f5081938e07b44f5507f8fc628da83ec015054d41ee1f383e102f911de21f877b0b5622fc23b886712320e3c16287c4a0eb0b64310507188fe0a54214506d853a193245ec8bd10c9141621a8504912f174c0f043bf869e119c3cc89f1112e0efa830d06110a9060e39287da82fb060c00b817ca0d7162c0a15065802a028a831c11d0af1417e36d8315054d413636a904ca0bb02e415350598afa15d260dc7e11835415624190518e4a2eba275c4eb0f51412e3918570a08b123439787da849b0934017503b90261f52811c7ed20451ad602782328d5f1abc35a864ca0731b3c326503586c240ce3da8426a05b0c8439a50298912204c3eb502580260962811c7eb1831406644c8838a02f19bc2694117837a045c0ef500d89ce179a453d01d114e169a804c6672012402e31d8788a00f1dac3c45005816a03a27fec7b50fb93fee26e85708117022c0c881b2918f14744634ff98ba23c2e2f281b29c73162c3b144d180a2134271bc60d0aa923f626d88fc9c6b04340174e3383ce046608a8119005d38c6037835a9c5f15f480b436986d21dd270dc677206d385626e85929c1717842bc4e07894207826fec187034937ee02884d29be717940f04deb82c21dfc2d54d178f4212843ee4d1580ca028a689c49b1845317e0518c53803e05e2611c7b50fad20ae42e882a913f013407445c9812e132c28944f58b92227c27a4c1f804a05e2604c86f0fa91b5e36b856d0a5114962928550980f136c2b04c058cda1c025f4c09d0d6e05240a3851500a2067605a80f0832f06740cb48bb80a203c22afc8610abd229e45388ba89ef12f427b85a8959f065401747918ce6134a3c5c7910c661e2a4f1cff717660d2a4bac6571fed246e0ca8158922f40f47fb420d841a07fa48ac7a10fad244e33484d2921f02e407849098db60aa247fc0570cee08ca47ec51d0abd23ee299861091f319a42674895808e012c2de4197832e00ba15ec65f112907f60fe82bc91e71e6447c462b85e218aa40cc581103115de30b8576842b198c10a48e9840a2b3a146c6510519239632d8974801b0b840064559840a1562469c2651bf90e661cc8be891a309a44f1488d83fa419211dc1fb04750d6e101900a83ff07fc1ad435d83fe0d721abc1ff06ad08fe0fd823e852307f414844bf896612fa260c4b30981130e25984c28b5b16642d6421983f208622d5c5990b55169e2cc85a6842f07e410b421183f2084243cc88d10f1219e446886691932344464481b9212206a402c9091009224648a889090fb245443e4831922a20c2467c91511d1229e47f88a69187243c4614863921e218a462c9171189228e48b88a2918f246c4634871923621c2445c88b11f9233644588e49133222c44c4807919e201a443c8fb110d207647d881c8c5b244c31648cb922623ca442c913110918b6469862c8be723342f948c9919617ca463c8c70be5231646485f28b9323142e448c3918617225fdc67f048307ec12045bb8bd2184c2dd4bf5831e0782222c619088927ee2f689fa86a7186c1a942438082090a5d4c20317512b560fe8ad497df080c7fe4341840a0d025f6c2051c152f9e1039044873f0e7c83a4be5840a408a5d7c61920311ce61028738846708041194231840208c2267c4b5099d135625a84d48eeb167c3ba4425840a10920acc5a102b108b6100822c845f0804117422b840208aa12cc20304b1096e101825a8547081415142578406095a12ac20304a9094e10182528b87166c2e145bd8b3616f22e0c59b0b8114a625c852889a312d426844d3896a134a2b9c6170ae5139e25b84e68557081415542a5840a0a92154c20505510a9e10282a68aeb185c2ba45718c2e15c22bcc6170af11f7630c87dc8fab18643ea47d98c321f621b9c20706e50dd6103837486e3081c1b8436d840e0db21b7c20706dd079630d81e483bf186c0ef41e18c3607823ebc6190fad1f6e30c87da90071e6c4014bad840a2f9a5d5c20518092e9630d900c974706340d941e78c36079a5d0c4df0bcd0fa622383e8973f189c0174b9d821e2d8e0df849703c7186c0f14b33808a0282222c79f08892b9e34386be95cb37a473382691d0d189e30d8626957713f42f348938dda428444944f789ee13ca532c8c10f5128360818109005d))))) (q (q (q (ReplayFast.packedGroup 6 0x457e30d915d967207ac560515b8d222fba2e3c6170c36171a8acc2ed0c2e186c17882fd1b4a351c2e3c0bf00de04a21dec1ed14790eee1de85c70775455e05f8313054d455601a8ff6a2a701d40378572a2a340fc37648a78cfa229a8a5c0b12295229e32b88a7229d40b636786910eaa15ac816514f80763fda8a6c50320ad452e36582f5068a4184148514780c2451a8a4c31b054d303e60780d6a28f19fc17c834520e608fa30ec61d0c4a1bb2404c899101111de245847687a717943ea87d70d220c7c1e9825aa1d7011409c90eaa28b2b4c0f98a6ea2871b3c37f4efd8a0e19a402584d492eb0ab47788efd05ba0b847668e4f007609b44ba514182a202f4017513f80de436a3d4c7970d421ea289ec5eb012205cc0d9513b854a0aac05c82ea89a7012c334850709a544e636a867105a61c0a884c2d1009e03c27a3c2d321ed298e55c81f314c53c560f98a5c92733c5455a81f314bd249e49381f512712c3e1028203040e44247c082f71e8d2b0e587869d15851a6e562869b15852efe5df869b177537fe136826704e237fa377c6ef01d544de33a83a90f1944d689a8f8f055e3cca89ac2b105823c72899c6db20b944c68988f3305863a1a898c2c70582397a897c7230b221d8a896c047014d44ae3a988dca2530084011886ea24f449c79d82c91e59449e16082c51f914496338822ea2470c5412a4a1583ea2852890c675045923de3be88f6a23f061c1f7511d913a0fba88dcbf7069e300288cc2cb1f3123de47b8163117e219c1c751179e420ad47a251159cc60b2c7a251138db60a92888c2b51e09443e5748aff069e2bda78ac1eb03da2922542c2bf05760d3c0f58ae8859b2d7c5428b68857f07ac57b42bb83d62bfa15cc2cd057e0aec15c8e7e857f3ca415f8e56859b3e1c78a82cd1cd9442e88582b5055e3ca2886c0250301442e7c382c51e29442617882ef1ea9441e05b90bd01d144160f58adca2071fc40c0510185660abc72b50ff83d62d1a87ece6d05863c5287dd09302221cd287cc77d14c943de338822ca1eb01340c04e318d2238c2343c6870f4929c628882850a2528fe0fa8a3e913b0f841f38a71113943ce5af87e916c142b663c87e118f529c685683e114e143c63ec87db0f3e204a877c48f141943b602890eb816a03aa874c59121cf1d8c2b5875aa1cb080c1008286a1c7014c2e148978bfa225c2e050e180a6015c2de50df8c6e006432481790f121fd286ec6310e69436e12d879f0d221f7286cc093050e013c0a450d78e5e2eba86ac66d0f11433e3f890cf0fe9434e1b787730ee21f5a868c7890ce616f2867c05502f1433614a82e4a197163435b8518a1931c943ed87d90ba21e7c2fd85bd0fea19cc40950c7847a096a862c5950b260d362f4834ca18717a428c50c1854e1b6c36a875ea17f123c25850bd809a01442de455f8e22136c28e855f0f9528360ca8a0ca17719941434a0d941a146e0ca81e503c6066428d50b990de1f6a85bc105021600ba859c093011200ba843c04f210d229605a8122830f22941f08187216629c285ac8130e531f5c39487d8a16722940c390ad87c21fa485650b18b021c8c3b050ad83e62baa53dc7b509061f5a453c6a5119a20e2452c3e1030e0f9c44eca7b0fd229f244dc25b050d13ce25e84db114e4074452889d0f4e13ca27bc4db09ee13cc44d88a303924072852c1bf03c541ee2e985e30a2d29c60f98ae886b71394086857283a30b1478c41a583da2ab20c3c35b14e242940e8907b07c20f6c3c5877d02c23bfc0c381f703493bfe3f48af8834b1e5c3f481a50fda2ca458989dd0b1a3bfa852c35b07ce0744781c7e914953aa60f789ba9bd719043c64a7194e21fa41ad4a7183a22c921adc35b03a22c8a1adc1d106b62cb20cac1bb032a07821adc3e703a229241ed8af714e241ec1f0877f1bd61e2c0f688bf03ee2ad443389db0a0a2bfc0df8833090206640f18efb021e2b7417b82ff1dba3c0c348835a953b1f845534a85869e2dc2540d019097d296e2c6814894a7120c258491b8376246a45ec46503162d3c0dc886d078e075a410c195106507460f581f307ce07441ed8a8114be2084230848b091e120453b8aa7150e1e644f887af069e21d4439882d123a0ef417d87ca90430f9c4108aa503c607943f0860f0bca1f5c553482187c20f9c83d83db150229c44108a99021e29dc3c58aa50efe3bec3f08463154e429c543482183ea271a0e8c3db07ce07440f988bd1042120484c4821953a1df447b8163150a22fc41088671d5122f6247848314b6294c52a838d8efa23dc0b18433069e22f20e8c3e707b612c421790a50efa23dc0b188bf10ce0e340f981d1215a1fa4857ca83069e2a22856d0a70fd229820e8c1f3096210bc1ed83e7214a1df40b188f7117e219c1c68a85069e074441050ab8d4a01fc854c80711c52fa62c68be8a14f1ed441d87d6922f0d2c32e891710ad2a763f18a9ca14b07cc850c7e91535427e2b58592a13b02e484dc04501d5158e28e8562950b1f8c5424aa38fc61fb455150998fc6298a84bc21f10dd2b3e30587d894e329c45918161149129c60ae81631531209e0cc8ace8be3120422784b088ef043c0f14471869e11944588b4e83a3058c3be83db07ce23dc45f882710ce41ec1f0878b212e10bc257844f071e11c43ef8a7108ee) (ReplayFast.packedGroup 6 0x244412a825305fe1a2c03780691b96420c21582d105a605043ad8a3087f30fec1d383930e6e2d5c14d8d590c32186c64284ab07c60fe411b8d811a96072c6824c858c0618042138c851b06099c17d82ef1b9237348b88d96990b186430d82f709d613bc6c08d7d07ee321217fc2ff1222456269ec1ed148d2d5e1eb8b569a0b186c681ca4b19fb07b455b4c378c3241fc5194b5785360f645858a0583e62a421fdcd59140a30fc5ab825f2362362c1fd873785361cda1fdc30105ea34e41fd8d7a96af356450291b1053646ac39b4a0584ba281412a82530d1601a45ab8d6f186309c46814b5784ba09b413591bc940b09741eb83cb0e9628146b3826d04d637248db8d1094e7186466c87e319a9281630c861b1a8e46645ab49118d22095239bc619189a12b63f18c4887f318641b0cc9b0fc6327a1abc6390dfd0a6e1ab8d5906c2281414d83f9237230fc8b49193017e0b8a1fdc0bf23250fe614d8d5906ae0d845028d3904be46e469b429b9ab20d5c14d8361140a185c30c83f90e6e180c30083d714e612b469c891104be0fec69b8393084d29ce30b86190e6e360c61b8dcc895b35641ab829b06c2281430b861907f21cdc69e83611ab20d5c50283d70c0618041fd8427085202fc8c98393187d0d8614d83f918610a6e1ab8d4119fa0d846d8829b095a29ca67ec3571a82356412e83d7053646e48e1851180de094a14dcd590c0618046d884ad07f6109c214829b0726171c8c98c3e895b0bdc1788d810b8e364a1fcc3571ab2180c30083f9140a12b469c825f1a6e0f5c1c991b91a86109c17b83fa895b35641ab83f9140a180c30084ad235e14441eb83932372109c6e583fb05ee34141388d868a2335648d78227044a186c30b812504ba45a48c98065027a02fc17486fd0bb617d42e683e307520e9c05387f5206e1442256c61b07f2180c300861919fa45a48c980bf05c612b42584d3d85ee0bfc6c54cfd9ab20d5c1fc8a05187e0ddc301860107ae0e4c1d483a7236a1f04215917d05be420c6e18c371af6360c6a5862b1a4d30de17d91c6940b09745028c371a8a1a2c1eb8254986f09741388cfd07ae46ea502c25d00de0f5c12943f99ab209745028c3706c234f46ad83f917de1a2c3488761027a372c5ab82ff22b1372e68882711b91356e6ad8d9705de47126adc2f716ad0fe63018601085235ec1fc8d829a7b30dc6ac85c7017e34f21fcc3f91a8f186430d8b5716da11d465443619ab2186430d84a906c20a6c2e38d3da32646d461fcc3f04be09946814c3f9a0a09ac6ad4c3786ae30dc1b0861b0c3212ac1ab8d59079634e48da825f1a6d28166ac861b187e2d440f78a04987f186419a8a218fc2288261bcd43186e2d5c17b8d4722e634e25abc6190c3630fc619874b16ad30de6a186030c0234f421482f1186530c63f5917e98571b1c3764b5796a211cc6154357a31247248e586030c0210a41ab8a7307f7186430d84ef16ae30dc6184357a31235646d883571b06097c6b383a907f50d5e8c491c91b2e36c46ac82ad1b96373456a884b10be0d5c1fdc7bf1b9d0d5e12e83770752359c1d5839704da09ac6a98dab237a05341fd83b506ad372e6d88d590c2e18648d88e091b961f0c1d48dcea3970bf41798d96a393462407a8d59236a46c46a391c78c321f843f48c4aa38b18648e24a7387ae0f64539474b8c0618043a54a738c362d440f68a72a313356430c861b231212ac1b083cb236a46bc8b891c71b160c048e251c78c320be48e2c7e1187d470e6b2825f1b0147066c487c31b19375e6eb87c31bb946fe0348256a3130f8c8c451bd84aa094c34580691a3546ee0348252a313186c6f0c7e91271370e6e187bf1bc136968c48da4a373180c30086190c3646d4256c3d7072610ac25641fd87f607f28dac2d3236946de0348dc78d16095a3e0c7c11b8e1ef46e051b5a36a37043de83a91b8d46d61d487c18f821efc6ef51b39b761efc6ee51b1a3620b948b89173235d46c630b861922fa38248d7d1af1ab609b46c351af84ce097c6b751ad8fc21f8c5ef51ab9ab60bec6ba4d599ab2457a8d4c7e117c1466e2da91849a8f351c17f919a9a8f351c17e8dcca2bf457c8d3d1a703d607b41f28a42a34f186c55881f307ca295a8d2c0230c99468e239846716d930ce30c861b18662d442368c3ea34307ac5be45c78626171a8cfc05f22f546762328ca8a3370bb418082fb1a86171c6c1519988d211ac5c0519780be09026d2cda505e6351a8b4c6170c3602d48b45195862a45ca8c9c6170c3646460328128a31f1b2c1485169827245a28c6c747231719f435251898c2e186c17682f505f60c046bd8d3d00de02d40945187879612aa8c2c061061e45ea1b0c6190c360d84255518380c245ea8c0c069005d30de2328c36a2ff186466987e119a145f634286170c321b3c3a98730a2f71a0c11f517983d62c321b0c361095113be30c861b09dd21f643e88549ab30f841f18d58a2ef270c4f481e913a545d6341806120ee08fa8b9c6170c321b6c348873aa2e3185c30c86db0d0a1cea8b7c0bf0e710d86301860106c210aa8b6c6a522d72334422516980ca04828b2c1eb167d35668b281eb1ab1459630d91651555459e8b38a4f03ee27828b3c1ed03de26fa8b2c61b22c707cc527516183d628ea6acc1ed1475355e6ac87c31aad)) (q (ReplayFast.packedGroup 6 0x13ac64584b11ab204141d4814b187e097464583d708e61a2c12c806f003a004c33386bb09d6083418882e505c61bf43ac814701d504160a58c8b09d608346ac83fd020a0b8c61f81fd862212c2082c3fd0296322c1eb84eb041a356412e86030c0217742ef85f50b9a0804112822707260e9c3ba81590fea0414687826504e236046dd87370d16217c17441058c0617d41fe84eb074e17343fa85df072605642ee86010eea089c11282010412052c64583e307ae08341768d5904ba0ddc0fe873705d2217c34585ff190a0c740828c3704e2320c67d485f84ba185c2ed85cd04b2008c32686f50dee237481b85170b1e000c1388dd48e6f0a6414b8c8510bd07f60fe82d30e6e09948e0862a8e6f347c68e87c30c5507f639b826519f6342468581fd19fd1cde6bd8d271afa07f46a543fd8e6e13ac3e083fc90bf469412c47378296322c1eb8d5904ba18042ee85f50b9a0b7c61f820308e61a2c33282590d76004c0118b670dea1bf432690370eea0e543fa447388e6346c1358d6e88e709b4618414b8e6e322c1f183d70c0613ac1068d5904ba177c239814b07fa1f0463f917d05be08041128393074e0b4c0ac8b8116ae0284082802f10be24ac6a881c91a5d24ae0e681cb1a41217e30d892b03da24d21fecc8b07c618aa0a5cc8b07c618ac6ac825d0e6e322c0a5885f07ae01a412c820d063a0ff423984eb0f8231fc1d385ff8406083430185ff0bbe08941c982df02b2031c642485f89d6322c1f18d590c3624e431591b304ce1e9c6c6462b9a0a186c0f585c783e629821fec4eb0c02322c1f1820d1ab2176c2ee861b040a0a641888319235e1a5c113839305a61dd43e0864d126625340f4895a829711cc39b8c8b07c60f5c1068d5904ba180c2ef8c3704ce171c0a58d6707fa360a2e3cc8b07c60f5c275820d1ab2097430185df1aca36041fec201044a0e4c1d3806902b2096465482971909052e239873719160f5c300860309d608348388d5904ba052c8b483fd064a0cac03484678d2209621fec2d105b235dc4a28d708297356439b8473186e099c64583d709d60834176825d055a18ac102829708ce46bc69280690b8e0c5412c8d371aea18f40968747068e215c42a885f101a052c1ca8d1100720ff20a5cd7706ee0ecc6b080470ece0fdc017814b06b9119e1068297040a1cdc64583d70c02180c27590710bbe17d42e6822507260e9c16987f502b2119c8e08943230118ae64583e307ae13ac1068d5904ba0ddc30185df05c608041128393074e05646548d4b1a4e18ac6bd4ca980d209640508691190a04141954c3799160f5c300860309d6083483883771ade36ec6e483a71972355416982df195111ce39b8c8b07c60f5c275820d1ab20ddc61b820904da11ca65ccdd708cd11ce8d7825d00d209643488dd91a620bb415684b123661d24188847305c61d84022813f014130de6ac84eb19160f5c104826d1a62097c39b825d07f636343df8cb922d234e40988c37027e34d265ccc8b1ab20f5c10484eb04be09b4698825d07f6349c0e68cb89a6309748e183fb1b751cde64583d709d6356412e83a91a62470c6b283fb0e6d34d66c2825f1ad534c66ac8c8b07ae0ea41d58d11039632e2688c25d1a92097c1368d4b07f6355265ccc8b07c6186c49c87e91a0932a66cf862b1a61320e30d8135039a272c0f689ba88e7186c2398b92928b1f0c233487d8a1a0292239c1ef03d60d1c43e844a88cf186430d8467190632e42398b7288cf186430d8467193e11945cd446788da119c5b549439aae17d42ff84b50aae25146ef8d351ba614b40e78942928b12d43e18d331ba2073c2d289449917186453987e90fc2335a582cb05148707ac0f68a42990b18f4128802e98ff35943df8d76970345f45ab832916db1a2c12c4b678bb6173434587590a261afa5abc06900ca0ca239bc26d1b75093614b824c89d7114c22884eb09de18641ec8b050e6e45e2582c61b15f72ac40f98a568e6f11b40f58afa89df186430d84ef234646745c044ef8c32186c5b38c8b08da31fa275c4eb0742114430d861908a6129c6ac8b570e6e356412f8b0508a2186c30c8453094e0f2c69384ef05c236225abc4eb160a0e842298d2505c235c427784eb07421144229861b0c32129c39b8d58960b0e84228861b0c32114c2538d59160a1cde1e5873696a307240694b058742114430d861908a6129c1da8d5907460e441e591af0eee17d42e687f508a635641568377187e3bf4582803b0cc2097c10c8d7d1a9620bc3b3814d104a07fa582c7770bea17343fa8d491ad2072456cc5a516091cde1d28d7704be3632277c7bd14e513ae27583a11acd13ae6ac825d055a0ddc1d18391074a354c6d58dcf007e1d9c0a68661043220bc41281ff076a09b412f826b1b92360c68883fb8d160cde034825885371b24148420d8536114c2288d59055a0ddc1d083a307220e94106861b15b207ac5a8420d8c3618642548337076a0fe46b38dcf1aa636ac330803f0ece0534106821887f3186c1fc847508d62db21fcc6190c362e042348ca8866f186c30c84a9066e13ac2778c8a866f09746b38dcf1aa636ac330803f0ece053410c882f104a07fc11b8d831222094c4748dcd00de365c1858d4285ff2dfc0f58b0a8537356412e86030c020a6c1fd8b570e6e0cd419b839307f2) (q (ReplayFast.packedGroup 6 0x19b43f851f787460e943fa4a8d83da2a328fac099029147ce36a8424a3e301940a251ef812605028f6c065005d47ae07a895ea3d3163428951e78b1605228f2cb25162612f458c44d18a7e13428f1c0871b5605123c2c58b0aa5133626685c28eeb1e143ba4a3d8b16051251dca3d043628ea8f0c01f0389477e037811e80b3132c44a90bd21c201628eec0e50291476e13f902aa3b3148c15086e0a3af02d40a44ba78b7a2e9c3fa51d58b1a1d8a8e9c29505cd2e86143814105ce0c4c12d47a38f462e828e8c2d11fad12563d084951ff9133e33784ce89bb13742c18d84a39f1b7c29451bd9f9e14b47424c218ef61de4610505189324142638d1bd18e231da06cc4b701b147363d0849f0305472e3d087d4918b2314414482b8cca1ae2147c8d100be0a3a284c5090d7d158e07e81d71056158a708c7231c21472631b86490f11471e31886fb05560b9a8e2c6fb0cea0b9a805c62f2015470631a86470f1146f6638877d19d546e612d84e30d2215e28dbc23d04b146d631a863d0d750d5e3178356a36718f432387a5158546c6089858ea35b004c07651ab816a469e032811e94b7026c52d4e1b80ae386a8d2c6d50555468e3aa87d4889318c4224519d874e46660298230a32714343605189862e2fb28c0c053206945fe05a811ea2fb17343f85179a11e23728b9c7690f1218bc3d2516984a60954039823ca2bf031415544e189c224028acc6d50551452e100820505c5452610d82ea8d3b1cf434e8bbe92271404489514782a60e541b8514382a6109a897c671046144ae333900b0d7544963b587ba811f13840478516a24718c43208788a23341d486a511780ca028248ac489122944263d087daa14f17343085083848a0c9283fc66d0cde170a83ac6330c821bfa838c6d5054940d63388232a04f04340a34fd7817203b271ac1071c693aa64b785149c2b19d41184e118b0a15d2293c7230a4d382639381130ae9381e24484b098130a541934819817e0cb2293c8192162182c29386b1181137ae2418bae9bbf1bd43264dd9a25e1d6a126c32d049a0caa6ebc5171c2a14526eac5470a29374e03480a49ba335c44694dcf8cea1e226e6c6190f6a409c2144c718ef21dec6384dcb8c6237aa386c8950365158e38685629b871ab435988129b6336c43bd877918b936c6631877d19992b0e25b859d0bcd1a6e56186a10d3536ae06e80e1005d2e8e2f5816d1745367e272858e9b2f445c16282af1f49364e16582b31f35363631886390d7d05660c681589b17064403b4247821613841234d899ca20b147234d8785664462481c5cf1205355e27080769aa3026c6ab8d509b0b14642898669206d24fe03280450149027e2f681b3013e0faa49ec5991189021649f893d005d020e04180010109218643085629b07064404681b29b03125c4354d7d8f421e6c1b8449d833612740f24c3384ce451a238c1b908e103062fc80c087f30fe46194d7b8936429a6bbc44f20e117262f485c89aeb125481a4d718d0a44aa6b7c69122450f4e03983d29ad702e48844d698336381a40cc619103108560fc821491cb00f44724559862a15621ccc207073120ce0c788328ff70ec43fd4d618f3e1e6c40986d90fb124062cd89008daf1844060c0c10dad356e0df81de9ab326a43f489a49aaf18f431a86bf1a861aea6aacfd71fd214b47464d53896a191c31a85eb0b7a1fc40ba87889a8716346a148d39bfe234c787826b1c21354625a84b70bda145a491c1eb03de248a6a5c759027e37fc89a441b883618426a4cb050961351e89d82e49a4f1e846934d459d660bcc7c54d43896a12dc69cc09b0bda144a69bc5851a6926ae4d287e3135534d625c84b7209525760f5895c9a6307ac4a44d2f8c9a34863f68d209a4f064c2f34d218fd626d268fc1eb12ad347623f84b09a23450c37f86d10fa932e624c8c22990702fc36d9148986f30dc6c982c11abd30de1588c82960b02e483a847f17591f0630c91ad1a221fa45f0474b8c721c022efc01d01d112ae5d6832a894f30dc16082c91ae1052e0a5810514061f0449585df0b9a2c142538cb90365129e0d5915f020a280c3e0874b094e30fc1ca84aa82970414501915f0676052a65cc13f1971151e028866f0a8d1d2e0828a030f8224ac68e8d6505620b246af874b1ae134760828a030f8224ac16082af186e364c3a5c0b920ea2eb4248874a89df07bc4e144a78c32186c25384ef1ace0b046d84cb9997235aa539c7210e3a19323e0d1a7020a0ea468e822f0ce21f045394d1d874e01242ef85cd03662c1251cc013002a04a24c1c981130619324dec9bd03ea28e268dc1eb03da3aa2605c2a3054a00546054d118c322f8e8d68be29a1f33cc67ac7e119e9342e05c90749a131dd43264d058dc21932468c1fb11a1091e123807699ff01a40504cfb8c720a9a255c6030c02186430d842708560f2c2554cb9858236da654c13f01d1321610282a90c8600ba641c2af1ac931fe00c80f0986f37041628d649863013c8924c0b8c6208ba5c0c0b905452d9e335804f045d25161e589438d1609521aec76706b924ae4958d2f05823492495c2c3058e359242fc6670d7d1cde335873689570c4425547378506012411743fb84fa0fea2ffc837100e01f2275c6390e050ff6159914a841b14b4605414b8c3627a40f589d2820b) (ReplayFast.packedGroup 6 0x26344c984330ef63f7a237c83307ba12bc25d87e908de264a25dc7e9133911be32486450c7e18dc1a787e9161e260a15dc1d70402080c31f863701360f9c35d88d312ca1fb44b141d783ae0f9c6a841d781362e8c15d8dab0ac60f741f380e101ba036406491dd03ae12ec23744c9889e294a25dc1eb097642dc4af898a8977132477f809b0bda262c2c6851309761fa456f8b21159240749298623115113263f48b1888df075c04d8ba3057636ac2f6878102ea038406e80d903220f9c57883dd0b3611bc5df809b15ae16344af806f0fd22dac5aa8b3f046e13222b1c583204d11be84990b712be2b5a0ebc5ed01362e8c15d8dab0f0205d407080dd01b206441f38af123ba075c84990b712be2bd40f582bf964e1fac59641d787ba0f9c2cd809b0bda2efc2b181d722d2095434584730781075e0c880c9013617b46ab80f50276043428984bb07820afc61f922b03ae44121e0c1eb158d075e0c5846f078221a443688a3078e075c0da8b1f203a2c5a5dfc61b021245a46c5456383220f741f3859b013617b480a8b6916a608dc2b1916904aa1a2c23945639aae04ec264ce0f04d63c3215dc09b174647742f68a5b02820f8c1f38563216e1324217844f095e283457782bb15eb2e5c3f58b9085770f741f18a5b0576325c3f58c9a8577026c0a48583028203d452d91dd03160aea577caef15ad2bce3f48b3e899348dc05f80d915e20bac36a86ff09920d5c46e851695e325bc118866b0a2d2bbe0f5898b8fd21fb45944829817e0aaa2b1c09b0bda132c89e81730b8244ac83d42bb857630b4640846913150aee15d8c351892119441442bb88de0aec6728b2d19ba33cc0da8562857720a415d4a858fd632c2414c7ad037249bc4148873150a100a56bc7e914231fb45c9498b83d62bcc56b8af115ea2bbc0dc856293131f8c5a04987987e45e44694985893606fc6118baf0bca320c0f348098caa13c40418809097d23ce89782e9045513661a9818f130e123c0f08c790c1e17f4419898509b22ba43c5843b11e626246b087d9041e38c46278463113a2f0411b8f5f1ee211743de86fb1edd262663c87eb18e923ce0c78ae9184a424c0fa8a1090bb0124386c66b04610d4e38687e911e6171441984b1031e07843078353032a205c3cd87d911e2262c4c4845d0db2217408488b91b5628347fc8a1380a6471a490c45d096123ce3f488618fda31da42ecaeb03ea284a386c48f0b891a7605f82a28bdf16842cd81808b8b1f8c3f48c7c8abf1a745df86a118c913664c28987031e157c2e28a11141a11842478c7b09b242222e2c1f515d1159629e82e88abf17ac0b9870c89b313641ee8c4e89b320cc62a87af031e424c6128985130e1e642af927101ea13622afc58b0abe31b226cc799130a261c4308c6d0b1649c40888c6f0e221f2c2f7892110ba159426c85c509b6319c2f6809b219623cc5e04861930a261c2af9271022231bc38888610f9549c60c7862703be051c0dd88b88abf16142c68c6f0abe319a937c1b9031611940eb519987624662936c65511a212fc448883ca487198c41888912486085a92ed25d05d64624171525d80a644bc11882e90c6202fc18b82aaa46b005409150dba4ba48d240cc2a510320aa25a1d0db227e06640f340598bd20162565cacb168549ae36e82a8a1a317ac2dfc61321a216fa934c5710aea139408f5267803a095a70ac3a91c29453e136914ea4cb14b4931c0af01ad498603082f9047d497e0348275014d497616282c105863a2291ad25d059248d292ece61058e3cd292dc23d2019496623f849107d9495e36e82a4a4ab05440bc478f8b36167c3c752538f2e0f0288ed11d07d9494610987a105561b743ea524f8bc6077a926c6650d7d48a63939228a497063c0f252498f6a1f52923c66720161afa922cae303d62d6291dc3cb2475490e0b084c0a48300cc328852d247f13c425f523d88321ce291dc31d04e6094a91cc36d06de007c31d825a8dbf1b7c1534acb83d62b2a8afc01d0555447e0108027023d360e88f83ec848f027412340c18c1a0302478c48d11e10d9e0e0836686d31e741b4493f827224fa3c0c5ed1b050f4636f915e81e70f44188841901e61e0415551078b36441a86fc02b21bd40a63d090289c17382c3ed46e18a461b827fec4991ff948de174912f05c548d61658e58899b1aa42668232a46716842cf8370999f33543f58ccea463335c3f28ccea45f335c3f08cd499f328bc3f58a32954f2a9c3f28a9e99eb33e43f58cf499f333cc3f28cf899cf339c3f08ce4a44715fc0a1461f8922488c30f47038ce2086c381522d8d621aac3264c278efa309a82cc72320b148ae3c984e086cf0d9c0ac5229822615fc913c5210ae9093e1278326a0b3148482c52258a8a14ec2b85223849e0cb27fdc89111bd15ee290857b1ff5488624c8728908f193480f8846a43f1e8424487daa09714842be904aa43b1614825521b83d6250290cc8030db1485e21b8a02a42b00640158178a42702dc0784d619ac21f5a908c66f206d483e0298180a41b0c5c09c82e2a417222c42247918b7a1e443fa520980a608aa47ac8cf11e9481e14a8324a40b17b40b98058a40709948cf4423840e081421151dd8b124772900c3e5179947fe08987270aed47f60378258a3f72e8c01743c1831611bc1e051f98cde)))) (q (q (ReplayFast.packedGroup 6 0x18a38ac2fb0e292b5e0238180945b122c2584a2b94561fa45164abb8f5a10ec0db840294cb083c52bc60f1ad128de37c864c8f2322543c849f1854e11fc15447f5a0fe170c3fa854b0bd237ea4f4c3130d162fba4cec59d0b3e18143038d04931b174c1e68982832348c43f681908f47064c2f687a2930f143c55d45538dfa154a4c1c0bb04b201cc2f349698a0e18fa4b2cc3d0fd230ea4b1c25f2336085a462c8c503d607bc4e948c5956207d44f448a9803a0054052438985a61cda1c3c387120a07240e5825f1ccd0e1e1c38e47039a3b221c3c387039a097c76b438784be39221bcc389115223141c383791dd924764e781ef155924160e481cb1cb10e2648283891e720e0c791438986f60e2479549059d8e3b241be8ed2918b22a477383811ded22a61c5838506fe3eba410c7e90fc62aa23ddc7bb0f971f8c3f48a368f7707bc0fb90988f5f007400a80a08f331d0c61547958f2a00fc0218eee8f2b3b240208f2e8f030f3c1fd47118362143c05441ff8ece07fa36bc23f000e0a42358c60f03cd1a1e02a89048c7f19a435f408d8bda0364017808d0a2514962928a6903e62b1a292c52507830f0459e45258c7e14944fa463f97960f8c0c79093176a20cc5e3896512ce0f745e1846317be2f041a7863f17c2123c8778195227a0db45eb878b0efe3eda31fc3dd178620cc5e3863f123a21cc4f88ac68c7f063c8498bb510662f1c231896712ca1ebc3cc87cb0fca1c445ec8bd502221614938462380ca22922edc13d0376077a292c1f5158d0d3604d85ed0c2613141a68589240a144c0b680d901be14922c1c4af07d913be1e1836c82cb05340b243bf89de295a15dc6731bf50986333878883af007c012812283231f8c66940c18026007c0c08780810b05440e24055810a061c0eb8085013647746a88055031a06446d58a5b028205242c185e5031e064c07a8aef19ea2bd453d80c10fd633a46588c9719c6336c2cc81b90f5a49bc28e88c4818307ac5964055810a026c8ee85ed03660f8c1ee815b0182004c00a801701c2014c02a8a5b028205242c182bb077e18fc1b683531bfe09843f687e918e233ac64c879714c909863c585db196a33cc64d8c79069e1d3c7948e1d04c23d6a2edc7eb18ea33a46588c9719b60d3c3bf8fb91d0214b47e143bf813603040708a5b23ba0efc237c35711b90efe2f6809b07ba030400981b300aa0aec0708a5b00a6234c1a9c3bf0fda1fa45ed42bb81760964345851681830f741f18085013647742f680c1057611bc2ed9211225e1bec28b85d50176261c1a945db88de0aec8ea82be89bb2c9c3f48b2888df0aec06086310c5e026c2f6808503660f741f18d5103ae060400f85a104b213742ed862323aa11ba311d12f0df6261c1df45db813602140eb8d510bda06cc1f180c10c620aec0c084dd0c5e0f7400f82590b421fa43f685db225e1bec4c38bda8bb71fb43f491d509f307ac5c944dd82a2208450681df09ba12bc92e813b1ba913760a880251042283484981df095e4974155813b1d520b9215dc3e307ba026c2f681b3018218cc318862f23ba021426e8d5103ae19ac35886650302007c01285a102a2096429482bb0bb613e40a3863f0a52185430886230f7518fe419844f219a04a2311d0ef0b59176e2f681b302a216841ee85e70d0e18543e781950b5b158c15fc98b057d158e31f846f83d62bd21dfcbd90fd62f7a15dcc3f0f8103061f1809b0bda06cc04291dd0b5a08c406084df0a2e1a2c35582bb077e423c30c8c3f036a2b1a1dfc5a103010aee34583e303021684847861b0c3230fc31181b58fda1f8c5ee40c187c608c404d91dd0bda06cc04285ad09ba056c1ee8181003e00942d0815102a6030422784af0c2a065415d858d14b6257c6c2851505c204a42f085db0d321d7c0c186d70f5611bc3ca90ad036a07ac5cb41b5836a324c6778b8d195a062c1df41b58b321dfc2d58ce706461f8445a81b5118e337a237c78b11522ba4596910f16461dfc7de42bb81360f7412c86bb11a611ba060c3e3046203041728d5103ae026c2f681b3010a06040a88153204247742d685a107ba007c12c815b0c2a1e2c15d858d0dea145432686991006158c4a3c8a9165a1f8459748a98fd21f8c59845638ac61e563f487e30b8a1e5487c8cf08ac742b40f5832312f6158c3f08441193a32dc1a78fa88ac72f7c64d8c490ac632d2191cb990fc22e5a15dc6bb0dfe145c36986d10bb61842060c3e3013647742f681b3010a060401285a102a20aec1ee801f04b208c46a881d705b222a42c6895f1b0a176c30a875f09621b6c19180c1108e0aaa454c09b23ba17b40d980850b5a1aec46985150276077c237463f83d62b5a237c35308de1fb4311c1eb202911be0f58b3a86a72b1c3f68ac4857708c404d91dd14b60bac91b86d50dfd075e042809b23ba17b431b863f003200ac1f3903707c6075c0c081b283af026c2f685e320f647a435d40858576257c2c6809b03ae0f9c5d1808506a6188c0f5846e8c471fa44a5446f8fd225621a9c95503d6251a042c3dd07c6192432282030c7e18dc1038833031e424c042898f200226644b2897d069e08dc7ab4085831e424c1f1835310660f741f186490c8a080c31f863708de1e2404284bb0fd225a44c1894b0ac708dc2198f62810b00640138021010a) (ReplayFast.packedGroup 6 0x21240f580fe915b1fa43f189b8909325343f488ec8fef163435f43b18fe20ec42de452f896a006c01681792382170207fc0ff0a5d16a642487f681ff03fc2d489971356228e68988498bca21222d4c8ed0fd203fc4cf88ed0fc61fa46bd89b88a5f249c47641c791fa22b4451851d097a16a449e81c70a5d23b607f899b1a62255c4a481f3134a20cc497478786e210b207fc787124626d44a48d590fc226dc07f8d1e8f0f248c69089b1136a25246ac83f50036190c323802d096e18f431a80230f0e1f844db895d03d6255c0c79091091e2bd44bc83751322096c4bf846307ce0f8c4b38231200208dc476495d929207cc497492392462f6207fc4b50c8e18d461490910fe203fc2de4923924625740f987e91265248e491895c92db063c849495d8fd22532491cd59135e248c3f1895c924735641ee89231ab2063c849861b135e350c8d980230c7a096c00d863507ce0f8c0d886bf0462234c3f1896c935f0f7462f848f18522ffc6a983e309b226bc3f4838d1329317e0f589278fd2256a491c9231ab2317c0c7861b003618f431a802307ce0f8c1ee8231236609642f681b10d7e249a62fc0290046317a636c48f17e9249e469892698bf123c4bc812317fd2f6632186470c9618f431a87e91a5e26ca4d7c7e9135d24d67c682c11e3515862f68bd88aa7162c072855289b7147426d88fd06021582250c4a1041e066c35849258642048a491c923124a07d449a4c1d983a3c641598e5a90bb0a0c42e4c4d8c0e18042f34c4b8d8e1974375903f22a9307616182af1ce128d636a91568e3307ac5cc47178f9628d2312c7170c4a1c6260dd22f0fd2336260cc6fb1bbd305e02983ad0455305632984f10201304e13f8e14982304c46f84c0d8302004c91a4c03816a46b44524c01891e122c256cc010fc212b2600cc4b0fd231325fec6fd0ebd2fde70282651e11242630d810f173a11dc84989090c1206f42e985e5130618e434882a9065524260878b9d08ee0c9419681bd12112fae251810f24952f860c78d8096932d2417982fd1f2d2d2675f82f11d591aa687086a887a70f4c817925a968f12148df43af875e4482569c04718bd2b4605a8ff4959740fc10a4a6d806e31b2500c48922121c7c8144875846e21d24bbc31f122122de1e589108f2f06ac3f785168f2706541b68f54877b0ef460d46878b1a1a1a1dec793183a1dbc3cb86a10fd21fb45018dd517fa25dc60b8c0d116e300c1de8b49091e2b4c4bc8beb17f208dc23181f5140216347b64979891e23c4055860f1be50ef63cb87e9140622dc60181d312f22b2c0f583bc92f31e4c60e876f0d421fa460687ed182e37545fe925310da07bc0f683c7140229b48f5926e916f35ec5a481eb15a522c645883ba8f2f2b443cb8979116d29be12a89110d261f6a4bcca031af629ba45bca0315a211741f181f314d91e5e50184b1091e43fa3c9c79715a61e5c3f48ad0877b2b4c60d848d1baa2ff48118b4711e2060c82884b10f56183c2f28793085e07844bc88b707c60ef245bc7e90316300488d88b6968f1fa460a47979836280c3cb848f14dd1e5e3cb8a6f83d625e65f08b468f2f1e5c5378c1b140630a48488bf723ee12c24bbc9770fd225e25ffc1e503c617943078b7497f3095428882530c7a004c28d4bf79406306c6bd892094df30443f48c1290eb118c7aa482d90ea20b41dd4797940637540f98a6d07c61e5a536ca6f0fd229b23cbcbfd18361e5c0f58bf68f2f1e5c5ff87e917f12fde2d1878b18322fdc5a384410efe35ec247845d2236434c7d74dff8c761afa5ffc16321f12ff65fe87e917fd375650183dd18361e8424487d70c1e37543d084890fae183c6b483dd0fd242326eaca6f1ad237fa60ecc1d1baa280a6ffc1ed169137561f39144983b1fa450183e71ba9306e60d87e90fc6307260dcc1b1831375653681f315a136c633287530e013616203839106dd355e9348124922714fc489497180a225c26a8c6691bf5349e2f383cf236d345e2f587f09a0b09a433f84f1006e196c93688d10dce45b2080c041020133ce3098c8080cf019c0d480a086bb05341ae408191be238c92188070101339e33f8c4e99cb012c80b4a938a5a16945494ce3a2461c1a66dc6410e0d333e1d7878899330ebc3544c978b4a0104483c14d0ece0e0c48348aba03208522d4c8ab0b51320602b90e298fb35a43078d16893b043c24e4c7b888a1afa455c8b5115623f263bc1bf0c2131c63978acf959e382a5e4c01d01d52d0664c87e9192d176e0c786270bb622e259bc72f0fb111d61658e2888d714fc876446988ea11a42358b4088eb2cdc23a8bc898df19d48cc4c6d8caa48fa632c1bf0f6a126c21446d78d061b2c18386d6989f08fc8b586a2986b199437f4c2d8fc228d2615c90b05c6280a613c119062e0652612c06f0626094a610cccf0fd21fb46684be18fd22d22010c021004e048a5adcbdb16b52f7e103820508592f765ed8b5e96b72d6c5b04bdb97b62e5c3bf8b8c97b71dec3be8b8e96b71de45ad4bd98c32349a3a5c62f0e952f0e7f78bc314552f5e6d88cd519961dfc6304bd5840608141944bc79842309c6214bc38ef242125dfc21324ae444c3ea4b3b8b16244a597c90d1e6a0ad478b4af58c3212243d085e70c0e1f5a578c087013606a48064aef84f62db2031d169079a)) (q (ReplayFast.packedGroup 6 0x367432b838b043220dc82483391a76366c09f8b511a5100260da82ad007e011c6ce8657071608640048d99070a012c6bc40d7815a035a025c0471b3a19fc1318339009620bc83381b50412166c9308d3b099e05a426a44cf8c6e19bc77682e6870b0ce4025827900d202940b4c5031b35040633f86a4801306d4156803f008e367432b838b043220dc3668835103a20bc83383390412167c2cd85a10b4a090c0808a2b09d205a412e82791af219fc9308d3b070a34540228d29019a059c004814d17f6363c1da837107220b8a1c2c59b030e0f9462e41698a56166c0b48a2a808f0ce40da82ad0b360a1477e8d990086198c26780471a9a0e141cb8da70b4a28ac1c58219106e1b3440f8243020214ac2748169815222a40d08169019a426c6944397874a0d72023c4cf06720a1430485d90356011c050911700d235e40ef825f22cd0e166c884cf0672166c77e8d990cc6010c14281b5055a0e1410c8835103a366c28680a90342072c0b281691b1e16946d3839706b9133e0da82090b2a0b8c10481b50672229c6a6859b1dfa36643318043050a366c286813d099e1af469d84690d161a146d38d791b460e2c4b148a78b3616840d5804702f5165619c813f1b35133e09f82e68673366c683803504d608444188855067213a42678d9d114e1d5c2ca8d3b025e236475f8d7891b306d415682f9068a23643a78da091b33674342882a8b2b341c19c84cf1b3a229c3ab84e9006a09ac1088837100e41240da82ad0ad63cac2ca858f1af204ac09d852b00be34a406d81f300f9229e6838339099e3674274803504d6084441790671b46306c7248d79025e09ec3458d3b0d7a3c643a18da08673341c01a826b042220dc40381b50412017469d83391a520b9c099807f00be35e44538d9d0cca1d6446c43399a0e09ac01a8211106e201c02e8d3b02760ce46ce8f3f1eaa3c643ab909e9e3336746838f191b453d5639e909f0e92368a79fc1b5055a3cfa19cc26b006a084441b880700ba34ec41c88cd105e419c32b918d1b4624946bc805f0cfe234403f83390d49229e0da82ad041234a4173902d1b461d1c45344cf836a082426884cf05cd3cfe295853f15023662795c27b15f53c6601a826b042220c442a882f20ce06d41568c1b10f635e46ca831d12893afe3ab827b0d81392601a826b042220c442a882f20ce06d41568c1b1af209ec34586bd1b421d0c1a282ed06022fbc69d46bd8cca1d6435e4c1b85f6480a267c59b09d213c46cc853d099d08460da82ad1fee0844330865706ee369c1ae8d9c89a3166c2684ad78b3616841d18ad696070e8c7864af5983648ba4cbc4f11c911d963f18b0288d30e9475f435d8b3e166c3b241b59e7e06d46d383a51d7e2bd46d041b5877a0b0c1628d291b4206d412e826d04be09ac6ce8d791a0e080c34583fb237e3bb4795821787960caa0dacf3f1eaa166c2a38d991e32198430486070c0a175c2fb821706ba20c40c384af10aa36543eb89f91eb611341f1893908d2265c0da873d06913d6e2cd8bbd1e1a3d5e2d28d4c9eab0ddc1c58f0d1a990d762cd85471b323c643308f3f042e20bc412835d1e1a35342d28c5c86bb0e441d18d8f1a9a0d741fa845a9e7f364416083bc9e57167c2ce866520713c662cd8043007636642a38d2889a313a42788d9909a2366a02ec05d025e01fa786c04d0bdd3bb6022859d0b4202d48f64ee78b96429a760c2b11d11395672a82c305960acc78f4e559caa39841578e769cab0ad41628e549d7f19b43c74ead804600a408f4c1b8fc6306a254c5e10fa615c2252c4a5239612a220ec21508223f4a20dc41d08353aa60df90329d4f13c42604925816a04ec2b5806f124926362f2898c9d031ed49104b5180722d42724c03724d9202601b88089c8f00fc9214a8180862a0264bc65f192d2ffe2478bfe977f1e845df4e1d8586453a261c663098502ce15a80b29c1f0b4c82648b7863e22da1aec38306b936c63678db09b0b0f0c6c2446b827611aa705c13923551c4614287108203197c0804ddf8092497a4a2c27b128909863b482609bab0c6491e4c138092304a6e6c2d723e530c616f8c30818b03148e746df818a1b7a69acd3501fd34de69b80fe9af70cc45014bd586262fbc31c91568c3f2f5430f424d97aa0932266c613099934c60e18dcc9a43027486543ad875a014c0bc44c38086130a5a3c68b04fa2d1c1fd4ca9831e44f450647b7808a40121b4c7b706d1317e02280b919512f9e1408e149503198c540821497b3014c1d3822a96f301442a3854b2186405a57dc32122b5104632e8ff681670bcc059829a87370e6c208815717cd291e0fb8afa9337266c4e281f5148d266e0fb899a968b2ca40f98aa0966b2b7c0f98a7895f707cc4ee49c1947e2bec4e04a3f947e2bee0fb81f3139d2bd616283bc9373099c72f89b91e81290e521825f04ce3cfa521cf7304da3c324fcc61b0c2217640f049bf9c8e3b444dcc2cb077926d61028015005202fc28d49af845a08ac3188015055126ae34e82a3037a078a4cfc65d22a9266e0f989d8932326444cbc1f71689264659a89be92ff25fc7be83011d4d25fe17d82f91d8125764fc87e113ed24f657587e115d924be18d916e924f072483c492396fe2de43bc8b7c91fb290c57d48ed89461cbc08e8ace90930bb412a887481ff) (q (ReplayFast.packedGroup 6 0x34c6948c131b4e2b5c1d0827f1a9a44bc2d28da10aae14b45e98c6b04ce0e0c6bc8d8f078a0dc2069c0d30012357402591db008d034e0048d5d0742011a03cc0091aba011c33b807905b6422a03cc59b00123574829804b0a06386c02386050bee155416e83a111fd012e02380091aba18142cf859b0bee341c1d080d30342036c6ce807904e2012c16e8d291b4204cc3a681611b32386c82985550b0e162489b8a2f141e28ac3be8da682c314b440440db8012357402383a11a0e18142cd85f70cd60e5c140837d1b4e40ac41f896f233a004c69482dd1b32155c6a68da10a5a16945e98c6b04ca0e0c6bc8d8f078a2bba069c0091aba011c1d08d070c0a166c2fb80d30cd60e5c140837d1b4e40ac41f896f233a00c469482ad05ba36642ab8d4d0266368429685a51526090c635889902ba205406d40d38012357402383a11a0e3674138804b1a5204cc03c82ad05ba3684328874d01a6366427892410a5a1b3447788e30c3a1a92069c0091aba18142cd85a10bee386c82980570aaa05fc2c385891a9a27145078161145501e66ce804b0012357402383a11a0e17542e588ff1b32145c27880d308d246046d380791a99034e6cc8d290c0a17dc6d085570596083203ccd070012357402383a111fe366427882710b3616945e881871975012e68382710012357402383a1009e0b6c268902b210e3c341198c9911fe09cc6d08d4d0c9e369c6cc8d790e9a305433f8ffb0d49011e0048d5d00960e9c03c80d31a9a011c0258d910012357430486070b36059410d8a03059210e46d085471b320e4c1d4842b1b4e1694651416580f200246ae8047009e36446188da10f8638546d34079801235740258d9102ca368416483a9077a086c6d383931b1e01e46a6416581a63534023804b1b2200246ae86090c0e166c16f8c310a8e36641c983a904fe0a046c7842b1b4e341c6ce8339192e169427892171955034e6a6804b1b2200246ae859b07260ea40c38d8f1b4e01e60e58d91008e00246ae8c311b420b243e183bd0cb2012c1bb859b192e112c6cc88831c361ff429580e50de2277419f8ac8808f012c6c880091aba166c6948079008e0e4c1d48d4d1b1e369c0e780d31b3205a482940d38f7e325a03cc0790b36061c68380091aba012c6c88d29058e01e4069822705d204cc100817b1b3a35c40b28da31af2306c17d826512e505ee6c88d290012357402583a71a9a073c03c83e3058e09c40d18a3a82cb167c2ce868b1101034e0048d5d0ede09c41328d9d1af219ac34583d7204a08ba03ccd911a520b1c02580091aba01e41128a02815b0f2c5b640798b36168403c817b1b2234a46a681cf009600246ae859b0752369c56c8d9920a605a42cd80091aba36446a68d29039e012c1c98d8f0752369c56c8d991c3614ac01c82c706ee341c09980db101e206c0d1816480f3364469482c700960ddc0048d5d0bb2172c0d080791a9a00e40e783931b1e059440e881101a634ec0d9803900123574100859d0b42019401780ad124d01e60258009074e3572025c6090c0e167c2d0804b085210ac1e18370809736442cf85a106e6363c03c8d9507ee06d40258d0700123574027859b06fa367419c827109a22f140c38ca0836b16840048d5d0b36483c6948d910b3e16841b98d8f00f236541fb8d4d039e0dec57040798b3e16841b98d8f1b2200246ae8079076a084469482c7079635e40da804900a6341c6a68265039e0dec566821d157d06d669480091aba23cc1be827f1b3a341c0998033036908466c7804b1a0e00246ae90871b42013c1da837d079636746bc82710e9a1944268805f0cfe45b45fd40798b3e16841b98d8f1b2200246ae859b0422167c2d083731b1e01e4694804b1a0e00246ae804f1b220df46ce827106ba08621bec2810e190d7668380091aba421c6d082c91b3a134419c8bf1043e1e3c63487c31b4d0ce62cd85d50b96145c28c853f1c35012e6c880091aba421c0258da11b2200246ae859b04fe304c023896f1b4e35346cc87c30b4a31ca025c0091aba09fc02540798012357406480791a0e012413f88f280f303242cf85a106e6363c6c880091aba01e46bc833904e60d74029923717b10d760048d5d04e6364416380c91a9a073c5668abf246e09c40098b6d1b390ce60048d5d04e6012a03ccd910192167c2d083731b1e00246ae859b00f208461be91371b4d01e61328079001235742cd85d50b96084410c81870672386c82988ff0aca146219ccd9d00f217542e58d990a2e13c462c42199b3a01e40048d5d0baa172c4b78d990a2e13c45dd4211801235742cd866b04220a041ae919d1b322ef47ab8da6842300246ae82010b3e16742cd8e1b20a623fc4b786af0dee0ba20dac26500be00246ae859b17f6210c403807f09d213c48298d98809700246ae837b06fa35346378da6808f01242cd85a1074e06ac0bf40098012353445383388013011c6ce8657067206d410486090b3a16842ec803f0012369c10c8d3b03be012c1368131008a0844417883920ce23341318d79040609e4034802f1b5622a44f084e903aa46346ca88b71b45098e33f92608433366c0048da7067206d4104859f0b3608641d2846905ce1e3431b8eec84330b8c172854521d5012e171846905cd002619c8009009604f46cd404b801206d4156803f008e) (ReplayFast.packedGroup 6 0x7d44f54339834a079c0c2843b0b960df42fb834f0f6a1ec41b781eb0fd2183c636868f16a61ecc20187d10671100e0d281e7036e1eac0c2843b0b960df424485f7069e1ed43d8836f03d61fa43078c6d0d1e2d4c231840310f2181c4aa89570e7a1ecc7d38da908ba17cc15684d50db21c8c32786fb17123ecc28f851d0f7a1bb47db88eb0f16373c33990470b463c942618fb089ab135485c468f834a06140f3843b06fa183c63684890b9607ac2fb87e90f6a181c4aa89570f6612343928b6521721bec490460792aa255c1a781b70f661eac2fd8dc3167a18145a9848d0e4a060c85c85d1067e2e345ed8163169918162318237116117de0f5860f18da1fa45b445cb830a06941be860f18da07ac3f48b5e8b2b0f741be455d83d62542244c60f06fa31b40d2818503d612243f48b908aab1fac3f48c748a0b07d44f3437d86fa06943078505076a0fb2282c8fd1ad207cc53f44cf802a307a1bec4cf0bf61ec41be817302da17ac6a981a5030a1414307860b0c0e17ec0c78bf503be1f3c03881f50fd228744d18b9e899f1ed422c81a5030a079c21d87b10c1e2f5c3c585051ad20dbc7d787e9099d14163f491a0899f31841a78c8683cf079c0c287b50fd2329223bc48f0f621ecc3da860f0bf643bc6b48477212206545ff84b10026360c867882908ba36ac8e2878888e31ecc2fd848d08e1079e0c281a508c21fa40f581e688e31c9419f90b888c307cc0d243c7896e03fc69b8ead0e4615e20f3c7b50c1e2a1c6368b70834b06140d287b50fd22bfa0d2c1e7030a1ec43da860f08c211c41b781a518da12241e387e915ed0f1e21a860b0f560d3c3f48ab5164e06e4232840303de21dc4ed83c724de03d47088b1f01fa2b7424687251f6a36a42ae88c8834b06140d284ce88e306940c28471099f1fa452444898fd60612238c3dd03cd11860c287e915d1079e0f3818485170a2c6c141a5830a06940f3c7e9161106960f381a514ae079c0d0911c83cf06143f481e688970a1c1f744059ad224e21acc1ed1569079e0f3860f1ad2068449c41e7830a1ed457f843503ce06843d8860f0c161eac2fd8af703da2ad424784050eee402c3c48dcf0ce6199c33681e1032a174c0cc8ba702b605e428290bd112a2194431855720f60d6448c8b17162237f43e281f700f6149437489db17420ef2202c1a106f7183c2fd81e1032a174c867428b891e065484890ce83cf06846c181850fd2183c0f68d69156906160c281e714960a2c30781ed1ad22ada19fd1f90aa90a2e0c2844b0f6a2c040f38a4b15f207b455b834f0f620dbc19f894b129a2c2c3d9860f0bf6291c8488bff03c2065423b90ef00da20a42f28adf1b060fbc14587db174e433c87090bd112a0ef4267900b0cce19b45d0433f830a079c5258b0b091e33f20f3c1850f6a2c04585844b0c1e1eac6368ab703ce1184244848d15f22b7c596834f037222f45a7886910e60bcc20241e7830a2c2c3078c6d156e112c3da87ab07ba2cb45808af908e210bc25841858c1e06142ca8c6d08961ed4653843308b216540f387b10f661eac63e836f19120d3c7d6837b08c2128c808833f18790dee2ca837b030916560f3844b0f621ecc3da81eb16fe2dcc2198595091212341b78b6b16aa0d3c19cc4af1f5a0bd418083388b3b07d44f6459588961ed40f58b7312b62dfc4ac818503ce1ecc2fd8b9707ba2dac1c68b8f0bd642e48fc87ed172615563ad85198cd2199c3f844d58df61d6a0c2c1f308961ed43078a89152207ac530848f154a1354541851910d207d40f089c9030a11dc42d846314f114663da8a8903d6298430787ab10e6155442644d583d6295c53041e783e614640f382b983d629820f3c7b50f62183c0f38d6906dd079e28c84d503e61f343e8844b0f6a183c0f38a83215e0ae20f3c19b07aa079c1ed8afa857314640f98aa50f6a2a2422584d50fa21ec42fd838d153642445ff8195174e24bc86784cf02f2373c33690bd0572159617383bc8aab118c53c847703ea272228cc7d109aa183c5fa83dd0a3207ac5b545198f6a1f443078bf50a32151e0f58b728a331ed422587d109aa183c5fa83dd0f620dbc3e686070bf618641a781eb12b2256c5cb838d171e17ac1be817302da07d44f683e7034e06ac57985e70d1e02ec4248b55216e12c40a0832505aa117226ac1f30fa2183c54881eb17ea2dfa268c4631f020bbc3c944cf8bf6437c29787cd0f621e2440990cf0d1e053c626444b8c1e2bac22584cf16c22fd40f98a7c899f07ac575444b95d6318c247842983d62d821fbc2e3074b242c1de439780c219fc17c8c4e867f0cfc4164385917206ca1bec5eb174d0dee3078bf4860b0c141858f6886bb19c485d433f861e0c1c19cceaf10523dfa175c4971c650b6e1f288fc85af0c4c34e42438faa2bd210ec3010689086616b83bc84231d0c363852d0dd9072e102859f0b3a072a106cd6304da36e20e7c1cf04da09ac68c41cf9a0209c46b641cb8daa25820dac26704c505fe17583bc82f709cc45b4169803a1ce20b2c4511405012e01c804a82c30f2c18e851081b71a4418f825a81a71b2c02387470cfa2144445871280f3181c2eb87d48097213c8248926808f0bd48c7400980123574023804b00f20e8442e4079801235740258049008e18142cf859b0b4217dc6ce80791b32)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1016202872897bf1d640a44bd781fe16144644bd3862a1cea24bc1bf092e2f7c17544cb899617025e8d0f502812f3e1c88393179344ec1bd4bc58ba20f525dec0ff216d2eee8fa83ea974321a425c906301fd2e7e00e825a97271adc8ea4097812e0a1a5c7c06506f92e3634290dd0dc91ac63ed87d90bca1ac25c4c4a306552d4624d81bf08592d3e02288a901d52c5e29a85430c21182600f818d20190f1e25c83c6823718240ef4117822e046c0174af18df61acc3b14077821201da55fc49b21492a6e12f8f3089a32c5c54c84d110662bc240bd1d7028d134655f8a99159a2bc454d818f18da25e424783dd0c1e06ec0de881717fe1f6439c879b227e0dd41f184d9169e0d3c2688c430fd231025a7cc950fd2324a5a6c5851c110ce61f18338966f123459b4b3d80262f22597c3d716492a6654c8b16884f182c3068426964b02ac48a46078c0e358258fc58b01ca05240d586fd0b16154c4fd8b1e964717ec3058550963f2c7c0a481451dfa24bc3ae4b1fa0a60b9a54cc1f315312c5e59287e9164528de3798a3695e715e407f4af183d62e3c3f48b8c95372a6c3f087e319d91fe606f87f895b3114414a8c649533428454c4acd959a1fac3f48ce8959b33ac3f68cec957f32bc3f48cac953733bc3f48cf09527031420d48ab818a1842261c8ab09852a2630d837106da48cc3b98c76950f0dc41bc4a83809e1c3253fc20704020de253ecc5118c610ec5714577828e01140a245758e4604442c285750aee1834927493597961f8c5e7442b8bfa10aa476c8ed05820b0c74648ed9e720b1c73148d9855e3e5215bc93511da0adc46c48ed91da3cc23d2c7690f4929d60d88af094e702e40024a639cae0b2c7944a5f8c6637fa52ed10121f9295e28891bb028129463e182b3056a293e74b83831cfd293627886528f9b1f0c3e64a3b87c208ba515cc3107c2421a507c26704c70be413149eda0b62342131d05b04c5278612c897380260074078465380be19fc85543978ca61e9c1cb47658eca2bfa4b1c2af1dbd2586859828692b73e4c1808eaa903712e440d49598eaa05224a8ce131f26249e60d8f48924337a47458c1b1ccd246613b868b23f92436434832691db0ac449a48d9855e3e32464c4b7097215c407f48b5877a22c6597890d05620b2478f48a785022d9a427c84f077915ce25b84b901fe16142b946ab8e421aac3b04899817220da2b9c57119061c9c36f8572912b35ac0a04883817227c2440c1f303da2aaa43cc8690ebd21de3af86850ec521ce78282b11e1121c616082af1e91206e25b881b01fd21a639380ff14e521960138c7e90c7218c74682b31f29218e16382b11cf1216e42d826704ca37b242dcde504e239a2428c143125e1d7a427c84f10a20acc7604851909e3e441638e76909f0b2416582b51cdd2136012801701e120de02280f089130be47a4436589120d92416d02b0456207e024814090231f8c53181eb1021206e2c28572830300640158180902b007c0098180902307b4526480f8232146a404c49d1212043c8f747cf8eb616346c647cd9dc60b2c72547c59cf20b2c7d247c385660ad472847b38d521fc21ffce6305663c820abc01702ae0ffa3d5c747056a3b423c7d08f0d7d1e36012801701d11dde00a910c83a3074479d82af1f31074615a81d08edf19d435a474d809208aa3a3cee3058a3b12396c66b0d751bde0328125024606f45fa87ae8d3b1bdc34e89e08def07ac0f789cc8db30ddc1f1889d01511b3630587d10af108a66d58229238d0f061e086af95562ce40f98a4f0d5e405235ec879117d0f060e983c103a61abe3f4916515911a760f781f515551a3e026913301aa17ca0ebc1d7181917de08881448be71ed421643bf877e07dc8bb41c3854e1b7c15281c30c2116561528d31054d13ae24d8ea888c30c6c032856b027a0df2225c65b007a12fa1bec0bf024509be32b826f1fed0a3e31784ea83cf00cc14741dd840a3754684406d80da07720d2cc390fda30ea0c2c0ff0e6a42d43984115856a04bc17980b320c20d12055c185034a0ce405581e7022a23b40f985f6822b0ce40d28185022a17ca1bdc2e5165e0ef2145d0cf02f9045608a860f03ce0df42468df30fb504561be81e7091a12c43da844b125e079c08a87b1051603fc396845d08c20a2c1be81e7091a0ce43d8860f0bf607841bd9091104e373c3368ba7009a0b9a230c3390c1e35a46c1444b83ce183c1be848d03c510163d887b30e5a42e20f3c0ab0672079c0d281850f561654225840503e611843f48a9888c307cc3bf81630b561fac45a8a75168221c4347444b88c2112c0558339034a06142fbc1eb0fd62972225c37d091e0ce43d88a570c1e17ec0f0819506f6174c0cc900b0f12373c3338ba704b605e444a844a891307ac24444778ef624e2055c33906fa1ec430785fb0bee123c0558a57051642440f081e30bca06643ed872301fe11dc09184cf174e360a055c339239a02ac6c144718406081419340ab86fa17dc05585d111da03fc19c85fb21be11c2347c4631099181e3d887b30db242e2145c7b106fa17dc52b83390bf618dc3c4828a8c0b401400988a48bef0ce40d281850be707cc0f585cb8fd2297a2cac339080a447228ec34f0c0913560098c52891307cc5284405830a1fa419c860f08090ce62ca83388807) (ReplayFast.packedGroup 6 0x363c2538ac106f605fc05c813b01ea358c79a82d70d8e3c24149888b0ab6181207ac3bd1b1e129c560837b02fe02e401a82c51b7e36f47e9866305ae3d9c60d888b107a156c44884bf09da181460d8841110e0bec07a83bd02fe02e418b8293224e1b1428f870f0552301c1fa88af08f611e40c583b911850b5e16b9157167206fc8514657810214ac0bf853f0a6a150c072821d055a2b04693421d855a2b041bd817f01721d0c6b28d631e6a3cbc363865b0dda239c3fe906710b2306c10e887b1e123a7c32b8f2c8e870ab4560837b02fe02e401a841d105e20e441890670ffa215460d821d10f635341468dbf1b823d9c7e4865796720c4c20d81db83b631ca146c65d0f3102063a1828d077a02046cf44c1858a3f6a040c3bd0eb60dec0bf80b91582363c0408f331a523a7c04188bb1e5d02061de817f06f60b147f086570cfa020475c812f0602020c7e9834910ae0a248c6815509d20aec7f4408389e233a2040c657058a00d409d8fd7009a014477a8fd309e2463446f88e301022244723880700be13040418d190b460cc45ea8313030e30e2146c28d1e622b046ae8fda96730c4c8ef428d855a1d0c0bf8ac11af20a347f38fe31e6e194459c428d95820a3479a8eb91fc208745d9826e851b2b043638c4b1e663a7c328867d0602087442b885310aa0a2446588cf0d461c4c3ef828c98972b0432e899f107220c44668855043a3adc625873f09d213c415d8eb29a4f3f9c6938f36967300d459c4d7982fe04ec56087430eb604dc4ec474382fe1d0c6bc8d9d1b430ef46cfcfdb058a3cc26cec2ad1b373f7460d883d10623666798899f1fb5365613d8ac49b2304bc75a4d79958205fc3a1875f158a09ec7b1417fa1b605fa3a1c743122635a45608d790469363e7f382c51e6d35e64898d691a510a4e34182ed062e467c14991269977081480f926a92ff2b046948235846a32ec75c897f1fce04bc82d918499770ef41628f371d3e306c17d812f20b5222e1de837b1af23f9c60d82fb19762114362888b054e189418b87c9224d35e61628f371adb1b1c65d4d69855a35b43a782ad1ad235b67f38f35183600d42da841c9ad30ab46ae8f371ac3306c17d90769abb0ab4693485f85ee0d0a3a1cac10e86217c56247438e860ef413d8d199a323c223a1c85f0e862b0456247438e8609ec7844743855a00d413d8f671ed21d0c32e8b39826e278a560c74f0e923f9a42fc37b10be2ce479b8f0904f62f5474f8301157a0c442588ac09673217c1de84a706f6346413d868b17aa34c46ae8311224e176425881e503aa2ce26aec68b12e6095a698c2c51d7134a609d80ee9a330b147b3485f8e7a0ab46988d2910be34626a6ceb31d763ae433187989a333c247b38f691d4a267c5d9821c90bf0ab439e891306f61a2c68c82ed0622353479a8f2f1e6e3a7c6ae86c70cb600dc42b8bf3100a1ef402e8f3909d2217a6a6c2ed006a353420e883110aa357609783449a9b3acc75d8eb11a7708545d9887a9a33346479b8e9f06022af268cc2ad0e7a0dec01a8d3b0c9e199c68c8c4a9a77250c1e7868b04ae01cc05c92511a7604bc35f858d12b934ee6a08d3f0a11312e75c8c4b0f7a3af2694c2ad06f627a46944d31855a1cf413d8d299e123d9c693c99f1062215409b834a98973aec6258eb89a3304bc4f1461f84fe30c213ec665040a342c03483fb04fa01145d680d50c3d09f613e89e8995f04b4619487980ca32ba35dc0691a0e1a2c1fd91bf014a028427e850f0326179c35d879d10f134260d5912c9a0f01a413e887c91c323842a84185863e0612678c6910db615ac4978e3104261cea677c89314d933b62ad859099d70b7c4534ce9806e195402e90a92319338e1e785e699b7019c05284fb0a16349a43ec045027e21f2667c13b21d2165a65dcc1b24161c5210ec12f04391cfe39f918a995f04f40524cad8d161afa655c66f1bf5328e33586be93af14b44eb4ca189461c943584c9580ca011445285811a29036e0b480da99271c8c36687d499131b744144c7f891a12c263bc6d507a20e761ce82aa98e70b946a383d121451eae31986410e011d1e3d582af0e8d148e0bc92552285109e2918bab13e2109a635c44711f931a6156845c98c718cc66d46a98bd623fc3548d1698c339841c08e7e9433032c0688a18947b039451e4bfba37e050a1adc5210afe0d6c5fd42eb837e0baa365c6cb00be1a0c1838c5d847e482c3894c59a27a47ea629c0ef0c26441a350c9fb02da036227bc6a1097a13da561c391123515e630d84b7097203fc56181110af21f4c0f24c518b3613846cf85e6877708dc1dd4bdd914623f25add1e3028d28fe0958a3e8e2b1a0c38a4af396b62f724bdcaf312f51ee63dc91d8931b1954753449d891612722ecc5d913192bce25b8af296a31ed45a84a7385aa29ca137c03504dd112e296844a8f6f04e43db4c4f80de48ea626c6571c39244e028891298871c7c38d872301fe19324dcc25f1371020601f80808f2f06bc3cb490985f245d224ec49d1211310633a8cce97f3080c5fc4c3d8cda338a613c205184d307e77981c91d0d303625184048233128c39290c902321ac25fdc7f902852fc648d8384974342f487082e6870b063c313838495e718d43238ba082df128c392810f0d6104660bb816f02311ca625b84b915e5)) (q (ReplayFast.packedGroup 6 0x1fa450e419b9c521ef471640ad8002013c8e88ac101d6007405a806103362b1455e875b015a0caa0cdc2730001062609b8c1082cf3f343de8fc881e71a2c2ec83cf0a1101ee7098e29016637c2030c95b05ea0bcc75d40119f1e389c7f081151d6d0006000817f00220ab4030807b1a32097c07980fb827e3cc2079c17f008a115c1bd407b800200440308d8f055a2b0412e817f06f603ec09f807b01e63cc207dc04508ad03ce1368083858a3f8203dc17f027e1d7c1fd868b237e0c4489384b122121f24669406180220dec000803f010211ec135818b04ba129c34585d9055a2f548938e9f03ca020a008cac1000205fc1bd83bd00c20394073801100f603cc07b837b02fe000456083bd00c20394073801101e601ec3af922713b22c7419a8adb160e0cb46008ab301f63ad207bc17f0a562b0429f80f91e6a3cdc74f8f2f08f2196c07b879881f32b0412f8f691ece3a9423c828d01ef1ff40988859068d03ce12e8069014203cc3ad89d9066a2b6c0fe8b0681e7341c1fd875f07ba2c1a03dc011077a05fc03080e701ca000412e837b0172019449f857b01fe0df4613812080230ef40bf806101ca2b04000825d06f600fc04089e900223cdc7028e9f025e27640c5875f0b0e3cb44ea87c900f6277c4e989bb06721f62008c25d13d21a642958ac103f209ac7148e2b1a1a37c4363865d0dda03cc180818b11ce23ac47787fd0a7e388444288cb208e216471187c90966010c3128713068e12fc07c80f701f61a04008847d031213d2030c3bd06f605fc05c80610336059c798419b80020dec0bf80b904be066c0b38f62833705fc0008ac121d609b412e819b041a36ec7ec81db80d2011409f8cda833701a40bf8045000209741bd80b9040a341c1fd868b11921d7c8df802f052a0c445d2910916562bf4559846d1f8d018600080611e6e09ac71540618002018479880f384d63892040c0811c0a09c4799408184da09ac7134061800200fc560825d02fe018404080f31e6a381474f86c704e204bc1808f3312261a2c797865b068e215446786eb0f7a100479c40f381020ef40308001007e2b041bd826d04d6389c6f88301031638843e48adb160e2cac14a86b1243e2bf45598465168102060308001007e2b0412e817f06f608143ad89130d16020479a8e051e5e3a7c363865b025e0c040c58f2d0f920d1c42988551196233c31286eb0ab61ef407f8f390cce181c35f858d0e2d02060bf875b00c2000401f825d06f602e4102826b1be2062c71087c9010203ac5eb851b010712c40ea8ab081031a2c009804d16da095c6fc91cd078a2c3470c83d706fe2bb2030c001007e09741bd817f017204ec1898b39184a01bc12b819b0c720aac249886a807f2fdc135825f1c1900060418f310002020c260400181063cc40418fdd01061d7c560803f158a0204712852b1fb619743cc88e711d6419c81e841100020b5c13c8f62807f02041bd817f017200fc156883708f500fe0418f3101063f7404180f309da1d7c560851f02562b1413c8479068a215c818803f1ece460c75c403f8cba11e47b18eb500c21b0c10a84111f9e00fc26981da8a3f05fc84e837a89db43ac0bf41db9fb23d8c7788ce70fde1e9c7ef40f381023894041cac1010205fc041852b0a7e076c7f38f371b1e38ac7ea865d042a2a04261882f107213a42d190670ffa187437887bd1fd613b475d80f324c21d6c7b48279158913b60bf813f008a345449f83e50f150a4e0bf851f0eb5076e0bf808106f6076c156829318be3812149c2ad02fe0dec1628c5f1c51076e0bf80830a8614d429f852b158202041bd80b9077a03941498d651ac63cd47028f2f0d8e196c37687fd10b221ec796841b03b63a7c180834283b70c5c0ed91a68527020c0bf853f0a562b04040837b09da0874562860504f216d475c82931ecd181656282790b6a3d9c7e982fb042a2b6c418831710aa21ec7e445b5851a239c4759067207a08542088f6100020b5e17d917a843b14ac0bf853f09da2b043ad85871a0e147c23c821d05ae0a3436188e7042a419c8c28eb28a3f0a1449f44ed9c52388c565828c810702041bd817f0172020c7158167808a04fc07540f39226341c7ea8f69042a0be4418885502620d12041cac1010205fc041812b027604fc6f88e051c520c0416286c70cba2fcc4f187bd008600fc7168e230fde37e2041cac101020dec0bf80b909da0ab40758031009a01140288e051c5237e4711841d0cba20d441c8831103a1ff44668855051a21ec71080831c1a03cc1888e1906fe05340b384bd0e7e251471344ed877a3f5c022847b9c0a0b14714447985f60c0475242d79d720a4e7e991850b6a085210ecf611d4a085418086c283170c444a240f581ea1b0c10a84111f8a000443d907322f503d67b08d3b1ebd020e17d83428103020c7ee808101062b046d0852b055a3cc47ed86c70cba45444cf4083810205fc2a185350a7e14ac0c5821d077a03d46c782931e663cbc0418e9e85270b146988fe101063f4a10ec17f0a8614d429f852b055a039410e8fe31e6e3f542788a8083172b04040817f0a8614d429f852b0cae0ef46c780f505263a7c097830103160ee4784418b85ae062a149c3bd058a34c4097830105263d9c1dcd05b18350a4e14982d78b163652149c12f031709ec4e640f5877a) (ReplayFast.packedGroup 6 0x1642185d26b0fb10c161828f691e920c2c7524305861e0c141838eba861f3e4c1878eaa91eb2b2456f823715f123be77f8af69073184c3c547fd82fe04fc14344f3840208141bd439d86f61b6c5e4428d87264862062c0c515260e72111cabf11f900060008839044613cc1be828c89e720e41118281051b066426e422389e6088c22588390002251c46586190e361c94391871f0c0a0cbc1de87fd09da12c43e98483125e0aac0a08145147a007400a8c13229a16340538d0914ea06c42e0828d09a11ff669b87250e36080402787fd1c2a381c25889110906122409d87630cd62a0c5e7921889e7088c000894711961c94302833509e5088e00082230e4a251a111c44b1072000447784ed11ea251c10fcb930db634dc140827f030e0f9c1f087630b16415c10f8483125e050210fc0ab0402181c3eb8675043e088c2e885c10a460a92005c6f1001523d600088ef09da1b6c41c89470e461e6413f812f09e523be41c80010ffa23bc30282730502122409d876291df000441c87fd009e112c4a3871b0e4609cc14083e10ec602ac3028489200a2354452821f22522dd241cc947089620e400048cb958e1fa456448c38c2614620eec20501560772457c8af04be099c79948af9e1209b47b2488b822a3d22443cf8d05de3d8a442c213125d21ee258884f890624ba420c48d082120f62468bc8907331fc41bc37b0db6294c5e444e18e9e3f6a1bec66b0dc906663a787511fc1023e36d831b06fa20d439d8199011e186c34684e11c3520a64148fd0906b0c6c46a48299d6630cc7b0481d9d0604b475947fd85a244ca3e5ca21143d1f260c383e10999020e0418f3283bb1c8c07f871f0e3621bc0ee86068cb7196c4b247bb87260ea490c479d977e15621e9c72301fe1c7c38d8619188621bc409859f07a51e6607f82011906425c0928d13125d1c5e3a1812d0e2d1d0e74382671ccd1cfe09887179d6e099c752448989123aac1778ea48e2b33743f08cde8e2704b417c8e6689130bcc244470f9be20bcc70946f182663a121eac3d50f3a21a2376c68519451b7618c84b08daf3a7c757837f1d351aee20d84b08d631eec84046839b2238920dac1b51e651a067848e9f1e660e5c79c46638db61a445e9465b83f20cd42364657809233fa312c02917ae03aa236cbcd0fd22f2a056c68318b9000623680010eb619ac056875f0b16161c2be820105021afc34586250895155e02780570aad189607f89470c0e251c246848f024a11e4302cadf0fd22b722ecc6bf088a13022e7ca090fd2282a2dacc7b15e911f63f18b9a815b02b423e45af806601fa2adce8b05f6399a24fc49f2211146e2e785d108af1a5c81d4211817e2ce2056c0ad1582000410884d30a36115c58a82830cd61b04593850f182646746aa85c116521de4268451b8002084442e8283009202b4276875f0a1a112c1f184b1128e029c6c68deb091a457a108c21108d9115e5608b068423146c1088001015a13b43af858d17ae415c225866b04021afc6c689470d16181c6f5848d088a302c41480ab044a11e422b8abc8a0314042d28d548a3f330c3f08cc48a033bd4726852d1ddd11e623c8f6905f23aea27ac5fb203e1b7489285c288972c243f48b0a84232b04108844b0a021d7c26e444b8a360844274855b015a13b4560844b026e12c40c584f513990846000866b0a36415c05684ed04021b0435f8ae70ebe18f4344868b0422164428f895d09ea37a47148e230a5a289c3f18a2889eb09947338f6713ae3d82108d057158233b427a8de91c5238ac23a8e231c1a1b1c32d871511ea08422b3cf6b1ec2169476b455b9842146c00080ad09da2b043af855b0b2213a4280844b026e274a225cde91c5238ac23a8e2308961b1c296865b1125156e33582010b021afc573863d0d122bd428fc6070faa324c92483171911146e14080008a1337a4714852d1c4513d60998e8b1d1235b4733412f825e37a40968df089e7276c3f489dc8967185c05f8569062e12cc03685af0bcd13b6174884e88eb11d46f444c18f9630b4519412f825e04cc72144bf826638aa259c617062e159c20d8828820b2a7455240ad9582000405681050eb612cc09c8d6b00c22b6c1958b29160e123459587df164d12ce082875b015a00040278ac123a203ac875801d00c22b6c194832b04ea1ebc583848504b218bc1f18230820b02b456080010e6e0b44082813f02721d7c0308adb16ae0ca419583cb15dd041605680010e6e217408282d10cd60a0c0278ac1040243ac5a780610a1a1d7c56d83291b6a1aea056c0ad08fb1d6c236cac109b910462088c46815b02b40008ac11ad61374000804f0ebe2cec09d8061050211b422b8329157911b63af858d000219ac656446599aa333465f8cc909e6330a056c001009e2b048e880ad01d602d4194806115b61d7c3ad891308ae0a0455e427184e209947b2445784ba1c3433584571c4638548ce8393033638b46fc8c971c31115e12e870d0cd609947b38f61006e196c70a919d07263dac76b8f530b4a1ef448344118fd2311219ccd0f0fd21f8c67b42d794621fa4517428d9b8a36cc2d28d4e849b384c7158e0d05de0d0c42b88532062413c36b40ad8002013c56080ad01de03ac00e8025005202d4126875b03122762126c25d0d162db412b824d090a06244e941f9943e))) (q (q (ReplayFast.packedGroup 6 0x1d8a07ccac506f615cc05c84f3001e07ec42680f9216618761de825d029a11ea07cc0f9226507ee2c581fb0ebd08fe02f834310ae215481888cf11a208fc30e8fe08db3013c0038489046b08d400846c789120a643ad46c38eb61d8c007837b050e118457a8725073a2afc462429b8faa1b84437429995ea1c944b240079c52384c177834310ae214c42a9031209e233c03d829b016a001c075823f0a561872149c00f1ab213cc57a8dc306f61adc35982930faa21bc14c847912c9197639e8757122638ac71182fb0d86085232cc3e7133517fe01a85ff133d18b610a8e228a031c44033908e89f331fc236437d9e66020c8aa421d826e0bbc3b1821d1c25003e007846d04720d1e25882bd891e0f0214bc65109e200dc329423997c61fa48d44235a0ee234210ec189096220d4240892e81ef3d9c68c80f71e1103d67148e0508f638ac80980f483ff120c1ce415f93ea1fa44fb414d82fe1cf43af813b122635a411a40fb858a19748aa883110aa217c7e340f7806a245a057ce050ebe0874715403982fe01446b4400f8072003c05780f7115e304c55e40f7815e003c01c91931ec502be007803909e60004057826703323f8413388af18263f943de8a3113663344457804903ea0b5c87784f8815f003c01c80af10ba19ac2798c2106fa46d437283d7168228c411b884121e102be007803904be464c798400f807200040078e0d007e09c4335919d1dae30840a6866b233a3d9c3a7804f16ce2a0c07d8e1506ee0e4c1f18f6b1ea61ef411c400f807e003c050c26704ca389a007c0010cd646741328df901420994714874f001d02860e48de88073000405080f7052e00e43b188af23aa04fc73381c903fe3b5a01cc29701ee3d9c050873d057a0124335873710ba0ab41bb8c1301f646741c98f6b1cce3b5c7a987bd015e00e43b3887712d2057a057c12b0e7a04f43ab8b3b1d4a11e47b080af068e00f42968c0e857b05fc09f8f62852f03dc0508e0d007e09c4335919d1dae000439e8f6701f605320afcf6b1ec2159c29682bc81f719ac8ce804f16ce2a0c16880e51c2a0ab41bb83931e923dac7a986c90f7a19643b386eb11d6208c3c185a3206e159a07bc0a1000203dc13380fb02be1d8c8ea813f03fe307a0afc0fb01ee21741c983770e6e0ab4335919d182601240508001052e0f8c316815f1d12072477a415f82561cf4000815f027a162c3ab8b3b08f20d1c42b88551046233c28087bd1d1a18a60e48ef68a0314040f98a968a03355432c86eb0c521b1c3c185011fa9057e279800110ee1d7c4b486bf0f0a273428785c109a21b643de8ef702be1fa454a46d999ba26b43f1921919c118b607d80f710ba0284609866b0e6e46741c9829707c613cc09f813905a212c43af881b091248642dacc010a17204449c429789e6356457a92190ebe04fc09e858d09da11e42da89650c1e473414b83f10523056445c40fb814203dc12f80fb02fd07fe1d38d09035613520fdd0c101f31c9457a40f78e7a000407c803e814302847b380f703fe38346098f6b0f7a00043a0829103f63d92148c85d0db214347b141ff814203dc138866b233a3b5c7b3873d000202a40ff870d045e38541bb839307c63dac7a987bd029a08e67b587670cb20ab476b82d11e92403c47588230f06057c09b89c883ff467476b8001009e05360e48e66815304dc0fc40a1958a03dc0a680a909da099c05087630eb63f842308c130e2e3adc7f284c105f21ef43928a0a8143012427980010cd6217460986d907260f8c28680a10ebe008c90c8ada81532b140a680f70092019c13381ff0ec61d6c6dc8dbb18263f9425880a90b0e142c27d90eb0bce1cfc3e984c081532d3c49f80a90db214fc39f81b1035617045e141ff809213cc5b3866b15060b4460986d907260f8c2868b33222e1d7c0118489243212b4192848b0d6107ee3d381f51465053607b873d000203e607c800f83f6013c13382651c52389c5b3866b1506385415682d1233a0ddc1c9819b1c5a384c6fc8e190cb20bbc364900f029a1d9c473904f104a0a440ff800f047218b2562c0010e8307d40fc40f984ce09946f48e270cd6467456240f782fe0dec05c80f71a323c2401f88af008a03ac2958f630b0e21e43ab80f881ef097c0bf837b017200fc02280e9055a03ac1338f331e62161c43c875701ed16be02f85ae8dcb464c1be8740860b19ac37286c106060c142bd848f02492bb6116822b0c6241f256dc1f50981077e0ef88fc920b24147644acb8bfa38da562c1c91bf128a60e48ed6944f28a420849a1944e268255ecf671eca3fcc7b54a3194620ce2558c01901d50a8e3498b9f05452a4e3488d6f04ae0074109873895032a843f48a9e94631fb467a430b9bd60c2a517c7ed19f128a63f687eb189128263f68a08860f3d8c7c683071fb9289e3f589a68e833f743a08fda8a4314848a943099c260c247154a2195aa3a7a4ecc25504a618bc009822e93af3a2c73383071cdd275666087e9198527368de8fda93772ed43f48bb6853b23a41298255053a4924317912892b7094c12a801d19f525163ea924924ad241e5d792570fb11b362c880a500d61b32184c3071c190c0e48383091ed20c0c7c949079f123f2c1838f5e8b0301e430c91090fb617448b4430d927e16043114309861a0c247a4430f89c6) (ReplayFast.packedGroup 6 0x4279800f04ba04bc0c383e10b36184c23a86770a6223fc156834b10aa203406b86070981035e18c81eb02020be46a08df11c86106c01980d70e71040660089e4811f001c276807b0eb61b6c3b1817f0152003c08090e7063616443cc81870bd2023a080c07b000e05fc0548001001e09fc07dc25d025e0f8423a905711fe13a4156834b10ae0a2440280fb0b5e390c6198e8680f708d4003c0a9000e01ec080812701d3066400783e7133604e407280e90961049e008807a820301ec007827f001e02a403d8285033243ac022800704ba0dec05c909b01e204ac04e82ad096204046fd86311462120c41e4101869620a442b903d042a3ccc6198e9e81f738a47138651020101ee054800700f6066400783e70002039e0f98a8080f701ec00380a9001e039c09d84b10502049c56080fb01ca03a207dc4b10502049c56089130256097407d82ad069635a442b903d0c59049e1bd8685063220dc11040fb86f602e412e83bd13e211ec36d897e81cf003c14080e681d328c40428483091a2e0424440e780f604ac00380a909e6003c1bd818707ce0f6c1f0889d01ce03943098a3101561114093854f09721b7c5d58e811972174446140e789c213cc12e80e7055a197425a866901d228c441b848d0809039e1bd80b909c209741de884d101603c423d814d01f6363c17d83b880f7001c054800f00f6066432c407b801e0a0403d4085908228c203dc0070152003c1bd818707ce0f6c1f0889d0b3601ec0da861301ce07fc4898535010a28c430c80ab106e184439792552189021629a86130b360dec05c8a310c3202ac3ea87d91bd618442e8848f010a16f20ffc4e11335049e262812683bb02ac3ea41b586f601ec15680b901d6005c028804d029a06d42cb859300b217a42fd85c1146209843ea8b37106d06d6026825d01f603a20a6c6330cce2a1a07dc6850d72172402c8a310bc217ec3eb848d106d03a66cd8e2480f702e407780e9113e184c02880592012170a003c00f000e01ec09f82850ec501ee054800f000e00443b1875b00f609fc007407b808a1cf412e837b0172317c230818707ce0f6c1f0889d21360ab430985870a7e028c569801f0f2a170c37186d705f20d0c42b903d206210740da4011850a003a003c0a9001e0974008852b00f61d8c143858b0a7e013c0c383e707c203ec15682d10e7a001c11f82ef1f223e2c7c78651006e04dc52640fb809e1e340bc84cc80f7003c140807a815f02e4168904080f7003c35986ad00221cf405484f304ba0dec05c818707ce0f842cd861300f604ac07280e30b160ef42b9875f218211ec2538cbb0db60bb4434831900be0aa48938523015e25c420f834910ae40c411d83b71f563c8a057c6130a9e170c3b6842680f7061c309859b0b460f841bd852b0e7a097403d82ad01f61d5c48980af1ac23f542618f3681f70dec35986ad0ebe053425a853901f61304341831b125e45c435d40fb8d6613cc6e180fa829b0dec3af86db1c5e153c07f860b01f6130439d831b0d0503ee27988f103fe181a03dc0b901d2227c02885c3224600e64f884b080231cf4007825d00721d8c1438d6b01f604ac09d84890692004442b88532062413c468807a81f735ac02780ef01d60ab405a86d88073003c140803881eb370c3ea4039801e097401c80f50eae1874156814c81eb00e4095800f015222741f083e70d6e354439e800104ba1d7c07a82ad0cb903d61bd86db01720ef4405913313e211ec3ca82ed00be0d2442b880500fa3f6c0ae80fb1d9100e600780a9113a0f840c3837b01721adc6a886b30e7a097407780eb002e006c02681dd0eae164401c80f506f2106427740f58b36401c89182610faa13042598188807300e407a41dd86f602e4007875f015222741f083db030e0dec35986ad09e608240ee85c306f213d42fe8dd506da35dc256824185ee3f1a104c75f0002401c13081f5098229ec478839c81f30a040cc40c38c22106c06187388153308407c817f001e09fc00780a9172604ac07c817f041213b439e800104ba1b1c3b1875b0b16161436d9057052e11d4641831b125e0ab410d834b10ae40c482388050a12017c019807d03420fb41da8213048219ec39d45099c52142471188e5198223dc62d4475852e11d4414834b007a215c42a8805101a1b842d784f11fc2499475b46e19c4e32bc6f8447588ea0b2c0688fe11d723f4c17c8996852f3a1c7448de9052e3a0a28fc55b20b637a460d8e8a815303e40bf800f04fe03e4363800f01521d8c2be84ed0eb61b6c0bf81f9025e0c6c3cc8af489ff07cc4e140a9801e03e436380a904ba000439e84ed0eb61b8415686db0ec605fc6f48e27195e37c4873831b0f32164428f808f09fe1422370c3bd190628647218e871bd204bc17c89ec8d8f03e411ac00f04470a040bf40ad80be02b207cc73d001e0974562812b172603e415680e504460b443638763199e04fc2448011046a30cc6f846c7801e0a04111cac5001e1b8456280f901ca0ab40078b9302561cf412e8d51044604e409d865c84472b1407c80e5001e0ab43638099027e1d7c14c8af505da088c1ce46c797263544095873d04ba05343ab865d8696215c81e8d990c5b18b4702414d8ebe053432e8e0481f32b1407c86e50ec6162c09d8d6b0d8d1b9645380f9958a003c07c86e18ffa)) (q (ReplayFast.packedGroup 6 0x3ee457875901ed03a6074835307ee03a408a80b50002470c01f88af008a03ec43e88c9027224fc88b850f13423bb4017818d22f104562448329034903ee0328b5709120692074c46d01d200fc07d8965091204e461540fb8cb603a62368327065200fc074920d02720e9207bca9b1ec503a607482e3007e0ca400086fd21d503a61948327077a242c01f80b500ca24fc02280ed0af604842518af481b70f2c258403580d206a41ee81b1236d003e0fa8a1c8003000400780f7006a2b040cc869104ee1cb2059c31101b500d607b80fb000202cc01a827301d103e6151894481d3186410180f301d2123424f831301f201e439487db015643c42e885e5044e46dc00e830a81f703dc059800f000203ec25841018656160207dc17b189e018404240f786f602cc000803501ee0f9c1ed83e1113a02ac07c883706f602ac07c8deb0faa2f2491c86930f3618c412d84d50f120de207cc315091a1f6207bcc7f01e703a46f5921f11d103a618a8a9281af0f8405540b3801e308203dc69323f900d6518800f80f600d40078001016609cc1bd831504f61d8c2c288370cc501ee000807b04e602ce0008035001e22dc258407d863e12c203dc001006a1a44007817f06f60c548ca839d00f61d8c03e818707b6166c12d8b3d0a6a150c35d407d862a1a4412b8a93167a15f4331407b8eae09ec18a8dc715262cf42908662806b00043ad875f0d1601ec13b866b0fee00043ad800f006a1d6c03d866b000209dc345875f001e13b454183d716da1afc2c38b3c80f71d6c007800106f600d60c584b0801f000403d800f0ec602cc57a872501d2162c06b8cf1006a09d444a403580f62bd4392800101ae1e74156800f0ec633c4074858b23aa04ac059825d0d221cf40bf839d027e2afc109825b00b605fc01a8dfb0576193c079834b10ae40f48aa837d1e6a3ce43de807c81e7389c716819b00fb1e9c66a40358696215c81e88050c5a23f40d0807d006e00d479740e980f62bd4392800f0ec6000434880e919e223142508abf02d2096a074c07b0166003c3b1800106f613b413a89250151035e00080b304e60dea059c00f0ec6000403d869115f62bd4392825704aa2a4c25087a106f613b446291d50b1625cc0598227015605ec3eb40b38d221c9412b801d0e461c6c294801f15f609542508213038a1e8400980ff040608c4326881307a60d8c77387750c29003e007827b0001003e000807b15f6080c57a87251b8e250c549807509420dec3358c430b3e003c376407b80021d6c3af868b00f613b40bf82770cd6023c3fb800109da05fc13b89e9016604bc3e540b384ee14340248dd280f700043ad827b15ea01ec05c875b000202cc9288942816702cc3ad875f00022bd42c6846d00f6023c333858b1ad604ec2c28d0701920c4465087db0fb217442fd851908ca066c0b380d70f7a248c0ea8eb881af09ac79c40b380021d6c13d807b00021d6c3af8d0713d202a60c481f8811f27a4394868b0406204c30391cb0622250a03dc0010eb61d7c345837b04ee19ac3fb875b00020dec13b804f0cd601ec04784b701fe412c312408f8d16080c409829b23962cf45b6407b8eb600041bd8277009e1c340a582030d1619ac4ce875f00f603cc48c407b8eb600043af8d0703121f2a02ec8851c61010e549822080671a44933905e8023012403486570f460292007c56111f9001e00985de8003003c008817f04fe001c00780a90022088c7b28f671cce0b2c0bf84ed0e9e000412e8e0d0266061c1a5885710aa411c402880d24823d840198ea500862af42dc8a2880871d8c3ad90e701ae0c6c36d8799098100ce01981330596498c02e84e9011d0046007807b04fe001c07b8011157a3d9c7b2865100f602a43a7800f04ba0dec78480e91a3202e484d812b013a278c15d80428023004403dc0f70152001c7b3874f001e097403d828707ce0f8407c80fb05a202cc09d8f6281f71dbc55e40f98e9e266a07bc0a9000e003c07b804500221d8c09f827f01f102ce7a482b51d4a122440080b281f309741bd8f091a3202e40c380eb0b4614ac29f84c31ec103de05480071ece1d3c007825d1c1a01ec1438f650ec6061c2d180f70276162c7528d6b111503de328804f015e3d2415a86c9022a3a9405a846b01d63d84295803711262632054c00f015203dc13f817e81ef3084054800f01ee1d8c09f827f0d85010e0218f6081ef001c00780a9050634641de82930eae3d8a054c0071ece1d3c007825d1c1a01ec1438f650152399c610813305961d8c1a58857208e49047b081f901af162c5c9905681533084007807b050e013c0038f671eca1944706874f04ba1d8c0548f49056a1b2408a8ea5016a04ec23580eb1ec214ac67740a9817235ac16881fb015d023e295852d20ae3d8203dc0071c1a3d9c3a7800f04ba0a0409b80f6800f001c0bf800f04fe023c00380a90002003c03d819907ce039c1f083e7033204ac0bf84ed000209743b1875b1726162c2c286db20ae03ec14b80bf0636320c497821f055a425439d834b025219ec805885709aa0a2460f81550c51023e003817f001e03e404780a90cb2003a047c07b000e05fc27680a9001e1d8c3ad86db011e15f406b846106361e64260821d0959035e003817f001e09fc03d8763011e15f407f852b0eb6001c0bf84ed0152) (q (ReplayFast.packedGroup 6 0x1d447f140ad80da000c05681a50002097446e86c10c720d5c8ee87f28393123451341c580da28c20d2c28106a5049e184813301d328bc16b40cd897e3a2a056c003050201b400080030ce208048da8a3121e23084237848d060a289a036c001000619c410080cd01d205a40368bd7015a049c3b0851b027e04f42c58489229a09fc609919d1376170430284d1183e099c2b34127800602b4024820101d20004338806d17ae03343ac82830e6e217461886f507c621bc3ea87b1245a47c405340ad8006080407480010ce201b45eb80cd0f8e1cf409387610b16069412e83e1210e087c05641a580da049c00180cd01d20804000867117ae181c24783c1014302841388e0c824f000400187590502000c000806d18620522036c001000603a4036812704fe0692069c0b10566034a0d2c761009219c4100822f0dfa1bd40d2887903fe42c407f41a58e52181c43780a30faa13ec3664127809201e430c867104021d64141873711921bd443787d50a02204a036c127019a03a40b487c70e7a01b40e28209034a04cc70982b30499069639e80e9019a05a40008003024e01b40e2819b0ec2173c0d28303077a123c1e381fe838b02840ea8f691e920bd42e7419b891204bc2e7406d824e033407481690002000c33882010eb223240058607043a173c2478489024a149c036860b0bb103a639e800301d204ac0cd81c90ec204ec09e822104ba06660cc81a50696093442b9031038a3da47c98fe305de2342110c0010ce208e48ce894715ca028451441c9819a03a40cd8001000619c43ac8ceb17be0a0c024873710ba019437e83e3128e134c053919d1826143c2e084d104360724778421b9c9a3a0c2d28e8c838b0ff449341a5834a0d2442b903112420acc4a840e98006071413f81c5024e033426080e9095a275c0998308838b049c06680030336071411c84c103aa012488b83e311e507560508ae5026638320e2c0010006066c09380cd0eb21304005804910ba0f8c88b4127819a00045158002819b1cf400080030ce2080457a87c7019a097409381c517ae075410e8761027a162c056821b043f1bd443781dc815b08241de8707034a0acc36280ac843b09743e3873d0ce2080414180f50d8a1bd41de81a504120acc056cf491f2602b470942099d16399c73786cb1bd10756001820115ea000433881c517ae049c066804f05be04ec05a876101ea1bcc07841c5824e033457a8001000619c410081c51ab207e40ea876103fe0ef40d28965181a23120ffc67104021bf437a886f01461f542b4881309be16420eac2830eb2002a0e2c6710402013c16f80b51ab203b4379854501ea1d82066c003024e03340ea8965038a04f418341c5800607544b2846d019a0c240e2827083ab00040018af50ce235641008127019a075437a886f0faa02ac112881300f2186408590b703fe04f43b086ab014e06340d8908e83ff127c06680011ab219c410081c50146467448183f0838b071400041d580060004066846d186219c41de822f0092112c0e2876115ca162c06889d4838b30c45ef40cd800211b461881f9038a1bf422589d5019a1d0c3ac8e84838b0cec1de41a593ae0acc0ea41998a3e399a0b3c1371bd101b62b884a909c640ea001c00307ee000403680e502cd01b60e2806d03320fdc00181a5113a0f841f384b1091e05a490f8deb000207fc09d8139016a0a1c1ae8c351a2241d488c86d306de0de425484d5025107ee2448a26838b01b40cc83f7000606941f084b1091e37ac03c861900022f5c0fd82090b161bcc29d80df0a9a1d8407a80ab0c2200ac0e24209800201b41fb800303f606645eb81a5113a0f841f3921f03fe06d409d86f50ec203d48e4921514fd07fe244806d033206940b48bff07ce378459a41fb86ba199409f876083ab3d2417d8f92834b0fdc001819b0276069418384ac836b0fdc3838641224606a6405884d150d06960cc80030336043c03683e70a15066e244832909590666610800307ee01b40008af5024e04ec09c835d03171d84000815517ae1bd407a817b93461fa44d3412789120ca44b240038006049c1fb800102f605a40c5853b0a8a289c2448303016a123c6ab418b824e05ec0b4800307ee289c2448303016a123c377417f9412281a0bdc003184101ae8758286800700041fb817b024e000c000806d07ee05fc0c583e721d61d84022872901de1bd437d806b09f6028c013909a814721bc22b406b8b22028c567806b2252324a0c5c17f050a01b20bfc127000605a4000806d07ee0a1c1ae8759119205fc05a80ef0dea2ac407a417f89121a0c2e74169891a0c9a001c001000605a437e89651af607e20b4c00307ee01b40008965091243ac0b4828680070fdc000800302f71bf40b3c54502ab0adc1de400380da0fdc19490eb000207e41438759026e000a07ac86f01e9049e518806d15ea049c1fb84ad0982122409b830706120f9c64a412780da2bd4074c32709160f9c358406d80da049c0748155137608e415e830282ab0ca408783c080db049c1a983f7024e03a40aa800102ce0ef437a86fb137608e43e08489060601e405a848f023e01b41e3911f00e244a42f3851b02d31d64183416793760cc40af415581d2049c19382ed180212344ae852503de2622093c127115e00fc8c980f6829b2a8c55341278002) (ReplayFast.packedGroup 6 0x4b4367825d017a14ac29e85450a8214cc0c385a30b3603ec14383f708c2289c07480c30b2a0ab440e871309863a7a061c6190fa2030a07dc27f02ce03a206bce0f03f502f604c80010006002c07b812d0d9e165c84f83e107ce061c2f480bd050e025c28186ff20ea289c86a91f9091217042fd84cf0e72120c29140bd84fe03ea04cc001000603dc0968099014a0264001800101ee04b47078a27091204f405083528133002c00180010d9e03dc04c857f0e6a1a3453d85330a82151430c81870b3612c43e88c770c220fdc247827f028202f48f081288133000400180f70d9e02641ab873481330004001800b01ee04b4395809901ae00040b48002813305a41438099012604fc1f0889d09620fdc2418739004a13bc0bc907502ff43541bc41698d9e19c437f412d8d9e1a1441587350ad6406c61a40fb8e0644e48438489025e05fa07bcc7f0015034e0fb8b4a814720ac2b785e914e101ae069803f8ea23f62005ca31007e000400580030eaa028c03580f701f6049e13f814881f703dc09580010006002c01f80a300d6097437e82ad0eaa1d4c39e8287013a33941a58857207a03ec08f8c4d1e61047e79982151fa103ee72c82151d0503de0008003001600fc051806b0eaa1304056827f01460004001875515ea002c01f806b098202b403282e3063624bc05f84ad023e12041208f6280d71bf43a982df00d5028e01f825d0002002c37e82ad00061d543a9873d0146032c2608143013a339413f80d3869620a442b903d042a3c2479982631d3d032e0968e84814700fc000800b15ea0b6424484ad07ce0c94245850a810b22bc0508049046100fe01f80010016000c3a98239115e02841698049246e251c1d38c1f04ce28a43a1403f8002000c3a98c3102d1002e57a8001001600fc3388049147640d201fc3bd0002000c3aa80a31216320c0a28af5010a00040018753030e0f9c1de80a31216320c00587550e7a1b3c01f861301961b7c1538551098a049a065c003077a1b74485403f89820ef4383866d007e032c4a340a3800600041de8af50eaa12c458282b6810b0004001875302d1002e1de8af50002000c3aa86cf010a19c4515800b0e0e13048358c831f1a0acc7424085800600043a9828701a500fe4578199226100e61578f8a8007000400186d50072028c6f580f705a600fc0428bed091a1f6c3ec85d10f3e17ec06b83e107ce061c29791f90411035e1a988dd115d021601f8003000200e405182050e5211e406b81a50822021419640d78cca072487840a5915e0d4a01fc00300021b5401c80a31bd603dc16986fb007e08245f680ff119241143ac85d1115e02940c383e107ce14ba052c96b0fd2259a01fc00100061b5401c80a31bd603dc37d82050e5221bc3ea80d70002000c36a8039014637ac10280f70df61ca4878848d0556005400e886f0faa1ec41698bad007e22bc23c89ba807f1ca43ac922d028a029401f812f02bd03de40c848d0549028e61080030002028c169867100721b54102821d03fe1c1c3948015017208bc07a87610b1607540fc40a3984200e40018001014602fc10e86fb03fd028e07d825d0002000c01c86d5040a1ca407a8761050e03dc2c5813f0132071437d886f01461f542f1860f03bd07161de81c50e0d03de0008003040a1b5401c872901ea0a1c3b0821f0df61bf443787d501ee204a10fc2050daa1ca407a825d077a07fc05c81c501ea0a1c3b0870710de161c3ea812707ca02aa07ac66501e908766ac82098daa081443790f12492462207dc00101f611b20ffc62120a245620eac27f025d00e601c8a30838b44c40d2866d11da0754161868083330754476406d9b0223f201cc001000601b401c81990ec2162c36a82d30ce21c1a0ccc06d0ec2000400186d500720b4c33881990e0e1514260827f02cf04d40b3419980da000c000803905a619c4117804901a7028411c403980da000400186d501a61bf43b0858b0b0e06641438af507ce00e4093c01d20c9034e036876103320a1c0698099027a11e457a85b5024d034e00081c500060b64156873d09822bd400184b1026a034c2ad8317095907160e2819883ab399c1cb8e42838b000c00086d50e0e19b43198af507c20f9c44e83db096227c400a802506e205e41bc419980da05a6457823881ef1a5c27d830e80db000c000806d01ee383c000838905a61b543ac8169015a2bd4260906b017e27c48ac82811e8e410c1c9842711c105a68438c3107c22bd207bc001000601b436a866505a61c1a036ca3100da0a1407b412d825a3ad207bc0010eb203dc11c4127865a11e425640d39d16399c06989091c85034e733825f1cb1033605c888880db28c457a800100061d6403682d9015a052426040ad8de23892036c003000201b46a4814880db000400184c109621b5458289f1017e04ba001c003015a09fc0008003015a034c30f80cd009201b447983e3034a045654081f309b90336056806d000600041418c3111ba1b048c98507038a1114591846e815b000c00080ad01420694066812b01a628ac0cc40d380da3082066c0ad038a1f1c0d280a100da000c00080cd02d2034c1f090870412049c51340d3815a02840368352819b02b40e287c7034a02840368003000204540ea8a1b0412033409983091c26034c71341d5809e0b7c80241a58e92))))) (q (q (q (ReplayFast.packedGroup 6 0x473407d81070c0e0c441fb822f0026012412c906b023f18e438341078c5e19c412c83f7003a07fa07dc07d01b647340008003040601ac39480a100161bec37a860710de0c443ea83f70c16183c40980c704a246740558393044a00bc0ac83f081b7028457a40c5837e23f2050c0030016028406d8a56815b1a2c3ac8bfa814302841de807d00d6002c0018001015a1d842c580f70ce243dc117870707ae004c31c8258815b1a2c3328759015a050c195873707f61e040e5892b079a261c35f40a180fa01ac0058003000203143b0858d014203de0fe83f681430b4c05083e31bbe0502062c6f50df61ca4101868b0eb219340a1859f07f61e041e686bf0a1e13f46db85e6815b1d645a3814281470f2c14e407d984201ac005800300fa28c490f8a5680fb01ac394800b0006080c000807d091a487c202862f0ce219941a9825900d20202050c3f7103e23ca03ec00303fa01ac005800107ee0cac338848b02820124117923707c6142a035c00b00060004348806b0eaa050c03491bf04b21c9418a83f70ce2012411883d715e901ae001800b0086000436783f70ce201ac050807d0d221cd48df92228143010c0b483f680fb02840c840438d220c54021406b8006002c00086cf09621a444bb831f1251002e001800100fa1cf4035827b0ec2162c2c680a3015a002c65580c51a162eb48288af4818b0ef413c827304f609740958061226a00e406287a715ea25945c480e70cda1c1c16d912281cf236479c40c5818a233442c8348815b028c03e806b000609ec3b0858b04e600041ed83e107ce227400584b1160a02b40da40a380fa01ac001827b0ec216342c582730e7a09740958001055a002c16c8cab00c2028c1a240cd8eb2051a065ce13055e381201cc0391e5d031632a86a70d4613c433e8e2a8147215c429903d209e028c10a8fd51d662b547c540a39e6e288478b406b80fa000c000875500d500de81e90470c5a047c1378f2f006e2632044ceb705e63e3a03ec003000228c403e827b04f20694051841101120182051cc7f184101f66108003000209e413986910d9e080c1f083e7113a0f6c03e873504b6007c011835b20ea44641b884d506f101f603e800281431a44101872f030902266858140810b09cc001406b84f2051a032c2731215002e00182790281000e000800300160214392872300ca01ac05080890df61be460140898016000c04287230e4a01ac05080a300021d543a9806501f604940108089115e342c69a871f0d9e204c4378b75025902b6319866d0df206a2052c9810fd225f2050c00b000602143928065000201ac68584890b9e07d430240898016000c042800100d6049c618406b80ca002c00180850e461c9404480a107ee2e3c0008003010a02841fb806500161d5439286cf019601ac1528a5303f101ae0018001010a1d4c05088af07ee1d5406580cd040a01940058d350e3e1c8c39286190d9e0ab437d86fd014a204c4378607018a07e41fb82051a6a181c06588af0e4a29ec1f0818700d61ce42d9802509de4862050c065010a002c00080030eaa34d43918725040219c430380ad024a123c050865a815b002c0018085000219c43aa80890092019439280cb014208bc16984890b9d028613f8089810a000400187550ea602b40508089050e0336032815e8113000400180850eaa002c39282011a6a19c40328723011202b43038125091e07e2044c003010a00043aa80ad00ca07e40018001010a080400586cf0eaa34d4338886f00ca1c9453d819b05a6444a032c00b0006021439280010ea6022406680651862342c09c88af091226ea032c0cd0016000c04287230e4a039c03280f7020e0fda07bc0cd01120214005800100061d5469a82010ce201241188e1505190336044800b0006021439280010eaa1d4c05080f71a160334096c887176103360058003010a0004044875301420d1a044c00b0006021439280010eaa1d4c0448d0b01f604e40668001000602140058089024f09fc07dc7551a6a1d4c143835d21ca1eec84340898016000c04287230e4a00043a980e701f60a1c1fb8089020f24bc05f88a3025103ee13f80f7810a00044ac8002819b1cf40aa812b055a0332073c0850002000c06bc7550289033675a8fd918663d8a042c0851841030e065850d025d02f62c48148814b35fc69f8d2d1b721d4465740a38272188a04ec2d90199026654781f3161102160018001013a02146b880a4810b027404c8001000619c46b8803f06a6137404283e301cd027604e809901ee002c0018001144e035c07480bd01f6061c083854b0146030c14340a38d9e1a140518734820f21ec1fb40fb80021b3c338870105be09fc05640d781ae03ec68584b1109e051207dc48907ee04e40728db1050d035e36786710e020394093409d8002000c367809d1ae21bfc1a98671115d027604e809901ee002c00080030d9e1bfc51380e90ce20d7405e80c307ee02fc85f91a6818742fc70540bd8912342c065409d8006000404e8d710186029204ec12b013203dc005800100061b3c12e80bd01ae0a1c049809d202e0d5c3828735055a01ac09c810707ee12c4241873881af00043678703210e049a05ec00100061b3c61a409981ee002c0008003013202f4258812d091e235406b80a4818705a400040bd81320004001800b01ee) (ReplayFast.packedGroup 6 0x2b40f580b30fd229dc1f0832f14d102ce0b785ca815b07cc3f487eb153d02a61f0849c81471c94246847101431c94478848d030610142fd80c2813b07cc047c1f513921fa44e3408983ea03a2042c0ab041e0fb203dd113120d01e624c90d680d7231c450901c80cb42dc5ad405d826e04c409a8de2808b393c1bf8e7a807f0dfc7dd40399906429201bc195101d004620b88aa80170594652400382922312000c003001601bc000803715f600fc0228dc7007200446108761027a0c3402e83f680232fbc0378dc70a222bec024912f02962bd461080790ec204f400840458006002c01b8039063a308457a91cd00f6060a01fc003001600dc57d80650a22011401f8af480cb00fc001800b006e2bec0478001006e01946188003001600fc0378b6d010211b2032c003001600fc01b8afb011e0004005800306260fdc338831d007e00dc10191fd0c7a101457a403f8006002c01b803982c212c201bc00304f200e4001800b00de00040428037007e019402e83f722fe229457a872318fa2ea412d87610d26468c57a81f901560f940694065807e00dc04280390006002c037800100ca02d413d83db07c22274718825b0ec218ec2a2900b01d6005c0268a8680cb00fc04280390006002c00083f717da4254108403f806e021401c800b0006000401f805d07ee02d409d8af500ca1d84332818a80cb01bc0328e3080bb28d437d8af500ba087201fc06b07ee04ec01f406b80de28d45f680bf0be204a42c2803f84f60f6c7188760806f30840358003001601bc01c8037114a00041ed825b0d2a38c49128356806f3084005806b027604ac01c80011a16021412e800300de09ec1ed8187007e096c2d1869516f20adc01b8857069501ae04280390016000c00083f717da3084518805d1bd501965328723025100e600182790006002c18e83210626080c0008065184209ec1398af51ab21f6c20285d10bc219bc33686fb0a2e0ef489a803901ce1e9c65e406795ea356430340658006002c030c31d096101161e5858080170194022800b0006019c8df91bb0d221a54035896515ea018403c92510f5e1584454406b800601940228067237e1a448dd800b243e12b411c83350981019e001827900cb01ac032804500020274033812f0d06342c618875900c20332033c00100160114035806700ca000c0fc80890b9d019e2568067098102760358065008a000c5138a3118420226079806080fb18bc08f406b80ca0114005800304060004348891104ae008c6b8807d00d61d54341815f03f202043388a0080d703a4050835280cb0114005800100ca342c03580610312173a035c04500020194685800b00061b3c348806b0ea61d5434181f90b9e1c3c04483db04b601d45bc85151a8a13c40518a2280d703a461086830a8a01ac37f8c350cde375c2f4818680fb1b3c39984c10eaa1a0a032c0450016000c1018001025e019439481f9098203a42e7921f1bd61864030807d07a21b5407c82ab0ec21bec37e801d004a181c43791b904b6123c1f381870b221a540cf890080cb04bc00581f9025e0114005800300021304074809d00ca0ef2051c7e91449027639180ff04061bec3038a0109060272032c79d00c90276059827307ed01f6345827704b60fdc00e91a480cf04bc6858060808b01f41768003000202a40228067186211b404080a3041a308414c81db0ec1019e0018203001601140fc80a905da04bc0348d5918422bd414c8619239a01e412c862f0d26181c3ea83110c16183c1fb80c70cae01240178dd3031a17b48db4045815201f400580030002032c06d806901ee30c40228b331ba6019c05685ed0ec2151404e832b091a121411c80a3041a46da07bc00301b602a4005800101f603da080c3cd19c503ee32b804907c644ba06dc0cb015201f4001800101b630c404082390e4a41442468bad0201036e06580a900fa002c0018203000204bc260815f0e4a123404087290ce2181a065cc7f146102b61ee84668153000c0568279001602a2056c00304f2000c0058203015a032c0c484c081971c94478848d0e521f6c87885fb030e030e2e8833e815b002c00080e914621a0c097848d0a8a31c42c940a39b7609b46b24039819644d42788038814304bc618808080fb002c001800101421d4c3ac807d03f21a0c1fd808f893e2bd203ec00101421d4c394875900fa1994001868b00161afc04784c101861a0c13e8b470655023e047848d0201028603e8001081a000a03ec27b000501ae2a2859680170004005806b186201f405080ad1a1601840518761027e033604089ba8147002c056800300fa00043ac868b014502b6050807d0002002c0358c31015a1d8409f808109f208e2056c0a100fa206c000806b000602b4066827d042d02b63ac83fb028d028603e80010016000c34887550142028e8df8146814301f400182ed063e12c414c407d800201ac0508d0b00fa0184513407d81420004005806b1862000c34891bf00fa02041a940a1800201ac51880a1184237ac24684aa8143000c18f84b1184101f634888dc80d701f4035800b0006000407d80ad0ec2162c06d80a101460fdc5df895a814719c44ec87070da2472a050c0fb00d6002c00180db0b02028405183f68143000403580fb01420b4c030896481f701f403587290016000c101800101b6)) (q (ReplayFast.packedGroup 6 0x11b43c7811b0726176c52140c780422bd2044c02107ea02240e540bf87ea061490b8000811300840058001242e10ec3a0802118422bd46ac800b000200e405f816f0aea02240e6846480ef27ec0b6809b0b1a350c0c7913d0bd6189c654897b0d4201dc69083cb0235022604d89fb0bda063c31383e502e205ac1ec811b00ef00bc06c8076804300e441982090042022408487e9025a031a084c209011200e40108833196a26641f18c55088200040c58109142904b641990bf031612ec084411182221fa43f68cb282232a1465a40218072063c104848f03ca31b40dd860f0bfa079c5ba90910fb238c404488f107c61c8c07f83e70222008437b815f0c0d04460448039106608240c7848f03ca0f8c26c84330002062c636860f11e204441a78109161e0292084c18f091e07940848c6d0c1e1f6439180ff11e242440de81bb106643bc1c286071b56284a088c039106608240c7848f03ca02241f184d9086600040c58c6d025a0154084860f0fb21c8c07f88f10e1606f40dd87c703ce04443f4899303be08a4877411181fe263c64d8c91191a323c65487ad038e1342044c0390412079c044818f091e0794636860f0fb238c45ba879f212206f40dd896d02220f9c2bc90fb06a62e34318864511720e148ce88d282bf3fe40fa81d703f6057c28c88d2841307d426081e7007220cc4b683e3095a04140fe81ff069e118c21983e7000208e4257823717f21e4a0ffca8b196a1f8465b41fd86c21fa41b087e1193900de24580368237186c288811b22d107ee637896f00a6440a0f3c3dd007307cc01c419b8aaa218463c408f8ba21e6c5d340858352066a01cc08f03ce00e404281c483cf00e40e2810303b707cc0ed4103891e06540558d3711e230a448a8b7517fe42441f78d830f36040c89f90cf21be373c130896083b72a043f587ed1549072e0bb800114fa11042198ca6838b07cc07041058b8a42b2070c821020900e60f98038817f34dc00586fd01ca154c2c5876310ee452c17480bf0c7e25a426386070936214201cc039151e1fa454840bf8016452201cc3e1038a072c070803903e6228c5544039839600e405f80e103aa07cc0ed41df932626543038c9e83b72aa44988933091e181a0eac00b0c62089c37d8d46839707cc07087e3154902fe05f81c5801628b205fc3bd01c207cc05f419b886e0002070c1f301c2228c3f48a9c829b002c21d800081c3002c85f800b00021fa43f0843b196d00e60e28b4503ea0534247800b0396038456c803881c307140a681cb037e066c00584eb0f6a123c2118b4303aa07cc00589c5125a0f8487780e114cd07560a681cb0016123c01c41cb838a002c00087e9087632c20e4c00108860ef20e2c7eb0fda07cc55240e181c208941ca8386807316a401c8c64829b07cc0a6403587ce00d20dac3150f3906a60058c68834b002c61e419f8016160a019c3150065066e0058d748333002c1d9418b801611720c4c00b08bd0616005845482ef002c22c41698a9632aa0b3c48b1011055e012815682cb097442441618b4218220acc2690ca50556005882c829721c4439412f84d2079a056c87f07fd027630b922923fe16145a681130baa17e430581450aee484a005c00b025e02b466c800b025e02b41f1809c82870334007412f80162bd41f187e3015a2a940f98b2c825b1bf4072858b159503ee2c285f681b715244b840ad815a1f84005844d0fd2335a056c7e1001602b43f48cb6815b02b40058af4815b02b415683f501b6116a07cc0f903d607bc4ef40f9957207d44f740e783d627aa06dc3e30016036c0f9894681b71fa4005810481930ab422d409d966202660f98aa880d701ac69e8ab280d707ac78a400b81320f8c005400f956e07bc4ee400b81320f6406d8b0901b6468406d8099001606dc66a87ad07ea039c5018c21013a04b400783910746246c0c783e517960e844d289a30aea189c07d80f9198e22e465e8ccb163e234c2cc8cc114ae12f4064806a825b036c643800b01320f945e58cd50f5a3084073809d187608dc1fa8a031286003c61d818f134a268c2ba862701f603e46638cbd1b1a332c58f82ab198223e425e81c705ea3d2a093d21b12a5002e06d80e7001502765f5800e8133027406d8098824b26f40fb81f31395046609281ed0231047e08f82b91495049652081eb14a9047e0f98cfc823307cc5574107925e0b9a06dc0e70fd20ef422880db161626a44d381eb03e607d45bf8a91143e03e466680fb197e30842ba8b1f1992275427b920081f70e8c4fd40f98bd605d4561838481a7034c27f89d281ef046461040f38b162ff2073c0e701b60ab422d8b0b01e60d7c50240f381ce036c17f40eb83d62dfa073c0e701b6112a073c2ad01b6116c07387e903d60d7c5be40e781b60ab45ee845a81b70f8c04e40cd83d61672063c1f5142d030e0f58402815323c405185fb1aa5027622983bd013a030c0638ab7149602a4066816f07c22b7c1978ac8819b2adc05489dd12f20cc456f40a99652291c054833315bd031e061809d018e1fa455a897915ba0f841978ac6819705dc2f484ca818f02743f487eb164d02a622980a8818702740f680b39e06292204ec09d015b114c1de409d813a07cc05680b303d629840b783e1017f29e41978a6a816707cc0568aa50fda2a82056c1f3013a) (q (ReplayFast.packedGroup 6 0xacc69241d7a14a27e40ec886a83ab34ac1618d5e83a30b2c73641cd801e326400a800b22460aa2097cf9b1f323d4470b8f9f1cee04d427882f7025d066e53182c31cfd05d6005819a80d7002c035825d146205d400c88330b5901ae518835300320f9c451806a839716dc30a41c7858636220dcc2c3037106f60dc82c518c106e61628e96830b05040734181801e1c12093c03903d62e1a052c2cb1cc900ae6c98e72801b00340158039128100ae0068126804f0b9445a400d801a061200cc00f0315003600783bd0c9208141008637040e06e40e3800d14ba07341c0878910fd003605281810c920064013863707ce061c3c4802b001a48543fa40a58302003c05281bd08fe062a0dec0a5037206f42388203040a0c9400783bd0402081c10581cd0f6e234c6d881cb2215073610282010406081c60e8a5d076e3c141598e5283970814100820303a20edc8888f10814b003c1de81bd065e02920dec937007206f20e3c4af030106f60f5894e83770cbc25641b9817e264c3f4898e8057003c1de8205040200ac00c82072216365c1c181790e8d06061028201001e0ef448588b10c6e1914383854b030a192486a8a7f242a02a40c04185927600e42ae410d89ca04346c540ff80724912076d0f70456013c276402d84a6295c4ec806f12e622c42a2814680530f9c129402395d600e4214401b8036252401c8d1e8037006c32186470c9618f431a8d2f1366006c323864b0c6a35644568c431bd602144a6401b8fd2190c323864b0c7a18d400d8d2f1361006e4d2800f01fe006c25c86430c8e00b432584b7005218d401187e1136e48748258c4301da1c1c6f58c85030906de3a3910b0706365a0c2c00f077a006c31a84ed20d239520bdc2d9121d05c602a8140820301d4080416f840a41b20b5c2d520b903e607c80c282cb078c073415f8562392c2d28e72817f057c05f816482bf0f5c00783bd02be2cbc4a38b2f088e1fa43f0871882bf02140c580f70001044e3bc877f15d103f686d8b81116103de21f843915c103ce47f87b28167184c8fc40a98c26345a02ac1131779008657981ef1785003e07b800f004209741f083e702d6021405980550206251a02ac9390fd233f2010c0f7010a251c010800b217e00841f18de11a0500864a38175128e03dc1ee817b001e008402a896d031e31b424781e50bfa18340dd8bf902be2a24477834f10ea181202ac3dd11de008402a817b01e62cb45748ab50f5a10d40dc851d15ba02a415f40f38bd6166c30c800f07ba262c3f480a915d62adc30288f522d222f407e8b210b0a1c8c1808f7480ab0f7447780f709a202ac0bd800f00aa03cc5968ae9156a1eb421a81b90a3a0afc478860481e7262c3f480f315d64794589877d0b4e23043d4402181ee05ba007c00f030a291c0fb8170801f008400783e701cd003e010800f0d39061600780f7010a02ce059817b87ce232a07cc7e301f105d659283ee82e31fa44ed400f81ee02144a380f7001e05c40058c7e82e305c4042894682e3021405588f1057d003e07b800f010a05961eb8b25128d003e0b580f7010a003c00584af128e02ac86987d90e3e1814477816f02ca05bc887834f0fd22baa007c0f7000212c4042894702de123c0b883e302ea1fa4007417586b229220b8c1430fd210d4574416f95fe1fa4580416b81ee021415f415f89b22b820a6cafb1ba104963ac88d2823721bc61141098c660dc2083c771228d03de2f884c9128e07ac09640c38186276c0f78ab481cf346c09240cd819a458c55540cd91024582063c477023d02862af8bc118ea1a7c633408580ee166c01c80850142039c06381eb170a04245b0843301ee17ac0838b6b02be18640548b5508c603343438b830002046c43687ff07ce2d545b58b3f22d208dc26d8b8b0b0a12bc7b6411b88c60d3c1dd83e7167d04261f180f6818f028401c80c6820f028405fc1eb07ba02fa07bc0390142047a073c0a10072151a050c7e9020e039c3d6843b036e07ac03b803912aa255c49c8b5f025a1fac1ee8b9116d2028407b8b52820f0534073c1eb007205aa042c1f500720214066808500721fa4073408582360214084803901e6158a063c1eb018d03ce07286fd0b16154c0798a3d23ea25bc0834085831603bc042410983d6042207bc51d202903be0778000810b062c1de81c9010a315a03bc1eb09a205bc0b18077007204b45ed84830b5622fc43380f707ce12c4217844f071e0ef410586ae81ef00e403b812d042603dc6c1416f81ee00e40f590f281ef01dc0058a5301ed01de03b81eb00722dcc0b5c7e916e101de0f5811b00ee134401c8af302be02ac478891502d61fa45b0838d16d505ae01c8b5f16d22e5c5a982cd02c6118c55d86bd0b55057e01c812d86461fa423e411b83d60f8c084c0390b8e00e40f985ca81ef0f8c0e24077807201dc0f58b6f0fda2dc2077c43d077901de03b80ef01562454268803901ee2d040f58b5d071a2e4207bc1eb0fd600e406340ef87c6076a063ca11172d01ae03587ed127102fe01c85c680ef07ac03b8039172a1f8c5c8407783d61fb43f28b99007300e403b835f018d01de03b8021194a1fa46534089855a03ba03bc02102f600841fa81cb018e022401080bf07ea00e43a08d5901ee30840ba85eb0b36063c30d807707b20f945f881b303aa) (ReplayFast.packedGroup 6 0x8c093c00b024b02fc1f7411b801e0ef40e389be822f39544058746822739844058ed08037006c0b74037803600da085c01b0235028e00d80a280cb006c03240f5803603d2082c01b0a3503be00d849681db006c08b40e38036486206fc01b146d035e00d82ea81ab006c30340bd8036306205dc01b1c6902d600d8826811b006c04640a98036211a050c01b1b55026e00d81968133006c8a0408380362832040c01b10dd018600d901e806b006c326402f803600ba019c7e30fd22cc40118098805b00b40938b1a805b00cc3ef802c8067008c522803903d62962016c1f31631008e1f38022804b12bc21640238046009403b88ca8047006c016802507c600340118ca90781008e1f1800f095e008a016c0251195008e07781c900450096012806b004a097400780350d82026c01680a9017a135a016c00f005a0f8c12e8035107e0ef486d8025089200cc2584035805a0f8c12e800f006a042c4d74035803600b41f1800d004a097400783bd01aa02e403084a70102026c45c85a1006a020c050820b016a099c784408381ae020a040c0d500c2003c1de80810176035e16082c91e8102ee00780d5005a234c1ee825d17aa051c05d808101720f8c012800f077a02d42f685891176145a05ac25d014210f405a40d5805a0f8c012825d001e0ef489880d511a62f540a040d584ba026c0d580a1041602d421e8904816b097434d8b270d3e2c42030c01b005a0f8c00683dd004a003c5d680b900c2021c04888b901aa168409c8421016a46bc0ab40b587ba009412e800f0e960cda030c25d001e234c5ea81470a8a0a3c4f0402d87c6009412e800f01da009c382825d07c6003c07683bd1216009c61b80b501ae0f742a2802d00c2051a06bc01b07c600341ee802504ba003c0438035066e16843fc828e81830ac470040b5801e0ef412e83e301da00944858027015244d4133814a8153237426b86c109be152c2a28d388067003c441402da37600b2014c1b9222900961ee83e30036097400783bd001a0304419803300521864241905514f61ed45d7872309621e6c05480e3016a037c04381ab01aa17cc6be80252322035c01280230bae003c1de813f02ae03c43b190d104c213446cb80770225037e00d80c1106600a482a8a7b09062ebc39180e3001e097425880a90f361744006860714de00cc06f83bc81c7179400b8091147244f45e88ff8816b006c007825d018220cc014905509062ebc39184b1015229ec3cd85d1001a181c5378033077a02d406fc8d31ff219943ab91471caa205c34780f11186205205ac01b001e0ef4241825d106641545d78723096202a41978a7b0f36175c3da8619001a021c06a85f31afa00948c880b501af035c72a40b58356026c006825d001e0ef4426815701be43443a3924709a2365c0b18bc715b902a61158a3902a900a60148055801e076c0824029825200cc060825d001e0ef409284af00aa27fc426802901c6297c1b8814d221602a405a80050e8e491c6cb8383020902a60608125095e003c1de803304ba015401480a8829b01f492640e3801e27fc12e83bd11a624fc054c325037500a6007897308ce09645b6802900fa04ec3ae40558b1602a40a3812501c6003400783bd128e06ec02a8ba300ed02a609280c1025200cc006825d010e026c49f802901be02a4257814c81531a1435f89690cce02a40b040df8036037c45c85a101c6021c06a858b001e46bc09c87630826055a0a6c25d0136162c3b0814d249a1d7a0a6c01b0b1609740608033010e049404d893f00521d84192800d01be22e40c685a10c5e2b9c34481b10bce369425640298052119c23f832a824b04a4019825d14b604942c591e7028a053457d83fb0ec1053600783bd1caa1be4006814d0c7612bc48681ba829b003c1de8e5504ba493452141258252003c1de80331caa296c0d2807d024a33940d581b10b820582092c25d028205248fe8124825300cc12e800f077a23fc11580ed21ee0ebc116883f182e05541a8874d002e18bc31984af23fa0dc442d810514a20b2c097410b9a3a2bb2019c033018212c423f8483001e06ec1de40338182105c20784150812003412e800f0252414414f82a1027205341a8810b028e162c4b981dd0066234c3ab832c806700cc0efcb6d0eb5077612e812500fa0962085c01b04ba04ec5ea810b06361d8461f875f0cca1c1c1b585a10ff1053600d800d04ba003c52d814902822f54085831b024a05340d38c5902c301dc4a3412584ba43dc092414d84ba003c3ad883f248e05340824139803606ac14841298182097400783bd12b62bb40948139190605143ab875502c2077c00789b883170b2c7294161801e0ef412f82c504da3dda0a6c00f077a082c4df91150706298a09cc00f077a37ac0dd412982d602e468591330f9e4302060c00f0316030207ec01b0c0e01ec31786310e4a2064154801d04b1030612e800f018226bc07640c184ba003c1de84b100020794246848f01fa41c448580c1025204e403e8255029603dc011843d11e904e600d8619001a162c82c80df0de61be40a380ab10de06c445c87d50e3e0582094c25d027214440a688d30cca2b9c0ee40c1803600344af8527016a27fc094834d018107960008105086207fa07bc44301ed03f600780fd0779077e72982cb1e21076e077894683b3)))) (q (q (ReplayFast.packedGroup 6 0x3c04a825d04aa095c009801d003e03b43f7800d248e02341f940ed86d205da05dc063035e236a04fc17711fa06fc249842c812b0ae40b5800f01e9024604882b90006086400787590ea6027c7a680951ee9027e15c816b001e097c07a409585ea2592048c2b9043202447b98f4f0eaa3de417a809481230ae410c8091012b000c007896481230bbc17d8f9d0eaa3e82045c091049e11a4005800f201643543c587691236186c0058177088e0fb41f5818f0bd6022c0d985e7031e00342238d5b07d6027c04a80ed09cd024612784690572000c0dc800b001e02443ac900b21aa1e2c645876911fa17ac462858514ea247c1ef808b113502460078177001e23f41278469057206c4005800f053a0d9c462819302c200340a4814514b6021c04880bb201643543c584e70ed217ac3c885f50bcd0a7615681b1001e47d4462424f8572055c0b582190362002c006800f15ea038c04082a516a21ed424a88fd118a468c5dd424985520a9a0fbc06f218d074e3b490d48097150447d40038572000c392829a8007000c007804b01a7101c0bb404b801e000c02587710ee61f7457a404b80060ae40ab82190016003400780bd1b0a24340e9824907d50116127832a807f018421640038006002c00682b90eaa055c0b5800f02ee0a7414d4003807e003c06982bd01a606c40078002807f06e415c800f02ee0fd41768219036200fc72e8f1b1d9a02c4025888c807f040c1fa815702d60bb410c81b100160034007804503ee0dfc7c1888d109640f4163803e83ef0fd40ab816b05da0864005800d085e003c770888d109640f40fb82c78ea60b0e14e8af4807f040c2178c4d007e07da07ac7530016003423680f515e90af60d588fc857705c446242ad801e0ab215cc00f18410ab600583ea855746c42cb42a985523cf41c18f2485530e2c1bf8fb6854f3ba476583811df504f6521813d11a50a960078176854706fc0bb42a186420f52069c0d3001e0a82069c0d3001e2d8c0bb40d3801e043c06942a197c205da14ec0811ff90a6e0078af4853305244f9429380160fa447e4021801600820f6c29303da1b9c54642979e263b0c1c18f06852b37d470141ed83da2a02149cb770dce2dea127c3cb0651074e005800d0432093c05e4019906600620bac6f9118638e2081c2990016074c14a829710662704149810302e90a4e0e982950072002c49e41d38016074c0f5924500160a4c48e429780160a5c14a803915c50a6600c8299052f074c14b4299852a00e4005801915c50a5e0059244852b002c14b8aad052a141214bc00b16b10a56005829380460d92148c0810fad0a3e14782c905623e62147cfc9056a3e2208bc117001d056632a84f102b10a3601c80ea816f0ab405b4127855a049a144c2ad0e1103f615680fc85070ab4631414d855a053200dc01b077903ce15680f2801f003c1de407d855a01f206dc2ad01b501ee156807a84fb474c1de406580ca0ef213bc2ad1131001e156800684eb0ab43d54271855a4822137c2ad0f91098e15686a884c30ab444f4253855a314a128d207077909365d083bc84830ab4310423f95e20ef20cec2ad033908ee156874c846f0ab44264235855a2192119c2ad12e5059e156816682ab0ab40aa4231855a1dba0e1c2ad038508be156878c845b0ab44d5422b855a1fca114c2ad1809089e1568bd8844b0ab424e40bd817a0ef2111c2ad182d0886156883e843f0ab464c421d855a0eba0d2c2ad0349086e1568bb8842f0ab447f4215855a1ad2108c2ad1309083660483bc84170ab436f4209a38a0ef2101c2ad206907f6156918083f70ab483840a181420ef20fbc975077907ce1568c8283cf0ab480241e5855a43da0efc2ad0ff507761568be883b70ab44054005855a00120e5c2ad068107261569042838f0ab41cf41bd855a27f20ddc2ad17c906e616e83bc836b0ab411941b185c20ef20cdc2d50779065e1568424831b0b3c1de418b855a08b20c4c2ad045d05be156822a82d71bd41de41618dfa0ef20afc2ad0e090576156870681e30ab4078415b855a0a9a0abc6fb0779052e156870082730ab40c4412f852a0ef206ec0dd0779039607283bc816f227c58187770c2602da094c3a707521702093c3b101e5046e17b8d04822f2274000843d087e10c4580411390c6044c10d82b31dbe16947c54113858e057a066c69d00460332068c2b3025d00b623381de8023003c1de80d11caa2134008815b0016008c0168b2509061ed453d8d7d085a17f40478d8281a3103c204801100d61cf4005800d0046003c1de812b005a2c946f580d520aa06d41f7911d0e36320c359816b01a2044c7888ea1141e3d02089c00f077a062c1658e3f141e397a068c37f058a066a016c0110046049c44e894702ba0382008c06b0016008c00783bd022e1024207812907b6061c44e859b0272052c08d84cf0022055c5319115005a02744a380d100661c5204ec00f1bd6415438d82a6805b003c72d8e5302260edc17b87bd03fa415461740118016008c267841500d6003c1de912303960a9c5ce9055013a24e44a38011005a034431586e91a65055e16181bc8297003c1de800b022e103c204800d00d6226440582870d6603540fe814b02ae05841db82c51db505861628ef882af0b14775414b9d963b1c1db8ec28273156413d875a8253) (ReplayFast.packedGroup 6 0xd60c080bd001e01f4044802301a608dc119803506aa013400283d7033a05ec12c804b00a903064a3843703fd0156515800f028e352c11c404b9456003c85f83c11a96205a01ac181017a003c14180891456034c11b804b00aa00d404a8deb0eaa0ada04ac00f011228ac06980230182038201ac00f00fa08cc05e83d704b202241418a2b046a342c36a8095006a1994084405580460fbc5928054817b003c1418a2b0112008c069823707c222741ed81db06e205fa025c0bd07ae012a05ec0bd06e60de2060c1230582046c0d180c08247048c09281a312c504961578e1282473b240d18e0482370ac476240d38122002c00182370506034c05f837081a702fc00580030112008c0ed84af035201ac1f78d8303ba1fd40b485fb0bfa034c2e0842d127217446858183102104361578ee480d301a4073410991a60332083c1430ef6030a07fc02300d1008600580210f1602b207bc20b045a26d40dd81d681eb1a74459899081a7225c2e140b590d626d405a40d187ee003c54c8e1b030e089c08940c582de062c00b8108817b031405e812b03ea2472062c039018a02f451f8833001e040c00080f715d502f605e80c581fe2b8a05ec0bd0046227409240bd817a279c01c89ce817b07ac4e740bb8922420a05bc26f001d02c609c8002810f021c08640a59caa159204fc22900050256112800e81230694001408b8436000a03fc3c9020d01d6103876d006901ce0118ffe80c7059c007405f8bf610aa025c37503310076584801d234100c600a8138804b234442288cd1086201c33f805f0caa13c4352833d00fd005610e83db038e00c40058231095e0a040258025043e012400a8675200e448c0d4842d02b6018c18d806f8eb601aa034c0331271018e0a08164809708741f38138804b00940258062804b0094025c00b10720692012c00b046200c409c821f0092310413a828323ce06a43b5867520de11a400a821d009600940d4824108120a043b0831b02c9012e09c800b0096173407981868063087c02480150026002c10b8231043a17f4306860f006237346208769050609d42a891a30eaa162c2be8139095e09cc193812300b30174260403180d2016439e8031082a0732018c21f009200c40058217046208741398281095e01bc0158def1d2239ac749813702b100ae15a80a5005639c473a811b1bcd01be16580d080d301a42fe80638016098c3c540598bfa002c33a820100b2098c6e5806b0192102c085819080b317f4035839b0016085c10e827307da018c09385d3178a087c2fe81df00c60164306855700d6002c10e828104e601bc30780490462102c1df814121b2163c155856b0949018e10f85fd0c1a155c035800b043a0a04139806f009200c410b82311b96065c1df812b03da01cc6f78e911cd6018c74940738566364c7cf8f5100c6385a037c1bf019101a606280c880c71d440ac403b84fe08ea00fc0b70111007601c8b088013000c005800d02fa133c26a839902a616dc126802e8007002c00782b90006055c00680668007003c069803b003a000c10c81b9001e002400f861b0c3218043019187085a0fe46b340098076007404582b90e7a08640dc81b1001600342cf800915ae340469180bd02661a443458d73039e0ff200fc03b001e002c04582b902ae007c0068af501aa200c1e580bd00c60fb200fc00f003e0ae40ab800b200e074c007824280c7069c0d7823c803f2bd401d82b90116055c0b580030016003404080d5003e038a01dc03b003a022c15c873d043206e40d8800f02ee0fd40318f0f1cbe3c741778135111a413c429834504ba234c0d5829280c70ae4007817702ae05ac005800d0ea62bd404092488077018c34c808b0372003c03481ab07be00ea034c063054a003c63540638d32022c0dc800b001e011e1f583ed03560a1a01dc8d308d9007615c800f02ee00740ab816b0016003457a808101c6492200fc61900161e2c2d8900b08d202540cf825b034e40ba00ec00b20160ae4005800d017a1dac00f81d3011605843f78469003a1a640ab8003001e1e2c2d88c8b0076090c3aa8af507a609e428a403b84ae09540768100803f002c15c808b0372007434c801f050e06ac0ab9007001e0fb410c809e803f007c007800b07d605dc223915c803f09b400ec08b00060864005800f0122007400f825d007611a403480ed00c500ee12e8103001600ec1c08daf1b5a02ea01dc25d0016376c6ee826b00c638ec0d688da803f024400e82b90e7a000c10c81b10206003c00f803b07023e8c74a8fed0eaa3fc41fe82f502662ec413c8e3a8077007c048801d0572055c10c81b1001600340078fc11cfa3e14330803b01623fdc417904f008e3efc0718af4803f11a4048801d01160ae4001821900160034007801f00d201bc03a8073049602f43b485e701db16c43c54095801a0f2c06a406f8006024400580ed012a0f2c03740ed8572055c0059006812b003c10c8095054610b40bb4095801e000c048801d003e002c037808d87be23f2037d00b04b501a630d86190c02180c8c3842d07f2372200fc4690006002c0078069003e402c12b40698ba21774031401f8572055c005878900d201bc15c8003001e18ec3b582550796007c8d18934803f000c10c81b11692017414c401d8572002c006868b017a1d6404581610006)) (q (ReplayFast.packedGroup 6 0xfac12e800302062bd44b28619184617442f285d7008a092403682fd05ee01e413c90c703ee00fc02d802d005604cc2ff40458c32002c1f681ab008e07dc02240838cda1b540a5407d81be004a03cc29700f20e2c1bf8f5c80f33b741c08ed480bb1d8c095859121ce017203bc6f901a901c6007844308720182032ccf3030d00660ca8019075901160a0805d03f10106020829704ce0192020c26d04be01c2016ce3d1c8a0e0c720402b9d323a741c18ea2804b058c56640098016085c01d83c3005a0024165802a8013002c10b800910b6011473b8e931d2237bc73582f10082009203ac7cd020601d40048a4e80eb1f3415a87c507060742038ced91eb20e0c7bd406d80da01c47e1837f1e0101c61c583811dd501b67a28ed107063ca2032cf431d9e0e0c79340618eca01844e8809103de42fc55740618eca008c04890bf023101166c38e8f056a39c201fc2951bea387c1c58df68037006c2078802807b040c268877f0efa01dc59640378c2603ca01acdeb0e8a0ce200ac00b042e00c40818009002a1f0c15a8a4f1d22101c0208e8f05e200ec6f7802d1cd609940128e93005f0a04110402d878a09cc0624015806200240058217020639dc3e28e4b070639b4203803b002a088406283c50055005614082730055002608182b305960ddc7d280151dc6085c7cd865f0446085c7cd803b0012385a00ac377042e3e6c32f83831f0e00ec70b8009044203147cf83b5078a30547a8888f0cfe09a48339196801300f412e828104e63e7c7a884f10cfe009403e83330d49001e1d580ed001a1e2c2db8007002a00b41f688db048a024426a84cf02724964001812f041a093400483250e4e05e404d81950542048411f813b041100b61d58007002a1e2c0518082802b01ac00388db07560fb412280152246027c3c585b7201603b4006809109aa04e492c8213025e083405280bb049a1cc42b686750132185c05440158756001c026800d002a04e401b804b12721f9c08a40158756001c1aa814f0122003c036400787561e2c2cd900b01da00340d581a702da05cc04880d7002a00b40038139118a039406e80a100ca00bc01a858f0c2e021c03c8c5102021e9201ac3ab001a03643cb402fa01610041239008805b01ac15d401587561e2c048817302da00b400a8be7005e04e4001827c805f0eac3c5816d005a05cc00681ab02e202440d380d7014603e2016c3ab0f1602440b9900b005a001e00784af00460f741f38261000e079c14f8259064900b61d5878b012205cc006816d034e035c8058139000604bc01f8725008a00b43b187a5079e2314248813b04a100561d5878b02e602445f081ab001a05c446283ab0f1605cc00681ab02e2069c2cd900b01da003c25780a3002a0f741f39173006a0a7c01780610bce260c03888d300ba2572030c4730f8100d601a80a51306022c193402d87561e2c0b98061001e12bc016802303ce0caa030ccb915e9011638e8721009a0eac00687570cce1e2c03a8061008a0d540d380ef00ca2312022c15102da4964216403f875600fc022813b0ebd00fe01f875a808b2b443ad87b90756003433382c2807f0114194827b07d500b60458721001e0eac006804d006e12bc0768091007e008c1ee83e7000e079c0168324807f0134006817d03b60d54073925502ea054c01f408b8e3a1c841d5800d000619b443480750ed6022c09c804d095e0244216860324aa008c00f408b8756003433688690ed61c8438e807501161d5405884af012210b42fe860d0382235c2a84081975e1f5c3678080812306a415240898b16004203ec4f111be238c448880714da033c2d7406380a617ba02fc205001e028c8e6818701f900d60ea82af03b1005e0638023020d004e0098017001e06a42048dcd00161b540ae86650ce2057c102803500a226d445981e3090e02d412081f30626047403187610b22025c1f7405180a2015e0a180558fd2030a028c0231bc2047a00bc0130daa003c0ae866d0ce200d425888ed002e00043df804b8286008c08f4017801e120424581fa8027015401a800f002e012c33881170112079414483e30026032c0684013801e01f402a804b002e045c0f283d70ce20224009825907c60a240e4820100ae00d40a680d1000204a408280c080970154025401780aa00d41fb800f0506015401a86710112005c02883a90f11005e3388089002e003c1c9837107b60792028c05f00a1022600781b507c2062202ac00f001612bc04481e50406015400a818707b6005c64086410da217f41b8842d035102260078035012202b40818057035237ac04180230111020e0e2894680af1b3c02b808b020600d400780830046015405681a9011320cc08340838d9e015c045803503021d540078055015a020c03e81a901121d543a986cf028a2bec04980fb11462e7439d4093827a0332041c00f095e002c0068103035202240a480930106031a044c0e71146130407081f1128d015602a800e80af00d4367800f07ee0156338815c80a30fdc0078c8100ae014c08984d080970fdc01ac00f006a022409f827701a628ac15b4035801e034c11980891456060403e8283017a00d4336815d0daa1b4436790d507ae096402a90bf00961f541e080f10ba217844698d4b00a2144c0a64055801e0a0c01a866d02ba1b5486a83ab0129) (q (ReplayFast.packedGroup 5 0xf400c4011895e002c05587d70f3617440488b25003618640028103014a004411782531afa1e2c0db40118016008c00885bf1b05006e002800b015604e425787d7012217443cd807f0be617f40e0801b00460a2c1aa90d50149006e09c84af0122001400580ab0fae01fc2f985fd1076174430c800d003e029404091f9004100660868ed2802f01940094005801600140078091003610243c5859b025e0634001819b18422bd40168213184618cc33386730ba217941f683eb008a400c86880731bb100160028138800f00a411c4005800a373400584af0032001c0be8bf50046015a003c0070c3618640348023002d001e00280130c26166c00c84af0076373436a85370386001c68b87f10ba2174c3eb8034803312bc002803b0026373400c83e7030e00cc3eb8037005500ee20b8090806f186c034402b8daa12bc009861320fe00ac2cd8dcd0a6e16f42e9803583c201a2019c6130b3617442ee85370b7900ae005800d01560a4200cc091003200ac10880cc805702442578525006603d200cc091000a002c2578013001a006437c80d500530cbc00b84ad173a03fa00cc40f0016079436a81030456020c0208043175e28c2002c091000a00c400591230f16105c20a840900320044309802901fe078c08780f68053166c00586190fae070c003808e8033005c10880550095005e56d8946800b102400c800503e62ebc51889470ebe022456d40058032102408180050052429400b400580321024207810301720014036874f058a42940158131008e03fc011809d0229001605c8035082e1054005804d000a2c0c130802309aa05f430985bb006e051c58b891322f900de14280a6806b00d400c84090206429401b8017005100de2048415082e006401b86db0016003405c800516060984011803f1462186408580db0cf100de5d7875b146100d600c8409081e040c03682cb0e9e0b14852802b009604c43de8f431cc6283c05c8f13008e072c5d780fe8033006c0078409001600ec017801900de07cc01a80231ff202bc6118058806b006c005800f0076105420481e3006a02e40c240358812105400d81e3001e00d40aa80e6806b006400d800b001e00bc01d8217030e17042e185e90c2601ac6b5805d0282011a00cc01b0016003c017803b082e1054204827100c600641f3818701ce00d40f98141028e29cc58b85cd006d00d6081875b018e00d2023c0e9013a130201fc01b001e1054204875b0ec607cc04481648037006c09c818c8037006c1098af4805b002c00680671841006e09c840f0812002c007819b025e0fac0168c2115ea1ab4359801a805b003c00583ed0342) (ReplayFast.packedGroup 4 0x30fd200140008b0a800b00041464003803a000600080510902000c2584001800202140304001800600040388009000e0012004c0030002003c21b8946800f123c0254005800600040078071000a0214030894b017e035457c862f0c6601f40038b6500be19ac0134007800601ec56f8463051d00160018001022210dc15f4003800a000c03540059842000e0038005000600c400581e50406005c57a8007001600140018203009200c40f2867103fa003406a80090192084c20380e3005e09cc92481051e160fb2004c007000a19c4005800d095e0352002c00500320022002c005001e112c002800f0025002614d800582720014003822307ce12bc0038053001605e40ca89390fd2012a002c00b000e00bc018800500221f3403a8009002a06f2008c4af000e00c40058217000a0d4410a804f030e0f6c31980b70b8608dc04885fb0bfa1e1a003c011128e007c008800703d204b2003c01b001e0044070809107ce001a00fc0110072251a00dc01115e90066451809080230044007800b015600641f683f3041e023200cc011001e112c048835f002746843f480ea802304e4257801b000a002c0068103015602443eb85d10f36004400980770102435415f80b3004a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35611 : (runProg 6 (evenMask 217) (s35611,get4 s35611 0) p35611).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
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
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 29] [40] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6501 := (m.poolC false [24, 30] [40] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [54, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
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
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h16 h24 h48 h64 h78 h88 h92 h112 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u28 := (R u92 Z1413 92)
  have u32 := (R u64 (R u24 (R u16 Z1645 16) 24) 64)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u48 (R u45 (R u43 Z2383 43) 45) 48)
  have u46 := (R u64 (R u48 (R u16 Z2451 16) 48) 64)
  have u44 := (R u64 (R u48 (R u16 Z2454 16) 48) 64)
  have u40 := (R u64 (R u48 (R u16 Z2455 16) 48) 64)
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s35611 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3339,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4811 u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1477,(R Z5461 u124 124),Z1477,Z1477⟩,⟨(R u109 Z2320 109),Z6780,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z165,Z3602,Z165,Z165⟩,⟨(R u92 Z1030 92),(R Z4999 u124 124),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1601,(R Z5660 u124 124),Z1601,Z1601⟩,⟨(R u49 Z2586 49),Z6990,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z326,Z3842,Z326,Z326⟩,⟨(R u24 Z1158 24),(R (R Z5146 u78 78) u126 126),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1875,Z5970,Z1875,Z1875⟩,⟨(R Z2782 u126 126),Z7288,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4414 u126 126),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1316,(R Z5276 u32 32),Z1316,Z1316⟩,⟨Z2081,Z6368,Z2081,Z2081⟩,⟨Z2968,Z7580,Z2968,Z2968⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3432,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z924,(R Z4867 u32 32),Z924,Z924⟩,⟨Z1510,Z5515,Z1510,Z1510⟩,⟨(R u49 Z2492 49),Z6848,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z188,Z3671,Z188,Z188⟩,⟨Z1083,(R Z5052 u126 126),Z1083,Z1083⟩,⟨Z1617,(R Z5708 u32 32),Z1617,Z1617⟩,⟨Z2648,Z7078,Z2648,Z2648⟩⟩,⟨⟨Z348,Z3884,Z348,Z348⟩,⟨Z1193,(R (R Z5176 u78 78) u126 126),Z1193,Z1193⟩,⟨(R u109 Z1918 109),Z6036,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2820,Z7421,Z2820,Z2820⟩⟩,⟨⟨Z565,(R Z4574 u32 32),Z565,Z565⟩,⟨(R u92 Z1344 92),Z5315,(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6434,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u107 Z3044 107),Z7624,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3503,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z960,(R Z4910 u78 78),Z960,Z960⟩,⟨Z1538,(R Z5574 u124 124),Z1538,Z1538⟩,⟨(R u113 Z2515 113),Z6890,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3716,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1106 24),(R (R Z5078 u32 32) u78 78),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z1755,(R (R Z5765 u32 32) u124 124),Z1755,Z1755⟩,⟨(R Z2679 u124 124),Z7167,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z4150 u32 32) u78 78),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R (R u24 Z1222 24) u32 32),Z5207,(R (R u24 Z1222 24) u32 32),(R (R u24 Z1222 24) u32 32)⟩,⟨Z1983,Z6136,Z1983,Z1983⟩,⟨(R u64 Z2842 64),Z7479,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u109 Z663 109),Z4738,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R Z1385 u28 28),(R Z5349 u124 124),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2205,Z6588,Z2205,Z2205⟩,⟨(R u64 Z3173 64),Z7725,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3559,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z992,(R Z4935 u126 126),Z992,Z992⟩,⟨Z1572,(R (R Z5614 u32 32) u124 124),Z1572,Z1572⟩,⟨(R u49 Z2531 49),Z6942,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z285,Z3795,Z285,Z285⟩,⟨Z1141,(R Z5116 u78 78),Z1141,Z1141⟩,⟨(R u107 Z1819 107),(R Z5837 u126 126),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2731,(R Z7221 u40 40),Z2731,Z2731⟩⟩,⟨⟨Z475,Z4256,Z475,Z475⟩,⟨Z1281,(R Z5245 u126 126),Z1281,Z1281⟩,⟨(R (R Z2018 u40 40) u47 47),Z6308,(R (R Z2018 u40 40) u47 47),(R (R Z2018 u40 40) u47 47)⟩,⟨(R (R Z2891 u88 88) u128 128),Z7532,(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R Z773 u80 80),Z4768,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u92 Z1450 92),(R Z5416 u124 124),(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨(R u107 Z2238 107),Z6704,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u64 (R u48 Z3267 48) 64),Z7787,(R u64 (R u48 Z3267 48) 64),(R u64 (R u48 Z3267 48) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3359,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z883,(R Z4823 u124 124),Z883,Z883⟩,⟨Z1494,(R (R Z5471 u32 32) u126 126),Z1494,Z1494⟩,⟨(R u109 Z2324 109),Z6788,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z173,Z3612,Z173,Z173⟩,⟨Z1042,(R Z5010 u126 126),Z1042,Z1042⟩,⟨Z1605,(R (R Z5670 u32 32) u126 126),Z1605,Z1605⟩,⟨(R u113 Z2604 113),Z7005,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z331,Z3854,Z331,Z331⟩,⟨Z1163,(R (R (R Z5154 u32 32) u78 78) u124 124),Z1163,Z1163⟩,⟨Z1880,Z5980,Z1880,Z1880⟩,⟨(R Z2786 u126 126),Z7402,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u43 Z528 43),(R Z4462 u126 126),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1326,(R Z5295 u124 124),Z1326,Z1326⟩,⟨Z2088,Z6388,Z2088,Z2088⟩,⟨(R (R Z2994 u124 124) u126 126),Z7597,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3462,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z928,Z4882,Z928,Z928⟩,⟨Z1516,Z5521,Z1516,Z1516⟩,⟨(R u49 Z2499 49),Z6852,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z192,Z3679,Z192,Z192⟩,⟨Z1093,(R Z5056 u126 126),Z1093,Z1093⟩,⟨Z1622,(R Z5716 u32 32),Z1622,Z1622⟩,⟨Z2654,Z7092,Z2654,Z2654⟩⟩,⟨⟨Z352,Z3991,Z352,Z352⟩,⟨(R Z1197 u88 88),(R (R Z5188 u78 78) u126 126),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1939,Z6050,Z1939,Z1939⟩,⟨Z2828,Z7440,Z2828,Z2828⟩⟩,⟨⟨(R u92 Z599 92),(R (R Z4584 u32 32) u126 126),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u92 Z1348 92),Z5321,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R (R Z2177 u44 44) u46 46),Z6501,(R (R Z2177 u44 44) u46 46),(R (R Z2177 u44 44) u46 46)⟩,⟨(R (R Z3076 u28 28) u44 44),(R Z7699 u40 40),(R (R Z3076 u28 28) u44 44),(R (R Z3076 u28 28) u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3519,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z969,(R (R Z4918 u78 78) u124 124),Z969,Z969⟩,⟨Z1544,(R (R Z5584 u124 124) u126 126),Z1544,Z1544⟩,⟨(R u113 Z2519 113),Z6903,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z247,Z3735,Z247,Z247⟩,⟨(R u24 Z1110 24),(R (R Z5086 u78 78) u126 126),(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨Z1771,(R (R Z5772 u32 32) u126 126),Z1771,Z1771⟩,⟨(R u49 Z2688 49),Z7193,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R Z4180 u78 78) u124 124),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R (R u24 Z1226 24) u32 32),(R Z5220 u126 126),(R (R u24 Z1226 24) u32 32),(R (R u24 Z1226 24) u32 32)⟩,⟨Z1987,Z6176,Z1987,Z1987⟩,⟨(R u64 (R u24 Z2849 24) 64),Z7492,(R u64 (R u24 Z2849 24) 64),(R u64 (R u24 Z2849 24) 64)⟩⟩,⟨⟨(R u16 Z682 16),(R Z4749 u126 126),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u92 Z1390 92),Z5372,(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R (R (R u43 Z2225 43) u44 44) u47 47),Z6612,(R (R (R u43 Z2225 43) u44 44) u47 47),(R (R (R u43 Z2225 43) u44 44) u47 47)⟩,⟨(R u64 Z3220 64),Z7772,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3574,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z999,(R Z4949 u124 124),Z999,Z999⟩,⟨Z1586,(R Z5623 u126 126),Z1586,Z1586⟩,⟨(R u113 Z2551 113),Z6954,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3811,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1145 u88 88),(R (R Z5124 u78 78) u124 124),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1837,(R Z5857 u124 124),Z1837,Z1837⟩,⟨Z2754,Z7240,Z2754,Z2754⟩⟩,⟨⟨Z485,(R Z4306 u126 126),Z485,Z485⟩,⟨Z1293,(R Z5255 u124 124),Z1293,Z1293⟩,⟨Z2029,Z6324,Z2029,Z2029⟩,⟨(R u113 Z2921 113),Z7536,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u16 Z778 16),(R Z4774 u32 32),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u92 Z1460 92),Z5423,(R u92 Z1460 92),(R u92 Z1460 92)⟩,⟨(R u107 Z2270 107),Z6722,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u64 (R u48 Z3276 48) 64),Z7792,(R u64 (R u48 Z3276 48) 64),(R u64 (R u48 Z3276 48) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3376,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z904,(R Z4835 u124 124),Z904,Z904⟩,⟨Z1498,(R Z5496 u124 124),Z1498,Z1498⟩,⟨(R u109 Z2328 109),Z6801,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z178,Z3633,Z178,Z178⟩,⟨Z1065,(R (R Z5019 u32 32) u126 126),Z1065,Z1065⟩,⟨Z1609,(R Z5690 u124 124),Z1609,Z1609⟩,⟨(R u113 Z2614 113),Z7018,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z335,Z3864,Z335,Z335⟩,⟨Z1185,(R (R Z5162 u78 78) u124 124),Z1185,Z1185⟩,⟨Z1884,Z6000,Z1884,Z1884⟩,⟨Z2807,Z7407,Z2807,Z2807⟩⟩,⟨⟨(R u107 Z547 107),(R Z4504 u124 124),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u92 Z1334 92),(R Z5307 u124 124),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨(R Z2097 u112 112),Z6414,(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨(R (R Z2998 u124 124) u126 126),Z7601,(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨Z35,Z3489,Z35,Z35⟩,⟨Z933,(R Z4899 u126 126),Z933,Z933⟩,⟨Z1524,Z5531,Z1524,Z1524⟩,⟨(R u113 Z2507 113),(R Z6863 u40 40),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3684,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 Z1097 24),(R (R Z5063 u32 32) u78 78),(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨(R (R (R Z1675 u80 80) u88 88) u128 128),(R Z5747 u124 124),(R (R (R Z1675 u80 80) u88 88) u128 128),(R (R (R Z1675 u80 80) u88 88) u128 128)⟩,⟨Z2666,Z7137,Z2666,Z2666⟩⟩,⟨⟨(R u24 (R u16 Z361 16) 24),(R Z4114 u126 126),(R u24 (R u16 Z361 16) 24),(R u24 (R u16 Z361 16) 24)⟩,⟨(R u24 Z1204 24),(R (R Z5192 u78 78) u126 126),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z1970,Z6084,Z1970,Z1970⟩,⟨Z2834,(R Z7455 u40 40),Z2834,Z2834⟩⟩,⟨⟨(R u92 Z611 92),(R Z4712 u124 124),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1353,(R Z5330 u32 32),Z1353,Z1353⟩,⟨Z2197,Z6572,Z2197,Z2197⟩,⟨(R u109 Z3143 109),Z7705,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3525,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z981,Z4924,Z981,Z981⟩,⟨Z1550,(R Z5598 u32 32),Z1550,Z1550⟩,⟨(R u49 Z2523 49),Z6913,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z267,Z3763,Z267,Z267⟩,⟨Z1127,(R (R Z5099 u78 78) u124 124),Z1127,Z1127⟩,⟨Z1779,(R (R Z5784 u32 32) u126 126),Z1779,Z1779⟩,⟨(R u113 Z2712 113),Z7198,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4202,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1258,(R Z5225 u32 32),Z1258,Z1258⟩,⟨Z1991,Z6200,Z1991,Z1991⟩,⟨(R u64 (R u24 Z2858 24) 64),Z7497,(R u64 (R u24 Z2858 24) 64),(R u64 (R u24 Z2858 24) 64)⟩⟩,⟨⟨(R Z696 u46 46),(R Z4757 u78 78),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨Z1397,Z5384,Z1397,Z1397⟩,⟨(R u107 Z2229 107),Z6640,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3252,Z7777,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3589,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1008 24),Z4965,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1590,Z5639,Z1590,Z1590⟩,⟨(R u113 Z2555 113),Z6963,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3817,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u24 Z1150 24),(R Z5130 u78 78),(R u24 Z1150 24),(R u24 Z1150 24)⟩,⟨Z1853,(R Z5862 u126 126),Z1853,Z1853⟩,⟨Z2760,(R Z7259 u40 40),Z2760,Z2760⟩⟩,⟨⟨Z499,Z4338,Z499,Z499⟩,⟨Z1304,(R Z5265 u124 124),Z1304,Z1304⟩,⟨Z2043,Z6336,Z2043,Z2043⟩,⟨(R u113 Z2934 113),Z7544,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u16 Z788 16),Z4784,(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R (R u92 Z1464 92) u124 124),Z5434,(R (R u92 Z1464 92) u124 124),(R (R u92 Z1464 92) u124 124)⟩,⟨(R u45 Z2311 45),Z6739,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3319,Z7846,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3412,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z908,(R Z4860 u32 32),Z908,Z908⟩,⟨Z1503,(R (R Z5506 u124 124) u126 126),Z1503,Z1503⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6830,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z184,Z3641,Z184,Z184⟩,⟨Z1072,(R Z5044 u124 124),Z1072,Z1072⟩,⟨Z1613,(R Z5703 u126 126),Z1613,Z1613⟩,⟨Z2628,Z7038,Z2628,Z2628⟩⟩,⟨⟨Z343,Z3876,Z343,Z343⟩,⟨Z1189,(R (R Z5170 u78 78) u126 126),Z1189,Z1189⟩,⟨Z1888,Z6010,Z1888,Z1888⟩,⟨Z2812,Z7415,Z2812,Z2812⟩⟩,⟨⟨(R u107 Z556 107),(R Z4542 u124 124),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1339,(R Z5311 u124 124),Z1339,Z1339⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6422,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u43 Z3018 43),Z7608,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3496,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z945,(R Z4904 u78 78),Z945,Z945⟩,⟨Z1528,(R Z5547 u32 32),Z1528,Z1528⟩,⟨(R u113 Z2511 113),(R Z6872 u40 40),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3710,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1101,(R Z5072 u78 78),Z1101,Z1101⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5752 u126 126),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z2675 u124 124),Z7141,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z380,(R Z4128 u78 78),Z380,Z380⟩,⟨(R u24 Z1211 24),(R Z5198 u32 32),(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨Z1976,Z6116,Z1976,Z1976⟩,⟨Z2838,Z7459,Z2838,Z2838⟩⟩,⟨⟨(R u45 Z634 45),(R Z4732 u126 126),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1378,Z5341,Z1378,Z1378⟩,⟨Z2201,Z6582,Z2201,Z2201⟩,⟨(R u109 Z3151 109),Z7716,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨Z87,Z3551,Z87,Z87⟩,⟨Z986,Z4929,Z986,Z986⟩,⟨(R (R Z1568 u78 78) u126 126),(R Z5608 u32 32),(R (R Z1568 u78 78) u126 126),(R (R Z1568 u78 78) u126 126)⟩,⟨(R u49 Z2527 49),Z6937,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z272,Z3771,Z272,Z272⟩,⟨Z1131,(R (R Z5105 u32 32) u78 78),Z1131,Z1131⟩,⟨Z1784,(R (R Z5788 u32 32) u126 126),Z1784,Z1784⟩,⟨(R u113 Z2719 113),Z7210,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z455,(R Z4246 u126 126),Z455,Z455⟩,⟨Z1276,(R Z5237 u32 32),Z1276,Z1276⟩,⟨Z1995,Z6228,Z1995,Z1995⟩,⟨Z2878,Z7517,Z2878,Z2878⟩⟩,⟨⟨Z761,(R Z4764 u78 78),Z761,Z761⟩,⟨(R u92 Z1442 92),(R Z5412 u124 124),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u107 Z2234 107),Z6680,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z3261 u128 128),(R Z7782 u40 40),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨Z141,Z3596,Z141,Z141⟩,⟨(R u92 Z1023 92),(R Z4977 u126 126),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨(R Z1594 u32 32),(R (R Z5650 u124 124) u126 126),(R Z1594 u32 32),(R Z1594 u32 32)⟩,⟨Z2574,Z6969,Z2574,Z2574⟩⟩,⟨⟨Z307,Z3822,Z307,Z307⟩,⟨(R u24 Z1154 24),(R (R Z5136 u78 78) u126 126),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1869,(R (R Z5872 u124 124) u126 126),Z1869,Z1869⟩,⟨Z2772,Z7268,Z2772,Z2772⟩⟩,⟨⟨(R Z506 u78 78),(R Z4362 u126 126),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1312,(R Z5271 u32 32),Z1312,Z1312⟩,⟨Z2048,Z6350,Z2048,Z2048⟩,⟨Z2958,Z7558,Z2958,Z2958⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4798,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1468,(R Z5441 u126 126),Z1468,Z1468⟩,⟨(R u109 Z2315 109),Z6755,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3351,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4813,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1489,(R Z5462 u126 126),Z1489,Z1489⟩,⟨(R u109 Z2321 109),Z6782,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z166,Z3604,Z166,Z166⟩,⟨Z1031,(R Z5000 u126 126),Z1031,Z1031⟩,⟨Z1602,(R Z5661 u126 126),Z1602,Z1602⟩,⟨(R u49 Z2588 49),Z7002,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z328,Z3845,Z328,Z328⟩,⟨Z1159,(R Z5147 u78 78),Z1159,Z1159⟩,⟨Z1876,Z5972,Z1876,Z1876⟩,⟨Z2783,Z7290,Z2783,Z2783⟩⟩,⟨⟨(R Z511 u78 78),(R Z4416 u126 126),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1317,(R Z5283 u126 126),Z1317,Z1317⟩,⟨Z2082,Z6372,Z2082,Z2082⟩,⟨Z2971,(R Z7582 u40 40),Z2971,Z2971⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3437,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z925,(R Z4873 u124 124),Z925,Z925⟩,⟨Z1513,Z5517,Z1513,Z1513⟩,⟨(R u49 Z2493 49),Z6849,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z189,Z3672,Z189,Z189⟩,⟨Z1089,Z5053,Z1089,Z1089⟩,⟨Z1618,(R Z5711 u32 32),Z1618,Z1618⟩,⟨Z2650,Z7080,Z2650,Z2650⟩⟩,⟨⟨Z349,(R Z3980 u78 78),Z349,Z349⟩,⟨Z1194,(R (R Z5180 u78 78) u124 124),Z1194,Z1194⟩,⟨(R u109 Z1924 109),Z6042,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2821,Z7435,Z2821,Z2821⟩⟩,⟨⟨(R u16 Z576 16),(R (R Z4578 u32 32) u124 124),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u92 Z1345 92),Z5316,(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨Z2155,Z6438,Z2155,Z2155⟩,⟨(R u107 Z3045 107),Z7625,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3505,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z962,(R (R Z4911 u32 32) u78 78),Z962,Z962⟩,⟨Z1539,(R Z5575 u126 126),Z1539,Z1539⟩,⟨(R u113 Z2516 113),Z6892,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3719,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u24 Z1107 24),(R Z5079 u78 78),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1756,(R (R Z5766 u32 32) u126 126),Z1756,Z1756⟩,⟨(R Z2680 u124 124),Z7188,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4160 u78 78),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R (R u24 Z1223 24) u32 32),Z5208,(R (R u24 Z1223 24) u32 32),(R (R u24 Z1223 24) u32 32)⟩,⟨Z1984,Z6140,Z1984,Z1984⟩,⟨(R u24 Z2844 24),Z7481,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4741 u32 32),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u92 Z1387 92),(R Z5360 u124 124),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨Z2206,Z6592,Z2206,Z2206⟩,⟨Z3176,Z7728,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3566,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z993,Z4936,Z993,Z993⟩,⟨Z1583,(R (R Z5615 u32 32) u126 126),Z1583,Z1583⟩,⟨(R u49 Z2532 49),Z6944,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z286,Z3799,Z286,Z286⟩,⟨(R Z1142 u88 88),(R (R Z5117 u32 32) u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u107 Z1827 107),(R Z5847 u124 124),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2736,Z7223,Z2736,Z2736⟩⟩,⟨⟨Z478,Z4298,Z478,Z478⟩,⟨Z1284,Z5246,Z1284,Z1284⟩,⟨(R (R Z2020 u40 40) u47 47),Z6314,(R (R Z2020 u40 40) u47 47),(R (R Z2020 u40 40) u47 47)⟩,⟨(R (R Z2892 u88 88) u128 128),(R Z7533 u40 40),(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨(R Z774 u80 80),Z4769,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u92 Z1451 92),(R Z5417 u126 126),(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨(R u107 Z2239 107),Z6713,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u64 (R u48 Z3270 48) 64),Z7788,(R u64 (R u48 Z3270 48) 64),(R u64 (R u48 Z3270 48) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3372,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z894,(R Z4824 u126 126),Z894,Z894⟩,⟨Z1495,Z5473,Z1495,Z1495⟩,⟨(R u109 Z2325 109),Z6791,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z175,Z3613,Z175,Z175⟩,⟨Z1044,Z5011,Z1044,Z1044⟩,⟨Z1606,(R Z5671 u32 32),Z1606,Z1606⟩,⟨(R u113 Z2605 113),Z7006,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z332,Z3858,Z332,Z332⟩,⟨Z1164,(R (R (R Z5155 u32 32) u78 78) u126 126),Z1164,Z1164⟩,⟨Z1881,Z5988,Z1881,Z1881⟩,⟨Z2787,Z7403,Z2787,Z2787⟩⟩,⟨⟨(R u43 Z531 43),(R Z4464 u126 126),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1327,(R Z5296 u126 126),Z1327,Z1327⟩,⟨Z2091,Z6392,Z2091,Z2091⟩,⟨(R (R Z2995 u124 124) u126 126),Z7598,(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3464,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z930,(R Z4891 u124 124),Z930,Z930⟩,⟨Z1517,(R Z5522 u32 32),Z1517,Z1517⟩,⟨(R u49 Z2500 49),Z6853,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z193,Z3680,Z193,Z193⟩,⟨Z1094,(R Z5057 u78 78),Z1094,Z1094⟩,⟨Z1623,Z5719,Z1623,Z1623⟩,⟨Z2660,Z7098,Z2660,Z2660⟩⟩,⟨⟨Z353,(R Z4052 u78 78),Z353,Z353⟩,⟨(R Z1198 u88 88),(R Z5189 u78 78),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1943,Z6052,Z1943,Z1943⟩,⟨Z2830,Z7442,Z2830,Z2830⟩⟩,⟨⟨(R u92 Z605 92),(R Z4588 u32 32),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u92 Z1349 92),(R Z5324 u124 124),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R (R Z2178 u44 44) u46 46),Z6504,(R (R Z2178 u44 44) u46 46),(R (R Z2178 u44 44) u46 46)⟩,⟨Z3105,Z7701,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3521,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z972,(R (R Z4919 u78 78) u126 126),Z972,Z972⟩,⟨(R Z1545 u32 32),(R Z5585 u124 124),(R Z1545 u32 32),(R Z1545 u32 32)⟩,⟨(R u113 Z2520 113),Z6904,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z261,Z3739,Z261,Z261⟩,⟨(R u24 Z1111 24),(R Z5088 u78 78),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1772,(R (R Z5776 u32 32) u124 124),Z1772,Z1772⟩,⟨(R u49 Z2694 49),Z7194,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z406,(R (R Z4182 u78 78) u126 126),Z406,Z406⟩,⟨(R (R u24 Z1227 24) u32 32),Z5222,(R (R u24 Z1227 24) u32 32),(R (R u24 Z1227 24) u32 32)⟩,⟨Z1988,Z6180,Z1988,Z1988⟩,⟨(R u64 Z2851 64),Z7494,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u16 Z683 16),(R Z4751 u78 78),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u92 Z1391 92),(R (R Z5379 u32 32) u124 124),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u107 Z2226 107),Z6616,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3237 u47 47),Z7773,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3575,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1001 24),(R Z4950 u126 126),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1587,Z5626,Z1587,Z1587⟩,⟨(R u113 Z2552 113),Z6955,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3813,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1147 u88 88),(R (R Z5125 u78 78) u126 126),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1840,(R Z5858 u126 126),Z1840,Z1840⟩,⟨Z2756,Z7244,Z2756,Z2756⟩⟩,⟨⟨Z488,(R Z4308 u126 126),Z488,Z488⟩,⟨Z1299,(R Z5256 u126 126),Z1299,Z1299⟩,⟨Z2032,(R Z6328 u40 40),Z2032,Z2032⟩,⟨(R u113 Z2924 113),Z7537,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u48 (R u16 Z781 16) 48),(R Z4781 u124 124),(R u48 (R u16 Z781 16) 48),(R u48 (R u16 Z781 16) 48)⟩,⟨(R (R u92 Z1461 92) u124 124),(R Z5429 u126 126),(R (R u92 Z1461 92) u124 124),(R (R u92 Z1461 92) u124 124)⟩,⟨(R u107 Z2272 107),(R Z6725 u40 40),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u64 (R u48 Z3278 48) 64),Z7794,(R u64 (R u48 Z3278 48) 64),(R u64 (R u48 Z3278 48) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3378,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z905,(R Z4836 u126 126),Z905,Z905⟩,⟨Z1499,(R Z5497 u126 126),Z1499,Z1499⟩,⟨(R u109 Z2360 109),Z6809,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z179,Z3635,Z179,Z179⟩,⟨Z1067,Z5030,Z1067,Z1067⟩,⟨Z1610,(R Z5695 u124 124),Z1610,Z1610⟩,⟨(R u113 Z2616 113),Z7027,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z336,Z3866,Z336,Z336⟩,⟨Z1186,(R (R Z5163 u78 78) u126 126),Z1186,Z1186⟩,⟨Z1885,(R Z6005 u40 40),Z1885,Z1885⟩,⟨Z2809,Z7409,Z2809,Z2809⟩⟩,⟨⟨(R u107 Z548 107),(R Z4506 u126 126),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u92 Z1335 92),(R Z5308 u126 126),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R Z2099 u112 112),Z6416,(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨Z2999,Z7602,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3491,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z934,(R (R Z4901 u124 124) u126 126),Z934,Z934⟩,⟨Z1525,(R Z5532 u32 32),Z1525,Z1525⟩,⟨(R u113 Z2508 113),(R Z6869 u40 40),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3686,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u24 Z1098 24),(R Z5069 u78 78),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5748 u126 126),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2667,Z7138,Z2667,Z2667⟩⟩,⟨⟨(R u24 Z365 24),(R Z4116 u126 126),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u24 Z1205 24),Z5193,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z1972,Z6088,Z1972,Z1972⟩,⟨Z2835,Z7456,Z2835,Z2835⟩⟩,⟨⟨(R Z613 u80 80),(R Z4716 u126 126),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1358,Z5332,Z1358,Z1358⟩,⟨Z2198,Z6574,Z2198,Z2198⟩,⟨(R u109 Z3145 109),Z7708,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3545,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z983,Z4925,Z983,Z983⟩,⟨Z1556,Z5604,Z1556,Z1556⟩,⟨(R u49 Z2524 49),Z6932,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z268,Z3765,Z268,Z268⟩,⟨Z1128,(R (R Z5100 u78 78) u126 126),Z1128,Z1128⟩,⟨Z1780,(R Z5785 u32 32),Z1780,Z1780⟩,⟨(R u113 Z2713 113),Z7200,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4214 u32 32),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1260,(R Z5232 u124 124),Z1260,Z1260⟩,⟨Z1992,Z6204,Z1992,Z1992⟩,⟨Z2867,Z7513,Z2867,Z2867⟩⟩,⟨⟨Z724,(R (R Z4758 u32 32) u78 78),Z724,Z724⟩,⟨Z1403,Z5391,Z1403,Z1403⟩,⟨(R u107 Z2230 107),Z6648,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3255,Z7778,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3591,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u92 Z1017 92),(R Z4969 u32 32),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1591,(R Z5641 u126 126),Z1591,Z1591⟩,⟨(R u113 Z2556 113),Z6964,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3818,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u24 Z1151 24),(R Z5131 u78 78),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R (R Z1858 u40 40) u44 44),(R (R Z5869 u124 124) u126 126),(R (R Z1858 u40 40) u44 44),(R (R Z1858 u40 40) u44 44)⟩,⟨Z2763,Z7260,Z2763,Z2763⟩⟩,⟨⟨Z500,Z4339,Z500,Z500⟩,⟨Z1305,(R Z5266 u126 126),Z1305,Z1305⟩,⟨Z2044,Z6338,Z2044,Z2044⟩,⟨(R u113 Z2937 113),(R Z7552 u40 40),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u48 (R u16 Z790 16) 48),Z4785,(R u48 (R u16 Z790 16) 48),(R u48 (R u16 Z790 16) 48)⟩,⟨(R (R u92 Z1465 92) u124 124),Z5435,(R (R u92 Z1465 92) u124 124),(R (R u92 Z1465 92) u124 124)⟩,⟨(R (R (R u45 Z2312 45) u46 46) u47 47),(R Z6742 u40 40),(R (R (R u45 Z2312 45) u46 46) u47 47),(R (R (R u45 Z2312 45) u46 46) u47 47)⟩,⟨Z3320,Z7849,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3415,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z920,(R Z4864 u32 32),Z920,Z920⟩,⟨Z1506,(R Z5507 u124 124),Z1506,Z1506⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6833 u40 40),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z185,Z3653,Z185,Z185⟩,⟨Z1076,(R Z5045 u126 126),Z1076,Z1076⟩,⟨Z1614,(R (R Z5705 u124 124) u126 126),Z1614,Z1614⟩,⟨Z2645,Z7044,Z2645,Z2645⟩⟩,⟨⟨Z344,Z3881,Z344,Z344⟩,⟨Z1190,(R Z5171 u78 78),Z1190,Z1190⟩,⟨Z1889,Z6012,Z1889,Z1889⟩,⟨Z2815,(R Z7417 u40 40),Z2815,Z2815⟩⟩,⟨⟨(R u107 Z557 107),(R Z4544 u124 124),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1340,(R Z5312 u126 126),Z1340,Z1340⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6426 u40 40),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u107 Z3037 107),Z7614,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3498,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z957,(R Z4905 u78 78),Z957,Z957⟩,⟨Z1529,(R (R Z5548 u32 32) u124 124),Z1529,Z1529⟩,⟨(R u113 Z2512 113),Z6876,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3712,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1102,(R Z5073 u78 78),Z1102,Z1102⟩,⟨Z1731,(R Z5755 u32 32),Z1731,Z1731⟩,⟨(R Z2676 u124 124),Z7142,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z383,(R Z4138 u78 78),Z383,Z383⟩,⟨(R u24 Z1213 24),Z5204,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z1979,Z6118,Z1979,Z1979⟩,⟨Z2839,Z7464,Z2839,Z2839⟩⟩,⟨⟨(R u109 Z657 109),(R Z4733 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1381 u28 28),Z5343,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2202,Z6584,Z2202,Z2202⟩,⟨(R Z3153 u126 126),(R Z7718 u40 40),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩,⟨⟨⟨Z88,Z3553,Z88,Z88⟩,⟨Z988,Z4931,Z988,Z988⟩,⟨(R (R Z1569 u78 78) u126 126),(R Z5609 u32 32),(R (R Z1569 u78 78) u126 126),(R (R Z1569 u78 78) u126 126)⟩,⟨(R u49 Z2528 49),Z6938,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z273,Z3774,Z273,Z273⟩,⟨Z1138,(R Z5111 u78 78),Z1138,Z1138⟩,⟨(R u43 Z1789 43),(R Z5832 u124 124),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2720 113),Z7211,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z459,(R Z4248 u126 126),Z459,Z459⟩,⟨Z1278,Z5241,Z1278,Z1278⟩,⟨Z1996,Z6296,Z1996,Z1996⟩,⟨(R (R Z2888 u88 88) u128 128),Z7518,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨Z764,(R (R Z4765 u78 78) u124 124),Z764,Z764⟩,⟨(R u92 Z1444 92),(R Z5413 u126 126),(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R u107 Z2235 107),Z6682,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z3262 u128 128),(R Z7783 u40 40),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨Z161,Z3598,Z161,Z161⟩,⟨(R u92 Z1024 92),(R Z4988 u124 124),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨(R Z1596 u32 32),(R Z5651 u124 124),(R Z1596 u32 32),(R Z1596 u32 32)⟩,⟨Z2575,(R Z6986 u40 40),Z2575,Z2575⟩⟩,⟨⟨Z309,Z3823,Z309,Z309⟩,⟨(R u24 Z1155 24),(R (R Z5138 u32 32) u78 78),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1870,Z5956,Z1870,Z1870⟩,⟨Z2773,Z7270,Z2773,Z2773⟩⟩,⟨⟨(R Z507 u78 78),Z4371,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1313,(R Z5273 u32 32),Z1313,Z1313⟩,⟨Z2076,Z6352,Z2076,Z2076⟩,⟨Z2959,Z7559,Z2959,Z2959⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4799,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1471,Z5442,Z1471,Z1471⟩,⟨(R u109 Z2316 109),(R Z6758 u40 40),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3353,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4816 u32 32),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1492,(R Z5465 u32 32),Z1492,Z1492⟩,⟨(R u109 Z2322 109),Z6784,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z167,Z3606,Z167,Z167⟩,⟨(R u92 Z1035 92),Z5001,(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1603,Z5662,Z1603,Z1603⟩,⟨(R u113 Z2602 113),(R Z7003 u40 40),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z329,Z3847,Z329,Z329⟩,⟨Z1160,(R (R Z5151 u32 32) u78 78),Z1160,Z1160⟩,⟨Z1877,Z5976,Z1877,Z1877⟩,⟨(R Z2784 u126 126),Z7398,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z512,(R Z4458 u124 124),Z512,Z512⟩,⟨Z1324,(R Z5290 u126 126),Z1324,Z1324⟩,⟨Z2085,(R Z6380 u40 40),Z2085,Z2085⟩,⟨Z2982,Z7583,Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3439,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z926,(R Z4874 u126 126),Z926,Z926⟩,⟨Z1514,(R Z5518 u124 124),Z1514,Z1514⟩,⟨(R u49 Z2495 49),(R Z6850 u40 40),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z190,Z3674,Z190,Z190⟩,⟨Z1090,(R (R Z5054 u124 124) u126 126),Z1090,Z1090⟩,⟨Z1619,(R (R Z5714 u32 32) u124 124),Z1619,Z1619⟩,⟨Z2651,Z7086,Z2651,Z2651⟩⟩,⟨⟨Z350,Z3984,Z350,Z350⟩,⟨(R Z1195 u88 88),(R (R Z5181 u78 78) u126 126),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z1925 109),Z6044,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2822,Z7436,Z2822,Z2822⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R (R Z4580 u32 32) u124 124),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨(R u92 Z1346 92),(R Z5317 u32 32),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨Z2175,Z6440,Z2175,Z2175⟩,⟨(R Z3047 u124 124),Z7628,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3506,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z967,(R Z4913 u78 78),Z967,Z967⟩,⟨(R Z1540 u32 32),(R Z5581 u124 124),(R Z1540 u32 32),(R Z1540 u32 32)⟩,⟨(R u113 Z2517 113),Z6899,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3721,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 Z1108 24),(R Z5084 u78 78),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1768,(R Z5767 u32 32),Z1768,Z1768⟩,⟨Z2681,Z7189,Z2681,Z2681⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R Z4168 u78 78),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R u24 Z1224 24),Z5209,(R u24 Z1224 24),(R u24 Z1224 24)⟩,⟨Z1985,Z6152,Z1985,Z1985⟩,⟨(R u64 Z2845 64),Z7484,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R Z665 u78 78),Z4747,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u92 Z1388 92),Z5364,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u43 Z2223 43),Z6594,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z3183 u46 46),Z7769,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3569,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z995 24),Z4937,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1584,Z5621,Z1584,Z1584⟩,⟨(R u113 Z2549 113),Z6946,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z289,Z3800,Z289,Z289⟩,⟨(R Z1143 u88 88),(R Z5119 u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u107 Z1828 107),(R (R Z5850 u124 124) u126 126),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2744,Z7225,Z2744,Z2744⟩⟩,⟨⟨Z480,(R Z4302 u124 124),Z480,Z480⟩,⟨Z1287,Z5247,Z1287,Z1287⟩,⟨(R (R Z2021 u40 40) u47 47),Z6316,(R (R Z2021 u40 40) u47 47),(R (R Z2021 u40 40) u47 47)⟩,⟨Z2893,Z7534,Z2893,Z2893⟩⟩,⟨⟨(R Z775 u80 80),Z4770,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u92 Z1453 92),Z5418,(R u92 Z1453 92),(R u92 Z1453 92)⟩,⟨(R u107 Z2240 107),Z6717,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u64 (R u48 Z3272 48) 64),Z7789,(R u64 (R u48 Z3272 48) 64),(R u64 (R u48 Z3272 48) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3373,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z898,Z4827,Z898,Z898⟩,⟨Z1496,(R Z5479 u126 126),Z1496,Z1496⟩,⟨(R u109 Z2326 109),Z6797,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z176,Z3620,Z176,Z176⟩,⟨Z1063,(R Z5013 u32 32),Z1063,Z1063⟩,⟨Z1607,(R Z5677 u124 124),Z1607,Z1607⟩,⟨(R u113 Z2612 113),Z7007,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z333,Z3859,Z333,Z333⟩,⟨Z1166,(R (R Z5156 u32 32) u78 78),Z1166,Z1166⟩,⟨Z1882,Z5993,Z1882,Z1882⟩,⟨Z2797,(R Z7405 u40 40),Z2797,Z2797⟩⟩,⟨⟨(R u107 Z542 107),Z4470,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1330 u28 28),(R Z5300 u124 124),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2094,Z6396,Z2094,Z2094⟩,⟨(R Z2996 u124 124),(R Z7599 u40 40),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3465,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z931,(R Z4892 u126 126),Z931,Z931⟩,⟨Z1518,(R Z5529 u124 124),Z1518,Z1518⟩,⟨(R u49 Z2505 49),Z6854,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z194,Z3682,Z194,Z194⟩,⟨Z1095,(R Z5060 u78 78),Z1095,Z1095⟩,⟨Z1624,(R Z5740 u124 124),Z1624,Z1624⟩,⟨Z2661,Z7102,Z2661,Z2661⟩⟩,⟨⟨(R u24 Z356 24),Z4108,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R Z1199 u88 88),(R (R (R Z5190 u78 78) u124 124) u126 126),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1962,Z6066,Z1962,Z1962⟩,⟨Z2831,Z7453,Z2831,Z2831⟩⟩,⟨⟨Z606,(R Z4644 u126 126),Z606,Z606⟩,⟨Z1350,Z5326,Z1350,Z1350⟩,⟨(R Z2179 u44 44),Z6514,(R Z2179 u44 44),(R Z2179 u44 44)⟩,⟨(R u45 Z3115 45),Z7702,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3522,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z979,(R Z4920 u78 78),Z979,Z979⟩,⟨Z1546,(R Z5586 u126 126),Z1546,Z1546⟩,⟨(R u113 Z2521 113),Z6908,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z262,Z3741,Z262,Z262⟩,⟨Z1114,(R Z5089 u78 78),Z1114,Z1114⟩,⟨Z1774,(R (R Z5777 u32 32) u126 126),Z1774,Z1774⟩,⟨(R u49 Z2700 49),(R Z7196 u40 40),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4184 u78 78) u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1254,Z5223,Z1254,Z1254⟩,⟨Z1989,Z6182,Z1989,Z1989⟩,⟨(R u24 Z2853 24),(R Z7495 u40 40),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u16 Z685 16),(R Z4752 u78 78),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u92 Z1394 92),(R (R Z5380 u32 32) u126 126),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u107 Z2227 107),Z6620,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3248,Z7774,Z3248,Z3248⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3578,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1002 24),(R Z4963 u124 124),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1588,(R Z5629 u124 124),Z1588,Z1588⟩,⟨(R u113 Z2553 113),Z6960,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z296,Z3814,Z296,Z296⟩,⟨Z1148,(R Z5126 u78 78),Z1148,Z1148⟩,⟨Z1841,(R (R Z5860 u124 124) u126 126),Z1841,Z1841⟩,⟨Z2757,Z7246,Z2757,Z2757⟩⟩,⟨⟨Z489,Z4312,Z489,Z489⟩,⟨Z1301,(R Z5258 u32 32),Z1301,Z1301⟩,⟨Z2038,Z6330,Z2038,Z2038⟩,⟨(R u113 Z2928 113),(R Z7540 u40 40),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u48 (R u16 Z784 16) 48),(R Z4782 u126 126),(R u48 (R u16 Z784 16) 48),(R u48 (R u16 Z784 16) 48)⟩,⟨(R (R u92 Z1462 92) u124 124),Z5432,(R (R u92 Z1462 92) u124 124),(R (R u92 Z1462 92) u124 124)⟩,⟨(R u107 Z2277 107),Z6726,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u64 (R u48 Z3281 48) 64),(R Z7835 u40 40),(R u64 (R u48 Z3281 48) 64),(R u64 (R u48 Z3281 48) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3380,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z906,(R Z4856 u124 124),Z906,Z906⟩,⟨Z1500,(R Z5503 u124 124),Z1500,Z1500⟩,⟨(R (R (R Z2381 u78 78) u112 112) u126 126),(R Z6812 u40 40),(R (R (R Z2381 u78 78) u112 112) u126 126),(R (R (R Z2381 u78 78) u112 112) u126 126)⟩⟩,⟨⟨Z181,Z3637,Z181,Z181⟩,⟨Z1070,(R Z5033 u124 124),Z1070,Z1070⟩,⟨Z1611,(R Z5696 u126 126),Z1611,Z1611⟩,⟨(R u113 Z2617 113),Z7029,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z340,Z3868,Z340,Z340⟩,⟨Z1187,(R Z5168 u78 78),Z1187,Z1187⟩,⟨Z1886,(R Z6006 u40 40),Z1886,Z1886⟩,⟨Z2810,Z7412,Z2810,Z2810⟩⟩,⟨⟨(R u107 Z551 107),(R Z4508 u126 126),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u92 Z1336 92),Z5309,(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R Z2100 u112 112),Z6418,(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨(R u43 Z3005 43),Z7603,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3493,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z936,(R Z4902 u124 124),Z936,Z936⟩,⟨Z1526,(R Z5539 u124 124),Z1526,Z1526⟩,⟨(R u113 Z2509 113),(R Z6870 u40 40),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3707,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1099 24),(R (R Z5070 u78 78) u124 124),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5750 u124 124) u126 126),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2670,(R Z7139 u40 40),Z2670,Z2670⟩⟩,⟨⟨(R u24 (R u16 Z367 16) 24),(R Z4124 u78 78),(R u24 (R u16 Z367 16) 24),(R u24 (R u16 Z367 16) 24)⟩,⟨(R u24 Z1207 24),Z5195,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z1973,Z6096,Z1973,Z1973⟩,⟨Z2836,Z7457,Z2836,Z2836⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z4724 u124 124) u126 126),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1360,(R Z5337 u124 124),Z1360,Z1360⟩,⟨Z2199,(R Z6578 u40 40),Z2199,Z2199⟩,⟨(R u109 Z3147 109),Z7709,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3546,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z984,Z4926,Z984,Z984⟩,⟨(R Z1566 u78 78),(R Z5605 u124 124),(R Z1566 u78 78),(R Z1566 u78 78)⟩,⟨(R u49 Z2525 49),Z6933,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z269,Z3767,Z269,Z269⟩,⟨Z1129,(R Z5102 u78 78),Z1129,Z1129⟩,⟨Z1781,(R (R (R Z5786 u32 32) u124 124) u126 126),Z1781,Z1781⟩,⟨(R u113 Z2714 113),Z7204,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4242 u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1261,(R Z5233 u126 126),Z1261,Z1261⟩,⟨Z1993,Z6216,Z1993,Z1993⟩,⟨Z2869,Z7514,Z2869,Z2869⟩⟩,⟨⟨(R u16 Z732 16),(R Z4759 u78 78),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1412,(R Z5400 u124 124),Z1412,Z1412⟩,⟨(R u107 Z2232 107),(R Z6656 u40 40),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z3258 u128 128),Z7779,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3593,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1018,Z4975,Z1018,Z1018⟩,⟨Z1592,(R Z5647 u124 124),Z1592,Z1592⟩,⟨(R u113 Z2557 113),Z6966,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z300,Z3820,Z300,Z300⟩,⟨(R u24 Z1152 24),(R Z5134 u78 78),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R (R Z1862 u40 40) u44 44),(R Z5870 u124 124),(R (R Z1862 u40 40) u44 44),(R (R Z1862 u40 40) u44 44)⟩,⟨Z2764,Z7261,Z2764,Z2764⟩⟩,⟨⟨Z501,Z4355,Z501,Z501⟩,⟨Z1306,Z5267,Z1306,Z1306⟩,⟨Z2046,Z6340,Z2046,Z2046⟩,⟨Z2942,(R Z7554 u40 40),Z2942,Z2942⟩⟩,⟨⟨(R u48 (R u16 Z792 16) 48),(R Z4796 u124 124),(R u48 (R u16 Z792 16) 48),(R u48 (R u16 Z792 16) 48)⟩,⟨Z1466,Z5439,Z1466,Z1466⟩,⟨(R u109 Z2313 109),Z6749,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3417,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z921,(R (R Z4865 u32 32) u124 124),Z921,Z921⟩,⟨Z1507,(R Z5508 u126 126),Z1507,Z1507⟩,⟨(R u49 Z2490 49),Z6835,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z186,Z3654,Z186,Z186⟩,⟨Z1077,Z5046,Z1077,Z1077⟩,⟨Z1615,(R Z5706 u124 124),Z1615,Z1615⟩,⟨Z2646,Z7071,Z2646,Z2646⟩⟩,⟨⟨Z346,Z3882,Z346,Z346⟩,⟨Z1191,(R Z5174 u78 78),Z1191,Z1191⟩,⟨(R u45 Z1892 45),Z6016,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2817,Z7418,Z2817,Z2817⟩⟩,⟨⟨(R u107 Z558 107),(R Z4546 u126 126),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1341,Z5313,Z1341,Z1341⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6430,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u107 Z3041 107),(R Z7618 u40 40),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3500,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z958,(R Z4906 u78 78),Z958,Z958⟩,⟨Z1536,(R (R Z5549 u32 32) u126 126),Z1536,Z1536⟩,⟨(R u113 Z2513 113),Z6884,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3713,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1103,(R Z5074 u78 78),Z1103,Z1103⟩,⟨Z1742,(R (R Z5758 u32 32) u124 124),Z1742,Z1742⟩,⟨Z2677,Z7143,Z2677,Z2677⟩⟩,⟨⟨Z386,(R Z4142 u78 78),Z386,Z386⟩,⟨(R u24 Z1217 24),(R Z5205 u124 124),(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨Z1981,Z6120,Z1981,Z1981⟩,⟨Z2840,Z7466,Z2840,Z2840⟩⟩,⟨⟨(R u109 Z659 109),Z4734,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1382 u28 28),Z5346,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2203,Z6585,Z2203,Z2203⟩,⟨(R u64 Z3169 64),(R Z7721 u40 40),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3555,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z989,Z4933,Z989,Z989⟩,⟨(R (R Z1570 u78 78) u126 126),(R Z5611 u32 32),(R (R Z1570 u78 78) u126 126),(R (R Z1570 u78 78) u126 126)⟩,⟨(R u49 Z2529 49),(R Z6940 u40 40),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z276,Z3793,Z276,Z276⟩,⟨Z1139,(R (R Z5112 u78 78) u124 124),Z1139,Z1139⟩,⟨(R u107 Z1815 107),(R (R Z5835 u124 124) u126 126),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2725 113),Z7213,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z471,Z4252,Z471,Z471⟩,⟨Z1279,Z5243,Z1279,Z1279⟩,⟨Z2012,Z6298,Z2012,Z2012⟩,⟨(R Z2889 u88 88),Z7520,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z767,(R (R Z4766 u78 78) u126 126),Z767,Z767⟩,⟨(R u92 Z1445 92),Z5414,(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u107 Z2236 107),Z6684,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3263,(R Z7784 u40 40),Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z162,Z3599,Z162,Z162⟩,⟨Z1025,(R Z4989 u126 126),Z1025,Z1025⟩,⟨(R Z1597 u32 32),(R Z5652 u126 126),(R Z1597 u32 32),(R Z1597 u32 32)⟩,⟨(R u49 Z2576 49),Z6987,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z320,Z3825,Z320,Z320⟩,⟨(R u24 Z1156 24),(R Z5144 u78 78),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨Z1873,Z5960,Z1873,Z1873⟩,⟨Z2776,(R Z7278 u40 40),Z2776,Z2776⟩⟩,⟨⟨(R Z508 u78 78),(R Z4410 u124 124),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1314,(R (R Z5274 u32 32) u124 124),Z1314,Z1314⟩,⟨Z2078,Z6360,Z2078,Z2078⟩,⟨Z2962,Z7561,Z2962,Z2962⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4805,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1474,(R Z5451 u124 124),Z1474,Z1474⟩,⟨(R u109 Z2317 109),Z6762,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3357,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4822,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1493,(R (R Z5470 u32 32) u124 124),Z1493,Z1493⟩,⟨(R u109 Z2323 109),(R Z6787 u40 40),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z172,Z3610,Z172,Z172⟩,⟨(R Z1038 u88 88),(R Z5009 u124 124),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1604,(R (R Z5669 u32 32) u124 124),Z1604,Z1604⟩,⟨(R u113 Z2603 113),Z7004,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z330,Z3848,Z330,Z330⟩,⟨Z1161,(R (R Z5153 u32 32) u78 78),Z1161,Z1161⟩,⟨Z1879,Z5978,Z1879,Z1879⟩,⟨(R Z2785 u126 126),Z7400,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4460 u124 124),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1325,Z5291,Z1325,Z1325⟩,⟨Z2087,Z6384,Z2087,Z2087⟩,⟨(R (R Z2993 u124 124) u126 126),Z7584,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3458,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z927,(R Z4880 u124 124),Z927,Z927⟩,⟨Z1515,(R Z5519 u126 126),Z1515,Z1515⟩,⟨(R u49 Z2496 49),Z6851,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z191,Z3675,Z191,Z191⟩,⟨Z1091,(R Z5055 u124 124),Z1091,Z1091⟩,⟨Z1621,(R (R Z5715 u32 32) u126 126),Z1621,Z1621⟩,⟨Z2653,Z7091,Z2653,Z2653⟩⟩,⟨⟨Z351,Z3988,Z351,Z351⟩,⟨(R Z1196 u88 88),(R (R Z5187 u78 78) u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z1930 109),Z6048,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2823,Z7439,Z2823,Z2823⟩⟩,⟨⟨(R u92 Z594 92),(R (R Z4582 u32 32) u126 126),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R u92 Z1347 92),Z5319,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R (R Z2176 u44 44) u46 46),Z6442,(R (R Z2176 u44 44) u46 46),(R (R Z2176 u44 44) u46 46)⟩,⟨(R u64 Z3063 64),Z7697,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3517,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z968,(R Z4917 u78 78),Z968,Z968⟩,⟨(R Z1541 u32 32),(R Z5582 u126 126),(R Z1541 u32 32),(R Z1541 u32 32)⟩,⟨(R u113 Z2518 113),Z6902,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z244,Z3733,Z244,Z244⟩,⟨(R u24 Z1109 24),(R (R Z5085 u78 78) u124 124),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨Z1769,(R (R Z5771 u32 32) u124 124),Z1769,Z1769⟩,⟨(R u49 Z2682 49),Z7191,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R Z4178 u78 78) u124 124),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R (R u24 Z1225 24) u32 32),(R Z5219 u124 124),(R (R u24 Z1225 24) u32 32),(R (R u24 Z1225 24) u32 32)⟩,⟨Z1986,Z6160,Z1986,Z1986⟩,⟨(R u24 Z2847 24),Z7490,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z676,(R Z4748 u124 124),Z676,Z676⟩,⟨(R u92 Z1389 92),(R Z5370 u124 124),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u43 Z2224 43),Z6596,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3211,(R Z7770 u40 40),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3570,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z996 24),Z4948,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1585,(R Z5622 u124 124),Z1585,Z1585⟩,⟨(R u113 Z2550 113),Z6950,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z292,Z3810,Z292,Z292⟩,⟨(R Z1144 u88 88),(R Z5123 u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1833,(R Z5851 u124 124),Z1833,Z1833⟩,⟨Z2750,Z7239,Z2750,Z2750⟩⟩,⟨⟨Z484,(R Z4304 u124 124),Z484,Z484⟩,⟨Z1292,(R Z5248 u32 32),Z1292,Z1292⟩,⟨Z2026,Z6320,Z2026,Z2026⟩,⟨(R u49 Z2902 49),Z7535,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z776,Z4771,Z776,Z776⟩,⟨(R u92 Z1456 92),Z5420,(R u92 Z1456 92),(R u92 Z1456 92)⟩,⟨(R u107 Z2241 107),Z6718,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u64 Z3275 64),Z7791,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3375,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z899,Z4834,Z899,Z899⟩,⟨Z1497,Z5484,Z1497,Z1497⟩,⟨(R u109 Z2327 109),(R Z6800 u40 40),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z177,Z3632,Z177,Z177⟩,⟨Z1064,(R (R Z5018 u32 32) u124 124),Z1064,Z1064⟩,⟨Z1608,(R Z5684 u124 124),Z1608,Z1608⟩,⟨(R u113 Z2613 113),Z7012,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z334,Z3861,Z334,Z334⟩,⟨Z1167,(R Z5161 u78 78),Z1167,Z1167⟩,⟨Z1883,Z5996,Z1883,Z1883⟩,⟨Z2801,Z7406,Z2801,Z2801⟩⟩,⟨⟨(R u107 Z545 107),(R Z4502 u124 124),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1333 u28 28),(R Z5301 u126 126),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R Z2096 u112 112),Z6406,(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨(R Z2997 u126 126),Z7600,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3488,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z932,(R Z4898 u124 124),Z932,Z932⟩,⟨Z1519,(R Z5530 u126 126),Z1519,Z1519⟩,⟨(R u113 Z2506 113),(R Z6857 u40 40),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3683,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1096 24),(R Z5062 u78 78),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u92 Z1652 92),(R Z5741 u126 126),(R u92 Z1652 92),(R u92 Z1652 92)⟩,⟨Z2664,Z7119,Z2664,Z2664⟩⟩,⟨⟨(R u24 Z359 24),(R Z4112 u124 124),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u24 Z1202 24),(R (R Z5191 u78 78) u124 124),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R (R Z1965 u40 40) u46 46),Z6068,(R (R Z1965 u40 40) u46 46),(R (R Z1965 u40 40) u46 46)⟩,⟨Z2833,Z7454,Z2833,Z2833⟩⟩,⟨⟨(R u92 Z607 92),(R Z4688 u126 126),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1351,Z5327,Z1351,Z1351⟩,⟨Z2193,Z6516,Z2193,Z2193⟩,⟨(R u45 Z3121 45),Z7703,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3524,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z980,Z4921,Z980,Z980⟩,⟨Z1547,(R Z5595 u124 124),Z1547,Z1547⟩,⟨Z2522,(R Z6911 u40 40),Z2522,Z2522⟩⟩,⟨⟨Z263,Z3756,Z263,Z263⟩,⟨Z1126,(R (R Z5092 u32 32) u78 78),Z1126,Z1126⟩,⟨Z1778,(R (R Z5783 u32 32) u124 124),Z1778,Z1778⟩,⟨(R u113 Z2708 113),Z7197,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4190,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1255,Z5224,Z1255,Z1255⟩,⟨Z1990,Z6198,Z1990,Z1990⟩,⟨(R u64 (R u24 Z2855 24) 64),Z7496,(R u64 (R u24 Z2855 24) 64),(R u64 (R u24 Z2855 24) 64)⟩⟩,⟨⟨Z688,(R Z4755 u78 78),Z688,Z688⟩,⟨(R u92 Z1395 92),(R Z5381 u32 32),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u107 Z2228 107),Z6624,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3250,(R Z7776 u40 40),Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3579,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1005,(R Z4964 u126 126),Z1005,Z1005⟩,⟨Z1589,(R Z5635 u124 124),Z1589,Z1589⟩,⟨(R u113 Z2554 113),Z6962,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3816,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u24 Z1149 24),(R Z5127 u78 78),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1847,(R Z5861 u124 124),Z1847,Z1847⟩,⟨Z2759,Z7258,Z2759,Z2759⟩⟩,⟨⟨Z495,Z4337,Z495,Z495⟩,⟨Z1302,Z5264,Z1302,Z1302⟩,⟨Z2041,Z6332,Z2041,Z2041⟩,⟨(R u113 Z2930 113),Z7542,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u48 (R u16 Z786 16) 48),Z4783,(R u48 (R u16 Z786 16) 48),(R u48 (R u16 Z786 16) 48)⟩,⟨(R (R u92 Z1463 92) u124 124),(R Z5433 u32 32),(R (R u92 Z1463 92) u124 124),(R (R u92 Z1463 92) u124 124)⟩,⟨(R u45 Z2309 45),Z6727,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3318,Z7844,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3382,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z907,(R Z4857 u126 126),Z907,Z907⟩,⟨Z1501,(R Z5504 u126 126),Z1501,Z1501⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6814,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z183,Z3639,Z183,Z183⟩,⟨Z1071,(R Z5034 u126 126),Z1071,Z1071⟩,⟨Z1612,(R Z5702 u124 124),Z1612,Z1612⟩,⟨Z2626,Z7032,Z2626,Z2626⟩⟩,⟨⟨Z341,Z3875,Z341,Z341⟩,⟨Z1188,(R (R Z5169 u78 78) u124 124),Z1188,Z1188⟩,⟨Z1887,(R Z6008 u40 40),Z1887,Z1887⟩,⟨Z2811,Z7414,Z2811,Z2811⟩⟩,⟨⟨(R u107 Z554 107),(R Z4516 u32 32),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u92 Z1337 92),(R (R Z5310 u124 124) u126 126),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R Z2101 u112 112),Z6420,(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨(R u43 Z3009 43),Z7607,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3495,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z941,(R Z4903 u126 126),Z941,Z941⟩,⟨Z1527,Z5541,Z1527,Z1527⟩,⟨(R u113 Z2510 113),(R Z6871 u40 40),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3708,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1100,(R (R Z5071 u78 78) u126 126),Z1100,Z1100⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5751 u124 124),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2673,Z7140,Z2673,Z2673⟩⟩,⟨⟨(R u24 (R u16 Z370 16) 24),(R Z4126 u78 78),(R u24 (R u16 Z370 16) 24),(R u24 (R u16 Z370 16) 24)⟩,⟨(R u24 Z1208 24),Z5197,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z1975,Z6112,Z1975,Z1975⟩,⟨Z2837,Z7458,Z2837,Z2837⟩⟩,⟨⟨(R u45 Z628 45),(R Z4728 u124 124),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1371,(R Z5338 u126 126),Z1371,Z1371⟩,⟨Z2200,(R Z6580 u40 40),Z2200,Z2200⟩,⟨(R u109 Z3150 109),Z7710,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3547,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z985,(R Z4927 u32 32),Z985,Z985⟩,⟨(R Z1567 u126 126),(R Z5606 u126 126),(R Z1567 u126 126),(R Z1567 u126 126)⟩,⟨(R u49 Z2526 49),Z6935,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z270,Z3769,Z270,Z270⟩,⟨Z1130,(R Z5103 u78 78),Z1130,Z1130⟩,⟨Z1782,(R (R Z5787 u32 32) u124 124),Z1782,Z1782⟩,⟨(R u113 Z2718 113),Z7206,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4244 u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1275,Z5234,Z1275,Z1275⟩,⟨Z1994,Z6220,Z1994,Z1994⟩,⟨Z2872,(R Z7516 u40 40),Z2872,Z2872⟩⟩,⟨⟨(R Z750 u47 47),(R Z4760 u78 78),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u92 Z1440 92),(R Z5405 u124 124),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u107 Z2233 107),Z6676,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z3260 u128 128),Z7780,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨Z139,Z3595,Z139,Z139⟩,⟨Z1019,(R Z4976 u124 124),Z1019,Z1019⟩,⟨(R Z1593 u32 32),(R Z5648 u126 126),(R Z1593 u32 32),(R Z1593 u32 32)⟩,⟨(R u113 Z2558 113),Z6967,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z304,Z3821,Z304,Z304⟩,⟨(R u24 Z1153 24),(R (R Z5135 u78 78) u124 124),(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨Z1866,(R Z5871 u126 126),Z1866,Z1866⟩,⟨Z2770,Z7263,Z2770,Z2770⟩⟩,⟨⟨Z505,(R Z4358 u124 124),Z505,Z505⟩,⟨Z1307,(R Z5269 u32 32),Z1307,Z1307⟩,⟨Z2047,Z6344,Z2047,Z2047⟩,⟨Z2946,Z7557,Z2946,Z2946⟩⟩,⟨⟨(R u48 (R u16 Z795 16) 48),(R Z4797 u126 126),(R u48 (R u16 Z795 16) 48),(R u48 (R u16 Z795 16) 48)⟩,⟨Z1467,(R Z5440 u124 124),Z1467,Z1467⟩,⟨(R u109 Z2314 109),Z6753,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3324⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3418,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z922,(R (R Z4866 u32 32) u126 126),Z922,Z922⟩,⟨Z1509,Z5510,Z1509,Z1509⟩,⟨(R u49 Z2491 49),Z6837,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z187,Z3656,Z187,Z187⟩,⟨Z1082,(R Z5051 u124 124),Z1082,Z1082⟩,⟨Z1616,(R Z5707 u126 126),Z1616,Z1616⟩,⟨Z2647,Z7073,Z2647,Z2647⟩⟩,⟨⟨Z347,Z3883,Z347,Z347⟩,⟨Z1192,(R (R Z5175 u78 78) u124 124),Z1192,Z1192⟩,⟨(R u45 Z1904 45),Z6024,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2818,Z7419,Z2818,Z2818⟩⟩,⟨⟨Z559,(R Z4548 u126 126),Z559,Z559⟩,⟨Z1342,Z5314,Z1342,Z1342⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6432,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u107 Z3042 107),Z7623,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3501,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z959,(R Z4908 u78 78),Z959,Z959⟩,⟨Z1537,(R Z5550 u32 32),Z1537,Z1537⟩,⟨(R u113 Z2514 113),Z6886,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3715,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1105,(R Z5075 u78 78),Z1105,Z1105⟩,⟨Z1754,(R (R Z5759 u32 32) u126 126),Z1754,Z1754⟩,⟨(R Z2678 u124 124),Z7147,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z392,(R Z4144 u78 78),Z392,Z392⟩,⟨(R u24 Z1220 24),(R Z5206 u126 126),(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨Z1982,Z6134,Z1982,Z1982⟩,⟨Z2841,(R Z7474 u40 40),Z2841,Z2841⟩⟩,⟨⟨(R u109 Z660 109),Z4735,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R Z1383 u28 28),Z5348,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2204,Z6586,Z2204,Z2204⟩,⟨(R u64 Z3171 64),Z7724,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3557,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z990 24),(R Z4934 u124 124),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R (R Z1571 u78 78) u126 126),(R Z5613 u32 32),(R (R Z1571 u78 78) u126 126),(R (R Z1571 u78 78) u126 126)⟩,⟨(R u49 Z2530 49),Z6941,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z277,Z3794,Z277,Z277⟩,⟨Z1140,(R (R Z5113 u78 78) u126 126),Z1140,Z1140⟩,⟨(R u107 Z1818 107),(R Z5836 u124 124),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2726 113),Z7218,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z472,Z4254,Z472,Z472⟩,⟨Z1280,(R Z5244 u124 124),Z1280,Z1280⟩,⟨(R (R Z2017 u40 40) u47 47),Z6300,(R (R Z2017 u40 40) u47 47),(R (R Z2017 u40 40) u47 47)⟩,⟨(R (R Z2890 u88 88) u128 128),Z7531,(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4767 u78 78),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u92 Z1447 92),(R (R Z5415 u124 124) u126 126),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u107 Z2237 107),Z6696,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u64 Z3265 64),(R Z7785 u40 40),(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨Z164,Z3601,Z164,Z164⟩,⟨(R u92 Z1029 92),(R Z4992 u32 32),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1600,(R Z5653 u32 32),Z1600,Z1600⟩,⟨(R u49 Z2579 49),Z6988,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z321,Z3830,Z321,Z321⟩,⟨(R u24 Z1157 24),(R (R Z5145 u78 78) u124 124),(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨Z1874,Z5964,Z1874,Z1874⟩,⟨(R Z2781 u126 126),(R Z7281 u40 40),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z509,(R Z4412 u124 124),Z509,Z509⟩,⟨Z1315,(R (R Z5275 u32 32) u126 126),Z1315,Z1315⟩,⟨Z2079,Z6366,Z2079,Z2079⟩,⟨Z2965,Z7579,Z2965,Z2965⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4809,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1475,(R Z5452 u126 126),Z1475,Z1475⟩,⟨(R u109 Z2319 109),Z6779,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3337⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35611 ok35611)
