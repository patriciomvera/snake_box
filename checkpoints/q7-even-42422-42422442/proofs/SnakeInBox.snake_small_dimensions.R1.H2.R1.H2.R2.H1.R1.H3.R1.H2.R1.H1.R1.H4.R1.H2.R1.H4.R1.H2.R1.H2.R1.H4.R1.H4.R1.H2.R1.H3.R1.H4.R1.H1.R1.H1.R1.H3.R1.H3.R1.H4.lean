import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s25211 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359063) (lf 90117) (lf 90117)) (node (lf 31338833174565) (lf 9371810764144247308312) (lf 31338833174565) (lf 31338833174565)) (node (lf 69823350956079) (lf 1004399484933111844) (lf 69823350956079) (lf 69823350956079)) (node (lf 1843423) (lf 6789194542823244169252) (lf 1843423) (lf 1843423))) (node (node (lf 110512261111943) (lf 864780748853870616) (lf 110512261111943) (lf 110512261111943)) (node (lf 59926403964965) (lf 954849990474891294) (lf 59926403964965) (lf 59926403964965)) (node (lf 8412670172895966150788) (lf 7674593206973476683784) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 128108474212521) (lf 1153019372550635562) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 26939175854093) (lf 112163273277516) (lf 26939175854093) (lf 26939175854093)) (node (lf 8781505959783715651726) (lf 954857687056285740) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100949364644900102929465414) (lf 936838887815544844) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1657385142991847472) (lf 8707800052675719594040) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 7969822186296669536392) (lf 7527136352371890192400) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 135802505339063) (lf 927851482723237960) (lf 135802505339063) (lf 135802505339063)) (node (lf 974919) (lf 8707601871202370748430) (lf 974919) (lf 974919)) (lf 3211529))) (node (node (node (lf 1597579) (lf 3342691) (lf 1597579) (lf 1597579)) (node (lf 57728186064937) (lf 954846692208443416) (lf 57728186064937) (lf 57728186064937)) (node (lf 12819292319) (lf 140752455024682) (lf 12819292319) (lf 12819292319)) (node (lf 1876163) (lf 7010609514903689986084) (lf 1876163) (lf 1876163))) (node (node (lf 2885804043) (lf 918841536971112478) (lf 2885804043) (lf 2885804043)) (node (lf 103915460059301) (lf 819747499211669544) (lf 103915460059301) (lf 103915460059301)) (node (lf 99135754527527676485861384) (lf 7674647250169005228040) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040943819) (lf 1153019372953288752) (lf 16040943819) (lf 16040943819))) (node (node (lf 97316511015049) (lf 13087244408) (lf 97316511015049) (lf 97316511015049)) (node (lf 97318524526761) (lf 8265096203806836424750) (lf 97318524526761) (lf 97318524526761)) (node (lf 44535523156041) (lf 1062942977795899404) (lf 44535523156041) (lf 44535523156041)) (node (lf 17114783987) (lf 8707908141265799938108) (lf 17114783987) (lf 17114783987))) (node (node (lf 122058542669974) (lf 1008885489422041104) (lf 122058542669974) (lf 122058542669974)) (node (lf 8120639543) (lf 1144026463994871884) (lf 8120639543) (lf 8120639543)) (node (lf 9076798002143725928598) (lf 1153022669206519822) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3178789))) (node (node (node (lf 11074084997) (lf 3375481) (lf 11074084997) (lf 11074084997)) (node (lf 128105521160357) (lf 756691607138664478) (lf 128105521160357) (lf 128105521160357)) (node (lf 4362575921) (lf 140752455336016) (lf 4362575921) (lf 4362575921)) (node (lf 7047258149) (lf 1153035864822644772) (lf 7047258149) (lf 7047258149))) (node (node (lf 43433863667727) (lf 107213927415852) (lf 43433863667727) (lf 43433863667727)) (node (lf 34637904994343) (lf 1008898683830009896) (lf 34637904994343) (lf 34637904994343)) (node (lf 7969930299079227113608) (lf 8707745983091911983112) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1067481769849749676) (lf 7674728336952530599984) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 14295408787) (lf 6420178585559972954128) (lf 14295408787) (lf 14295408787)) (node (lf 3691405331) (lf 8265096208204882935862) (lf 3691405331) (lf 3691405331)) (node (lf 114912858317001) (lf 882806686598234124) (lf 114912858317001) (lf 114912858317001)) (node (lf 2089087) (lf 8781695121958818873412) (lf 2089087) (lf 2089087))) (node (node (lf 417827) (lf 711652312329994264) (lf 417827) (lf 417827)) (node (lf 106115288604825) (lf 1144037459111149664) (lf 106115288604825) (lf 106115288604825)) (node (lf 680011) (lf 6567833605142233874452) (lf 680011) (lf 680011)) (lf 3244337))) (node (node (node (lf 13355835527) (lf 3539327) (lf 13355835527) (lf 13355835527)) (node (lf 10994736874783114616866) (lf 7379562407478526738462) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 1614019) (lf 8559928836122088685576) (lf 1614019) (lf 1614019)) (node (lf 7449927719) (lf 8707691956389057855526) (lf 7449927719) (lf 7449927719))) (node (node (lf 96217938911371) (lf 927848738507571264) (lf 96217938911371) (lf 96217938911371)) (node (lf 105015240155303) (lf 864785694508711980) (lf 105015240155303) (lf 105015240155303)) (node (lf 59928820162573) (lf 936826793187459084) (lf 59928820162573) (lf 59928820162573)) (node (lf 1144045712696983726) (lf 7231952437086679138354) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 6715326495144419672198) (lf 756683910288834576) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4093943829) (lf 927847084676726848) (lf 4093943829) (lf 4093943829)) (node (lf 1745107) (lf 140750642249740) (lf 1745107) (lf 1745107)) (lf 141304358772929)) (node (node (lf 30239724199943) (lf 7527055291976643887128) (lf 30239724199943) (lf 30239724199943)) (node (lf 137451705614506) (lf 116011630624780) (lf 137451705614506) (lf 137451705614506)) (node (lf 6510321749) (lf 6789149506826970382372) (lf 6510321749) (lf 6510321749)) (lf 3424585)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391835) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26940786663433) (lf 900803496411463704) (lf 26940786663433) (lf 26940786663433)) (node (lf 69823216672799) (lf 950352991003951142) (lf 69823216672799) (lf 69823216672799)) (node (lf 1843297) (lf 8560081973902582349860) (lf 1843297) (lf 1843297))) (node (node (lf 110511187435657) (lf 89620399194136) (lf 110511187435657) (lf 110511187435657)) (node (lf 33538393350181) (lf 9371954882630858309662) (lf 33538393350181) (lf 33538393350181)) (node (lf 13490512007) (lf 6789167505832317108232) (lf 13490512007) (lf 13490512007)) (node (lf 1049465172316979368) (lf 8707691958588081111082) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 44531361898505) (lf 113262784905294) (lf 44531361898505) (lf 44531361898505)) (node (lf 35737416622125) (lf 94566322470956) (lf 35737416622125) (lf 35737416622125)) (node (lf 131405666967755) (lf 140748494503948) (lf 131405666967755) (lf 131405666967755)) (node (lf 16577880243) (lf 8781713129760258621496) (lf 16577880243) (lf 16577880243))) (node (node (lf 1540244) (lf 7527172381168909221904) (lf 1540244) (lf 1540244)) (node (lf 135801968418983) (lf 1008916276016054344) (lf 135801968418983) (lf 135801968418983)) (node (lf 1777875) (lf 6494019603950962294798) (lf 1777875) (lf 1777875)) (lf 3178765))) (node (node (node (lf 1089541) (lf 3342697) (lf 1089541) (lf 1089541)) (node (lf 101716168335525) (lf 9371954879332323426328) (lf 101716168335525) (lf 101716168335525)) (node (lf 17114325151) (lf 140751649767472) (lf 17114325151) (lf 17114325151)) (node (lf 1892547) (lf 8707709969688055742500) (lf 1892547) (lf 1892547))) (node (node (lf 111062084075659) (lf 1008895937332641822) (lf 111062084075659) (lf 111062084075659)) (node (lf 130304812916909) (lf 7822320299542938452008) (lf 130304812916909) (lf 130304812916909)) (node (lf 114912455614601) (lf 7674674271766769500168) (lf 114912455614601) (lf 114912455614601)) (node (lf 1941613) (lf 8560118009296671146032) (lf 1941613) (lf 1941613))) (node (node (lf 96766755192968) (lf 6198790635077291409424) (lf 96766755192968) (lf 96766755192968)) (node (lf 97318524493969) (lf 1008901982364893230) (lf 97318524493969) (lf 97318524493969)) (node (lf 5436465225) (lf 846773490995822604) (lf 5436465225) (lf 5436465225)) (node (lf 1144050111280365750) (lf 1153051259596275772) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 4362330137) (lf 1143993478646005776) (lf 4362330137) (lf 4362330137)) (node (lf 66524279136281) (lf 1008919574550937678) (lf 66524279136281) (lf 66524279136281)) (node (lf 6510288969) (lf 1153025967741452302) (lf 6510288969) (lf 6510288969)) (lf 3326245))) (node (node (node (lf 13221798021) (lf 3506553) (lf 13221798021) (lf 13221798021)) (node (lf 128104984289417) (lf 7527046288075924013086) (lf 128104984289417) (lf 128104984289417)) (node (lf 141300197744829) (lf 792708304429219848) (lf 141300197744829) (lf 141300197744829)) (node (lf 827461) (lf 1153051257985663012) (lf 827461) (lf 827461))) (node (node (lf 81605370723245044590043146) (lf 900827139535339566) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 34637770743847) (lf 7379481350381815316524) (lf 34637770743847) (lf 34637770743847)) (node (lf 8560262142083443753096) (lf 8781587002582412951560) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 8523735087) (lf 1153029268558086192) (lf 8523735087) (lf 8523735087))) (node (node (lf 954846693886673028) (lf 7822131135164449013776) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 16308920467) (lf 1008906380411404342) (lf 16308920467) (lf 16308920467)) (node (lf 114912858284177) (lf 140749836845068) (lf 114912858284177) (lf 114912858284177)) (node (lf 14093884494345342271550) (lf 1153052359644790852) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1466531) (lf 7527028270378879615000) (lf 1466531) (lf 1466531)) (node (lf 864792845495894168) (lf 950356287525617672) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 104576584825608356753915930) (lf 6936777493816350752788) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3195197))) (node (node (node (lf 1122313) (lf 783715955024183312) (lf 1122313) (lf 1122313)) (node (lf 11745468587) (lf 8265006123018195828766) (lf 11745468587) (lf 11745468587)) (node (lf 46734412161093) (lf 6789140484234552836104) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638257831) (lf 1153024869840420902) (lf 15638257831) (lf 15638257831))) (node (node (lf 113810124955783) (lf 1008913531800387648) (lf 113810124955783) (lf 113810124955783)) (node (lf 131404458762415) (lf 7822320301741961707564) (lf 131404458762415) (lf 131404458762415)) (node (lf 130306155323595) (lf 792714901499052044) (lf 130306155323595) (lf 130306155323595)) (node (lf 7449976937) (lf 1153024870645727282) (lf 7449976937) (lf 7449976937))) (node (node (lf 3825410057) (lf 7379472327789397770256) (lf 3825410057) (lf 3825410057)) (node (lf 1499191) (lf 1008911877701107776) (lf 1499191) (lf 1499191)) (node (lf 1744981) (lf 1062977062656868364) (lf 1744981) (lf 1744981)) (lf 141304291655872)) (node (node (lf 88859811120682653817520134) (lf 7379517368183718068248) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 68723839311917) (lf 950352989393338382) (lf 68723839311917) (lf 68723839311917)) (node (lf 8389369941) (lf 7674593222366639472676) (lf 8389369941) (lf 8389369941)) (lf 3457357)))) (node (node (node (node (lf 1335429) (lf 3440993) (lf 1335429) (lf 1335429)) (node (lf 57727112241161) (lf 918817894920978456) (lf 57727112241161) (lf 57727112241161)) (node (lf 12953575583) (lf 950362886877184042) (lf 12953575583) (lf 12953575583)) (node (lf 1153045214564942040) (lf 6936777502612443775012) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 7379382255801213173892) (lf 1144003925751349272) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 59927477755949) (lf 774711502937882664) (lf 59927477755949) (lf 59927477755949)) (node (lf 1646665) (lf 6789194527430081380360) (lf 1646665) (lf 1646665)) (node (lf 7449976939) (lf 8707718980185845383210) (lf 7449976939) (lf 7449976939))) (node (node (lf 26939175837705) (lf 116561319755860) (lf 26939175837705) (lf 26939175837705)) (node (lf 4362477615) (lf 8265006131814288850990) (lf 4362477615) (lf 4362477615)) (node (lf 131405532717199) (lf 1044926379994693644) (lf 131405532717199) (lf 131405532717199)) (node (lf 8389599317) (lf 1153025970828460092) (lf 8389599317) (lf 8389599317))) (node (node (lf 14765490324) (lf 9371846788543219826704) (lf 14765490324) (lf 14765490324)) (node (lf 9076653869361651925158) (lf 954875279242330188) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777815) (lf 7010555459613533536270) (lf 1777815) (lf 1777815)) (lf 3326221))) (node (node (node (lf 4630585349) (lf 3342703) (lf 4630585349) (lf 4630585349)) (node (lf 97318121824393) (lf 6420223629252828135454) (lf 97318121824393) (lf 97318121824393)) (node (lf 9371810785588483047582) (lf 950367285863284792) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1925283) (lf 8707718976887310499876) (lf 1925283) (lf 1925283))) (node (node (lf 81000834017446539126980612) (lf 107212987924510) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1062952877965025450) (lf 8265060171711282511912) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 114912455598217) (lf 1153022668803866632) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315497005) (lf 7010609521500759752752) (lf 7315497005) (lf 7315497005))) (node (node (lf 114361021636744) (lf 7379382255796850196496) (lf 114361021636744) (lf 114361021636744)) (node (lf 106114751766673) (lf 8265006136212335362102) (lf 106114751766673) (lf 106114751766673)) (node (lf 5436448841) (lf 1044931877552914444) (lf 5436448841) (lf 5436448841)) (node (lf 8523849851) (lf 8707800055974254477374) (lf 8523849851) (lf 8523849851))) (node (node (lf 6510092319) (lf 6715326495137909162008) (lf 6510092319) (lf 6510092319)) (node (lf 3825541145) (lf 1144027563506499662) (lf 3825541145) (lf 3825541145)) (node (lf 5973286937) (lf 8781713106670514438158) (lf 5973286937) (lf 5973286937)) (lf 3309863))) (node (node (node (lf 2617319431) (lf 3391869) (lf 2617319431) (lf 2617319431)) (node (lf 8560081976655523119240) (lf 9371720695450234617886) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 106115557171377) (lf 936823494652559368) (lf 106115557171377) (lf 106115557171377)) (node (lf 15638241477) (lf 6789194543922755797030) (lf 15638241477) (lf 15638241477))) (node (node (lf 96216999387275) (lf 1008913530592428078) (lf 96216999387275) (lf 96216999387275)) (node (lf 61026049810447) (lf 8264925065921484406828) (lf 61026049810447) (lf 61026049810447)) (node (lf 13893214411) (lf 8781713103371979554824) (lf 13893214411) (lf 13893214411)) (node (lf 140203773485263) (lf 1153035865627951152) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10268893331) (lf 9371657637358869921808) (lf 10268893331) (lf 10268893331)) (node (lf 4094058533) (lf 8265042170506912530496) (lf 4094058533) (lf 4094058533)) (node (lf 123709085556881) (lf 1044938474622779404) (lf 123709085556881) (lf 123709085556881)) (node (lf 141304358953199) (lf 8781713142954398154832) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 95119098552453) (lf 756688308603781144) (lf 95119098552453) (lf 95119098552453)) (node (lf 12685041835) (lf 950373879711924232) (lf 12685041835) (lf 12685041835)) (node (lf 2056413) (lf 7231952420594004721684) (lf 2056413) (lf 2056413)) (lf 3522881))) (node (node (node (lf 40134926082057) (lf 89619862323216) (lf 40134926082057) (lf 40134926082057)) (node (lf 8633859947400709554314) (lf 900806795214782494) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 97926681115943859833552900) (lf 8560027915313891016712) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15503777959) (lf 1153049059096592422) (lf 15503777959) (lf 15503777959))) (node (node (lf 7600770206283894702214) (lf 107215269625920) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 105015105904783) (lf 7822338316140471222316) (lf 105015105904783) (lf 105015105904783)) (node (lf 130306960662733) (lf 140747420631052) (lf 130306960662733) (lf 130306960662733)) (node (lf 7449944113) (lf 1153052358436831282) (lf 7449944113) (lf 7449944113))) (node (node (lf 101715094462601) (lf 774698309066784784) (lf 101715094462601) (lf 101715094462601)) (node (lf 93696104730989123407855638) (lf 1144019866925072448) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 990910679573217476) (lf 140753461166092) (lf 990910679573217476) (lf 990910679573217476)) (lf 3195139)) (node (node (lf 100616656707719) (lf 819738703387082776) (lf 100616656707719) (lf 100616656707719)) (node (lf 1581245) (lf 950356288330924052) (lf 1581245) (lf 1581245)) (node (lf 1843421) (lf 1153012775078117412) (lf 1843421) (lf 1843421)) (lf 3457359)))) (node (node (node (node (lf 1335431) (lf 3162467) (lf 1335431) (lf 1335431)) (node (lf 31338833158153) (lf 927825094175735832) (lf 31338833158153) (lf 31338833158153)) (node (lf 140200686117047) (lf 1044951123436044330) (lf 140200686117047) (lf 140200686117047)) (node (lf 106994141370981130044981282) (lf 8560118002699601379364) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7379454317793767399556) (lf 819744752982736926) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 59926403915789) (lf 8264925063722461151272) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729796874249) (lf 7674638242969750470664) (lf 57729796874249) (lf 57729796874249)) (node (lf 16846266603) (lf 1153049059365027882) (lf 16846266603) (lf 16846266603))) (node (node (lf 44533509398541) (lf 123158389522528) (lf 44533509398541) (lf 44533509398541)) (node (lf 4362477609) (lf 900815591307804718) (lf 4362477609) (lf 4362477609)) (node (lf 8781650092566125297806) (lf 828755793682972684) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2023543) (lf 8560226102284798001212) (lf 2023543) (lf 2023543))) (node (node (lf 4228112411) (lf 8265069165716397735952) (lf 4228112411) (lf 4228112411)) (node (lf 1515577) (lf 1008918475039309900) (lf 1515577) (lf 1515577)) (node (lf 1827015) (lf 1153018271159943182) (lf 1827015) (lf 1827015)) (lf 3293455))) (node (node (node (lf 2483200005) (lf 3457393) (lf 2483200005) (lf 2483200005)) (node (lf 101716705222821) (lf 7527028273677414498334) (lf 101716705222821) (lf 101716705222821)) (node (lf 35738356228145) (lf 140751649865788) (lf 35738356228145) (lf 35738356228145)) (node (lf 1876069) (lf 8781532974780047196196) (lf 1876069) (lf 1876069))) (node (node (lf 1171471) (lf 107213658980392) (lf 1171471) (lf 1171471)) (node (lf 26941189349415) (lf 8265096200508301541416) (lf 26941189349415) (lf 26941189349415)) (node (lf 128107668971721) (lf 1153024867827154952) (lf 128107668971721) (lf 128107668971721)) (node (lf 130307833233612) (lf 8707709976285125509168) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 945853788350218387) (lf 684626316250775568) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 864788446912544912) (lf 8265042165009354391606) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6510223433) (lf 828760191729549324) (lf 6510223433) (lf 6510223433)) (node (lf 2056435) (lf 1153052359242137662) (lf 2056435) (lf 2056435))) (node (node (lf 6510092305) (lf 7600770210677578252312) (lf 6510092305) (lf 6510092305)) (node (lf 66524279021593) (lf 116556555026516) (lf 66524279021593) (lf 66524279021593)) (node (lf 14564368537) (lf 1153011674492731412) (lf 14564368537) (lf 14564368537)) (lf 3309867))) (node (node (node (lf 11208302727) (lf 3383707) (lf 11208302727) (lf 11208302727)) (node (lf 1400875) (lf 783713204634501150) (lf 1400875) (lf 1400875)) (node (lf 1153027620231151800) (lf 6493893499862860808200) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15369543845) (lf 1153018272770555942) (lf 15369543845) (lf 15369543845))) (node (node (lf 113809185431687) (lf 1144009973803499566) (lf 113809185431687) (lf 113809185431687)) (node (lf 97318524510375) (lf 7527091331768779194412) (lf 97318524510375) (lf 97318524510375)) (node (lf 8634004080183119200394) (lf 792711602964119564) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 140203773452463) (lf 8781713125362212110384) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10671546515) (lf 7379454313390888255504) (lf 10671546515) (lf 10671546515)) (node (lf 4094107685) (lf 918839885153534016) (lf 4094107685) (lf 4094107685)) (node (lf 1008921229322190992) (lf 936853181466918924) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 9445881521099733975230) (lf 1153051262549065832) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 8412490009117514285188) (lf 8264916047727113371672) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 104466222563498) (lf 116009885581324) (lf 104466222563498) (lf 104466222563498)) (node (lf 2056403) (lf 1153024868632461332) (lf 2056403) (lf 2056403)) (lf 3227973))) (node (node (node (lf 84122371432583) (lf 734173610880778264) (lf 84122371432583) (lf 84122371432583)) (node (lf 26941055131661) (lf 918821193724297246) (lf 26941055131661) (lf 26941055131661)) (node (lf 8412670172896167502018) (lf 6272640657369000624136) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047028777) (lf 6936768498711723900970) (lf 7047028777) (lf 7047028777))) (node (node (lf 7600842271574514024582) (lf 1144024267454660680) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 131404458746023) (lf 9371864818334892130348) (lf 131404458746023) (lf 131404458746023)) (node (lf 1062970472298815690) (lf 828752495148040204) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 7315529777) (lf 1153024871048380472) (lf 7315529777) (lf 7315529777))) (node (node (lf 119309428007049) (lf 783705508321542160) (lf 119309428007049) (lf 119309428007049)) (node (lf 101717107957927) (lf 918844283200045128) (lf 101717107957927) (lf 101717107957927)) (node (lf 990909030104334484) (lf 6936714440123032567822) (lf 990909030104334484) (lf 990909030104334484)) (lf 3350935)) (node (node (lf 8486322021408760414342) (lf 7822284261949826400280) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 35738356211759) (lf 1062965520469164052) (lf 35738356211759) (lf 35738356211759)) (node (lf 794719) (lf 7010528450110397169700) (lf 794719) (lf 794719)) (lf 3391829))))) (node (node (node (node (node (lf 90119) (lf 3424599) (lf 90119) (lf 90119)) (node (lf 22542605918217) (lf 7527172385566955733016) (lf 22542605918217) (lf 22542605918217)) (node (lf 69823350956063) (lf 1062965521542905892) (lf 69823350956063) (lf 69823350956063)) (node (lf 1827023) (lf 6936768495413189017636) (lf 1827023) (lf 1827023))) (node (node (lf 84122371432581) (lf 878307490654584856) (lf 84122371432581) (lf 84122371432581)) (node (lf 33538124898317) (lf 954849990743326750) (lf 33538124898317) (lf 33538124898317)) (node (lf 1630279) (lf 8560036922513145774088) (lf 1630279) (lf 1630279)) (node (lf 128108541542600) (lf 6936804527508742930474) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 44531361898509) (lf 954876383787122766) (lf 44531361898509) (lf 44531361898509)) (node (lf 8781505959783715618958) (lf 954857687324721196) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100948774286038799349235726) (lf 1044925280483049484) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1657384043480219696) (lf 1153035866164822072) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 972878684850667656) (lf 8265006115321614434320) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 101717107859607) (lf 954873080219074632) (lf 101717107859607) (lf 101717107859607)) (node (lf 581655) (lf 8781388847497343172622) (lf 581655) (lf 581655)) (lf 3227913))) (node (node (node (lf 1335443) (lf 3178857) (lf 1335443) (lf 1335443)) (node (lf 57727649128457) (lf 9371900836136794882072) (lf 57727649128457) (lf 57727649128457)) (node (lf 17114325175) (lf 950357389721616432) (lf 17114325175) (lf 17114325175)) (node (lf 1876131) (lf 7231970443788607258660) (lf 1876131) (lf 1876131))) (node (node (lf 11476787339) (lf 927848736225869854) (lf 11476787339) (lf 11476787339)) (node (lf 130303739125925) (lf 8265006128515753967656) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912455614661) (lf 6936804508817045258248) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040943787) (lf 6936804530807277813808) (lf 16040943787) (lf 16040943787))) (node (node (lf 114908697059465) (lf 139648916504700) (lf 114908697059465) (lf 114908697059465)) (node (lf 106114751783085) (lf 954858786567913518) (lf 106114751783085) (lf 106114751783085)) (node (lf 53331750412365) (lf 140748897206284) (lf 53331750412365) (lf 53331750412365)) (node (lf 16577880247) (lf 8781695117560772362300) (lf 16577880247) (lf 16577880247))) (node (node (lf 122058542669966) (lf 1008885489690476560) (lf 122058542669966) (lf 122058542669966)) (node (lf 35737953558553) (lf 954876378753957966) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510288981) (lf 7674692289463813898254) (lf 6510288981) (lf 6510288981)) (lf 3195173))) (node (node (node (lf 13221568645) (lf 3424633) (lf 13221568645) (lf 13221568645)) (node (lf 128104447385737) (lf 9371702681051725103134) (lf 128104447385737) (lf 128104447385737)) (node (lf 4362543153) (lf 140753327775852) (lf 4362543153) (lf 4362543153)) (node (lf 893029) (lf 8707908128071660404772) (lf 893029) (lf 893029))) (node (node (lf 81604190059559036492267526) (lf 94568939749420) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 26941189316623) (lf 9371954888128416448552) (lf 26941189316623) (lf 26941189316623)) (node (lf 8560226109437932765320) (lf 1153029265873731592) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 130307430383788) (lf 8560172052492199690288) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 10268876933) (lf 7084261372214724771856) (lf 10268876933) (lf 10268876933)) (node (lf 7717969971) (lf 954863184614424630) (lf 7717969971) (lf 7717969971)) (node (lf 123709085573325) (lf 1044936275599491084) (lf 123709085573325) (lf 123709085573325)) (node (lf 14093884496544902529118) (lf 1153049061109858372) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1351843) (lf 9371657641756916432920) (lf 1351843) (lf 1351843)) (node (lf 105565532897448) (lf 139646433460344) (lf 105565532897448) (lf 105565532897448)) (node (lf 1007699) (lf 6789194534027151147028) (lf 1007699) (lf 1007699)) (lf 3309873))) (node (node (node (lf 11208417415) (lf 734170311808974864) (lf 11208417415) (lf 11208417415)) (node (lf 90068884478223274941366282) (lf 7527136360068471586846) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1630403) (lf 7674512142180183867400) (lf 1630403) (lf 1630403)) (node (lf 16040927463) (lf 1153022670817132582) (lf 16040927463) (lf 16040927463))) (node (node (lf 113810124955787) (lf 954868685058244672) (lf 113810124955787) (lf 113810124955787)) (node (lf 97318524477583) (lf 864785694777147436) (lf 97318524477583) (lf 97318524477583)) (node (lf 59928551661581) (lf 1062927584632881164) (lf 59928551661581) (lf 59928551661581)) (node (lf 1076488969238724782) (lf 8707691962986127622194) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1253401) (lf 756683910557270032) (lf 1253401) (lf 1253401)) (node (lf 499749) (lf 8265096213702441074752) (lf 499749) (lf 499749)) (node (lf 1728707) (lf 1044949469739221004) (lf 1728707) (lf 1728707)) (lf 17249059040)) (node (node (lf 88858040197222780681601030) (lf 783709906099617816) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1548349) (lf 129756532932620) (lf 1548349) (lf 1548349)) (node (lf 6510321741) (lf 6936723459416915230756) (lf 6510321741) (lf 6510321741)) (lf 3457353)))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 1106053) (lf 1106053)) (node (lf 57727649128487) (lf 900803496679899160) (lf 57727649128487) (lf 57727649128487)) (node (lf 69823216607263) (lf 950356289807319082) (lf 69823216607263) (lf 69823216607263)) (node (lf 12986944728738600517712) (lf 8707655926492527198244) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 110512261177481) (lf 107212585238552) (lf 110512261177481) (lf 110512261177481)) (node (lf 26941055082509) (lf 86869741076510) (lf 26941055082509) (lf 26941055082509)) (node (lf 15503843527) (lf 7010528434717234380808) (lf 15503843527) (lf 15503843527)) (node (lf 128108541313192) (lf 1153022671085568042) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 3288473615) (lf 1144027565989544014) (lf 3288473615) (lf 3288473615)) (node (lf 3288719405) (lf 1144008871808794668) (lf 3288719405) (lf 3288719405)) (node (lf 114912858300559) (lf 792724797103849484) (lf 114912858300559) (lf 114912858300559)) (node (lf 16846315699) (lf 1153051259327840312) (lf 16846315699) (lf 16846315699))) (node (node (lf 1802388) (lf 8265042144118633463824) (lf 1802388) (lf 1802388)) (node (lf 105015642742935) (lf 109959485259848) (lf 105015642742935) (lf 105015642742935)) (node (lf 1827033) (lf 6789167509130851991566) (lf 1827033) (lf 1827033)) (lf 3195149))) (node (node (node (lf 872488965) (lf 3178861) (lf 872488965) (lf 872488965)) (node (lf 92919941079177) (lf 83571206193176) (lf 92919941079177) (lf 92919941079177)) (node (lf 140200551833775) (lf 950367285460631602) (lf 140200551833775) (lf 140200551833775)) (node (lf 1892515) (lf 8781496945983028166692) (lf 1892515) (lf 1892515))) (node (node (lf 42334217707533) (lf 1008913529518686238) (lf 42334217707533) (lf 42334217707533)) (node (lf 130304812884133) (lf 8265042157312772997160) (lf 130304812884133) (lf 130304812884133)) (node (lf 128106595147913) (lf 8560117987306438590472) (lf 128106595147913) (lf 128106595147913)) (node (lf 8389501029) (lf 8707691961886615994416) (lf 8389501029) (lf 8389501029))) (node (node (lf 114358941237384) (lf 6420151563962208682000) (lf 114358941237384) (lf 114358941237384)) (node (lf 106114751783057) (lf 9371954891426951331886) (lf 106114751783057) (lf 106114751783057)) (node (lf 6510223439) (lf 855780690384781324) (lf 6510223439) (lf 6510223439)) (node (lf 8121032761) (lf 1153052359107919932) (lf 8121032761) (lf 8121032761))) (node (node (lf 6509813785) (lf 1143993478646038544) (lf 6509813785) (lf 6509813785)) (node (lf 4362543145) (lf 9371954909019137376334) (lf 4362543145) (lf 4362543145)) (node (lf 8120967257) (lf 1153029266276384782) (lf 8120967257) (lf 8120967257)) (lf 3162407))) (node (node (node (lf 882795696851320965) (lf 3187075) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 128105521160329) (lf 7600833264370896437278) (lf 128105521160329) (lf 128105521160329)) (node (lf 106115691389105) (lf 828737101985054728) (lf 106115691389105) (lf 106115691389105)) (node (lf 827429) (lf 1153052357497307172) (lf 827429) (lf 827429))) (node (node (lf 81605370723245044590043142) (lf 927848737299611694) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 25841409253391) (lf 7527055302971760164908) (lf 25841409253391) (lf 25841409253391)) (node (lf 1663051) (lf 1153035862943596552) (lf 1663051) (lf 1663051)) (node (lf 7449731119) (lf 8560226095687728234544) (lf 7449731119) (lf 7449731119))) (node (node (lf 1237015) (lf 8264852992934283558928) (lf 1237015) (lf 1237015)) (node (lf 1089971177395601554) (lf 9371954895824997842998) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 123709085573265) (lf 855787287454646284) (lf 123709085573265) (lf 123709085573265)) (node (lf 141304358985975) (lf 8707908152260916215888) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 1351717) (lf 7822176175558769311768) (lf 1351717) (lf 1351717)) (node (lf 105565532782744) (lf 950357387037261832) (lf 105565532782744) (lf 105565532782744)) (node (lf 1827037) (lf 8707664924895688933396) (lf 1827037) (lf 1827037)) (lf 3350935))) (node (node (node (lf 22541666230281) (lf 878297594512916496) (lf 22541666230281) (lf 22541666230281)) (node (lf 11611234443) (lf 864777997927317534) (lf 11611234443) (lf 11611234443)) (node (lf 42336097181701) (lf 6936714436824497684488) (lf 42336097181701) (lf 42336097181701)) (node (lf 16040911047) (lf 1153025969352065062) (lf 16040911047) (lf 16040911047))) (node (node (lf 113811198697607) (lf 105564055994432) (lf 113811198697607) (lf 113811198697607)) (node (lf 131403519221903) (lf 900814491527741484) (lf 131403519221903) (lf 131403519221903)) (node (lf 130305886871749) (lf 801722100888010764) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449976913) (lf 1153035865762168882) (lf 7449976913) (lf 7449976913))) (node (node (lf 84628054252196339615170568) (lf 7527046280379342618640) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 31339772796967) (lf 1008911877969543232) (lf 31339772796967) (lf 31339772796967)) (node (lf 5973385285) (lf 140753058463756) (lf 5973385285) (lf 5973385285)) (lf 141304291655872)) (node (node (lf 88859811120685952352403462) (lf 7527091320773662916632) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8389107757) (lf 950356287928270862) (lf 8389107757) (lf 8389107757)) (node (lf 8389369933) (lf 8560036937906308562980) (lf 8389369933) (lf 8389369933)) (lf 3359055)))) (node (node (node (node (lf 1597573) (lf 3473761) (lf 1597573) (lf 1597573)) (node (lf 31339370061861) (lf 918817895189413912) (lf 31339370061861) (lf 31339370061861)) (node (lf 17114341567) (lf 950363986388828202) (lf 17114341567) (lf 17114341567)) (node (lf 1153045214564942032) (lf 1153019372147982372) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 7379454313395251101828) (lf 1144021517937393688) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 59926672416781) (lf 774711503206318120) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729796874309) (lf 6936768480020026228744) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315742763) (lf 1153029268155433002) (lf 7315742763) (lf 7315742763))) (node (node (lf 44531361882121) (lf 116561319788628) (lf 44531361882121) (lf 44531361882121)) (node (lf 3288719377) (lf 864786794020339758) (lf 3288719377) (lf 3288719377)) (node (lf 131405532684431) (lf 1062940778772611084) (lf 131405532684431) (lf 131405532684431)) (node (lf 1024121) (lf 7674728343549600366652) (lf 1024121) (lf 1024121))) (node (node (lf 14765490324) (lf 7600977371862391160848) (lf 14765490324) (lf 14765490324)) (node (lf 9076626847213796245654) (lf 954875279510765644) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728711) (lf 7674638246268285353998) (lf 1728711) (lf 1728711)) (lf 3162383))) (node (node (node (lf 1409392645) (lf 3375473) (lf 1409392645) (lf 1409392645)) (node (lf 128104984289447) (lf 6715371534432717832222) (lf 128104984289447) (lf 128104984289447)) (node (lf 1581121) (lf 1044951124375568440) (lf 1581121) (lf 1581121)) (node (lf 1990851) (lf 1153025969217847332) (lf 1990851) (lf 1990851))) (node (node (lf 9887797121270329483274) (lf 1144003926154002462) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 1062952877763674276) (lf 918826691014000680) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 128107668906181) (lf 7231970428395444469768) (lf 128107668906181) (lf 128107668906181)) (node (lf 68726792233005) (lf 7231970450385677025328) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 3422724115) (lf 7526956208386795044880) (lf 3422724115) (lf 3422724115)) (node (lf 106114751733905) (lf 864791192066850870) (lf 106114751733905) (lf 106114751733905)) (node (lf 6510223437) (lf 1062946276330831884) (lf 6510223437) (lf 6510223437)) (node (lf 17114816755) (lf 1153049060707205182) (lf 17114816755) (lf 17114816755))) (node (node (lf 4362280977) (lf 7084261376612771282968) (lf 4362280977) (lf 4362280977)) (node (lf 8120639529) (lf 1008922872817385556) (lf 8120639529) (lf 8120639529)) (node (lf 8120901657) (lf 6567779561946705330196) (lf 8120901657) (lf 8120901657)) (lf 3162411))) (node (node (node (lf 2617368583) (lf 3416479) (lf 2617368583) (lf 2617368583)) (node (lf 8560118005452542083208) (lf 7600842271570151194654) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 141300197728433) (lf 1062924286097981448) (lf 141300197728433) (lf 141300197728433)) (node (lf 15638241445) (lf 7010555472807673069606) (lf 15638241445) (lf 15638241445))) (node (node (lf 113809185431691) (lf 107214061633582) (lf 113809185431691) (lf 113809185431691)) (node (lf 34637770711055) (lf 783720901215895596) (lf 34637770711055) (lf 34637770711055)) (node (lf 15772262603) (lf 1153051256106614792) (lf 15772262603) (lf 15772262603)) (node (lf 140203773485231) (lf 8707908134668730171440) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10671562903) (lf 6420223621556246741008) (lf 10671562903) (lf 10671562903)) (node (lf 499763) (lf 900825486644019264) (lf 499763) (lf 499763)) (node (lf 123709085524113) (lf 1062952873400696844) (lf 123709085524113) (lf 123709085524113)) (node (lf 141304358953151) (lf 1153051260938453072) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 125905692598437) (lf 9371702677753190219800) (lf 125905692598437) (lf 125905692598437)) (node (lf 16845873323) (lf 1004417075240370184) (lf 16845873323) (lf 16845873323)) (node (lf 1827019) (lf 8707691946493453205524) (lf 1827019) (lf 1827019)) (lf 3547567))) (node (node (node (lf 79790579942186610048679940) (lf 107212048367632) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1417261) (lf 9371846796239801221150) (lf 1417261) (lf 1417261)) (node (lf 125907840344261) (lf 8707601867903835865096) (lf 125907840344261) (lf 125907840344261)) (node (lf 1908841) (lf 8781713119864653971494) (lf 1908841) (lf 1908841))) (node (node (lf 7600842263877932630150) (lf 1144021520621748288) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 131404458746027) (lf 8265060173910305767468) (lf 131404458746027) (lf 131404458746027)) (node (lf 130306960629957) (lf 747687700647411724) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449747505) (lf 7010609525898806263864) (lf 7449747505) (lf 7449747505))) (node (node (lf 101715094446217) (lf 9371720687753653223440) (lf 101715094446217) (lf 101715094446217)) (node (lf 93696104703966975552176150) (lf 1144019866925105216) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 8117540287063797563540) (lf 6936642382528994508814) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3219847)) (node (node (lf 6715398561535624495238) (lf 7379562404179991855128) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1548461) (lf 950360686377500692) (lf 1548461) (lf 1548461)) (node (lf 14832804045) (lf 6494019616045590200356) (lf 14832804045) (lf 14832804045)) (lf 3490127)))) (node (node (node (node (lf 1597575) (lf 3195235) (lf 1597575) (lf 1597575)) (node (lf 57728185999397) (lf 927825094444171288) (lf 57728185999397) (lf 57728185999397)) (node (lf 106115691307167) (lf 1062965521945559082) (lf 106115691307167) (lf 106115691307167)) (node (lf 1892581) (lf 8707691955289546227748) (lf 1892581) (lf 1892581))) (node (node (lf 1138699) (lf 878301993499017246) (lf 1138699) (lf 1138699)) (node (lf 59927477723149) (lf 783718702192640040) (lf 59927477723149) (lf 59927477723149)) (node (lf 99135754527527676485877828) (lf 8560081958509419560968) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906726091) (lf 1153051258388316202) (lf 15906726091) (lf 15906726091))) (node (node (lf 3288473609) (lf 123156242071648) (lf 3288473609) (lf 3288473609)) (node (lf 3288670225) (lf 8265060175009817395246) (lf 3288670225) (lf 3288670225)) (node (lf 8781650092566125265038) (lf 846770192460890124) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8523817079) (lf 8707800054874742849596) (lf 8523817079) (lf 8523817079))) (node (node (lf 4228112399) (lf 927820696397660176) (lf 4228112399) (lf 4228112399)) (node (lf 4362543159) (lf 9371954907919625748556) (lf 4362543159) (lf 4362543159)) (node (lf 1826967) (lf 6936777490517815869454) (lf 1826967) (lf 1826967)) (lf 3473689))) (node (node (node (lf 4630683653) (lf 3482023) (lf 4630683653) (lf 4630683653)) (node (lf 97318121808009) (lf 7822176178857304195102) (lf 97318121808009) (lf 97318121808009)) (node (lf 4362592313) (lf 140752455172156) (lf 4362592313) (lf 4362592313)) (node (lf 7315726437) (lf 8560226089090658467876) (lf 7315726437) (lf 7315726437))) (node (node (lf 25840603766799) (lf 918828892922937388) (lf 25840603766799) (lf 25840603766799)) (node (lf 34637904994347) (lf 954855488033030184) (lf 34637904994347) (lf 34637904994347)) (node (lf 119311039013001) (lf 7674701293364533772296) (lf 119311039013001) (lf 119311039013001)) (node (lf 130307833233580) (lf 8781496952580097933360) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1220629) (lf 684626316519211024) (lf 1220629) (lf 1220629)) (node (lf 864788446912512144) (lf 900819989085880374) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 53331750363153) (lf 140749434142732) (lf 53331750363153) (lf 53331750363153)) (node (lf 2056427) (lf 8560226106682844512324) (lf 2056427) (lf 2056427))) (node (node (lf 303139) (lf 7822131139562495524888) (lf 303139) (lf 303139)) (node (lf 106115288719529) (lf 1144030862041350228) (lf 106115288719529) (lf 106115288719529)) (node (lf 15101272265) (lf 6494019607249497178132) (lf 15101272265) (lf 15101272265)) (lf 3326251))) (node (node (node (lf 13355786375) (lf 3441023) (lf 13355786375) (lf 13355786375)) (node (lf 25841543503883) (lf 783713204902936606) (lf 25841543503883) (lf 25841543503883)) (node (lf 1153027620231151792) (lf 6789041405042750504968) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1892455) (lf 6936804525309719674918) (lf 1892455) (lf 1892455))) (node (node (lf 96217938927759) (lf 1008906383028650038) (lf 96217938927759) (lf 96217938927759)) (node (lf 105015240155307) (lf 7600878308063751618604) (lf 105015240155307) (lf 105015240155307)) (node (lf 1679437) (lf 828740400519954444) (lf 1679437) (lf 1679437)) (node (lf 131407143362735) (lf 1153051258790969392) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 10671546503) (lf 7527028265980833103888) (lf 10671546503) (lf 10671546503)) (node (lf 499769) (lf 918839885421969472) (lf 499769) (lf 499769)) (node (lf 1008921229322158224) (lf 1062953972912341004) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 9445881521099197104318) (lf 1153052362060709992) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1026913085091496068) (lf 774702706844860440) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 137451705696434) (lf 116010288283660) (lf 137451705696434) (lf 137451705696434)) (node (lf 2056395) (lf 1153035863748902932) (lf 2056395) (lf 2056395)) (lf 3342661))) (node (node (node (lf 92918464454791) (lf 878288798956634136) (lf 92918464454791) (lf 92918464454791)) (node (lf 59926672416811) (lf 927828392710619166) (lf 59926672416811) (lf 59926672416811)) (node (lf 7822338331541218279556) (lf 6494001586253917896712) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 66527500509225) (lf 7674638261661448142890) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1187857) (lf 954875284275494988) (lf 1187857) (lf 1187857)) (node (lf 131403384938639) (lf 927836089292013612) (lf 131403384938639) (lf 131403384938639)) (node (lf 1062970472097464516) (lf 846766893925957644) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7047094321) (lf 8707746009480191049784) (lf 7047094321) (lf 7047094321))) (node (node (lf 828746454143238280) (lf 8264961079325340647440) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 101717107957911) (lf 918844283468480584) (lf 101717107957911) (lf 101717107957911)) (node (lf 729159) (lf 7010501416418004992014) (lf 729159) (lf 729159)) (lf 3482023)) (node (node (lf 8486322024707295297670) (lf 8265006119719660945432) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 35738356211743) (lf 140752454844436) (lf 35738356211743) (lf 35738356211743)) (node (lf 778319) (lf 8560054952304818077732) (lf 778319) (lf 778319)) (lf 3424597))))) (node (node (node (node (node (lf 548871) (lf 3473751) (lf 548871) (lf 548871)) (node (lf 57727112241189) (lf 7822320290746845429784) (lf 57727112241189) (lf 57727112241189)) (node (lf 34638307647519) (lf 140751649669156) (lf 34638307647519) (lf 34638307647519)) (node (lf 2089183) (lf 7231916400593078714404) (lf 2089183) (lf 2089183))) (node (node (lf 92918464454789) (lf 927848735823216664) (lf 92918464454789) (lf 92918464454789)) (node (lf 59927477723179) (lf 1008893186003435550) (lf 59927477723179) (lf 59927477723179)) (node (lf 5302198343) (lf 1153012773199069192) (lf 5302198343) (lf 5302198343)) (node (lf 128108541542568) (lf 7231952432688632627242) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 1140973577) (lf 1008919579315667022) (lf 1140973577) (lf 1140973577)) (node (lf 8781505959233624260750) (lf 1008900882584829996) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100949364644900102929465358) (lf 1062939679260966924) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1990771) (lf 8707908139066776682552) (lf 1990771) (lf 1990771))) (node (node (lf 972878684850651272) (lf 864770301345923088) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 135802102669479) (lf 954873080487510088) (lf 135802102669479) (lf 135802102669479)) (node (lf 974871) (lf 1153011674090078222) (lf 974871) (lf 974871)) (lf 3293449))) (node (node (node (lf 1597587) (lf 3211625) (lf 1597587) (lf 1597587)) (node (lf 57728185999369) (lf 1008889887468552216) (lf 57728185999369) (lf 57728185999369)) (node (lf 12819226783) (lf 950360688256548912) (lf 12819226783) (lf 12819226783)) (node (lf 1925351) (lf 7674692301558441803812) (lf 1925351) (lf 1925351))) (node (node (lf 13624270987) (lf 954852741804097566) (lf 13624270987) (lf 13624270987)) (node (lf 103915728511141) (lf 864783495485456424) (lf 103915728511141) (lf 103915728511141)) (node (lf 128106595147973) (lf 7010591485112017682440) (lf 128106595147973) (lf 128106595147973)) (node (lf 16846250155) (lf 7010591507102250238000) (lf 16846250155) (lf 16846250155))) (node (node (lf 114910844559503) (lf 139651063988348) (lf 114910844559503) (lf 114910844559503)) (node (lf 97318524526737) (lf 954858786836348974) (lf 97318524526737) (lf 97318524526737)) (node (lf 5436465229) (lf 801737494051029004) (lf 5436465229) (lf 5436465229)) (node (lf 17114783975) (lf 1153049060572987452) (lf 17114783975) (lf 17114783975))) (node (node (lf 999903581552427150) (lf 9371954874934276915216) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 66524816023607) (lf 954876379022393422) (lf 66524816023607) (lf 66524816023607)) (node (lf 5973385289) (lf 8707709957593427836942) (lf 5973385289) (lf 5973385289)) (lf 3227941))) (node (node (node (lf 11074183301) (lf 3449251) (lf 11074183301) (lf 11074183301)) (node (lf 101716705222793) (lf 6420241643651337650206) (lf 101716705222793) (lf 101716705222793)) (node (lf 11806208975238779568176) (lf 639585914816921608) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7315693637) (lf 1153049058962374692) (lf 7315693637) (lf 7315693637))) (node (node (lf 81605370651179753903570950) (lf 107213927448620) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 61026184060967) (lf 92367299215400) (lf 61026184060967) (lf 61026184060967)) (node (lf 8560262138234951729288) (lf 8560226073697495678984) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1957999) (lf 8707746005082144538672) (lf 1957999) (lf 1957999))) (node (node (lf 14295441557) (lf 7379409277394614468624) (lf 14295441557) (lf 14295441557)) (node (lf 12282388627) (lf 954863184882860086) (lf 12282388627) (lf 12282388627)) (node (lf 114912858316945) (lf 1062950674377408524) (lf 114912858316945) (lf 114912858316945)) (node (lf 14093884496544902398014) (lf 8781713136357328388164) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1368227) (lf 6420223625954293252120) (lf 1368227) (lf 1368227)) (node (lf 105565532897432) (lf 950340894362599432) (lf 105565532897432) (lf 105565532897432)) (node (lf 1007691) (lf 8707655917696434176020) (lf 1007691) (lf 1007691)) (lf 3359031))) (node (node (node (lf 13356032135) (lf 878285499884830736) (lf 13356032135) (lf 13356032135)) (node (lf 10994736873683535806474) (lf 7600923336363444011038) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1663171) (lf 6125057697579801018376) (lf 1663171) (lf 1663171)) (node (lf 16577798375) (lf 8560136018197622521894) (lf 16577798375) (lf 16577798375))) (node (node (lf 113811198697611) (lf 954870336271843392) (lf 113811198697611) (lf 113811198697611)) (node (lf 131403519221927) (lf 7527172396562072010796) (lf 131403519221927) (lf 131403519221927)) (node (lf 100344827939109294114947140) (lf 140747017928716) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1144045712696787118) (lf 1153022671622438962) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 1677893641) (lf 9371702673355143708688) (lf 1677893641) (lf 1677893641)) (node (lf 499733) (lf 954868682172563520) (lf 499733) (lf 499733)) (node (lf 1990867) (lf 1062963868517138444) (lf 1990867) (lf 1990867)) (lf 17249059008)) (node (node (lf 88859811120685952419553314) (lf 783709906368053272) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 4362575917) (lf 17181597708) (lf 4362575917) (lf 4362575917)) (node (lf 8389402717) (lf 7010510435711887654948) (lf 8389402717) (lf 8389402717)) (lf 3375437)))) (node (node (node (node (lf 1138821) (lf 3375457) (lf 1138821) (lf 1138821)) (node (lf 31338833174537) (lf 9371846792941266337816) (lf 31338833174537) (lf 31338833174537)) (node (lf 12953575607) (lf 950357389318963242) (lf 12953575607) (lf 12953575607)) (node (lf 9445746397716005191888) (lf 1153018272636338212) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 110512261243017) (lf 89620399226904) (lf 110512261243017) (lf 110512261243017)) (node (lf 59926672416805) (lf 1144001175227400222) (lf 59926672416805) (lf 59926672416805)) (node (lf 13893165191) (lf 7674611221371986198536) (lf 13893165191) (lf 13893165191)) (node (lf 128108407095464) (lf 8707709972986590625834) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 44533509398543) (lf 1008922875703066708) (lf 44533509398543) (lf 44533509398543)) (node (lf 26941189333009) (lf 1144008871808827436) (lf 26941189333009) (lf 26941189333009)) (node (lf 131405666967751) (lf 828753594659684364) (lf 131405666967751) (lf 131405666967751)) (node (lf 1126035163082014898) (lf 1153052358839484472) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 14765490324) (lf 900799098364952592) (lf 14765490324) (lf 14765490324)) (node (lf 135802505322663) (lf 1144024264971583560) (lf 135802505322663) (lf 135802505322663)) (node (lf 1777863) (lf 6789194530728616263694) (lf 1777863) (lf 1777863)) (lf 3244301))) (node (node (node (lf 1409359877) (lf 3309933) (lf 1409359877) (lf 1409359877)) (node (lf 128104447402149) (lf 1143997876692516888) (lf 128104447402149) (lf 128104447402149)) (node (lf 140200551833759) (lf 1044951123972915250) (lf 140200551833759) (lf 140200551833759)) (node (lf 1990891) (lf 1153024869706203172) (lf 1990891) (lf 1990891))) (node (node (lf 9887652990688889487364) (lf 107212987891742) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 846773498580123812) (lf 900812292504485928) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 119311039013061) (lf 8707691939896383438856) (lf 119311039013061) (lf 119311039013061)) (node (lf 8389501005) (lf 8781478938181588418608) (lf 8389501005) (lf 8389501005))) (node (node (lf 936845489248256136) (lf 6715299469142098378768) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 106114751766697) (lf 95665834098734) (lf 106114751766697) (lf 106114751766697)) (node (lf 5436465169) (lf 882802288551657484) (lf 5436465169) (lf 5436465169)) (node (lf 13872496543862660726840) (lf 7674728344649111994430) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 4362330129) (lf 6198817661073102192664) (lf 4362330129) (lf 4362330129)) (node (lf 4362543129) (lf 113258020143182) (lf 4362543129) (lf 4362543129)) (node (lf 6510288921) (lf 8560226076996030562318) (lf 6510288921) (lf 6510288921)) (lf 3211559))) (node (node (node (lf 1105927) (lf 3219847) (lf 1105927) (lf 1105927)) (node (lf 6789194545579406164104) (lf 774706005379743774) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 141300197744825) (lf 855758700151930888) (lf 141300197744825) (lf 141300197744825)) (node (lf 6778560549) (lf 6789167522324991524902) (lf 6778560549) (lf 6778560549))) (node (node (lf 81605370723245044522893318) (lf 954858789453594670) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 61026049810471) (lf 7600842279266732589100) (lf 61026049810471) (lf 61026049810471)) (node (lf 5302231115) (lf 8781695088973470040072) (lf 5302231115) (lf 5302231115)) (node (lf 69826438094895) (lf 8707800048277673082928) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 3691192343) (lf 711647914015047696) (lf 3691192343) (lf 3691192343)) (node (lf 3825623061) (lf 100063880609846) (lf 3825623061) (lf 3825623061)) (node (lf 123709085556937) (lf 882808885621522444) (lf 123709085556937) (lf 123709085556937)) (node (lf 141304358985967) (lf 8781695128555888640080) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 3020234789) (lf 8264898033328603856920) (lf 3020234789) (lf 3020234789)) (node (lf 12819341491) (lf 950360685572194312) (lf 12819341491) (lf 12819341491)) (node (lf 1810643) (lf 1153019371074240532) (lf 1810643) (lf 1810643)) (lf 3375425))) (node (node (node (lf 40133852274697) (lf 878307490117713936) (lf 40133852274697) (lf 40133852274697)) (node (lf 15772000427) (lf 864777998195752990) (lf 15772000427) (lf 15772000427)) (node (lf 97926681079912863791333380) (lf 7231862342004387381256) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911015) (lf 8560226090190170095654) (lf 16040911015) (lf 16040911015))) (node (node (lf 113811198828687) (lf 107215269593152) (lf 113811198828687) (lf 113811198828687)) (node (lf 96218744414351) (lf 900814491796176940) (lf 96218744414351) (lf 96218744414351)) (node (lf 121510062301381) (lf 828743699054886924) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449976881) (lf 8781713126461723738162) (lf 7449976881) (lf 7449976881))) (node (node (lf 84122774184073) (lf 7600833256674315042832) (lf 84122774184073) (lf 84122774184073)) (node (lf 34638441930791) (lf 9371954901322555981888) (lf 34638441930791) (lf 34638441930791)) (node (lf 5704818709) (lf 1071986461069115404) (lf 5704818709) (lf 5704818709)) (lf 17248813248)) (node (node (lf 100617059377319) (lf 8264961083723387158552) (lf 100617059377319) (lf 100617059377319)) (node (lf 1423205656265465900) (lf 950350790772703252) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 15101305045) (lf 8707610890496253411364) (lf 15101305045) (lf 15101305045)) (lf 3408207)))) (node (node (node (node (lf 1138823) (lf 3490145) (lf 1138823) (lf 1138823)) (node (lf 26940786647049) (lf 9371864807339775852568) (lf 26940786647049) (lf 26940786647049)) (node (lf 106115691372719) (lf 950367284923760682) (lf 106115691372719) (lf 106115691372719)) (node (lf 876645) (lf 6936804524210208047140) (lf 876645) (lf 876645))) (node (node (lf 7379454317793297612932) (lf 878296495940796446) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 33538124849165) (lf 7527055300772736909352) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535120437257) (lf 7010555456314998652936) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449960491) (lf 1153035865225297962) (lf 7449960491) (lf 7449960491))) (node (node (lf 3288473613) (lf 1144030866671910996) (lf 3288473613) (lf 3288473613)) (node (lf 4362477613) (lf 8265042160611307880494) (lf 4362477613) (lf 4362477613)) (node (lf 8781650092566125297862) (lf 140748628738060) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 991317) (lf 8560172059089269456956) (lf 991317) (lf 991317))) (node (node (lf 1302559) (lf 8265060158517142978576) (lf 1302559) (lf 1302559)) (node (lf 9076653869361651826838) (lf 9371900864724097204300) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2023635) (lf 8707655914397899292686) (lf 2023635) (lf 2023635)) (lf 3211535))) (node (node (node (lf 2483134469) (lf 3408241) (lf 2483134469) (lf 2483134469)) (node (lf 101716168335497) (lf 7084306415907579953182) (lf 101716168335497) (lf 101716168335497)) (node (lf 35738356260913) (lf 1062965522885083192) (lf 35738356260913) (lf 35738356260913)) (node (lf 1990819) (lf 7674728330355460833316) (lf 1990819) (lf 1990819))) (node (node (lf 9887797121270128132100) (lf 1144021518340046878) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1062952877965025444) (lf 918826691282436136) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 119310502109321) (lf 7674692286165279014920) (lf 119310502109321) (lf 119310502109321)) (node (lf 110016824868412175078228012) (lf 7674692308155511570480) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 10134659219) (lf 7822104113566684741648) (lf 10134659219) (lf 10134659219)) (node (lf 864788446912544936) (lf 864791192335286326) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 53331750395921) (lf 1071953475719790604) (lf 53331750395921) (lf 53331750395921)) (node (lf 17114816747) (lf 8781713133058793504830) (lf 17114816747) (lf 17114816747))) (node (node (lf 6509764625) (lf 7379409281792660979736) (lf 6509764625) (lf 6509764625)) (node (lf 8120639513) (lf 1008922873085821012) (lf 8120639513) (lf 8120639513)) (node (lf 15101272277) (lf 6789140490831622602772) (lf 15101272277) (lf 15101272277)) (lf 3195179))) (node (node (node (lf 9597689991) (lf 3441021) (lf 9597689991) (lf 9597689991)) (node (lf 8560118009301034123400) (lf 7822203200455068467230) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 141300197695665) (lf 140746615259144) (lf 141300197695665) (lf 141300197695665)) (node (lf 15906676933) (lf 7674638259462424887334) (lf 15906676933) (lf 15906676933))) (node (node (lf 87420906365063) (lf 95668451377198) (lf 87420906365063) (lf 87420906365063)) (node (lf 61026049777679) (lf 783720901484331052) (lf 61026049777679) (lf 61026049777679)) (node (lf 13758980235) (lf 1153052355618258952) (lf 13758980235) (lf 13758980235)) (node (lf 131407411798191) (lf 8781695110963702595632) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 10268893319) (lf 6715371526736136437776) (lf 10268893319) (lf 10268893319)) (node (lf 417829) (lf 900825486912454720) (lf 417829) (lf 417829)) (node (lf 1008921229322191048) (lf 1071960072789655564) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 141304358887615) (lf 1153052360450097232) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 774711505958748292) (lf 6420241640352802766872) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 12819259563) (lf 116008409006092) (lf 12819259563) (lf 12819259563)) (node (lf 2056415) (lf 1153022669609173012) (lf 2056415) (lf 2056415)) (lf 3178821))) (node (node (node (lf 79791760605864921497911300) (lf 89619862355984) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26941055131685) (lf 8265060166213724373022) (lf 26941055131685) (lf 26941055131685)) (node (lf 125907571875973) (lf 8781388844198808289288) (lf 125907571875973) (lf 125907571875973)) (node (lf 8121032777) (lf 1153051258119880742) (lf 8121032777) (lf 8121032777))) (node (node (lf 7600842271574581174410) (lf 918844288233209928) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 131403384971407) (lf 918828890037256236) (lf 131403384971407) (lf 131403384971407)) (node (lf 990906280989769924) (lf 765702099425329164) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 7315726417) (lf 8560136028093227171896) (lf 7315726417) (lf 7315726417))) (node (node (lf 119307280490633) (lf 8264925050528321617936) (lf 119307280490633) (lf 119307280490633)) (node (lf 93696104730989123407757334) (lf 7600977402648716738632) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 990910679573217428) (lf 6125057700878335901710) (lf 990910679573217428) (lf 990910679573217428)) (lf 3252619)) (node (node (lf 8486322024707362447522) (lf 7527136356769936703512) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12953559213) (lf 950367283447365652) (lf 12953559213) (lf 12953559213)) (node (lf 1810645) (lf 6789167521225479897124) (lf 1810645) (lf 1810645)) (lf 3539279)))) (node (node (node (node (lf 1204363) (lf 3228003) (lf 1204363) (lf 1204363)) (node (lf 57727112224777) (lf 8265096191712208519192) (lf 57727112224777) (lf 57727112224777)) (node (lf 140200686117039) (lf 1071972721200316458) (lf 140200686117039) (lf 140200686117039)) (node (lf 1925349) (lf 8781478931584518651940) (lf 1925349) (lf 1925349))) (node (node (lf 1006739467) (lf 878307491057238046) (lf 1006739467) (lf 1006739467)) (node (lf 97318390292645) (lf 783718702461075496) (lf 97318390292645) (lf 97318390292645)) (node (lf 99135164195684672269221896) (lf 8707655911099364409352) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906726059) (lf 1153052357899960362) (lf 15906726059) (lf 15906726059))) (node (node (lf 5435957257) (lf 123158389555296) (lf 5435957257) (lf 5435957257)) (node (lf 4362477585) (lf 8265069182209072152622) (lf 4362477585) (lf 4362477585)) (node (lf 8781650092016033906830) (lf 855777391849848844) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8121147447) (lf 8781587031169715273788) (lf 8121147447) (lf 8121147447))) (node (node (lf 86441664369572064459407374) (lf 954842293893496848) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 3825655849) (lf 112158508515404) (lf 3825655849) (lf 3825655849)) (node (lf 1630359) (lf 8560117990604973473806) (lf 1630359) (lf 1630359)) (lf 3490073))) (node (node (node (lf 4630814725) (lf 3506545) (lf 4630814725) (lf 4630814725)) (node (lf 128104984289445) (lf 8264898036627138740254) (lf 128104984289445) (lf 128104984289445)) (node (lf 4362592305) (lf 1062965523690389572) (lf 4362592305) (lf 4362592305)) (node (lf 860261) (lf 8707800041680603316260) (lf 860261) (lf 860261))) (node (node (lf 43432789811215) (lf 954870334929666092) (lf 43432789811215) (lf 43432789811215)) (node (lf 26941189349391) (lf 954855488301465640) (lf 26941189349391) (lf 26941189349391)) (node (lf 128107132035209) (lf 1153025967338799112) (lf 128107132035209) (lf 128107132035209)) (node (lf 1067481769849749676) (lf 1153024870511509552) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 5704458261) (lf 6198817656675055681552) (lf 5704458261) (lf 5704458261)) (node (lf 864788446778294416) (lf 8265060179407863906358) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 5436416017) (lf 846777889042399244) (lf 5436416017) (lf 5436416017)) (node (lf 8389500989) (lf 8781587035567761784900) (lf 8389500989) (lf 8389500989))) (node (node (lf 319523) (lf 8264852997332330070040) (lf 319523) (lf 319523)) (node (lf 106115288719513) (lf 123153624793184) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101272217) (lf 8707628896098669903892) (lf 15101272217) (lf 15101272217)) (lf 3178801))) (node (node (node (lf 10134610055) (lf 3473791) (lf 10134610055) (lf 10134610055)) (node (lf 58827026571307) (lf 8264961087021922041886) (lf 58827026571307) (lf 58827026571307)) (node (lf 1153027620096901296) (lf 7010402333927667777544) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7449944167) (lf 7010591501604692099110) (lf 7449944167) (lf 7449944167))) (node (node (lf 113810124972175) (lf 100066497888310) (lf 113810124972175) (lf 113810124972175)) (node (lf 97318524510351) (lf 819749698503360556) (lf 97318524510351) (lf 97318524510351)) (node (lf 59928820162629) (lf 846754799297871884) (lf 59928820162629) (lf 59928820162629)) (node (lf 140203773255855) (lf 1153052358302613552) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 12282224791) (lf 7600815242275805528080) (lf 12282224791) (lf 12282224791)) (node (lf 466981) (lf 9371864829330008408128) (lf 466981) (lf 466981)) (node (lf 1008921229187940496) (lf 140750239547404) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 9445881518900173848766) (lf 1153052362329145452) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1026915284114751620) (lf 774702707113295896) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 137451705696426) (lf 116010422517772) (lf 137451705696426) (lf 137451705696426)) (node (lf 1126021967398977738) (lf 1153051256911921172) (lf 1126021967398977738) (lf 1126021967398977738)) (lf 3375433))) (node (node (node (lf 92919001325703) (lf 783715955561054232) (lf 92919001325703) (lf 92919001325703)) (node (lf 33538124898341) (lf 927828392979054622) (lf 33538124898341) (lf 33538124898341)) (node (lf 8412634141899923931268) (lf 6789149491433807593480) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108807751456828358694338600) (lf 8707655929791062081578) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 9346855575561) (lf 1008918479804039244) (lf 9346855575561) (lf 9346855575561)) (node (lf 131404458745999) (lf 927836089560449068) (lf 131404458745999) (lf 131404458745999)) (node (lf 1062970472298815684) (lf 855774093314916364) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 1657385143260479568) (lf 1153029269094957112) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 972861642219094152) (lf 819734305072136208) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 135802102669491) (lf 7822347338732888768584) (lf 135802102669491) (lf 135802102669491)) (node (lf 974937) (lf 7231862345302922264590) (lf 974937) (lf 974937)) (lf 3514795)) (node (node (lf 1384489) (lf 864774699392434200) (lf 1384489) (lf 1384489)) (node (lf 69823350956087) (lf 950352990869733412) (lf 69823350956087) (lf 69823350956087)) (node (lf 1040479) (lf 8707628904894762926116) (lf 1040479) (lf 1040479)) (lf 3473749))))) (node (node (node (node (node (lf 548875) (lf 3490135) (lf 548875) (lf 548875)) (node (lf 31339370061863) (lf 8265042148516679974936) (lf 31339370061863) (lf 31339370061863)) (node (lf 69823216672815) (lf 140752454975524) (lf 69823216672815) (lf 69823216672815)) (node (lf 1826975) (lf 7674638258362913259556) (lf 1826975) (lf 1826975))) (node (node (lf 92919001391241) (lf 1008913529116033048) (lf 92919001391241) (lf 92919001391241)) (node (lf 59926403964941) (lf 1008893186271871006) (lf 59926403964941) (lf 59926403964941)) (node (lf 13893181639) (lf 6494019600652427411464) (lf 13893181639) (lf 13893181639)) (node (lf 1049465172316979368) (lf 8560118005998136262698) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 26939175854089) (lf 113262784872526) (lf 26939175854089) (lf 26939175854089)) (node (lf 1450033) (lf 1008900882853265452) (lf 1450033) (lf 1450033)) (node (lf 100949364644900102929432590) (lf 1071946878649925644) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 942131) (lf 1153049060304551992) (lf 942131) (lf 942131))) (node (node (lf 14832607381) (lf 864770301614358544) (lf 14832607381) (lf 14832607381)) (node (lf 105015642841255) (lf 1008916275747618888) (lf 105015642841255) (lf 105015642841255)) (node (lf 103367511432038938879508502) (lf 6494001589552452780046) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3326217))) (node (node (node (lf 7158066364012550996100) (lf 3309929) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318121824421) (lf 1008889887736987672) (lf 97318121824421) (lf 97318121824421)) (node (lf 17114325167) (lf 1044951123838697520) (lf 17114325167) (lf 17114325167)) (node (lf 1990887) (lf 8560136017098110894116) (lf 1990887) (lf 1990887))) (node (node (lf 13624500363) (lf 954870333990141982) (lf 13624500363) (lf 13624500363)) (node (lf 130304007577765) (lf 864783495753891880) (lf 130304007577765) (lf 130304007577765)) (node (lf 128107132035271) (lf 7231952413996934955016) (lf 128107132035271) (lf 128107132035271)) (node (lf 15772246187) (lf 7674674293757002055728) (lf 15772246187) (lf 15772246187))) (node (node (lf 114910844559497) (lf 5829855753602429288464) (lf 114910844559497) (lf 114910844559497)) (node (lf 106114751783081) (lf 1008901982096457774) (lf 106114751783081) (lf 106114751783081)) (node (lf 53331750412361) (lf 828759092217905164) (lf 53331750412361) (lf 53331750412361)) (node (lf 17114783927) (lf 8781713131959281877052) (lf 17114783927) (lf 17114783927))) (node (node (lf 2080579601) (lf 79173159682064) (lf 2080579601) (lf 2080579601)) (node (lf 66524279136297) (lf 1008919574282502222) (lf 66524279136297) (lf 66524279136297)) (node (lf 8120901717) (lf 1153024868229808142) (lf 8120901717) (lf 8120901717)) (lf 3309861))) (node (node (node (lf 13221666949) (lf 3473785) (lf 13221666949) (lf 13221666949)) (node (lf 128105521225897) (lf 7379472335485979164702) (lf 128105521225897) (lf 128105521225897)) (node (lf 106115691421873) (lf 738665108095467528) (lf 106115691421873) (lf 106115691421873)) (node (lf 7315693605) (lf 8781713118765142343716) (lf 7315693605) (lf 7315693605))) (node (node (lf 81605370723237347941498886) (lf 878307492130979886) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 34637904994319) (lf 1144006672785539112) (lf 34637904994319) (lf 34637904994319)) (node (lf 8560262142083443769480) (lf 8707800026287440527368) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 8523735119) (lf 8781532981377116962864) (lf 8523735119) (lf 8523735119))) (node (node (lf 14295408773) (lf 7600770206279531741200) (lf 14295408773) (lf 14295408773)) (node (lf 16308953267) (lf 1008906380142968886) (lf 16308953267) (lf 16308953267)) (node (lf 123709085573321) (lf 1071957873766367244) (lf 123709085573321) (lf 123709085573321)) (node (lf 14093884496544365527102) (lf 1153051260133146692) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1400995) (lf 7084306412609045069848) (lf 1400995) (lf 1400995)) (node (lf 101717040758936) (lf 950352988990685192) (lf 101717040758936) (lf 101717040758936)) (node (lf 1007643) (lf 1153018271562596372) (lf 1007643) (lf 1007643)) (lf 3424567))) (node (node (node (lf 7305658333200028598407) (lf 734173610343907344) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 10994736874783047434250) (lf 7822284265248361283614) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1613893) (lf 6493992579054663139336) (lf 1613893) (lf 1613893)) (node (lf 15638257863) (lf 8707709970787567370278) (lf 15638257863) (lf 15638257863))) (node (node (lf 96217938911367) (lf 1008911880586788928) (lf 96217938911367) (lf 96217938911367)) (node (lf 105015240155279) (lf 7600959372857044434988) (lf 105015240155279) (lf 105015240155279)) (node (lf 100344827939109294114947084) (lf 765693303332175884) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1144045712428351662) (lf 7674692309255023198258) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 31337759285257) (lf 6420241635954756255760) (lf 31337759285257) (lf 31337759285257)) (node (lf 303125) (lf 954868682440998976) (lf 303125) (lf 303125)) (node (lf 1728659) (lf 140751447654412) (lf 1728659) (lf 1728659)) (lf 141304291655872)) (node (node (lf 88859811084653856798556166) (lf 7084369463003828371480) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8389140541) (lf 17181696012) (lf 8389140541) (lf 8389140541)) (node (lf 6241820749) (lf 7231871364596804927524) (lf 6241820749) (lf 6241820749)) (lf 3391821)))) (node (node (node (node (lf 1204357) (lf 3408225) (lf 1204357) (lf 1204357)) (node (lf 57728185999399) (lf 8265060162915189489688) (lf 57728185999399) (lf 57728185999399)) (node (lf 12953575599) (lf 950360687853895722) (lf 12953575599) (lf 12953575599)) (node (lf 1013431976714764496) (lf 6789203550022498926628) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 6198790635083801870468) (lf 107212585271320) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 33538393350157) (lf 1144001175227432990) (lf 33538393350157) (lf 33538393350157)) (node (lf 8486430125394151096454) (lf 1153014972222357512) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925227) (lf 1153024870108856362) (lf 1925227) (lf 1925227))) (node (node (lf 1140957193) (lf 1008922877850550356) (lf 1140957193) (lf 1140957193)) (node (lf 3288719401) (lf 8264961095818015064110) (lf 3288719401) (lf 3288719401)) (node (lf 131405666967695) (lf 846767993437601804) (lf 131405666967695) (lf 131405666967695)) (node (lf 991347) (lf 8707718990081450033212) (lf 991347) (lf 991347))) (node (node (lf 1802428) (lf 900799098633388048) (lf 1802428) (lf 1802428)) (node (lf 7010591510958326464662) (lf 8265069198701746569292) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2023641) (lf 6936768483318561112078) (lf 2023641) (lf 2023641)) (lf 3293453))) (node (node (node (lf 2483101701) (lf 3342701) (lf 2483101701) (lf 2483101701)) (node (lf 101716705222823) (lf 1143997876692549656) (lf 101716705222823) (lf 101716705222823)) (node (lf 140200551768223) (lf 1062965522482430002) (lf 140200551768223) (lf 140200551768223)) (node (lf 1925315) (lf 7674701308757696561188) (lf 1925315) (lf 1925315))) (node (node (lf 9887797105876965343236) (lf 89620801880094) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1062946280693907620) (lf 7822338313941447966760) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 128107132035269) (lf 8781478916191355863048) (lf 128107132035269) (lf 128107132035269)) (node (lf 8389500973) (lf 1153022671488221232) (lf 8389500973) (lf 8389500973))) (node (node (lf 114361021636750) (lf 7084234350616960499728) (lf 114361021636750) (lf 114361021636750)) (node (lf 97318390276241) (lf 1144009971320455214) (lf 97318390276241) (lf 97318390276241)) (node (lf 53331750395977) (lf 936845484885409804) (lf 53331750395977) (lf 53331750395977)) (node (lf 2056315) (lf 1153029269497610302) (lf 2056315) (lf 2056315))) (node (node (lf 6509813777) (lf 6346391613663047041048) (lf 6509813777) (lf 6509813777)) (node (lf 8120705081) (lf 1144027563506466894) (lf 8120705081) (lf 8120705081)) (node (lf 8120901705) (lf 1153035863346249742) (lf 8120901705) (lf 8120901705)) (lf 3227943))) (node (node (node (lf 1006706695) (lf 3375485) (lf 1006706695) (lf 1006706695)) (node (lf 8560118009301034123428) (lf 774706005648179230) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 141300197744817) (lf 882780298318807048) (lf 141300197744817) (lf 141300197744817)) (node (lf 15906709733) (lf 1153014974235623462) (lf 15906709733) (lf 15906709733))) (node (node (lf 87420906365067) (lf 954870335063883822) (lf 87420906365067) (lf 87420906365067)) (node (lf 61027123585067) (lf 7822203208151649861676) (lf 61027123585067) (lf 61027123585067)) (node (lf 7181279307) (lf 1153049057083326472) (lf 7181279307) (lf 7181279307)) (node (lf 110621361574202983892762670) (lf 8781587024572645507120) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 3691241495) (lf 711647914283483152) (lf 3691241495) (lf 3691241495)) (node (lf 466995) (lf 7822320312737077985344) (lf 466995) (lf 466995)) (node (lf 114912724066449) (lf 936852081955274764) (lf 114912724066449) (lf 114912724066449)) (node (lf 141304358985919) (lf 1153049061915164752) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 88255274378863047984037892) (lf 756688308335345688) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819341483) (lf 1004403881100640264) (lf 12819341483) (lf 12819341483)) (node (lf 1810635) (lf 6936804515414115024916) (lf 1810635) (lf 1810635)) (lf 3506497))) (node (node (node (lf 40134926016521) (lf 1008913528579162128) (lf 40134926016521) (lf 40134926016521)) (node (lf 11745452171) (lf 900806794946347038) (lf 11745452171) (lf 11745452171)) (node (lf 97926681115941660810297348) (lf 7674584199774221926408) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577781927) (lf 1153035864956862502) (lf 16577781927) (lf 16577781927))) (node (node (lf 6420178585566483398790) (lf 105564056027200) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 131403384971431) (lf 9371846803936382615596) (lf 131403384971431) (lf 131403384971431)) (node (lf 130306155323589) (lf 1062930883167813644) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449944145) (lf 1153051258925187122) (lf 7449944145) (lf 7449944145))) (node (node (lf 101715094462613) (lf 774698308798349328) (lf 101715094462613) (lf 101715094462613)) (node (lf 34638307680295) (lf 105561438748736) (lf 34638307680295) (lf 34638307680295)) (node (lf 102762089264516544363790356) (lf 140753326931980) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3187075)) (node (node (lf 96218610196615) (lf 819738703118647320) (lf 96218610196615) (lf 96218610196615)) (node (lf 12953559213) (lf 950352989795991572) (lf 12953559213) (lf 12953559213)) (node (lf 15101305037) (lf 8781397866791225835556) (lf 15101305037) (lf 15101305037)) (lf 3440975)))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 1204359) (lf 1204359)) (node (lf 57727649128485) (lf 7822347312344609701912) (lf 57727649128485) (lf 57727649128485)) (node (lf 106115691372703) (lf 950373881993625642) (lf 106115691372703) (lf 106115691372703)) (node (lf 876647) (lf 7674674287159932289060) (lf 876647) (lf 876647))) (node (node (lf 7379454317793767399558) (lf 878297595452440606) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 59927477723173) (lf 7822203205952626606120) (lf 59927477723173) (lf 59927477723173)) (node (lf 57729259970569) (lf 7231916385199915925512) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040960235) (lf 8707908131370195288106) (lf 16040960235) (lf 16040960235))) (node (node (lf 5435957261) (lf 123156242038880) (lf 5435957261) (lf 5435957261)) (node (lf 3288702993) (lf 900815591039369262) (lf 3288702993) (lf 3288702993)) (node (lf 8191291231262545068174) (lf 792726996127137804) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1024085) (lf 1153029269363392572) (lf 1024085) (lf 1024085))) (node (node (lf 2080595983) (lf 918813497142902800) (lf 2080595983) (lf 2080595983)) (node (lf 9076653868811560468630) (lf 1008918474770874444) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728663) (lf 8781442890692871716878) (lf 1728663) (lf 1728663)) (lf 3244303))) (node (node (node (lf 4630618117) (lf 3441009) (lf 4630618117) (lf 4630618117)) (node (lf 128105521160359) (lf 7379454321087469649950) (lf 128105521160359) (lf 128105521160359)) (node (lf 4362592317) (lf 1062965523153518652) (lf 4362592317) (lf 4362592317)) (node (lf 8929278100447367282850) (lf 8707745998485074772004) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9887797121270329483268) (lf 92369916461096) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1433647) (lf 927833890268758056) (lf 1433647) (lf 1433647)) (node (lf 128106595131529) (lf 8560136001704948105224) (lf 128106595131529) (lf 128106595131529)) (node (lf 130307900154029) (lf 8560136023695180660784) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 12013707411) (lf 8264825971336519286800) (lf 12013707411) (lf 12013707411)) (node (lf 797232803100295312) (lf 7527172402059630149686) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 5436448785) (lf 140749299908620) (lf 5436448785) (lf 5436448785)) (node (lf 2089211) (lf 1153051259730493502) (lf 2089211) (lf 2089211))) (node (node (lf 6510092313) (lf 7526983234382605828120) (lf 6510092313) (lf 6510092313)) (node (lf 35737953443865) (lf 9371954912317672259668) (lf 35737953443865) (lf 35737953443865)) (node (lf 14564368585) (lf 6936714443421567451156) (lf 14564368585) (lf 14564368585)) (lf 3244331))) (node (node (node (lf 10134560903) (lf 3359103) (lf 10134560903) (lf 10134560903)) (node (lf 8560118009301034107016) (lf 8264925058224903012382) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 869299194305118384) (lf 6051171642093026263048) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15906676901) (lf 8560081975002093977638) (lf 15906676901) (lf 15906676901))) (node (node (lf 96216999387271) (lf 107214061666350) (lf 96216999387271) (lf 96216999387271)) (node (lf 61027123585039) (lf 9371729710346070769708) (lf 61027123585039) (lf 61027123585039)) (node (lf 13893197963) (lf 738668406630367244) (lf 13893197963) (lf 13893197963)) (node (lf 140203773452495) (lf 1153049059767681072) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 12282175639) (lf 7084306408210998558736) (lf 12282175639) (lf 12282175639)) (node (lf 417813) (lf 8265060184905422045248) (lf 417813) (lf 417813)) (node (lf 941365585509941392) (lf 140750105313292) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 9445881521099734106334) (lf 8781713156148537688168) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1026915284316102818) (lf 7379472332187444281368) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 16845889707) (lf 116009482878988) (lf 16845889707) (lf 16845889707)) (node (lf 1728715) (lf 7674692292762348781588) (lf 1728715) (lf 1728715)) (lf 3195205))) (node (node (node (lf 79791760605869319544422404) (lf 1144003925214478352) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 33538393350187) (lf 918821193455861790) (lf 33538393350187) (lf 33538393350187)) (node (lf 125908377247941) (lf 1153011673687425032) (lf 125908377247941) (lf 125908377247941)) (node (lf 8121032745) (lf 6789194546121779052586) (lf 8121032745) (lf 8121032745))) (node (node (lf 7600842271574581174406) (lf 109964249989192) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 105015105872015) (lf 918828890305691692) (lf 105015105872015) (lf 105015105872015)) (node (lf 1062963875027697860) (lf 792723697592205324) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7315726385) (lf 8707709980683172020280) (lf 7315726385) (lf 7315726385))) (node (node (lf 119309428007061) (lf 783705508053106704) (lf 119309428007061) (lf 119309428007061)) (node (lf 105015777091763) (lf 8265060189303468556360) (lf 105015777091763) (lf 105015777091763)) (node (lf 972894631594852500) (lf 6493992582353198022670) (lf 972894631594852500) (lf 972894631594852500)) (lf 3293443)) (node (node (lf 8486285992611741450374) (lf 7600923333064909127704) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1564735) (lf 1044951121959649300) (lf 1564735) (lf 1564735)) (node (lf 1810637) (lf 6936741473815424745508) (lf 1810637) (lf 1810637)) (lf 3375445)))) (node (node (node (node (lf 1335435) (lf 3309923) (lf 1335435) (lf 1335435)) (node (lf 31339370061833) (lf 954846691940007960) (lf 31339370061833) (lf 31339370061833)) (node (lf 140200686117023) (lf 140751649718314) (lf 140200686117023) (lf 140200686117023)) (node (lf 1990885) (lf 1153022670682914852) (lf 1990885) (lf 1990885))) (node (node (lf 2885787659) (lf 900827138461597726) (lf 2885787659) (lf 2885787659)) (node (lf 130304007577771) (lf 8264961092519480180776) (lf 130304007577771) (lf 130304007577771)) (node (lf 99135754527527676485877768) (lf 1153018270757289992) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16846282987) (lf 6789203556619568693296) (lf 16846282987) (lf 16846282987))) (node (node (lf 44533509398537) (lf 1144037461594194016) (lf 44533509398537) (lf 44533509398537)) (node (lf 91880723694654925561987088) (lf 927837189072076846) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1712209) (lf 1044928579017981964) (lf 1712209) (lf 1712209)) (node (lf 8523800631) (lf 1153035866433257532) (lf 8523800631) (lf 8523800631))) (node (node (lf 122056462221454) (lf 954842294161932304) (lf 122056462221454) (lf 122056462221454)) (node (lf 3825655833) (lf 1144026463994839116) (lf 3825655833) (lf 3825655833)) (node (lf 2023575) (lf 8707691943194918322190) (lf 2023575) (lf 2023575)) (lf 3473695))) (node (node (node (lf 10000343173) (lf 3252619) (lf 10000343173) (lf 10000343173)) (node (lf 101716168319113) (lf 756691606870229022) (lf 101716168319113) (lf 101716168319113)) (node (lf 4362575929) (lf 140751649931332) (lf 4362575929) (lf 4362575929)) (node (lf 7047258181) (lf 8781587017975575740452) (lf 7047258181) (lf 7047258181))) (node (node (lf 43433863553039) (lf 94568939716652) (lf 43433863553039) (lf 43433863553039)) (node (lf 61026184060971) (lf 1008898683561574440) (lf 61026184060971) (lf 61026184060971)) (node (lf 8560262142083443769540) (lf 7674728314962298044424) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 130307833036972) (lf 1153025970023153712) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 10268876947) (lf 6346391609265000529936) (lf 10268876947) (lf 10268876947)) (node (lf 1466419) (lf 918834387863830582) (lf 1466419) (lf 1466419)) (node (lf 6510223377) (lf 855785088431357964) (lf 6510223377) (lf 6510223377)) (node (lf 14020088513050138345532) (lf 1153035866970128452) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 352291) (lf 711652312061558808) (lf 352291) (lf 352291)) (node (lf 101717107875993) (lf 1144037459111116896) (lf 101717107875993) (lf 101717107875993)) (node (lf 14564270233) (lf 1153014973027663892) (lf 14564270233) (lf 14564270233)) (lf 3211569))) (node (node (node (lf 11208351879) (lf 3506559) (lf 11208351879) (lf 11208351879)) (node (lf 10994466657705893576714) (lf 819742001653530654) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 565315) (lf 7674485120582419595272) (lf 565315) (lf 565315)) (node (lf 7047274535) (lf 8560118003799113007142) (lf 7047274535) (lf 7047274535))) (node (node (lf 113811198713999) (lf 900827140743299136) (lf 113811198713999) (lf 113811198713999)) (node (lf 131403519221931) (lf 9371765739143089799212) (lf 131403519221931) (lf 131403519221931)) (node (lf 44535388872717) (lf 855761998686830604) (lf 44535388872717) (lf 44535388872717)) (node (lf 1144045712696983758) (lf 6936804531906789441586) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 12282159239) (lf 8264898028930557345808) (lf 12282159239) (lf 12282159239)) (node (lf 466965) (lf 927847084408291392) (lf 466965) (lf 466965)) (node (lf 696403) (lf 1062957271447273484) (lf 696403) (lf 696403)) (lf 9408965512754617893054)) (node (node (lf 30239724216359) (lf 7084333434206809341976) (lf 30239724216359) (lf 30239724216359)) (node (lf 137451571396778) (lf 116010825220108) (lf 137451571396778) (lf 137451571396778)) (node (lf 1810525) (lf 6494001601647080685604) (lf 1810525) (lf 1810525)) (lf 3408201))) (node (node (node (lf 110511187370119) (lf 878297595049787416) (lf 110511187370119) (lf 110511187370119)) (node (lf 24741897609229) (lf 8265096195010743402526) (lf 24741897609229) (lf 24741897609229)) (node (lf 8412670170696942895236) (lf 7010510420318724866056) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 128108608430249) (lf 1153018273038991402) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1140973581) (lf 112163273244748) (lf 1140973581) (lf 1140973581)) (node (lf 8781505959783715651750) (lf 9371873825534146887724) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1695823) (lf 882795691481792524) (lf 1695823) (lf 1695823)) (node (lf 1657385143260282928) (lf 8560226100085774745656) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 972878684850667668) (lf 819734305340571664) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 105015777091751) (lf 927851482454802504) (lf 105015777091751) (lf 105015777091751)) (node (lf 974931) (lf 7674584203072756809742) (lf 974931) (lf 974931)) (lf 3178761)) (node (node (lf 26940786663461) (lf 864774699660869656) (lf 26940786663461) (lf 26940786663461)) (node (lf 35738356146207) (lf 950356289404665892) (lf 35738356146207) (lf 35738356146207)) (node (lf 778271) (lf 1153014974101405732) (lf 778271) (lf 778271)) (lf 3539285))))))
set_option maxRecDepth 524288 in
private def p25211 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7963298fd883ab331c3b78c9903861a3c3488693199232340ee8fab03aa32fc006827118a213dc17a84e318fd0776663876f1932070c1508cb518a20d6c1a9836519523284631804503b6187c32986591ec2331465f84f706f20ddc13484e3190232ec10582c1152904ce3318684800b20746508fdd0ede32641208cc503ba00141518c86800b04cc1208cc50452320432f8fa1103a32840fe8c8d1fa63ebc1a187b50ee61eb40f380050e0e331c31d81e48e0f077440e8ca105560d4c65a41dd903a32843b8813304820774662436f8eea1eba0eec1c303ba196465f8657198e1dbc64c8c5109ee138c45d41e59fb61a4c3dd86190ef22082099c76f193204cc7ea8c8c826709cc1208cc50452320432f8fa1103a32840fe876f1932070c0998cc91916077431c86570cb2331c65f82910d22117c3838cb50c320f3c40d8cbb0ee60dbc3d681e4991720746508771808a0d5c63141339fce09cc1148c811f42207465081fd03861a8c13882f505e6317c65d805306de078c3d687730ee2322c0ee8029009201146288cbf18c6027422f81330011322e1208cc50ede322c64c4fe784e61dbc64c81c3001a07747f2cc510cae0a4c6634fa1903a32843b78fa11f3608a47eec34f19513e8615b876f1932070c1a78ca90452090464082c50586332462f86a3014609c41518cc5190e3262289c46300c2144c335848e903b1dbc64c81c31f42318c022881d03ba194c32b8c8719893ea67d48c8c9fb71a4c130481d9f42318c0fe876f03863f6c6468fdd195208a41208fd319023e6c66283691f5e197c7b087b50f6e189c31687050e721dcc3ba87ad103a18f40f380f7000a317c30c86950d26332466382ab07ba0bf4370875519953f8e1ad8cb49fc31ae47efc6990d3617727eec35b07e632d27d7c76f1f5e32627e9cfd319193f6e1518cc7054232d43b78c9906b632a41208fd98dee33127ebc15f07293e867d08c8d07a23f5a7d0c76f19323e847eac27918a13e867ea83691fb20d7c6548241198a09643b782291f36326464581c303ba003c01480490696314465f862d1f42136c27186c1198d3f663b78c9906be32a41208cc5190e0aac7ebc36519693f567ea835f19513f5612c8fd383fa1dbc64c8229048232047cd8cc50cbe07943d687730f6a3ebe6288fa5813e09e412f476f8ede3ebc6548fa506be318a7e8c7ad1f9f21343da4fc1844e070c16c8fcf03b2186c30e8fc09f9f002c00681f70c4a09c27e6c1c303b93f2e7da87889f931184024865908f93f1e3aa876a9f8b1184024865908fd3f0e0e1865303ad3ed642587b29f4b1dbc0e180451f4a331c32b81dc9f4b31443b781c31f6a3e946464fc183ee00541384fb5850e1aa4022876f1f5e32a40e181dd0ca619646628cbf09c61cac27b8af489fb16441ca44f789fa173c27b476f83860a9c152829d198e32d46288c8d1f6a1dbc65f865903b608e41ad8ca89f7f1ad405a882d905a3ef6405878e9f7716dc7dcc5f50ae93ede3c68fb1907e1f623b7cc51006e0a9c66384e3053a323404f82731f621dbc64a4fb1998e314404f8693037e3ec27dac09f0d2606fc1398029009232fc7d9c4e3016a1e243b78fb18f6609927d7c23903863eac65f8faf03ae01146318c510052003c006845f0386187430f86390ca6195c6628cc709c615b423887d50fb21dbc3ba87ab10321e347d88c8d013e0a1c05a4fb184e20adc16f82dd05b2332462f8c810d22197402981bd0c3207ac3838369069632827d7c2391f5b070c0ea4fab8386012432c81d89f4f20fc3d24fa59f4e318c1ab83651f493ea61e88cb49f4f01140ea823919520d6c1a78fa5996a0f4465048bb9176322c0ee4fa38de233227d0c09f192a3e7e3b787b304bd32563c480b49917195c643c6f7198d31fe628830718be04b4080896a8d8717b42da860e8d7f1afc30e86c281ef06fc02982cb03cd03d607a801501ed31e64ce8717134d28de028865f03cd1f8e5a983ad14110aee15d8c79190e0b0464542bb8fc631fc15d8c7a8fc70b2415c8c948f3b029c2ee477d8b1616243bdc0a50bb91a363468a370cee29ba2c1c84710921dec3be87e30f3a127c2c1816a9f3b20ec3f14f9b9902326415c8c8c9f3318042dd85530c1d3e5e06a819e8d1b19e433a8a3e8d171a3430d868a9f2b18042b085b50b413e4e10581ff18e13e460a4818a9f1f18042a184d10a2d3dee3018f7a9f1b0bbc7c544a5896612942d04f8b8d461b8a7c4cf890df61be47824f899d521bd4755473b87be132639d87390c6d130e264858d09851a860e1865903b91a7e350869f0bb93e1e2df81809f0b16fc0c14f8390a61fe27c0c4d70a393dfe30285a10e9617723f9c77d0fe53df6301848709a2150428b4f7b890e146a7bcc7370eb53dde300854d0bde1832373c3c1147d1b9663d8c91041e326a352c6e70c4a1b920c2c2710d4a1a9c2ee417b830a16440bd4f7582b206927b9c2fb03f53dc604684c49edf1bbc3758f209ed73dac7b68a85035a26827b6c1b1037225327b5ca6b16d206bc4c24b33966629ac5b481ab13f92cce7b58a85035228924f7c9ef075a0e7c59949ef93fa0e6c4f74f6b836e06c44df4f699992331c3768c989ecf18c430e8f65808a07727b1c1bf059e09827b0c13706953d7e0dd81ce99ff33fc01a802f189d33fe67f802b18d9) (q (ReplayFast.packedGroup 6 0x2a4c3898a909f5317d47d446d38da6401a400c8591002161a803c7210e4a18da7dcc6051fde107c2cf87588fa715847dc47d18fa61f42802d0010ec9400e42e87f190761fc2800c607085206827ffc5af1ffb19d43964ffb8b5214e43054ff98aca17727fbc6690d0d3f8e2b08fe29feb181c20881a08f4b15843d24ff38bde15443074ff186c6384a1b8c3710f8f21143e3485190a6214439f4ca19942215a7f7c605083e06827f6c7350e6618da7f5c6050e6e10a43af4fe981ba145a2bac5610ae93f9e2fb854509a213d27f2c64f0d7515c62b08570902b205c40a4fe3828a15d2631c69718c5026624485a0812f025c00580989fbb198c65dc64f0d0d105e303841719753e5e0ad8f969fb7033c0cf4fd98d3a09c27eac80d1fa7216442b4fb38bfa1c7c1fe87449f5f181c0d083db02b205741a54fa9828a06327d1c5fd0e3e10243a24f9b828604fc0134cc990a62142250c4a10ff31fe4663c8530fbd1fee42287fa997f108465dc15d0341328642c87cc8f57054c0d046c38c021b0a0e7c03d039d19c603a87ab10961dfa337c6710cde1682646c6a30dc1208639b87270eb11e3e0e2867110410e160e283c3070a1684338878e9903193c3424c638c9e1af262fc2730d7531461b483c2917722ec003c00719522f4e002835d18dd2f4631686ba952b193c417c66904661a1240ec69505a20284131481b85c619a411981d68fb301742d047b381420b2c13147a58bda15d23c7c06503ed1c1e0a484eb8bea063a252c0a31f6511c6123833a800f001c40d42a988be138c238400789d60de4640837719760df41bd800703922a541e88c8d059232841548cc718a2001463781bb197632041648fdb0f761f2c41787b910161e3c3db883f0fb21e943d9884b0d2611445e88bd3006a027c40e81cf040a33141b3870718c632fc7cd8461008e129432880fb08fa136c05842a988a2001463781bb0552314401a8c5f04be1ee4405878f1f463e6a650cfd518a113ae0028c6f09d6331c650829705023ea2650c4eb198e0014637864b000e06ec62880351f5e32d41e88451191a1a4c04f8ca104c913ae2758cc90d830724385834a89d7332400381c9000a31bc5e88bd30d82136c2758cbf18a2193401e8c5f1fa63f560028c6f04fe0a547d44fd38392001463781bb016a1e343c4883f10961e943d981cf03fa3ebc1a58cb50c4e0f441e68c8d1976097c15b82c903ea320262fc09b013e02746468c5f053e1a747d9c2dd04e11b0600386c10552206a7d7c00506c631ba7d1c0fb01593e8632786b89f3f07543d04f9b800a31bc0dd833d067207f412382b7198a097c32087b71f4e073a7b4c5cf031d3d8e0e4861f06951b0666481c90696187c31686c099930014637813706ce318a650c7b7107e1e940e781fd0785322e1028c809057112c173833a8f7b1224013470588be15b4237400799320014637800703fe32040fe83790392085c662866903f2018c032801717a22f4c1a5861f0e1216841e385bf0d11001e64c81c9000a31bc0dd87bd06f23d8c15b8f69191a09d46508f9b03f208dc54a8cc51f3e1c1464587a110961ecc40c882b000e028466482fb18bd322e0028c6f0376322a7cfc00518de09d415b81c903763d847d08c63199200e417d81cf18be1e840508f9e9f37001463786270cda19a46648cc50c823e82650c05f1942317a7b4cc990f7a3d8c1778cc91ed21bc466284818c9e08dc2404f6386f207247b18f9b03e607ec11b866d1f4633127d0c1c9000a31bc0dd8275057e1a5413087b7107e1e940e780391ec2318a7cdc3791ecb072400b834a9ec70de40e4862703f6017c62f8ca1191a0f4440d4ca1800a31bc32581bb057a09d4050825f0f6e20fc3d28c8a800f1a5432e800698ff1a547b147bd993232043de8f9b05820f5465d47bd9932001463781bb0f7a212c3d08c7f152a322e0e7803518a1321e04e8101015931fe0028c6f051631423decc81193200146378c7f000a31bc0dd8c87191a0f443de4c878f661eac130825f0c2e000c0f34c7f851209d47d4482b837609d412f481d903a320441587d50f4209640028c6f006a2f445e98c7f198e0abc15986930c8e3d7c0fe8201040a32a4662845106aa0d9c3838ca118c632fc32883c307960dec1be8177094a1684333868898ff0014637864b06c63d7c65a81ff0552326240ec7a1000a31bc01a881d19422a547af81fd06ba0d8c6548cb506f20fbc1e14a95800a192c63748bb903a3282410c06503f12076002835518dd206e0028c6f0f7b0d8c65a400784c6001c30c478b909a1e2a3dac101063d077633181dc8f5f1eac42587bd063d1de632b86ba8eeb10cc1e2477388be19242b6847089e7070c7b244eb89e613ac2ee41db8386194c0ed476f8cae1a460e181da890319a434241e588c212020eec7550dc1075e02f81f68383070c0eb4005838200120eac84b0f5507060de8c8103aa08a465481c1194206fc64683d11fc507560df8c8d0386075432b82a303ad07560ee8690800b1dbc64c81c3000a07541398fe503ad075600281c303aa195c0eb81db0556011465a836518c507560028771197e070c66381d50d22077464681e503b600a4628809f1f650796663876f03ca32623b8c1c3009219640ed47078c86117c01b84e308e21c5c35a4691998e1dbc64c81c303ae) (ReplayFast.packedGroup 6 0x1abc0558d52929306bc4dd8711138124d686390c9129224d4388893a929306ac4a787111291432638989a2a18f24e44a681ab134143163848f60a187003413850c181420af412f50bf84d20f7285ec5f7031d42ee1368636a1731c543898b44a16f1c543898a2086e31c7c1b8885a9f9f3f3c3df50b5811a0efc0ab8f84a1673ed4131485790ae2032858c00d012142be2d284e4a15b1b243a4479f8146009a3bcc50f0ab514ee34e87788a0f1e7c28345358a6a14ec572468188ca177233fc67f0d0218da855c6970c6d42a639b83daa14f0bec37150a59f6e11b2851c5f70bb91ea63ed87a88daf16f440146d18dae1b4431b509d8caa11f2424c0e3033d200e2f89026893f202c3f088030e5a127c0a583992139201e4038848a143051480d509f8e6e1d7a84ec0690305426e2438514a133055c0c1509785ea3e2a84ac58f0b3e05f2849c4851ee542462f085a30a5e11a4823502b81b2009a7f3c5f71fce1344073c47f0caa13e2070c0e101ce009a305c05f0c1519ee33d902aa11f17dc0c8470d82a6331c7cb8f9a868f0d1c386508d8cb20792845c153033d42262e6818ca10f167c0c150858fe2204a841c153030542061e18182a0ff05548204fbb82a63eea83ec6970d7941ee2338570a0f31fc442e8748a0ef00fc0c544a188d2179c250856ea0eb1c2c7b050038a02400c3a1507381d2067a838c5f1031d41be02a8090a0cb1cc438d9064a0db10a4835c7370eb115a62b484690ffa3d1a3cfc7f10f3d026602e8098a0d31b243a350678e621d0a832c6c70e85134e2698636a0c717143a1460d8b6a1832830c71b0e85417e01f8090a0bb1cdc2ee483f907e1772288c69f0a221362814c3a92051416e24385168ffb010c23d47e98be23e62272c4690ade13943f487fca08f411c2b747f98bce11a43fc856ea0b3140437e90578fe620f23f3c49b0fce139282ac5f10315414e0ac8026a0a31c6c39885fea09f1ab437f504d8b22067a825c4d10a2941262f8860ea08f3e0c40785f8a03717d40c5413982b204e2402c66d03f5002600488049fb71c9c3ac4fd78ca211f27d2c6e90a013e4e0f88fd68d4301243504f73899a140251bc5c50e7d214e023847c909b1b242038748909707b41c7484589d21772421c6c70a0120fe26a8026907700fc02185728c1b17b430648318a4a1ab427285010fd61f922c1c5b10b0506160e3818490531c7c80d481f86ca3f6a0e7c64d039d1ece0de87b285531914154481984123e4a40bc211146d1d160df8fa483c706f40f1460b838a3dca0f3c1bd03cd07ae0de81ea84c706fc131425f837e097a132c1bf04c909860df826084cf06fc133446d88be11b2237c45f08dd140e2fd85028bf317e430545ff8bfa1d120cec5ff03391d1e2fe87468e8717f43a145078bf6141a280c5fb0a0114162fd8504900f205c4034783907e1e0a3ebc84d0fad1f2642687c88f4721343d147e990761fa2401c8451005202e42288428b93214c2e447cb8f9620c2404c7cb10511f6e3e587da8f33202c3cc478590161e1230cc84b0c311e4e42587928c33206430c4805903e18622e4c8090b91161e40285869007200c2c34807900e161a822c65f03d306f40f44ffb8bf23fea3a4c5fd0e913fce3008ff28ee700ec3b9481d837e2072252c1c70949075e0e281d69f2f181c7cb4f8d8cda3e327bcc6051ef13e063018f8088f3118423c447f88c211fa386c5650e1904e62b3813883b3070c0ec41f9838a07e20fdc1c503f5184e30086128c1f1804307460d8c0218320fbc1c503ed07d60e281f483e707140f945798ac215e22b9c5610ae515de2b0857689b3119426c447b88c211ea23ec46108f9145e3018516891f118c2474271838e09c228cc6030a31145630185148a37180c28d451d8c0614723afc6050ebd1d5e30287568eb718143ad4c6f800a31ba1a5c1c906953d860e48f60833f181c0cf47598c0a1d623aec6050eb932862dd8ca0a0871084808481b838a206a7e0c29d1f813dde2dd8f769eeb181c7ba5041804e3e6c0a8817ca07f17c4308c6010b76184281ec13b0315069630381a4a0770fdc80a50398bee062a81bc017029140d626884f895c7036c21281a38c0e068a0d0c60503412b86570871315c540ce31386848343057421681a0a06317d40a3818a82ff167c0bf4fdb86be0d9c70a4cc78c0e3f6a650c60119411f9e66387e6a05f194c343502d83be39a23fcc7f90935035606780d5004d32862f7854d0c1d216665084448fc321143f0485790b217f442b87449fd3181c24385491fd140ae1d390298e3a1cb22b7c55f0add409e3008610a04b121424f47778e06210c4228836801300244058776904318144105023844a31da810c17b02fa055c1e1479b9f3a1e6a80cc72d0d8e4064423501f8c0216f430847eb90b21faa80ec6630dbd3f660e38fd8a037101c1ba44f788e613da80cc701107320ec41c47ab885218143d550178c0e1eaa80ac6070341404e72b82250dc90dd60ef8374a023181c0ae81a4872313442ee438f871e167c1c8500f828a055c2dc817ea01b17441ed482188462082805c50f01e9020e0448f8480f3020c03c8026a0130fc40c74cbf8c0e32fa7ddc607033e3e5c06781231f3605f27d1c5611f752a4e3988fa28f8b21643e244498be2181c0a985bd03421844224818e9523))) (q (ReplayFast.packedGroup 6 0x16ec2a3860ea39727040d6893aa393163430751c78d8e149437f51c58a964136826860e8adf179c2b751c3a38606b40d88936a38726f40dc892681af0ca406b807b0251447e23391929f133e2488f4ffd8b523ff2288c5cf0a2112862d284a08ff316943fc517d8d3a45f215cc2790571213638f884ca38305640cf50cf84ea433a814c5b320513fbe2f88feea2f317848bc511d8cc6320288ac66d2229442e351911c839f010488541bb8376073a154c037055146fe384862d0c4e1b8c385875ea37b054c7fa51bb8d8e43d43a345ff8e3617fa878c51b0a32123487851b9902620e438151b78a4e121428051b58bba14460528510906313342f58830a367118487c51b186620fd4158412f825e04a40458554a35b46b41ad83631c3546be19882b4a35b3bdc1ae8e28a357103422c51a988c2469e8cd91a5a342465e8cb8920a34718a43108684a3431c543898912a33f18bc31086bb231f17dc8c7519d87e2104c854519b8bea15ca8ccc4612326466449087151225466623091930e26465e38b8910a32b11848c9c5b50bda15c28c8c3f52179463e230846509f53d367a58ecb0dda3d328c2c23b03b1206663d9185103237ac10a8c82a31b118423185bf0989462e8758f84a313072c8898297222d460e39391828ae716e42b951879a4e351413d8d18a30b31ec64d8e090406395a8c1c1570b4146060d5888aa2ff06bc436517d853e1af28bdc40f08b513963fc87f70fd613928bcc5a30bf1413e29b904ea2ef0c5c35786fea263028c351913086e716cc38e814d20520ea442087c506e545d60d7892ea2e7235446b8636a2e319a4113865303b2002c0fb516f96d629b40d589fea2db07240e383de902f06f440b4c218c4a09c25f3cc2104fe2f9a8b5c37f22d319a40fa51678ca6090c02081d8a2cb01d48b1c7850f4d458631286bca2bf138c57245d58baa42fa20ac41508ad45760d88a5aa2b72dac0d78a6c963f1b1c58f51598cda07d2859c695059a42ca8abc05f03e5024e01f8092a2ab01640fb515380b207ca8a8c66903ed453e07e804f00e545362488554a1ab4354056514b9f7a02b28a1c0512285452633681f6a28f01440f451458d2a098a8a1c66103cd450632f81e6925324a451e89ad036a24f2494d141035606bc4945141939a069c4af4fcf81420af47e7831ea27f19b40eb513d80be03e289dc0a305da09c289cc03708da3edc0575137805e3d7a89ac69d053e1292853c6970cda143c8535133806a3d7a7e7cfcf04c544c617a82708573027c15c82628837106c870512f8b7a3fca896c6cd0e8d44ae0d581b113f12dd6299852b0a722dd2894c6970d71449e091855ca24b16a429385f890bf17942fc457b90ba217c3f888150a0215ec2fc51238d8e210c38f9078a24334a470182991d7112de0218651096e11f288fcf011d4e1bdc77f49b18d3a195c15186bc925b24b40d789b0a23b0b7c1384573828a15ca886c4910d0531ee63d82170416088c6324c7ba21a08741028c7aa21b4434633511b9c1a0a5469b5119807e0252889d1192226346c1408cfaa2270a1c88951199aa638a413f8e8ca22f445c14182951bf9445e690827d1a09445617781f4a2270a646fb511187760f1a887ce0d1a120a4c724510d8422377a885c23b1f59442632b81c08c1719b430551078bda16d481351058a7e14cc49951038bc617e220fc41f01a944062f185330bf143fe2f1852f0bf103a607480e3004d43f60e281c304a143ee30e86e2a1f317d42b850f78a3e04c286ec5f521b943d62e28500a1e717441ee50f189ae009a0c9c5f5028e064a877c80b0e59035687380d4a0eb0f7483a83d89fdb193c12840d581aa068a3adc0d101ae009a3acc54f02611b4e7f687590da61d6a876c3f108b543ae2c8859d098943a63208f5f1f3e079a873c15920291ea63d4846c87770eec1f88188a1cb1e1441350e38a1e1562829c4cd0a093e960ad9052908714c426684851085139629884cd1f4a1392870c0db0345437e2f790de9fdf152c3094fb98ec23ee481385911fdd201e403872c9f7317447dc50df8aa2184a283c4d90bb90676283819ca1bb0fc40c650db938243660da894ea1af17440c750d59f4e1e32869c6b30e7d432e86590d521a639e414a8d16a1ab09d414582891a35434e13e827f1a51432e8658e0319ee0a0c6f950cba19633d41478df6a1a309d414682891d19433e13e82811d71432e13c827719f5058609a8160a06f002c81b50c98d923ce24d2ca291512069c4d250c7801a00740a44ff1808e0792253c4b9094e1682332c6670cca1682774d0c71fe23ba2863c35306aa38b242bc8570bf127664f68a5d034e25ea4a4c9d9218d15be234856e926b069c4cb45e98bd217ac5c843bb87820fc41dd818f0ba217c44a4900d07ba3d8409b862d0292003449a832d064e09c249ac3c107e2063c2f88949126a116a4a4c4111292432486590cd8e2e2ef2865d0cb0e2e28aa865c1ab0e2e2a2a864ca1f176606ac54049498e2a25243898bb492931c4c51081ab150524d61f8818f0be21d8c1e083f10776104c39b90a907ba3d8409b87090c3e18b40a487590ebe003401f804508aa1d840c785f70d720ad413882f50252068c49a894913b327644df81af144927660da81a7150925264a481b5034e1c4c54349499292289c4ec8a0f07d6) (q (ReplayFast.packedGroup 6 0x2ac2958c0451f593f9e2a28fe6a55f04a4098854901f1477e19291dea55b04a409880b90a3e140a955c49b14054aa61049142a54f07240e383d88f372d143cd91f4a54b126c5ad479b8f362d1438990a113fd4a8e3288684a04b1214290849c9d2f109c7bc4375829e10141ba48078caa15c23cdcb4503561c4c5b588071fe616d48fa416b82d61e6c8124807968a1c4c0d58b6b02c63a5c5ad45b38b660ea438e8806a54306ac4fa52838c4a1aea92dc3f1217939de3549187050e0a4c73b47d980c21f62928c76308b119ee2d7867aa3bf09a4156426785a2099a073c0e709e94726188831d12f1424e2a886c29fc70b9419a4f9d8a42424a5a2c1a903621c4c5a28f9d144d2d1638981a9035a2d147f191c90e2a267a8e4cb45035a06a43898fe3239244bc85b51c9835a06a47f1871517253f8e2da85ed23923f8c49d51c98bda16d47f98fe31425412e2f785432392412a877c5430c1d2e162a986c288ef11dc8c947f3848e1a2a286c6050e4e055c84f850d0b411f8633a85af10161f842c08ffe8f9f1fcc3e74b4583622d1224dc49b24a24a7c92d91f5168b0ebc92885f1093647648ef90ef0e2a126c92885bd0be2183c28f920525420c543588713170a4a0c5a252a18e262c0a941c71d0b5e4a0a8efc49b24a2477c94fc14520a9477e38a92510be23e6495050ef875e06b492885f1093616f485087150c1e43bc2a5929ea1df477c24d92510dae496c3b290a10e2a1c9c2119291213e1b143898b850b5e43ba8efc49b24a216f42f8860f02ae477c7cc8715254306b494fc713133d4a5694a85dca53b11a45a0529b87e6064294cc7270846427a94bc65508f14a361f98188a4eb0f8c22250d38bd60fa4869525189363e7685092588937496c24d9274908f0dbc3c6449ba4a2065474b871323961c4c92887e9141614c433a85af1d2e17c41d790b70b6a4a1494491931436119c242849b0fc23e743f7884701823dcc7ff89e50d8a1c744f8873725194a4e9498444a52b1cdc90483dd09b31a9c26c5293860e04a2814c67520514a462f89204a1df2c0c5d28b850d6219d429890ee8f4b16d43d247bd88c61ef2928c1a91d2f41c474b87e9032a4942947c0ab1add3a5e94783f3032a3a5c928c71323e53a5e39b84db0d7e2b8435885f10c0247d438991930ac240c43618b551f9211f42ee92510a9619d4721861d1ad209fc26c80a71d2d4a3e94291f4a1df1334877507b8f161e023f0c7e120f6126a946c72708561d7a945c6750e054a262a586c2a50f011c84e52858eca441a3cec79d03094a0e33a872ca503193c341527f88060fec5a5527d902e0144338527b88060ffc59552798e4a1d7a587c3ff07f62c3a93ad2750e26289a93bc76d104149d60d4925b0e262daa829c6750a621c02060c5250182414a877c6fd20b220dc2c090eea4e716448d9527183f6122c336851ca46f186c91b47298c5218cc39491ee89af119426b8f9aa4df186c7f8526d8c4618ac0e281c30d06093a935c29f0d7d49a602a80eea1bb051486e523b877648ea92dd00924b5499e25884af04ae4236024908ca4cb11ec023818886e7077c1b952598e264962931c61d0c4a1a12930c0450d21497e25e868aa4bb0114910525b8e26489492cc7151769495e1458d52a4ab0fc49245253891a1682031c1f303ea018c33752519fae464a927c453031149363588317015634ca925c1c3038e0ab2924c45d08ae104c3b1524788ba115c20c87629faf12bc7eb52458cb213ca804c5f12011490e32792371901490639b83dca47f25940d389d28a17142c2ee523d8caa48f435c86990bb948f632a869b0d7148ee196845ca4731a7435c52378c4a1ae291ac045029110561918414a4671cf47ac52318be248be1fa818ea45b01540474fdb8ec210647ed522b854e1afa2c5c58b0bb948a630f862d0d71489e26685230d9a15ec3a4522587e213aa911c5232205488632b8fcca057034c8154fa384d60f722bcc5f51f4615e290fc5f50bb948760d389a286c30d84720521b87ea06228d7c3f5235d13f62c784fca433104c22c5217882641aa90ac0dd033d484e06e81a2a42319547f8520f8bea4812906c5190a3a121c2ae520b839a38a2904c6050e6e1e741ee5207827606222bccfc90af148161f9818e92b319d433b8958a4071b2c82990570dfd480629b86cb20a6415c82750538d96414a3bbc00b001a03ba396c7770e5947fe18c8315152147f60a08147004d47ee2718ec0a3f3382c8678e7ca3ef109c39b90bea3eb1c4c38a8b66a3e729b44ff81a7130d42fe1f990bea3e327dc0d38a64a3df118c2b185a08a0f00742b38506a3db1ac437f51eb8c4618ac34190fca3d332043279160a3cf0b94170875ea0ff164483f404b848212bc02551e59dfa3c2c2718d4882ff163c0bf4ef382aa019a758c68521d5110e758843f08863af2758ceaf08823be2752cea5087e10ec2218eb09d4b479475284411de5479621e84371d45468e6ea856d1df9463604491a32319478e32881e4921b0514486890f1f3547860d881b9129d477e2df919b028a12c40be49998a6e14cc2928998a0331c6c80c51dd82ae021c44dc3bf0305226644c889b004d476e0aa807f02f947660a2818aa3af05143e951d5884a40528e9c54920b5474639387210695473e35686750a6213342429058a39b) (ReplayFast.packedGroup 6 0x182489786bf1b2a33640948287010e454c24f82cd1b0d17065a2893e893f2b445698967093e275456a8711159e424c2e04967893e27545698ac90b83259c0d981a715c21704522449f95a617c42de9027093e2b843b28b450f56291224fc49f0ec22b5a7b7d0cf1ede3c643748f1aa19f3c7479186f51e4d37de6fb90d1219e39e26fbce031c5209ec6fb51519df238b41008e68959b126c58d481f903e2b3276fcb270e262ca2707c3631c1d384676f834f06ba384276fce1506aa3b7a8a3c23d1f8544b67d18026a24700b431e84970ada11bc962867c9f3f00bc8a38f9f1ebd1e761e9879c956f08e455b5117854a073a1c2c06307060e12889c6c70a5a1cc482788330e871fac7e98f730b021d0a877c5ef21dd41a62088458a09308cc8a850038e6241a22bdc6cd099a15ec8964fb98b2e167c0d191b50ebd019603281f6933f16f4824499d933e1c4c4ce4dc98842405a6d9c15500fe3e12563c75505fa1a9223fc65108fd2aee26e849508d91af613986bc956f0a940e04aad8d260992550c19f086122e61519166916f05cc0c445fd916e0d8c2fe48b7916e0d941ab8e10916f36cc1a98db68bfb0d9c1aa8dc88aff444c88b829b050a33d20cec03122c601d20ccc0a1103a031c3cc87b8832f079c0018262819f400c4e780cf12c206cc2fe40cfa31a2afc80189cf032e2a940d48a3f0fd245d45568ab703322acc0678521099a12144218f9d0a062b1c36580b9153610bc0d140cfa31a2afc80189cf032e2a943f481a9147e3e5c2f888b9116e062c88c813b031e0f8c0cc8ab3155a1fb43fa8f830fa215bc55d814723fa035406783ad07ee4a4a0ccd18d157e400c4e78197154a06a451f87e91f2e15447f990390b2244640cf813101b60cd48c69291157d065e1f890bd231a2afc55981971542067451f8199158906763f48aad22ea3ee420d8ab7158e2a6c20391228333463455f819715421fa4556871715764a249778ab7158e10248914197a31a2afc3f48aad0a62105c51f8ac50e2e2aec94492ef156e2b1c39886c7108615fc3f88197033221740ce518da006273c0db85fd954a0fc456284eb0bf9400e56290a10bfb1c5c55d45c99f064bda2bfc6c7090a17f4266884320061fb42bf85c90bd62b128bac54b23893ac68e189b322ea27ea3deccb9092e3c5a226c6f10dee3d720a8c0890b7e0cc43ac90a126024c241e091bd07de054422d840f02521134957800b00c205543de924325721312226c00d235d05460a883ef26121134806920482a30fbc98483c1077a428404483310eb216fc8c691db02fa05441a5861f0c4e3ac43b881e523be00348d8518d81120cc4850930126120f048c683bd0eb216fc7b0861f0c4e1a147f884c509124c1a83cc52520f149be262877110311e3e0fc926f0f1d4b8e20792e2a613022419881310aa64bf2983c3310252486c1fa8143235e4102982c143243546c604491bd255d1e3e3c781f90cd213128d7c0a325ad1ef604485bf02fa0cc48d791b1027e04a497f80a30f794c0e52086ad14714c0619881c3038e0fd41564eb181123ac28b1d16303754bfe3b886910ca6131297ec3ef24914bee02c81fa9d7f1dbc1588fac997b32f42288f109ca70c3c7294cbd9d7e39ac105820903fe3ccc65e8e3325f301040ed52f7a07a15ba96ac04f005603f403a51218c7e205c23687d70f591d0689092d48b833ee456b85c1220e1d048048764a5eb060c2cb859b0bb94bce3038680a5e3050c0c452ef8ec2441a807c3bd201d4bb633683310666442c00a81f6a5d700cc05652e9842e44ca973c0530586079a92bce011c32082c6f05121a5ce44841449256a2434b9c699829522414b9e14b8299051a34a296ad2e725aa33dc14d9120a5ab0a4496a52e79c1634141478e28a5cb10cc1d789eea5c70c8c1f78456a15b100485652e188661e6a96fc7270ebd4b761a28379004e074412851c581ba47142e785170b3a067a96dc3bd01051d5e39b8756a23f00ac31d84e32223125c236425f8142097a1c3c3870c15373e15192209b6b017403085a102ee0f12566cdcf06c636d2565c1b315c12b2656a8acb0bd61ab43888acf0d86147c2a58553159a2b2424284cd0b5e19d488f87e68d4f1a9c13845c18e2a2b3a24fcad315aa1cc42fe85bd0e36444456786c30a3e4b6c650854315922b3433a86c720ca121442d90030b82127a96dc6091596126c2248a44a2231c4456a4723a2220f121a3c723068d15be2d2856ea3b716fc8ed449f8b5e127a2b4c4910ad1325601b8c949f5f4a9c7d752d9884e427a96bc2b10ede0ab296ac29319f54b4e012801302914b0e09b9234a377194c2794d93879a0e52670c269064a0ac23a4c7310e7d1d1e67081111b25171e2b3856506950d861b08f1e89ef153c27b419d8e8e1d242e385850b0206727bec7490b0246ea4f3cf7d05d64b0a1d0c3b50742279a968c591072d4b3e85091f48d03158c34052cd850639fa5d2c71517494b2e33586e2a59337fc72482871a110e463018390a58f3c7c39e8f52a58b1f5c41252c389a2150484d4ff98c6e13247fc475d8e4e10643ae52c1998a38ec1018e6ca0f31b1c83c8f72a44f178c91352bf899a4ab295ec14502f5421e2c79086a577102c58852b98caa079295bc3b50766271a0f8c4691439019e0f88066a56b13548fe52b38936)))) (q (q (ReplayFast.packedGroup 6 0x2eb45c58bb915161334242856f031e0f8c06b40a5a3ae05f40c1813b014a1a7c0f78bad17162ee424285a50bce13942b741ef83de1c5c5c141ef8d5a0e6418380d115022e8c1f381ef0fea1fac3e88833088a1bfc1fd86c525322d0a0f7c0c11f3a2c8c362832925320f0a06bc7f70ffe1fac3e8850303361112068c5eb0ade42bc3fd85c510aa0f9c39f40a58f36129a04cc6d70ec24284180409380b2024a03ec0a5013201f436b8761259e261418b831315c247dc58940a5813201f436b87610b7a17c44cf80a50a1644bc3f4899f0a96147c0688b5916de2d4c5af86ad0bd6133424290a116ca169423487e70de220c2068c79b14ca298c5368a61099a121435685eb0e2a16bc33a8a670fce119c8cd40a591d6428438a88e281330e9405286230386071c3188099225e1ae415788c30e2622fa04cc0a500fa0c74188887110d22d1404c8866814b1eac03e80a5063a0e9406885c112dd034618e831101a247dc5a2894081a30c4418e91f712ed029630485bd0be21b5c03e83a5133e142c3999291014a47fc04380d7025203440f790408e674814188849e8a17181480b8fbb0e9e1a021d2c31500f907be0a1818a814b23045a28894813310bc80b407d8dae16f42f8809920aa05b403e84630ac611947bf407d933e1b5c82a8099074a021c03e817302da4a7c3b085f10602291405281a10f1d029630280a50b8e4172052c605014a1d3c2ee8c25069e308a052d0150f1d02662f891d9107e0e944cf86d70ec216f430480a5013207bc2a591dd06021224372850b0d3f2e742abc7171721142e2858b4d175a2e2c5dc839b07f6133424292ad0fda1fd47c187d10ade0d94222450b87ce1c5c5d18b8316861334242839b07f64ab43e7844489131b94389871509362e4a17fc943093626020f7ca450dae1d8418080a50f1d05c6699810f19390266052899f0fd2151c0f781710132006c01080f081330e9405287e9133e151c0f781710d3e20fc2f8809902aa1814078850b003e062c39a873302de19fc933918a813316f41d287e9133e151c052883f0dae17c40f781710e6e02620f7c5131489026634f860501ea142c00a8099091207bc3a9875105fe13647bf450b8ef603c2052c83f074a1b5c3b085bd0be2267c302901702a6067c0c581a1085e1d4c3a7818323de142c3f485470d3e36d42ee80a501e5142e0a9819f23d63eec34f850b0aad20fe1d286d70ec216f42f8899f0c0a153489791eb13aa405c0a9819f031606843a9874f0306050c09f814523de1a7c6da883e93ab1b5c897876120aa051452283010f1f06b4372c4a715161b6638b8a80894f1c4c21dc71515050e9621d86d70ec2181425385bd0786060c0a981550b3a165c8108145027e050c18083a5148a1b6465092ff0f1e1b94633835d19211b960c1859d02a61b6497f89d52486043c3728cf70432349a4eac1830b3a054c8c5926f25721b960d6810f260634ca36cc68b0db10e9618083c30fd204a434583a5232e033c56789d50dc92b3e0e2875b00c527561d58ea9042239424b3cfb70169144e08280ff1891129e2de86d70ec210ec8108143094e4a447d644a9892e44e2253c6d70ec216f421d9021028a129c34581a10a2612a45ff8bc90d3e309c10e868d0f36033a289c5bd0dae1d8421d9021028a129c0d0830112ce04a4289929892cf1a2c52286d98db234c40878c9a8db306b434644a78dae1d842de843b204205143f48a450602267c0ab87270c0a1a7c25381a1035a1b646988cf718920874067879d8e26290236cc5bd095212244cf86050342151c3f485f101fe05c407880a520b91a7e5ed8ac9179112a6302918288774a7c2f8818b0dae1d84180843b0d3e05c44cf925f02da05cc0cf84a9075e349c75480ff0d1a1e6c52244a98ec20c0492f80cf07563aa433c8b830e2e2e2a1d2c3010f3642e434683a51d5110ee2de899f0962466c25487e90d3e05c436b87610be2062c0b681730c0a0c0452286d90b421d4c07f8d27087634aa36cc0ff17b51a7e4cf86d724be1d842de85f100aa048c34f84a90962151c8cd818b02da05cc3d580f1014a3dfc6138c250e560c041d580ce8d3f0154049818a8a13138c89c448f850e37ca0bfc61b250505c694f86050dae14240b88d970db21b743a8817f18b233640948ac888571c544ce4301a3ea2dbc38b8b6482ff2fac4cf85bd02fe16840b6905482ff12a402d848e82e3142436286d70ec216f42f8817125324284967842b1b1a1b140bf816f060105fe362817e88570e9421d90b9085636420b8c69f2142055c0a986d70ec21e745458b6f02e22d323cec15702a6428436b87610e2e2d945a18a8102e30e6c0d68d8d18f205c4094469f8b7a1b5c3b085f106021422181cc59021e3362180c605084e1cdc94c830306021a040bf81c504de3e6c0f78059210114262f88509031d14363898715164914261f18beb0dae267c2f885bd0c0a1cdc1f985dd03161e7428689671b2e1d5428483e1237e3d82286c60502ae1c9c21192990a1a168434f92ca82ff109c181909f02fe425411a83c292cf363c1f987370be218145f585dd0d02267c2de86090f3a36244b3818b19b205140a189d500fa3164564c10f148b267438a8c7880fb04fc0a18173011a01f4936802709ae13542ab49d597d6018c7d68d871aee0b3413f849e92cf) (q (ReplayFast.packedGroup 6 0x16022d9c84f0fbe22ac295849d10f621cc3b18013004a008400d9299113222c41d4c71d075216ca439c84f0fbe22ac295862f093a18a436286df0b922284458857d076a16ca3efc49d232a16064538711116115f629185e30afa16042fc90851ee51ace0db887a893b12742f4c62f0c42463c39a86ba8b931cdc30284650ac6428a24ed1a9109e21cc24e8919111606ac0db88ad11da104480a85912366465a24ec88b11fe13342f892910fd224848ca88c111ee17a448886b3090a14842d884690b9242bc3ef849c90e721cc80488c290e7227c4458873036623b2461c89f111621cc0da8918913f21cc44f88ad233206bc48c489f8042006c84589d701e5221e48a8711124915ee48e89010af624922d9c5ab0bca17e4408880b08c23ff4388889f0b66229a432c1b703722192430c861110d16ce2db90f8829b05342d948a39c9235bc13f8e9a912706dc4474885836e224a441c0db211521b6441886c885b10b48084883836a220a2bfd1890afd21be4378e0f1c2121be1ad8e1090c306cc437484f9212230c2309193109e221443088e1036e2412427c909120e11848cd884e90c324244618861120a11848cd91b3110a16440d58ff51145230e427890690c3241c2309193109f1c44481484184864be2400ccf91a320a046a247f185c6075a3eec63d092e00ea24ec16509391b3e24284691061170e2718d568b5f1a543674587806e02d229ac5fb090a157c23488010b0e1f743f885348a4f054c90a441f9192149c465441b890a14a436390f520c103561008ea8814b029456e80d5197e293a06ac86101aa2772052c86113ba029452780d5835606a45708b09093624fa052c41b160e2c2438e80a50b5e21844ee814d118a230c20f8ae1036625c48ba8afd0bf6121442788411fa620042af85c316063ecc8188b0d08520352427c86113ba40a4584441f88364024583441b90c2277446288c3036e06d4570897108362c3420f9031109d106e20d8ad50e3e101c20d8ad524b610440d18af701ba489c57e493fa4b62bda430d0a1109f2c0c38a8b088fcb0ef484c47d1808e3f5a3d9c4850a420c4436590530e93415c7b947439fa61fac363852d1ef911261758338814b25a465087b30c1211245708743035a01f42f891cd063a029457c8aff14a2422c4eb80b9093e480458640a59942112457087430be247340528cbf0e910296570831d00fa1d244eb80a515ba26bc56c4749835a291c52440a58e3e2b841fe85f10c12127c85688610fa20e6c052474388922b84650807d0be21fa48e6896b12e625b44b885eb07ce139e29286ad0e621d243638743109d11268de84e708921fa449f4449994246f42738a490be2473422444e7994218242f887e921ba4734273844915ee2bd43888af089cf25ac24d896e889318243f28a4b09ce2c24224849b149d292e03e86091616112424d8a5089cf1cc427347e58c122bec224849b1495139e2f586ad0a6e133436391130e8604543f284e6948f0c740d68a4f2226292a4ebc15323a925a657587b315da4a7c3888ae88f672b2c4eb900915c225a45659009159e2b94575879b0f66291a567cacb20122b843048aed0d5a2f245678a4722ea2b9c2928bff093e1b2c1888bdb0dfe20cc3f58fd31ee6160483381a308522bba5ffcacb159e291c5718bc897d710bc8704acf9596275c8048ace97932b2c4eb900915c225a60d9896895972b2c5e44bdb8a4a02e406d9203093d2f264ee8adf8e26276a565d00915952b6e17582e903452b2e3f48acb12e21c4c4b749af95b6444c56f47f5968a26ba29ad02500d21fd2297c53512d614bc4b44ba1813a166230bc0310c2d2e5672f82171ca12e0e09881290a1e03e2592c2f922b12b5e01f814895a7011c23d4ad182ee05bc2d04acf83522b82532c5f10c2503de165805301ee030c3cc87b094c30b948a44705892e00c43589120807700ec3824a1580a2197c10881e8846708cc7fb49d580ee1e043eb86b108d9250612281730795238e0209184917f010c84e48958056137c30b48718cfa439403b486989be262241fcba1107e1c445ca483f886620fc9428b9a907f06dc8508a148fff417c0c547e78fce15ba3fbcfa50b410e561de872707291fd624292be8fdb4494366880d0fd63f4c83191b68fcf1fdc3f58f9c8f9f100491347b39fe6437c2c890048ef71b5c3a9c07d0ec915ee2f185230af51d4683f81828e6b17dc9024733a1e6063a385d1d1242d1a7e4a98a99035e06d451890171389185e31f91108b831cdc21483dc8b33043c05641978cc21a5416681968a1707547da80f70c2e1eca255c5990b1a16742c98665049212ac34345038a0637a410892c08a07072c10e92c089cb33547ad84971e91129e0188cfe891307d48ac927887f73cac74782cd1cd10e9621780ed0ebe176c28e859d03490bc62e38f610e1617720f7c0e105e2439a06bc05f05da07ca04cc15520e501f603e8099214229143d5878e81a31a4c04f80b51f96098a060c1c9038e0f82052d275031d01f603e899f0c120494897908b214212242de86d70ec242842f8899f0a3e01f404c8127225e1fa42a581252116029434f815701820e640bd813b07362cec5a18b4d0d5a0342060c1570b3e0c1c0c5813b01ae1c5c5408ba317062d0c1fd83e7088a1f343f580c11f3a2c8c36292d881af) (ReplayFast.packedGroup 6 0xc1c5e3835d0bb2175c2b085930b2a165c24f833b11da147c46f821d04063064604881b23ce0b94170868b17d2067c28e8c13095e04140cd8c15133a25344a889470ad6406246fc02f0b2e23ec3d087a703aa1e1432e8be9033e013c082893d11be255a47dc03904e6192a476cbc7005e00e413982d511da192e3258f5e91db305c2eb85930f421e9c0ea87850cba2fa428b804f0212257429480748cbb0adc17582e3183a450c6044553821e2f6224fcbd901f62f1c24f81250aa615445f4809d0cba08743458c188cbb00bc01c82730ac2452c3d38f5f037618e423c8c14893f17342c4860e85ab2f1c2c98589043a080c60c8c090d1619a424f40398b26162447d88ff120200e40fe82d5178e08741018c1918121a2c334833d0aa6127e95184c085ab00e40fe890111fe23ec19e85cd0b12049c307403986ba303c16a802f00722f1c4818bee85ab23fc47d835d181e158416a833d048a2f1c5648bd885ab241c07d835d181e23ec47f8c1f1202241460c865d0c12192c2cb8ae115223d7c122822f06521e9c5e38c09093e1e140288f9f00ea0da41fc84991826305c09288ed17d20b5460e490792022f642c4829918363fcc35f49058b9a091c3458f990679240e2b0856702e62b5a32ec65f0cba302460e822f1fc5240647f876d183d23fe47d88fd86ba303c2288363182123ee60588fb05162f6247dc0a50ac223de38b87131601158e2b285630c9e42aa47ac6970dc523ce2e6818a91e3013c083807491db0ba42278755154123962e6818e81cf175c2b085cd01ce11ea470c05305a6078a2c5c5890b15237e0d4807291af1ec43cc80c691a709dc6a948d191a2234c68b82851a51234e14d82871cf123466998e7d05063ae2467ce77230e09e474448cb9cee3aaa464c8c905160a4c13c8dfc9193232468282751a41232613d828d19e920fe41f8b5c918f186c30e86e0918b158490f48c3918614dc299898a9187262429f8b7689bb13746b08f3f09c23d1a460c5d70a2922f6781835b1e3d137626e8f5309be35ba26ec4dd09c6359a41fc83f173d22c605180ee903f207c458835f06ba36da437c86f1c2122d600b801d01dd21be1a9886e91630d6c40f48a789224272130c695059a0982450c0770a7a01ca44bc695059a450c7e8826287af0f5c2ee48738056044c03a486b846221ca2bdc31d062225d2237c46f11ae234c8ca8711119d11be468846f0af621ac463487f82764242435c021036e06c443f8527112d15ee2bd889711a211840d591a710fd15ee237857b004111be468886b08de06d40d7887f237a225a237c8d110d606e446342d1892e11ba0ccc2d1033102fe18980be8f5300f43d4489f8056453a44ec41121d90e560ab839491330fc483448938c8a2aea447c32b25d9222e14592e88a770a8c29d48878d2e3f92253c069094d00ee324803a8d4f08dc8b545118bae144226cc0a709b116c605386a684970bb40eb8625227505ae2d8816a817f02fc900404b8496012a2b4c4db0ad1179e2f390ae910b0ebc95b487b877a115a1a3c739068d07962fb85f503c91ea632687a9037521ce02c8a60909f3d64724821d19a50bee023814884270bec89f4209839a31a470c82111bc1081e10382092026088410f8c828413081c63e8e510446397a103c207042608241058caa8427081c64882111d51081e103820f041a326a06ac21301aa495c103820f1c11084e4278b950426086c72b484f9bc2377c1108dea81ab07fc10280d48fdb181c2ee859720291f7e88289370a6e283a397c0a30345155e38985568c5f33b41a78cea8c53191c89b46218f261e222dcc61f206515ee20892128a47100480143a58dba0e92012cf4f1ea61ba47aa40218042004e8d483f1002600943838188893b1c444ce441f893623f2010c49d083e008447888e9232a1c44472402180422d1424e441f893a00843cd81b122fd0086010841f093a1c4c48e40218042465400980250be23e42010c0210c0e054c29185b90b7a15ea2dcc5230042054c20f8607093a32fc39485b9121e1c4448e45238f56008220fc021083e12748d092731fe9107e010849d109e1f7c291841f11e61c6c47885e5236616442db88df0fda4754463457b997e1ca220fc52308c2466c20f842521c2219220fc523236616dc2c887df0bea11848cd888525e61cbc24e85ab109e1c6c44985e50af6107c81d88568af71fb43e788f5240a467a291c7df0c12213c31786330c52188429192f30e5e21ec439888b110e45cc20085e90af5222e24e871b109e222c4478887119d223e3e785e911f5222e388849c90e721cc24e487b8fbe2494389849c8a471f7c43d849d109e1c6c445852311e21f3c44388d68a47213c24e85ab1116488c4068fd30a46164481d9050911712742fb89010e2223ea443c42521c2405c43245238fbe148c43dc8870939148e2fb87df093a148c439c8e50e2223c2291c49d0e36177c2e885ab109e21cc48988fb0e62148c91187cf10ae203c46783f7199242fc86988bc90e7127465f86070e52054c0db8711111d1f7e30486b3a002167c3b6906c8b0316047f545b3a0da16062cf900087531acc44e40218b0221ec2d9884f0fbe22ac295849d0b56004c0128021003622c42f285f9101a3f4c83288b510420ea444c4581893a11842c045b3893a11842d98581a336))) (q (q (ReplayFast.packedGroup 6 0xe45fe8fc502ce12c484688e50bae173427c82ab0d41059e01c8bfd11ca059c6078bc7005a302c0f386530482072c7e1877124c200a45ec8273055630545f781111836138c3b981e98fb61e4405b41e780722ff4472802d181630640f38c1900722ff45e385930b121a8460a84c5092e08dc92e81e917dd08de60a8bd9005a302c2eb85cd183613ec149915e83d32f1c01c8bfd02ce303c3508c15092e00b460582230ac215b43ee8aa915d21f541dd822903aa2d3c6048309102d079e15586f71835059e01c8bfd0732059c1af8bee83c715942b385950b2e364c1a541cb8482076a0b3c5610ace165c2c4804502cb060c0a4402d83962f1c01c8bfd02ca089c6048051047a306401681fd17b200ac1538c1b054a17642b285610ace0f7c087834b06d241143d687b10fae1e1488f8075182a12447e2416580722ff401682a50bb215942b3816502ce0d2c1bb83dc82cf00e45fe802d054a30441a98c0c82cb00e45fe802d054e306c1528c1117b2072c5e38c0f0e7a05940878963066210fc553416580722ff460781cb178e08341128c09183219a43298684805b072c01c8bfd005a05940fe8227047208f46048c0f183218f439592451832197c5e38051182a00c424b867d1046209c0ea878503d20e7c03b416580724ac45fe402d80722ff42e6802d181e059460c8653156e06420b2cbef00722ff40168c0f04723eac60a856d0396165c2c4817d0b2616240e58673098a2f1c60a84970ac20594502402d83962f1c5f7802d00722ff42b085970b120e640b3818103c607f4113823d18123064028865f0c7a1cac8918c151f8a124443841e383962f1c0b3803917fa17642eb85610b2616547d58c150ada272c1068225181230648b8881b05ca479c60e851d14461b1c50b41cb80722ff40e7803917fa072c60782a506b630420e5c03917fa073c01c8bfd039617341528190839701042b0856702e60522073c65f25cd02c602192b880730d746078039120623ca039c491012d00e601c8c17178e01cc5f48109009e00bc07384910162459447d40b1816200e40e58c0b06ba303c12382d481cf072c605835d181e1fcc05840738072305c05881cb18162f1c017881b1812080c02888fb0f4e1e140f180fb00e601d40b28491092a2fbc60a804701cd078e5e380b10396302c40d8c090406078c01788fb0f42075432e835d08e2303a0f1c1cb11fa302a01cc1cb18160d7460780b1048e2f1c01785d90072049440d882b1812080c47d87a103aa197419d845107b900e60e58c0b06ba303c01c8455183d00e65e380b10396302c1ae8c0f048e00e419d81e311bd00e65e38be90162072c605835d181e091c01c80fb064a2f6404e81e7040630248b4837906aa30320f3cbc7005e00e413990d511f5078e5e382031812072c605835d181e02c412381e70bb2165419d91e70ed6307a058cc190162154c5e340b1978e00bc10e88fb0f4e1e147de81cb1816079c01c827306ba303c0f18c17046e30740588075009e01445f48c09045e19b43f840b189222f6415784db016202745f481250ef10abe5e38497182a12442b08ad311e508de1ae8c0f178e00bc0e58c0b043a23ec3d3878503c6305c3d081d5046e23b43748c1a846f078c60b8075009e01445f48c09183e049432e822f08aa0cea0f1c49900ea013c0288be9181208bc10986ef1839072e0e58c1703c61bcc60e41e38396305c0f186fb1831078e5e381cb182e047c017821511f61e9c3c285610cc6078c2b181c50022302402880750922125423f8c1483c70c1c32d41cb978e00bc10a88fb0f461efc3d387850f42075418381cb0922241c60c823717d2013c083807303c615ac60441e382c600e4139835d181e0b0c0f1831f06d21dd211bcbc7039608dc248802f042a23ec3d38fbd03ce00e4139850f0ab6155407d84db016e2f6211bcbc7060e072c4838c190922127c60e41cb978e00bc10a88fb0f4e1e14183803906ba303c0e588f117d22f64157811100ea01446048909090230620f3cbc705f6302c0f382371832241c4824909981600e40e582af214e1bc460e49078072072c47682ae920b0bec5e3802f1816085447d87a70f0a3ef401c827317b20444480c07511ff000c0564237981600bc10a88fb0f4e1e143d081d506ba303c2ec88ff11e22fa44808c1d058a302411b866900be07e41bf837907c1240610a802f11f61e9c3c288f117d20d7460789011812014408d8074920308dc10948ff8922302c24f8c1d0cc64a0432dc03903960aba2b5c35d181e08dc345449f805e085447d87a103aa0d7460782c5181208dc3348cbb0dda306a162c2c52551079e017821511f61e9c7de87a103aa00e413985d70ac2173460b811f0df6306424f8491092a3054328847909b613e45ec92810162196c33486630006302460e82c503cd127e1ae8c0f023e00bc10a88fb0f4e1e14478807517d2014460482370cd2084c6408c1d0dd6306a17dcbc7005e00e41ae8c0f0ad6127c0fe824706420cbc11788fb183230243d380510f0a0bec60b849910e62f6217dcc1f005e23ec3d387850ac2159c47f8c1b1202125c60a8bd9021e01cc0b1816505f62fba480c5d90bae173403a86e9020a30745f4850f158e1fb407a48ff97b223b4087807491db15842488497182a13bc94b456b8b9a162422a9026893f) (ReplayFast.packedGroup 6 0xc26184868280f304e40a98cc700f10e8e51583a31699214653d848514dd20d6883899c8dfb1bf482c88350b8a2142366c6b10d5a02922bec6cd0afa1f3a4e7c561100e3f824e5cb1b167a077c55849578d5a255a4e4cfdf0d7527161d689be935f1b1c3f349ad88d23c5a4b9c4010806295a46cc39b07562a7a237c8d908de009a4b8cb4b1586077c595496f88020c44426839b10b101962d0866f00c925b6027819c92d7121429087f888733c4421c8ef891fb09c400681d8874b10bc0d290e7004223f20d2c42f074a03b40d249698cc643ec099496584ee3af24b1c4291ef125768368429034b167c0d243e188520f824adc39b13d9256618e831912bd255e29986fe92ab0f144654953a00216447f945058dfe20cc41a87eb199228dc28249518d6202924a3d20d0ab10dce33b837292871bbc75b493f9d92125c64f493d97221c4c5c9492588521cdc30385f11f724052490c6af0d622ad248ec91d1242389c14d8d0292430a5c14c8d50923b35a472182951e4117b62f685b506121b4a48ac91517621b2c59749158d922c7a26cc4d90bb9244e2da88070da5244636591ce872317bc1c845fd8392070c2fe490f997238b410e8f249213355c79482871d1d241e1f5920a920b0a1c65649039b860d5c74f4801910a0eb41d589ce8ed71dac744880104fe386a47dc88513dd1a0601086030d01234e4698ee506ba384a469c34f06aa387a467d15722a604a2232c8cf11f509de13b8e8f051e348a13bc27904ee355a231c46308ca1454010428b9bee0a2c4698277052237f2469ce0b050a37ca145cdf721a20a5c8fc42898516446c144828f1a110a2e6ab8e2d05163af2468c8d11206241413c88d2920b240c746828f1a41240e148829304f6346a47ec0e10345123e464848e91f736f46dd829319cd233e4678279050e3712467cce904f633ba465c8cf119509d613a828b1a451dd67068e7f04fe34da247c77511f60a6424748fb99ee0a0468b48ed9a12383413c8dfe91c30a4c61248df91be0d741af8db891bf37541b38e1e912f08b47e1487180823eb2423c27919e1210626685e6851b21041468293188d2106639828b18a520ae183811f020e1d1a411c307221e0a341458d6e8fe7102c22b47a588261a140998725213d184e33491550c250e5620c83948c27055c7c2868a8823176496f440b86460cc419683070816104420684130f4a24a486e87350c26254c4aa8965133a256c4af884d0b4614cc7ea91028c27184c51881af1531184e49490dd0c2628f45198a43147628e429f85a322063f544264613835e184c5618ab10d9206bc426885d1072413c56047a5881610442278331065a033c883842b0f3a28ec0d386d713951e7638a80ce8c23038c7c044118822102e2058331065a1cd430887f28ebb1c5c4ce46118c221c8e38980ce8c232ad452081af0936033a205c61108a6102c198832d21ce405c65f86c1053e0a748d6818f232217c4391875d0d5a2b040da89d08ebb2ac40da89c88e47256c35689628d830f6436083dc8dcf40340c7469f8592097c7e888e08d1b14fc299895a8c2725540d78a9e8c23102c1fa84588817115430991070c2211441918331065a1b5c391868d0d3e102c65f88228817102c3738717197e28ea373ccbf14811a7e54d8a9d0e222a5a346d0d71fb5184e308844b06460cc4196869f0c26033c1e390170dce1a3449e840512a91b9e51e8405153d1a360d7879c8c270ef465f89288c230cc419686e7077a184420b89288c230cb4198832308aa112c37383bd082e441c067868d0eba3f6c2e886110c26143480587a48d1b1a340674823a47e290a373c44b065a1b9c80b83c68dcf0cb441187b1135a1e743734823865a0f1c06784550dae208c0d7849b0e6a2ac2411c32d06621fce067871312c51ec60b183c68d1b1a343d889c5034e254a346c929207e1a2c3468f328f6324a488387b1133a1c444b147b19252069c05d89d31b5243248058a648f4b1a2c7998da912b202ec34647a38eca184a0bec15302f91de639b83e08eeb23247058e7d04fe34ca343ceb10d0e1dd40da81a714d11dd675881b30d0d1dce3b987751bf20a1c67e477585320a0468e47739ab638c413f8e908ed7200414382991be91b7e90482708da7464c42987a48d0f3ac434381b70352252a343c9830356250a32ec4292151196e17a80550a1e048c2cc463d8c8a00dc2364599814603ca2b8c641043a3d7a2b5c051040601d22b1c61b22c10b3610882cd09f1156e04f820304fe225a2a9cae50d5e2dea27cc02b24f9127e329823d0d0d12066b3810f199511fe01086e30da61b7a238c22d04250aae32b82ab09e50d4e1768128861319442b842fb8b56168c5dc42d58a7e25fa15fc15725b501e603c817c855f1c4c38b8b42849f195c7f6420b97f215b461e40e78416039a11bc20b108e039a110c2c30f5d079e12780d51521078e7de859883a700e40b3d14b0f7100e615f9144805b00e45fe8167108200e45fe8167008200b460585d70aca15842b385cd1832079c60a8bd903a6240c11f8bef0ede15b460d84fb09c62abc1058357181230341bc834a83a7078c01c8bfd1832303c395802d181608845ec81e7182a175c2e68657183613ec14984e31566074c57a41e380722ff44728167181e0104348822b03c60d3c60641e78ac2)) (q (ReplayFast.packedGroup 6 0x3a3c7948273013e0acc5568fc90f723c5c7de84e30b0d039639b929480ef0ebc4e24033a0e200ca031caed136900ce0198cbf156e09cc019819500ee03ec7cb85b3240a2b8c6ab86c70b9e17d427f80dd1fd249946d392711e2e02747348af900c600dc0f0862080ef2adc5578077084a03b41348f750d8101de12f8ab704e60394130857b1d7a07c40b180771df20e6c1d78b4680ef07f41228239048e08bc65c8e2d1e4a39a4028802f0ae21e9c3c280771142124455941f183e2278a130c25f13062d5c5988b1115de0c4c78f826116da1b24426885d1072413c5b5426192c6438c4ae40e58676039475e425f956e105c44c889d065a46f41e341f1875a256a083c5a50a6903ae27084df15350336958818880d744d46d34063967a4a7459c403398762adc139806b01f6355c0318ebd019a0adc1348ce123be3a3c32b809f0e8a1ee47de80ad005200cc01580371bb232e478b8853242212d40f289ce819b018c75e806b019a03ac75e80cd03e2126c0838b2683e327ac5ab41998a1e425a083c311154103ae52b831114d1033675e8ab71aae03ec90d845b031e104c20685f50d8e48ec4678e69139603345618f1f1c5a0ad42a481ff252e2ae44d68aaa80c701ac55b8d570662018c092818f251a3c7c2fa80cd14ea1e6c5cb40cd89be138478b92111e51018e0358ab7064a0cc41fc8063019a208436380eb031e173c2fa91d324ca3c5c0f881a916ae2d8c2348b5081d73ea40c7879b0b9e474c57240cd956e0c9419883f900c60cbc1e18ef911b22a82031c3f7064a0cbc198830714ae29a451e806310422a2406689bd076e11143e68fd30a462a1a066d0a100ff29fc38b8a8680c728f452b8c39187610c452e81df1cd22c94031858f0ead01ae55b806b23ee01fc75e80cd0d0e039407581071e2206641df84391541041e75e80e5156e09a47478273020e369c17e82f71e5639a413087b706de0b143798406820f3af40728add021a041c20340eb92960c7453440e581ca0c7418d8aa281cb25644c140cd80fe45ec035407f956e01ac1348e8f056e2abc27f827306461a1c03f8f11254e43cc06680e501d60bac1718f2b1cd2198463f87bb0f9616bc12f84031541097e4558f9b0321033655b807f217e176c13483d91e220c8c1908e8f23ee0adc55784ff04e6369c90680a104be0b9436d87b70f7239a41b7879900a603340cc83690d3e07ac32f8f250d16055c61c8c3b090e16fc2d0868506fa194c8a84199a4fe2db42048b3080ff2adc1348e8f155e13fc13982e705d20b846d38f2b241a39a42ed805322da06642e78aaf031a041426b8cb900fe2aa21fccf1107f21ddc410897325762db23bbcb0f15410fe652b8a6912e60fe44108a5c80d701ac55d86871f5229fc38a8f6a880f3c7c65c808d0ab901ae55b840700d63af455a8ac880d70cb420588b51e2225c46d38777245a32e455a894b00d626f24b8c19b15e6252a45ac413081a3b7c4d289d90d92077c7958b251cd1101e55b90dd2476101c75e8ac915ba0c6c5744407956e437491d8afb0816101c6d388b515aa2aa245ac8b521ba48ec22c83bd22ae1b04734826b12e249a46ab89dd021e32e256ac40d0896455c77c8e6922a2272c106820f211a0a9c65c8f25097a1372203c40715aa2aa62ae8aa91e3d101e788845903360ef452b8a5d080e2a2256ac40d1dbe112c6d9833715ee07cc2058ad51cd2077c52e4afba42e20848ce87211ec2062257ccb1b162a11a45904af792f6257c0f9902c95eb369c579c0ff1aad0cf6139833c8b87170c78b4621815a18840624aa9955214c44614af18a622652577cb570a6e260a363c6a51e562bbc36486c695df2eac3658b2a955f156478f8999155d2bb69558a0883e3283c0f88a0695d72e6c24d8bbe95cb2b949328f1695d34acc0674ae788d22952572cb97176611a45c34add93422b6624d899495ab02ec76f4ad393ea126c4fe4acf9272126c49949e3878a3be24f0c9e10936278a565c27f1aad2b2652b831312951c0e18387029587423478b803709c6074c7944abb9576126c7b54abb932a06b45ab47038e0619dc2054ab78d7e293c7944ab5956a126c4a44ab5932a069c5074ab38aba3c7a557c9950ab22e3c2968f1e955326542ae8b770a7a3c7a2e1c5c31e512a865ab849b16d12a7e0d481ad13a7274c49c498193ea069c4c04a9b9e524a5c78b4a9994c61ab45364a4f949e25445cc41d38d7e09cc4d886571d1e44a404f81d31e552a5e7e5803895231ab45ab4a518dee3c92527c6af0d5a2bca525c61f17a129265b7879b14d9291e3cd89b293f327e438889fc948734f470a82991ded201e40389c88d8f1b1c58e4a3790e23eb4022817a940b1abc3588a1290b71c5c85b8a2a89a71abc3588b5a88ef11dc2694829899228123e3c85b0f8e20a24eec331081611544bd8975080e2772519c6ad16b125ce93d8973151127ae1888b1a93d327a423489ea883719d420d4a318a524a2a20dc6c70e0220cc3f58fd30835281685d83dc89cf17ac273446388c643c2400c43310010b4631f82d09127049487143e18e6e0f822b8c02f0ae118f6271863c911700c444945d38c82222a288c5d30a2127b687e92dc93bb07f465e40f7814203da281c0690a0507be0e381ee93a72d1449349d189aa3fe2194c6a1232507b60f6832904a1) (ReplayFast.packedGroup 6 0xdc64387891f6a43020e9cebd1aae3c7c0e984df023200dc11880b70c2a18fc3c48f251f6a22e40eb8e8e845f124412f8645052607a4118823302023c7c04f8da7045e3a3a131c0b5015e098c79482a98cae0a9c4714263816a02bc04d84911aae097c1318f1f097a3c9415482b984e6073a154c6450066182411986e9013a3cac4498da684c7098c139828711c6459c747861d1e4a12946d381e1813a0782131c64504661bac04f809d1e563a3c6d3829d226102d60578d57006e026c24880330c1238b432680b51d7a0a241188f1f097a3c942e987a71f7a321c130c6f11b4e3cac09190e2846300dc08c84df02cf429405b40b59aae026c05780b51e5238b40b3827f24d63a3a0f0c10303c1059e6ab809b015e02d4794806b1c5a193401b84910066182411984df1e3e12f425d8f2524d63a3c1308f2b0462369c57a8167103908c661c8c3b00aa08c40fe821b040a3be473487f105c607cc1c1866e84631a5461c8c3b03761e840ea8fb5032e098c73482b7059e08c43f891571e220e2c3374261912621ac6d38e69040a142c3d081ba846700dc4b3846c816b38b401b849104be18f414c87db0f2202dc05a809f013a3a3c6d3822f022e3c7a117c4bd0cb63c9410fc6e91e55074e4d88964818f088c3c186f100ea23c479580511b4e429c73440af9aae026c0578ebd092232e4063811103d23ca401b81d283af027c15c82631cd20adc15e8669045a075c6d341e9806e0a4c27181e90c79031e6ab8ebd022200dc7168289042a06ec0ce87a70006452a057c0af245602bc65c8d57006e026c2488f2909c618f43ed87910f0e031c13982871d1e3f04734821f1e4a084496a8da70dd244c4795421f8ca608f40ec81f1808a0622063c10f016d02be65c8d57006e026c2488e2d0c9a02bc794806b018e3c7c07581e380d607c4792857103c61e9a0f8c06b00661824327917d1d1e07c4056878d1f4e44dc1018a951cd107c607d80fd0ab2369c287881b045d031e08984df227102be7168cb9006e138c31e82990f521f6c48782030f2239a45d0881b1b4d026e6ab80af1d7a026c0638f171f921ff402184b71c5a0a248508f25006a174c3d38fbd190e07c46d38f1f024641ba0ffc2732441061604e80e700a6235a063c0c71aae00dc04d80af1d7a00cc304818513623a3c13b81ff1e3e157407d81d283ff027c01b811903e207843c48f251f6a031401c8f2a830b355c01b8ebd006618247168289030a1e9c7de8c871b4e07c48938f1e83e3046413080b6830b06ec2e981fd03fe3c94734864f1fed031e0638f1f1aae3ca427180af1d7a0a4c01b809b006618242ae80fb016e1e347d882a90dda3cac0c28a51018b198c06241859aae3af47948293056a1c5c05240c79e5202bc37c8ebc818b090c817409b818a3c5c1db8cb9015e3af40628f171f9238b410a828908c207c46ab802b022230e461d8f29056a18a43d38fbd190e02b46d3809b013e3a3c0c49265038e011c2fa81410eb60612062cd57015e3af465c8233018a3ca478f802b022200cc304855509fe087c4d88e8f04ee027c05687891f6a1e4c01c8f2b0a1e369c02782bd018d087e2338d57197200ac75e81111c5a0a2410a864d1ebe1e9c7de8785015a000c04f80751d1e1ef434e8fa11e49031678f802b022200cc304829309c602dc3c687891f621e0c3c986170dda3c94795855509fe143c6d3804f013a031406382b705860b1c7348f110d4e3be410f81ab113d08ce0f880af21ed07c60578cb9006618240f88ab31d7a355c08882331e2e3f2494b8655051217d4429929b0a5d0b1629982c48467125443441f19aae32e401982f71e51078624981e0815f02bc6ab80330c1208cc78f8b7504c207c429f8f29058a01ac0908189245600fc716909d1e2e193489c84931e4a09243278fdd0956146a119c1270ab907c60578d57063600cc270853f058a04846d3809d096e3c5c32285392271078626f863f2271064e31d84e3095102be65c8d57006618240f082331e4a02bc78f855d024a03ec0c48da7009e064c9438f16832748ac65c8497197238b40f8819d01d709cc35f40af9aae078403582331e4a32e405784df01d6064c78b40af822600ac05786ef0f1a3cac7d38fb1112a3c5c7e486551c5a41f4139857080d7027c04e806b1d1d08ce65c802b00661824327917d04663a3c734809f00a20e6c78f855d0aaa049407d84ff1b4e0b2c06387950f162e84139827f0ac6127c716439b806614cc65c81130c9e45f4747809f005602bc3c68fb107363c5c1dbd2970327064c84e439b99721254324846c83c332e46ab80330c123ca417b80fb03c23c7c2aa812509fe06246d3839b076e138c78b84eb24c90ede792809d1972013c0158033015e1e343c48fb10f061e4c30b80c51e2e06ac7e4890f113d0e6e0198cb905ee04946d386090aaa13fc1cd84e30fa23c5a1cdc09d1972013c07d802b006602bc3c687890f061e4c06281ab113e07f434541e19e52078418dc6f51e49078679484e10066078429c855283c33ca4270803305ee03ec015827303c202dc14e878d1c5a3e9c7d886472266222c1018f171cd2194411942f78c12157478f811309c20b1629c898884c3138426f8f29117e3c5a12fc4e109c63c7c2588f16845f3cac2ad8e6883e332e4716890f0406193c1198e6883c3))))) (q (q (q (ReplayFast.packedGroup 6 0x3043f68ca109d2056c0ac81a309aa182c224802703160114126868b03cd07b6219877b072210cc324876503da3fcc2a89093025604c407cc58f0be21cdc268818b0efa40dc07c41ed875a10cc325879b14221ab41f9858b08661e6c0f686c3099b216c50f41ed88661e6c50886090fd22bb429883150a96286424281ed0cc24b920f6c4330f36284450c84cd0c121fa457683f30d7e17c4300818b0276179c50f8561065217b41e9876b078a0f2c21181ed0ee60ffc4f043ad87e61afc0d484d9075a1b0c37243ad8fd2147c2a583f30be2062c09d83ac89b31c4c52643ad875a1364334c71314dd136618a84d90d5e10cc389860110a229ec26685e71502158419483d30ed60f14330d2990d8a1d248f644d98e2629da1e9c3d309b119261c886490cb72a7c325c713137d19261c881b303521c4c4a6458b8fea276a297c7130a5d13462f884d10a8643bc82587a30e9a162a1c8c39108661dea310c1a914ed0e4632485f108660e441f980a5075a18842748510872319241c885388c8f1ac43234649872228aa323c84320ae471a314c7e90c12284c3238628872310cc3b285f107221924288c737085216043f68511034519261d785f10866174c3f4879b14f229c42988715150616d494487e114fa1fbc41b87b3099a121452d92ad060e0c944a88a308ad706cc2b54647a2ea2fac5058a1b0f662792314ca13093627021c8c62108660ebc1f980a509d218a41c844e98e6e17bc4a98429034215c40d187ed0b020f1427491310892232a1c8c7370bde174c7f98551025640e42c4858f0efa04c481b839101f303e417592d88c5316d47f985d28c4310cc3b24615a54a29b2303c7151441176e0ab889a8ba715ec2b545af821a04646224113822633622d2cad3136516662cc8c4a8a7306a4545452f8a7214ba2ccc9051911161e3888a228af706cc8e545718be240542c8860e8ad7253c0d4893a8ac7261453581a713f9156e2f8904c8aa7040c62d45358a6a14e60d981ad137d14d649c852f83522532285c1a90e22253a26bcacf124d02de34e829f05b202dc35d43838706135a1dbc66d05de0eda168c03105a1142632b86b889af3c6465a84971e2512ee0208690896b00346e744ab802a42c20c0c597030112a600880230291097e01f825e893f19b41778c8c842b08547018c93043a3ada1dbc3b7191902de30d861d016e07da23ec62900a24592236c4910ab910e6331850f1f1508c60288230871716c43528c8d22620e2a203c1c11f5a187486143f98cc63e2a1dfc323064e03321dbc82122290ec673382011ded0e6e7418ef7050238521c5c66b0a2d0b8e29e88c281df03bc1718ef50402389a1c1c3831e2a126465943838926125465b42e385c603ba18dce2718d6089470a42f7910a20041d889fc85c7083c1028e14859f369466e82991af103d60f981f5002a3082077ce651bc6086c72d405d8b62028c077805d00c214547fa80f4858b3c6c71282991a9d03be2cc80ef0a2a16747fa42bd8d9a24f20c9c09d01fa064a138c6070fed098e7d2819e84c32a8c0d78a34816f005413840b38f1600060598001016d08be120822e84bf40dc0474231805601d2117d2610311065e7da8196842b085463582231c4d085610b8215196d08b6248847c83c703ec07741d789221a220e9c29d05be1a8c47e4033a17a00ca063c2991aad03161398886816309cc7d640af897a031204dc6450a1101ae2578fc8809b14fc1624033815e3c5c019804d09d602c2019c0af1e2e0134035804903a63af46e782771aae026c02680af1e2e01ac0248dcf1d1e027c65c81d31d7a0444015849100663c7c2578f25015a031c3c64033809a01ac0578f170092074c75e81d700661bec79241d783fa1dba019ccb91aae074c75e8111015e3c5c03580490056013404d84910066075c3c6878310e601443b7822d1cd1075e29980b683a702bc78b806b009a0a9c350406b9aae32e401580af1e2e013404d84911c5a01ac75e8289022208540eb864b1c5904ce5d0907b11e101ae7168d57197200ac32a8491026601ac0898f1f03c612bc3208f24826738b413f917d1d1d01ae6ab806b1c5a00ac056878d0f123e9c3c18fb50ae23c940998da7103615ac7344133a2fa3a3c6ab92d5103a07f40998f2a809b02bc78b809b1e52013425884b706363c7a05ac23b0ee1013679480af1e2e026c0e98ebd009a3c7c2578a50809b32e46ab809b015e3c5c79480b503a63af4149822f1b4e044432c804903ca42340e1802b08c2124427080b70f1a1e0c34886a103fa0ac443980a3009a47f40c841d3813602bc78b8d57016a074c10fc2730d41074e0578f171aae026c05a8cb90066182410f8f1f095e3c940e9822f815e3c5c32c80491aae00ac04d849117421e343c192d503fa1a4210fc0af1e2e355c04d80b50cb2012465c802b0922044c27080b70f1a1e0c34881fd044e21cc0288e68816b32e401584911c5a0a6405a8ebd0222085431481d78f4e3ef43c28900816b38b414c8cb9005600cc30480b51e3e12bc79285710f4e3ef45d081d39b4e224c10f40b59c5a0a643238cb90056044c27086eb016e3cac3c68fa71ebe07f44878651026502be04d8d57015e02d402082631d7a08bc79481ff013602bc24880b504c6355c75e822f1e52074c25e8f25006618244d88e8f04c2) (q (ReplayFast.packedGroup 6 0x49480a86d700b60ebc1f98cbf079e029435f89548183006c40185b50122291205ecfef0fd218243cd8615051a2a3a048c3f100361b5c00d91070602006c0d99107099a006c88390b680b7006c2f7901f0036437c1f8805b0036200c2da8a4480b7016c04889fd00ae47d2048c091017a015c3c740bd803616ca048c05b0036024405e81ad137e27044dc85430c1a1c444dd40bd863a006c7bb852d017a06b44e1841b137d02f60d689b48123016c00d8a651006150c2c885b5202a024450c8a1b0e22285a048c3e307ee0c740488445075e1332048c3f70f9a1d0c51785871459016e00d88030b6a06cc1804057a20e006e00d805701820fc40f6814b0ea61fa44f989f50c1216944fe817122ea0fdc4fb848500b62fac4ff891113bd016e8ba89f714021c6c83c401b80ae052c0f685f107e2030430484d100fa27fc2d28881125e27d400d91cd13ee02fc4ef90770749015e0a581ed07e2015c89790930995015e0a581ed0be20fc406084d100fa27f4497814d05fe16d441d8ca1012241bc4f9805b00ae19d47c787270e4a27dc1d083c5061202f46ce414d865226ca0a5c1ed0be20fc406083e3029605343f4830302b206543cd864914662d4c29880f902d62d920acc303029a1fa42f880c102b205ae94486c31226049c0b5415987e207b40a584d1060605343f481630be20304300866102e245d40d0874f07420f140c581590242123a181c14d21260bfe1f881ed060105ae0f685f107e20fcc17f8ae0829b07b41f8860902d605340ca8302829b052c0f683f109a205342f8851102d7058c2f883f1018218043b2816b0b6a20ec8d98ca10122006402b874b0e4a1c8423b88c482d7052c3ae81a70182058c194814b03da0fc40a6c71314d5052e0a681ed0be20fc4060806916b60e443f48b550a620eb42da92890d8615d45b0812302762dbc5248675076a067c0a5816a875b2d9c38a8b6e872307b41f8814d02c617c4060860916de109c00d85bb0c1e12c438a919316cd05360f683f101820e443f490930aa240e401f8fe70fd217c43d18b5516ce2dbc5248b61090a19d42af81a10bf6053459a43918182058c19481ed07e21352194c5f11942006a0f6c3f30be20e4406083290fd20f4c0f683f10ef60eb432592e1099a1b0c093891325120bfc2c5439187e207b43bd83d30652424c38984cc83db0fc419483d303da1dec26c41ed87a60ca406081ed07221344280c629145513664e092e1145512ae35680f9827a03e20acc159033d0f4e2f883290956424c06087e90d86049c1e9891325120eb40d483f305fe1362255c3ad03521b92247cf97223249b401f8021218e052413185670a0e048c30e86251fbe1a0c7c443d38352058c19480c1075a01dc3f485f100d22a2c538867507a629e438a8531150616d4944857514fa04ec0b585830b0a3ffa1e9d0930dc90eb619480c102e20fc4214876487230ca48ba80c102e21fa41f890930aa2156c09080db158e1d940d083c525ca0e445c58bad165a14a41888ea687230e44756850d0d962e921c8c3110a190ca6268807d06520e444e984d100fa0ca4297856a87230ca4268807d0366196c0d9832909a201f48e5432989a201f42f880c10036328428842ff8c02158419483d3091d0a365388a7d14f20c5432341ed933e048c845405780ae016c7ca41598316056456b401b83da006c3ff41ed8ffe12ac005801900aa098a0b8c1a3024615c207cc5eb0ade179c3fd85c510aa1cfa060c0f901821fa41f8817103da1dec3b283a10342079c32483b50fc614c4146854b02d22f4a146c77b0742068432487e903ce0ed43f18531149217ac17f83e316be12141f9929915c21afc3628f9d0d9e20c437e87eb16ca125c4198329051a1bfa07cc0c107e217c40b881ed0aa244bc1d687a302560e4407c431796e62d9c5aa8b61135e2d6a060c3f102e20e640f680c1062e13441c8c1a107410bfe1da8a32818303040f683f102e21824268807d05fe0e442d244278c2a2dba060c1ed07e2109c0b883990c021dec3b283a1110a172439b8727084603047c98501118a4ad480d4501876a132a26ac987034e29b2265c9f913fd109e1f8817103da26143bd8765074227f40d08391834e0e421d0c3a113dd0e461da8a6a862f16f4841417182e213441f885f103da0c5c84985110d86147c3f490932512158403e85f10c020f8c52486490d5a17ac48983f307a61c4c570832914d62d7c2f688c9078a4a6421186c50ee6066c28241e7948e27f20b8c17109a201f41f881e682e307b41f884d100fa47cc0b8837b8e2626120b8c1ed07e20fcc57084d100fa47cc35787370be2180418b85610b6a1b0c26a88c50a3e05c41c884cb06720f14213872725321b1436e82df22ee1de48f8883306f61fac2d084830a010c5e0f683f106010c0e0d382fe8237046c28983028237046c0858115188905c618b81708cdf028c176913c820b041462680ff18b90416087810519bd198638b8a668c932d643cd8a6285ff0bfc4c2460b9302298a2f6c3f3065215842f8860121264a241e9876a89d310ac4c244d58ac2201a268c3f10ec9112689881a2875b154409840f9a12603e47f941ed886607b41d6876512a624921d6c1ed08661d943bd81a125ca079a1c8ccad021e35120f3c1a1078a17c41f987370a22160480084290d02) (ReplayFast.packedGroup 6 0x26844ba8373126d01961ca8db30b7e4524208806483bf25ec4ba83a703be101472e43c795b2252a1deca8709362e620a8c3bd02a2116a1dec93b0856289a17dd0db035e054449d4057a462015a136c4ef056905ae803906a829f00741e9405782d611dc1f782fb00ae11dc1f7814f066242f490d9205078e10341de900d21e604dc1bc826d0e0e0dd401f8045056a3e8440c43c788ee015c0a783ef217a0f1c1ba92050bea0e6403f84cd06e2139a1e3d21b07de42f41988477233a3d841e3861f25e21a4421c414f829e1034209922f0bee015c23b843a875b2a1c3888a7e86e32bac25583ac829f053c1de922f0bee17d402b830d09ae01fa186ca25137a126c507414fa45e17dc02b847706ea015c91783ef201a0cfc18685f50732053c52b8a8906e22a1a0a7c5f70bea2bac204814f075b2d1c3888b40861b48bc2fb85f50ba2015c23b84890732123c1d68a5712962a1c52e8a7514fe0c3438e85a70cee1ab429b872c875b126c26583ad163510ee1ba87b1087626f452b8a89150e297486e84d0887713641cc83c721ba10ec273d259177910ee26684ab08762d1a26ccbc114522efc86e8711176d135e02b873509ab058c4a481a715b113365668b2689972d1c24d8b3c890b07d40f986271ec9116e90e8a868877126c388893c881f2a1c204cb9909362ef21bacae914790dc62688a5c80af0fbc23b805705f709a4191840f21e60bec94d4345a11e0bee96b80450559015e0b5805682df1cf46b7416b882e46f40b5405780ae05bc54592050bea10ea02bc3ef00ae103417d8371077a0dd217dc057077a10341f78737233a208494c8fa3068a115417d83758e2625220b7c1ab00ae0ef40b78a2b240a17d4303416f80ae0ef432583ef00ae10341de816f035e0c3c1b8c3310ec6116a187c713127105be39a83ef00ae10341de84770e6e467441092991f460d1422a816f05f7486c383800b007e2e0a0b7c6c512521f7c0d78939125624cc2d5830f2205015e02b816302d711dc1e341518356436202bc05702a227c45a690dd2171054602b8371081248142fa86e5240a17d423b8151158a1c5455e415188ee0f1c90285f505f6177c2e685cb06620fbc925921b08ee0e64978815102de05cc0bb92d7026204a4394826b0a3e3e6c2fc8061101a20442d087c510161c641ba816b1659102602b840908ee0f1c86e81af14890dc623b83ef233a0dc419890bd24363d8430f9261087110ae0d789c08813270486e86e486e311dc1e390dd055f1214522405788ee1ec402b8331055e24b42058455089611dc1f7921b20ea05cc09f829f053a00cc0c7900d069616e439e884e855f015c23b83c70662115422583ef07324374157842b031e403419f814f0dc90abe1f7919d0e1604fc0c4405788ee0dc41e392050bea17342e5921b07de492c85e847707324bc40a8816f02e605dc09f92d7026204a4135851f09961ca47cd902b00c2168438c82af0e461c4c02b86e50e62179420484ab10ae168c5914057971a2a345dd8b9f00ae2eba265d19d23a215548f7902a86e30dc423b83c721ba132c3898a3f035e2582265c4cb0e26297c0d7897c89970e6438984cd099613461cc84ab0dc913364bb84ab12990dc623b83c721ba1c8c1b8842b88561c4c0d78a8c885710ac4d4437188261cdc2448371148a42e40d78a5e86e312141b844cb835e2962242c1af0dc90dc64ce871112ee12144a6414f829e10241b88a928957053c3e38a92891f2afc5428b47164e0eb620281df075a121620281df1ca511de90783ba80cb055c302872700ca0e52224d2a7225910e615682b504da1ae2213c6e91d9d106e62a8d49044a35aa1e9c26b0d810c3e409830f1072255a1d0c42907410eb622a8e6a874b1cac6a443a18b0211242e0439181f615ea17bc1fd05ed0616080818486534b941d042e381f60b8a0afc2f50871019e0af8066862f006c3b64309803642f2181c01f13a10bfe30991688533084427c40e181da0084070428d835229d213ac1b9132107b63ba827511d905c669182991bfd03e607c81b702e103e607c89fe82e306d44c3416b953a19ec58c4159836e2702083c1b3144d03e60dc893a8123289c0d989a280b7352475782931e15015e0a7810680370fc400d86d700b60f8c02b81710fd2299428f81ed01222d945b78b5913fa2d4c51980f88123006c36b805703da133402b801b02e205ac0f6805b01221b5c0ac8a650a3e0f8c3f4862103521ab453780f9150107b60b5805702e2016c30481ed084e1e6c33041ed82d6015c5a286e482e3006c36b816b02e2158c0b5817100361b5c29a417182d6006c36b805b0c1205c430591f3093619820b8c01b0dae174c5a2852f0c9505ae2f8809100b614420acc5390a01030669b80c11db5053661f8c4309c62f920a5ccc318aa138c66940c189c63b2205ec2051909024600d83e300b602f404891071fde1fa41f88a650a3e1b5c060883f145a2f0c5dd84ab171903060a580c1127a2ee42738ba282971b5c5088a2b09ce2862060c0c10e2e04f45d689af1715030638b8b9c8123006c04880bd134e1c5c41a40bd87e2006c88380c100361b5c048805b0c12052c1f98713017a02920a5c4d7133a142c27440c18be2006c40180c1031604ec7f785bb0b6a016c0a58713062d052e0608713003629944018591033e))) (q (q (ReplayFast.packedGroup 6 0x4440f886f1ec21ce409b8155004e029c8d6816d02a6189c30f85f10bee0acc1ea826b04de02940fd8741149e0a2c0e481b1035e134c22c83fd06660af43b187a504121e721fec0a5133a1c5435789a6814f166c2cb85dd014e0aca1fdc88510022a921fac76911a505d600d817487e700b4614827917c90f866b58e4504fe3a62017c02f040611f20a7c14f07c2083420243e19962080c70f43d387a609f456543d39c5a0a0c68440c7818e38b4684829b1c91031e1e980c71e510f4e14b82951add0f1e71e82951ac9072635781c88733125c14c4397872e0e641ab8ee287330d7c1cbcdcb069e374a196c65f06590a2e35886af167d07263588a78838b26640e2852b0a5a26520e2c9991326068629f8b8e80473a2c78582871a91007e13f8e1e80230a2c00888eb0516004438988ee803342844ce4011834206c40d083c7038e07240db801107c20fd2008c1a1037206dc14583c707a60f9c2f286090c62071c0118011003e071431580190ed21b841cb88b3112221dc237908b0a4e0c441fd80b912160fcc29586cb014a1abc2824397834206dc1e383d307ce0e641fe8717072d0ff6188840110b2148a1e9c1a1078e06c41e981b707eb1c5c43c90a111490f4e212901721c206dc1fa4399838607241cc88d2878f068414583d30c1218d431881c7038618ac31181c907c20f1c3b483fd22e61b8420086c91de2392c79c8351084225bc46e43fd884a405c870888d036a21d21cbc87d214223320abc157072d0fd60dc886287a706c445743c7838e07241f089228343071c0e483c707fa06841e983e111510f4e5a2891683430f1c00d807d07fa0a2c0e181c907ea21bc1e2807d034206a41e941a180fa188c0d088790366219c5c290930da50ff6145833111cd0fd625485fc87a72d1444443c786620a2c473891f07ea247c1e983070516239c1e3891b07ce1cc422287cd1fa617fc48b43f588060ff44548cbf11b50f4e1de802105160f4c0e381c30ece07b21edc35706aa36e21e9c01b07790f1e1d78916877b071c0e1924b076508261ce820885170fc40e381c905160f621d9d0cb01490a2e0e181c90516112c437428b800e029431881c70386188c35d828a875b186c87d43a98026071c3cf4371a2120ac2010c3f30149004e0108013234a11848cd919506e221844744371a34a11848cd802110ca4694230919b0042004c43640218bd2004c8d2802108c2466c8d991950b2248541b883ad0f360ea21d6d181115909de13b896486e3246420f88aa867f16a487f427784ee4b3469b42b191a20ac4052432d833603da159c2b30afe0296052833f15c102961b881b7014a0cb456f43a787ce3be21cad0e701c2068a1b8c33106e10cb6850832c86e70e543b14371814a1c4c582433fa44a0cb2198c5f10036063a196c8f701490866183821904bd0c3666782031ce10bee1718ecb1da61bac76a42e385c61bd43778ed885c7109c766425f9e9a1bcc37c8f5684331bc437d8f508427140c9608c8b18dd047662a8d09043a35aa05dcbe7180d025e04b8cd70536360204bc297052a338a049ccf51a32086c68f407f85363b6a037c2871cfd001e1fa800680cb17cc2b940578b5a217a003c0070662015c9489248809b0b8c0268af11315001e1fa907100ca01fc00384171292403c20b86e480cb08640d38219012e01fc00383f500ae289420a8b270176047400383f500ae105403f872708320e540c4887b04be0cb439b806501260bfc3af8b87042601bc33c8c608433025c03f89a0823b103408e4097835601fc0d780071272403c522407f80fe1d8c1e9800680ff001c20b873500fe0ef41fa80570832115c12f832d0cee025c2ae804d0d160ecc77f409787ea001c20c805708ae0cb420b873500fe0ef420a806505f501fe39a8007082e0fd402b807f0aba025c3b1845d04320cb433b868b1e9e0b8c02683c6812f1cd403f855d000e0fd402b841908ae097c19686770d160cfc04b830d07723bfc655807111850cfe0038417201e0dc203fc00700fe1d8c1e9407f8e6a001c1fa8057082a105c20c8457065a019418684eb093a06d426a807e861b0fd4003841900ae115c39a8417061a1f7c2d5885f102620e438186ad126606bc4db4323a40e15ba003d231000d0abe18986c912ad097e02b87f28433015c205845c829f398c64282191be1001e00385f5245d047602b9250800f047402b80070ec6226439a82af029e2522003c3f500ae48641d3844f065a0c8c08e83f5031240dc0f9825f25a6431c2058735233a1cdc9539241067e3d8409b8027053a16e438491bf008e1d7c1d681a32002143c8758007009a0b8c1b943ad92920dc6157925883bf10743b14175a4b243345d9411d87ea015c08e832d2491053e0a7849b0759053e38a893c823b015c97191bd21ba1cd41d3811d148a1b940d78371081d0476205805725c646f439a930507ea18148ce8737082607242e3848507ba486c14e813f1ec2474430f86270c6616e484f814f081236cc0ba855d000e01341ed81df022e047462540078a06001a1b8c37507b601fc1b884cc87b70ecc1ce8b46829f053c1a4c4c9004e0f6c1a4882888130f741ed92a710523e2c1a4844902aa494a1b9c37312f5077e4a581df134110161008c7687df39147838219199d0f4e02b83ef23550e9e02b92fc86e7) (ReplayFast.packedGroup 6 0x62419883bf08720dcc7b0886e83b30aa40ec817a8a431484294c327019b114c066452188a642f4198852108a60b7416f832b000e08247b489468a47083c10d8dec8a43114c15943bf8a42114c16c83bf0565076632b804503b114862298513800e42f4075451187d605420b6c16d1485143668282011a25142e6b68f27052a391a283c1c90d621abc49a8a048a0b30dc5f1829518050f5e20583d6874b0e946b545038d3a195c35e416d82da351414a8e1a859f0a146b74097812e0b3a280c0b10382003c7b144b5878e187c7b04427896a109a03fcebd00fe34da27cc00708060622279c239019913c675f82ac89d31484420418585860612156d0cb0559139e1be90c480f308340a9901500f20f340c4405d80ba001a26cc33124a10ad63a082b489a317441ef439b8022422c863826283a30e6c0e88df5052e3a220e8c27d050a386a084ccb90e7a334a07ec0550751001607e800509a2042462c411383a20ad207ec0fd0225099e34a80a104cd1346268882b0009135e2c792d089ab2f7c4708c34830316240c044d1905616ba13dcd6f04f6348a210c23f08410fee2d5872b2372440217bc2f707f5133626686f30df23d72266cf530dda3d5204ac4910129047e71c849718e9043608880ac821304340818c4881fb042407e41138e8e047c08944cba1aa3d7a264cdff06ce36fa24ec3cd093905d61808175095706e452244a989e22112252cfb519290f6e1ed84a51c25127665f849c894b0d9c6e6449da1ce0d2a070c0e104c5123e00d8a7508662d5a244c9f3126206e45034485a5422d5a23ec9bb036e29fa23bce871e0a0a1c6a1446f9b260e4a15ec2bd127910ce0d88433168a065400d8b3308c342840ba445d843e13ea22dd0a10dc903f6415874701fa34ba22cd07b04610bee41686b484bf10540c5421985f6086437b825e88af34ec1ab8cf08897371c1ab8ea087430ca4011427381da0712052c2730741004e00980a4868b0d14052426d84da029217fc2ff014911261398a36800f001c052438b84e60e2a203c273080d03d613980f480bb09cc02e444584e6318a21dc273149d10e61398a4a885709cc4e4442784e63f62210c27310e1107e13991ba883b09cc44b441984e61b7a20bc2731fc9105613992b0882709cc7e1441184e6451a15fc2bf0149102e13985b088134a6c0524405a5220292201c27324b910062ea80a487fb09cc88543ef84e644c21e9c27322110f1e13984f2878309cc25243b384e63eaa1b8c6b701490d261398f66854f0a9c05241d183a2029219cc2731f990a9615280a485470a8c05242a18542029214ec29d01490a7e14f80a4838309cc0e041d984e6076219ac27306690cde1398336865f09cc19c4325864a029215ac2b501490ab615680a486470cbc052432186420292134c269014909ae13580a486370a043e94303802205c20cbc1d5032d004e009834880f3004c03c40e9802603a217fc013089109c6009827084c7004c13142f180261d42162c0131f4907be00981ee857f004c4f64281802647f2137c0130cfd0836009870c83eb004c368417180263e6a08ec01309910396009873a81ab004c31b40278026009a05bc8a325920a040b840939f060c8a041c0830782024a041c0b70106033a05bc7150e2642840418abc81270fc492d833124aa001c1998a370d7e020c05289212359020e1f880d50126020c22a80328107024c13783f101aa0cac0fe8007014a28dc0fa8083039a0c6a049c0e5012609bc1f880d5000e029408e80b708aa113c84381cd0e66496c0c783310d7e1d8c2e8875f235a223c0b6829b058904760fe80cd800e033205bc1fd023a0f4c063829518ee37fc10880b71be103961f880d503fa001c052914724c6020c7f280c6810707f434582bf0fd2498c2dc80d5000e451c13783f10656029422a844f02f6020c7b085970b3608342bf84a50b6204ac8e9900d0a9e03943b1420d800e3f92049c26f07e203540fe8007014a0bc422a8a37123a024c14182951bf631c470c80b7041a37aa178c007014a35ac14d82951eb24424722426f87e222dc003826f24b61afa162c20f19e5024e0fe8d511a06350c13e8201012602dc688426f800e02941f880d5024e09bc104808903fa1a2c48e86f52359082610482c484df03540e7c007039d092e00386be84130f1c14b829b1a0107d60fe814f05fe077e1f781df0436087465841dfa046387a06ac3f103fa001c06a868b0112077c3ac91e883bf07f406a80071f86082206ac1fd000e09bc0ef80d503fa001c45b8819049604a20efc1fd000e0dc41d940d583fa001c51b80d482ff1d5446340d587e2001c052874107e207f4003817f0d7e44bc0ef82f101aa491c0fa42f182fe32020efc0070d7e44bc1f8845703be117215eca7f09362eca137d2f11f5908263a080a482d73a8c1b18e0082c3207c437859b1ed20bc42f8886f103e029c15983d500163d84316816b0412058413780070ed200cc194828b86c6387a137c2b3014a1d0425281a28413207c0a180a682d7004c40f80a7056600344378f610e72167c1ea875f0412001c008862d0c3e1db40b54209814a0acc885874082db0a5c14d8cf882ab0d6c1ae8e24814f207c43781370e0e207c4378f61026e029c009801102aa009c31686270c3e166c91480130bee0c0a053d0a10026)) (q (ReplayFast.packedGroup 6 0x133476d8edd0dd63b420dfc48514c506f6001819c8323312c1418c8883073c2c14d8d48814f06e40db80a6830306b40dc8a3c82eb39146f8821118ed05b622b828702cb3bbc1ab8ddc82af3a041ab8dbe82a305442c79021079505461e18157079505267258e9d04fe35c2005d01705ce422a004c76b08ee232c0a480090b32445c0058d19050a34f2005c28705363a0a004c14902a2232c3b5800900160a1c72682270382186c3f881931b15002e6868d19044e10540e080b119da186c00587dd03ee1fc43ea82e519b63ed41338d46801305240a8803108be18ec0de865f00a21c140a68a1502ca346414286930592096c69e8d3f079a002469c41658292054438282b700a2084424b8031119618f43ed878700ea008c07d801d065d0546465876b02a20a1c14d8e85014a3a0a0a8c8cb0ed6350468c80a5050a09ca0a6c7ad0fae1ac430b414991961dac7448d4505063bdc88b81490b3100261a08343001105261418ef7014a3bec31f8149082a07040588dd3072e186c00587dd0a021f541b481d51f6a285473081f70fe20b946cf82671e11052624b845f037e07f41138e610cbe02ac33e87150e1e0b443ea81d50c32097440b40ab892e209441387d70f0a185c0558230827b1cac7ac40ef83520332053c30f00323ea43ae401987e200641bd89868033029c00c81b7019900661f1813d01de00644a78dc902a625fc8ea896f12f103be1f880ee827b0fc421980ef930e006638b8018819b0c3c49d40a78036268c38989a08097165c2c480cd0096060c2e6818b0ac2159c91a404b839e0cc407780a70ac2175c2e6804b1f8a13ec49e876d009615847e2814c81df03bc47940a791e6029c077c403054d029e2b0856701de422409e80a70ac2012c7e282a507a200b41438be10ada2f5209ec56100963f1410585610ace03be022814911ca03342cb8589222e060a053c0a7185e03341a78c34814f176405382271f8200b41ef82a5082a0a1c0b640a781de029c02280cd0ac2159c2cb858902c903be053823b082a445c2ec829d07bd029e2e680a70bae17342b0804b1f8a13ec07780cd030216542cb83930ac2012c7e2841102a230c45ef8bcd17e630cc2718497027a280a0a8c151073e06440ba8bdc83230d341b58bec82eb15840258fc518562f2c61684e3092e280a0a8c56100963f140a88175027a0d344f48c2a82eb15840258fc517ea2fdc5e284e3092e2cda0a8c56100963f145f08bd5027a27a2066c8e504720a942e6825e814b087c152404b8096029410f8020814b012c2b090bd2119012e0668151009601040ba81ff084213540e681c506be2f52025c5890b26131432984c102a2033405285950b2e17340c881750672104c20e804b1f0e0fc413784d508de0ca2137c3f113620c5c1f941cd89aa0d7c5fc41c58d520a4c26a835f17e105d62e68151081105b65ea835717b905462ec85d70ac2159c2c985cd0b1201140a48151098a072c97a41518ace158402281490b9a02340448415031e001c2b0817481eb12ac18040cd8b9a033488b818e819b033402285930b12131411e92fe819b164c2c480cd098a1044077c2a5211103362e680a7a22e0642052c0a7014a15342eb85930b9a162427d81ff08060104262841121120fc429d876d07e5029e0e185d70b9a13ec01082a306e20a9c8478045211e15942b085670b2616241a2814904de3dc2052c5d70b9a13d204bc10f06160e62041cc05180e177202ec2df1919013670f872b1c89007600e844f08aa114c26c401d803a0cc41998083019a03bc227845508a60c1c00382a90816029402e92630d160f0420b91d30f4a025c0b6896909ee0544053850b03360b5c0268a5714b2294c29583fa80bb0174003891d24b603aa02ec007014a0ccc041925b215203ac0a880f500ba05b207ac333000e223c07a8389213d05460e48a05035610ea02ec72b0a46033a026ca39136e0ee453b401d88a642f4125800701de033422a8453060e05b4159840b009a147c00e8331217a063c2fa8763014a01744a481510a0e1c4449e83fb0579029e7188d5b052a3c3a02ec55d128e36cc458401d88a6001c06682b301de013419890bd0aba06241fe801d001a11543838007001a0cdc0468f85216a029a026c00701de114c06682b30816082402e83ef07161d8485e804d20b6071202ec0cd08a603bc003820905660cc485e805d039909ce77b82871a79033692780cd044e08ec2278455000e0114139838f09fa04dc3f2821f21f20522139c273089e114c00384b507b109ce2278453058a020c13942c59f8203bc227845508a6001c19b823b03120b14139813f078e3d8c3734273831209cc37342c5871e13f43f28273808a04dc38341d98816109c22e41d1a02a1cbc16241cd8a3e07147bd804c81df0734227852101de0cac22981a3217a09ca0e6c0ef0a42147c227857081df0cc429083270656114c07790bd0d1a2ac429b895e81df14a40778521077e0cac227845508a6001c0ec837306da1bac35782d5039a0e740e882df1c390db61d88e1b1c6237b421c836d05ab0b545a443b187620a54286816c88730fac71441d982a21abc48340ef83b203bc2278453000e105c34e843881df0cac1df845508a6001c28880ee8a43114c289852088731a641ee42a988a6113c39941d9800e115419381d908a6) (ReplayFast.packedGroup 6 0x4232059c0b30f01000e0cd8002816f00640634091861e1db2041c019088501e600c84ea80ef0064282829705362f5a037c01910dd019600c818c80b703e40488b6a809b006485e40238046010674d829b1a4500b600c81f080470a0c16740218032062200fca970037027c08640198022097c1f88041003e006c03285b3197e0f1400c817700f1006e00f804107e2004400d8cbf078a05dc0a2846100f203d200dc01b0099007e01080410046097c016861f07e2007c4698f61197e0a4403b402d805a008412f805b0046317c05b40658e260a44172402d8046097c02d8021008202ec05b81870d321a6c7ef8083005a09fc5f2404d85222cca00cc713078a006423081b9259d010601180cb0042016c12f8dbf1b7209fc678402380de032c010805b04be008c6df8cf117f6012c1438ddd0cae0b5c215402380de0084208821f0082016c12f83c705561054142861f004607f411380ab0186013408780648187010412f8c551ad6358468a834f029a285469d83691ec102ae6698f471eb235bc73a813d015501be01080c301ee0aac03740f78196008402d825f1b7e211c6e340cb819604ec01082d70315032e07b813b01960fc416a80210276032c1f8805b04be32fc1e283a081ef17d481e40cb87e20a4401083f10082097c80b8dc9079a05ec1e183db0472032a00fc05b04be008c6a48e8b0806007a065c05b04be055a052c2251eb10196052805b04be0a941438e9308223a6488f87db0f0e125c0fe82270462393a026c04100b6097c647828719a50106020804d00ca097c6a4835d1a1101960a4804d04be032c07b81cd01621dc430f8457079605e424e857700c90736026814904be33c41b38d088187016c12f80c281ef016c12f80f68293016c12f817301960f2c07bc00708a210840f640cb80b6097c122823f018707b4010404d8042097c020805b03da03dc06180110036032c12283f1065e073446f88d304fe00fc0268f6b079a0e5207bc0c30082016c12f802103da0924065c3f10679030e01080c30082016c008825f03da02dc090812707e20924327833501962a541828697088a198c7ee89e708fd030e0e7809f0082016c12f802103da09fc1f0812707e2390406186ef0291030e12f81211b0a049c07d886b1be2197c165805301ee07f410780cb1c3e38cc0cd80c30f2e0dbc0f540f78596197c12f80fb01ee0cb471982e903cd073e020805b04be00840f683f1039b016c12f8dff09920d744a08e8a8083445c020802103fe01ba058c23f097501be02d825f01623b6c0378d3682af055c22b82790895064e04e809682a30d047ad8f590dda3b5a04bc0350995019618084330dc9016e1f883cf00220d0c150821f012e054402281d100b6019412e405b86860a840a8809704be0aac2fb81d900220f3c02281d10692105420f83d1039a212c0c9832900b5073610f8229078a135c87c82d482a340e404bc34305420f44281809702a20734224817b0476073a0e6c3430542140c1e8809702a20e5c2bc821f079e097c15e8fc1039a0e3c19481ef09c6468c49e42bd86860a842818097061605461a183cf0022006c02281d102a20b220c9c2a1043e0f441e7825f222e3f041e0838f06523c1c77e8f0b1b4235240c98cb082a300441e78343008a0744148409786860a84281821f079e004404b8045050a0744148825f0162030415e409786860a8428183d104be115c1a182a108420f441e7825f012e112c7e0823902a10d0e1a18cbf05220d0c65f801b05910d0e1e783d104be234c1e29017052101de00d8b3300ee1a1a1a0c44d1db61ba437b8edc867301140e543379d6a250c75d43338472101a0f5cc5103d501fe058807e86570d946ea42e785de4522065c02105ce111c19a82e905b6097c00d83cd1d2e032c1fa42e7888e0f2c1e1837704be008419a82e705b6032c1ed8173025505b67a386f71e85006600c89aa8197097c1e9841502d9032618787668007032400180ca861f097c187801d056a0cac003841504be0622195c25f065613ac1dd432b84be00741989248864f1a8c0ee43178eaa1a92187c25f0a250c2e0e783d111960d7c2324077876a01da164c2c905cb006c8b7843302b10b5600d82d5086609bc38b815982b22a1a16ad16f0e2e0b5413742d78bee03aa15ec01b05790b568958b6285931c4c59942c58b9617341c240ab8c7e02aa15ec1bf091e10cc0db89b6855306d40dc89c6852706e45434291a1420972142c239082909ee16c835283cf10cc3cd8b1280ef01dc0f3427380a219c450a426f88fa299a133c42d1009097e1f8831684bb116c219830080ef10cc03b425b89ce4252105c0370c8a138c7df41ef9ba20d5c770410d805604320e7c397039a0a4c0e78902839b07343174165a3920c4446a8315080a2ca40b289e5031208348ae416586220c5420281b7165102c6411809704f635bc12d82911ae2355c1f783cf19ca357410f820b03de0b1c6b083390ca60f446b58d3b069e3524210822918aa1c1468a409785260a3c13c8f291d36025c02283d102c9025e149828f1e52087c7a382791d360ce4058865307a23d64777834f1e1610841148cd3012e39d212dc6ed1add07be02281ee841710540f7c3d108ad073e1af834f1b8107361af83571a7105b60b681568157125c32f80ab0cf907160f791c08383)))) (q (q (ReplayFast.packedGroup 6 0x6fe76084971d9506de198839c830313bc9088020819b1314031406f80de06dc06641798e6e12a20abc1ef030208ba004c28504720022077c3d706c100b61988091005a020c094406f837e283a016c02d00c30e141e4402d80de03bc08d8021027e050c01683a900c2063c2e5815704b60aa41b940ef879201ba06bc0ef02f101be01682ed07aa035c0ed806e81af063c2fb85f505da00b41ea811b06620c041f083570846035c1038375019e06c438a8a3a87c3032404142ed868604a603c8300823704a408d42a5854a1104706427b84f60bb408dc11b00b50e0e32f820521d10aa61c082aa851b0f4435683cc84c30aa420081b3139906fe14683f0836f18240db81be8303125c15e415983020982077c159035203bc513435389860e0c03140ef83620562066c9b703620f42053c0f5247202aa040c08100c5016e02d8713014d016e02d83e1129e03bc1a9405b80b621d41f18979019a26ac1f0840d134601344cb857d1336026484580e302e200821f1c9d700b70cc402d40cd87c203340534397890e018a066c3e3019a06dc1988b45072e252a1f1d0a114890b162dd806281df103407740a78662029c4d083e31eda06dc3d580cc814f26841f189a9014e269a100ceff040239b2003c00705890aa600382a884df001c1374261800e0982206c0070ef506fe00381be85ef001c17b43f5800e0fd2205c007153110260038a90880f001c2694405800e3f1a180c0070601100e003912a8803001c5514335800e0cd219dc00706750cbe003832e87f7001c53143f3800e2d621f8c00716ad0f8e003898487c3001c4c343df800e2d8a1eec00716c90f6e0038b6a87b3001c5ad43d3800e2a9a1e8c00713e90f3e00389fc879b001c4ff43cb800e27ea1e4c00707950f1e0038b32878b001c58943c3800e29aa1e0c00714d10efe0038a66877b001c53643bb800e0f221dcc00708610e960038b708743001c5b4439f800e0f1209ec3a5053604f202dc00700b502a6013826b0151022604480628613168c823427789d21f9c374896a829b130c031404184ee053429d8040811b023403141c5a136018a03ec1490a1202aa031c3b900c60cc41dd40638662001c1848063038a10a480b848880c70c240e28063077225144da807d07790c260e2806304ea19a4538427597d61cdc2148357242646fc1934063877206c40e283a100fa0ee40ca81a900c60e820e2c309038a0ee413a81c511f20ee41df8a73004208341cf43b1800e1da4019430986620e82031c30900c5071619883b9074207141d843bf83620ee21dec1b907410ee60038b55000e01e45a7871116a50ec60d883b114dd07161d081b9038a029c4c741c5874206c41de83b9110601340a99215038a1c4c58c857d16f50ef61d081b70e26282a1ddc1b707410ee63898a70876306e40db8cbf131a282459d804d1106149c38f8b79162e1f3c0e243a7800e49da1d0cb890e262e1a1cfc1b714190e76003876d00650e5e00386b2838b2e045bf80790e222df2070c1c501c10de61b3825e86bb0d8c18741f986f23d940fc4353a3c2268a195c35b065500b61ae802d0155076e01681da861f0a941b28db88573001c47d42ab800e0f0a125c5d1031d060e003915a82f3001c8b7401d9f160a12003c30f003a001c05b804d049501fe06381890dd20aaa018c183030d007603f801d000e0ae40198411043e05e41a9825900610d4e19b8353000e103425a8020866f0dec0c7401980320cda1c1c01907050e5600c85c282cb00640b2439380320e9a1c7c0190a15044e00c8112870b006445b4109803204221bdc01909a10dce00c86e68413006410440938032024a0b0c01902c105ae00c816a82ab00640aa437180320ef21b6c0191ed1004e00c801284db006413642ff80320bfa10ac019042909de00c827686d3006445e4361803210621aec01909e10d5e00c865c86a70064399434f80320d821a6c019258d0d2600c92a6868b00648b6434380323a921a0c01908010cf600c9074865b0064879432980323ba2193c0191f5d0c2e00c870681cb006407242e58032343a16bc0191bc50b5600c8d4a859f00646a642cb80323c5a164c01919650af600c8eb2856b00646d142b380323c72158c0191e450ab600c8d548557006479542a5803238b2150c0191c550a5e00c8cfa85230064711428980323882142c01905650a0e00c8ee684ff00646b9425f8032376212ec0191bad063e00c818e848b006478c422f80323ada112c0191d69083e00c8d4e83ff006471241f1803234a20f7c019192507b600c8d9a83d700646bc41e780320f7a0ecc0191d1d074600c8ca2839f00646c741cd8032355a0c6c0191e3d062600c8f24830f006477c417b80323af203fc019000e01fc0bcc01909f101fe187807e80470064011890882d300641ee40ab80320ab2019c0190065010600c82888063001c0188fc1008100c600c84f3006102966698f59042239d2018c007030600c420d829b014a334a018c00702d200c414d80aa806335846b78d6b18aa34543228497006201444ea4169800e02ac14d816918a905de6b082831d25055e00c8189031e1734568414d803201fa063c331018d052600c82b0821b006490340f98032194c11740f789221a2a07ac0190569032e1798326818f024400c8f28818700647b740bb80f2) (q (ReplayFast.packedGroup 6 0x19b406a80e5023a05a41a382f9070e0ee400281792251017601c803500520954016403980d632ac01c8cad04e600d412c828503a21cf433186930ca6312c0eb809f0416329c024830d03ca0172035c039195a1a4c139825903a21bd4654812518b6312c14280a10e7a082c3b88ca6807305740e84035995e00d465480390dd61bbc6568cab054e026a01cc035195232bc3798c90806b32bc01a8c9104b2312c055809f00721ee47de80ad000200dc26d8ca700d61bc46554035995e09640928c5b016e312c05087b91f7a02b40008035006e136c6348ca7054e01ac65686e91955026e04d81d118d209f412c80c518960a1404f864f015a20bc3c490b318f9031612c80aa813731a401a8c4a811f040c63440299922312c0478cad029203d401486f9195100a632981d1051e198c0cc8c5b0202027465880cb194a10d416380c5005201ac7de8ca70f86026c3da81fd03ad031608084db05e200040eb8fbd03fa1f0c3da408f99220744625828f0cc61a5c047815b02c2316c287815f02321b8c64480ab09de0bf404f8ca7094a03120b0c15b011e1a5c3278c9103a2312c1478663020200047de87c302320bc416481d70dc640740fe82b719621ed43aa84351949056e327815a8233193c894402983a20a3c09a8c87194e00a47eb408f8c9e32440e88c4b051e32a408c808f0002056e26d9128811f32440e88c4b195204640968cb10d2e023c3c48fb502b6031664881d1051e11c41518c8905761d12047c2fd03b901763318ca9018a0584047805d050a40d416f8f8a82c332a40628cad0c86074439e810318d2194c11e81d31896064464484e10d260bec000410386c6074202ec05d011f023c62582eb0aa501760628cb10cc62f3c5e68c4b050a040c02e8c5b0e9a46d2062c1d1018a0576153815b86c631a209ac037190d02de62d8c89103a32ba047c23d064901160d181a50662023c80a815b02ba04d480b8023075203b4026824b03b6011c02283270122187c2ce8591016e48a40538325048e0582126c0910651069680a815d067906860d280c8811f40540ad8135202e008c04781a301e60034185408f80460134198832f0342093480a815b202e023c198802301221202126c24d0156011480a8135202e0c2a126d01502b6057409a90170046068c05183a903b603cc022827b05ba00b41cf824c811f00fc047823b0642082607582088567006412286f10565068629b852d03410e8e337811a873b334437a8ccc816f033429e80fb016d0e6e33580cc86f3022c02d43758be20b143074361826e05cc18541f98c3e186c0fc41bf8be206fa0c5c5cf03150d5e0d9802283eb07d428a430380860d1204cc09906050cee1cb851681f703ec236408f81f6023a197c0fb0ab103c607d80f081e703ec079407381f601ca192c0fb067504c607d832e80b704c402d412b8256016a178c2f100b50b6e16d805a8117022c02d40898112016a191c32500b50b262a2805a850f152c02d4125824a016a091c12300b5049e093805a810b021402d40df81be016a139c32300b501ee03d805a81b3036402d40d381a6016a090c12100b5008e011805a840f081c164400980120522077c60501dd05de0bb82ca8423084413940d1850e03420c8c191036d05be0b781cc86131034486427b85b209ea13cc5e10611006e13c801a86670ccc14e4349892211e21a2c49108f5018e2638062866f12fc031430f8a82018a186c4af00c50c06258806285e3153c03142db8a92018a15cc4b300c50aa625180628117022c031429388e6018a13ac47500c509be25c8062849f12f4031420d895a018a100c5b700c5072e00882f082eb0fa40db40b7816e332a05ec175061a087405e41bf80c63e6402d419f81d2067a043c08700b5007647a801c800b0014096c12d00b5053e1b18e3a827b080471d412f8986018c097813d037e326209ec4930932325a097c4c300c63b2c64d84951d8503761378403143a06a41ef40db89de4ae205bcf4f092e3cfa054cf5900ef334c24b8f468097012c03b407d8a8e018a018cd0319ae039c679402384ea063c2fa830106620db40268023242a0374909859d02ba054c28e80c90062231c894807d015202dc142832307aa0eec1fa40a9804603740c785f5004201141cd407d809a00b408d8083047e029a018c2f30daa2b6c03e40238062438406d8331009a0324054832505b603ac01140a986620134097802c806300c40548131197e0cc406482a9010500c61988021009a03240a781c3245608340e5829d066a32fc11e8239073a00c41f4813d0745072e010818f0bea070c10692c3066d053e0268331019202dc19186a50042092c65f8345041a0ec41dd82b91e1a0f9c48a40a9831e17d4198802104960db47cb804d01f60a4c03180c90396049c092819f2382410c8458345049e02dc0548323008e0eec03190eb2092053c15c8da11962387c4b68efc816f03ac05b424f808a423405490eb047a0cd20e5c0210526018c016808b049e011419880c901060dc40e5820d031e17d496186a5066e14ec0a8424f805a3e5c02680f5014e48dc1278cbf03f50a4e198804d2299060e0c181ad05250bb6187835d06f10aae2df806285530aac043839e80270d24009425b8cce198c28d422f88060efa103cc4f053633020edc021007e0c2a0bcc60502f1) (ReplayFast.packedGroup 6 0x1c7028c01007a00b4043802304960db419888c500de012623480dc807b022c016402b81d600ac14f800d1a5e0124624812319b2001c696803d03e200b402582351a16014c1c182d31a560f541a88d24809707c41ac8d26809303ac14f802b001a34bc0038d2d092e087416d819d00a2013c685804b19b100ae075869d053e19cc015804904c604ba024c67301d60a7c29d86410056001c1b18048809b00b4128804b804619ba024c21503de055c15e81bd012d00ae320853b01d60a7c015809d012e07f433c821b01120f240b5402b81d60a7c0068363039e048c112400d8df603a400680eb053e1a7429d82631c0a0d8c15e400d8df603a437a800d01363b12006c00d053a1bd401581031c9100ae37a8363018d00360b386ef0dea09a437a86ef01d2059c006802b07de0e3c10f8f44801b00341fe838f00923d12015c16701d21bbc37a867300960e3c6d88f451ada02d432c83b3044e08e41ce804d1ce63c2414c802b05a6084479a836b07aa3bb2025c1670dea031c02580e90a3e19cc16f86a3066a0e2c07781e11abe0a5471b823b040e12640a641e1866a147c095808b0bea097a0b3c0e90df61bd428f82e31d8a0fbc07a8d330cb201241d98005022e013404540e98df61bd428f80e902ce081417183ef1b2a0784699420582ce03a437786f5040a09a6098811705be35b2102c67308ce147c249814d02ce03a437786f50242022c19a82df1b6207846b6416781d2147c249863f0dea059c6b78375012103a6249863f0df61bbc075829f02ce03a469a4167822e137c01b816681d303ac29d869d053e19cc233851f0926053437d81d303ca09a446388f5072e03a41d3809125f6396469b8e0d040a137c3d442638caa074a116c39700fd0136026822c81f7013407d4209809a0822130c04d0689097e026830284b301341a44255809a478a037c04d00dd029e02680a684a70134146424d809a1422075c04d01d5072602681c8849301342074247809a155a121c04d08150836026840883f3013420341f3809a3e820f3c04d25710796026923683c7013491541df809a48a20eec04d2251076e0268ff083a7013435c41d1809a283a0e5c04d172d070e026893c836f013450841a7809a0fca0d2c04d07e1067e02683d8832301345094183809a26da0a9c04d14f102660a988490131060601f802082f30d7c12f416180b6021c06b415d809a229a0adc3eb018d05661bc802c82ab042c1e04139809a0f440d583fa824b0364140411d87ca06da085c04d02160fc208cc04d1731042e24d83a0820b055470b41038662024207fc17b0e7a3b6a074c2c5066d038e919818881b7090c12480f481ab03546cc80ff1a6d035608a810b19c902f633281d6806b060c2068034817705ec0c486fb03190286331824303ad019e7a08ec70df63cf2032c48d01b2145a017c011050100a602684b6802b0a7c13d80c4800f0cc403c80bb002a001c187802e800f001c19784ed031d005630f818f0176001c00a805d005203d41928275050a0aa418085cd0ba2008403280a106e604dc17f80671ec1028602e8029050a0f54050406581760a4c003832f0c06019400a830d0602083402e80a303c6017c3ec825309ce028602e824c811f0ddc7b04065800e019403fc04d065d019605d830f005e02ec311827500ca165c2b3819e80cb024405d8275060200a400a8007061a0aa4106805d00ca01fc4ae88c680ff017405d820d06020aa41868007002a00a4048827500ca188c308826280cb188c30f850f01d2038c0a88271064a01941768f610651019603f8253071a0e24032407f86fa0e04032c045027100be7f88020805301e40c0401584d2017400a80bd01560ba402e8029000e023c05d83010209005602e8015000e03541908065005e0562032c0bb05520174014800701aa0cbc28e80150642019405083050176017400380d5002a0c84186865501b601fc064842f02b101fe03f873d02030d8c72440db958206e41e940a18176035405e830d05c2028432a80911e663ce43748f36814302ec154805d0052001c06a832f0a3a005419080658142173c7f8806481ab017405540bd87ee05a42ec832d06820174014923d0509005600a8020805f0b740768029065d005600a81fd01760c34180805d01220f240ef402989de0a1200ac047028a036c00a81fd000e0174014826d050a0b641924029828a00540fe80bb061a0c0402e8ff10122077c0fc8328802b02ec186830100ba024405e400781760b6c180820d00ba008c01080470052001c13983a30155001e0168323000e005484c82f70122005e1458032802b00840f98015002e072c1854007800e063a014c0bb00420c34154830100ba0314139812501220354142810302020bdc78580291c3e00bc7314103838e3bcc1358170820302ec186805d0602031413983c881ab0084023865503ca063a062c251005902ee0108047031e02de27685f50689028685082608137017407a40558146015407940198566006437d86f30561023e287832e806b0e4401a406b8696079a02ec04d017500e60a480a3000900d61e681a7077900a601a8029192100d601a8c8900720a7404740298dda1bdc6578029195500e662580351912074414a829b18d214ec656403584b2064412c8039006a02ac0e18bcd02921a5c32b802300ba))) (q (q (ReplayFast.packedGroup 6 0x2a1401181b3144a002c59380bf174e007e04c8020803702440858175035a020c5a28273019e0eac1c940158e26006c00a8533012206bc0138015032a00041e392bd0e2e0f7200dc1b1002b1c4c00a801b003e000404881b9078a10940228030803714cc04887130036007c0dc803700ae45e41e790a107b900de0dc83130a661ab440988390dfe0abc36289630749007e0dc83c280371c4c00ac023078e008c85086d8802303d400a80aa8003040c000400f829e0912006c04704c10006008800101d6056a000c0110002003400781df053e0084026818e801b0004008800d001f0404063400d8002003c055800d0006006a006c001001e007c00680bb006e1bec01e40379ad6045c7a7400d801e000400f800d022a35aa006c0010156007c0f286f1006e35c4006819919c900de0008115003f05ec1b18e0c803706241b18e448003004400780590002038c76b86570a7607740588d6b1d323d6c667809f003d0006007801100b2017400086570a7609340ee80b10d1e00dc00d8d371dba327c0878e7f1a6e00ec16692610452396200dc6f11ae23a7466a809f00361e247da8264806f24fc37884e48003016402e800100ee08fc016400182de01747a3803700b203fc02881fd047e08a40848e75022200ac22c800080a305bc0a4815101fe0edc03080a51cea0424028811100ea00ac059405980ba0a9c11c829d01c63d1c0b78e9b006e027c0308109021e02b43c68fb10e2e0b42008c00f0d521abc35586ad01c61bd437b834d01fe001c0088239053a05bc02c803700ce034404f82b704660c9424b81270211019e39e81d880b31cf41654053a1f2464c07d8200801f03e400780118d5a1aa4142802106520f5402287170386441c850806e801f014c0f281df03e6193c34e869900660044072816906ee3d841a5835d001e09043484053818e0d8c1b28e4906723772027c0670de23cea026c32d011e0dea024c2db038900ee69b8e7f1b8e3b2404f803b1f6e4baa020c173079100c61958179030d00ae0a480f500ba030426e802b02da3d1c3768f4902be02bc08d402b81ea017426e80c102920dc40158d6f0dee1bb46b58d710ca6198c018910d05b500c633186a307f20bcc23f402b805a138c07a805d072a00ac07a805d09ba00c428f8027047e020a018c4e31eb218fc0a8804101ea07f402e84dd072a03040a4814b01520b6c7c68e750532197c11883110f021e1c3e487d7101200c433e871107d900c60208007072a052c07a82d11eb200b4015c24106b63c2a013c02b00623d4c0fc8027031a359c09080211b5e00fc04e8049053a39041a8836906c23baa024cf531ace3a54142869300ba3cfc1a6820a806300ac0c680eb00620a9c01ec3631c8100c601680eb005609cc013402b8046049c091802d004207f40458087010a04ec198818f016e17d40158031007a08bc2348138807b09e406e403180d20f7c0d284a108d2179c2b480031d9236ac0bb84cf1f9e3a4a015c253048606ac10683da804f3b446b3802701ea07047a9805d0dee3cfc7a781e90ca60282013cc41004605641b6802d04962994043808500de057446280491e7d003605c800301d60a7c06a400380060d8c018400381d600c4320802b042e009c0c986f1001a0ab410781cd000e0b3c0dd87a103aa1e4c07382e51f1a127c27f875505aa0b1c0014027809a03ac14f803d006200b4042807b0246071c135802706c60d9c13f813706aa07b2026c0eb053e046c075829f0ce600b4075853b053e094413d805f04ae028c0f281fb06fe0afc1b9403d807a00c4339804d06c60d4a026c69d04c500f6018800d009a021401e80fd006200341b1836704ba04dc1aa8282807b0d8c15a4031807a00c4045804d81d60a7c01640318d3a00f4131802b0de203ac29d800d006238fc6808e35009a37a402780531afd013e006853b006200ac01e86791c821bc471f804d1bd21a741318e3501d6340401b81ff05ea110404d82c11c5e05fc0e9404d8a7601641738235020900c634e803d04c600ac37880eb0a760a7c091802d006238e41508d831a0e04d43c6836f01ce37bc11a835b1c3900c601e81230cf21a74131802b0a7603ac02680310522379c6be844105861ebc07340318cf20134027803d024619d4015803107ee10f40cd81a3078500c6027802b01d614ec14f803108820a94144829705ae0bcc18b84ff030900c6027803d024600ac075853b0ce602d46798221006102d6027802b0a7603ac09a878d1f7a0dbc3e180e70f6a37c46f282b7016a0c5a027c53b01d600f4091802b1b0a07ac66b8d75088200dc04d82c1009e35ec05ac2870809026e18f87c10f7e0dbc3c588ff2281013601e80eb053e00b403d8087024619d47c6849f05de0a1c13383c6807b00ac37880eb0a760a7c339803d009a001c08f811b214e0312026c03d0a761a740068c6f092e098c71a403d8d3a19cc01e8263029900f601580eb0a760a7c339800705b6012c01e8f8d18f6013462b8c6d188e3194029c037046e321a026c673094e01346c28cd71aea013c1cc8d7c809f0adc16083171af50136478877f0f0207543c58c87006100f63788e3918ea360c6838037044604ca015c0eb0a760a7c00686730056381c0038e05007a319c24b82db0236012e075853b053e013201ec0eb053e00ac29d800d1c0e) (ReplayFast.packedGroup 6 0xa7c153804d002d005601180008023003400f802300020054008800d003e052401681df02b2048c12580210556176c09f806a803f002c00f4015805a046c045808d00110046006800b002214ec02e802b01220052015c06900fe00ea008c01101e9007e034807f00270244768401181460dc4042800d0d3a07cc010802d0022022c0408055007e0384078401181460314008804b00be03ca005c05b00c6013a002c02300b203ac033806500fe3b340058004801b000c16d800d00fa004c01e81a1003d0056015801480f3479400a40018002035a03bc093002901d626e801480e700543d9812880e3126c00a406f8bc60052034c31d0251019e18a812880cb1ac400a40638a4a0052030c5310029016e299801480b314dc00a404f80022ea2024c0011769010e0008ac08083000451540398002289a01ac1b1025100c60008a82805f0004543401b80022a2a00cc00114f9004e006801301da422c00c40138006004c16d807d00360024018802c8037000c00982db00fa0e5c192801b001100a600a8f371aba138c797401f802a03ac358928e8017002c0044019800601f400482da8027000c16d807d049e09bc0068009013205f2006c001000600d416d40038006003400f800f800200d2006c0030662002609480010372041a002c129002a14dc18e80eb0d6204c476640038002000c0df8023001a22bc02c80870007002402d8015001200340118331000600ac07a8005043201cc09480011482101411f83428007001400680230012004c007804104b200a4001801500e614c4021853b00323b3c6978ec11cf611ac234809f147602b41158789032e395200cc12908820062014c129002a14c4006812d025e037c1888ae7009d003e004801303b9000e00a80050a6200240558003001d004e32b8074800b0024014802f03ba005400680230a620024021802f0cc603dc014814901ea036c01581130196001401c80d90025010e09480eb062a0724766402f801200bc020c371203605040a3846301a60492017c129002a00bc1888009066200a4011800d221a01dc24580df0a2a295c52a887f031500be00a8009066214c401483711da20324886862709160db40fa40298c9e194c07a4009802a14c4017812900460034004827301d60724041400980020024011800d06da0194530802901d60a9c52080150a6219e4109813d070a060404a4029802a00241b6806514c214c401486791e96358c2718f3b00ba084c09e8043070a0252014c00100460034520400980120db428c4009802a019c298800d0c06048406f80d301b20db428a848b00520024017c0f704e608f41044009802a04a429881210046030c21f802f04e600240e4820906663c02017c0010042008c4578a4102e201c44e04029802a0004298802301d60a9c13981f70052084c52040298b3a163432780bc801b0184034800d005203ac139911d008100a600a8001001a19cc034830700c20654017853100821b14380883d102a0cfc24d8049123600a402cc0d301b200840b880d680930004094840d00f500a60008129002a0184034800d005201040178673060e14c43628701107a205419f80c9080a1b7459483ff1e621ac413980590ca201ba020c02f0252005429881a9036200343398061032a00841b6813b00ca145428c858d0906034c3fc8309000201042f88a268083183c03c80dc805f01840df80910053005403080290a620034020836d005e0122020c129023a005403080290a62023c006806904e604ac01084dd0ee2034c06c86510572076c14281c7063500be32781dc80530054006806900c2359c0148f3f09ba03ac153829f0c9e09cc7208e95105e193404f8e6f012e080c1a78369117601046ed4029801a194401480610256008406980d9005e076a006c01502520034031409b80020922031c00100c206540df8397011e018c15580d6811f01a40308121010f0db419d400d80020034304840d093601ea006c12900d201840d881a9002a00042988a2721422ed4234808504e60084560800d0cf23cea042c015025203ac358808387ca031a038c0150a6219e40388cc480f706a4515407784b6443203ac015000204a429880f501561a7400180eb014e07cc31c80731c763b2c6b1819302ca037c6d64073802a04a429883190cf23b2a037c25b03ad01a60008061032a00b4198816080cf164c4604061835a04a201dc03b1a5d016600a8f2d1e62138c6ac4057835204a2029c43f0251011e09481b9008d014621b8128806300c407d801a808f06b40d989bc808b06e4094403d802a03ac098924c807700548fd8ecc806f00540868276806303ec116401b8556023400d4001802a0cc40004027802a14dc0fe80731175006e03180070199005600a819f002a009c00d81b90231006e011801a804f006c00a8023081a06cc0c8401b802a054c00d80150352046400a840d0321006e00a81b102a5005600d8163066201bc00a83570037006c013833103a1009e00d840d2142070c38881ca803700540dc80230042006c0a28246803700540c18b45036d005638981a68003005400080910d5a006c0aa83a1004614dc01880271e1500c61d08031004f009c85083b5079500c6075815500460244781800700a60e84013c71107bd006e000801b01220ebc1c9401b8122000404180150036)) (q (ReplayFast.packedGroup 3 0x260058331001a0024011400d8046001c850840d01f6000c022804f006e0122005c00b013600d40058001805e01bc0038ffb101e000485080770061002e007800d001600641438002801700340058006801b1034304807100ae0102005c0730035001e1988091001a001c03f800b0022005c72083630319005e0f1805d00e9001e042801104e60c8c0108015055602248508143002e02440034017801a0eb40ed81dd0d220a1400e83f90735001e0428021002a050c850800d0016005c0f38255000e009200bc033010a0084008827300a2014c0c78017005201e400f829d07aa0ca200fc285009a187c930401783be) (ReplayFast.packedGroup 1 0xcc40008163002a00040da800701f6000c0008163008e0014036802700d200240308edf00860c840094001800200e4006809a8003011401180350001))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25211 : (runProg 6 (evenMask 217) (s25211,get4 s25211 0) p25211).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h26 h56 h58 h64 h70 h78 h90 h93 h120 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u122 := (R u58 Z2946 58)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s25211 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3716,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z991,Z5020,Z991,Z991⟩,⟨Z1581,Z6304,Z1581,Z1581⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7424,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z177,Z4082,Z177,Z177⟩,⟨Z1102,(R Z5300 u124 124),Z1102,Z1102⟩,⟨Z1782,Z6800,Z1782,Z1782⟩,⟨Z2670,(R Z7587 u64 64),Z2670,Z2670⟩⟩,⟨⟨Z356,(R Z4644 u126 126),Z356,Z356⟩,⟨Z1198,(R Z5496 u124 124),Z1198,Z1198⟩,⟨Z2017,(R Z6940 u70 70),Z2017,Z2017⟩,⟨(R (R u56 Z2865 56) u64 64),Z7755,(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z615,Z4860,Z615,Z615⟩,⟨Z1393,(R Z5800 u126 126),Z1393,Z1393⟩,⟨(R u43 Z2222 43),Z7078,(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3774,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1007,(R Z5045 u126 126),Z1007,Z1007⟩,⟨(R u93 Z1610 93),(R Z6448 u64 64),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u113 Z2509 113),Z7453,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u1 Z206 1),Z4224,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1126,(R Z5360 u124 124),Z1126,Z1126⟩,⟨Z1863,Z6833,Z1863,Z1863⟩,⟨(R u113 Z2719 113),(R Z7642 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z385,(R (R Z4724 u124 124) u126 126),Z385,Z385⟩,⟨Z1228,Z5572,Z1228,Z1228⟩,⟨Z2050,(R Z6967 u70 70),Z2050,Z2050⟩,⟨(R u107 Z3037 107),Z7787,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R Z4895 u124 124),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u26 Z1417 26),(R Z5837 u126 126),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u107 Z2241 107),(R Z7136 u64 64),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3858,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1030,(R Z5206 u126 126),Z1030,Z1030⟩,⟨(R u16 Z1639 16),(R Z6672 u64 64),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u49 Z2526 49),(R Z7478 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z320,(R Z4360 u124 124),Z320,Z320⟩,⟨Z1153,(R Z5410 u126 126),Z1153,Z1153⟩,⟨Z1885,Z6865,Z1885,Z1885⟩,⟨(R Z2785 u126 126),Z7667,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u78 Z492 78),Z4770,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u26 Z1257 26),Z5693,(R u26 Z1257 26),(R u26 Z1257 26)⟩,⟨Z2076,(R Z6994 u70 70),Z2076,Z2076⟩,⟨Z3211,Z7824,Z3211,Z3211⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4935 u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1456,(R Z5868 u126 126),Z1456,Z1456⟩,⟨(R u45 Z2306 45),Z7227,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3886,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1064 u29 29),Z5268,(R Z1064 u29 29),(R Z1064 u29 29)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6743,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2588 49),Z7527,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z340,Z4564,Z340,Z340⟩,⟨Z1179,(R Z5470 u124 124),Z1179,Z1179⟩,⟨Z1959,(R Z6895 u70 70),Z1959,Z1959⟩,⟨(R Z2835 u120 120),Z7690,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z559,(R Z4796 u124 124),Z559,Z559⟩,⟨(R u26 Z1324 26),(R Z5772 u126 126),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7021 u64 64) u70 70),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3300⟩,⟨⟨Z953,Z4971,Z953,Z953⟩,⟨(R u93 (R Z1518 u77 77) 93),(R Z6074 u70 70),(R u93 (R Z1518 u77 77) 93),(R u93 (R Z1518 u77 77) 93)⟩,⟨(R u45 Z2330 45),Z7401,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3735,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z995,(R Z5026 u124 124),Z995,Z995⟩,⟨Z1591,Z6350,Z1591,Z1591⟩,⟨Z2435,Z7429,Z2435,Z2435⟩⟩,⟨⟨Z185,(R Z4110 u124 124),Z185,Z185⟩,⟨Z1106,Z5306,Z1106,Z1106⟩,⟨(R u107 Z1819 107),Z6808,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R Z2678 u124 124),Z7593,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z360,(R Z4668 u126 126),Z360,Z360⟩,⟨Z1203,(R (R Z5506 u124 124) u126 126),Z1203,Z1203⟩,⟨Z2025,(R (R Z6945 u64 64) u70 70),Z2025,Z2025⟩,⟨(R u113 Z2934 113),Z7763,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R u78 (R (R Z718 u70 70) u77 77) 78) u80 80),Z4868,(R (R u78 (R (R Z718 u70 70) u77 77) 78) u80 80),(R (R u78 (R (R Z718 u70 70) u77 77) 78) u80 80)⟩,⟨Z1401,(R Z5809 u126 126),Z1401,Z1401⟩,⟨(R u107 Z2226 107),Z7095,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3372⟩⟩,⟨⟨⟨Z35,Z3800,Z35,Z35⟩,⟨Z1017,Z5050,Z1017,Z1017⟩,⟨(R u93 Z1614 93),(R Z6490 u64 64),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u113 Z2513 113),Z7457,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R (R Z244 u70 70) u77 77),Z4234,(R (R Z244 u70 70) u77 77),(R (R Z244 u70 70) u77 77)⟩,⟨Z1136,Z5384,Z1136,Z1136⟩,⟨Z1870,Z6842,Z1870,Z1870⟩,⟨Z2734,Z7647,Z2734,Z2734⟩⟩,⟨⟨(R (R Z400 u70 70) u80 80),Z4735,(R (R Z400 u70 70) u80 80),(R (R Z400 u70 70) u80 80)⟩,⟨Z1233,(R Z5579 u126 126),Z1233,Z1233⟩,⟨(R u56 Z2055 56),(R Z6973 u70 70),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R Z3047 u124 124),(R Z7793 u64 64),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u16 Z783 16),(R Z4902 u124 124),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1423,(R Z5845 u126 126),Z1423,Z1423⟩,⟨(R u43 Z2247 43),(R Z7151 u64 64),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3863,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1034,Z5214,Z1034,Z1034⟩,⟨Z1655,(R Z6719 u70 70),Z1655,Z1655⟩,⟨(R u58 (R u49 Z2530 49) 58),(R Z7485 u64 64),(R u58 (R u49 Z2530 49) 58),(R u58 (R u49 Z2530 49) 58)⟩⟩,⟨⟨Z324,Z4388,Z324,Z324⟩,⟨Z1159,Z5422,Z1159,Z1159⟩,⟨Z1889,Z6871,Z1889,Z1889⟩,⟨(R u56 Z2796 56),(R Z7672 u64 64),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R Z509 u90 90),Z4778,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u93 Z1299 93),(R Z5700 u126 126),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2082,(R (R Z7000 u64 64) u70 70),Z2082,Z2082⟩,⟨(R Z3236 u64 64),(R Z7831 u64 64),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4944,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1464 u124 124),Z5982,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u45 Z2312 45),Z7239,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3599⟩⟩,⟨⟨⟨Z141,Z3994,Z141,Z141⟩,⟨(R u93 Z1070 93),Z5272,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1742,Z6783,Z1742,Z1742⟩,⟨(R u113 Z2605 113),(R Z7538 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z344,Z4572,Z344,Z344⟩,⟨Z1183,Z5475,Z1183,Z1183⟩,⟨Z1972,(R Z6905 u70 70),Z1972,Z1972⟩,⟨(R u56 Z2841 56),(R Z7704 u64 64),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u16 Z582 16),Z4804,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1360,(R Z5780 u124 124),Z1360,Z1360⟩,⟨Z2155,(R Z7027 u70 70),Z2155,Z2155⟩,(R (R Z3314 u120 120) u126 126)⟩,⟨⟨Z960,Z4993,Z960,Z960⟩,⟨Z1534,Z6118,Z1534,Z1534⟩,⟨(R u45 Z2335 45),Z7405,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3760,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z999,(R Z5033 u124 124),Z999,Z999⟩,⟨(R u93 Z1601 93),Z6414,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R Z2484 u80 80),Z7435,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z189,Z4118,Z189,Z189⟩,⟨Z1110,(R Z5324 u124 124),Z1110,Z1110⟩,⟨Z1837,Z6819,Z1837,Z1837⟩,⟨(R u49 Z2682 49),Z7608,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z365,(R Z4684 u124 124),Z365,Z365⟩,⟨(R u56 Z1210 56),Z5546,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2038,(R Z6954 u70 70),Z2038,Z2038⟩,⟨(R u58 Z2958 58),(R Z7775 u64 64),(R u58 Z2958 58),(R u58 Z2958 58)⟩⟩,⟨⟨(R u78 (R (R Z722 u70 70) u77 77) 78),Z4875,(R u78 (R (R Z722 u70 70) u77 77) 78),(R u78 (R (R Z722 u70 70) u77 77) 78)⟩,⟨Z1408,(R Z5825 u124 124),Z1408,Z1408⟩,⟨(R u107 Z2230 107),Z7110,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3825,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1021,Z5194,Z1021,Z1021⟩,⟨Z1623,Z6542,Z1623,Z1623⟩,⟨(R u113 Z2517 113),Z7464,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z270,(R Z4248 u126 126),Z270,Z270⟩,⟨(R Z1145 u70 70),Z5392,(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨Z1876,(R Z6847 u64 64),Z1876,Z1876⟩,⟨(R u56 Z2750 56),Z7652,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R (R Z405 u70 70) u80 80),Z4742,(R (R Z405 u70 70) u80 80),(R (R Z405 u70 70) u80 80)⟩,⟨Z1241,Z5667,Z1241,Z1241⟩,⟨(R u56 Z2061 56),(R Z6977 u70 70),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u45 Z3108 45),Z7804,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u16 Z787 16),Z4925,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u26 Z1427 26),(R Z5852 u126 126),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u43 Z2251 43),Z7167,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3874,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1038,Z5221,Z1038,Z1038⟩,⟨Z1662,(R Z6725 u70 70),Z1662,Z1662⟩,⟨(R u113 Z2551 113),Z7502,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z329,Z4404,Z329,Z329⟩,⟨Z1164,Z5426,Z1164,Z1164⟩,⟨(R u109 Z1918 109),Z6878,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2827,(R Z7677 u64 64),Z2827,Z2827⟩⟩,⟨⟨(R u107 Z542 107),Z4783,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u26 Z1312 26),Z5756,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2090,(R Z7004 u70 70),Z2090,Z2090⟩,⟨Z3242,Z7837,Z3242,Z3242⟩⟩,⟨⟨Z921,(R Z4950 u126 126),Z921,Z921⟩,⟨(R u93 Z1497 93),Z6006,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2316 109),Z7250,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3619⟩⟩,⟨⟨⟨Z161,(R Z4038 u124 124),Z161,Z161⟩,⟨Z1091,(R Z5283 u126 126),Z1091,Z1091⟩,⟨Z1756,Z6788,Z1756,Z1756⟩,⟨(R u113 Z2617 113),(R Z7560 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z348,(R Z4584 u126 126),Z348,Z348⟩,⟨Z1188,Z5482,Z1188,Z1188⟩,⟨Z1983,(R (R Z6916 u64 64) u70 70),Z1983,Z1983⟩,⟨(R u56 Z2847 56),(R Z7731 u64 64),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z599,(R Z4811 u126 126),Z599,Z599⟩,⟨Z1383,(R Z5787 u124 124),Z1383,Z1383⟩,⟨(R Z2202 u122 122),(R (R Z7035 u64 64) u70 70),(R Z2202 u122 122),(R Z2202 u122 122)⟩,Z3319⟩,⟨⟨Z970,(R Z5000 u126 126),Z970,Z970⟩,⟨(R u93 (R u78 Z1548 78) 93),Z6186,(R u93 (R u78 Z1548 78) 93),(R u93 (R u78 Z1548 78) 93)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z7410 u64 64),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3765,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1003,(R Z5039 u124 124),Z1003,Z1003⟩,⟨Z1605,Z6430,Z1605,Z1605⟩,⟨(R u49 Z2505 49),Z7448,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z193,Z4206,Z193,Z193⟩,⟨Z1114,Z5335,Z1114,Z1114⟩,⟨Z1856,Z6823,Z1856,Z1856⟩,⟨(R u113 Z2712 113),(R Z7626 u64 64),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z369,(R Z4700 u124 124),Z369,Z369⟩,⟨(R u56 Z1219 56),(R Z5557 u126 126),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2046,(R Z6961 u70 70),Z2046,Z2046⟩,⟨Z2999,Z7782,Z2999,Z2999⟩⟩,⟨⟨(R u16 Z727 16),Z4884,(R u16 Z727 16),(R u16 Z727 16)⟩,⟨Z1413,(R Z5830 u126 126),Z1413,Z1413⟩,⟨(R u107 Z2235 107),(R Z7117 u64 64),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3388⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3829,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1026,Z5200,Z1026,Z1026⟩,⟨Z1630,(R Z6598 u64 64),Z1630,Z1630⟩,⟨Z2522,Z7471,Z2522,Z2522⟩⟩,⟨⟨Z300,(R Z4304 u124 124),Z300,Z300⟩,⟨Z1149,Z5403,Z1149,Z1149⟩,⟨Z1880,(R Z6855 u64 64),Z1880,Z1880⟩,⟨(R (R Z2781 u120 120) u126 126),Z7656,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R Z455 u77 77),(R Z4748 u124 124),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R Z1251 u120 120),Z5675,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u56 Z2066 56),(R Z6982 u70 70),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7816 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u16 Z797 16),Z4930,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1433,(R (R Z5860 u124 124) u126 126),Z1433,Z1433⟩,⟨(R u107 Z2272 107),(R Z7201 u64 64),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3881,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1042,(R Z5232 u124 124),Z1042,Z1042⟩,⟨(R Z1674 u80 80),Z6736,(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R u113 Z2558 113),(R Z7511 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z333,Z4418,Z333,Z333⟩,⟨Z1175,Z5446,Z1175,Z1175⟩,⟨Z1939,(R Z6889 u70 70),Z1939,Z1939⟩,⟨Z2831,Z7682,Z2831,Z2831⟩⟩,⟨⟨(R u107 Z551 107),Z4790,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u26 Z1318 26),(R Z5765 u124 124),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R Z2099 u120 120),(R Z7010 u70 70),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨Z3260,(R Z7845 u64 64),Z3260,Z3260⟩⟩,⟨⟨Z932,Z4961,Z932,Z932⟩,⟨(R u93 (R Z1513 u77 77) 93),(R Z6050 u70 70),(R u93 (R Z1513 u77 77) 93),(R u93 (R Z1513 u77 77) 93)⟩,⟨(R u109 Z2323 109),(R Z7264 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3635⟩⟩,⟨⟨⟨Z172,Z4054,Z172,Z172⟩,⟨Z1098,(R Z5290 u126 126),Z1098,Z1098⟩,⟨Z1778,Z6793,Z1778,Z1778⟩,⟨(R u56 Z2647 56),Z7569,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z352,Z4618,Z352,Z352⟩,⟨Z1192,Z5487,Z1192,Z1192⟩,⟨(R Z1993 u70 70),(R Z6936 u70 70),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R u56 Z2856 56),(R Z7740 u64 64),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z611,(R Z4824 u126 126),Z611,Z611⟩,⟨Z1388,(R Z5793 u124 124),Z1388,Z1388⟩,⟨(R Z2206 u122 122),Z7073,(R Z2206 u122 122),(R Z2206 u122 122)⟩,Z3328⟩,⟨⟨Z986,Z5015,Z986,Z986⟩,⟨Z1577,Z6218,Z1577,Z1577⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7415,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3719,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z992,Z5021,Z992,Z992⟩,⟨Z1582,Z6334,Z1582,Z1582⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7425,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z178,Z4084,Z178,Z178⟩,⟨Z1103,(R Z5301 u126 126),Z1103,Z1103⟩,⟨Z1784,Z6801,Z1784,Z1784⟩,⟨(R (R Z2675 u120 120) u124 124),Z7588,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z357,Z4652,Z357,Z357⟩,⟨Z1199,(R Z5497 u126 126),Z1199,Z1199⟩,⟨Z2018,(R Z6941 u70 70),Z2018,Z2018⟩,⟨(R (R u56 Z2866 56) u64 64),(R Z7758 u64 64),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R Z616 u80 80),Z4863,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1394,(R Z5804 u124 124),Z1394,Z1394⟩,⟨(R u43 Z2223 43),Z7079,(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3793,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1008,Z5046,Z1008,Z1008⟩,⟨(R u93 Z1611 93),Z6450,(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u113 Z2510 113),Z7454,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4228,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1128,Z5377,Z1128,Z1128⟩,⟨Z1864,Z6839,Z1864,Z1864⟩,⟨(R u113 Z2720 113),Z7643,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z386,(R Z4730 u126 126),Z386,Z386⟩,⟨Z1229,(R Z5574 u124 124),Z1229,Z1229⟩,⟨Z2051,(R (R Z6970 u64 64) u70 70),Z2051,Z2051⟩,⟨(R u107 Z3041 107),Z7788,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R Z4896 u126 126),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨Z1419,(R Z5840 u124 124),Z1419,Z1419⟩,⟨(R u43 Z2243 43),Z7139,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3860,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1031,Z5207,Z1031,Z1031⟩,⟨(R u16 Z1642 16),(R Z6698 u64 64),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u58 (R u49 Z2527 49) 58),Z7479,(R u58 (R u49 Z2527 49) 58),(R u58 (R u49 Z2527 49) 58)⟩⟩,⟨⟨Z321,(R Z4362 u126 126),Z321,Z321⟩,⟨Z1154,Z5411,Z1154,Z1154⟩,⟨Z1886,(R Z6868 u64 64),Z1886,Z1886⟩,⟨(R (R Z2786 u120 120) u126 126),Z7668,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R u78 Z496 78),Z4774,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u26 Z1258 26),(R Z5695 u124 124),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2077,(R Z6996 u70 70),Z2077,Z2077⟩,⟨(R Z3232 u64 64),(R Z7826 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4936,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1461 u90 90) u124 124),(R (R Z5872 u124 124) u126 126),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u45 Z2307 45),Z7228,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3974,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1065,Z5269,Z1065,Z1065⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6758,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2602 113),(R Z7530 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z341,Z4566,Z341,Z341⟩,⟨Z1180,(R Z5471 u126 126),Z1180,Z1180⟩,⟨Z1962,(R Z6897 u70 70),Z1962,Z1962⟩,⟨(R Z2836 u120 120),Z7693,(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨Z565,(R Z4797 u126 126),Z565,Z565⟩,⟨(R u58 (R u26 Z1325 26) 58),Z5774,(R u58 (R u26 Z1325 26) 58),(R u58 (R u26 Z1325 26) 58)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7022 u70 70),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R (R (R Z3311 u120 120) u124 124) u126 126)⟩,⟨⟨Z957,(R Z4976 u124 124),Z957,Z957⟩,⟨Z1519,(R Z6086 u70 70),Z1519,Z1519⟩,⟨(R u45 Z2331 45),Z7402,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3756,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z996,(R Z5027 u126 126),Z996,Z996⟩,⟨Z1592,Z6402,Z1592,Z1592⟩,⟨(R Z2456 u64 64),Z7430,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z186,(R Z4112 u124 124),Z186,Z186⟩,⟨Z1107,(R (R Z5310 u124 124) u126 126),Z1107,Z1107⟩,⟨(R u107 Z1827 107),Z6810,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R (R Z2679 u120 120) u124 124),(R Z7596 u64 64),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R u16 Z361 16),Z4670,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R u56 Z1205 56),(R Z5507 u124 124),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2026,(R Z6947 u70 70),Z2026,Z2026⟩,⟨(R u113 Z2937 113),(R Z7765 u64 64),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R u78 (R (R Z719 u70 70) u77 77) 78) u80 80),Z4871,(R (R u78 (R (R Z719 u70 70) u77 77) 78) u80 80),(R (R u78 (R (R Z719 u70 70) u77 77) 78) u80 80)⟩,⟨Z1403,(R (R Z5814 u124 124) u126 126),Z1403,Z1403⟩,⟨(R u107 Z2227 107),Z7097,(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3810,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1018,(R (R Z5054 u124 124) u126 126),Z1018,Z1018⟩,⟨Z1616,Z6506,Z1616,Z1616⟩,⟨(R u113 Z2514 113),Z7458,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z263,Z4236,Z263,Z263⟩,⟨Z1139,Z5385,Z1139,Z1139⟩,⟨Z1873,Z6843,Z1873,Z1873⟩,⟨(R u56 Z2745 56),Z7648,(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),Z4737,(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨Z1235,Z5580,Z1235,Z1235⟩,⟨(R u56 Z2057 56),(R Z6974 u70 70),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u58 Z3067 58),(R Z7795 u64 64),(R u58 Z3067 58),(R u58 Z3067 58)⟩⟩,⟨⟨(R u16 Z784 16),(R Z4903 u126 126),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u26 Z1424 26),Z5846,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u43 Z2248 43),(R Z7157 u64 64),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3498⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3866,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1035,Z5215,Z1035,Z1035⟩,⟨Z1656,(R Z6721 u70 70),Z1656,Z1656⟩,⟨(R u58 (R u49 Z2531 49) 58),(R Z7487 u64 64),(R u58 (R u49 Z2531 49) 58),(R u58 (R u49 Z2531 49) 58)⟩⟩,⟨⟨Z325,Z4396,Z325,Z325⟩,⟨Z1160,Z5423,Z1160,Z1160⟩,⟨Z1890,(R Z6873 u64 64),Z1890,Z1890⟩,⟨(R u56 Z2797 56),Z7673,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z512,Z4779,Z512,Z512⟩,⟨(R Z1304 u90 90),Z5701,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2084,(R Z7001 u70 70),Z2084,Z2084⟩,⟨Z3238,Z7833,Z3238,Z3238⟩⟩,⟨⟨Z883,Z4946,Z883,Z883⟩,⟨(R (R Z1465 u90 90) u124 124),Z5986,(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u109 Z2313 109),Z7244,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3613⟩⟩,⟨⟨⟨Z158,Z3996,Z158,Z158⟩,⟨(R u93 Z1076 93),(R Z5274 u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1744,Z6784,Z1744,Z1744⟩,⟨(R u113 Z2613 113),(R Z7545 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z345,(R Z4578 u124 124),Z345,Z345⟩,⟨Z1184,(R Z5478 u124 124),Z1184,Z1184⟩,⟨Z1975,(R Z6906 u70 70),Z1975,Z1975⟩,⟨(R u56 Z2843 56),(R Z7722 u64 64),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z589,Z4805,Z589,Z589⟩,⟨Z1362,(R Z5781 u126 126),Z1362,Z1362⟩,⟨(R u58 Z2169 58),(R (R Z7030 u64 64) u70 70),(R u58 Z2169 58),(R u58 Z2169 58)⟩,(R (R Z3315 u120 120) u124 124)⟩,⟨⟨Z962,Z4994,Z962,Z962⟩,⟨(R u26 Z1537 26),Z6122,(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨(R u45 Z2337 45),Z7406,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3761,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1000,(R Z5034 u126 126),Z1000,Z1000⟩,⟨(R u93 Z1602 93),Z6418,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R Z2485 u80 80),(R Z7443 u64 64),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z190,Z4120,Z190,Z190⟩,⟨Z1111,(R Z5325 u126 126),Z1111,Z1111⟩,⟨Z1849,Z6820,Z1849,Z1849⟩,⟨(R u49 Z2688 49),(R Z7617 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z366,(R Z4688 u126 126),Z366,Z366⟩,⟨(R u56 Z1211 56),(R Z5548 u124 124),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z2041,(R Z6955 u70 70),Z2041,Z2041⟩,⟨(R u58 (R u26 Z2959 26) 58),Z7776,(R u58 (R u26 Z2959 26) 58),(R u58 (R u26 Z2959 26) 58)⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),Z4876,(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨Z1410,(R Z5826 u126 126),Z1410,Z1410⟩,⟨(R u107 Z2232 107),Z7112,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3826,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1022,Z5196,Z1022,Z1022⟩,⟨Z1625,Z6550,Z1625,Z1625⟩,⟨(R u113 Z2518 113),(R Z7467 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z271 u14 14),Z4250,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R Z1146 u70 70),(R Z5394 u124 124),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1877,Z6849,Z1877,Z1877⟩,⟨Z2754,Z7653,Z2754,Z2754⟩⟩,⟨⟨(R u1 Z414 1),Z4743,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1244,(R Z5669 u124 124),Z1244,Z1244⟩,⟨(R u56 Z2063 56),(R Z6978 u70 70),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u109 Z3143 109),(R Z7811 u64 64),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u16 Z794 16),Z4927,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u26 Z1428 26),(R Z5854 u124 124),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u43 Z2252 43),Z7191,(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3875,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1039,Z5228,Z1039,Z1039⟩,⟨Z1666,(R Z6727 u70 70),Z1666,Z1666⟩,⟨(R u113 Z2552 113),Z7504,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z330,(R Z4412 u124 124),Z330,Z330⟩,⟨Z1165,(R Z5428 u124 124),Z1165,Z1165⟩,⟨(R u109 Z1924 109),(R Z6880 u64 64),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2828,Z7678,Z2828,Z2828⟩⟩,⟨⟨(R u107 Z545 107),Z4785,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u58 (R u26 Z1314 26) 58),(R Z5758 u124 124),(R u58 (R u26 Z1314 26) 58),(R u58 (R u26 Z1314 26) 58)⟩,⟨Z2093,(R Z7005 u70 70),Z2093,Z2093⟩,⟨Z3244,(R Z7839 u64 64),Z3244,Z3244⟩⟩,⟨⟨Z922,Z4951,Z922,Z922⟩,⟨(R u93 Z1501 93),Z6008,(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u109 Z2319 109),Z7253,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3620⟩⟩,⟨⟨⟨Z162,(R Z4040 u124 124),Z162,Z162⟩,⟨Z1095,Z5284,Z1095,Z1095⟩,⟨Z1769,Z6789,Z1769,Z1769⟩,⟨Z2628,Z7561,Z2628,Z2628⟩⟩,⟨⟨Z349,Z4588,Z349,Z349⟩,⟨Z1189,Z5483,Z1189,Z1189⟩,⟨Z1986,(R Z6932 u70 70),Z1986,Z1986⟩,⟨(R u56 Z2850 56),Z7733,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z605,Z4812,Z605,Z605⟩,⟨Z1384,(R Z5788 u126 126),Z1384,Z1384⟩,⟨Z2203,Z7044,Z2203,Z2203⟩,Z3320⟩,⟨⟨Z983,Z5012,Z983,Z983⟩,⟨(R u93 (R u78 Z1553 78) 93),Z6194,(R u93 (R u78 Z1553 78) 93),(R u93 (R u78 Z1553 78) 93)⟩,⟨(R u109 Z2360 109),Z7411,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3767,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1004,(R Z5040 u126 126),Z1004,Z1004⟩,⟨Z1606,Z6434,Z1606,Z1606⟩,⟨(R u113 Z2506 113),Z7449,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z194,Z4208,Z194,Z194⟩,⟨Z1115,(R Z5337 u124 124),Z1115,Z1115⟩,⟨Z1858,Z6824,Z1858,Z1858⟩,⟨(R u113 Z2713 113),(R Z7629 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u16 Z370 16),(R Z4702 u126 126),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R u56 Z1220 56),Z5561,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2047,(R Z6962 u70 70),Z2047,Z2047⟩,⟨(R u43 Z3005 43),Z7783,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u16 Z732 16),(R Z4887 u126 126),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u26 Z1414 26),Z5831,(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u107 Z2237 107),Z7119,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3436⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3830,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1027,Z5202,Z1027,Z1027⟩,⟨(R u16 Z1631 16),(R Z6600 u64 64),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u49 Z2523 49),Z7474,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z308,Z4338,Z308,Z308⟩,⟨Z1150,(R Z5405 u124 124),Z1150,Z1150⟩,⟨Z1881,Z6857,Z1881,Z1881⟩,⟨(R (R Z2782 u120 120) u126 126),Z7657,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z459,(R Z4749 u126 126),Z459,Z459⟩,⟨(R Z1252 u120 120),(R Z5677 u124 124),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z2067,(R (R Z6991 u64 64) u70 70),Z2067,Z2067⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7818,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4931,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1444,(R Z5861 u124 124),Z1444,Z1444⟩,⟨(R u107 Z2273 107),Z7215,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3883,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1045,(R Z5233 u126 126),Z1045,Z1045⟩,⟨(R Z1675 u80 80),Z6738,(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨Z2575,Z7522,Z2575,Z2575⟩⟩,⟨⟨Z334,Z4494,Z334,Z334⟩,⟨Z1176,Z5447,Z1176,Z1176⟩,⟨Z1943,(R Z6891 u70 70),Z1943,Z1943⟩,⟨Z2832,(R Z7684 u64 64),Z2832,Z2832⟩⟩,⟨⟨(R u107 Z556 107),Z4791,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u58 (R u26 Z1320 26) 58),(R Z5766 u126 126),(R u58 (R u26 Z1320 26) 58),(R u58 (R u26 Z1320 26) 58)⟩,⟨(R Z2100 u120 120),(R Z7012 u70 70),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨Z3261,(R Z7847 u64 64),Z3261,Z3261⟩⟩,⟨⟨(R Z933 u90 90),(R Z4963 u124 124),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u93 (R Z1515 u77 77) 93),(R Z6054 u70 70),(R u93 (R Z1515 u77 77) 93),(R u93 (R Z1515 u77 77) 93)⟩,⟨(R u109 Z2325 109),(R Z7282 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3641⟩⟩,⟨⟨⟨Z173,Z4056,Z173,Z173⟩,⟨Z1099,(R Z5295 u124 124),Z1099,Z1099⟩,⟨Z1779,Z6794,Z1779,Z1779⟩,⟨Z2648,Z7572,Z2648,Z2648⟩⟩,⟨⟨Z353,Z4628,Z353,Z353⟩,⟨Z1193,(R Z5491 u124 124),Z1193,Z1193⟩,⟨(R Z1994 u70 70),(R Z6937 u70 70),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u56 Z2859 56),Z7750,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R Z612 u80 80),Z4844,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1389,(R Z5794 u126 126),Z1389,Z1389⟩,⟨(R u43 Z2212 43),Z7074,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3335⟩,⟨⟨Z988,Z5016,Z988,Z988⟩,⟨Z1578,(R Z6232 u64 64),Z1578,Z1578⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7418,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3721,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z993,Z5023,Z993,Z993⟩,⟨Z1589,(R Z6346 u64 64),Z1589,Z1589⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7427,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z179,Z4096,Z179,Z179⟩,⟨Z1104,(R Z5304 u124 124),Z1104,Z1104⟩,⟨(R u43 Z1789 43),(R Z6805 u64 64),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R (R Z2676 u120 120) u124 124),Z7590,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R u16 Z358 16),Z4656,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1200,(R Z5500 u124 124),Z1200,Z1200⟩,⟨Z2020,(R Z6942 u70 70),Z2020,Z2020⟩,⟨Z2893,Z7759,Z2893,Z2893⟩⟩,⟨⟨(R Z617 u80 80),(R Z4865 u124 124),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1395,(R Z5805 u126 126),Z1395,Z1395⟩,⟨(R u43 Z2224 43),(R Z7081 u64 64),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3794,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1009,(R Z5048 u124 124),Z1009,Z1009⟩,⟨(R u93 Z1612 93),Z6454,(R u93 Z1612 93),(R u93 Z1612 93)⟩,⟨(R u113 Z2511 113),Z7455,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4230,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1132,(R Z5379 u124 124),Z1132,Z1132⟩,⟨Z1866,Z6840,Z1866,Z1866⟩,⟨(R u113 Z2725 113),Z7644,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z389,(R Z4732 u126 126),Z389,Z389⟩,⟨Z1230,(R Z5575 u126 126),Z1230,Z1230⟩,⟨(R u56 Z2052 56),(R Z6971 u70 70),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u107 Z3042 107),(R Z7790 u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z776 u77 77),Z4897,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1420,(R Z5841 u126 126),Z1420,Z1420⟩,⟨(R u43 Z2244 43),Z7141,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3861,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1032,Z5208,Z1032,Z1032⟩,⟨(R Z1647 u64 64),(R Z6713 u70 70),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u49 Z2528 49),(R Z7482 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z322,(R Z4364 u126 126),Z322,Z322⟩,⟨Z1155,(R (R Z5415 u124 124) u126 126),Z1155,Z1155⟩,⟨Z1887,Z6869,Z1887,Z1887⟩,⟨Z2787,Z7669,Z2787,Z2787⟩⟩,⟨⟨(R u78 Z498 78),Z4775,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u93 Z1292 93),(R Z5696 u126 126),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2079,(R Z6997 u70 70),Z2079,Z2079⟩,⟨(R Z3234 u64 64),Z7827,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4938,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1462 u90 90) u124 124),Z5962,(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u45 Z2309 45),Z7234,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3976,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1067 u29 29),Z5270,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6779,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2603 113),Z7534,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z342,Z4568,Z342,Z342⟩,⟨Z1181,Z5473,Z1181,Z1181⟩,⟨Z1964,(R (R Z6900 u64 64) u70 70),Z1964,Z1964⟩,⟨(R Z2837 u120 120),(R Z7696 u64 64),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨(R u16 Z576 16),Z4798,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u58 (R u26 Z1326 26) 58),(R Z5776 u124 124),(R u58 (R u26 Z1326 26) 58),(R u58 (R u26 Z1326 26) 58)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7023 u70 70),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R (R (R Z3312 u120 120) u124 124) u126 126)⟩,⟨⟨Z958,(R Z4977 u126 126),Z958,Z958⟩,⟨(R u26 Z1530 26),(R (R Z6098 u64 64) u70 70),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u45 Z2332 45),Z7403,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3758,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z997,Z5028,Z997,Z997⟩,⟨(R u93 Z1599 93),Z6406,(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨Z2482,(R Z7433 u64 64),Z2482,Z2482⟩⟩,⟨⟨Z187,(R Z4114 u126 126),Z187,Z187⟩,⟨Z1108,(R Z5311 u124 124),Z1108,Z1108⟩,⟨(R u107 Z1828 107),Z6812,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R (R Z2680 u120 120) u124 124),Z7601,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z363,Z4674,Z363,Z363⟩,⟨Z1207,(R Z5508 u126 126),Z1207,Z1207⟩,⟨Z2028,(R Z6949 u70 70),Z2028,Z2028⟩,⟨(R Z2942 u122 122),(R Z7767 u64 64),(R Z2942 u122 122),(R Z2942 u122 122)⟩⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),(R Z4873 u124 124),(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨Z1404,(R Z5815 u124 124),Z1404,Z1404⟩,⟨(R u107 Z2228 107),Z7108,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3816,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1019,(R Z5055 u124 124),Z1019,Z1019⟩,⟨Z1617,Z6514,Z1617,Z1617⟩,⟨(R u113 Z2515 113),(R Z7460 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4244 u124 124),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R Z1142 u70 70),(R Z5387 u124 124),(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨Z1874,Z6844,Z1874,Z1874⟩,⟨(R u56 Z2748 56),Z7649,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R Z402 u70 70),Z4739,(R Z402 u70 70),(R Z402 u70 70)⟩,⟨Z1238,(R (R Z5584 u124 124) u126 126),Z1238,Z1238⟩,⟨(R u56 Z2059 56),(R Z6975 u70 70),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R Z3077 u64 64),Z7797,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u16 Z785 16),Z4921,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u26 Z1425 26),(R (R Z5850 u124 124) u126 126),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u43 Z2249 43),Z7158,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3500⟩⟩,⟨⟨⟨Z88,Z3868,Z88,Z88⟩,⟨Z1036,(R Z5219 u124 124),Z1036,Z1036⟩,⟨Z1658,(R Z6723 u70 70),Z1658,Z1658⟩,⟨(R u49 Z2532 49),Z7491,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z326,Z4398,Z326,Z326⟩,⟨Z1161,Z5424,Z1161,Z1161⟩,⟨(R u45 Z1892 45),Z6875,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2807,Z7674,Z2807,Z2807⟩⟩,⟨⟨(R u43 Z522 43),(R Z4781 u124 124),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u26 Z1310 26),(R (R Z5705 u124 124) u126 126),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2086,(R Z7002 u70 70),Z2086,Z2086⟩,⟨Z3239,Z7834,Z3239,Z3239⟩⟩,⟨⟨(R u26 Z894 26),Z4947,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u93 Z1493 93),Z5990,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2314 109),(R Z7247 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3614⟩⟩,⟨⟨⟨Z159,Z4012,Z159,Z159⟩,⟨(R u93 Z1077 93),(R Z5275 u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1754,Z6786,Z1754,Z1754⟩,⟨(R u113 Z2614 113),Z7552,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z346,(R Z4580 u124 124),Z346,Z346⟩,⟨Z1186,(R Z5479 u126 126),Z1186,Z1186⟩,⟨Z1980,(R Z6907 u70 70),Z1980,Z1980⟩,⟨(R u56 Z2844 56),Z7727,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z593,Z4806,Z593,Z593⟩,⟨Z1365,Z5782,Z1365,Z1365⟩,⟨(R u58 Z2175 58),(R Z7031 u70 70),(R u58 Z2175 58),(R u58 Z2175 58)⟩,(R (R (R Z3316 u120 120) u124 124) u126 126)⟩,⟨⟨Z967,Z4997,Z967,Z967⟩,⟨(R (R Z1543 u14 14) u29 29),Z6178,(R (R Z1543 u14 14) u29 29),(R (R Z1543 u14 14) u29 29)⟩,⟨(R u109 Z2356 109),Z7407,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3762,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1001,Z5035,Z1001,Z1001⟩,⟨Z1603,Z6422,Z1603,Z1603⟩,⟨(R u49 Z2491 49),Z7444,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z191,Z4196,Z191,Z191⟩,⟨Z1112,Z5332,Z1112,Z1112⟩,⟨Z1850,Z6821,Z1850,Z1850⟩,⟨(R u49 Z2694 49),(R Z7622 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u16 Z367 16),Z4692,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R u56 Z1216 56),Z5554,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2043,(R (R Z6958 u64 64) u70 70),Z2043,Z2043⟩,⟨(R u58 (R u26 Z2962 26) 58),Z7777,(R u58 (R u26 Z2962 26) 58),(R u58 (R u26 Z2962 26) 58)⟩⟩,⟨⟨Z724,Z4878,Z724,Z724⟩,⟨Z1411,Z5827,Z1411,Z1411⟩,⟨(R u107 Z2233 107),Z7114,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3827,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1023,Z5198,Z1023,Z1023⟩,⟨Z1627,Z6554,Z1627,Z1627⟩,⟨(R u113 Z2519 113),Z7468,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z272 u14 14),Z4252,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R Z1147 u70 70),(R Z5395 u126 126),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z1878,Z6850,Z1878,Z1878⟩,⟨Z2759,Z7654,Z2759,Z2759⟩⟩,⟨⟨(R u65 Z434 65),Z4745,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1249 u120 120),(R Z5670 u126 126),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2064,(R Z6979 u70 70),Z2064,Z2064⟩,⟨(R u109 Z3145 109),Z7812,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u16 Z795 16),Z4928,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u26 Z1429 26),(R Z5855 u126 126),(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨(R u107 Z2269 107),Z7192,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3876,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1040,Z5229,Z1040,Z1040⟩,⟨Z1669,(R (R Z6730 u64 64) u70 70),Z1669,Z1669⟩,⟨(R u113 Z2554 113),Z7506,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z331,(R Z4414 u126 126),Z331,Z331⟩,⟨Z1167,(R Z5429 u126 126),Z1167,Z1167⟩,⟨(R u109 Z1925 109),(R Z6882 u64 64),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2829,Z7679,Z2829,Z2829⟩⟩,⟨⟨(R u107 Z547 107),Z4787,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u58 (R u26 Z1316 26) 58),(R Z5759 u126 126),(R u58 (R u26 Z1316 26) 58),(R u58 (R u26 Z1316 26) 58)⟩,⟨(R Z2096 u120 120),(R Z7006 u70 70),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨Z3246,(R Z7841 u64 64),Z3246,Z3246⟩⟩,⟨⟨(R Z930 u90 90),Z4952,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u93 Z1503 93),(R Z6034 u70 70),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u109 Z2320 109),(R Z7256 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3632⟩⟩,⟨⟨⟨Z164,(R Z4042 u126 126),Z164,Z164⟩,⟨Z1096,Z5287,Z1096,Z1096⟩,⟨Z1773,Z6790,Z1773,Z1773⟩,⟨(R u56 Z2645 56),(R Z7563 u64 64),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨Z350,Z4592,Z350,Z350⟩,⟨Z1190,(R Z5485 u124 124),Z1190,Z1190⟩,⟨(R Z1991 u70 70),(R Z6933 u70 70),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R u56 Z2852 56),Z7736,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z606,Z4821,Z606,Z606⟩,⟨Z1385,Z5789,Z1385,Z1385⟩,⟨(R Z2204 u122 122),Z7068,(R Z2204 u122 122),(R Z2204 u122 122)⟩,Z3322⟩,⟨⟨Z984,Z5013,Z984,Z984⟩,⟨(R u78 Z1559 78),Z6206,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7413,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3769,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1005,Z5042,Z1005,Z1005⟩,⟨Z1607,Z6438,Z1607,Z1607⟩,⟨(R u113 Z2507 113),Z7450,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4216,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1122,(R Z5338 u126 126),Z1122,Z1122⟩,⟨Z1859,Z6825,Z1859,Z1859⟩,⟨(R u113 Z2714 113),(R Z7631 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u16 Z371 16),(R Z4704 u126 126),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u56 Z1221 56),Z5567,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2048,(R Z6963 u70 70),Z2048,Z2048⟩,⟨(R u43 Z3009 43),Z7784,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z750,(R Z4891 u124 124),Z750,Z750⟩,⟨(R u26 Z1415 26),(R (R Z5835 u124 124) u126 126),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u107 Z2239 107),Z7132,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3831,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1028,Z5203,Z1028,Z1028⟩,⟨(R u16 Z1633 16),Z6638,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u58 (R u49 Z2524 49) 58),Z7475,(R u58 (R u49 Z2524 49) 58),(R u58 (R u49 Z2524 49) 58)⟩⟩,⟨⟨Z309,Z4348,Z309,Z309⟩,⟨Z1151,(R Z5406 u126 126),Z1151,Z1151⟩,⟨Z1882,(R Z6862 u64 64),Z1882,Z1882⟩,⟨(R Z2783 u120 120),(R Z7659 u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u26 Z475 26),Z4768,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R Z1253 u120 120),Z5682,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u56 Z2068 56),(R Z6992 u70 70),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u58 Z3176 58),Z7820,(R u58 Z3176 58),(R u58 Z3176 58)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4932,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1445,(R (R Z5866 u124 124) u126 126),Z1445,Z1445⟩,⟨(R u107 Z2275 107),Z7223,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3884,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1046,Z5253,Z1046,Z1046⟩,⟨(R Z1677 u80 80),Z6740,(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨(R u49 Z2576 49),Z7523,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z335,(R Z4506 u126 126),Z335,Z335⟩,⟨Z1177,(R Z5452 u126 126),Z1177,Z1177⟩,⟨Z1955,(R Z6892 u70 70),Z1955,Z1955⟩,⟨Z2833,(R Z7686 u64 64),Z2833,Z2833⟩⟩,⟨⟨(R u107 Z557 107),Z4792,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u58 (R u26 Z1322 26) 58),Z5767,(R u58 (R u26 Z1322 26) 58),(R u58 (R u26 Z1322 26) 58)⟩,⟨(R Z2101 u120 120),(R (R Z7015 u64 64) u70 70),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨Z3262,(R Z7850 u64 64),Z3262,Z3262⟩⟩,⟨⟨(R Z934 u90 90),(R Z4964 u126 126),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u93 (R Z1516 u77 77) 93),(R Z6058 u70 70),(R u93 (R Z1516 u77 77) 93),(R u93 (R Z1516 u77 77) 93)⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z7289 u64 64),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,Z3652⟩⟩,⟨⟨⟨Z175,Z4066,Z175,Z175⟩,⟨Z1100,(R Z5296 u126 126),Z1100,Z1100⟩,⟨Z1780,Z6796,Z1780,Z1780⟩,⟨Z2652,Z7574,Z2652,Z2652⟩⟩,⟨⟨Z354,Z4632,Z354,Z354⟩,⟨Z1194,(R Z5492 u126 126),Z1194,Z1194⟩,⟨(R Z1995 u70 70),(R Z6938 u70 70),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z7753 u64 64),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4846 u124 124),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1390,Z5796,Z1390,Z1390⟩,⟨(R u43 Z2213 43),Z7075,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3337⟩,⟨⟨Z989,(R Z5018 u124 124),Z989,Z989⟩,⟨Z1579,Z6298,Z1579,Z1579⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7419,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3722,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z994,Z5024,Z994,Z994⟩,⟨Z1590,(R Z6348 u64 64),Z1590,Z1590⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7428,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z184,Z4104,Z184,Z184⟩,⟨Z1105,(R Z5305 u126 126),Z1105,Z1105⟩,⟨(R u107 Z1815 107),Z6806,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R Z2677 u120 120),Z7592,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z359,(R Z4664 u124 124),Z359,Z359⟩,⟨Z1201,(R Z5501 u126 126),Z1201,Z1201⟩,⟨Z2021,(R Z6943 u70 70),Z2021,Z2021⟩,⟨(R u58 (R u49 Z2902 49) 58),(R Z7762 u64 64),(R u58 (R u49 Z2902 49) 58),(R u58 (R u49 Z2902 49) 58)⟩⟩,⟨⟨(R u78 Z716 78),(R Z4866 u126 126),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1397,(R Z5808 u124 124),Z1397,Z1397⟩,⟨(R u43 Z2225 43),Z7083,(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3799,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1016,(R Z5049 u126 126),Z1016,Z1016⟩,⟨(R u93 Z1613 93),Z6474,(R u93 Z1613 93),(R u93 Z1613 93)⟩,⟨(R u113 Z2512 113),Z7456,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4232,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1134,(R Z5380 u126 126),Z1134,Z1134⟩,⟨Z1869,Z6841,Z1869,Z1869⟩,⟨(R u113 Z2726 113),Z7646,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z398,Z4734,Z398,Z398⟩,⟨Z1232,(R Z5578 u124 124),Z1232,Z1232⟩,⟨Z2054,(R Z6972 u70 70),Z2054,Z2054⟩,⟨(R u107 Z3044 107),Z7791,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u16 Z782 16),(R (R Z4901 u124 124) u126 126),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1422,(R Z5844 u124 124),Z1422,Z1422⟩,⟨(R u43 Z2245 43),(R Z7144 u64 64),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3862,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1033,Z5213,Z1033,Z1033⟩,⟨Z1653,(R Z6716 u70 70),Z1653,Z1653⟩,⟨(R u49 Z2529 49),Z7483,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z323,Z4384,Z323,Z323⟩,⟨Z1156,(R Z5416 u124 124),Z1156,Z1156⟩,⟨Z1888,Z6870,Z1888,Z1888⟩,⟨(R u56 Z2795 56),Z7670,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u78 Z503 78),Z4777,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u93 Z1293 93),(R Z5699 u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2080,(R Z6998 u70 70),Z2080,Z2080⟩,⟨(R Z3235 u64 64),(R Z7829 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4942,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1463 u90 90) u124 124),Z5978,(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u45 Z2311 45),(R Z7237 u64 64),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3575⟩⟩,⟨⟨⟨Z139,Z3982,Z139,Z139⟩,⟨(R Z1068 u29 29),Z5271,(R Z1068 u29 29),(R Z1068 u29 29)⟩,⟨Z1731,Z6781,Z1731,Z1731⟩,⟨(R u113 Z2604 113),Z7535,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z343,Z4570,Z343,Z343⟩,⟨Z1182,Z5474,Z1182,Z1182⟩,⟨Z1967,(R Z6904 u70 70),Z1967,Z1967⟩,⟨(R Z2838 u120 120),Z7699,(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨Z579,Z4799,Z579,Z579⟩,⟨(R u58 (R u26 Z1327 26) 58),(R Z5777 u126 126),(R u58 (R u26 Z1327 26) 58),(R u58 (R u26 Z1327 26) 58)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7026 u64 64) u70 70),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R (R Z3313 u124 124) u126 126)⟩,⟨⟨Z959,Z4992,Z959,Z959⟩,⟨(R u26 Z1532 26),(R (R Z6100 u64 64) u70 70),(R u26 Z1532 26),(R u26 Z1532 26)⟩,⟨(R u45 Z2334 45),Z7404,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3759,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z998,Z5031,Z998,Z998⟩,⟨(R u93 Z1600 93),Z6410,(R u93 Z1600 93),(R u93 Z1600 93)⟩,⟨(R Z2483 u80 80),Z7434,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z188,(R Z4116 u126 126),Z188,Z188⟩,⟨Z1109,(R Z5312 u126 126),Z1109,Z1109⟩,⟨Z1833,(R Z6817 u64 64),Z1833,Z1833⟩,⟨Z2681,(R Z7604 u64 64),Z2681,Z2681⟩⟩,⟨⟨(R u16 Z364 16),Z4676,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u56 Z1208 56),Z5527,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2032,(R Z6950 u70 70),Z2032,Z2032⟩,⟨(R u58 (R u26 Z2950 26) 58),Z7772,(R u58 (R u26 Z2950 26) 58),(R u58 (R u26 Z2950 26) 58)⟩⟩,⟨⟨(R (R u78 (R (R Z721 u70 70) u77 77) 78) u80 80),(R Z4874 u126 126),(R (R u78 (R (R Z721 u70 70) u77 77) 78) u80 80),(R (R u78 (R (R Z721 u70 70) u77 77) 78) u80 80)⟩,⟨Z1407,Z5818,Z1407,Z1407⟩,⟨(R u107 Z2229 107),Z7109,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3817,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1020,(R Z5056 u126 126),Z1020,Z1020⟩,⟨Z1618,Z6518,Z1618,Z1618⟩,⟨(R u113 Z2516 113),Z7462,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z269 u14 14),(R Z4246 u126 126),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R Z1144 u70 70),Z5391,(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z1875,Z6845,Z1875,Z1875⟩,⟨(R u56 Z2749 56),(R Z7651 u64 64),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R (R Z403 u70 70) u80 80),Z4741,(R (R Z403 u70 70) u80 80),(R (R Z403 u70 70) u80 80)⟩,⟨Z1239,(R Z5586 u126 126),Z1239,Z1239⟩,⟨Z2060,(R Z6976 u70 70),Z2060,Z2060⟩,⟨Z3105,(R Z7802 u64 64),Z3105,Z3105⟩⟩,⟨⟨(R u16 Z786 16),Z4922,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u26 Z1426 26),(R Z5851 u124 124),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u43 Z2250 43),(R Z7162 u64 64),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3873,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1037,(R Z5220 u126 126),Z1037,Z1037⟩,⟨Z1660,(R Z6724 u70 70),Z1660,Z1660⟩,⟨(R u113 Z2549 113),(R Z7500 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z328,Z4400,Z328,Z328⟩,⟨Z1163,Z5425,Z1163,Z1163⟩,⟨(R u45 Z1898 45),(R Z6877 u64 64),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2813,Z7675,Z2813,Z2813⟩⟩,⟨⟨(R u43 Z531 43),(R Z4782 u126 126),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u58 (R u26 Z1311 26) 58),Z5755,(R u58 (R u26 Z1311 26) 58),(R u58 (R u26 Z1311 26) 58)⟩,⟨Z2088,(R Z7003 u70 70),Z2088,Z2088⟩,⟨Z3241,(R Z7836 u64 64),Z3241,Z3241⟩⟩,⟨⟨Z906,(R Z4949 u124 124),Z906,Z906⟩,⟨(R u93 Z1494 93),Z5992,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2315 109),Z7248,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3618⟩⟩,⟨⟨⟨Z160,Z4032,Z160,Z160⟩,⟨(R u93 Z1082 93),(R Z5282 u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1755,Z6787,Z1755,Z1755⟩,⟨(R u113 Z2616 113),(R Z7556 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z347,(R Z4582 u126 126),Z347,Z347⟩,⟨Z1187,Z5480,Z1187,Z1187⟩,⟨Z1981,(R Z6913 u70 70),Z1981,Z1981⟩,⟨(R u56 Z2846 56),(R Z7729 u64 64),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z594,(R Z4810 u124 124),Z594,Z594⟩,⟨Z1371,(R (R Z5786 u124 124) u126 126),Z1371,Z1371⟩,⟨Z2177,(R (R Z7033 u64 64) u70 70),Z2177,Z2177⟩,Z3318⟩,⟨⟨Z968,(R Z4999 u124 124),Z968,Z968⟩,⟨(R u93 Z1547 93),Z6182,(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u109 Z2357 109),Z7408,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3763,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1002,Z5036,Z1002,Z1002⟩,⟨Z1604,Z6426,Z1604,Z1604⟩,⟨(R u49 Z2495 49),Z7447,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z192,Z4200,Z192,Z192⟩,⟨Z1113,Z5334,Z1113,Z1113⟩,⟨Z1853,Z6822,Z1853,Z1853⟩,⟨(R u113 Z2708 113),Z7623,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u16 Z368 16),(R Z4698 u124 124),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R u56 Z1217 56),(R Z5556 u124 124),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2044,(R Z6959 u70 70),Z2044,Z2044⟩,⟨(R u58 (R u26 Z2965 26) 58),(R Z7781 u64 64),(R u58 (R u26 Z2965 26) 58),(R u58 (R u26 Z2965 26) 58)⟩⟩,⟨⟨(R u16 Z726 16),(R Z4881 u126 126),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1412,(R Z5829 u124 124),Z1412,Z1412⟩,⟨(R u107 Z2234 107),Z7115,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3828,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1024,Z5199,Z1024,Z1024⟩,⟨(R u16 Z1628 16),Z6586,(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u113 Z2521 113),Z7470,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z273 u14 14),(R Z4302 u124 124),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1148,(R Z5400 u124 124),Z1148,Z1148⟩,⟨Z1879,Z6851,Z1879,Z1879⟩,⟨Z2770,Z7655,Z2770,Z2770⟩⟩,⟨⟨(R u65 Z440 65),Z4746,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1250 u120 120),Z5672,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u56 Z2065 56),(R (R Z6981 u64 64) u70 70),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7814 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u16 Z796 16),Z4929,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1430,Z5856,Z1430,Z1430⟩,⟨(R u107 Z2270 107),Z7193,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3880,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1041,Z5230,Z1041,Z1041⟩,⟨(R Z1672 u80 80),Z6733,(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨(R u113 Z2555 113),Z7507,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z332,(R Z4416 u126 126),Z332,Z332⟩,⟨Z1168,Z5430,Z1168,Z1168⟩,⟨(R u109 Z1931 109),(R Z6886 u70 70),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2830,(R Z7681 u64 64),Z2830,Z2830⟩⟩,⟨⟨(R u107 Z548 107),Z4789,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u58 (R u26 Z1317 26) 58),Z5763,(R u58 (R u26 Z1317 26) 58),(R u58 (R u26 Z1317 26) 58)⟩,⟨(R Z2098 u120 120),(R (R Z7008 u64 64) u70 70),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨Z3258,Z7843,Z3258,Z3258⟩⟩,⟨⟨(R Z931 u90 90),Z4957,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u93 Z1507 93),(R Z6042 u70 70),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u109 Z2322 109),Z7259,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3633⟩⟩,⟨⟨⟨Z165,Z4046,Z165,Z165⟩,⟨Z1097,(R Z5289 u124 124),Z1097,Z1097⟩,⟨Z1774,(R Z6792 u64 64),Z1774,Z1774⟩,⟨(R u56 Z2646 56),Z7568,(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨Z351,(R Z4612 u124 124),Z351,Z351⟩,⟨Z1191,(R Z5486 u126 126),Z1191,Z1191⟩,⟨(R Z1992 u70 70),(R Z6934 u70 70),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R u56 Z2853 56),Z7737,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z607,(R Z4823 u124 124),Z607,Z607⟩,⟨Z1387,Z5791,Z1387,Z1387⟩,⟨(R Z2205 u122 122),Z7070,(R Z2205 u122 122),(R Z2205 u122 122)⟩,Z3325⟩,⟨⟨Z985,Z5014,Z985,Z985⟩,⟨Z1572,Z6214,Z1572,Z1572⟩,⟨(R u109 (R u78 Z2364 78) 109),Z7414,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3773,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1006,(R Z5044 u124 124),Z1006,Z1006⟩,⟨Z1608,(R Z6446 u64 64),Z1608,Z1608⟩,⟨(R u113 Z2508 113),(R Z7452 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4220,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1125,Z5358,Z1125,Z1125⟩,⟨Z1862,(R Z6828 u64 64),Z1862,Z1862⟩,⟨(R u113 Z2718 113),Z7633,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z372,Z4706,Z372,Z372⟩,⟨Z1222,(R Z5570 u126 126),Z1222,Z1222⟩,⟨Z2049,(R Z6966 u70 70),Z2049,Z2049⟩,⟨(R u43 Z3018 43),(R Z7786 u64 64),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R Z4892 u126 126),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u26 Z1416 26),(R Z5836 u124 124),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u107 Z2240 107),Z7133,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3854,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1029,(R Z5205 u124 124),Z1029,Z1029⟩,⟨(R u16 Z1637 16),(R Z6650 u64 64),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u49 Z2525 49),Z7476,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z310,(R Z4358 u124 124),Z310,Z310⟩,⟨Z1152,(R Z5409 u124 124),Z1152,Z1152⟩,⟨Z1884,Z6863,Z1884,Z1884⟩,⟨(R (R Z2784 u120 120) u126 126),(R Z7666 u64 64),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R u78 Z486 78),Z4769,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1254,(R Z5685 u126 126),Z1254,Z1254⟩,⟨(R u56 Z2069 56),(R Z6993 u70 70),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R Z3182 u64 64),(R Z7822 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4934 u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1447,(R Z5867 u124 124),Z1447,Z1447⟩,⟨(R u107 Z2277 107),(R Z7226 u64 64),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3885,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1063 u29 29),(R Z5255 u124 124),(R Z1063 u29 29),(R Z1063 u29 29)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6742,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2579 49),Z7526,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z336,Z4556,Z336,Z336⟩,⟨Z1178,Z5453,Z1178,Z1178⟩,⟨Z1956,(R Z6893 u70 70),Z1956,Z1956⟩,⟨(R Z2834 u120 120),Z7688,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u107 Z558 107),Z4794,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u58 (R u26 Z1323 26) 58),(R Z5771 u124 124),(R u58 (R u26 Z1323 26) 58),(R u58 (R u26 Z1323 26) 58)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7018 u70 70),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3263⟩,⟨⟨Z941,Z4969,Z941,Z941⟩,⟨(R u93 (R Z1517 u77 77) 93),(R Z6062 u70 70),(R u93 (R Z1517 u77 77) 93),(R u93 (R Z1517 u77 77) 93)⟩,⟨Z2329,Z7399,Z2329,Z2329⟩,Z3653⟩⟩,⟨⟨⟨Z176,Z4068,Z176,Z176⟩,⟨Z1101,Z5298,Z1101,Z1101⟩,⟨Z1781,Z6798,Z1781,Z1781⟩,⟨Z2664,(R Z7577 u64 64),Z2664,Z2664⟩⟩,⟨⟨(R u16 Z355 16),(R Z4640 u124 124),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1196,Z5493,Z1196,Z1196⟩,⟨Z1996,(R Z6939 u70 70),Z1996,Z1996⟩,⟨(R (R u56 Z2864 56) u64 64),Z7754,(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4847 u126 126),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1391,(R Z5799 u124 124),Z1391,Z1391⟩,⟨(R u43 Z2217 43),Z7076,(R u43 Z2217 43),(R u43 Z2217 43)⟩,Z3351⟩,⟨⟨Z990,(R Z5019 u126 126),Z990,Z990⟩,⟨Z1580,Z6302,Z1580,Z1580⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7422 u64 64),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3715⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25211 ok25211)
