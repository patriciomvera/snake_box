import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s40794 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9445872513900345131228) (lf 9003074061943710777406) (lf 57349)) (node (lf 10847144912192639614982) (lf 819754092724666420) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8412634141899923931268) (lf 1080962878159061044) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892515) (lf 1153002877862707212) (lf 1892515) (lf 1892515))) (node (node (lf 84122371432583) (lf 3178789) (lf 84122371432583) (lf 84122371432583)) (node (lf 12819226791) (lf 8855301925681393827856) (lf 12819226791) (lf 12819226791)) (node (lf 114912724082885) (lf 1004396184519131144) (lf 114912724082885) (lf 114912724082885)) (node (lf 16846266603) (lf 1153029266679037972) (lf 16846266603) (lf 16846266603))) (node (node (lf 13892968607) (lf 3440975) (lf 13892968607) (lf 13892968607)) (node (lf 34638307680295) (lf 13423181896) (lf 34638307680295) (lf 34638307680295)) (node (lf 1080978823360118984) (lf 1071979318270083114) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 140203773452463) (lf 1153025969352065062) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12282159239) (lf 3441021) (lf 12282159239) (lf 12282159239)) (node (lf 35738356244527) (lf 112163608428616) (lf 35738356244527) (lf 35738356244527)) (node (lf 14564368537) (lf 140753327775852) (lf 14564368537) (lf 14564368537)) (node (lf 139104664461525) (lf 1062977062656868400) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 1204359) (lf 141304358953151) (lf 1153051260938453072) (lf 1204359)) (node (lf 15637717129) (lf 112163273048140) (lf 15637717129) (lf 15637717129)) (node (lf 44535120453701) (lf 954858786567913518) (lf 44535120453701) (lf 44535120453701)) (node (lf 7852564517) (lf 8707709956493916209164) (lf 7852564517) (lf 7852564517))) (node (node (lf 1138699) (lf 3178801) (lf 1138699) (lf 1138699)) (node (lf 63225610018867) (lf 95667712540696) (lf 63225610018867) (lf 63225610018867)) (node (lf 8707854109071898132620) (lf 1004392886252634124) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13429734148749317144652) (lf 1071946878650023972) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 44533509398537) (lf 3375457) (lf 44533509398537) (lf 44533509398537)) (node (lf 105015642742935) (lf 116559910174766) (lf 105015642742935) (lf 105015642742935)) (node (lf 102762089264516544363790356) (lf 17181597744) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129722695761) (lf 1153019372550635562) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10671579283) (lf 10940039198) (lf 10671579283) (lf 10671579283)) (node (lf 69823216672815) (lf 13825212494) (lf 69823216672815) (lf 69823216672815)) (node (lf 2056413) (lf 7674584199774221926408) (lf 2056413) (lf 2056413)) (node (lf 16577880247) (lf 7674701316454277955634) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 2483200005) (lf 141304291885248) (lf 2483200005) (lf 2483200005)) (node (lf 95119232770189) (lf 11543904272) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107132035269) (lf 1080969471201902650) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449927751) (lf 7010501419716539875348) (lf 7449927751) (lf 7449927751))) (node (node (lf 9887797105876965343236) (lf 3408183) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 64325524299827) (lf 819738698957897752) (lf 64325524299827) (lf 64325524299827)) (node (lf 8781650092566125297862) (lf 122605479002132) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 130307497500845) (lf 9002866882067200196644) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7748434236364146507923) (lf 3342697) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33539064487979) (lf 138550545711156) (lf 33539064487979) (lf 33539064487979)) (node (lf 680007) (lf 1098981670956720188) (lf 680007) (lf 680007)) (node (lf 141303419347153) (lf 846774590507466800) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 4362280977) (lf 13423108168) (lf 4362280977) (lf 4362280977)) (node (lf 1144019871287591070) (lf 139654083887216) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 6241820749) (lf 1071931485487235080) (lf 6241820749) (lf 6241820749)) (node (lf 8523833459) (lf 8707718990081450033212) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 4764803079) (lf 3178765) (lf 4764803079) (lf 4764803079)) (node (lf 34637904994347) (lf 7526983229984559317008) (lf 34637904994347) (lf 34637904994347)) (node (lf 13893214411) (lf 8855355999663247949896) (lf 13893214411) (lf 13893214411)) (node (lf 13282160193960349040712) (lf 1098959680723877908) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 918828891648401540) (lf 3473729) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 103915996995749) (lf 10603675678) (lf 103915996995749) (lf 103915996995749)) (node (lf 53331750395921) (lf 1071979317867429924) (lf 53331750395921) (lf 53331750395921)) (node (lf 69826438094895) (lf 846767993437683750) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 7822230218758660702340) (lf 3506545) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 68723839311925) (lf 13825065018) (lf 68723839311925) (lf 68723839311925)) (node (lf 1826967) (lf 1044949469739245648) (lf 1826967) (lf 1826967)) (node (lf 9224480056519836713138) (lf 1044939574134423600) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1315106070263537698) (lf 1597560) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 1663171) (lf 7600923336363444011038) (lf 1663171) (lf 1663171)) (node (lf 843877) (lf 8707718961494147710984) (lf 843877) (lf 843877)) (node (lf 14020088513050138345532) (lf 9003056046445689634876) (lf 14020088513050138345532) (lf 14020088513050138345532))))) (node (node (node (node (lf 90119) (lf 9335178535360133824700) (lf 8781587035567761784900) (lf 90119)) (node (lf 12282290311) (lf 954870335600754742) (lf 12282290311) (lf 12282290311)) (node (lf 5302198343) (lf 1080977171810222158) (lf 5302198343) (lf 5302198343)) (node (lf 1990851) (lf 1153014972490792972) (lf 1990851) (lf 1990851))) (node (node (lf 13490004103) (lf 3309861) (lf 13490004103) (lf 13490004103)) (node (lf 1071961176664260774) (lf 8855337954478412857360) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 130305886871693) (lf 1004407179635572744) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040943819) (lf 1153049057888632852) (lf 16040943819) (lf 16040943819))) (node (node (lf 927837191354318986) (lf 3375445) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 11437512780695877238806) (lf 1409120) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1080978823225868432) (lf 122608163455024) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 9372026984762366017710) (lf 1153051258119880742) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 13745439023113) (lf 3408255) (lf 13745439023113) (lf 13745439023113)) (node (lf 35738356211743) (lf 131954818023496) (lf 35738356211743) (lf 35738356211743)) (node (lf 761931) (lf 140753864745076) (lf 761931) (lf 761931)) (node (lf 1135041812513980596) (lf 1071986461069115440) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 1335435) (lf 140204310388927) (lf 9003074085033454960744) (lf 1335435)) (node (lf 10994520702000933650442) (lf 113262784675918) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 44535120437257) (lf 7527091336166825705524) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241477) (lf 1153029266142167052) (lf 15638241477) (lf 15638241477))) (node (node (lf 5033517067) (lf 3309873) (lf 5033517067) (lf 5033517067)) (node (lf 92487031319405306755432466) (lf 105563317338136) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 61028197556295) (lf 1004406080392364044) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104396091627) (lf 7010564478907416199204) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 14026940557) (lf 3490145) (lf 14026940557) (lf 14026940557)) (node (lf 12282405017) (lf 138550143057966) (lf 12282405017) (lf 12282405017)) (node (lf 134705007206597) (lf 950373882530496562) (lf 134705007206597) (lf 134705007206597)) (node (lf 13577312605488510992464) (lf 8707709972986590625834) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10551960982613777399830) (lf 11678277678) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 106115691372703) (lf 139651802185806) (lf 106115691372703) (lf 106115691372703)) (node (lf 1826971) (lf 6936723444023752441864) (lf 1826971) (lf 1826971)) (node (lf 1144050111280365750) (lf 1153025970157371442) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 10000343173) (lf 3187075) (lf 10000343173) (lf 10000343173)) (node (lf 130303739125901) (lf 9664151568) (lf 130303739125901) (lf 130303739125901)) (node (lf 128106595131529) (lf 900825485033406528) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257863) (lf 1153011674492731412) (lf 15638257863) (lf 15638257863))) (node (node (lf 95117487743115) (lf 3359035) (lf 95117487743115) (lf 95117487743115)) (node (lf 33538661720085) (lf 7379562404179991855128) (lf 33538661720085) (lf 33538661720085)) (node (lf 62127843434573) (lf 1062972117538930708) (lf 62127843434573) (lf 62127843434573)) (node (lf 8855504637150434525356) (lf 8781587017975575740452) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 83418980840614172431630340) (lf 3244397) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 67624059232299) (lf 109963377180726) (lf 67624059232299) (lf 67624059232299)) (node (lf 974871) (lf 1004417078864248894) (lf 974871) (lf 974871)) (node (lf 1153054011731837136) (lf 1044932977064558640) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1297071879068254224) (lf 13825761358) (lf 1297071879068254224) (lf 1297071879068254224)) (node (lf 35738356260913) (lf 810742501530304542) (lf 35738356260913) (lf 35738356260913)) (node (lf 16980353237) (lf 8560090965708674318344) (lf 16980353237) (lf 16980353237)) (node (lf 17114833147) (lf 7674728343549600366652) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 1368199) (lf 3293453) (lf 1368199) (lf 1368199)) (node (lf 61027123601455) (lf 6715398548333900709904) (lf 61027123601455) (lf 61027123601455)) (node (lf 8634004080183119200394) (lf 954873078608461896) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132506789388489) (lf 7674647256766074994708) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10671497351) (lf 3195205) (lf 10671497351) (lf 10671497351)) (node (lf 134702322573461) (lf 113260301500446) (lf 134702322573461) (lf 134702322573461)) (node (lf 62127843385361) (lf 122606686961702) (lf 62127843385361) (lf 62127843385361)) (node (lf 140203907735787) (lf 1098969576328527910) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 2080579607) (lf 3375481) (lf 2080579607) (lf 2080579607)) (node (lf 106115557138605) (lf 983098) (lf 106115557138605) (lf 106115557138605)) (node (lf 9076798002143725928598) (lf 1071979320820219984) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 66528306159669) (lf 140750239547440) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 11611185285) (lf 17047249022) (lf 11611185285) (lf 11611185285)) (node (lf 97926681115941660810297348) (lf 900806793335734302) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942183) (lf 8560226073697495678984) (lf 942183) (lf 942183)) (node (lf 139105067245805) (lf 9003083068043453907004) (lf 139105067245805) (lf 139105067245805))))) (node (node (node (node (lf 548875) (lf 14093884496544902398014) (lf 9003074065242245660740) (lf 548875)) (node (lf 1368229) (lf 954873085252239432) (lf 1368229) (lf 1368229)) (node (lf 13893181639) (lf 819750793585803310) (lf 13893181639) (lf 13893181639)) (node (lf 7315726437) (lf 936825693676109836) (lf 7315726437) (lf 7315726437))) (node (node (lf 10268778629) (lf 3227943) (lf 10268778629) (lf 10268778629)) (node (lf 62126769446929) (lf 927820694518611984) (lf 62126769446929) (lf 62126769446929)) (node (lf 130306155323533) (lf 1004417075240370184) (lf 130306155323533) (lf 130306155323533)) (node (lf 9224444023324234301610) (lf 1153055654958497812) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1140957193) (lf 3359063) (lf 1140957193) (lf 1140957193)) (node (lf 12282388631) (lf 17047060606) (lf 12282388631) (lf 12282388631)) (node (lf 1745107) (lf 122608700391472) (lf 1745107) (lf 1745107)) (node (lf 9372022478413690945710) (lf 801734195516145706) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10268876937) (lf 3539327) (lf 10268876937) (lf 10268876937)) (node (lf 69823350956063) (lf 113263388508236) (lf 69823350956063) (lf 69823350956063)) (node (lf 679963) (lf 7674476113383164837896) (lf 679963) (lf 679963)) (node (lf 1135041811574325428) (lf 140753461166128) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 7158066364012550996100) (lf 9445881518900173848766) (lf 9003083094431732973676) (lf 7158066364012550996100)) (node (lf 96218878664843) (lf 131954482479200) (lf 96218878664843) (lf 96218878664843)) (node (lf 99135164195684672269221896) (lf 8855301945472603127860) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906676901) (lf 1153049057351761932) (lf 15906676901) (lf 15906676901))) (node (node (lf 13624254603) (lf 3227955) (lf 13624254603) (lf 13624254603)) (node (lf 819754100241744018) (lf 116558433779736) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 12322920488879407095878) (lf 1004417075508805644) (lf 12322920488879407095878) (lf 12322920488879407095878)) (node (lf 130307900154029) (lf 7010609514903689986084) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1204243) (lf 3195235) (lf 1204243) (lf 1204243)) (node (lf 1581237) (lf 105565196386356) (lf 1581237) (lf 1581237)) (node (lf 9003002018649834406084) (lf 1004407183125233724) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507192107241) (lf 1153029268155433002) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12819095703) (lf 12215148598) (lf 12819095703) (lf 12819095703)) (node (lf 140200686117023) (lf 138552693194836) (lf 140200686117023) (lf 140200686117023)) (node (lf 2056395) (lf 7674611221371986198536) (lf 2056395) (lf 2056395)) (node (lf 1693419988264583256) (lf 1153049059901898802) (lf 1693419988264583256) (lf 1693419988264583256)))) (node (node (node (lf 11074117765) (lf 3285391) (lf 11074117765) (lf 11074117765)) (node (lf 130304812884109) (lf 113259361976336) (lf 130304812884109) (lf 130304812884109)) (node (lf 7969930299079227113608) (lf 9371846814931498893376) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040911015) (lf 1153014973027663892) (lf 16040911015) (lf 16040911015))) (node (node (lf 112709673787525) (lf 3178813) (lf 112709673787525) (lf 112709673787525)) (node (lf 11363464594523139899412) (lf 864774699392434200) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 44535523123217) (lf 122606552743972) (lf 44535523123217) (lf 44535523123217)) (node (lf 1957999) (lf 9003074047650059616292) (lf 1957999) (lf 1957999))) (node (node (lf 117110136283283) (lf 3244399) (lf 117110136283283) (lf 117110136283283)) (node (lf 94905178124558541550665770) (lf 12214599734) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1777863) (lf 140752455188542) (lf 1777863) (lf 1777863)) (node (lf 7852679219) (lf 882808885621522480) (lf 7852679219) (lf 7852679219))) (node (node (lf 352291) (lf 786467) (lf 352291) (lf 352291)) (node (lf 1441187619047702576) (lf 7084333437505344225310) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 794719) (lf 7231970428395444469768) (lf 794719) (lf 794719)) (node (lf 17114816747) (lf 9002893916859104002108) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 1122313) (lf 3227925) (lf 1122313) (lf 1122313)) (node (lf 61027123585063) (lf 810727105817378832) (lf 61027123585063) (lf 61027123585063)) (node (lf 44535388872717) (lf 8855365009061525962828) (lf 44535388872717) (lf 44535388872717)) (node (lf 1080992019110461640) (lf 7674692292762348781588) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 13892837521) (lf 3162439) (lf 13892837521) (lf 13892837521)) (node (lf 12148056213) (lf 10604183582) (lf 12148056213) (lf 12148056213)) (node (lf 114912858316945) (lf 1004417077253636134) (lf 114912858316945) (lf 114912858316945)) (node (lf 132507192058063) (lf 9002812839971183280166) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10268893331) (lf 3473785) (lf 10268893331) (lf 10268893331)) (node (lf 105565801316524) (lf 112163071557696) (lf 105565801316524) (lf 105565801316524)) (node (lf 8120901717) (lf 1062977070374420584) (lf 8120901717) (lf 8120901717)) (node (lf 66528306045013) (lf 1071964470836232240) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 15369281669) (lf 112161729380387) (lf 15369281669) (lf 15369281669)) (node (lf 112713432342661) (lf 927828391100006430) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892581) (lf 1153035862943596552) (lf 1892581) (lf 1892581)) (node (lf 141304224719069) (lf 1153029269497610302) (lf 141304224719069) (lf 141304224719069))))) (node (node (node (node (lf 1204357) (lf 141304358985975) (lf 8781695128555888640080) (lf 1204357)) (node (lf 1908903) (lf 1144024269602144328) (lf 1908903) (lf 1908903)) (node (lf 13893165191) (lf 864786792409727022) (lf 13893165191) (lf 13893165191)) (node (lf 7852630117) (lf 6936777489418304241676) (lf 7852630117) (lf 7852630117))) (node (node (lf 110511187435657) (lf 3195179) (lf 110511187435657) (lf 110511187435657)) (node (lf 11216124835161333678096) (lf 9298239956233342550032) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 130306960629901) (lf 1098994316682887176) (lf 130306960629901) (lf 130306960629901)) (node (lf 62129722662989) (lf 1153014974101405732) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 5435957261) (lf 3359067) (lf 5435957261) (lf 5435957261)) (node (lf 16577454263) (lf 105564793733166) (lf 16577454263) (lf 16577454263)) (node (lf 1744981) (lf 127558314950704) (lf 1744981) (lf 1744981)) (node (lf 62129856946225) (lf 1098971775351783466) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1269787) (lf 13087473688) (lf 1269787) (lf 1269787)) (node (lf 34638576082975) (lf 13691191372) (lf 34638576082975) (lf 34638576082975)) (node (lf 104576584825608356753915930) (lf 8559955857719852957704) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8121147495) (lf 7674692309255023198258) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 4630585349) (lf 141304358904001) (lf 4630585349) (lf 4630585349)) (node (lf 8633859947400709554314) (lf 1135039060579942512) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128106595147973) (lf 864791190456238134) (lf 128106595147973) (lf 128106595147973)) (node (lf 9003074085041038983332) (lf 1153055654421626892) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 11476885643) (lf 3424565) (lf 11476885643) (lf 11476885643)) (node (lf 1089971177395601554) (lf 138548666662936) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 131405532717255) (lf 1099000914021089292) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104396091565) (lf 8781496945983028166692) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10403094675) (lf 3178857) (lf 10403094675) (lf 10403094675)) (node (lf 105565331554456) (lf 116560312827956) (lf 105565331554456) (lf 105565331554456)) (node (lf 9003002017000365523092) (lf 1044957721713770556) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507192074449) (lf 1153051258388316202) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 6509813785) (lf 12885426211) (lf 6509813785) (lf 6509813785)) (node (lf 140200551768223) (lf 16912449632) (lf 140200551768223) (lf 140200551768223)) (node (lf 1810525) (lf 882780298319101960) (lf 1810525) (lf 1810525)) (node (lf 2056315) (lf 1153055656971763762) (lf 2056315) (lf 2056315)))) (node (node (node (lf 13221798021) (lf 3211529) (lf 13221798021) (lf 13221798021)) (node (lf 1062952877763674252) (lf 9664659472) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8560262142083443753096) (lf 8855365002464456196160) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1908841) (lf 936830091722620948) (lf 1908841) (lf 1908841))) (node (node (lf 918813498284261508) (lf 3350935) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12685058227) (lf 11544018974) (lf 12685058227) (lf 12685058227)) (node (lf 53331750395977) (lf 1004417077119418404) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826572574799) (lf 6567806593440074252326) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 117110136283269) (lf 3408241) (lf 117110136283269) (lf 117110136283269)) (node (lf 1548349) (lf 139650191573046) (lf 1548349) (lf 1548349)) (node (lf 2023635) (lf 1071979320014913604) (lf 2023635) (lf 2023635)) (node (lf 16443662515) (lf 1071960072789655600) (lf 16443662515) (lf 16443662515))) (node (node (lf 1400995) (lf 16107462768) (lf 1400995) (lf 1400995)) (node (lf 140750441922748) (lf 7084369466302363254814) (lf 140750441922748) (lf 140750441922748)) (node (lf 1827023) (lf 8781496930589865377800) (lf 1827023) (lf 1827023)) (node (lf 68727329366077) (lf 8781587031169715273788) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 9740205138888510980100) (lf 3359007) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 131403384971431) (lf 7379562399781945344016) (lf 131403384971431) (lf 131403384971431)) (node (lf 100344237589254090412032012) (lf 1004379691844468744) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449960491) (lf 1153024868632461332) (lf 7449960491) (lf 7449960491))) (node (node (lf 13892968587) (lf 3375437) (lf 13892968587) (lf 13892968587)) (node (lf 134702859460757) (lf 12081004596) (lf 134702859460757) (lf 134702859460757)) (node (lf 132505178579145) (lf 1004407181917274154) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507191861423) (lf 7674692302657953431590) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 10671546515) (lf 3219847) (lf 10671546515) (lf 10671546515)) (node (lf 138551150149804) (lf 131954281152576) (lf 138551150149804) (lf 138551150149804)) (node (lf 6510288921) (lf 140753059340392) (lf 6510288921) (lf 6510288921)) (node (lf 112434676543674628493180980) (lf 1062963868517138480) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1368103) (lf 13087637624) (lf 1368103) (lf 1368103)) (node (lf 117111747289221) (lf 819754099771097140) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876131) (lf 1153052355618258952) (lf 1876131) (lf 1876131)) (node (lf 139104664527069) (lf 8707908142365311565886) (lf 139104664527069) (lf 139104664527069)))))) (node (node (node (node (node (lf 90117) (lf 9445872513900345131196) (lf 1153052359242137662) (lf 90117)) (node (lf 12282355879) (lf 1080962874132160564) (lf 12282355879) (lf 12282355879)) (node (lf 8412670170696942895236) (lf 98967590207540) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990891) (lf 1153011673955860492) (lf 1990891) (lf 1990891))) (node (node (lf 9731907719) (lf 3195173) (lf 9731907719) (lf 9731907719)) (node (lf 131404458746023) (lf 864770301345923088) (lf 131404458746023) (lf 131404458746023)) (node (lf 114912724082829) (lf 122604673695752) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906726091) (lf 8781587009179482718228) (lf 15906726091) (lf 15906726091))) (node (node (lf 783713206245867654) (lf 3457359) (lf 783713206245867654) (lf 783713206245867654)) (node (lf 11437260579116744491030) (lf 13691617356) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 941365585509941392) (lf 1099000916034355242) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 131407143362735) (lf 1153029267886997542) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 6715326495144419672198) (lf 3506557) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35738356244511) (lf 113263120072776) (lf 35738356244511) (lf 35738356244511)) (node (lf 14564270233) (lf 140753327874156) (lf 14564270233) (lf 14564270233)) (node (lf 139104664461493) (lf 1071984262045827120) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 1335431) (lf 141304358887615) (lf 1153052360450097232) (lf 1335431)) (node (lf 1908873) (lf 1080976073842098252) (lf 1908873) (lf 1908873)) (node (lf 40136939708425) (lf 95665565466670) (lf 40136939708425) (lf 40136939708425)) (node (lf 6778560549) (lf 1153024868095590412) (lf 6778560549) (lf 6778560549))) (node (node (lf 1812045835) (lf 3211569) (lf 1812045835) (lf 1812045835)) (node (lf 63225878454323) (lf 98966247473176) (lf 63225878454323) (lf 63225878454323)) (node (lf 8707854107422429315212) (lf 1004393985764278284) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13429788193594314408012) (lf 1098968476816900132) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 5436219409) (lf 3408225) (lf 5436219409) (lf 5436219409)) (node (lf 9076653868811560468630) (lf 11677728814) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 102762974726248130400632852) (lf 17181696048) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129722695729) (lf 7010609518202224869418) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10671579275) (lf 13087522846) (lf 10671579275) (lf 10671579275)) (node (lf 69823216672799) (lf 131955220676686) (lf 69823216672799) (lf 69823216672799)) (node (lf 1810587) (lf 9002749773083725561864) (lf 1810587) (lf 1810587)) (node (lf 17114783975) (lf 8560145031993947045938) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 4630683653) (lf 1157564759124345024) (lf 4630683653) (lf 4630683653)) (node (lf 130303739125925) (lf 95667175669776) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912455598217) (lf 1144019866924613690) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449927719) (lf 7674584206371291693076) (lf 7449927719) (lf 7449927719))) (node (node (lf 1207006482650996746) (lf 3424567) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 29140480991253) (lf 7084369463003828371480) (lf 29140480991253) (lf 29140480991253)) (node (lf 1712209) (lf 1004410478975811604) (lf 1712209) (lf 1712209)) (node (lf 139104127393965) (lf 1153025969217847332) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1220629) (lf 3391851) (lf 1220629) (lf 1220629)) (node (lf 33539064487963) (lf 139650057355316) (lf 33539064487963) (lf 33539064487963)) (node (lf 778311) (lf 140751649865788) (lf 778311) (lf 778311)) (node (lf 141303419314385) (lf 855781789896425520) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 6509764625) (lf 13423370312) (lf 6509764625) (lf 6509764625)) (node (lf 9371810785588483047582) (lf 16912449656) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 8389369941) (lf 140746615554056) (lf 8389369941) (lf 8389369941)) (node (lf 8523833451) (lf 8781505966376422457404) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 2617434119) (lf 3195149) (lf 2617434119) (lf 2617434119)) (node (lf 61026184060971) (lf 711647912404434960) (lf 61026184060971) (lf 61026184060971)) (node (lf 15772262603) (lf 7822347338732888768584) (lf 15772262603) (lf 15772262603)) (node (lf 132506789404873) (lf 140747420860436) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10671497355) (lf 3506497) (lf 10671497355) (lf 10671497355)) (node (lf 103915996995733) (lf 105563719991326) (lf 103915996995733) (lf 103915996995733)) (node (lf 62127843418129) (lf 140751649669156) (lf 62127843418129) (lf 62127843418129)) (node (lf 110621361578709332567834670) (lf 882796790993518630) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 954862087049461892) (lf 3359091) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1423172670715281460) (lf 14227767354) (lf 1423172670715281460) (lf 1423172670715281460)) (node (lf 2023623) (lf 1044949469739343952) (lf 2023623) (lf 2023623)) (node (lf 2007157) (lf 1062953972912341040) (lf 2007157) (lf 2007157))) (node (node (lf 1315106069256880132) (lf 16912769148) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1613893) (lf 864777996316704798) (lf 1613893) (lf 1613893)) (node (lf 876645) (lf 1153025967338799112) (lf 876645) (lf 876645)) (node (lf 14020088509751603462204) (lf 1153049060572987452) (lf 14020088509751603462204) (lf 14020088509751603462204))))) (node (node (node (node (lf 155655) (lf 9445872510601273245884) (lf 1153035866970128452) (lf 155655)) (node (lf 15503646887) (lf 900827140743299136) (lf 15503646887) (lf 15503646887)) (node (lf 6912860231) (lf 810743594331045934) (lf 6912860231) (lf 6912860231)) (node (lf 1990819) (lf 846753699786522636) (lf 1990819) (lf 1990819))) (node (node (lf 84122371432581) (lf 3326245) (lf 84122371432581) (lf 84122371432581)) (node (lf 35737416622097) (lf 7600977371862391160848) (lf 35737416622097) (lf 35737416622097)) (node (lf 130306155323589) (lf 936823494854443016) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040943787) (lf 9003074038853966594068) (lf 16040943787) (lf 16040943787))) (node (node (lf 927837191354318982) (lf 3391829) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11437512784544503480342) (lf 16107536496) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 696403) (lf 122608297689136) (lf 696403) (lf 696403)) (node (lf 8855513644349823500462) (lf 9003083055948826001446) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1677893641) (lf 3441023) (lf 1677893641) (lf 1677893641)) (node (lf 69823350956087) (lf 13422755912) (lf 69823350956087) (lf 69823350956087)) (node (lf 1007709) (lf 630578717843881992) (lf 1007709) (lf 1007709)) (node (lf 1135041812513849524) (lf 1099008059235991600) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 1597579) (lf 9445881521099734106334) (lf 1153051262549065832) (lf 1597579)) (node (lf 10994736881380318601250) (lf 116561319559252) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 57729259970569) (lf 8855256909476329340980) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241445) (lf 8560226075896518934540) (lf 15638241445) (lf 15638241445))) (node (node (lf 1155211) (lf 3326257) (lf 1155211) (lf 1155211)) (node (lf 92487031319406406267060242) (lf 109961363914776) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 100949364644900102929465414) (lf 950363984375562252) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507057873069) (lf 7674647265562168016932) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 14026940553) (lf 3514795) (lf 14026940553) (lf 14026940553)) (node (lf 1581239) (lf 139649654702126) (lf 1581239) (lf 1581239)) (node (lf 121510330671253) (lf 140751649783858) (lf 121510330671253) (lf 121510330671253)) (node (lf 13577312605488510795824) (lf 1153024870108856362) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10671579287) (lf 13087653934) (lf 10671579287) (lf 10671579287)) (node (lf 140200686117047) (lf 14227865684) (lf 140200686117047) (lf 140200686117047)) (node (lf 1728715) (lf 7674593206973476683784) (lf 1728715) (lf 1728715)) (node (lf 66528440393833) (lf 8707746006181656166450) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 11074084997) (lf 3195139) (lf 11074084997) (lf 11074084997)) (node (lf 103915460010125) (lf 105562780467216) (lf 103915460010125) (lf 103915460010125)) (node (lf 128107668971721) (lf 8855337980866691924032) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638257831) (lf 9002758786880050085908) (lf 15638257831) (lf 15638257831))) (node (node (lf 112709673787531) (lf 3391803) (lf 112709673787531) (lf 112709673787531)) (node (lf 64325524299813) (lf 7527136356769936703512) (lf 64325524299813) (lf 64325524299813)) (node (lf 44535523155985) (lf 140751649538068) (lf 44535523155985) (lf 44535523155985)) (node (lf 9298240007368015970476) (lf 1153035864822644772) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10182981059645083369476) (lf 3309933) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 34638576115755) (lf 112162400469046) (lf 34638576115755) (lf 34638576115755)) (node (lf 103367511432038938879508502) (lf 1062972120357503038) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1153054011731804368) (lf 1098976173398310960) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1297089473536049168) (lf 13826023502) (lf 1297089473536049168) (lf 1297089473536049168)) (node (lf 4362592317) (lf 954857689606422558) (lf 4362592317) (lf 4362592317)) (node (lf 16980353229) (lf 9002812823478508863496) (lf 16980353229) (lf 16980353229)) (node (lf 16980599027) (lf 8560172059089269456956) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 1630343) (lf 3326221) (lf 1630343) (lf 1630343)) (node (lf 34637770743847) (lf 783705503892357136) (lf 34637770743847) (lf 34637770743847)) (node (lf 1679437) (lf 8855392028460266979400) (lf 1679437) (lf 1679437)) (node (lf 16175145189) (lf 9002812830075578630164) (lf 16175145189) (lf 16175145189))) (node (node (lf 11745239175) (lf 3227973) (lf 11745239175) (lf 11745239175)) (node (lf 12685058213) (lf 116558836432926) (lf 12685058213) (lf 12685058213)) (node (lf 62128917192721) (lf 1004406082137194534) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507192090831) (lf 140748628820006) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 3691192343) (lf 3408249) (lf 3691192343) (lf 3691192343)) (node (lf 139101174472885) (lf 16912449594) (lf 139101174472885) (lf 139101174472885)) (node (lf 1777753) (lf 1098994321514725456) (lf 1777753) (lf 1777753)) (node (lf 68727597867109) (lf 936856480001851440) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 15369347237) (lf 918841536971112478) (lf 15369347237) (lf 15369347237)) (node (lf 97926681115943859833552900) (lf 8855337962174994251806) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 942187) (lf 8707800026287440527368) (lf 942187) (lf 942187)) (node (lf 139105067245757) (lf 1153052359107919932) (lf 139105067245757) (lf 139105067245757))))) (node (node (node (node (lf 77978150488493595035746308) (lf 14093884496544365527102) (lf 1153051260133146692) (lf 77978150488493595035746308)) (node (lf 11208532105) (lf 109964249792584) (lf 11208532105) (lf 11208532105)) (node (lf 15503794375) (lf 864786790262194222) (lf 15503794375) (lf 15503794375)) (node (lf 7852597349) (lf 1062926485121531916) (lf 7852597349) (lf 7852597349))) (node (node (lf 110511187370117) (lf 3309863) (lf 110511187370117) (lf 110511187370117)) (node (lf 1369129474381430800) (lf 8855364976076177129488) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 130306960629957) (lf 1044957718224109576) (lf 130306960629957) (lf 130306960629957)) (node (lf 1941613) (lf 6272640672762163413028) (lf 1941613) (lf 1941613))) (node (node (lf 26939175837705) (lf 3424599) (lf 26939175837705) (lf 26939175837705)) (node (lf 16577388723) (lf 98967723868206) (lf 16577388723) (lf 16577388723)) (node (lf 1728707) (lf 116012436029488) (lf 1728707) (lf 1728707)) (node (lf 1974385) (lf 846770192460939306) (lf 1974385) (lf 1974385))) (node (node (lf 14563877013) (lf 10939924496) (lf 14563877013) (lf 14563877013)) (node (lf 34638576148527) (lf 116561923440716) (lf 34638576148527) (lf 34638576148527)) (node (lf 1007691) (lf 1152998479547695112) (lf 1007691) (lf 1007691)) (node (lf 2023543) (lf 140753863868464) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1089541) (lf 9408965512754617893054) (lf 1153052362329145452) (lf 1089541)) (node (lf 129204361732267) (lf 13087211616) (lf 129204361732267) (lf 129204361732267)) (node (lf 99135754527527676485877768) (lf 9371810779537410097204) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16443547845) (lf 9003074034455920082956) (lf 16443547845) (lf 16443547845))) (node (node (lf 1269899) (lf 3277107) (lf 1269899) (lf 1269899)) (node (lf 1089971177462849698) (lf 10201333784) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 12322920488879339946054) (lf 1044957718492545036) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 139104396091621) (lf 7674692301558441803812) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 3422724115) (lf 3228003) (lf 3422724115) (lf 3422724115)) (node (lf 12953493657) (lf 109963242962996) (lf 12953493657) (lf 12953493657)) (node (lf 8117540287063797563540) (lf 1004410481660166204) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 141303419363565) (lf 1153035865225297962) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 999903581552459926) (lf 13087719478) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 105015642808479) (lf 139652204838996) (lf 105015642808479) (lf 105015642808479)) (node (lf 1663131) (lf 1153014972222357512) (lf 1663131) (lf 1663131)) (node (lf 13872496543863466164312) (lf 9003074055346641010738) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 13221601413) (lf 3350935) (lf 13221601413) (lf 13221601413)) (node (lf 846771849111306380) (lf 116557896908816) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8560226109437932765320) (lf 918839883542921280) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577781927) (lf 801722100888240148) (lf 16577781927) (lf 16577781927))) (node (node (lf 112711552868493) (lf 3244349) (lf 112711552868493) (lf 112711552868493)) (node (lf 11363716799950764785700) (lf 9298023787849274884120) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 62128917192783) (lf 1004406082002976804) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856929871) (lf 1153051257985663012) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 99516071190661) (lf 3285391) (lf 99516071190661) (lf 99516071190661)) (node (lf 94905178124558541550665754) (lf 131953610063926) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2023641) (lf 1004417079266902084) (lf 2023641) (lf 2023641)) (node (lf 111830139851395719213236274) (lf 936852081955274800) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 417827) (lf 1335392) (lf 417827) (lf 417827)) (node (lf 12953575613) (lf 9371729702649489375262) (lf 12953575613) (lf 12953575613)) (node (lf 778319) (lf 7674692286165279014920) (lf 778319) (lf 778319)) (node (lf 1144052860663513322) (lf 1153029269363392572) (lf 1144052860663513322) (lf 1144052860663513322)))) (node (node (node (lf 40133315338245) (lf 3277077) (lf 40133315338245) (lf 40133315338245)) (node (lf 11142328850567662002218) (lf 9297969740255699828752) (lf 11142328850567662002218) (lf 11142328850567662002218)) (node (lf 59928820162573) (lf 1080976068271931468) (lf 59928820162573) (lf 59928820162573)) (node (lf 1925227) (lf 8560136008302017871892) (lf 1925227) (lf 1925227))) (node (node (lf 13892968593) (lf 3424585) (lf 13892968593) (lf 13892968593)) (node (lf 16443154597) (lf 138549069316126) (lf 16443154597) (lf 16443154597)) (node (lf 132505178595529) (lf 1062972118746890278) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192058031) (lf 1153019372282200102) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10671562903) (lf 3506553) (lf 10671562903) (lf 10671562903)) (node (lf 1135012671898681516) (lf 113262583201856) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 5973385241) (lf 1071984269629177960) (lf 5973385241) (lf 5973385241)) (node (lf 66528305913909) (lf 1098986069003108400) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 99517413499013) (lf 112161730093132) (lf 99517413499013) (lf 99517413499013)) (node (lf 125908377215173) (lf 810743601981456430) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925349) (lf 8707908112678497615880) (lf 1925349) (lf 1925349)) (node (lf 141304224719037) (lf 8560226103384309628990) (lf 141304224719037) (lf 141304224719037))))) (node (node (node (node (lf 1335429) (lf 141304358985967) (lf 9003056057440805912656) (lf 1335429)) (node (lf 15637733513) (lf 927853686511222860) (lf 15637733513) (lf 15637733513)) (node (lf 15503777927) (lf 9371810776238875213870) (lf 15503777927) (lf 15503777927)) (node (lf 7315693637) (lf 1153019370537369612) (lf 7315693637) (lf 7315693637))) (node (node (lf 13490069641) (lf 3244331) (lf 13490069641) (lf 13490069641)) (node (lf 1369155863667154960) (lf 1134986279257047056) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 8707854109071898132676) (lf 1099000913752653832) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68727060930637) (lf 801730896981262372) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 44533509398541) (lf 3391835) (lf 44533509398541) (lf 44533509398541)) (node (lf 105015642841255) (lf 109962840309806) (lf 105015642841255) (lf 105015642841255)) (node (lf 64327672045589) (lf 129757338239024) (lf 64327672045589) (lf 64327672045589)) (node (lf 62129856913489) (lf 140748897255466) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3959676955) (lf 864780748853870616) (lf 3959676955) (lf 3959676955)) (node (lf 69823216705583) (lf 138552156323916) (lf 69823216705583) (lf 69823216705583)) (node (lf 1827037) (lf 1153002877594271752) (lf 1827037) (lf 1827037)) (node (lf 8121147447) (lf 8781496953679609561138) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1409392645) (lf 141304224686273) (lf 1409392645) (lf 1409392645)) (node (lf 1053936882281627786) (lf 138551552344184) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 110514274869385) (lf 9371810780636921724982) (lf 110514274869385) (lf 110514274869385)) (node (lf 1892455) (lf 738671705970737172) (lf 1892455) (lf 1892455))) (node (node (lf 13624500363) (lf 3506485) (lf 13624500363) (lf 13624500363)) (node (lf 1482805) (lf 139648178307096) (lf 1482805) (lf 1482805)) (node (lf 13893198023) (lf 140751649472524) (lf 13893198023) (lf 13893198023)) (node (lf 132507057627309) (lf 9002857874867945439268) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 12013707411) (lf 3211625) (lf 12013707411) (lf 12013707411)) (node (lf 34638710399027) (lf 12080382004) (lf 34638710399027) (lf 34638710399027)) (node (lf 729159) (lf 1062965523153518652) (lf 729159) (lf 729159)) (node (lf 141303419363537) (lf 9003083058147849257002) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 4362330129) (lf 12886237248) (lf 4362330129) (lf 4362330129)) (node (lf 864796144030826654) (lf 17046683744) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6510321749) (lf 936823494652854280) (lf 6510321749) (lf 6510321749)) (node (lf 8523849851) (lf 7231979464182001549372) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 7231862348606289805445) (lf 3227913) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1062952877763625100) (lf 138548129792016) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1663051) (lf 1080969471202164800) (lf 1663051) (lf 1663051)) (node (lf 66528037642343) (lf 1044916484390125588) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7527046280383705464964) (lf 3375425) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12148170917) (lf 95668115193886) (lf 12148170917) (lf 12148170917)) (node (lf 62127843418185) (lf 1044951123033391140) (lf 62127843418185) (lf 62127843418185)) (node (lf 69826572574767) (lf 9002776811174164250662) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 810731505810817156) (lf 3441009) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 35738222026805) (lf 12885426234) (lf 35738222026805) (lf 35738222026805)) (node (lf 1728663) (lf 1099000917779185732) (lf 1728663) (lf 1728663)) (node (lf 16846348531) (lf 1098981670956531760) (lf 16846348531) (lf 16846348531))) (node (node (lf 1466531) (lf 16107724912) (lf 1466531) (lf 1466531)) (node (lf 565315) (lf 9371765731446508404766) (lf 565315) (lf 565315)) (node (lf 2089183) (lf 9002857859474782650376) (lf 2089183) (lf 2089183)) (node (lf 14020088513050675347548) (lf 1153035866433257532) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 9740205143286557491204) (lf 3473695) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12819226795) (lf 7527136352371890192400) (lf 12819226795) (lf 12819226795)) (node (lf 100344827885064449117683724) (lf 1004384089891045384) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7181262891) (lf 8560145015501272629268) (lf 7181262891) (lf 7181262891))) (node (node (lf 11745353863) (lf 3391821) (lf 11745353863) (lf 11745353863)) (node (lf 134702322458773) (lf 12215222326) (lf 134702322458773) (lf 134702322458773)) (node (lf 114912724066449) (lf 1004410480452206634) (lf 114912724066449) (lf 114912724066449)) (node (lf 140203773485263) (lf 8560136018197622521894) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 12282159251) (lf 3375485) (lf 12282159251) (lf 12282159251)) (node (lf 1135012671898681516) (lf 12885884992) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 8120901705) (lf 1071986468652433516) (lf 8120901705) (lf 8120901705)) (node (lf 139104664576213) (lf 1071971067906097200) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10846928735012479320070) (lf 918841538044854318) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 125908377182341) (lf 98967589699636) (lf 125908377182341) (lf 125908377182341)) (node (lf 1925351) (lf 1153055654153191432) (lf 1925351) (lf 1925351)) (node (lf 139104664527037) (lf 8781695118660283990078) (lf 139104664527037) (lf 139104664527037)))))) (node (node (node (node (node (lf 155653) (lf 9445872513900345000124) (lf 1153055657777070142) (lf 155653)) (node (lf 11745419399) (lf 1080971125033140276) (lf 11745419399) (lf 11745419399)) (node (lf 8412670172895966150788) (lf 918839888643194944) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925315) (lf 747674507178983436) (lf 1925315) (lf 1925315))) (node (node (lf 10268778631) (lf 3227941) (lf 10268778631) (lf 10268778631)) (node (lf 16040452263) (lf 9298023783451228373008) (lf 16040452263) (lf 16040452263)) (node (lf 130305886871749) (lf 1004400582565707784) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726059) (lf 1153035863748902932) (lf 15906726059) (lf 15906726059))) (node (node (lf 927828394321723526) (lf 3490127) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 11437512784544503578662) (lf 13825835086) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1080978823360118928) (lf 140752455024682) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 140203773255855) (lf 1153035864956862502) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1253401) (lf 3359103) (lf 1253401) (lf 1253401)) (node (lf 69823350956091) (lf 116561655005256) (lf 69823350956091) (lf 69823350956091)) (node (lf 119311240331416) (lf 140753462091886) (lf 119311240331416) (lf 119311240331416)) (node (lf 139104664330421) (lf 1099005860212703280) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 1597575) (lf 140204578889967) (lf 1153055658985029712) (lf 1597575)) (node (lf 127554490237064) (lf 112163273244748) (lf 127554490237064) (lf 127554490237064)) (node (lf 57729796874311) (lf 1135002771931267118) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906709733) (lf 1153025967607234572) (lf 15906709733) (lf 15906709733))) (node (node (lf 2885787659) (lf 3244337) (lf 2885787659) (lf 2885787659)) (node (lf 32439284424723) (lf 100065759117336) (lf 32439284424723) (lf 32439284424723)) (node (lf 8707854109071898083468) (lf 1004396184787566604) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13429788191944845590604) (lf 140748494602276) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 10035389090457605734408) (lf 3440993) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 12953510069) (lf 131953073193006) (lf 12953510069) (lf 12953510069)) (node (lf 134704738771141) (lf 855781791305809970) (lf 134704738771141) (lf 134704738771141)) (node (lf 62129722499121) (lf 7674692304856976687146) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 86871821664394) (lf 1409187) (lf 86871821664394) (lf 86871821664394)) (node (lf 69823216607263) (lf 13825409102) (lf 69823216607263) (lf 69823216607263)) (node (lf 1827019) (lf 1153011673687425032) (lf 1827019) (lf 1827019)) (node (lf 17114783927) (lf 8781505960878864318514) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 4630814725) (lf 141304291786944) (lf 4630814725) (lf 4630814725)) (node (lf 103915460059277) (lf 98965710602256) (lf 103915460059277) (lf 103915460059277)) (node (lf 128107668906181) (lf 7600959383852160712768) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040927463) (lf 8560027921910960783380) (lf 16040927463) (lf 16040927463))) (node (node (lf 1207006482449645572) (lf 3506487) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 64324987412517) (lf 9371765728147973521432) (lf 64324987412517) (lf 64324987412517)) (node (lf 44535523156041) (lf 1044951121959649300) (lf 44535523156041) (lf 44535523156041)) (node (lf 9298240007368016167116) (lf 8560172045895129923620) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 46730922074117) (lf 3178861) (lf 46730922074117) (lf 46730922074117)) (node (lf 67624059232307) (lf 12214288438) (lf 67624059232307) (lf 67624059232307)) (node (lf 974919) (lf 140752455172156) (lf 974919) (lf 974919)) (node (lf 1153054011731837160) (lf 882803388063301680) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 6510092313) (lf 13691543628) (lf 6510092313) (lf 6510092313)) (node (lf 1144019320927797406) (lf 17046683768) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 8389369933) (lf 6936777487219280986120) (lf 8389369933) (lf 8389369933)) (node (lf 8523833403) (lf 9002866895261339729980) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 1122439) (lf 3244301) (lf 1122439) (lf 1122439)) (node (lf 34637904994343) (lf 8855148803294062952464) (lf 34637904994343) (lf 34637904994343)) (node (lf 13758980235) (lf 927851480844189768) (lf 13758980235) (lf 13758980235)) (node (lf 16175145191) (lf 6936777493816350752788) (lf 16175145191) (lf 16175145191))) (node (node (lf 11745239179) (lf 3522881) (lf 11745239179) (lf 11745239179)) (node (lf 134702859460787) (lf 109961766567966) (lf 134702859460787) (lf 134702859460787)) (node (lf 62128917192777) (lf 140752454975524) (lf 62128917192777) (lf 62128917192777)) (node (lf 110620845065368920025317422) (lf 936839987327270950) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 954862087250813060) (lf 3277173) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1423205656064114740) (lf 786490) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 1630359) (lf 1044957723055947856) (lf 1630359) (lf 1630359)) (node (lf 68727597867123) (lf 1071961172301299760) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10773348927598900822020) (lf 16913031292) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 46734412161093) (lf 8855301933377975222302) (lf 46734412161093) (lf 46734412161093)) (node (lf 942181) (lf 7674728314962298044424) (lf 942181) (lf 942181)) (node (lf 141304224768245) (lf 8781713131959281877052) (lf 141304224768245) (lf 141304224768245))))) (node (node (node (node (lf 548871) (lf 2089087) (lf 9003056050843736145988) (lf 548871)) (node (lf 127005875364007) (lf 918844288233209928) (lf 127005875364007) (lf 127005875364007)) (node (lf 5302181895) (lf 7822230230848925761582) (lf 5302181895) (lf 5302181895)) (node (lf 8929278100447367282850) (lf 855760899175481356) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9731907717) (lf 3162407) (lf 9731907717) (lf 9731907717)) (node (lf 62126769446959) (lf 918813495263854608) (lf 62126769446959) (lf 62126769446959)) (node (lf 114912724033677) (lf 950373879711924232) (lf 114912724033677) (lf 114912724033677)) (node (lf 16846250155) (lf 1153051256911921172) (lf 16846250155) (lf 16846250155))) (node (node (lf 927837191354269830) (lf 3424597) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 12819292339) (lf 1409144) (lf 12819292339) (lf 12819292339)) (node (lf 942163) (lf 116011630624816) (lf 942163) (lf 942163)) (node (lf 9372026984762365821102) (lf 1153052357631524902) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10330573011789929414664) (lf 3473791) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 35738356146207) (lf 138551887888456) (lf 35738356146207) (lf 35738356146207)) (node (lf 761883) (lf 6936606350433440595976) (lf 761883) (lf 761883)) (node (lf 1103514964915290292) (lf 140753326932016) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 1335443) (lf 9445881521099733975230) (lf 1153052362060709992) (lf 1335443)) (node (lf 10994736874783047434250) (lf 1080980471888609364) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 57729796874249) (lf 9371765743541136310324) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443613413) (lf 8781587004781436207116) (lf 16443613413) (lf 16443613413))) (node (node (lf 10403029131) (lf 3162419) (lf 10403029131) (lf 10403029131)) (node (lf 100617462112403) (lf 112160387203096) (lf 100617462112403) (lf 100617462112403)) (node (lf 12322848423588720623686) (lf 1004407179904008204) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 139104127639757) (lf 9002812838871671652388) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 114908697043081) (lf 3539297) (lf 114908697043081) (lf 114908697043081)) (node (lf 12953510041) (lf 100067638165556) (lf 12953510041) (lf 12953510041)) (node (lf 134705007206549) (lf 140752455090226) (lf 134705007206549) (lf 134705007206549)) (node (lf 13577312605488242360368) (lf 8560145027595900534826) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 105014032031895) (lf 12080930868) (lf 105014032031895) (lf 105014032031895)) (node (lf 106115691307167) (lf 131955623329876) (lf 106115691307167) (lf 106115691307167)) (node (lf 2056403) (lf 1153012773199069192) (lf 2056403) (lf 2056403)) (node (lf 13872496543863466164312) (lf 1153029268692303922) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 13221568645) (lf 3219847) (lf 13221568645) (lf 13221568645)) (node (lf 130304812884133) (lf 109960827043856) (lf 130304812884133) (lf 130304812884133)) (node (lf 128107132035209) (lf 900825486644019264) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577847527) (lf 1153012774004375572) (lf 16577847527) (lf 16577847527))) (node (node (lf 112711552835723) (lf 3440955) (lf 112711552835723) (lf 112711552835723)) (node (lf 64325524299797) (lf 7600923333064909127704) (lf 64325524299797) (lf 64325524299797)) (node (lf 53331750412361) (lf 1004393987374891044) (lf 53331750412361) (lf 53331750412361)) (node (lf 9298226494919463764140) (lf 9003056033251550101540) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 99516071190675) (lf 3342701) (lf 99516071190675) (lf 99516071190675)) (node (lf 67624193450027) (lf 113261912113206) (lf 67624193450027) (lf 67624193450027)) (node (lf 1777875) (lf 1071979319612260414) (lf 1777875) (lf 1777875)) (node (lf 1153054011597586640) (lf 140749434142768) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 303139) (lf 14228414548) (lf 303139) (lf 303139)) (node (lf 4362592305) (lf 6715398556030482104350) (lf 4362592305) (lf 4362592305)) (node (lf 138553297895628) (lf 1153019370268934152) (lf 138553297895628) (lf 138553297895628)) (node (lf 16980599019) (lf 8707746011679214305340) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 11208417415) (lf 3457297) (lf 11208417415) (lf 11208417415)) (node (lf 61026049810471) (lf 7379481334988652527632) (lf 61026049810471) (lf 61026049810471)) (node (lf 42336231399437) (lf 1080973869248675912) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638241481) (lf 1153019371074240532) (lf 15638241481) (lf 15638241481))) (node (node (lf 13892722823) (lf 3293509) (lf 13892722823) (lf 13892722823)) (node (lf 12685058197) (lf 10603986974) (lf 12685058197) (lf 12685058197)) (node (lf 114912858317001) (lf 1004407181648838694) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507192090799) (lf 7010564480006927826982) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 3691175955) (lf 3424633) (lf 3691175955) (lf 3691175955)) (node (lf 139101174472877) (lf 17046683706) (lf 139101174472877) (lf 139101174472877)) (node (lf 6510288981) (lf 140751650029648) (lf 6510288981) (lf 6510288981)) (node (lf 68727597867093) (lf 1044942872669356080) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12148056197) (lf 107214062059566) (lf 12148056197) (lf 12148056197)) (node (lf 117111747322053) (lf 918821191845249054) (lf 117111747322053) (lf 117111747322053)) (node (lf 876611) (lf 8781587002582412951560) (lf 876611) (lf 876611)) (node (lf 139105067180221) (lf 1153055657642852412) (lf 139105067180221) (lf 139105067180221))))) (node (node (node (node (lf 1106053) (lf 14093884494345342271550) (lf 1153055658179723332) (lf 1106053)) (node (lf 15637733541) (lf 1080973874818842696) (lf 15637733541) (lf 15637733541)) (node (lf 13490512007) (lf 1080959575597203502) (lf 13490512007) (lf 13490512007)) (node (lf 7047258181) (lf 1071933684510490636) (lf 7047258181) (lf 7047258181))) (node (node (lf 13490004101) (lf 3326247) (lf 13490004101) (lf 13490004101)) (node (lf 1369155863667154990) (lf 954842293893496848) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 121509793800333) (lf 1062972116733624328) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129722712141) (lf 6936723459416915230756) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 44531361882121) (lf 3473751) (lf 44531361882121) (lf 44531361882121)) (node (lf 12819292327) (lf 100067235512366) (lf 12819292327) (lf 12819292327)) (node (lf 1990867) (lf 122609505796144) (lf 1990867) (lf 1990867)) (node (lf 62129856946281) (lf 882798990016774186) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14563877001) (lf 13087408144) (lf 14563877001) (lf 14563877001)) (node (lf 34638576148511) (lf 13690994764) (lf 34638576148511) (lf 34638576148511)) (node (lf 614427) (lf 6567707497755597504520) (lf 614427) (lf 614427)) (node (lf 8121147507) (lf 7010609522600271380530) (lf 8121147507) (lf 8121147507)))) (node (node (node (lf 872488965) (lf 141304359002353) (lf 1153055660864077932) (lf 872488965)) (node (lf 783720904639398026) (lf 138551552344160) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 99135754527527676485861384) (lf 864791188308705334) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16443547813) (lf 1153051256375050252) (lf 16443547813) (lf 16443547813))) (node (node (lf 1400971) (lf 3375413) (lf 1400971) (lf 1400971)) (node (lf 8929043885775664726162) (lf 131951596797976) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14027448519) (lf 1071979316256817164) (lf 14027448519) (lf 14027448519)) (node (lf 132507057823917) (lf 8560136017098110894116) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 82814444134824463330082835) (lf 3260771) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1482905) (lf 112162266251316) (lf 1482905) (lf 1482905)) (node (lf 9003002018649834406036) (lf 1004417078730031164) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507192107217) (lf 1153049059365027882) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 2080579601) (lf 1335354) (lf 2080579601) (lf 2080579601)) (node (lf 140200551833775) (lf 16107044960) (lf 140200551833775) (lf 140200551833775)) (node (lf 2056347) (lf 846751500763267080) (lf 2056347) (lf 2056347)) (node (lf 1693419988264484952) (lf 1153051258925187122) (lf 1693419988264484952) (lf 1693419988264484952)))) (node (node (node (lf 11074183301) (lf 3514795) (lf 11074183301) (lf 11074183301)) (node (lf 1062952877763674276) (lf 9664462864) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8560262138234951729288) (lf 8855355995265201438784) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15503777959) (lf 855765297221992468) (lf 15503777959) (lf 15503777959))) (node (node (lf 112711552835717) (lf 3277117) (lf 112711552835717) (lf 112711552835717)) (node (lf 11363716799950764785684) (lf 9371810764144247308312) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 53331750412305) (lf 1004407181514620964) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129856929839) (lf 1153052357497307172) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 117108257235077) (lf 3342703) (lf 117108257235077) (lf 117108257235077)) (node (lf 94905178124558541550600218) (lf 12214796342) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1777815) (lf 1044957722250641476) (lf 1777815) (lf 1777815)) (node (lf 16577896691) (lf 1044938474622779440) (lf 16577896691) (lf 16577896691))) (node (node (lf 1351843) (lf 786499) (lf 1351843) (lf 1351843)) (node (lf 17248559295) (lf 9371756724247253647390) (lf 17248559295) (lf 17248559295)) (node (lf 1040479) (lf 8560136001704948105224) (lf 1040479) (lf 1040479)) (node (lf 2072701) (lf 8560226102284798001212) (lf 2072701) (lf 2072701)))) (node (node (node (lf 40133852274697) (lf 3424537) (lf 40133852274697) (lf 40133852274697)) (node (lf 105015105904807) (lf 819734300911386640) (lf 105015105904807) (lf 105015105904807)) (node (lf 59928551661581) (lf 8855392031758801862734) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449976939) (lf 8707709960891962720276) (lf 7449976939) (lf 7449976939))) (node (node (lf 11745353867) (lf 3457353) (lf 11745353867) (lf 11745353867)) (node (lf 16443154581) (lf 139648580960286) (lf 16443154581) (lf 16443154581)) (node (lf 114912858284177) (lf 1071979318001647654) (lf 114912858284177) (lf 114912858284177)) (node (lf 140203907735759) (lf 7010609516003201613862) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10268893319) (lf 3539321) (lf 10268893319) (lf 10268893319)) (node (lf 138551351550132) (lf 116561118134336) (lf 138551351550132) (lf 138551351550132)) (node (lf 6510288969) (lf 1099005866588143720) (lf 6510288969) (lf 6510288969)) (node (lf 68727329169461) (lf 140750642249776) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 125906229502117) (lf 112161729380419) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111478853765) (lf 95669054816302) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990885) (lf 8781695088973470040072) (lf 1990885) (lf 1990885)) (node (lf 141304224653501) (lf 9002947961154144174142) (lf 141304224653501) (lf 141304224653501))))) (node (node (node (node (lf 1597573) (lf 141304358985919) (lf 1153049061915164752) (lf 1597573)) (node (lf 1351817) (lf 954875282128011340) (lf 1351817) (lf 1351817)) (node (lf 8486430125394151096454) (lf 900815591039369262) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315693605) (lf 7674692288364302270476) (lf 7315693605) (lf 7315693605))) (node (node (lf 13490135177) (lf 3326251) (lf 13490135177) (lf 13490135177)) (node (lf 1466419) (lf 86871619387416) (lf 1466419) (lf 1466419)) (node (lf 8117504253868195217548) (lf 140751649439752) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 110016824881924623630630988) (lf 846766893926055972) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 3288473609) (lf 3473755) (lf 3288473609) (lf 3288473609)) (node (lf 105015642841239) (lf 112161863598126) (lf 105015642841239) (lf 105015642841239)) (node (lf 64327135043605) (lf 130856849883184) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856913457) (lf 7010564482205951082538) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3959644179) (lf 878307490654584856) (lf 3959644179) (lf 3959644179)) (node (lf 69823216705567) (lf 139651667968076) (lf 69823216705567) (lf 69823216705567)) (node (lf 1810643) (lf 6567779555349635563528) (lf 1810643) (lf 1810643)) (node (lf 8523800631) (lf 9002857882564526833714) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 2483134469) (lf 141304291885296) (lf 2483134469) (lf 2483134469)) (node (lf 1053937981793255562) (lf 83572547584016) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 128107132035271) (lf 918839882200645690) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449944167) (lf 6567779561946705330196) (lf 7449944167) (lf 7449944167))) (node (node (lf 1155085) (lf 3522869) (lf 1155085) (lf 1155085)) (node (lf 33538661834789) (lf 6715398552731947221016) (lf 33538661834789) (lf 33538661834789)) (node (lf 16040714443) (lf 140752454778892) (lf 16040714443) (lf 16040714443)) (node (lf 139104127590605) (lf 1153024869706203172) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 12013723795) (lf 3228009) (lf 12013723795) (lf 12013723795)) (node (lf 34638710399019) (lf 131953475846196) (lf 34638710399019) (lf 34638710399019)) (node (lf 974937) (lf 1062972120223285308) (lf 974937) (lf 974937)) (node (lf 141303419347177) (lf 1153052357899960362) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 6509813777) (lf 12885450816) (lf 6509813777) (lf 6509813777)) (node (lf 1144019871287656622) (lf 16107110512) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 6510321741) (lf 1044909887320358920) (lf 6510321741) (lf 6510321741)) (node (lf 8389615723) (lf 7674701321951836094524) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 1105927) (lf 3293449) (lf 1105927) (lf 1105927)) (node (lf 1433647) (lf 139647641436176) (lf 1433647) (lf 1433647)) (node (lf 5302231115) (lf 7600977402648716738632) (lf 5302231115) (lf 5302231115)) (node (lf 66528037642313) (lf 1062930883168043028) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 918828891648401546) (lf 3408193) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12148170901) (lf 98966650126366) (lf 12148170901) (lf 12148170901)) (node (lf 44535388905489) (lf 1044957720103157796) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129856700463) (lf 1153014974235623462) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 954846693886673028) (lf 3457393) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 68723839311931) (lf 13422362682) (lf 68723839311931) (lf 68723839311931)) (node (lf 1827015) (lf 140750642372676) (lf 1827015) (lf 1827015)) (node (lf 16577880243) (lf 140750105313328) (lf 16577880243) (lf 16577880243))) (node (node (lf 1351717) (lf 1335416) (lf 1351717) (lf 1351717)) (node (lf 1614019) (lf 864777994169171998) (lf 1614019) (lf 1614019)) (node (lf 1826975) (lf 1153024867827154952) (lf 1826975) (lf 1826975)) (node (lf 14020088513050675347516) (lf 8707908141265799938108) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 9740205143287027277830) (lf 3490079) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 131404458746027) (lf 7600923328666862616592) (lf 131404458746027) (lf 131404458746027)) (node (lf 100344827939109294114947084) (lf 1004392885984198664) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 109412288176133265261412394) (lf 9002866873271107174420) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 13892837511) (lf 3457357) (lf 13892837511) (lf 13892837511)) (node (lf 9002857884217955877012) (lf 1409082) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 132505178579089) (lf 1004417077522071594) (lf 132505178579089) (lf 132505178579089)) (node (lf 140203773485231) (lf 8707709970787567370278) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10671546503) (lf 3391869) (lf 10671546503) (lf 10671546503)) (node (lf 1564735) (lf 138551351017536) (lf 1564735) (lf 1564735)) (node (lf 8120901657) (lf 1099008065611399276) (lf 8120901657) (lf 8120901657)) (node (lf 139104664576181) (lf 1098992666072973360) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10847144912193109418018) (lf 954870335063883822) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 8412670172896167502018) (lf 864790096044884020) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990887) (lf 666609713886167052) (lf 1990887) (lf 1990887)) (node (lf 139104664395965) (lf 9003056047545201262654) (lf 139104664395965) (lf 139104664395965)))))) (node (node (node (node (node (lf 548869) (lf 9445872513899808129212) (lf 8560226106682844512324) (lf 548869)) (node (lf 15503581351) (lf 918841538581725238) (lf 15503581351) (lf 15503581351)) (node (lf 1630279) (lf 1080976072298594380) (lf 1630279) (lf 1630279)) (node (lf 1925283) (lf 1153012773467504652) (lf 1925283) (lf 1925283))) (node (node (lf 110511187370119) (lf 3260709) (lf 110511187370119) (lf 110511187370119)) (node (lf 16040583343) (lf 7527172381168909221904) (lf 16040583343) (lf 16040583343)) (node (lf 112713566560397) (lf 1004406080123928584) (lf 112713566560397) (lf 112713566560397)) (node (lf 16846282987) (lf 9003056024455457079316) (lf 16846282987) (lf 16846282987))) (node (node (lf 927837190414745734) (lf 3539279) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 11437512784544503578646) (lf 14228488276) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1080978823360086160) (lf 122607492284464) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 9372026984762366017742) (lf 1153049059096592422) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1677910037) (lf 3383707) (lf 1677910037) (lf 1677910037)) (node (lf 35738356211759) (lf 13422559304) (lf 35738356211759) (lf 35738356211759)) (node (lf 761939) (lf 140753864646772) (lf 761939) (lf 761939)) (node (lf 1135041812513980628) (lf 140753058463792) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 1204363) (lf 140204578824383) (lf 8781713156148537688168) (lf 1204363)) (node (lf 1400875) (lf 1144026468625399884) (lf 1400875) (lf 1400875)) (node (lf 57729796874309) (lf 819754092120686644) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443580645) (lf 7674728317161321299980) (lf 16443580645) (lf 16443580645))) (node (node (lf 2885902347) (lf 3260721) (lf 2885902347) (lf 2885902347)) (node (lf 92484965266054652776169490) (lf 10201022488) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1695823) (lf 122604942131212) (lf 1695823) (lf 1695823)) (node (lf 13429788193594314358860) (lf 6936777502612443775012) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 9731940489) (lf 3473761) (lf 9731940489) (lf 9731940489)) (node (lf 1499317) (lf 11677925422) (lf 1499317) (lf 1499317)) (node (lf 134704738771093) (lf 1004410480989077554) (lf 134704738771093) (lf 134704738771093)) (node (lf 62129454063665) (lf 8560136020396645777450) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1302559) (lf 1597612) (lf 1302559) (lf 1302559)) (node (lf 106115691372719) (lf 138552290541646) (lf 106115691372719) (lf 106115691372719)) (node (lf 2056415) (lf 747672308155727880) (lf 2056415) (lf 2056415)) (node (lf 16577781943) (lf 9002866889763781591090) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 9463472261) (lf 141304157569216) (lf 9463472261) (lf 9463472261)) (node (lf 130304812884139) (lf 100065222246416) (lf 130304812884139) (lf 130304812884139)) (node (lf 119310502109321) (lf 7822320312737077985344) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577798375) (lf 9002749779680795328532) (lf 16577798375) (lf 16577798375))) (node (node (lf 1207006482650996740) (lf 3522871) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 64324987412501) (lf 864774695634288664) (lf 64324987412501) (lf 64324987412501)) (node (lf 53331750412365) (lf 1044957719029415956) (lf 53331750412365) (lf 53331750412365)) (node (lf 9298240007368016167084) (lf 8560226089090658467876) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 46732801155093) (lf 3195245) (lf 46732801155093) (lf 46732801155093)) (node (lf 33539064422427) (lf 105565330604086) (lf 33539064422427) (lf 33539064422427)) (node (lf 581655) (lf 1004410481794383934) (lf 581655) (lf 581655)) (node (lf 1085498367919587536) (lf 936846584397054000) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 6510092305) (lf 13691805772) (lf 6510092305) (lf 6510092305)) (node (lf 1581121) (lf 139654889193596) (lf 1581121) (lf 1581121)) (node (lf 14832804045) (lf 7674647250169005228040) (lf 14832804045) (lf 14832804045)) (node (lf 8255266875) (lf 1153025970828460092) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 1237127) (lf 3260685) (lf 1237127) (lf 1237127)) (node (lf 61026184060967) (lf 6641611572038928285712) (lf 61026184060967) (lf 61026184060967)) (node (lf 15772278987) (lf 8855365006862502707272) (lf 15772278987) (lf 15772278987)) (node (lf 15638257865) (lf 7010564470111323176980) (lf 15638257865) (lf 15638257865))) (node (node (lf 13892722827) (lf 3547567) (lf 13892722827) (lf 13892722827)) (node (lf 134702322573477) (lf 112160789856286) (lf 134702322573477) (lf 134702322573477)) (node (lf 53331750363153) (lf 1004396186532397094) (lf 53331750363153) (lf 53331750363153)) (node (lf 110621361578709332567638062) (lf 1044926379994775590) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1237015) (lf 3252619) (lf 1237015) (lf 1237015)) (node (lf 1423205656265465908) (lf 16107044922) (lf 1423205656265465908) (lf 1423205656265465908)) (node (lf 2023575) (lf 1062972121565462608) (lf 2023575) (lf 2023575)) (node (lf 66528306159701) (lf 1098982770468175920) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 12148121765) (lf 17046986878) (lf 12148121765) (lf 12148121765)) (node (lf 97926681079912863791333380) (lf 9371810767442782191646) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 876647) (lf 1153029265873731592) (lf 876647) (lf 876647)) (node (lf 141304224768189) (lf 1153051259596275772) (lf 141304224768189) (lf 141304224768189))))) (node (node (node (node (lf 155659) (lf 14093884496544902529118) (lf 1153049061109858372) (lf 155659)) (node (lf 8486322024707295297670) (lf 927851487487967304) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98531217785703672605851654) (lf 8855247898978539700270) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876069) (lf 882782497342357516) (lf 1876069) (lf 1876069))) (node (node (lf 110510650499205) (lf 3211559) (lf 110510650499205) (lf 110510650499205)) (node (lf 62125695688721) (lf 8855355968876922372112) (lf 62125695688721) (lf 62125695688721)) (node (lf 121510062301325) (lf 936823495659749384) (lf 121510062301325) (lf 121510062301325)) (node (lf 15772246187) (lf 1153052356423565332) (lf 15772246187) (lf 15772246187))) (node (node (lf 1187857) (lf 3473749) (lf 1187857) (lf 1187857)) (node (lf 12282388647) (lf 16912842876) (lf 12282388647) (lf 12282388647)) (node (lf 679955) (lf 107758515421232) (lf 679955) (lf 679955)) (node (lf 9372026984762097385646) (lf 1153055656166457382) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10268893333) (lf 3506559) (lf 10268893333) (lf 10268893333)) (node (lf 69823350956079) (lf 139651399532616) (lf 69823350956079) (lf 69823350956079)) (node (lf 680011) (lf 7010393326728413020168) (lf 680011) (lf 680011)) (node (lf 9298262528114529304756) (lf 1099009158747635760) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 1597587) (lf 9445881521099197104318) (lf 1153055660595642472) (lf 1597587)) (node (lf 10994736881380117200906) (lf 1144030866671910996) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 99135754527527676485877828) (lf 1080962874132086836) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906676933) (lf 1153035863212032012) (lf 15906676933) (lf 15906676933))) (node (node (lf 11476770955) (lf 3195187) (lf 11476770955) (lf 11476770955)) (node (lf 133602945163411) (lf 113259898847256) (lf 133602945163411) (lf 133602945163411)) (node (lf 12322920488879407095882) (lf 1004410478438940684) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 139104127639725) (lf 1153019372147982372) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 114358941221000) (lf 3162467) (lf 114358941221000) (lf 114358941221000)) (node (lf 1499289) (lf 12080070708) (lf 1499289) (lf 1499289)) (node (lf 134704470204565) (lf 950363987596787772) (lf 134704470204565) (lf 134704470204565)) (node (lf 13577312604388730732592) (lf 1153025969620500522) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 12819095707) (lf 13087703092) (lf 12819095707) (lf 12819095707)) (node (lf 140200686117039) (lf 14228062292) (lf 140200686117039) (lf 140200686117039)) (node (lf 1728667) (lf 6936741458422261956616) (lf 1728667) (lf 1728667)) (node (lf 1693419988264583272) (lf 1153035865762168882) (lf 1693419988264583272) (lf 1693419988264583272)))) (node (node (node (lf 10000375941) (lf 3252619) (lf 10000375941) (lf 10000375941)) (node (lf 130303739076749) (lf 112159850332176) (lf 130303739076749) (lf 130303739076749)) (node (lf 8560262142083443769540) (lf 9298059838636526469184) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040911047) (lf 9002776801278559600660) (lf 16040911047) (lf 16040911047))) (node (node (lf 95117487743109) (lf 3522875) (lf 95117487743109) (lf 95117487743109)) (node (lf 64324987297813) (lf 7822284261949826400280) (lf 64324987297813) (lf 64324987297813)) (node (lf 62127843434569) (lf 1004396186398179364) (lf 62127843434569) (lf 62127843434569)) (node (lf 9298240007367613317292) (lf 1153049058962374692) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 117108257235091) (lf 3162479) (lf 117108257235091) (lf 117108257235091)) (node (lf 94902964506261946789871642) (lf 116560447045686) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1827033) (lf 140751649882174) (lf 1827033) (lf 1827033)) (node (lf 1990771) (lf 855787287454646320) (lf 1990771) (lf 1990771))) (node (node (lf 319523) (lf 14228676692) (lf 319523) (lf 319523)) (node (lf 4362575921) (lf 783713200473751582) (lf 4362575921) (lf 4362575921)) (node (lf 1826911) (lf 7010609499510527197192) (lf 1826911) (lf 1826911)) (node (lf 17114816755) (lf 8781532987974186729532) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 13356032135) (lf 3424531) (lf 13356032135) (lf 13356032135)) (node (lf 61027123585067) (lf 6715425569931664982032) (lf 61027123585067) (lf 61027123585067)) (node (lf 59928820162629) (lf 927853679867445324) (lf 59928820162629) (lf 59928820162629)) (node (lf 16175145161) (lf 7010609506107596963860) (lf 16175145161) (lf 16175145161))) (node (node (lf 11745353873) (lf 3342661) (lf 11745353873) (lf 11745353873)) (node (lf 16443220149) (lf 131951999451166) (lf 16443220149) (lf 16443220149)) (node (lf 132505178595533) (lf 1004410480183771174) (lf 132505178595533) (lf 132505178595533)) (node (lf 140203907735783) (lf 8707664934791293583398) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 3691241495) (lf 3449251) (lf 3691241495) (lf 3691241495)) (node (lf 139100905971885) (lf 109964048269376) (lf 139100905971885) (lf 139100905971885)) (node (lf 5973385289) (lf 140752455336016) (lf 5973385289) (lf 5973385289)) (node (lf 68727597867061) (lf 1062957271447273520) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 15369412773) (lf 98967590559796) (lf 15369412773) (lf 15369412773)) (node (lf 125907840344261) (lf 8855355976573503766558) (lf 125907840344261) (lf 125907840344261)) (node (lf 106994141370981130044981282) (lf 9002947931467330224136) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304224719085) (lf 8707746012778725933118) (lf 141304224719085) (lf 141304224719085))))) (node (node (node (node (lf 1138821) (lf 115457101795695841518534718) (lf 8707908152260916215888) (lf 1138821)) (node (lf 1368201) (lf 109964249989192) (lf 1368201) (lf 1368201)) (node (lf 15503843527) (lf 1144009971319914542) (lf 15503843527) (lf 15503843527)) (node (lf 7047258149) (lf 140746883989516) (lf 7047258149) (lf 7047258149))) (node (node (lf 10268844169) (lf 3162411) (lf 10268844169) (lf 10268844169)) (node (lf 1369155862660497424) (lf 1080943082923098128) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 130305886822541) (lf 1071979315988381704) (lf 130305886822541) (lf 130305886822541)) (node (lf 68726792478797) (lf 1153012775078117412) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 3288473613) (lf 3490135) (lf 3288473613) (lf 3288473613)) (node (lf 12819292311) (lf 11677417518) (lf 12819292311) (lf 12819292311)) (node (lf 1728659) (lf 127557509644336) (lf 1728659) (lf 1728659)) (node (lf 62129856946257) (lf 1044928579018031146) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 972861642219094152) (lf 10939990040) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 69823216705591) (lf 131955086458956) (lf 69823216705591) (lf 69823216705591)) (node (lf 1007643) (lf 7674512142180183867400) (lf 1007643) (lf 1007643)) (node (lf 8523817079) (lf 7231970451485188653106) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 2483101701) (lf 141304359002305) (lf 1153055660998295662) (lf 2483101701)) (node (lf 1053937981860438178) (lf 131954482544752) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 114912455614661) (lf 1144014369366425654) (lf 114912455614661) (lf 114912455614661)) (node (lf 15369543845) (lf 1153052355886694412) (lf 15369543845) (lf 15369543845))) (node (node (lf 1663115) (lf 3391797) (lf 1663115) (lf 1663115)) (node (lf 1089970077883973778) (lf 10201530392) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 16040730831) (lf 1098994316951322636) (lf 16040730831) (lf 16040730831)) (node (lf 139104396091597) (lf 8707709969688055742500) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10134659219) (lf 3342691) (lf 10134659219) (lf 10134659219)) (node (lf 1581209) (lf 113261777895476) (lf 1581209) (lf 1581209)) (node (lf 9002984002601856041108) (lf 1044951124644003900) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 141303419363561) (lf 9003074050948594499626) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 4362330137) (lf 1597498) (lf 4362330137) (lf 4362330137)) (node (lf 140200551833759) (lf 983136) (lf 140200551833759) (lf 140200551833759)) (node (lf 9224371956932425629850) (lf 855758700152225800) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1693419988130267224) (lf 1153052358436831282) (lf 1693419988130267224) (lf 1693419988130267224)))) (node (node (node (lf 13221666949) (lf 3178761) (lf 13221666949) (lf 13221666949)) (node (lf 1062944631225090188) (lf 131951059927056) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8560262142083443769480) (lf 927847082797678656) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 9076870068535266164902) (lf 882786895388868628) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 774698310208405636) (lf 3326269) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11363716799950764670996) (lf 954846690329395224) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 62127843434513) (lf 950373881590972452) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129856897071) (lf 1153055656032239652) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 117110136316053) (lf 3375473) (lf 117110136316053) (lf 117110136316053)) (node (lf 94905178115550791936065562) (lf 138550679928886) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1728711) (lf 1062972120760156228) (lf 1728711) (lf 1728711)) (node (lf 16846332147) (lf 1062952873400696880) (lf 16846332147) (lf 16846332147))) (node (node (lf 1368227) (lf 1597536) (lf 1368227) (lf 1368227)) (node (lf 17248559293) (lf 819741997492781086) (lf 17248559293) (lf 17248559293)) (node (lf 778271) (lf 8707709954294892953608) (lf 778271) (lf 778271)) (node (lf 68727732084797) (lf 8707800054874742849596) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 9739988966106397196292) (lf 3490073) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11745452199) (lf 900799095143612432) (lf 11745452199) (lf 11745452199)) (node (lf 100344827939109294114947140) (lf 1080977167783559246) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315742763) (lf 9002857866071852417044) (lf 7315742763) (lf 7315742763))) (node (node (lf 13892837515) (lf 3490121) (lf 13892837515) (lf 13892837515)) (node (lf 103915996881045) (lf 11678351406) (lf 103915996881045) (lf 103915996881045)) (node (lf 132505178595473) (lf 122606955397162) (lf 132505178595473) (lf 132505178595473)) (node (lf 140203907735727) (lf 7231970444888118886438) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 12282175639) (lf 3187075) (lf 12282175639) (lf 12282175639)) (node (lf 138551351550124) (lf 12885688384) (lf 138551351550124) (lf 138551351550124)) (node (lf 8120967257) (lf 1099005867393450088) (lf 8120967257) (lf 8120967257)) (node (lf 112434676557187077582389300) (lf 1044949469739221040) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 8412526040113556504708) (lf 131952938975299) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125908377247941) (lf 918829993038544942) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876163) (lf 1153051256106614792) (lf 1876163) (lf 1876163)) (node (lf 141304224522429) (lf 1153035866567475262) (lf 141304224522429) (lf 141304224522429))))) (node (node (node (node (lf 1138823) (lf 141304358953199) (lf 8781713142954398154832) (lf 1138823)) (node (lf 1908901) (lf 954875284275494988) (lf 1908901) (lf 1908901)) (node (lf 1646665) (lf 918829989548884014) (lf 1646665) (lf 1646665)) (node (lf 7852564549) (lf 8560136003903971360780) (lf 7852564549) (lf 7852564549))) (node (node (lf 7379382255801213173892) (lf 3359023) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 32439284441139) (lf 11543969816) (lf 32439284441139) (lf 32439284441139)) (node (lf 8707800064226900869260) (lf 1004384090159480844) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13429788193594314408036) (lf 936838887815643172) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5435957257) (lf 3318163) (lf 5435957257) (lf 5435957257)) (node (lf 135802505322675) (lf 113261375242286) (lf 135802505322675) (lf 135802505322675)) (node (lf 102762974726248130400632900) (lf 134155384815664) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856716849) (lf 8707664936990316838954) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 3959644171) (lf 1080971123154092056) (lf 3959644171) (lf 3959644171)) (node (lf 34638307647519) (lf 116562057658446) (lf 34638307647519) (lf 34638307647519)) (node (lf 1810635) (lf 6936714436824497684488) (lf 1810635) (lf 1810635)) (node (lf 17114783987) (lf 1153024870645727282) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 4630618117) (lf 1157564759124345024) (lf 4630618117) (lf 4630618117)) (node (lf 103915460059301) (lf 86871082516496) (lf 103915460059301) (lf 103915460059301)) (node (lf 119311039013061) (lf 105559559241786) (lf 119311039013061) (lf 119311039013061)) (node (lf 7047274535) (lf 6936714443421567451156) (lf 7047274535) (lf 7047274535))) (node (node (lf 1206973497100812292) (lf 3359031) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 33538661834773) (lf 7084333434206809341976) (lf 33538661834773) (lf 33538661834773)) (node (lf 16040714439) (lf 1004396185324437524) (lf 16040714439) (lf 16040714439)) (node (lf 139104127590573) (lf 7674701308757696561188) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12013756563) (lf 3309929) (lf 12013756563) (lf 12013756563)) (node (lf 34638710399003) (lf 12080578612) (lf 34638710399003) (lf 34638710399003)) (node (lf 729111) (lf 1071979319478042684) (lf 729111) (lf 729111)) (node (lf 132507057856721) (lf 1153055656434892842) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 6510092319) (lf 13087801408) (lf 6510092319) (lf 6510092319)) (node (lf 1144019871287656606) (lf 138554572243056) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 8389402717) (lf 1062924286098276360) (lf 8389402717) (lf 8389402717)) (node (lf 8389615675) (lf 8560145037491505184828) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 2617319431) (lf 3326217) (lf 2617319431) (lf 2617319431)) (node (lf 26941189349415) (lf 7379409277394614468624) (lf 26941189349415) (lf 26941189349415)) (node (lf 5167996939) (lf 918844281589432392) (lf 5167996939) (lf 5167996939)) (node (lf 13282196226605860044900) (lf 1071938082557001748) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 918828891447050372) (lf 3440961) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16443154611) (lf 100066161770526) (lf 16443154611) (lf 16443154611)) (node (lf 62128917192781) (lf 1062972118612672548) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826438291503) (lf 801731996492890150) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 954862087250813074) (lf 3482023) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 68723570860085) (lf 13690830906) (lf 68723570860085) (lf 68723570860085)) (node (lf 2023647) (lf 140752455237700) (lf 2023647) (lf 2023647)) (node (lf 16846315699) (lf 936853181466918960) (lf 16846315699) (lf 16846315699))) (node (node (lf 1315079680977813508) (lf 983107) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 1630403) (lf 1144001175226892318) (lf 1630403) (lf 1630403)) (node (lf 12986944728738600517712) (lf 7674701293364533772296) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 14020088513050675216444) (lf 8781695117560772362300) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 9740205143287027277828) (lf 3277089) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 16040452267) (lf 864770299735310352) (lf 16040452267) (lf 16040452267)) (node (lf 100344827939109294114897932) (lf 1004393985495842824) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040960235) (lf 1153025968144105492) (lf 16040960235) (lf 16040960235))) (node (node (lf 13892968583) (lf 3359055) (lf 13892968583) (lf 13892968583)) (node (lf 1499191) (lf 12886310976) (lf 1499191) (lf 1499191)) (node (lf 132505178546321) (lf 1044957720505810986) (lf 132505178546321) (lf 132505178546321)) (node (lf 140203773452495) (lf 1153024869840420902) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 12282224791) (lf 3416479) (lf 12282224791) (lf 12282224791)) (node (lf 35738356244535) (lf 139650862661696) (lf 35738356244535) (lf 35738356244535)) (node (lf 14564368585) (lf 1099008066416705644) (lf 14564368585) (lf 14564368585)) (node (lf 134706483601589) (lf 140751447654448) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10847144907794593103878) (lf 819754091852234787) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7822338331541218279556) (lf 918833291573428276) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892547) (lf 6567707499954620760076) (lf 1892547) (lf 1892547)) (node (lf 139104127525053) (lf 8781713133058793504830) (lf 139104127525053) (lf 139104127525053)))))))
set_option maxRecDepth 524288 in
private def p40794 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xaac00581fa83e343148438dc71b76084410f8dab1bd218fc0f881e9109e08fc1218dd31bd60afc16086110e46365c6f790a9214a00341ed85ed03fe3794446906b109211ac4a286a0a15317ac15081fd111a21244508945052a0d8434f50a59b76087c6f48deb0e46374c1088dab0c7e42940fe888d109224ca852cdbb043e37a46f587230c22374c1088dab0c7e0c046ef8933109224bc2f7867303aa02d413d823c9267228485b484f83e2087c6f482111b5618fc86290871b8e36c485590af05422264426888f03fe00344278deb0c22431a427c2111b56087c6f4863f218a07c46d890af1132213444781ff001a0024000889b109e24cc44b8849210e371c85582a103d207ac15d8dbb049a093c6e98d91057e0b046cb8def214a3794835852f0d861e42852c8610c2a17bc33986791bda425c85281170181429623590b30d89425e3998df083e3087c6f482111b5618fc86290871b8e0aec0ea90cd002e0064019805100b207c402a8d911bca365c1ed8615057e0b1c6e98def13e236c485490a5211a0a8444d846b08ea213c6f589330ff617bc33986cc93e3425c6f28d911bd6127c23a89f0a19b087c6f482111b5618fc86290871b8e0aec0ea81f70be6183c31886370c6a37ac6f28def07b61d448638db113eb27d4057823aa19722940fe90c9909e22424fac1d503ee18dc6f286311bd636ec6c8849f08ea27d2863d0a70cee227449bc5ef10a624da862d0c1042241d2861c46b08ea41ac6f250c184ba36ec0ea82111b5642fe1338ded217b1a2c05a823c914f229c43fc95310fd42ee1ef806b097e193c20e50b7879e0a52858c6810d0616da855d0b11b61421e8438d970276015415d81d521560ac285ac88d12ee2282855c32f02b5421e15d90871b6242ac11f8dd3059a37bc3ac8dd31b760754159830d0656377c1e48b5aa1570aec0ea90ab0be617d415b8027047542ae15d81d503ee005c00c82b70c0608ea843c2bb21560bfc85a821f1bd2089c10890751b5636ec0ea90b70bea18c431b81f1210e0ad46f58de508d6009c33b872308ea08ac6c8889701b6212408790b991420a5a85bc2bb216e37bc31f82cd1ba607540fb80190066014402c82b51b223794301908d08d611d46f586cd0fea37c285bc1d50c6a1d640fb8019056942d611382bb1b7607ac108821f1b5641d46f4863f216a37ac33b86110e4608ac44b88491272251432f90590faa1dbc6f787590f1142d615d824d1ba60b346f787590f1242ce3f78df0a157089c85590b18422087c6d590751bd218fc0fe888f109a2264857d0a50456364433b824f1bd542b63f98788a1570aec854c22703aa084410f8dab20ea37a431f81fd111e213444c90a51b2201440fb86311bd6429e33b822aa14b029411450a3911e42864bc889886c702941b18229212a234284fd09510c10b860ea82e10d9d42761ee80590c6e100284dc823108942661ee80590c6e100a84bc685047542564bb8896894b223c4bc88ae893f12942cf849ea127252c434c91f10d14246432908f92ce23aa845c05101ad2ffe4a489f392ce22124f8cbff13e60b0c6d081f71b76087c10889f11bd1301634780bb04752fde3ac82b693eb02d432c89f303ee17cc31882391bd609fc3918747180d27c65fb8dab0cb227d46ef908b17fe18fc12e89f113e60064019805103e236448468db104fe37b438e8c070e8e1d2c34286cd0fea20ec6e983c918094236052908d1092223444b81fd04520bfc14f82b11b8d423643080c493eb422c31f825d13e227cc13d8db1211a07dc0288d91014a0a1c6f68679045a2264426888f13ea07f2846c6590c6237ac3918c07050e1d1a845c2eb0662374c1e78c0493eb0bfc4f982111b5618fc5fb89f50d9e371a4fac27b1b6209745ff89f113e627d414f82a1210e07dc02880591b22379405282870c2a08a46f6889b0cf2213c49985ee97ef36ac4f98bf720ea42261338ded016a1a2c11c50878c1e18c46f586770e4608ac842c6a1112e25dc4a246cf85620acc00c85f503ed1b2e36585f30d9d21e64c388789d6b19148294e738c5219c2085c62f10010426084801f02150b9e3ac82e70f192a6e16f830d06712a566d08dd30592365a538ca71152a1dd454d4e459ce639141668eb49ce70b2c1678e72a107017c31f81fea10302ec2db507f8c1a1bc4364507d816a1a1411e507b8ca219fc388507992da25bc46f4bf586822fd283bc97111eb257c47a50759b5636ec12f8db09d27073c0e681d11d2541ce13c8d10a0e3111421c85689a231a2c3854d0d9a2234342b44cab995632b42b4506f8bb60f0c66a506da0ce1c1a3adc5690b6e1d6c30687d10f5111662098415041d114e22c855108a541ae1ee852f0c661012834c8211089419e34486870b6d4196491906392fe242a830c97f1245417e22e84789bfb39642468dfc920b176c2b488190b6d215642a8904a0bb118424d470f8d1608f2386c70f0bf61c3282dc0b90475416633b869ea0af18f433c86e4a0ab0a1410750538c4e19c2356c6ad0d7a1832828c6af0d7e1832827c37f209b0a7c183504b82d6051c0c65049853e0d6c16a50478afa1ec2822c097032d410e0d981a102b541066f68deb0e3236ea056c0ad016216da81fc6070be601540fb426f83a209bc19e822aa07b04ec15a503b839a078a81cc04f01b1) (q (ReplayFast.packedGroup 6 0xdd21b3c1f11b42010413d823b0492377c1238d911ba60f241b380c5052a1f5423589f18e261b1249ec6770cea36c413f8dec926707c46d081cd05fe0c3c0fe8daa91a30b7c188813d0569212e2bf85689093015c2978162894b1fec3c843739bca0d8e0f88da105860b146cb8def05c3015c83541f1842207c2008c22d002217ba151c967127907c66dd82a31ba60f3c1518dd306e636c46d59075043e37a431f8363140621244508dbb052a1c743918ded1bd607c4127884a83e3129416d81f117fa0cac36742a3894a0b6c0f882a305c223445fe42a386e636c46d59075043e37a431f8363140621244a289391b7609341258deb1b221c8c30882a30cc21a846f2841f109b11ac84e42e1894a213418682e0909b36ec1e68dde86c7129416d837320ea36c40f88dbb03aa19cc33b86791bd637b4318884d03ee2fcc0288bf51b22377c1b18dd31be21fd439986c691a30f5c6f8436383a20d8a426c3731b6219e46f686771bd609341278dd310973644425884d050e377a426c37320ea36c40e881f11b760d8e19e83c906c5212e6c884a505b60dcc83a81f111a236ea252cdab1b8e0dcc6d881d120ea087c6f4863f094a2264426888f03fa0c046ef8897109222846dd884b12660a1c6f6871d052a0a5c1e7811714cd212e1b99075109636ac1b98db103a241d410f8de90c7e129444c884d111e07f41808ddf112e21244508dbb050e37b438e8295078e0f3c6e982eb06e112966d5821f1bd218fc1b990751b6207c44f884a506820d2c6e98ddf05d60f4c1b84bf586e636c433c82871bd912960e8822b045217ac004800f03fe129415449f186e636c40e890af13e20d040528a679ba6092c6c84a0383a2223444b81ff001208b2431c97910c527de4c3896893e30dcc6d881d1215e08b41a086771ba609346f5493383ce0dcc83a81f1162521463ec8dea909707c45f983731b620bac16d8dd317ea371a1b9c1d5126a0dca3a8c88d12ee22841494373842236ac0e7821f1bd236ec6f6871d06e6079c17582f305b6374c6f78dc70c261d4442586851bd61d1c3ec89f72119212e1758dd310a20b6c6e3833b1bbe079c0ea827b046d004e425801286e7087c6f48dbb1bda1c740f881d506e630043a386310d0a42a40fb4373843e37b41088dab10a20dcc11f82431ba637ac60787471266371c19d90ca926707c410f8de91b761c7450186750c2208446d581cf03aa24cc1ae83c9211a377c3a7830d056524ce10f8de90c2207c46dd81d5186227c419587d905661d646f7485190a2371c16d8a67043e37a46dd8ded0e3a07c449982430e8e30ba499c8511b8e0b6c4994a6783aa24d605a827f0e1d2346097811714cd214610f8de9042236ac31f81d510a224d44688849111a43346058243217a303e6dd821f1bd237ac39182111b5607c46f6874704ce303a605c1f11b7607548448bf291a3214449a88d1126524d61088dab039e07c417982f11bde365c3a88133055124ce0f88bfa91a308446d5821f1bd236ec11f82431ba637ac3918373126521461088dab06e62142459c3c7067121461088dab043e37a431f88af109a223c86681f110a237bc1798c0a90a308446d588af109a223c0e7821f1bd218fc0ff80b5001a43344598851126a22b442488d103e2075430987510bde19cc11c823f0486374c6f590cf8fb20d92866c1cf04ba07f418090cb84f6377a863c68d0b6d43164b38948a187146428e8de521830f74859c497080921c6438896710c942ae2bf85348927124c24285b6a153005c11d50a390460ef2842c77908d64212846c6750c7a1a7c2f7894512ee24ba405c2831bbd200e40185a11015421e08b80bea10b146428e84051bc927d61ee840480df01bc2b449f18d3e0a5432f8946854719dc0e880a508ea0a8a4a6c8630cbf25e4451437384ba36ec0ea90be8547421411641f18cbe421c0f882bb03aa084410f8dab1bd218fc151863503ee0064019805100b201545fb8d911bca365c6e382bf1ba625346d890750696377c84683d308ea0dcc3fd8dea929b075415d863503ee00645fb8dc700aa365c0288059002e27c2151c21f1bd2197c84381f103aa37bc1518dc7129a374c85582cd1b6227d46cb42a3843e37a430982111b5618fc32f908703e20aec0ea82a3053e0b1c6cb805503ee18c431b8deb1bca0f6c4fa8db120ea19dc0fe85ef111e25e449849f5857640fc02a81d513e9253632f82bb0d9e0aec32f832b06e11b3e0ea86ce8cbf421c0f882bb1b7607544a68db12152371c108821f1b5641d46f4863f2156374c125824d1b2237ac05286770c221c8c851822d05fe225c15988490eb224e44a28def0cbe1dbc82c50ab85760cf46ef830d05660ac43ac813b1bde0b346cb50a9929a36c484381f1053e0d046e9824b049a36446f580a50cee428e6d88211043e36ac83a8de90c7e07f4851822c929b07a484381f11b76090c11f82411bd6374c6c8835f2152371c15f90c105820a7c6cb8def0422087c8618dab1bd218fc0fe86110e462254353885390a62532854d08703e20d6c15d8dbb03aa42ac09d8d97059a37bc3ac8211043e0acc6d58de905fe0c3485450aba10e07c41ad82bb1b76075415882ff0422087c1868dab1bd242a66ef863f0e4609948658294a14b25dc4465087839e08446d5484f814a11d4842822e8bdb) (ReplayFast.packedGroup 6 0x240f1893d03f5302e0e688851122078c00081fa829307c46d0861d039a323464890a70292226c4bb8967110222440f180330002011401e81ff03f637946c8863b0c7e0bfc1ee86330a5e41ac24a8de9080605942438163088a10e40c7802d02721d6a501cc0b1406374a605c0111b8e07c46d082bd1265280e0088dc703e2368449982bb058a37bc3fd83d306e924ce1b98db1180222044bb8287140637b21b9c0111b8e09f46f68643219a22344bb8945110237b40088dc703e236840e68c0105760b1415e8def1ba60f4c4998deb2082187433a86a103c611ac02283729267091c4994c0183e236840e681df03c200cc0228041007a18743108de51b2e36446f58def092e41aa366c685015e092411d465f8cbe220a2f4c64b0bd119ee3fd862d0d9903860ed867a81bb037400b80e097ab076c5ea4bfd8c661e22501c67914052fd6033856891ab254c46a4bf38c8a1c225eac13b05d22fda501c26d0c86280a54ac3db08ea0faa4b2d095110123b648f88ec927b42944404489891212642db49358826115a499c7fb06f5234e09d8851809e056a352c6770d491dde323860c880b1c548464367882a00c2031c3db0a3a0fa2008c063061e36ec0ed801106ce17f42f443678eee076c18788d1047a36c420282b305720b640108dd3041e0d9c10c83310c7619444408de91bda25dc38e8679129e21443718ddf101a0ef2468c1db0bf6180c10780210571004603188d1040a0042468cdbb00c60c3c20281db0bfa194432582b31bda37a416c871d1ba621441408dde802336ec031830f080a076c0f88da1039a08646f4861711a236c44698dd305b20acc158874f0eb204ec6f78d9700820b3c0ef888112ee225c4978011050a37b2008c6790c7a0042469c30f03b60d9c4408977112e41541408ded1bbe09be33c826e91a309dc031485186ce0f24405c8830cbe0a523bbc30f080a076c00f802701420ac415c82d90bfa374c1078367110225dc44b87770ef309dc6d8477783e236840e6822d14ce19e419e880b1bd910160ed825d080a19ee00f8027041e17f415c440584ba076c20285e980d2083a202c25d0bf6194411e8ded04c636c2031cdbb03b636ac031825d217e41d2031c1db03e236840e68c8d1922018c4bb888106ce374c16c840503c600cc0228041007a37946cb8d9107ba04ec0ad81630326063c295851b0ebe1d74056856900d600c228dc13b0927076c15b440585b207c46d086211bde1d640f88da10c1e18746f587fb0f110d9e0f88da1039a0d640988def05be1d641b38deb0c3a07840f18a95008a3794319852f0f190d9e0ed875911a20b7c0f88da1039a3234648862d068e077c0f18a950c46185c81e8de51bd20c4c1ee80570a5e41c420143478c5a07c46d08033008a010401e8de51b2e36441ee852f216504c60e6862105960782031cdab053a076c0f88da1039a223444b840502620aec16e82d905be365c6e98def0082077c442896712920d9c6d8814906920cf41a38ddf0926018c3ea8df10a3637b432186791405146e1ea9097104620fa031c1f11b42073402081df110e254c4b28621191e322c2f4822d0bce17ac33d81fd03fe1ddc3bc80630f36146c1838599118225fc48d45e983e2368431081cd001202940ff8d910bd218fc3bc8de90a3a18946f280532185124e0f88da10c4237ac3ec89331be20f545f9436783e236840e68dd30082077c4428967129218841b3868b0d0a2144499436783e236840e68dbb1ba601040ef888512ce234c432888312f2228c49a8d91016a08ec11e849304b609fc6ef8ded0792190c14a81ff0e3a00246f4862506cd24d60f88da1039a01040ef888512ce252431080af047608f41248deb0fb209fc499cdeb1bda410433a869e892707c405e825b04f641f2202c897111a076c0f88da1039a0bfc49981fb0bce190c0048ded045a24d46d8413183b604c41584149912e223411582290bce00240ff41319b5636ec0ed81f11b4207340138019005e04c409f813d0276365c020893d056617d42fe86030e9e1d7c3ae87591bde188416781e5110a221c4b38953129221cc4b281490476124c6e982471bd610143bc87d51be20f5c1ba440583e236843108c8d1922146428e8de508061014838846b1bd21c8c350449383e236841678621092637ac3ec90850d49124e0f88da1059e01046468c910296146428e8de5092610120a4c1f11b4201040e682cf0c420794443895310e6225c4468dbb1b62280c115822d0c7e190c00480a51bd237b40fd8d9117aa052412a90c3029505260f88da100820734167862103ca221c4a98873110625e44518149052a0f1c1bf8ddf1be22fce14390a2829307c46d082cf0082323464887131be20f5c338833920e206146f2851d02912f566488bf3050e377c1ca81b3179124f60f88da1112e22346d581cd0bce07f40ff80091279299e0e68228927b07c409d8d97027a04fc0138dbb03b60acc2fa85fd0ebe1d743ac8def127a37ac5338224927b19cc33b893d047a36c2533c1f11b420b3c3398c8d1922299c11e8db10cf237b4398870b097e15a433890710afe379428e8c0c94cf07c46d08041039a178c0f2888512ce234c432888312f2228c3398c9106ce36c433c8ded04520a1c6ef833d06fe0e541cb8dd314ce0f5c41681b317a9299e619882d0fea))) (q (ReplayFast.packedGroup 6 0x8e60ec82388983176426048338bb620ca415c5db105520be2ed882e9b4307c46d040118022371a15cc1db05710ad60ed82b48563076c15842b383b60aca81ec1db207906ce2ee81b2905b176c41648318bb620c2877c3ab21dd37c63cf8df0980b0764602515b82e2065a8acc4130ad1455e20884f508ad455622e8476a2a711842505151a1b21ec28a7c5bf0f761e5c89f514d82d60c2a298c5110f0214c23a7c7a30e9d452e3c0877b1861452635490d4a18b1764208856891d74314475514781c645160748030a28713fc04c81970aca115a89fc577227d45063cd87b0a27f43d43ef513d899a10ca83cd07907a144ee272872ca27323941e845eb8bd60f4289bc7cd0f96183289ac4f1093544ce2d185b5101123ce4b788f2a2631acc354860ca25f05cc04c8196a25b1f241dc9116a2571e5c3e2838522531ed44b48985930e17544c288109163259c45851278d6e200a465c7c50baa0e5c3ce88108ef31de446551258bb61bd4415882f0f4a03cc1dd51238f361ed285fc581217d0ade2ee83b7056d448605e847ca23f034401845218a161482219c40908654476397911b92da25bc4ad50bf8f0a42fa29ac5110b9214d247fc98711fd446632287069803076460051178bb6445a6efc5111bbd0dce2888372a22f20d437b882ea22b25fc45b82d0a2271cb44aec95f12b944462e586b71001443e2e588008a630fcc29850ab8a2217243c290aaa21b22fc49050bf8a22172485f510b8b96201a884c6b70b962022883c511217d43d63d8897da1ea25f2882d0eb0f61440e0ac81510061440632e8432a1ff172440450fd88c216da87dc5b3094543e637b8846a1ef1dec30650f592fe25aa879c7bf0ede43c61af87dea1df1e94868c5db106e4342876c5811bd130be2d1859b185d43ae831896a8103022c0408030a1d31dcc3d850e78f2e21da872c30721c70d4c46090e192fe232a86fc50b07ca147a45fc987117d437637e90d4a1b71ec44fbc9f7117d43664a88968a1af1024488c9871222152a86ac79f0f46183229ac5810a69239647388e4a1a72634481c95f120543463e4882ca19b1e142e48804a1971dbc3d850c38f36413285fc1570a6942f62bd90b38cba1ed2857c57509ca177a856c0ad006142a63e58804a12f16d4402508d85963aba844c307118725bc461487592de21d2842c97f12fa1f822f5c5eb130941d62ed83b1105a16d40d9506b8fa21f3c3065061809e056c01380de9be314543e787609bd314446f44deb880e15a26f4c5c70a69379628885349bbf0fb42984db18a2214c2494c92b125124ce33f8731126536ae09d82b09b2f176c1dc86f7106136460be84150ad1323e37e87010c1932361468f5c99171efc1ae87de98670a7c7ca4c318dd21bbc3064c2f82fe06ca463c8e7118d302e494892b11c5242e3bc890a98031a1411c4a67924225464c38984921b172c35b8806915f17543ce838b102122b6106832291330e4c7d448978822115a448c97f12f9223648687df12de260216ac29f05a9221614f835290fb25bc48648778baa1eec252881112fa1de64bf89888e9f191441546cda0c225f2329c92b10f917b6494892b12e517ae4c388da894b1eec3ef437b834606ca1b9c5c707da14ca1b1c079111a25dc42b43478caa194c2b442b78f4a20b2155c6030c0e04fc15b414983b21b32005c4a504ba00446e381f11b4207340a4800b1b5630044408977112e22b415582a9001e299c3bc42ab829230044408977112e17ac0a4800b1b56129412e81f11b4207341158778854f08cc30641e3925621da0a4c2ab1b5608646f881f11b4237a430b8dbb0022371c15e8dd3058a37bc1618d9705760a9c0e687f307ae30346f2804503c6045c4428d9112ce0524128837a829336ec6f58de90e4607c46d082ab1b5600446e382bd1ba60b146f781491bbe097444d88a512a2280c14a8db1078e09e46f88ded0e8e1fcc33a863d0dc6203441f42ab8022371c0f88da1058a37bc2528dbb0292377c12e81cd060217b46f486170c7e302c0fe8967111a223c4a4897712f2220445781e3000a01141a382ab1bca37ac2f583630e460dca2f6cdf10022371c0f88da1058a37bc31381491bbe0c0415e8dd30586365c15d84a504ba07343f990ad181a1d3c6f28623008a078c4408977111a22b42f642a79b7605246ef83cd1121002e0f88da10022371c0a48ddf0602129412e81cd180222044bb888d115a07ec00582a6912312946dd81491bbe09740088dc703e236840e688911b560a1413b8ded1b6219e4115889912f2228c149489186020a4c45289671122302a607c623008a078a606c6330a5e1e42499c6250d9112960a48ddf0022371c1a58db104ee05246ef80111b8e0d2c6d881d90676374c12e81f11b4207346d5830104fe37b432181fd111a25dc4a28881094a36443668c0d1bd619cc30e8932894b07c46d080111b8e073401e8c0103c60aec16182c50c1e188c30e8d97094a37ba606c1d9015e091411d48918bc2073444881fc940707341a590a6829305241408daa894b37946f5852f094924ce0088dc703e2368460082c51bde0b0c6cb81cd03c600cc02283471bca37ac820906b06e711ac350414984ba00446e381f11b4207341b98db1140637ac30e867712660aec16182c51b2e37bc0a4829f1816259c44d822d0006) (q (ReplayFast.packedGroup 6 0x176c1e252638b76470a930c16b218529ce3b98a72a4bf1dbc8a8c7bb0bab45442ea525d9252177a92dc7b124b317b42ef52578f2e1e6c5625255866e0cc40af4c0184923002929cce51a8a0af46965251857a3ee2463c8c71321493e2b8876d0b86470a45ec8bd12e9493649b888aa4970e5c86142d586be0b52924d12f248f43644655245a1ea43ca844c8cb072e05ac14f879d2111490e3cd88cb072e0a7c844d0891315428685088a2a4834544465523f882213cc22b523d8f06200a91dc8530d4148e637b8830a0bb1adc82e52378da21d1291ac6f7105d26164c2892082cb172c35b849a82bf059400c815ea46725448cb5231a39a12c2917c76d0f6148b600b809ea4571b6c40a5229816a00c2913c6251005489625b8506a4471a2c13c8238a4431f141cd85d4a43f1d643c6521d87c216da90dc07108a5486637a84c0a1e31dd487852178c8a189c3065215873646b2909d06b1055484602881f6a41f1e5c3d8520d8cce19b4306520b8c5a19fc30650f18f7e43c2904c2850e15481e84883daa40b0eac835882ca40723bc44546ff9eea147473146fb8dfe1bec30652018c5e10028ffc79b0f6547f683b87aca3f710742b451f992f61f6a8fbc7bf122947d64378972a3e701ac20e50538c4e414c8f8c5fd0f11452e3e485c90b0237948a5882b0ace45240cb82230e8947be23284a2a3db1d5c3c451eb8d6e1acc20051e98c92414a8f3c411098147960428175032d478e48e88f32095478613f8d10a2931acc8a451df8aa6159c0cb51dd8d6e13f43a651db8b6612828ecc0530c66100a8ebc40912ed45f62dd856d09b20f948be51d581da00c28e9c0f501f600c2154c069055147468dc8808a0bb13bc82e51cf8c6e27d28e6c903124d472e33f86c8a3930f8c3b18db0a38f0edc0d951c58d6e13e424d85b11011470e8828522a383014c20051bf8956434c40751bd8ace06ca8ddc47d0b261f6a8dcc5b10945082e10587a70cad46de026809ea36b1e941db8832a3531e5c8d451b3813e46c6010815a90f7240c43d51afa26e16da8d6c6db102546ae2a487b0a3531b6440751a78d5a4696231849aa347164c4074095812a0fd422851a18c1a119c37584c0a33f1a8448f893aa30f1e5c3dd88f110de262c4c08973230d46763cb880ea337009c0ad51998bfa1e1a156c17b0559465e3e291958f2e17528c9d067097a11a28c8c4650939463e20484aca31b01341ff518b8c5a1b1a8c4c0ab01bd25560c08954a30f203c3d687db0da219643498746a30b419428f51838fda16da8c0c91d0f6945fe45f90c2a2cf16ec3b99166a2fb148483189230bbd45ee255872922f321544b05177881244028bac179006145ce3cb87bb0ba90ab61568140a2e318cc20050eba1d6147a8b7c461098145b620484b08f231b74258478b8f2217d43c5465fa076197c14d516b88ba12b28b4c6172075459e2ef90650a4545960bc8140a2c719441075143868a245289fc7a5105944963148400a14f1914419507f8afe3792825d04b0f59410e34d87289b2324746c8904307c61d8c29c506f8eda44ba82ac0590c6e07da825c545085d410e32e87b69b2323cc48e865d085e2a562a287b4930f1bd44bfc7c9105525e68a5882a92ef1174255496f80ae10024b6c6db074220524b3c88910d2031a4a7c94f0e95258e208844e92bf0124026853292ab05ec018495388ee12ac47f88f8929f19fc83f484f8c36213a4a3c5bf227d250e07891249283177482149318b06450a497c5dd20dd24ae2b9904a91cf17746c848118c362a521f3c1d1214d07ee0e781fa8553075c82a41d383a60aa20ffc1cf03fd07f60e781fc845b0744116422983a208a2117c1d1045d08ae0e8822a87b70f6c1f343e987b60fa21f5c3db07d507860e681e0895b174c25645238a16148a28fc50b0a3d177e2e885de8bab175440841a98bae06a2409c5d51025203e2ea880e902f175440b44b38ba612ca258c5d3096112ae2e984aa895f174c25741e5839a07920efc1cd03bd233e47388ce917b239c45e486f925621ba47bc92b11ed216e4b3885a922f25e448b401392f2004a474c97911d1220e4bc8882923f25e44a348fd92be23f2436c95f10d923c64b788f0826b25bc09a491d92de25b245cc96f117119f64bf867c922725fc48948fb92fe23ea45bc97f116d1d4e4c38752922b261c48a48c9930e232244fc987113d236646c8954923723644a048ef91b223ba42ec91f10b921ce4a988728bdf25dc2f7440f92ee103a48cc977129d1d4e4b187528cfb250c33e45ef925e17ba48bc9310bdd166648e8598922b24642cc4913923616622a5c9150a9523c6489854a90df245c2a5440f91e2103a09ac86f0269458631f8201839e0802857c5d1215d457e16f8759027a0c4415a4ddf8afe171c6ef515d82e606ca40ac5d5102944be3cd90468a631724298474f8bb61d3a88bc583225d41f63e4911686f717741bd4dab83b636aa2f4c1d70bd141ce0ec907c85cf18d41734bf783b62fda22cc1d708b1416e32890728e1f076438741f783aa07da1fec3dd07f9100e1ee84028ec314543b04dc783b2416a0a0c5170281083e0eb820e846b076411a45398a2214e2299c5110a6514de288853688d30f8423443ff87ba0ffa200c3dd080110761ef841c847b076411e423783b208da11dc1d90475) (ReplayFast.packedGroup 6 0x4a9602b815aa07f18c436386cb0c0640fc2e3848b0f1214e2933c4ff0cde115a92ac2070cad493e3d890d9101d437689b91eca0df005406c4c2d868e083a1b9c57f06e530ae3418468985315fc22b4a6f8bf619c2500c04f00a614ca4ffc1e3228d25e63e4914912f11ef61988b3a8f334a6c94c90d10a6637943e783fb0f111e5686a883081cb03940758030810702340418030828b0144933406180c20cc40a28b3a8d2f1efc3ef44238156041a0a2c33100c2051459f4187905a43744174145884601841988b41030e16ec0a292a900c20cc41958697124a24748378b2c8d2f4aa40e181b90af2018419885df09a62cdc56e842181e229120c3c06106622ce20a2c06106622ce495485790662108c3c58061065616ec0c38923124a418c448891d08421db483787b10a3e148c3db89ff140230ac3ca87990f2e051461688390d2e0f942138c29204a13f40e18a6e8d2f18543308939127617bc47487bd07b61a5c3ed4421884601841988b40830f108c0308331168201841988b3d0eda4aa42bc85bb0662018419581870a3e418c4b5912f1659061e3b6833108461e2c92a8187249e3a442a48420830f1db495485790b76177c19884230f1601840a28187031610849528dfb0c2a109c10b821d1e1e3b5c31f81e5258b19848c3c91b111510863b692a9038615e42dd85df0a161744030833110720f8c2618b43148a49b48c3842116654aa61988061066e2a8a211c061066e0cc42118aa2a4af1f144c2442380c20cc42118b3a9c9f16c424d4ac1816a1c3a43ec5550aca11522eac4fb08a5108e1988061167e0cc421180611671108e030833106562cb40b5857900c20cc42118b4303861e6c2dd850b0ba201841988a45165e0e5c46587c51316261448e88c311e2130c3da830b0cb210940fc8b330136114c09782250c6e014c4fa80d303ed108e211844b906e0f641b68af888470ec40e5c1b915b9018603084231582072c19b844b065617543b985bb028e148c43e89811c9e2d5c8798b449c9f16ec291906312d644ba2eac06108462b040e58337089617541958e4ea187185c81d893d03fd393e3b985bb028e148c831896b22ca44bc931879321a22d62560c1cb0846018419b844b0656430c7278837154e2b045524e4f8b76393a861c5d521860cdc1ec836d153d430e0e584230b76018419b844b0656393e5538aa512562ae2562c1bd147917561be81cb084601843b9833708960cac72790c30baa2a9c560d2570ee61ec44b4895111962aea2ead257158a2b043e285d4a1870cac0e58061066e112c2118e4f0762430a941c6030f1949b604d9282a1872a9c54e92bf1549393e1be85bb0ee6051c0dc8523121222fc72783b125462b7c8618ae09c9f1dcc0a391651c9e2d628b2c79724c5393e3b981470f36498a211c33700c2072c1958423169e2ac40b581b915d60ec45b192431765392e0b7924288470cac0308423066e2d3c558816b1c962ecc41b83d906da2c1a725d24316c5277e028926c8847072c5d88061066e112c195842292571e6c92244238b7e2d3c3cd924516c501865d781cb24aa0cdc198832b25522adc5aa8b6903722bc414f85bb0ada17440e18a5900c2078c1588e670726103e0778b2683c706840bc81b280c30a7c0b589df0a160df41d683b1164e2f143ce87c5060e230446288c320c6078c437898b0a4224ac40b80610072108c03c86df0dc2103c42b4dff8f3a0c1a0e5cbb717560cac0e58b6516a24afc5764d95a4060f6a612c4ff025d072e1958b5116ca4b0c0a3877324aa0cc4195829f03961e2c73582b3056204f42fe86030042009c0d081b307a60eb473b8e61041e08f41af8e4b1c9e097c61241cba5861e6c0a38773066e112c92a8331065636540e587730b72470a6cac36d1611072e4e989d7053e4b1c72981cb022e04746ff8d950156011c0328031114f06848b241cb834e0f1c0e588a725894b1e15982b1027a1d7c3ac880507aa06840d952c5853e0f1c72982930726490473383b117754b0e19b8ab2a583066c1af87bf21c54afe1ca816f2522066c46286538ca606a295ec7b112fa1f8a95dc5cb25731b0c40352b78cc201e442e893ea56b06842db52b3896e1412958c04701b14abe26392ad88ba12ba955c6b9100d4aa65d78147156d45d60be9174a1c70a7c1ca90e325214a9e15e8e66a4831e6c92052a5a05e062c1118dfaa54705ac0b48adea5431e6c3cb8b58a53f154c2aa9074a3eb47d43da529d84b641cc129529b8b4616841d891bd25330ec441650d78ba6435a94bc6f70e894a563df869b0fc14a460b79290a52711a42db5291872a430a947c5bf24894a363cd924ea5171f444195289a04a3ebc1628ecaa50f09fc11a528593e62192941c66f09fe114a922c76f24894a0635c825aa4ff1f2c3c6527d8bfa1e3293dc05524f318d40fb4c11a4ee2f365e683a507362f5a5e6cbcd073a304293bc39f072e0e8c5e7439f873e0e4c1d08bde889715dc22552758d720952939c05713e949c640a90d90f692b5e40a8a670bbd112e2b8857d15ad10f6225843d0ad1192632486470ad149be2dd8522a4db499c403880324d71f2c31a878ca44f189c913525183a2303a846d25124d642347cf526b85820b1475e52519dae49447f6521ba4360632934c79d130b26142ef52678c62093c0fb52658bba)))) (q (q (ReplayFast.packedGroup 6 0x2f9a9a0c10f02094cfe48d8894a67b019408250a1a1420a4a99dc2bb06de4cdc08b932ca67300f40ef53378bb61c4c38c88431b060944123824d197a3414672803d04c619e405281df12ca08b26fac5d90bba02d4034810c8a932b64182ca9f03722c22181c3050a920c0a6f9cdbd1bea1c646f94239816a09dc11c5335806e40ea999c61d26524cc65ff86a0a65f18f4995532d814a4c92995c617258a4ca2904c67f0ca21cd425b9208a65300f481d532788864272992c67904c60a5c850d0a10459253614b894d01814c8e14b9321a16a07fa2f0c5e10bce1a8298fc07911de217a98ec0a504be08b298dc6e110254c6620484cd0959287e36e84d3095d287650f8a1d00610c862b3882b105a19441418321041d4c5e3ac82b4a62b011c0938d1098cf319c63084cd18e1317626f8c5c98bf13242678c5e98bb134c2728c5c98cf131c26c8c66a62719fc362531182561422378c6f1082e13028d7c5cb235d4c3e2248629009a100a986c575099a177a985c575261316fc2ef44058c22101290ac7c524294b5603492d4a60f134c36c9305101e14f42a285df239a12aa982c98d131e240c49484ab260714ec2ef53018b02022c0aa8196a5ff15d42728984846f08dc11e80af04b54bf602686290892100297dc6850c62090c36452f98482014406f52f793b619744e14bc9976e2f24578524f8f2e493a979c95d124d4ba62e485cb13e94b8620f8670a4b318bc3198802a1a318d4179878c9e5b006406c4f2782760ae278ec01500420572788c57709be496a776ca330cba284a76fc4910a09371e011802521a928a65148dc7142a137c5064dc789ca13645114a299462284c2678a28980b30141a5833b1e4d30167df83411e5908ee11d883707b12fee00d80d6821717243c0810b1b612fe61628e90979749643da423b86da2bf411d836d06d643bc57d829f15f12f260dc8ab68dfb2d545b4829f167d08ee86890ef06d620dc954836d06b215642b387c9105e176c37e8227180a1a2c11d8dc706f616dc2e487fd161a2f2c5e48bf917f60e547d44bcb97962bf457d819b25220e549744ed9804e058a37ed2f321a243bc1b5883725520db43e4882f066e01842e488011dbe3c7478882a91db2099437e4edf906e43bc3e4882f06d64aa497082a91dda09841358ede9ddb3d0c12f8eeca5c320dc3e4882f06da0dac86892f300c2172440083370dfb1e042e48553134a2bdc37e92eb25e243540ad92e0a5eb02b450080d6a5e71ffc3fd88370f9220bc33f836b21a2154c19b8061254a36c431792f097972f2c3b98fb8a5e300b401790d4a5df03bc078870aa5db013c0b152eb8036007486a52e9918243841a742a98ca20aa2973d28520754b9632387a8a5c7113c1118450a5c30f74299409586620cdc04a8aa2a5a71f242e492d325bf1724359878110014b7641788310f4641aa96cc5f9080102563de81c301294b5e2de85dea5a30ec44ff51818b7a137c2ef50758b7a13642ef503f81fa03dc0184d5d80a6344605580d8980702bc06c409586620254522444b8e9a12dc3a2442583ae075411243fb80aa14e204ac331167e025419583310f362cb204ad2d106622b742128061066e0cc419583b103c6112c2aa85650ace05f4868809507f63ad496c808d01de1e64112820f25aa17c48f68de500ae36c23ccc05500b214ca1fdc5550aca159c04a817d084a0ec403083310b42171c94d8833107203bc07883fb0f3226b44ff47998bfe181438543fb86564b540468d5d25ae21f42804095884a0ec43de857900c20cc432c821f07f616842dc929b10660f5c41c864501de03c4688870b0be6181c302867f0ce227fc12a80950986177c492918118050fee21283b121a2078c030833706623ad496c87990c4e0fec6d8479980c203bc1d890d106621e6402b8db10f1247b407885fd0c064a6441988390e151e661d890d11bca14cc3cc878907ea20e42fe86709d6b17e400d860b02b61e246f2444b884a0ec40308331207e088c22589ad25b1112e1d880f1036616d422583f900a60fd4097850110721ce4417444b876203c40d985a301de144475a804f025e41d42a9879f1b62189c2258788a0eb0ec40d985b50bb641d4419843d1072191433892db8be61c2a75ac3b1036616d42d185390a66154c2bf9075106620e475a503f865610941d880ef036616d407492d501e216cc2d18061066226b496c808d1aba4b5c112812900aa07a429985530afe41d486888390a0240fc25152d9935e27fa96ac20f0f4619444194d5d80c20cac046805907f2014c1fa8225025e083c28086ef107220ba212c33106562cb41988b3f02d61ef42bc806106621e6c5a192d51316263c48e88c312521ec43da87630cb22cbc1cb830b03f210942ef85bf0b7a2d0459a8ddf1666197459e883b23b9109632c8331135e26b49688add0f7a130c96b89ff07aa109409780f101362cdc2668b32884b130c32c85d125b2026c59984e5084a109c26c8b3d11e2357459a84970e994b662618225028a03c43a68b3709a62cf296bc08d044a014409752d58662232c59752d3a5a60f4c4bcc80712f22012969c7c921a220bc37490d4a5a31ef419b833103722a8a91fc57f247d4b3e2c784aaa59b21cc0a552cb923a42f2964c62d0f114a966d892a51bc94b1e0809292a5530acc3af875d1059) (q (ReplayFast.packedGroup 6 0x1402002c2bb07ce0c0446a8cb103ce09546618005110222248529095123223b442e81d31136188c02280a706921b9c214826f0922173a137c5d90bba33f469a867904de08b46a480a1001230442f28cf08dcf330c2ec85dd07b611ac2e786e7021e0484055810500ba01a46088cf08dcf0a5c03c871f001233f4320c6790459173e2ec85010c820d36389810f052d0d2603885d90aba153c228845509221cfc0948504814f226c02286230d2632c41a4841f19a6029a1a4ccc3069a0f6c373871f0692124406985ce8dcf0d3466185d9052e043c32085cf09a2139c63b86bb18dd19062ec84910a05173e2ec85dd0b9d0d3666185d90bba11ac1a48297021e140c1a685cf99fa324433c822d01424cf21a6c5d909c2132c26e8c648693330c2ec85dd0e261c7c2808cfd192219e411680a10153049c99e40a79136107c1f483db0a16170466185d90b9e259433c822b045a028400480a9014e3044320871f08fa23e448a834d069234c46758c870502049c03281068c83173c2ae854f052e19042618c7b089d190623e88f911fe24543e286e70dc619042564c7b8bb21384265866f18ed2596640822319fd226e44d867919f5074e00282bb00a6125c3178401083e259466981d2800b0aec0ef800503c1074e661862f00a6125c20081d30cf2220484a822d014203640878293052e1c7c63d83cf1a7131ee97e84411921259666182bb083e334c0e98679006e31ec4b281de83a733fc64d81d299a7185c38e863d258a078263dc41f19860aec01b81df1112222c42e891b18f6185c664c71d198f18f43304cc38bb2177412e826304ce32fe6738caf80d202ac0864c7b98f633fc64dc44119fa1c7c090829698f7107c029822d0142002403c88b1821e036244dc5d90bba33ec6998263045a09bc05080091a8e304467785e580d20a0408641d39902112467f40058c42185c31185e50bc6183c15d80330006001401b8041195e098c116889b116231ec6998cc31ab60ba4693834103a531ee24b840118f60b846bb92fd193531ee63d8449198d32c60e688a5114227cc84a8c0f03be078400180370082183c2f186170c4218746548249195e098c1164caf99f632fc68184970a5e49ca654ccc91ae1235618083e703ce0aec12d8ca904a632e446a8713216e22944f98c9f83be327c0f048d599720aec2ed88d503c2222444188ed114632f465783c7108932be2ec8ca105261c7c0878cb10a0e1414245841f08d632bc02283da997309741338df5194523562ed86211972235465e4ca1852a09746694c9f8c4232e430b8cb30c4632bc01b804118f2328464f4cd38bb2177414d8cc1821e042246ac7ef10790c0618083e703ce0aec2ec85dd194e342468588d504aa33dc66088811116429484a891b199e334c68e80ab021a01a402e8ce904da3042669c5d90bb6177463e867f0e1a1c4468c87130e6a18ec30b86611a2a10b464181270211333e66782871a39333e12e8679045a00241408ccd982233a246ac3011a1609ec68585db0bba0f041929264860333341f382bb194e34241248d1b0c3a07844408887214a23546678cd519d2337c66983011a0e0b7c8678d1e99a7176c2ee8397072a334a66fc25d03fa190c13f8d1c99ab0aec1248d1b0c3a078444090a504ee333a669c37f2685333e057870f1a3a333c668cdf519d1333e2ec85dd0c8609c40ff805d021933361f381e7057617642ed8ca71a12095467b833d19822204852909504de3474666870d0e66348a666c25d045608a42f3800903fe0a146744cc1839a15742af85610a9e303c0ef81311a1a010468f849705c23302664cc95199235fc6ab8ca18a5e4c3a497c8431a090f9e0f38ca126920f9c4978ce118fa09541b4836f269a176c9a94c7d8c8a17642ed867f0e621c1a497c92f199e337c1e3836919a633449aa8cd5078e19e412e85d90bba02ac1408ccd0c8631f4850829300124c829aac6d104ba17642ee837d04de0a2484a80ab00d22284082810f0525337e4978cdf0da208641444cdf925e0a044978cd104ba0aec2ec85db0bba333432180ab19be0dbc1df933705fe07f485288a1052e31f6087810500ca047463e4cdf99be09529a9c84319c9337e2ed8ce50e7a2112497c5db0bba337c668935319a624bc1e483c119a94d4e1b793518bb621046724cdf878e0da4497cccf0bb217746688255125e338408482630cf217642ee810f019242841498009114a43240868069199a304632181fe925f17642ed87310e190f9e1f381e70bb61774668832706620efc66a83cd16fd0f9e0f383e706620c9c49785db0bba30421f3c1e726920f9c1988cdea69f1c4c989534b8d62183266fc1e719be176c672884119bb1ae442243e799ba333c2ed85dd0d264d2c669836919a21c8c1f38327077d0f9e2ee8cd507ce0e2c1c88385064e2f5a1f3c25d0bba0a54450909507ce0e741cb832717b14d2e1ac8254a693079c65082450492334c66f8cd126924d2c13b8ccca69b1cdc672534b84ba02bc2ec85dd04f609fc66a8ce107921c643218295114a43240ff805d00be04140938c7ca69333441248cdf015e17642ee9349268a338438c8219199a099c3218109021a043c02e9322a69337d49a453478bb2176c9a353498bb21774084812704494d1e34586510e214d162ec85db0d16191438853438662) (ReplayFast.packedGroup 6 0x28400483c304ba09fc13b8ccd1a3908a634981dd017a089c12b4131800a04c418080a5044e0aec99c888910d2220484a90a5007a0da40e980bf03fb029484a85d90bba043c084825d04520d2c0fe43019a36091c67b41318576001499c8883114607741b78369017a029c0548257022e220c45181311af60c0413782968603176c2ee825d07824d1c6a5826519e504c62ed85dd266e0a5c12e82690782352a054c5db0bba091c08b80a91a024cdc14b825d04d20f0467c40a98bb602a44978296815317642ed85dd04ba0f0483d8cf904ca339a053c2bb000a4ce444188a3111221a44409095007a07741b78369017a089c05282570262029c13080a8814f02f40ee822704ae029499c888311462224434803d022e029c99b9324814f02942ec85db1a9a19fc053825d04be41ec6764131800a02f40ee822704ae029415d93391106228c44488691102425401e836f06d2176c2ee83c104ba02a699d822d0ce6045c053c5d90bb60a5c060871308d6210c36285f10e0e3612002c2bb07ce00141b4836f0152029c12882450dce220485290950262074c18085cf1929074e67b81d31a150c0612886e71106228c44588531102425412285db0bba0c045018677045a23e43899337122a210c4b283c091f3028430e82970d42043c23580d9002a23e2501c5cf190104c615d86e71106228c63d8131140631e42ed892f8e2624ba501c2bb0dce220484a85cf192a280c16c8c848dcf073460781df03c2010430b86210dcd31ee18081318b9e320a053cca7193e220c4518131194a31ec6568c7f1972029c65a4c7f98fe32d41378c7898ff4cdc1e68ca098f7176c2ee827b078104c6653855d0abe176c2b085dd0a9e04c463d8cab0782097414a8297037631f60e38aec98f7098463cc3cd052923e62ec85dd0142000c08281df021e220c4518296815302a465380a905760f9c01b81df11024254852800506d217642ee8251048a346c67b81d31a1623e412e826b195e33a247cc2bb006e077c4409095140607f616c8d0683a7176c2ee8ccf078102a615d83e7006e077c44188a311024294002836f06d2176c2ee80a903fa094418088f903a60f0408e82970e264cdc4218965850e36120e9c1d3122b176c38988431aa123e615d803703be220c4518881212a176c08e82970e26210c6828d8314060b6469648d58e264cdc421870d1b090c062ec85db0bba09741e0830104c2099465f45e58bb617741a6c38f071a0e045ef430184ba17642ee8cf904be32bc67641fd8aba157c2ed85610bba153c652811d02620a5c12e8261078232aa098c5db0e26210c65e40a9848a02a465a93371972074a054c0a703fa32cc13f9344814f176c2ee825d268e0f046518265195900160f383e70602001405382bb006e077c44090a5212a220c45180a9026209741a68301000a029c15d83e7006e077c44090a51106228c0f39095015204c412e80710bca226e9a393450449080602f82008bcb0c0400280a705760f9c01b81df1106228c69f83cf05361c4c6c283310793176c42241318bb604741498297078e1c4c13788451b0902a603881cd04aa094c44d8131079202a42ec85db0bba34fc67a805f03f607fc17f85e704560cf46a683bf078e0a4c14a810f02421c4c2f243c98bb217740558069020a0434087828505020a4c69f83c91a9904c62ec85db1a0231f467f90830262339a44dc0710bb2177412e80ab021a01a444d825f0152340244dccf5015331f411240a7800a0c041f381e7057617642ee80a704aa094c054825d0156173c0868c8100d2097c63f40a98152173c64b45e59dbe35a2054c5d90bba31f42f280a91925179630b81e11106228c2e78c870bb2176c2f287130e4e1c34005849102524aca2f2c5d90bba0a5414b83c9021e322414381088b9f17642ee80a9815602a2098c28520f5029e00283e70576029c1248cb518f231f4659861703c22204852813103fb07f46518279268d07f62ec85dd0c7e07fc02e80b504fe0432098c5d90bba097405a81fc814f001418083e703ce0aec12d80af0262220c45180a704ba173c1e18c968b9f02bc12e870e878717642ee81fd80ca0432098c1e10262187469e40a7814e043c1498297079e07f2053c5d9014e0a54389826f192e35ec39187251ae635a4226850684df1c4c2ec85db04fe1c320fec7130bb2176c69e8d3f0e461a2c38386451a71029e15d85d90bb617741e383cd014e0f3c69e8d3f1a62187434593470e220f0c0f08ceb0c760bfc44090a503f9029e1e683cf1a7e09f4698400586020f9c15d85d90bba23546588005049202bc05385cf04de179414a8109020a09ec0328c890792321a2f2c7190bca3252137c10f04de0a5c38c8c948263073460781df03c204c402086170dcf1874654426f821e04b413782968bcb176438987190e3a09bc283844d1ae1173e12e82670bb217740848df5024e31fa053c249057632c42ec85dd014e097413385cf0212043c094826f0535173e6fa83cf19d50d362ec83498bba3302053c249057632c42ec85dd014e09bc14a8297021e048469a8109079209ec6a4426f8e3e1c646b340a7857600dc0ef888910ba02bc65880a7083e0d2409485d904de14121a4c0370bb21774069811d00f2017408240a78bb2029c069850704df1c4c0e9c11d052d029e2ec8503069a))) (q (ReplayFast.packedGroup 6 0x96a860c6ab0c1942de1ce9196a167452440350a18f762612841c4d907ca46142ef507b8c6a1e2280bc30f05113ff64a891729f471c142344f118be64a0a544c4d91511148e3b985229ddb0ebc11d4edf8986497273dc95f032d238614683810dba0f44396895d11c137d63b98d0c986f0e241c18c3697b708a45ed8bde9b0b0d843b787de8e571b746c191790e55360e36e92ac922f005400b81028d3344743da46958d321a5448b4d7f8afa1ed26bdc6650cd641aa6bbc3df0a2615a26b9cd59098e2e0a6b8c995038e275a6b4c5db0a2217243e480ac9acf268c0df89d69acb032406780309ab716040a7915a9ab3131426c8ba09aaf274c0df89a09a1715c46854d5583fa09a26a9cd531f0e1cfc7c64d538e861d047c04d4d9f4639ec1638ffc9a97154c2b390449a9315342ad81969a8f05c40a04bdb87062f6a69fc62913e934e63e486f7106a20aa69ac5831a6702740cb4d318ae243a2548c4e309be13245484d27931243841a94d238a1617044894d1f939a273c018407f936626c4018407d80fa000403f47af8f5e14f43db4d1d8f2e17143b7836110ed346e4b4895119d1346640a90d3255934362e085710cba0f94685d0eb0f6d34260cd91f69a0f1e6c86d92909a0b05d4043819699bb15ec2e083e50ee6337221ac4db0869340e3cb839110ed10d62e083e5086934063e4882d030e154c08544358afa42f432e896b12e2418c47a8521031610d267fc5c507ca337a67ec38506fe2d625edc37f070a2f6a67dc1c119f3071452a4cf78aee459267ac5c5252933ce0cd90e299e315d48594ccf8b3e333a677c5cb2389319e2bb9166814f0e2c0534c5f98ba319a5e6c4d318bd25b63ce896c8ea72f3440692768a1f15f489141358a1e04d2286c50d0ea532462dd8c9086a318cc1a84ced8f7622ba190c06d064133ae05792f8981f05fc8e341cd839a303a408c03f10210bee17d927a8a6315fc2984ce98f8a0e148ca4ce7a15e1394493895d0e5d33863d1879f20d630c4417484b8a22212a66fc76d19bb441428f4cd5899a10242554cd18b6e333e05b9192999b1e5c87a84a492a711744a94cc388ba4c6265fc7c5260d32f61ae9294911b1dd44464cb98ada170c3b6888d911a148a65ac76d205d326e27d8c9a99670f7430485f70b0214cc6d881570f1132c680b8f770e324062657c79724ad329619b8ca4995b1e6c655c5bd1e2132a67768a30994f13fc64d4ca593ae06e44cc4ca3803a00ac06b80df02cb13f40b24ca1846e0952513c7a5144d286e2778164941f286c26384d9141d286e50d84cd141905961ee83e102c9327e47e892699370f741ef80990b06114264ac4f71929325e1ee83e10b961adc2514c9587c20f7c90c4a2f8d720dbc4014a2782ee15a250cca2714320f945174c93a6261b14340882a992315b42ef496389e6258a2cbc6590e890d462978402869f0d442cb834e8fc71914343860c8fbb1f742c587e2991302d49434a678bbe299c4094c878afa491c8914c8580a618bc8604c838de61bb43064c81802a005c0864ac583722b12600c0af180131fe0968746839f073c8414c7b8ac2153c0cb4c798036037a621c1bf1611235601e88d497af222442e8076940701e44b2c85d111124be0db8ad8922b06f45bb48f99332268c0dc89d691ab074c0f2489b96ee06e45544843900a337440446e796fe0e745ad426f84de2f9a2f2c39d1869173e33b822c8b3706e455a455f95e606e45dc43a5874a310a1f3c6750d410f0e2d3859b25550016198800484e3107c2804005800a09c21cfc27906450bae1a1914284e309c45bb81b9066a2aa2138c5dd15c509a657681c7147d07f60dd81bf14a9001600281fd064e04c20fec269064e07f2134cd0b079e34c20fec5dd03fa08a61c8838b070a2f5a0fec5db0bba07f461b838317b507f62ed85dd06fe0e245ef41d3a50a02fa098c5db0bba0efa054c869017d029e1d1839717b90016175800506de0da49a8400582620aec00293391106228c0ee836f06d202f412b81d3014e02a20e9c2bb267222244348881212a429401e8cf703a607f405280be826304c415d80052672220485281dd06d208a413482711a3a0c0467482771be90c0602f8c1084e301c413f889a84df0e5462142698bb2176c2ee825d0782342c1cf82691a3a1a2c38893470c760804674426984ba09c4668422982620aec00293391106228c1b783690bb2176c2ee8113045209741e088d504ba0a6c2f2826915823532134c25d04ce37d467642299106228c137829682630aec00293391106228c0ee836f06d202f409886930452095c134830101420f0c1378117052d09be2ed8713266e09bc4218d84878709741e142699106228c05a811707ce157c644825d04d21c3c64b455f9106228c14b933704de325a1f3c5db0bba0f0413e825d192e4cdc14b4301800a02f40ee81310d26095c11480b505764ce44448869007a03140ec859b0a9e11ac23984750602354c1ee92fd009a359439183e7083e0ffc20086331bca019488143e7a65e4cac6b4863f0e1e09e4678430188ea11ac180841f089a110c6aa8723265e4cac6ac863f0e1e09e467743018bb204ac2814229800a00f415d9339111221a40988229110242942ec855d0abe15842a78c8319ee0c04062846b08e611d468a8d0d0886140c08780be8603) (q (ReplayFast.packedGroup 6 0x311626a8c448837106c2b44c4ba89629e42758c4aa8a3193c385544f8cba1ca2a26c4a3093e118428353558e824d52a25c4e709ca2a02a24c5bf0949511e35b84f9093551163618808a8871dcc8a045238b76148aa20c6cd0fc1147e2dd851ea87f118427784a0a1fb176487e543d87f214caa1dcfdb0fb2408287ac0f921e950e623084ed23cd50de3b9939a993f327c23c51f58b0e47d2a14c4e518cd31ae635941728520cbc5a38b31257e2d6aa1ac65d19cd506ea0d8988a15b156c0ba90aca867105c2b44cf78ee633da8e3c5bd238d50c66f88c30a85f1f14894542d82e205340cb542b8db22dcaa14c335282d509e3e488351219509686a8832a7fb02f49fe54238d86034c1b792f8a843006c016815a92871f244a153f781364fda8d3c5cb09f6026c6ef83ed0ef6114c33391a72419507e6f285390afe4272a0ec3e322a93386670882ca83743841aa54198c5e27d2a0bcc6b113550562c091e50a660fe40184a2187ca2882926c7672499504e30e81e093ef27dc85e435180ae0d426c8c4e50af617246c854118f3642f2a07cb4f07ca2d2a725ce4b1775503613f8746a16b0a5c85a81faa817236444a513b8cba44eaa04c53322e23792a03c38307222db2a02c35b277d44a63cb9128a79b172c06986c32799500e1b78b0880b7160c0aa805aa803076c0eb832298d74ef40df8b65065e2d446358bab1a0e0cd459d53ff85d60c1a635c32f16a22d9463590bf257e2cea9fec12f098612b2683c5710ee6341a61bc391186d4fee0df8b86a7f31dec9e353f789f64ed283fc5c920fd43fe3c290fea7eb4444177890ca7e720d43e49110a7e323d449353ef885e41de83b90bc98d74e9c6358b7ca7db0cbc5a34c6b98d60cbc9d38b47066a2cc49608b5aa7d71aec12d53e9881213142184c6b98d64e9c55453e79ab600c29f2c62f0c5a36c29f1c76f22814ea636e93a898d706e463553e18afa1e6c8fa53df905a20ac37b83ba98eb158c2a9866f26d531ae9d38b7698370e6460d4c6398c613942668c7498c731ac2698c62a7bb025c09742738dba09ca3c8c4090f2122362e1888ca7b713ec1f6849c97eb01ac5fa53a1a74214829ecc335156533fe2bd8cfea74f4e9c9de53d786ba2d929d3c335274d4f5627e812ea7a7197455553518aee4d429e8c76d19154f3e3d283b521f14f3623084f1094148be2b8922ea797188c0f253c9813604ba1faca0101b1016e1fa895f14021e6402d51d7898a475a9e3cc8f270d17561f680990ba94f16267872ca787155c2db53c18af61974204850b23e94efe83c87aea77b06dc0df8ab2a777170c64553b9844604ba9dbc28d07a14ed6069812ea76702ac09751ed8f1616c42d091ed07ee18b424d53b191b2222a9d7c5bf24b715dc92d53ad8dee4e1a9d5c7730f5d4ea6396917909614e9e9d381bf036e2d945dc8ab325820cbc5a84bfd8a662ff46f253a7837e2cea23bc5c50fc2164c23b53a589fe1d328d5c53f23554e8e85d85688f6f19742bd891d0f6e151485e53a187c6114a9cfc4c722d54e76112825704ee083a2f2c3a30bc94e6e1f293998ae2170428f539782ea4cda8acc7a722b1459e1209166a72b18bc1fe504b8af6412a4a1c83512854e4e83c9122a57b1e6c95e53918b8a322a9c7cfa91cfe0b0c76147838f061df4306474f8e9e19c29c6d0c910c923f647e8476a717080c112512184aa094c3499120a097147c487906311ea25ac82553898d1e11a28d5c91d23554db632e850e86230c442b4436787be0d9a8ddc8fb112246ea8e4d13726d91ede48e88f30f6e472421753878f4a0ed441953858f4a0ed491c53838df21d1a9c0c7a510554dfe4aa87a5266d4df63378746911b051c446537b828e39da9bcc6250ce1348e22e8d2286c7073c02f8362a6ef1db43ef5375840a0892859c7c9106a42cc69c50f9905a43e441953738f021afc40453718cba136c396536f8f9220d4955487b899206a443d8d82a6db201c402877b20a14dae04d84568bf317e43058788a6d312dc0975365811a4d929b3c021041206045fb8322a3e317c48f8536584ae1d0409753638bee18243c452838be24a0a745ce611d161c8c74353618bf21804338535f8bee17fc338535d8c9219c29adc0f30a010bee12082faa38715c48e15359815601940814c25813230928e7c059239d4d5e342823ca6ab1cd44155353a4b20ff29a8c7970f8a0e74894534d84f641ca9a4c05523094d1e0558102a68b1e9c3d09050a68725542b4533b817608f299bc415109511fe0ea81d904a511ee23d858908fd4c863e29320a28720dc8a1532b8cba4072990d0d923294be60f3825aa24b110489252c58c5e1a0c3624fa38b6e419c7d15295808a188c1f4928791da22240e652858d0a1b12941c5fb0d8949ee3ec902aa4ef10540448454a4e717cc3018788a4bf4754964525d91920d4a923c3ab227d1b2e12786caa43718cc90cc05313e90c7e18f831d0ad147e63d288309a131efc68491f8a3ef153c2db51d58bea180c3624d098bae3422634c5710af631a28e3c45d098e1b849828814a38b105422b5193898e4b5a8c2c63103ed459e05780daa2cb039c8ea515b8f2e497a8a1c7c9100d44762ec8411109544161d5883907b143d607f8030a1d70f8c28e921aa1c715dc2de877321053ff67fe897aa1b70e6c4c250cf83e6) (ReplayFast.packedGroup 6 0x54c65848b11160603bc57b8afd0f8a0e6ca67952f81e22c12a96c98d1206475aa95c40928e154a632e9128aa4f1c347c855258b66126aa91c3b702fe06cc2da93cea7fb473c112504d82d641329b8c1570a6d48163b9879b240945e620484c5051a1b749b8917912ed4fa60b981b301de0ef295ec5710eda4af2038c4c527d201c49fe55218f3249e2a8fc517256954762268508aa37118c251505d8b964172a84c16f2a110ba63ac82e8aa33168434851b3809246caa8bc0ab20712ffe5ff81ccaa2b1e7c159546f807251baa89c6e90d21213e1d591f90dde213aa88c4fb0941543e2da81b2aa1b071454f550b838a2bfaa84c29f03360d7c87255078b6a46f291ec193031e15a290ec02b005e069490e50ab8f0a17248558539283e480491e82fc8a47051c2914c3386fe30ca4bcc5c90f9225e2363c6250e621b1aa82c2d90565106620c8108aa07123489251618c52470248cc9190dc9018e2c08db08087010c03148eb80be458234ec8eb0d39217e477885f00f5540602692008ed329143b78a5a8a1b107c04f42a18f361da4150850ca01337b4215900887f701641fd52ab90760db495554ff981e16d48da54fda2ea15a29fec40908ba4ff482f54fb8812134425854f98f8a204aa17d42f192144e689c892ca63315dc26694f9263223fc4818921131a177c2c59194a9f315dc3cb85930b1226128a8c76d0f2e45428d1d30d0dc2248447f895123463352a7bd0d312ed53d62e485b6a9e7027411254f1871e471aa67c5bd098e533aa77c5b30b4613ec1f880d10939205e1cd86e10f8a205a8e8c5cb0d864742a76c48d1ab951be30a946ea97b190c33c826d297953ae3cb8814a4e30e3c370879724e153a631286c4a9cf171c1f6849aa9cb3fac795826d1dfd538e3cb91c2a1cf170c3b690e6a9c320e49c253a78faa4e9aa6fd1d304f6078a8e1c773238546ae84f822ca2ff14542494f658f7e1dbc1b0829f0f363d942c68d85248a25ec29f917e9ecb1e6c1a990e5235623327b1cf611eca1c547b14a73a1220312513c5db144d29c65388a7314a551462b4906728a142b60b890ac9f47176c40d8fa294e71db45394d318f2e34c2a6ec6db0dc23022a6dc4e90cba3dda93dd27b205d48f600c82b88d671acc91e54d98dd6479a100c037040224f481d54d78c3a4ca2a6ac2670dc9534e47f895112ee151440754d18092058a366c6cd25ad349e3e28397053e349c46551ad8f7646b2a64c9891316264487088c311ca0d3ca648302a99f1b8422e93052635533615b94cb8b6a303aa64c25f07a1531e143874aa85f51cc490540992be502290cc0cd01aa00c2756c17f03653a9e1cd942e9cef208c143870c9cd718a42014e6588de10a41ed4e478c524862117c0a50cee08ba71fc6bb093d31265ff81e4922b31242688c5683fb38fc0fe8915149538fe6aa8ae29c7b38f4a638e6505960af47354e3d9c7a38fc75d82c71d4d38fe15f82cd1d5938f671e8e3f0582391a732d4c71cca0b1473b54c7859e0b241618f9ca98b01140208e80a9871c641f354c18e2e0f9aa5fc7550eba0bf2a4cc621059e01040f2489d8072526403c4895912a2274a5ec1ff001208b2a5dc6f521aa484aa5cc58306ce00c40438450a96f0ec411d519180ca108a02dc0990b06171c1f6837309f6016c228814f06ce032c8c854b587a60ce2a59c7c919a220aaa58c30d056152bea5794b11c920afc75754b185920af473654af9d7a39e41618f9ea07b37742158fd285d30ba481e54ad8c4e1e22a55c021004e041aa54c71d0e4640caa53c29f16a152961588dab027a065aa51c139034952862dd85bd1725527e26f84d3172152762de8bcaa9371e6c947549992ca0732a4bc25510121f3411e54958cb21ed25e5c5771795524e3b7879b275d524605a823c920f1dbc9d748cf919e241aa47cb3b257e2d922f6c5770cba42bc2f687aca91b260c4948c90a917260448e922e846b02d411a54898a2e14440b151838ffe460aa43d4871f0e1c6c7bf54878e3e1c7480e4e7b8b02055473d54858eb20acaa41c0d1025d4b7e3e48835056d43de2e492df21ee2002a40c6110c7e10b4390866091d318540e783db11d2223aa3fc017020d441e2c09106a24f1e141b59126a8e723fc4a894728833130420c8102a8fb320c3a2547b8b921f2440054798272056a915c38f245551de1e38c6a9227025419c44a98a8212a448954758f4a20caa39c4b1095e15148d15471902a434c259546f88560f6aa36c06700d615a40c98338a6770ac415980210bfa083a62dc10f189631242748c5aa51f15dc94752c5a0d64f1a6c1c061067130de2648d8297b730dc5ed4ccf8b66333a91ac3af246949be2b6926e8a3f15b428f4c7589fe31d2634c57718d1121624292c49a0b160c68248d18d1e4cea070c31b04ea0384468823ca5eb135c258514b906a452a931c51125e93ad60168eb4a40b15c493151e38af6478a427c7a5240907460e8884e997b171465e546b8da2205aa34c74b09161d12a33c4630d21519635d84f90941518e209844ea8c30f841ee84a2a8bf1eec3f053c38a2e145415a5235907248d28b7c5d908c213bc9e1916e8a4715dc291545d8c9a1ea2a2ac66928a9516e0289166a8b3155419154578b7e43caa2ac6630c19514e35d84a108c64cec12c521d8a264872a25c5bf0fc1))))) (q (q (q (ReplayFast.packedGroup 6 0x4740888e1093f709fc56049f987a6078a4f4c2cf1e1d272e1678f929137107c20e46798cf24ef444d467995c62a740e28aec8457098c33c83410455270e1c791ac935f050c88b49118f3605ac488402f87ba0074017815b26c614da012c025136d26ae2dd877324b5267e1c790e6901f302c8c0453d898e16f429e85450bbe47344bb47ab8b7a117498294d3101e248429e85de81af16f422e87bb260d027e0df89be804b27844eb89cb01ae00944ed809f13ca134c2bb85bf0bbe248c4489457066226ba04fc4d30aee1eac49085df0b72162c2c4809f13d21b648d4898d120612ba3d5c95102ca27a4a5b8ca51345027e2ed809e82cb1f148d44025804a275a04fd4b72aa900ae2e483dd003a00bc29995671b6100963d580d707ba00741f08609005e00ac012899902ca16e42de85bb0b7e27e44e38d1f13ca265464b94471076328c4e1809f224e0db403a849302b626bc6ee8dcd057e366a0b2c7ab1332035c4e581650386265247cc797133d05964cc801d005e00ac01281650f261e6c3cb807f13d20eac41c882d0b6a303caa7416582ca26ac07788f893db1964894416593320f744f689c309fe15dc1ef88f913f627a44cf8ea70736131c32c89c7089e05942bf89e522a2273a4fdc4ff07ba0f841ef883925364a7c228844f024e196424e8bcb098e271a4f6c9ed13d24c3449188910372268ca5b89e528ae02524f6c4cd081206e44f689a301de26aa4fcc5bd0b7e557a4f6c7970f8a267c3708589237d267e2bb87c521b51eae19b80d688630ec48ae4189a9164f4206bc0d7137e10c40c445ff898e50ba218c431194e35c20c4c9e101ae26fc4e5801d005e00ac01285ff13ae276c269818900fe1eac19789988f5755244df418983121e6c1ee83df0b06026464d8455138e1964a4e45ff9ae226fa2fbc583144d035e4f089bf2aba17dc06b85c907ba17fc2c090bf0a6636c40a187630f564bdc3d747ab803a00bc015802512d225ac4a888b719d227a44d79559209201fa3c3c8b7209117fe4df843193ae06260e2899881af557406b8a290a022784634935f1396174c1ee85ff142a28c45168a230812142c64885bb22fa0f9484190e31242249480387ab140a23cc488843103120cd44cf45ffaaba035c5148501137e17dc4f08c6926be272c2ff87c90f0e1b4436e89c307ba19748038a0d13da46041f2892513fa24749c389eb141127b600e802f0056009450e89fb19224e1c4928a07123a27ae3cd8cf08f0f1e1c514850118d24d7c4e583dd13f2197480390191046207c7f9838306fe283450789eb13da281a507d181239a475a506ca21145527e651489cb142628445068c91124223fc95649ed9aee0cbc2c24787945214049af89cb203a32a432e8a11141a324449088ff290e4ab22ffca290a02272c1ee86050bfe1c1c422902320161b6450c40d7939e270c4df955d0bee27844eb85bb0f0e035c4ed85cb07ba0f8432e89ed0946034c4d349ed8d261b0c673828d01de27b206bc5cb07ba00741f0802b0a0e035a3c3cd67137d17de4f086090bee26fcaae884713f21e1c9af8a0f195228d465a8a2a941f27944e589bf2aba211c4fc8a0f09a631a400e802f005600942df85df12462244645876d1a3d283e50a8a37146228e451684cd19221db49dd892293f3272c1ee89f9142a28dc5188a39099a1efc2df930b124622446458d850ec628149b881c5133d27e64e583dd07c2283c5198a171476134c98587bf06ba16fc4918891197a1f84512869313f2171ca30849b01a6141a507d35f1966171c4eb92f7141e140480e4cb3aa9232cc4cc53e182d64f82ab3c78502b5559639183d0aac70e14873555d9386275caae89cb2ac315d48c98cc3924223fc661555d937e55746b8555f938e05944f2555d87ba271c4d38e3f89fa034c71f555b870a44a2aacc51307be1604513555789f21aeca7355558f92487206bc49d09361b0c06b52f588124bd2aa9c285020d55462b69082aa9f06e44d1554d8b6a2002aa5c1c714a555260e289d6a77722449dd55478b0214caaa2c36925f14dc62c093709aef17740bf8d76a27b16b42d3856881a315d489e408f81a2023c09755438b9236c2860c6b5218155063d28844aa7f184c2158042a91b19dc98e50f18b7e5234878553d82ae0dca837c0ab20de108aa9dcb1b163a0f94590547f82c60054a3f55398eea49baa99c2bb012943662b888cb21b2510aa17c76324b54c0e2e590fca2234c342049230943f2c448888a1f16114856a17839b15f9287e0778af715fa1b6c90a898d131e240c49480f1160a134c50f84b10b124c0aa98c4e5192150be0778af6a7eb134c36c942ea22354c45878b0916162c4435b84fd161a15dc8888a9f2a1603bc41d8afd0e9a2bdc32c8ea6a2232c44a9989a5134e03bc8888b07260227fc9fa9535865e0ef29fac6b70b9620ec1e99535100d44464d289a709fa03bc9fa8af9161a2c4435b85192a722bfc41d874d2a6a44443a480f10c4e19143c686030e2154e63b987970aee1ec44b4895119d22bf29fad3f510762bfc0e29537866a2a7a9fac9a5134e4fd4a9ac4fd0d6e172c2d887cb09361d343a486290fc554ce0bf817315f62a7ca99908915f954ce57c8b0d2a6620eca8555338af21e74a9987630f6225a44a888cb15f954ce35b880306d6542a8e3c3a1238d) (q (ReplayFast.packedGroup 6 0xbc3b785bf0fa21f242da85b1181e268c4d08ae1147e515c4c18981125224742ef87af098619641bc8aef0cba460457288b315cd0de63e48839109e44143a686b506f120760dc8af0903320642da8c0f030a2f2240cc02f16d20d7c0b785bf0f9e1f242da87b90b422d540dc8af1076220643b181b30aaa2ff40a182d5117226043ef4819830a175e2da85a10366078c2aa92a488630ec47ce83d703c64a7c952416f830a360c2da816f0372303c56e416f805e16d40b781b9288505be2bc85b50f720d7c44681b9181e2baa017c7c902de2ae4218802e8abf06e4579443197721f242da81b9181e2bca017c81d0f922dac5ab829f02de2ae43e782b308620e0c5be8bb903722bcc017881b10722efc51080ef01e22ca45d383930dba3e92033d3e5231500be3e4816f15722ee40dc8af30f9e10c44f189e507062df42da85a114424a7c0d981e325a2019c2b38d8310622ff495287991402257c587802f23e2189c316939c88631f240b78ab907062df41d8855e82df1f245b5838316fa20742da843115e605bc1d58b57257e2f0a0b7c3830f922df40b785b508622bcc40e87b9065a2f0c5b58b5719e60d641ec416f8f9216d41c18b7d08622bcc40e87cf0b5a16842ed881917862ee42bb832d1786175c5b582b316ae05bc1ca829f1a0e1e6c9488d25176223142c0943d031e37ac437518b8e8a209631486271b6100be2d087c91d6a00bc41287cf0f1241ac952864f146b04dc89e48b3946a539c6ef80d3231520763e48b4087071f241c18b4107062074589939b116616d41dc915ca7370e0c613d3db167520763e483c706ea0e0c9b1939b184e4fac12e87d1282a20747f594911e56098c7ae541591660e0c59d941527b706fc56e48b3a73622ca613c381070e309a9cdc5b5181e0e0c59f93a715b901b61a3806c87074e6c1b087c9078e0dd42da9447181e0e0c3b783390b6a1f3c3e485a122ba20747f6878b0f1241ec28c943d0c66189c75e81911fa63f8c81e929487071f241e3837527360e0ca2387cf0b6a303c15983610dfa4f6aa23d39b29a2511c57054d1a73653445db94d9a74e2bb2a68c3c7037e19e4578949b295b0cbc56f549d95c206fc5b243898102065a1c1c5b50712303c1c183c70cf1522e0a38ab2883b193c20e542f95fa0e0457b4383a7360e0ca179447a74e2da2a21cc0f15c150f62c08bfc87070e0ca17c5b50712303c9cd8361078e0f34a17876f15e150be3e483751eb61f241ba87cf0b421e2c3c4907b0c66189c28c858117fa06447aa8db51d3a3d44215929487130df49cd83610f920f1c1ba87cf0b6a0acc1c4942f186622cc8ae8adea85f50bc1c48ae0a85f0df41e385b5036605cc19c541985523bfaa0ac5b522b90e261c4838316894fae413881b1f8d4e6e3e49389078e0dd43e78b6b27360acc5ab837f053e4f6e7ca881d1f3d4eee46488daa7371f249cd93890f922dac5948381078e0dd43e893bb103620747e1949116520e0479182631e9d4ef60e38a5aa7771f447e38315104e5244a72539b8f9216d41da832f157206dc7568af2a7130d6c5b5536386ba2cba8bfc51722fd312630e8c490d414d7e19a867894630c5405a8069146208f29acc25d20e54cee3378b0aa60f044c063530580c22bfa90bc869022e031a905c7190cea11d435045138a2a144c90b509f8c221a8273bc4b70e7639da141c6510506083a843c5150a26482a49fc03b210d030684f80c08c83098c32048ef91de21ac06345e191da252c49f85e10cc11b2e38986caa5ef43ac1338750a4cf14442ab854d08aa115c24691cea3ef0134a0c51bf8c2e18fc33051ad853646a60e2807ca24f1ce495950eb84ce0c0286fc5110a2e0bb4a68504985da4122474c42b11d1436e28a85110f19434e0e28076a10719fc3855049809e522280cc54d23ed3fce2e384a08dcb502c37247098be217cc3844c6189ce13ac630456f8ade437a732c56310521302717ce2f1c52402c2399012897717642ab84bb0b6d38be717902108e238d2717c46f08ea38ba6cac3bb27020f026bbc021004e040a4b2d44d0a1101ee01b81df12ca01ea100c643040135c620f92009acf00d408a80788eef1e843bb431b86360a0499d415d8276057268fcb7719bf33ec55981c71479333e2138a2a996b1db49cd4543815604a425b80692aa512a62a184a891d300e44744ac18b862b02515c045145527f608f89fc811f13ec0474cb38fa2544a654c61b1cc9329e2de955087d7188c1f546c78cfe1b1a651c30d2a09326e09494ec992f049c9ac4c9588ce5362021c61f0085322e3aa94ac930f20d44c34c298b56333a05dc0bb2711302e64a80249437286c0124bf98b8e50522b9c57321d51cae264872a958315c466f41d18cee0742549c0d327d528ee2b894429473172ca234a378136499a51ac5c727b517961c885e485ef0bdc02a815a87d701141f54a33a1a653ea037c72d25e63242036d265041e01b40374a318bf6083a516c173260227fa515c6231b2a0732514c053190a125c6149200944f187481d42e585ca289609f8bf694470aac8334a2194b6070c5dc4a1d976a2ad40e18a5694330b0c1638ed6942f171ca1e46ff8dfe3e4a50ac0ef0469284e5fc8e489423131c5494a0d83c6124a504c79d25fd281e30e93348d3b186c34e83ea940b160c049819693fb) (ReplayFast.packedGroup 6 0x7cc94051858d7613f471f9117230a44c27d6c6bb01a63fcc12c89fb1f594616097930f13f61d1a898d09904ad447e2e5836d0d86450a867d55104ad42ae0df8aeaa11b0ccc59c408b89fa27fc0459482a0c30354867505581a61b0412b4fad89f24df27a5c4fb01324ed2793c4d328e53c06358823304b1032e065911e811f023c4ff4c81891a096a63cc1c516e928560788b9e93f31bdc1dc882e93df0264a0a43eba50e0faa4a7c9b513c60d744dd46cf87be2cc2354c1db03aa38f233dc36127110f7e9b18b408397072c5544347838a265a0e8c79b179505162c08191281100ce3aa87a880570b3c7a5401d866e00741b68a1524ea20ec35c8259043e051200eca15065620ec1e38713021e1f5400e836b005655640e88549068e3c847578f4d0536229445189f3123e0f7c9289335207641647d68dcd00663ed404d91ea87bf18743108fb51f721adc354867a868f27e415841d195fa0a7c57d402b803a0dac030883b043e47741a3802b07a60254108832b0d9e415450a871315f615240778af718f20c2470b8f1b1eea07447c643478b921aa48c2867b07f500ae00e836b20aa20ec90894450c5647748308f00803b20ec00e802b00a20cc48c2927910050516094874d066205120c1ca2908a5037e02f863f256d00ae41d832b07be0184a108331012a00748ee9061295e037c15a401d87be0cac41d801d19020184a108f27066202544f7816f211a1e04293802b03061fa486e90ab0e8a04dc32881ad810608920c1c83b003a320419583df00c25084793809524a64234293802b0f020cc40b789ef0b9214448ee88070d52253c8988469252616dc00a8019011a08941a38183035a0f62855c7e921ba1d14327864d2279320641d801d06560f7c8ee92d300c242aca108c80a69311a480c50aba84242aa969c01d065620ec030880328421e14640c2b3295e244a0fbcc791ed100761ef883b29a21d3427b87d526921d1431a833103ee00740ea83d900c20a1c9698a1f190153469a48635066207dc025801d03aa0f7c41d86a9025e018410887352842534430693b98aa2154c32b5349a6920cc482a53499076200c78082f126913c06a65806087bf087c1ef9555277131e663c8f0104c23b7263cc25f04ca3cba1efd55d0d6e5554354873107be20ec91380610cca508463c860c87bf0f7c1f084c100495576aaa832b1076200c0308331012a1724a108807056616c4a57852f09364182aaac73f09fa130c195883b10061d8c584955d153d2856aaa8a152aaa1522aaec57915f62c0c96b8925123a44bc586555986d62be22b7c5c10add555641d836d07b201842e492ab0f9a09eca484c8383b2320c38755538e9219143a654218b921f2c3bd880493df076c4f79421295d320e37c8025190531e60148c789a47174c691494f89ee253aaa8c9fb0e9153d62d886f1226d037e013801901bd182e28894f4855f182c3d082af0061553e5588aeb03722eaa157c2af0ec15526010801502c5544e76c94a2aa0b136c1f2847aa9db15dc2ef54e588c21bc2a68c5c920aa5484aa154cb8b9214e25f9c67f0e622fca76cc0171db151fe024815aa88f51e42db54458c6a4842735c0531cd546662f89198a52705bca3c9292a8871f3c3aa88329e5b009c79652b98b6a168c95c54418b965112a1ec577228150562c191569fe71aec71f80d309fa2a4c12c909911a23fca9f5d4ab28fd4b4e41d92d2a7cb1db4653513588c244d2821c4df20854bc641a8a2ea4d30e2c93452eba5d64bc40b153db967e0d6c5b4539da8ee2bb29cdc27f00ca12dc09591b087cf1c541f352bf8c3600fc1ed51b1816a041a8cdcab309be2ad28c5cab5220b2a8436e8aae9f4b2dc45ca81c515593e762e584a086c700d41b14deb8b8e43f2692c3170ad130c60e28b1892bf4c546ee48b9a54a057a459c7991402096a3cac7cf0fa2323c3ca434b9f8e0d2c7cf489983ae0764144488d8f9e1f44618879490fb00548d8434b86963caa437c6bb01a61282366c4df0d9a33d240cc2ff06710e0e9f286c482df005c8cd402f82de0e0c0178431866e2a9a017c383066e2064017843102de2acc427caa529362ada40cc32b07051e26a2085de886302541c1c3830b6a00bc5ad8b3116f62ddca4d8b47181e102e6358ae286f3070c523435783722b7a184c29f11310a860e18a4882df0a840b78b3a854305bc0c2802f0f9e16841bc8819176e2d943b7835f0542532c1598b51053e10c46c142a1854205bc40c8bb716ca00bc2da87b90612303c5a8430986be15f40b5829f0f360e4c922858d21c90a863e787c90f12183c017816f10322d941af8bb70afa1dbc4e889d50f722c8c0808ba10ba6532c5a8816b053e1e6c9f1924512d225ac2c68587117e2324150891111220d5c184840b0fba19dc49b8894836b06d452a481986f205bc576802f16ca2edc96085d786562d421bcc16f07062dda0e5c14716e905be0c2802f070616d40b78b7b16b62cc4a4d8b47181e19e20b7c16f0396532c0b78185122505be0b78579030a00bc3e787c90b6a16c42d08819038606e41bc884f0762175c0d981e323e21e2483d86330c4e18b42aa856702fa2ff40ad8a0112be128c43e886f107248e4107822490df1dbc4378b4516ce32b45af486fa936515c5a98b4b1692260426f87b6909f2b7ca4d8ae086f3))) (q (ReplayFast.packedGroup 6 0x257a0b4c16915da2edc5dd8b650f8a066c1ce90b71f8e2624870835503520e9c5a88cf3012906a65dd8b65073a3f1c0d48b231eba097c18a8efe82d305a4199801d1dda43bc5768bb716122d4435c948f122e471a199c16917722d945768bb706660eaca708fc707322c8a199cb5125821ef20b4c33302d219e2329d3d3156d0f165e08b2b0dba2ea20d4c3c51f8e1d4c5b6839516b105a60d48333176e2d945768bbb073a2acc0b4819b216e194c4c7540784be098ca0c41a9835243bc5a88b6500c20254198829f2aa90aae15585b68dcf501c373558f96322d6c1cd8b7e86675634576958f176e2eec5b2839d1f8e1f14ac883a706662d446798b3aab230cb41e2558f83522bb45db90ef16a20ccca4741a995da56340d48bb916ca2edc1968b5125820ccc59d558d95da25ee6358bb690f32dec3b692b683532bb433c8bb9172a2d945da8ab3033633d40b4897b10f20f641be81a8ab171714a2f495f92be388a863c8d1218d37be28e8fee84d709ac7894da1858e0c1a1fac51107e900466d08def058a0042ac4cf2b2b0f27ec7f55585826e4a92a68c39b29a15556a1082b31f3d468627991a12239346637084cb1a3130be1d98173185e39ecaaa557f8f3605acabf53f98f024fe2ac1c5dd19a108261048224ab03079c112557f870e0c1aa0cd4191fd54eb601793acaafb3d341618ea4a3b3172c35b905d287250fc8ec8808aad303c40124a75aad229d2371c1ff28161b8a9f3d30127cd2fee0148bfaa4c703742e39262aaf7445c0a78366aaf30b6445355779e9a3bcc12f8f20a61f4c3c4b4557589fa1adc3a34f278db23c9a467c8cf06a94f5606993d4a19f1aec06990cea0f341e48a0469189ae1974348522b851a48ac1c785eaaae7240c4bb550988c250cc8d747ab898e1eaa0c4c5c3031153561ca9508a4fb190ca6a467b8be249f21efc67b07bd0f9e30883e6a7a3170c9e851518ae245424a1c01d12850b8e1718daaaae300dc8b452bf88ea4afa654c039195155be30b9328942f160450b550380a6540a64ac4f3192930a62d28c28aadb1bbc37486f5004a1832a64c393299152ce2ed94b2a57b170c95e55098f7e5422856c561215924462be8910941f15d450754df83b2537a8e1c14723853d961bf8f6485df0bbc883556b86ce115a1fac0ad07e90be61b982f91bbd46862b187a1234155a61bf838714d54b8e1f692e2a7bf1e7c9ef55678772061aaafc8db2abb23fca90555984b6094c355823caaab0ecc8f554fb8dc253eaa73c6b709f254b4a735551914e0e22aa7c58102ae441c1c482df114d50ce2ec87a7286512d625a8568aa8b28043cc8256aa5b11941b983ed09f2053ca5c552188ba54821c4c17301c60e224bcc83512f134061dc8d008f2b05cc82241878f2a061a437c4fd10dd5486262918e942f055450b54f58b8e519c9a59520a78b1b749e250858e5245ec4ac8593210953c613c8710a9df37c464751d3829e05548e954d18dc254b498d53898dc214f4a784d47829e351a072c02501c949b604b8a3724da19bc9c454838b9645ba421c5a30b6a210aa39c59d0b56128a756c3b31d594c3e45f88c9261d511633793a4a6971b049a554158c5e114aa04c3b9280304040f193fd804a474a9f0c7f5108d4d8e2a9855526c54eee3d283b7106148c641787d1292120c6418923110654ed64bf86af21a94ea6241848f0b6d47ee010817123f54e2622c93fca6fb0edc33c5363aa1e20b2969c5fd25a5323e3828025191d30561bf8c1494eb29d41c08a68a61f0c0c12f834e982b0e1c60a52d38c061c2a967c6c3221d4a1e36e8cd4a4f30a3426f872ca4eb168c8ae52538d761d1a918c7c9108d45de2e9879b0cba133c85e840912d24f8447f92ce981f15f403a91768d231024607446788ce1a428e3c1e72a8a300e6018254a2631974846c57b225139ae3ce91c6946713bc82e925929e9205e40b86e11465338638d8f5498c71d3424d8e6b094122364468ce0981f0a3c9d44a158e2620f2047c08f17551e262df87bf06be1e22047cb9316c649e45d68c0f169e023c5ba837f175e15dc3cd81c714a606fc57580ef16420a344e78bb118c628542c6858b18f22ce4a118b0698f30dfc1ad829f24a60f4250aca150bbd318e3cd8925123a4c3a4e7c5770b7e1efc1ae83d111ba237c4718891123a24a43f087b50e42177a047d275011e2ec488f8b06811f023c607908c811f2ac4aa78c79181e2d3c93a9279175a52dc1d88bb10b7e2ebc3cd81c314a6023c50a8bca811f27344e7865d011e2e12607cc0f16ea42ac9188c63181e49d493c921122622c1a918ca53181e071c5ba4c63981e4a1a50ac4d31429303e196954f24f22eb493a90ef176227344e792d325a2303c07780f129de2c845cf8c63170a1b74204923126154b4e52981c325a549d693c8bad176649d45a7879d1196262c48e806116ea071c5298baf261f42f45c293f7160d49d693a832f15614b4e1968ab0a56f01845ba5293970a4c645cf528796ea07145585279a4ea2ac40308b75037e2bacaa59185160d49d60308c78a11b2d3c5d7949b2119494e9dd8352a2631b0c3e491b5076e05cc3d294010b96034c07180ef28c2303c38789ff0b6644c2908cc0f0b6a211c15b5131894653bc898408b9816022a8c2c4fd01a604bc0c89184a3d7078c8e951dd81aa) (q (ReplayFast.packedGroup 6 0x3514312873f0a02092499481cd03be18847e98fed272a25bc29294af0c4a457c9ae42499102429425b8feb21d656420c1cddd1eba3af410981690306388c0898a41149e092420f80a91fa6117c7ed8a8909be222452b956f0cde3f8a22fc41f088211ca124c169149e16f41098693149a13642ba8fdb0bbe1424491873f0d7223ec4488fe314b610ac23b41839eba377410981690492107c22f8fdb0352293c26384df14a2295c208866f0305117e75e8f5d08be11ce7f18c612ae109267ae8ddd042605a41248fdb0352562452642499bba117c48c8fe28427084c7118fe71eba23bc7ed8473291e2c0c3a6825b0442084c7118fe71eba23bc7ed84731606096ca47874d0c5609240878ddd006a031c432908f195207a433784011fa523be12488ef02563772477c4c30492043c1098e231fce3d740b480351276252c20f88ef1fa611047f187230c22037c543494b8426388c7f3920b237924ee7118035021e3f9c7ae8ebd04b61874a6b888910d2217405f8009014a01dc79581c51912197c38c8fea84933d741098e231fce09247ed81a908e6293a124c2491bba3d741098e231fce24ec12d93271fa6252c604493b849237741098e231fce2c0c23a93d31fa6142428192fd089509261098e231fce3d7401a8113238e293c5208fdb08ea506412c8fd3083e11047f187230c22037c52b8eff09e61d1403482792361084e1248213025a3f9c7ae8fdb0e4a05a4111874d172e026c26c8b8884270924023816901ba0364057821304a909267ae8fe71bba092467580511e5619dc68881291fb61c9449d8fe30c2210b4ad18a8784223bfa49dcfe71eba37741248ceb1e56014468881291fb61c9408782151dfe017c12f8a8f052e107c45288a110b6425403c80030b9d09266ee8fe702d23af450388891106217445182490252043c7ae8fe71fb65674392841f235909266ee8fe71eba3af4503888b1236222447680dd04aa02bc06c80531fa632a47ed82491fd6449c7f18723207a46fc2a18efe84933774503888b12362204852861d21d63bfc10c8fe3207a331a06dcebd1eba011c09682490156036a124c12d04923cac54391cb1fc6185c82b841f088633247e9893b1106494282bc26323963f8c38e85032a02129c7e99057276249428e5c73f2a39284639a91ca8d9318947ed866f0d92472c3418feb23ce1c7c508531f9e56501c13083151f8d459e4408009049242543208f2a98c3185c445891b19922a1eacf8fea92333af430b8f5d0a121cd47f5958f1fa640f4664893b1106073222fcebd1eba540c7e986230e7e142420f84c30d2602f499a9295145622042dd8c91214a425449188fb08fa567c22f8feb0c8243ac7958eff04ee3002109cfe71eba24647ed8725008e459c7958677150e107c1108fe30c22568c1094a8792323f6c54382210e992466630841f089a2462630c12d181356542844c0788de28aa543ca8709c23182547d09d2b123f4c01c931f1951284660384c7181124e65088a8e92333f9c7f186111eba1c8c02880ab0252036c1208f2b0cee568c77f85431fd61d14664863d04c6141449c84a71231568e12f863f0cc2246c44a540ba1d6502c93e559d9eba3f9c7ed87252b1204848d64cc78e2a331a95fc0bf09c20312544c03510d2217454480bea413217405f8a73801201e2109c2131dfd252e20f93d30c364afc476959d14e6252c7ed80a524123caaad0d56f1116246c6648feb0256567e39a92b2ab3b00fc08d8471240f481c0634a73807e29cc1ed5209889a4e6c7f183e71fd50a8e151885b199201e47f5805f24123bfaacdc41f1bba044c4778fe7007e0f8c7ed845308e2031c4328861211e42541ed85e32b323cac33792faab334c7410a8efe91df00fc23a88ef257d02a67118f5d022600fc75e81cd113a222400480a8ab2f073475e54e18c823faa988ce23007e3d7475e81cd111221a4a7093111fb5538608d94e1018d565628182210895564e71180351eba044c973cebd0c464b9c063520b9fb600d4089861b08ea031c432886b211e214ca37920b1fc63fac39c84b70a01564610c8efe951300246b3423982264cb47958685006a10ac30a8cc901be24ec77f88832ade3af41218238950f2a1c26f8a88950f2a3c2728a86ab1f18bc8e05589885a10a47f191611fa5538623984711fce54047e954158d8a53a4a0a548f88e61c945cb542b949a0f945295419817a3f9c12d847523794f4e23984751fb6110c7e951c788e6471a8f0d39b1fd5471e08a8a4ea37b42747e94d8592fa3612877c41f0a0533f68738a5299e712dc8f0495f963a2c7c2628b1a82d305a44af80ef164603c45d080e916ca3d748778b7707023f1c67983b7062a2eec77f86e119f933cea038f2b292227ec67950ef9eba0f641d883a91776501c370958892bf29547ae8117023a257a85cd0a5217142de349945e99fb097cac44cf38bf63fac1078c6584ce3bfa5e6d42b16fd25ee4bd8cfd16da0e2c5a2497b96b62dfc1cb8b468757168c2d083b907551d4e4bd8753162e0dfc58a497b96b62c641c98b46922f563c48b8381071e2db248bcb17070a2caa3ded03d1fc51d4e1c0838716891a363468b190522290a346c28f051a292a1d5d1bd10590e9e1e286d90db62c7a1ccc68d29210cce5e68c6509b631ba0b4caed02d225ea0d4c11b0242) (ReplayFast.packedGroup 6 0x1de0b482491fb603147ae807708d63af41098fe30532388c24b8ccf1fa509260b480c500ee1244711848b1fa600fc7ae846b2b2e485c44440c5818a05a610e8168818b3d7403b846b1d7a03147ed82131fc609247118299823600f44b3956e84933d7410980c50e9a3f9c7ed872502d2049c10a422d8cee097c91d8894842b048c52b4213844605a20d4c61d2982099c4a28949214a27cc6088001144d03167f38f5d1d7a01dc23581a91c46096c01e82131dfe08547f187232ade4ccc44486750cee21a47f58f2b018a02849114213807a3d7430e816900ee11ac513888111164254429948d0425085610d81688427530c8f08f2a83533f9c7ae8ebd0c3a05a403b846b091a3f4c02282231fc61c8c513888b10a60f9c3508feb0cee4e6c7954169835205a46ee8f5d00ee11ac10a8fdb024208b47118035018e219442d82131fc610b46b3805f150d08b66ee82151fb601dc24b824f1fa610a410f84531601085603b846b091612447e98e230072044c063886510c24324847909528de3f8c10a8eff00be43ac7f582491e56566412f85e703fd06a60b48ddd1eba01dc2358fe7045a388c01a8113018e2194430886b21924254429829903523caa14cc6772b323f8c391909e835311ac0d4958684931ce43228cf2835343ac1f381a88473073c99f9480845b3f9c7ae822d1fb61c941248239161509267ae8ddd045a3f6c0908fe70e4a01dc0698a570473084c3a6422d9fce05a46ee8f5d00ee11ac2468fd30c36087c7f18723207a1784a374213843e05a20d4ceff042a3f8a0b4cddd1eba01dc2358d431a8a3af401b81690352388cac981131fa6031c1ee848b0c5e219443088691fb627cc84a88a92ade4cd499c8fe30bc618847f6823904263fac33f86c70e6219143f48c891e56029498e822d1dfe0974a0381d717e61ddc190907126f1084e089871f265a084c79542398576122c7ed83dd1eba06a4711811308fe094c36182131fd619149a58759181a52ba109c71f26b20a5a0d4cebd08d6124424b8fdb1fa610a451541699bba3d7475e803700ee11ac7f38a27111221a40b493071c4505a603b846b1eba3f9c75e861d1bba00dc513888b10a6220c45181691fb61c9409086a1052e19cc33b825d046e3caa0b4c07708d63d747f38ebd0c3a377401b8a271116214ca618feb111223b42468fd307b651bc20f8fe302d204a491241698e261ce435086751fd5036e438814a80ef01dc10e8f5d00ee084c0b48d431a8a3af406d8fdb0472388c01e81a91fa60f7497e862f23ee54040268fe30afe107c21d86170e4e55bc997888911163fac434891b0cfe4afc8df866101423bfc31d81d7055218343d0934283533af401e81a908e24b9a11cd31500ed036e75e8f5d00ee084c06d8e230472107c2268fe30c2e568211cc0770426036c7118f5d2a023f4cacb931111061c4c39a88a31fd6045c14b821718c9060e077867880ef37740b48f5d00ee060c71182391fb6092414c8fe308a61c9c8e7857f112e02a4124841f022600d4109816908be2a2443288a910b646b214cc2391fb63d74109829912663fac38f8ddd00ee060c711933b04910a666ee80770306388c11c8fdb04923d740898035042618c40ea824308be566c79588611fa6029484a83dd239e19047f587310c8a4c4ca109050849342747e9847108522e0211ccddd1eba060c7118113006a01dc1098239083e09247f1829909fe4bec79580a5017e219442d82a300fa1854309818b1fa63fb41708e78853337747ae80770306388c0898a41022600d4109824308be3cac43080a5212a567ca704249883e130c71182130c6207547ae869302d2196439f844125f63f4c79580a5017e21944308869211e425445495990c8219cc2f18feb07d21914648892712ba1ca452b89db09ea1c2c383825d2ace0a640df8aee847337747ae81831c46044c01a821300ee18c484e8fd304923f8c81e86150546219422f8a111fd61c7411c445f848602fc0528f2a8493388c7ae82130e7e4bec2808f2b014a02fc43090950c8212dc7f5418380ee084c1278051231102a658184c7160901de6ee818300ee02a47ed841f1d7a3d740b482491fc61c9c30b810f006e55c432f888910ba46a2124c0a91eba084c0b48fdb083e3af401b866f0d9209247e983dd08be4cd40ef862105763fb417094af03b61d64333905124bd117e087888910ba01e402f95908493043c0e68a2b1112220c26f885d114646b2054c41f021e3d7475e8037042604a471180a91fa611047f186172ade0a8c4448865241101de0c1810f1bba3af403b8fdb0492388c22f8fe3085a55bc544888888bf388c0878f5d1d7a05a422f8b8115122c0426f8d7311522e24078829b25022b945c693a71715117e1098625021e00dc0b484d9099a139421489c5138e031c5818b91172e3f4c43288690d561ae4078866512de27cc45494bb17362b9c5cc8e7929320a6c5ce85bf1a05092603b8fdb1bba3d7410981692b122e0426f8d7317120924112874b0df2300498f8b1a849301dc7ed8ddd2b1205a45c084df17123d7475e8183021e084c3988feb0426563c7e98b01039a459c44e40778306043c6ee8ebd006e084c0948e2304923f8cab7888910d2217405f800900ee01e481e818b0c5e25bc73c42498426060c0948e231bba3d7475e80371a86)))) (q (q (ReplayFast.packedGroup 6 0xcc41bb8b4706d205049fb80f316fe2de45b880d716e505063df85bf12f62dfc5bc8a0916dd01c60388141176d233e0e28ab4918b466c55648c18b1a162c92e4355a39a5482038c355028201c442ac1c714b101c61aa814117862c3442a88c11cca16fc4f089dd06b2163c84f8b8b175e15d446289211246249449688ff11f623cc47288cf177a46140788b99174a0f9403848cf96d22c9c1c093b6918b15d42ef90af09b22ef48c28b98918305041aa80ef1cc921561aa81410b23071455b44599cba3dbc28e8f8a86ab54cc1aa406f89a61b74037435582822dea176ca9d038628fa16ccaa703722b820a0c335064e050458489970282415ca9983590576079c5918bb915662d445b287530afa1e6c0c48cdf06aa2ed4423828d20f23a9417682d90ed607847318f4d110e010415292cc86ab2c8c5a88b650f3606245d581b715da079c1ac80f108b22e845c38355128e2e521aac4090ba61efc3cd816b0afa0d542c888f1120254821aac3552abe0f421aac35518ba097c467952086ab230446290e110aa0d5413191d6932f54cc0a08b76928f13f406986bb0b8e095c46884a088b315fc22c47e189fa2f6a22cc09b146e19bc22c9580828305043f081c5066a2ae23f0c1412a662df234bc4e50cba2f2a2c7c2ed222d0506a99935f066a05022aac1730b02055c84f9371260237a488b92d8828354cc82b858f038a1f841bb8cdf154226644cb81410d2e2a920a0c381038a337c3df85bf0aee0d643cd894703121d8c55880f1155e0dcc49688e507a20bb40a04373a3264c34185caad1bbe2aaa0a0c79b070207144cb899919be15dc1468ab501e22abc1b98921124a22fc47f891d224619640a0855502ce37a41858fa504ce4aba0a0c8c906b2038c86581f904be0d541a78199053a0504ac04373a3264c3455683731555432e45f88ff06060c2c14e8547114e020c9ea939f1f491f8619a8aa68b1f54cc20583352a6626fc4dd8aff20ae2aa40e18a4b0b1e2d1c34bc3b729fe53344ff89fb108e033c0f993648b1f2bfc5ad8b1903ce0bb455481c314961efc3cd83590d2e4adc1c985770fc2432c5b7858f122303c45b9458f8b7e174498684cd0812248448888ff0b1e12b2865caa90386292c1ac809b06e608947d2866f0d9a2de23f0c2ff0b7e15dc0fc8c5d1182231445f8891125225a43f085df0a1e1a4c26187210cb22de41548746a13f16040ab95790711415e6e6905701de422e19a8cdea0af54cc5be953307720d6482b915d0b4616d417790f90f262d6c34b92b6a0af54cc0778f239512292a6e6c3351b9939c65bd8bb71ccb06fc5784e0da9b22dda6e6d5330cf1317e64884d317490ebe62f8ae680cf1bdc1d7889910721bdc91a83af2472061c2d080669b1f3c4433d870a9b0b0cdc51e4d678ee64ada688ce171a223e324a9c3e50b82254a692c25f2a75344623a8f749a071eec3e28b6a99d737ec6e682c51b49254e2048952999f43846674bdb86ee38fc84c90ce92fb0a3483c46978eda170c917897d0d2d029e5ed80a6902f1e5c40b4bcd979a2de2603cc0716f5333e3e28354999b1c0c92a4cc996b2439c5a74cc7a2820ca45a94c0796fe301c95b41418282020a654c65d169132261eb883e98db15ec8804ac7958e232c5614c658f8a53425e8c39d07362f42537c5f314dd30ee61d8117023a363a61dce0d022236da2f2c7c5283509be56383971585029e053826f1875029e2f280a697b3174c9e04acb95960be456440a7814e2f62630c28d15ed317e17c8ae498bb1e6c8a64c518d36562a627c3191a490fce1f991a087470e8c8ad49fd93fa36ec08c8d8a95ab1eec3cb8d8521952b4e5589563154d2a1667e8a84959f2b5456990e7159d31361c88ada988f170c9bb499f933e2c6a608cb27178a1b845d2499f971e2e2c5c6899f170930266238c51189a313c603c5c30eda15c4666475189be29ea0ffc75103fd2fce39a8bf280cf154c03340dda0a2037254bc939152d2ffe09391908dcb1c1401281d90dc9251662f8c6d18e6131463b48278bb6209c4a24bfb827a0ac2544ccdf15122aa25f9cfd51ba610ac7e44bd7a26e1d84828433398ba0cca581c25f04ca3c8a4a5c62512952a3e00f922c9513070c68f4a878982399420b9212929743544a540dd97f61ab406e4a6b853e29aa513d14912fd1a9e35f93b48d471d5483d45e38d46178c3534a07940e017c5014a118c22520433b919e938f0fb47394967815e0904845494b9af620aa4a2c5b701721c3a49dc05f018d24ce7a88429180d246e415946721a924663e492ba91df071c5bc48ed883e1422454c03717ae281a44bc5a32a49222e40388718b4246e2435c5a323b521a6a0481fc90cb01a48d847358e6a3f2c2168dd08e6b109c2148dd48dcb09f40c346e396fa1a360e28ab8818b1a3406246c982521d32363c87916f919867cc8eb3058639c2328c5dd29f918f6345865129e1179e3ea869e818f190c37140c380a2016425140038186000c06345e18ab216b44154477876a47e20f8c11d03e111ce0898e2088bf43241ee43e9a12a52f21f3c1231fad0f761338c1085332ffc14c43db8c7a190c77d4321974613345da43018cea0a8e30e9331140d0a6630e94c28493107c2004213885a185cab891871991040e087810282d3190c3728300818b295c592828b16f1) (q (ReplayFast.packedGroup 6 0x286c43b419d8fc2243209ac19d02692516262895286670ccc4a24a23821e2a2250ec0712969219613b8864942f01c487f46b380e21aca504c071297d27b603890cc85fb01c417e437180e20dc21bac07106e9273e24b958e933f17eca7a499d865e49b2036d26500d9266e50b952c90ef285ca7347e1943628ca334c51723f5182613a8a308bd745fc511458f89d2303a157c609055d0ebe03891dc86ef0d6c61940d782024ff2038c07101ae500a1b9c37d20fa1d4a1b7c56d0af22ac21b5c5eb19d1035e19a80d6864b13940e842ef8f361a5a06bc07106de5434038836b06de2bfa038c07117720cd406b80710d19035e0388b7d064a01c603880d71776035c17783af01ae2d9406b82ef06e60cd468f437381ae0d645db82ef16ee0e148738bab19d2262c461891d0f2e0ddc0388373156635fc32c80ef06e62acc4e989d703ce0c9c5a883bd18ba27fc0fc808d04490da635d80d309fa21aa177c36901ae2c22114c1bf15b1035e06b822905de15260df8ae08753505c57140d781ae0bbc11482f9838e292206bc2f90b1e01c417783c706e608a406b8b6306ee2d748c28b5f27ca2da217cc2ef0452276a177c22916b60da41148afc84df468c5ae422980e209bc17788f305de01c4198826f04520be41b989ce85f30bbc1378071139e01c4198826f0452035c2c78841178a2ecc5c787e127ca2e72177c33100e22dfc137c0710662210413782f90452035c19485bf037e0e143df835915be2874578879d131215dc4c283a9225109be137866905f20e1411483310f7e16fc1ac887700e2210406b81c70a920bbc52c8a470b4615dc934912922ba130c32c94c690ef071c67e8a588cd308a417c833101ae01c42c7837301de21041c287bf0b7e0d643f0899f0aea19a43cb90e7130a13645c94669964e2e640788c6517490be619884a5066208a4038866914960ca45bd85770f2e1efc2df8359168e25ec46589851312139c270889116de2dc4a2482f910f119a60388331108226fc4dd822901ae163c84f8b6f0fc24adc43c8ca716e10dce077854884df0ca4114c3310cf209bc038859b045209be1378cdf06623c8c137c26f070a16fc1ac81c5156e1e5c2bb8ad319d221dc4c7876312520dcc541426f80e20cc442080d704de2dec07787970af21efc2df83591632245c47c922109862624448945f0d2627b2137c0d700e20cc442087bf0b7e0d6456887970aee19a41378ac3158e26144c4898b0986224448e945f0d261d3432c91228cd30cc456885770f2e26744cd80d700e221042df835902fe03bc55f839b11f2488456784c31312263c448892928be1a4c3a6955314f6282456491930cd246845664a8381e22aba53dd30d01e22b324f6c9ed0e992876465919716a9265e55d81c314b9251e1c28bd08753130c32c8891216e1d32152c39707362af206bc0d717720ea403880d7177504d61528134875f38345db43a981ae2ed406b8b6507520ebc06b835916ee0e145db917321ce26245d5889105de31442e38b948dc7168c87d454986520bbc1de9274875f035c5b283a901ae2ddc5598bb50f760d641c28bb70afa439c6749529175626245c3889105f231445ca43a986d22c2406bc3af0752035c57981bf16f90ebe03880d7178e035c5df83af01ae2daa1d7c3a901ae0ebc5be8bc319d2263c49493bd13ca278c84f858f176254c45c643af81ae1b8c1d4c0d7064b0da458740d7864a0ca406b4325864a0ea455a81c516f10ea61928b6700e20c9450e80d70a9203bc078870d06d22c941d483af0736251ca6e9002928f01c464448cf81c655a404046cd932e290a192c0d70d9a0ca44ed832516b51b361d780d7119e0ca41ac87bb070a07142df8ab70f2e15dc97f86cd128d233e06b832901ae0c94467499782022942467caa900e20ebc3dd85bf06b215e43668c070cf2070c5bd8b7114961e5c17c80ef16de245c97f43af81ae01c411481c506522aea114c07116fe0da458840d781ae0ebc4678b67078e265c1148a7b16aa31ac56f4a7b8f7616fc1ac879d115e4bfc4c4889118a206fc6aa8ae715b24fdc572499793b62d143dd85bf06b21e74457838b25fe26244c881c7112223944cb945f0aee49a439283d09417071455249db838a2a9a4e7c1c714b9233e03883af16d9166e0e28aba875f01c406b859b075e233c5de89db13b206fc577838506b2439c0e38bad213e295a1d7c0d700e2166c03889cf070a16fc0df87bf06b22b7c578879d0aee439c97f86cd075e42aa4e7c38506b2071c4e78b55136226cc5238cc9038a427c55249cf870a0d642df81c70f7e07143ce88cb25fe26244488cbd28be251c4cb8577130a1c944e749979716163c52c4947878e0d6455b8aab1f4a0be456948f3837e2bd22cdc1c5066a2aea2aac2a1154d15262cd8aee81af035c2aa8369066a15222aac0d7094b102c5bd40d781ae12941b48afc894b2d6c06bc8f306622de406b87bf00e216fc1ac8b7f072e1e7446592ff1312263c4488929094a33d44cb8763128e28242c78a0b0aaa3022504c07106b22b445658ace932f16fc2ef857716f5251e1ac84eb18962a0c53d82f91509035e06b88f3968e0da457d40d781ae01c441e894706d20ef42df8b7f16f625ec5bc8b1911f2321c3938f6881af035c479894786622bfa479c3690283070c52540d780e2) (ReplayFast.packedGroup 6 0x88c10e874d07ae096a150c0610b8e0a8488f806701a60db423f86c328c2469c1d6806701a60db4361825b03d201842e3946101de0db406986c304b211fc4ff839907aa4aea1d6c337012a0cc419583ad078a0f645a8837915d90f661ab81b921122bd21e2cab3156e2ad43298abb26a22a721d6c30b16c90e8e23f92d101de07a494e42a180ce4fdc030884f0b8e034c19b809506620cac21882a109e204bc07880f3011a08741d1929d005e0f4c4168a8328f22a12150c32b075a15f419b809506620f641508d5501de0d7c6f1870d00ee0f4c8018c1122b60f121ecc32b075a0254198802f07b20f4c954882d105e1e4c368855517862efc5c68b5722ee2e9a2aac92b0afa20ec92281b916aa2bc4184840e87b30cac1d6809506620f641d88cc900ee0d7c2af443180c2171c033833107aa0f5c41e85db005e155407884f1243a10c22aac067107a0f5c1ea884f0afa4fdc19580250862130c2aa8bb917862efc5c68b57174e174432e879b02d610248fa8bca8aab0f541eb806700c220f421884c306564fdc1d68331005e213c2be80d3012a1554495883b0bbe1e2449186931122265ca2b8833177a154c2eb499793f60962495c35f0f7e16342df8cc916a22edc077879b02d60a7c67e90e48baf15f42eb883b96a224ac5db45d781a611fc2be85c70bbe1e244928693180e096c0f481b925a22bc22aacb871716526c5a44431866200bc03380d308fe04bc10e825b04a61ac436089fb28490eb65b28b69168a2d745b38b6b0f3616fc34b437996ca392c59d430b95c206e421841f380e2005c0f980cf2ab10a866aa8deb05422cec16acac516a10a866f581b915be2bd48448adc80cf019c2eb806706160cac1bc41b59f3e36ac73c4067861605ac0c282a105aa2d944eb89d300c20cc404a8bb70f3606d4033836d10761ae42e494b710064aac5dd87810f7243741cb924b0cca265a033c18516ca06d414f816b158a2d945dc87bf19ea2edc3cd851113ae0bfc1d88839005e019c416882f19fa1bd48728a8903324a6cac142d585fe0c2c150857900c20cc41d6836d10761ae42e48e2510064dbc95587630f02155416a49978e8a230c53d4555830a265c0e1905685ab1ee43b18b69136e0b545b643ad812a0c2c0c285551442070ca4d8a5886170a84427836d1c4a4b0c1b6883b0d72200c3b1806106620cdc55b85c90f0226642bb936f25562aec3dc82d5a1ba493c332923685430c2c19583ad012a0c2c0c282d505422d940da94b7158b42245dd42a186160b5404a832b0542070c0c28f2f03722974a5b8a3e86170b546c2832b00c20cdc55b8ab3154e2ad455285770f3613ac0de8a9d296e2aec1cb92410f8a2614a9487630b7a0c2a16ac331109e0cac16a83ad948e070c5a842d5909e0b545628bb685ab213c0b5832b159615f404a80610f36490c8308c0f075a070c5dc8bbb0ede4f8c922802f253225ac2dc88b7150a050c16a43ad8f360a7c1ea83d703c60ac40e18bb913ae274c67a92451f2a3d042e28cfd022e2e541d68e19002a4862607ccc90372303a565cacb16c9418652d8a55251e2922427c33106560cdc55c8ab31546213c553505794b24924523457d8af215f45db4f2f948e422451e4eb59f520d047974e5d82022e82725ce4b176d3896014801b03aa076423f80d90d7609526f5cabb153a2a8c552879d29a90e6e1d0839b1629340e2be8ea68db72da45538b6d162e2cbc5b3857d1a061b6c3b7924e9bc70e8458a839b16b1360e950928e95972b2c5244d55978e2d5c5a0908915712b2e5b48b6b168a2cbc5658b669a3f2d5c5a2835f16590e8668f839307422db268fcb17072e2caa67ecb5116460e4c5b24cf597722d941af8b3a99932bb45dc8b5116ca2cec9608bb6994316fc0e84c898b66168c24e824f093505162e4814499030bc4a0f4c599ed2378c0898e2498a3122c6404ac583862962176c4d309d629420dac2ed158a06d455942ed85da2bb2619ceb105863e523edc5c50fb525b64a8896c87472f241d18c0f15d90e8e1d18577037230ca1d1cbbb16a22acc5dc857d074530ce55d8aa507462ae2607cadf15de2bcc3cd876f0b7e241c2f68cab0986134c5728ae715d215fc20892e2921b17cc2fd890c9817034c604c4fd27b9301e27287b6854f19fc38341f584b609640fa82a697df13ac5f74ad7832204ba36cc6d915ad300e26193dc97fb4bcc3944a1b898e496a1f0d53d07c1042e2c0810b0d7251ec3bd956d0b924dbc8968a1b1236234412284a30a5e452a5edc501025d1f8619493e887c3160c3f084f90b8e0fb46ef83e1093a47b4aab9262957b01c48304a3782e64c042c080e32af628da1c4cabd07112f460b980f1004a026407180e927cd2b4e1ba884700ed1d46275875095a33fdc19e8f32959f135462c4acd9806096a565c4eb29252b26648906524dd2b1e2bb8ea6875b0eb48f54ac38252521a55fc7151ef52af62ee88a7056603c42fe875d0cd12a262e38a8510fa05bc0834a858aa61e7c5fe4a838a2237aa0d6c3b103c652dc0178c0b246a20e494d924725324a7c6c1879f01c64b549528eb520f6322c0d64a7b931651aa519c1e705f928c603892f8944f168c84b499b80e217cc0fa89538d6a3282486d06b28ea1a2c33f825484e70a3c139482784fa209a43bc835144d0f861f0899a8fc3))) (q (ReplayFast.packedGroup 6 0x9401848c7a2e6231c62e49a381e22d3239ac7351ba5096e12d801c9333251c60d8be6932f337c79149959896316c53f493982ee19e2155d17f0555236e01b8a068d73176428283791add180666b8cd90b6d0de630083790d72132c26a8c728d732a5c300ca910c02134c26b8a8c8c032a4454584eb18dd0de663b893909c231c21a3c8a701ad01fe35c801c8047018401189ba805b16fc2bb8ad48047008c4f189ad13a626d40df89a1132a0de44b689b11eca2772011c8db135a0d1c4e989dd1342071c4c980f1136a008c4f389c9038e264c2bb86070c0226543e28ce92252263c32c892923262714aba80ef0e21008e0ec802d003600a40eb81db004620d489692df136a26a403f829f2aed0de64f3837913b926561bf838513ce25b44d848db837e274a1a3c9b513ba274c1a389d30aee236c0ea81d713ce27643e28385225254a432c94f31381236e4ec89b513ba274c4d68d5706b615dc4b689b106fe0a7c0e3899301de26a414683d111b6134c07889c892db1e940eb81db076e05fc1914953a57200721b5c35b06d524be50c8a1292572104a57447f88fe007212ac255003924362f892da92170714551484b98d62bbc5728aeb1bea2b9a2f2c02501d227fc018830d114d0e962d08e4e873b00940ec9228872b20d43a6439197aa146c3af8808871b242c65a409f871e45ca012c0251346275c652809e86e30e3c8ca402580c2275c01289bf038e03c44ca4337851a44ea198cd110dfe2e4a196cdbf08563dba182c57520e90186030801c84b3096400e42a19d363a8c1638e3a847708ec5e78c170722304a11dc23b071a0e9211dcbdf071e2f7211ac29f06b61dcc51d930f20f108a62ed937e835b15dc65740a98f2e43a204ac39d0bca465a00ec095153e02a457f892f01522bfc00e895301de50ba054c01d12a602a456c81ad242a2c420d6c95301522b6404a801d06fa08ec5878b0906562bec1988af9035a2c2c5868235292502a61828095812a2b640548c4315fd02a657e809515b200741ca832c812b00741be8953134e26940778a2d15fa2bdc1c09304803b2c24586801d153e0cdc054401d81520cac57d879b0aee007458581b915b208d404a94b7161e0cc44838af8812b0074585823512a62c444b68a1e803b2c340548b0906562bec3cd857712a6007458785bf012a491457e4095812a02a65848b0d15fa08a457f895306e20a8457d81bf0f362b6405481c503122a7c58380f1109502a60df8ad9046a2c2c58780a912190a86a85832f153d02a64a98943284e02a211ac95309a654ba114caff038a24ac5878aff04522c44a9b8af9153e254c0df8ad901de2bf41b88235161a15dc150832f15f50a861ad8af705fe0a7c46d83d118c22c2c41a82a091b7236c47188c91252177c2c6858b06a524ae57f8229162254dc57c8a9f12a6269c4d281bf15b22bf48788b07145a0edc57d949b161908a61148afe921b265c4a94229845224344cc892b12d926664068a1f12a5265e50f822892db16fc8504953961229040e181c7153e0cdc57f432d865a2bea495c577161924363cb8b0c90972c144d284d5099a02a4520805b16010d9e1b3884a8df71bec3c444478876111c2b4482596ba0d6c59943f78b921e0441283f70c7121ee2e49372909f2de459e835b16cd20f6a438f91205a1c9c811483b98d62edc0df8b7a906f025c0fe481d8f563ddc7c087171f051eae3d587210e363e223d5cabf1ef11e26658871f0e4a409a37dc71d0e4e407a36dc5c902ee39ea354c76d0eea2cfa302c7bb0f5517e65998b3d22762cfa2ebc5790aea2aaa2afc4fd24a515562e38062886315e498443d98b7a2612072c0f301c90f56272944e87a7521485482b2878b17248e443b18b5a169c3249136875b16ec8e143a38c0a24321d0d0c704790e6e3908f54811302248e243799ffa515a1b6c4e726150d5e2d691370c9e19421a0cf4d06823c6a185c5bd24b50b662f981eb12a50b5614f835f1f3d0a962dd925a80cf13845f7406180ce0cac1988095066e018400e884f0afa0a940d680ef05aa355449582d91b0620ea16cc36d16a90b565b48b4516d62db41d0915a854b332416c8bc906ae526c2af406180c20e8a150d4071e5501861508067066e02541958061296e0a9455982d516c90a9618582a516aa2adc1b6d08917890a962bb92a1054a0db45a98b4b16b203bc2de84df0736495a1b6c57721122f045ce80ef2302378c49088bf24c10a969508577118a2ab455d85bd01de0a9492b430b96d22d145b38b5f16da15dc8c080ef124225b458b406180c217241b682a1066e0cc4195830b15662ed45b289d713a62d445768b952546066c1bc8395106e3bb48a18b2328421afc353887b0df62e82185c0610b920db41508337012a0cac18583ad17920f6441b87c9100a1d8c1ab81b90f362b9c6558aee875b2adc55a8aad154a2a742bb9181221a4a421d1c06700c2213c19b809506620cac2be83ad01de0e8c41e83b11aaa0d7c495883b078a378c1e981e305623ea46c186fc878b20f403b43b18db62daa1d1c32b012a019c03083c506620cdc42783ad005e0ec40f183a307ae20bc94f929925361e8c952927325dd0f164eb89e1136e26cca4d89e487470e8c0f180cf02b64b442fc86a8875b3324607881c8543019c15093d505421aec03384fd01a6) (q (ReplayFast.packedGroup 6 0x1c3471285bf0b9e2a8458f8b150af2134c93449c38fc238dc2df89c3121224848578e1901d2038c078870d1bfe36fc6f18b85204604ac56c4dbf89f6016c6df90229c331f844e18921038a16fc8578aab09f603c43868e19155d270e4a889c301e23c9c58f4e3796ee036c712c7e10b9e2c8a70cc4d3204537fe9fa8b83222e0cd40a19539166d27fe01d806106ea1e2401d806103ce2df41ef80768b9f0a347c840db81e21c3201dc7890076329406986c301b612743f0810f08d627fc6ff8e171f1a000c0528861212a173c12e870d074e3e426ffc10f051a386471a8003014a218484a86411bfe40ca70cc10f0e3219dc6ff8e37000602948d54dff81de1c324ffcf1b1e721c8c10f8f348d4b186c35240db80c22ddc0308b7f13fe12740308ca503aa036c5bd49ff8f8a2d6a06dc57716fe1f845e68b73233a134c4c6898f120624a464885df256e16244ff8cd516dd00ee07785cb0f121274087846b0d86034c652823f10061f843868cd711a21f2c43887cd2a220d4411e9099004e14643c28493074e38dc7f58fb71d1e000c099803b057e036a3c4c0610f1137ae6f18ba1099e2e1a6f1c4e509a62e0a6dfc4d3173d20763f092b716b62ddc5bf8b730b7632fa156c2ad07791e2624e88448df7207437d87230f1136162fd8463137d21be5a38b7f15522cc48448b5a8b8f195c306449d893a171c6398c4b2131127635d849d09fa087c3a3449d8da2038c07481d503d200c424e86ef10de078a663c7c516d121be069806110de116c07884fd06fa4f746258c5b198e166e2cd8bba998f331c5db8b8717421e5ca954cc79af6331c6c1c1c5155535ee0e28aae998f4c642c84c5b96ee2dec5b78b7326322dfa24ec6bb09fa12743a6822119f9127627e849d01de03c438880d3106a316c344c06106e9127607180e90d121a1c06542f1838a2c8a065c5dd2a3e075401880cb00b2127216dc2f105b6229a06fc6150856037a5e7cae7172a2f260df8b709783262c4618bf88fc301843f08b7893b30ecca0047e196ce276403888450fc22efc1ae80768fc32f045e48bb514ae27645b38bbd108a071455a8ce9131624742bb81bf15de1f843b18cc68fc301c451387e093b32ed40e28ab5065e2f245da81bf15de2ef459e8bc114ae27645a980ef179e262c48e8a3b175a21ee1de8a2c803b21ec00e48b3916600721e2c3c5003935be7a5801c8abf157c00e4d65a8ca007216cc2d900393226644801c83e707cc00e4d55a53a00721d1c3a300392c16582801c957b2af400e486f90de0072605cc0b0039042e085801c959b2b3400e4c5198a20072519ca3300393406978801c9337266c00e4a31946200721b4c36900392bee57d801c9233246400e48439086007267ed3d5003933d6aa2801c95232a4400e46a78d4e007266cd2cf0039335e95d801c99933c0400e4cb59f5a0072658d05500390ebe1d7801c995f461400e4ca5a79a007263bcff300392a2e545801c98e738fc00e4c71a2420072637d1d100393186a4b801c95272a4c00e4c5ba8a60072625d3f70039310ea11801c985f4dbc00e49e593ca00724ebc9d7003928be517801c87870f0c00e4005800a007260dd281003926964d2801c8d631ac400e46af8d5e0072126c24d0039093e127801c83d307a400e425184a20072125c24b00390906120801c848b091400e40d581aa0072123c2470039090e121801c847f08fc00e423384660072118c23100390336066801c83cf079c00e46ab8d56007235dc6bb0039095e12b801c8d831b0400e46bf8d7e00720f5c1eb00391ad635a801c84a7094c00e40c981920072067c0cf0039305ea20801c8d871b0c00e4c1582fe4562069c0d3003907d60fa801c9827011c0278dd7031639d2607c3b5227d2fe61c58dfe97df16dc858846897bf2f7c5f3c06116f12f7e5778bdd97ba0cd459e4bdd865e2ed45de857702e627645a98bc914ae038c0778b25182a2d9c11a8bad0b021e540c880e915b12f5e2b88234979f232c5b34bc9838e2ed2588cbad175e19745c2453785e20bcc29b4b0fa94e2d92586d48b1675280e523829f14910fa685283e883cb00dc0f24095833602520f2ca0303c908a6345860c804b009411443b1804a0ec21e2c025078907d601281f49617009487a4357804a0d5a584c0252aa12c1e0129146960b009490c4b01804a40fa57fc02525892bf60129144871300941c443f3804a0fca57dc02517ad037601280dc929700944a54a87804a2a1a43bc02510ed246e012891a95f3009496e4651804a194257bc02527f12b6601293e695ab00946174acb804a559a4cfc025133d2b160129508957f00946804a9f804a553a54bc02523a52a46012934a8d4f009435340cb804a032a546c02528612236012888c830f00940c34a2d804a28b23bbc0250eed2a2e01290c0810700940414979804a25e2544c02522c91e0e0128782950b00948ba4a83804a537a53dc02521592906012947c94430094a5c4a1f804a43da50cc02528a9284e01293c6940f00945fc49ff804a469a4f3c02521652796012934493c300946bd49d7804a35924aac02512a91f8e01287e2937f00948d749b7804a27fa4d9c025241926c601291368103009404049ad804a440a4d4c02521a9269e012906a8eb700943ad46ad804a1ab24d2c02520a11836012860c8063) (ReplayFast.packedGroup 6 0x272e75289cb1cc52b3e12881970b06160401d806110762fb45768ae715ca2bac8718af0951301c40bb817105620f665f28251049a00ec54481aa84a32b3c1288067049a01c403093e10cf2314c1ec803b06ea245c3fd8f69061a1c321ecc251159e01849f080670cf230c40388c530fc20a345548b7716fe2dec2be879706ea2d6c48b86c31d4e1f145b8872707b1314e01782b69863019c5f7c061164630c45504acf865e094603093e100c209443fd837495131fec0388bed24bd0946030825106e927960348c2c8e1b3a947c982c51e99094656781930322063c033824d04a201c4011803b00c236ac54489e518a60ef45f787530e1a31647d480f11405314e35786bf0d4e26a42b4864f15f51c363f0870d074e2fa676a8fb7058a40da544c03b00e245fc6958ce3058a361a280ca890a012f8e67283eb1abd2b3e0388a5f80c20ce24f2cd2d19ca0b146c4493980e204fc158406797da019a497c30f061a0a223a8d57d1cc5019e6ff806686f3018433c420d8f4a0c8a033c0670d1106ae4978eaf06f23ee2033ca5f00ce018401d824d03561fec3fa807100462b3c5f7828712721d42033c061007609340d58a5f0ff61fd40388023159e2fbc35f89e515f60834033928917d2195c2098be297df029c1df90051d860b147d44be9807609340338a5f0ff61fd4944807100462b3c35786bf0356091c0308be9134a2bec3d08219077e0a225f4c071004617f44d98be3a6b61422567c6bf29de1a9a325c6450c960a22540ca811d820b1c7544a81859e0b0c7d34a7f9cce39041628e7c94bf06ac1268071004601848bf8a7f05620acc013813f23aa1d7c3ff87f514c20efc52f4a7f8356298e030832f0cf129862ed86a70e0a2fba52fc0711b56521401d92a9014e22b68028ec3059e39fa0d5c1ab0d111fb67658e8505863eba300cecb204a0b3c7424379859e39b20d5c7f50d5e01fc3ff87ed0356019c030837901de04040388601007614147d78a03038e2d1c14f8b5a8e0f3fd475f82c51f4118062ee917f0562009c0d092c686f31afc03880230fea2b2c357807f0ff6091c1d9817f0ea2078c0808706835717740338247049a01c401186890ff601fc35f87f50d5e2b2c077810101ea14142348379035e06840d586010ea21c1e24985fd0e0e405a3a8c9e50d7e22b457d460196ca00ec0388b5105620a7c7d743798ffe1fb43fd803b00e2460c8bf85b70c0234a41628d6a80cf29fc0338b9514be019c3a88add17c60de403086bb176a13a426b8e5d14c650e45f44a5f80ce2f8c52a40678ea2071c53f8be3149e019c5f182ed17c61aec52b4067820229fc3a88add17c60de45408a5f2872019c5304a8194fe1d4456e8be30d76071c5304a7f8ea22b745f18a7f09c22a040808a3e950329fc26384e117c6294253fcbe314aa1d4456e84cb174204045764a7d89c21364526475180c20de45f18dbf14fa1d444ca4a7d94fa29fc2718bb494fb138426f8a808ea3314c53e94390ea2315253eca7d159e2a02629cbb518a650e453e4be398ae378c62b806108d637fc5da80ef01e62f8a6ffc0611b7f01fc1ba4c5780c2315c1ba4d1f96e62b745744c5786f201c401186c30fea1a9c62b80f3293d0de66df8d1f0df20de43f084eb17d703cc030810114cb28fc56e8a4a94bf297c27584e717d5297e52f84e514c936fe6df8de380c20dd43618b949b7f347c37c8dbf176a138c0798a549b7f347c37c837909be1f8268fc37917da2fc43448c5780fe1f825f8d49f172a13245d04bed8d861a221bcc6f717ca0de253eca7d18ae135c53f4a7d89d6134c53e4a6397e2135c5314be580c24f825f1cbed09922fc21bcc6f70e0a19fc2618be30d82347c199809b06f12f8e0388023050e061a5f0cbe317c2134c5f24d1f8d821afca0a833297e32fc456e8c5697db2fb456e8c5294c7298c56e8a7e991b2ef46358bde9817053c0184ba383d203925a6cf0f1d2e0b147794add837e51dc5db403b80e200ec59d49c389fe4f2201dc03b00e21eee0308b30807700ec0388b3e807700ec1e3837480771eec03889c316861e5c1ac81c7148a00ec59e922b01de2c4a01dc071038e29143dd80f1166e270c5a18577165e0e148cb87c500fe263c89489290cb2464c59a80d3007655d44ffc9fb04ad270e3dd857700e207140e38aa3148a03bc5978b1307020cbc596879b138620d403f8943166e302c59a85bd2326131c49081d111fe19643a293a50da2475c59949c38aee01c41ac8b3d051a0f4446f88e3123a24a46789181166635bc59a47bb837e01c456e42d581de173c24e81e70f76270c41183b706ea27fc25392d305662d3403b837507be347c5be82d516b52d361ba8b3d16622c4c3678c8c93ff12743dd85cf13860dd41db882303ce03bc07892d3174e2cdc5b08b4d05660b524e1c1e903aa26da409cb73163e0a345d147bb83d207544db80ef093a03c496985cf03ce00bc0f581e903aa20a441183b719b20acc07480e30062312c28b88a721761944293878c8f132ee49eb8b768b9f12743f085cf01e203bc1d345cf81de12743c480610b9e2dfc07887e116560a34a9345cf93fe12743f0878900c2173c5bb80f10e1a2dcc26987bb204615d427d8b6e8f7716fc3dd84d30bbe24844a889171025173e4ff87bb093a1f843c4806103aa270c0b9817f01e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18341198cbb8066095a37cc9991f1a3e4438b8f7e8cd32554191403385ea008c3f587fb0fe600cc3a4866902521d143328a1f28ce545a334c7f30ff600cc3a487eb20920bd476c954925da04e4094903929064ea42ee810480671fcc3fd87eb05ea008c37986ed143e057c976819302721bdc379832f006619a4143915d03f919a637b86f90de603bca2280a7077e35443344cb799ae1b0c4384cb38c42188c80642c199663b041608ea899670b2c15e8fa6993b32746cf8da30582367264ecc9d1b960b2c6e24c9d857a0b146ed4c9983aa076412a4a0985fa282415c45c38b86342a622c48d166530aeab68744984f1d8c517419f838e067a3e9c7e50fa5245648a8a4a9687269c6598b41935220aa0cfca5b033e297259fc59f2a312cf63cb82a4922b24542738c448337066c52e4b3b9fba23a47e64b3983aa18d40c34b338bb600bc1fa4b139ea236d47aa88e91dc12a6611b868b8d1619fc12a498594920d743c7c061149514fe1af8b5a878f45443b683cb229d0bb60328030833f0f1c4cb8335031200b452c419b94921f141958a5500760d640cd8a3f148e280c3ce88cb1a4e0e5c4c4898b132216342ca819f00c2438446188e514960d3c82794c90a7e151c1e88a43130a040436682ed264a51c20cdca49065600ec1ac819b1a4e291a054cd1b01510cae1958775865e265a250c5030e91032e0f38b130c6e018406587d50a22473c2d585150aae16742a6878f043e0874599926708ae359424584a10ab61e843ba8d7d196e32646ba81130e46295a2adca53175a0a4495b44a18faa211c69040cb8a2e144454c8071162601640b191cf049616ac2ce80670942110c2ad854d032e032c5894b378c2218fc1164a9995322cd6288851521a12a6610f8b130a22473c2d68c17043a2c4c28891cf0b5616749338d651626018428891cf0aae153422b84fb0916499c4238d791b02348464e8cbb0e46044c54c40cb8a22032c8e74b338aae153427d936a965b01844cb4b138aae153410e821f08a92a8e5bb8a5505222ed2065c0610b5a16ac2ce89970cf213ec07180e90195291626f84eb149d28e655984c7155d24ee133893a944f29f45c084e7149d28662e28bb892ef20a4a2e496385fa38f42fc494582ae551a489c1e31601217e215946f0072217a485c90b05da135c5d0490b85da2952135c26b1e9d1eee39f825a8f43062459845f983121eea210c4c722a902ee05d8c2b04a90e2634989448313309c3d08aa303122d0c50c8b2d165e232c6af8ce5084216d459b8b3f131e24a44c5891d031217e459e838916762864596803b078e15dc8a0884123261d8c8848b34831317e459e83891676357c50c8b2d004620d45a08b3f0f362cbc0e2818915462ce40b985812602244c822438996762cfc2bb83891abe2864596803b165e258c5a188cb131624748a08763144e3394485496394322cfc596879b07122cec6af85f9167a008c01d8943284e25e459b8b352942131c92d876300fe200a1c4ca19167e2cb43cd8b4112c60e2459c8189165d0e266af85f9167a05cc50c80230b0228dc98083891227053c58345f99432244c59d8a39148a17e426980f1166d17e66c28a39148a2cbc2e88d6b16260a3450c8b2d070e1b742fc911702862ccc59a85bd0a7a15048c98577167d150622e8921125a22fc47f88e512ee0f442a3854127fd2cce04c802309f6016c59c806f8ada16ec648806f1246196483193a08bf31b7459985f91b0f255c4b088ff12524a1c2c490ae8bf31c4c2fc4d85966e10862108b3a9ad703bc6afca451473071c59d4a19865e258e55187a1838a2cea1f9cc950a2215fc88e94330f420fcc50c89628a630fb46ef8a390a621dec231860c8843071c2104d2d811a26da695cb87175641fc5dc4c1583ae3052694c5f31b09339603093e899c7018490846bd864e4d9a11bc23704a9037e01c80de86d70e141b543f78d7a0fda3c8c4cf0f21332e0308c6a826301840984bd3808a4f2a114c1d717a505b60ec8228826b05b409a4c5783b61d64306499f8c0e267a562c5d915890dce1b9897a95f71afc57d4a87950e2be2421c061108526762c1899c874f0e9c3f04af78f922bda62ad141148d07d654581f4989b192449a4c3181aa2fb260ad4ab17a5106e306841b00612cae6ee8dfb0fb237da1c6c38d22e50d361a68c4d16552fb60f4825a8087480c0214be58d86127a5e9c0ab00d200c2544c55328b108a6322822894ff017c454499993321c7c39290329333408438c902292df1604031896f1bc9252e0bf8bfa928f3e3c78c826d1dd122b676d82671e7520de4d388328fff0ce40c882248e63177460a46058a4e1e2a1eccb7f16fa2dc45bb860516e50b0e39991b510810a86398873d1295019e6ff806684a301840fe423b847626644a3838115ba2f4a015c2a10056394c1628e6080570b0c015424d950229fa033c3d900c24f8403341d383a640ea123ce9917ca3942033c83704a2019c123824d0076018417289cb15121ffc4568e9917cb0b3c79f47ff941a14543ae806700c21ffa544c837141a1d7401d824d04a20b944e58067048e01846658e51115a1ffe186893906ea0ef43ff86c3296522b601d88ad04c20f3458c4a0d80e2328c50642e5a2be1d641728ca3036520de030867900c220dc5444acf8b021e2a544ca89159d) (q (ReplayFast.packedGroup 6 0x32b65b28bbb176e2e1c3e2908c8e0f1c1c091811f1b6d31061eb87f306e930f60568c3c91732ce445c4c3d8172095a61ac40f15e130365938b23163e4c6458d4bfb82724bb25f6c9a910652ce62c1857f02bd2cd61229467207129fe0bc81731171298657684df15cd28861eb89968a13141c9818508863b0c745fd4a1f96f62dbc95b8df516e122f641994752a2922ce0f1867890d316445db480780760d645bd8b7716b62d1c2bb879b053e1ed445e82d08ff7071c5d5469d8cea1a72207c03b15ea2bb467b8aea85f70bec19782fb0bea19ac10c83d7108a103c84d87f98cf2283435cc17f041919b60e28baa881f4eec33c42fb8c52189c312862b0bea00ec03883590cb20f5c19c866b0cda086411188470fee018c35c832517562eb45c28b4f256e2ebc17d857509ca42ac89181d101de25a42c6858b16c61d4c4648884864b00ec03886e50b7632341778325038e1fbc492891d056600ac14693ab081e29623f7c5bb192242bc6f5878781e22932192c2ef15ba2b7c572832515e10bbe5a38b7b05de2dba372cb51176a061401d807106b22ddc5db8773147625ac45b82b3161e00ac7788dcb05a63ecc1488a7e8d7300ec0a186a70dca1ae45a88b77176e1dcc3c346b980760d6435c920517162dec272917d15ba071c5cc881d14b244d40778701974a2da44708b268dcb050c35380711db217cc5d58b85169e4adc5d782fb09ca42ac0e880ef294208f465846b996aa50a45a446a780762ed45a98bbd240a2eb2302c03b0c960bec69087731a3514b6594828d177d12ee0678bec8837106c73482c91d55106e15f82bd1c850e7e17f88ea86cf0cbc67c8a3c85f72eacaa592b684fb02d40558256820b00cc17a878b0a5a00bc28885db001609f417d8259015a013c01182550c6a084435181050672053ca36803085f700cc17a878b0a223034939802f0c0a176c011862d13520bec1da83390322063c0a781550ad20d9c0358155029e14b4288803108ca02cc2db4367a4e6008c31689a923e2497c9aa82a11616114c8f942fb85ea00cc011862d2592510c1cf818684fb0bd4017827d0c5a00cc939802313520bec9648367073f1ccc423436784f6510a17dc6e5105509f601982f5005e1e2c28886050bb6008c13e8635042201543518231020a0ce40c7814f0ad201ac018427d80660bd4017878b0a5a1814005802317aa0bec13e938706720554434427d97aa08c401982f50f1614b430285db0016008c37b827d04f222cc1cf83390ffe063c0a78c8b06ce414a1cfc95504190bee118802f0046096c45980d305f61e949c383b512aa0e7a17dc511005e176c01183390322063c0a780ef15b2069407f80bb0b6d02e605c9080820b0ed450989550eb20832019c033106a1fbc17a800b05f6057c197810504aa0bd4788827707561ffc31392ea820b00cc17a82fb02be064c0c780231e22552476c88350fe21fbc3e485db001618d459a805525d6058ca048569027216dc20d84bb020a034c234441b84b20eae13d827f10610bee01987f10fde0bd401185db001614443c085270ef62bdc4598339031e053c1d5821105f6096411982311352106a17dc2f500462bdc19c814f0f021dec6478511106a176c17d8d69051200c4834946c8757176c011825504b602bc1198031135251b2019c2f50f92303c005876319ae00cc403852d07563c4438086b90c4e4a5c35380768d734bac372897e8d4f1e8435386b90ff230fa35cc6b9168d1fe65b48c3d188232b461a470185ea002c3e48033100e14b478882550c6a2ce4975828712fd1ae695b8ae31a0e2dea353d3db06b631ac57040338f92002c66b82f500461fe431686a71596323c380908728423b64a898a6080171a243f987fb0fd60bd40118061001600cc3c0877b1482199410f8a1f046632ea019c00b00c2342c34487fd0fe61fac17a815f1db23c440c8832f00661ae40fe8cfd01e611a2019c32f032200cc00580611a161a243f987fb01de0dcc0cd8c3b050e09ec3a2821f197500ce00580610d12091401946b9aa26029c1df8d511a9e16da005c0610d121ff43f987fb05ea008c3b1800b047e09141198a210a5e1e04293877b0c1a1ae419781838306265a35cc2070a22008c19c87ff031e053c0aa89b30c920394a2686b89443057c19781431442192c6908d1b2a962eaa690c855176d346e3c38b5117c7071c5234787807628ec902896b0f0e2d92325c03b168e2dec5bb9205256d002e0308bd50d121ff43f987fb0fd60bd4005815f065e192c0278abf80aa095a325c1430c96288607788e99076207601d8aed15d62bc49028ade8c97058c09c94890076008c0fe85dd281216dc3f0810108b620740cd81c705222c3c7a6400b80c21a243fe87fb05ea008c2938cf51a36053c00580f501ca07f2005c0610a4e1a243fd87fd19ea346c0a787f305ea008c018800b157e03ac0fe400b80c2149c34487fb0ffa33d468d814f05ea008c018820501fe0cbc0c781910ef61e0429785110a321fcc12e87e1144237ac3258225049603942838e2f1e0a002c80e88e92015192e9ae86710bba0efc3254a2185ea008c01880ff065e018434487f301d649dc510850525ca087ca36846b17c5346e03082f5067251e4756867899771a243fd8cba9a171a2477687f30ff60bd40118d39252e191c3cf8627043e) (ReplayFast.packedGroup 6 0x24b447d88e52aca1082205cadd00e2008c1ac8c0711be0f4414680e515b50bbe1be803b06b20bbc2058add191a2bc45768aeb0aee1dcc2dd832f15be1e6c83c925b0e4e31a2205cb7b08160bbe42281a702e60edc5ef854116ee4adc32585bb028634d41774541834e2f7c42283b70772426c1be93e100760d643298541168a2d945b18b170aee1dcc4be465380220d645db8baf164e16ec2b6828d07a2238c76f86fa8a8300ec42283b7034e2f7c1dc909b06fa4f8400883590ca61c1c5a78b150ee60a349df86fb09861502383c03b053e0df442283b9076e194c2bb81a717be426c9f0801106b21bec26185412246074446089688ca700ec5918b5117ae2eaa2a0c1a717be197401d8541169e2d244d78c668a8315dc0d38bdf0cba00ec2a08b11046a2c6a2a0c79b0aee174401d81a717be00444f791171ade050ca5092050bbe2c845c98c35173e1b742a044b982aa053c0388023160d083642387e70fe621141e4851100e22aa456e8a9d041a3794aa192a502de29fc02b813909720ce2106c0111552211455a8ab3038e28f45538add153a15fc3298707041a1dd60778aa08e0f2b7454e80710a730edc19c44b98b6e01c401187a5236a3ab432884b928a10fe60e28b6485ef211c38383b701de1f5428c8011038a34ac591865d041b0e041468f6083731a2441a87f700e2008c5bb8b79041a14e46f2857f16de36440dc8901124a2b8c4cb8305215e3e942c483f901e250245b99287163108363448b770fea00443ba8b47041a06e4571420d80e205bc01791b5076e05fc17b820d0422080c3878257009e250217bc07102760c3c17b947f04491dd603888188e0f14642fb86a18d121f5401d837f0f3607149308bb513ee34aa302c071067117de0e28b508bd707145db45d7a5da04e481c930327d5119e0aa8c0a863b186c23a86a105f7424c0014263915a098c12f8f0a85c745fc2ed88bd0b6e09ec468416da6d22f6a008c3d7002205b417182fb061a287449c8689106a33941df42fb85c605b439e87370022087c1eb80710cb21a243fb87e7106a0bec19c89390432339418e846705110bee038917f05f6119c2ee8c3d01de2344155823c897b1de41a74467844e0d6404a8add15ea2bb45788ae10aee44aa04acb7f16f62d6c04a8ae2864b2b5c29a42fb84ae24bc17d831d90762bd45768af115b62b1c57042fb819e01c401189b685c70b8c17d801107ae1dd4038894b127206ca171c2fb05c605b400883d70cb20df41868689106a066c1de8cbb19590bee1eb81fc85c719bc0b6c01107ae0bec0388845005e05b445e830d1946287418e82e30bfa34d4338416d80e200441eb884722fe1fdc422802f079219142f5816d0e160c9425e85b6864b0bec322867100220f5c1e488470fee01c42f5816d0e16104410f93e1108a00bc8bf8c3d027e24e40d285f701e2265a0b6c21f07ae4f8442387f700e22114017801122fe0f2461e816d027e24e40d2832f01de265a0b6c3d7108a087c9f088470fee01c4017801122fe0f2461e909b1f4627fc03880d303fa252c0d9401185f60f5c008884500e20c9401788e108ce0cbc10c816d0bae069c5ef8173108e1fdc1e493e11882087c011803b018a1d4c01581430326181473d8511029e018c61e935d088241c4018882101fa242c7af45d78772175a0b6c2fb08ce00441eb884500e20c9419788470fee4f843838c41043e008c01d8645213653bc0b6867104ae160c57e86050ea62a0257ecddf166523861eb832503f91fe61488c8c8baf01c40118831051208cc4d44011864a0f5c0fe85dd0e7a1cdc3a183250e0e310410f83d705f6175c42087f70fce066c03880230076088c332860d002200ac4fe87f9209202b2008c123023a00423fcc03b00562cd44fe446794420c9638383d700e2119c4228325067208643fc46b9876e1ae23fcd37d0ff10c961eb8467079221149f0821f05f601c41928193031e23843388a6f26ba191c28890491db2095c1d5823c91c30f5c2338847064a0cbc0c787f71882196447084a5028601c40118afd0c9523860a188470fee01c40118add191a1b9407780f118962bf45f8870180760d643808d0b16ca2e844708b229a17528463381d1169d2bf60718e7b029e2bf2372c81d15da2b7c5788ddf14c22b9c2de81d0864b0f5c2338847188214d49f08707043e00ec32c8219065e088c0158c35064a1b942dd8c8d222e1294634cadd051a2b7c5788adb03a203cc2698d1e986b2eb45d592b7051a42ac3b0c0ef1641119e1eb84670baf20d41ba44678e7a1cdc3a1870707ae0bec42087e708ce19e417d83d718821c1c3a187370e7a21043f384670cb219bc2eb8535094a2b745708af115ea1f14634955a8baf21043fb814315ae034c4b784a515ba30d2233c66f00e2008c32c876104461994306812f048a034c23380ef122e32b42eb8fa511d22dec58c8b5b1d4e2dfa474c5d71ae64b5c0e2892115762adc9198aa68ec301c4011832f27ba03a467281a113ad1c1e620821f07ae0bec03880230cb2180c6f88841108a1fdc3f387430ec2154c3bb82230cde23a43834d078ee62eaa67bcbaf25262eca474c071067233dc1df80a700e20ce401d824d15022b5c069896f11d133de0118ce50f2a03a409c89d727b91c1e0fe819b06e632b401d8707077a32ee08081c718b5))) (q (ReplayFast.packedGroup 6 0x32342bb81cb00c60cbc5a38807053e19741688b6f11760fb4494918116e1072e5bd8b7700764adc90293ec8393051c3fa825707ae1fcc00880711552072441a8b7b16f206e40af85d51d15072645783d715522d6c5bb87f70fe600ec038886f16fe2dec4228797075a4adc1fd81c92996550ca3c8b391d5a2dbc48b9197131e24a41828b7118e6265a0e4c7f70fe60f5c5bb803b15522dec5bf8797075a4adc1fd884516b61f14038886f02fe008c106941f16e24274a3c83f31d5a2dcc48b94cf1631051e3fa825707ae1fdc3f9803b028607240a381cb283e08363f983d716f62aa40dc89970b9e0ea20a3c03b00e20834586814704d32a9c56e8a9d0a320dbc1eb803b00e22adc0548abb106a0ce410881e90e15083656e814307ae1fdc3f9826915622a74a0f85eb041909a63f987f702860f5c134866d15ba507c0e28aed0bd712744cb42698fe61fdc0a1826915ba0f5c3f388450cda507c17b8bb715e2071c1db880f14b10bde1eb88450fe61fdc17d826915ba1f9ca0f82f715de2ed41db81c3101e295a17bc3d7108a2b743f981c515da070417b8a5484d30f5c3fb87f304d220d42f183f90fe617dc35085ea8bc720d41eb87f7041a2ac2134c26905f7276c5b242698b3609a4169ca0b16a109a601d9089132e19e455885cf283d07260e481430fea095c1eb87f300760d6429a8269106a0cbc1698add05f62d3c5b18bb30ff62bac69384598336066467242fb8fea095c0e48269106a0cbc01d82fb16ca2edc5dd90d916a10bee19783d70fea095c0e48269106a1fcc0a1853505a62b74008856d0b76071c0cd8931213231cc17d8bc516aa2bc45cc80f11ae6331c93442fb906a00ec0e3819b0b764a843b98c0324b50b4e01d8b7b256e1dcc4bd8b7f16ee2d6c5a3932128790b1e17d85e284d30cbc3f981430a6a07741eb803b06b211641348b7b16b617545a38a3b053e25ac45b82d284d300ec1eb8add10fe09a45b282c715c121fe56e803b07ae2d4456f82c786a603bc3a982c684d32b741eb884506fe0b1c0198268858f05cc1eb8143191a21143f985350fea1fdc0088d3521320b1c84d881912ca1bea163c03b22ba24e4163445987ae1fcc29a803b175e2d3c5d692b717562d8c1bf90ab06a6445c077858717090b1e0a18d4d0e463d9c1638f42839322b446081730fe6050c29a87f504ae0f5c008803b03923e047c585d510c211645d78bab16c6071c1b58a531766445c41a8b1090c334d484c45d590c200ea0e4c7f3028614d41eb803b03921754430cd6716f517560e487f3028614d401d83cd0baa21840cd81c71a0e2eda430c3d7007620d4551832f06a517563f981430a6a1fd488b90990baa20d440c8def186917563f981430a6a445c84c803b058e0f5c3fa80710046004443081e31fde3fe446785d51bc121862e791172132219c18688611e3d219e0118ce5077a06845d1486181de0c3418a8fab1a4a3bba0e4c1a7030a0f5c3fa87f31e6e38cc0528117127e2184433909510fe19040e49031079a400484d88230e764f740cd48c18fe6050c456853507ae1fd401d877903fa20ec5718aed15c22bc42b687731f160f34800881915ea4c8490748ad87ae22b433c48af87ae19e2456c7f504ae050c1eb807100460ce40f48997110b038c2f2470b80e2008c42294ff0d7250240388023141a17f4301830d12261c2a40cc3d7106a0bba407c2d528ea173a019c03b15ba2b7c0198af08ef32bac56e8b748e0f2b9456e8b6e8dcb31ac572469799a21d1a331c71d1ffd1756215851d170915060e38b5a8a6315fc29883ed0cc6518a0ddc1bb16d2162c5b688af131a240c4c5891d05fe25ec2c48d3116c621145b288410aee16f4a1e912916be1d8c32c86b71bbe2d740e38a49037e13f457087470da233542a041bb96ca071c52481bf15c206ec0778b1683772da44ed82ff0baa29240dd8ae116ca0d4c2df883516d517560198b6505760e1c12e80230b7e16f42dd8b6b16be2d8c41a805b17ba2d742c3c79b19e21a5c4b4858d0b16162446488ff02ce2c5c943854181e22d820b3c35b110900ce3cd85d5106a4e742bb81bf15de150457284e519e21a5c4b485870b1216f42dd88ff15ce2bac2c086e515b603cc574840921ae12e40b383e3208a00ccaa146e5a50e329457445418baa20d49ce81bf15de15dc3cd82bb005e008c04c85830ca62b6c1c386e515d6172402d854114c22b9c2de91811956074449187630cb223ecaa1880922ae0f8c349842115d11b960df879b0ee632ac6258ae68ca71e6c0798ae909a6194c4d58aea8ca7134c2c185770f360aec011805b15ce16f48c08cab08ba074449089230ec623fc47d954307c6108438a84ae8bab17546658af28bab3d949d38ae086a7069c5ef81c714b2291c3cd85d50ca62934678869712d216342c588c91492280c1ad83528ca7069c5ef8847108a071c52385d514b215dc15d802302e6160c3298d351492050c1ad920514a61724aa18e7b0ec6502406290788ca715dc15d802302e6291c2ea8d351492050c02b835b240a502452980c507da0f444078a4e8bab0dfc52444b98cba15ec9f742ef908e1fcc177853509720bbc1be84a50a83211c3fb87f300c60f8c29a8143065e05540a7858100220d6456e8c8d15e22bb42bb840b15ca27bc2ea86e51a3e2b9c2de91811246) (q (ReplayFast.packedGroup 6 0xe6e71a87231c6108be8098723201d03067c68e171eea3c6c01f80a5045e11d4060436f8b4655321b4c19118750c966118c1d184245f460f43038ef61e0430642ef8e86141a171c2e30e4a0e6a171cfd50e463d4a168cf571fba1c747f242a580d24d1a137c7210e4e3d5a134c16f0aaa3b62126cf63049a1c8c38c8ffa849b198c7fc420d80e2008c280812e8413176425a4205847a1c3c94541c98cee568a0ddc5570a2a171a0dcc1c50b362a845578e6b1549050640f93a28107131c2668bcf1ade1c1a008c0110d1100ce0a08aa880572d941c08b2280230f5c00884a5005600441eb8add15da071c33c832f05a100ae00883d70cf20044019822707ae0d6404a80110066091411383d70fe600ec1ac8add03922b8457a838515e215dc18181990152066c26183250ef100461eb8033044e00ac041824d037225ec038802300760d64104801116da2d645e2829f06060d3c0cd88cd145a247451d8bb2802300ac10687e104120f5c0198227010609340e48245047e1fcc008803b040a2d140dd879d0606066c07780f1184a2c5c1378b60849b25ec01d835916b62d1c5bf829f097a232a106c3d700561c4c422420987ae020c30241b987ae00cc0158083012309ec1de408381220c5401980910766234411f83d70fce1fdc008832f0105066667481ad1312163466740838bba01c4112830d0106012486f9446810701c401188a7132e038c0414091812200cc4fd802b07ae1fd40388023002203bca00899703361b6c422874709860c0c0cc4091807600ac1eb89170fe600cc11f85dd0fce01c40bf81b30b661fdc05a823d055609340f1832f07ae00ac4228917006609143fb87f300e2265c45c80f106d2316c7d2859b11d209a4606402b80661f9c0408835006608fc1eb87e70fee1fcc0388023002200ec19c80910ea627ec0dc8819018a00ac30487fe805700ec038802b12720b8a0dcc8bd25aa1ffc1264091a81204040778091028f2194112408193f646d2019c3d7006612940a3832f010106665bf8b7b16ee4adc2ea8b3c828f00cc1eb81b914962d6c5bb8081028e1fdc3f98071004600ec5a3829f033220d45bd8c8d0f3613ac10480630a6a16040aa8c451b5650240628f4684132ddc95b85d5054906665a38b5b16ee00ec1ac8b7f12f6349c465879d033216342ca898d22ba240c1de810116e61354256853b24ad06e61eb803316b602040388023028e033c4db881916fe1f141be80d316e206e45bb40818066051c1eb80710046265c33c80cf01a626dc1be808116ee2d6c5bf8b710f8a06e60778b19299e2442040c3d715521fcc01d83b716f62d1c3cd8b7703720eb495b403387ae00cc4cb814700e200cc040820d04960f5c3fa87e70fee0044422867901a6032401182ef13ae020c104420d81020f5c03880231442033c33c83b7136d020603883d7067100ce0a383d700e2008c040832f041a206401980cf136d083641a83d70076083452a835314c9083641a8add07ae1fe463e803b07ae20d464687f70fe601c41ac83531a422d945a8879b06fe0f4446f891d147642f45d58b870b022bf2040c147041a0cbc0404303838e0722040cadd15ea07241b7824b07ae01c40118011010108360e48add028e092c1eb8071004600441068ae1065e071c0cd808199ca032406781a1136e275c0409375077908360a3832f04190bbe2ee8517034204a434b420d870a072456e824b07ae004401d820d15be0a7c46581fd1316263c06988c312522f3c181830503f21c1c04c8224841b072412583d70fe60044102c20d00e2008c01d8b550aee02a40e38b4f033614d451680e308ce1ffc10283bc841b00ec1ac8d27038e11620e4c7f3176e2eec5b2838515ba2bb4038802300760d648cb898b123a34c45d58535065e2c3c5a894c9152e2c8a0a3c3d70fea1fdc3f98071004600ec12b81c915ba08340a38b6517762bb41c285e3176e0dac8cb898b123a34c45d58535029e0fec54b8b2305160bbc0cd45e387ae2b74576899701de173c5918b9504d32b745768bbb07ae2d9442280f1174231944e18b86828f08340e481470fea095c1eb8269108a265c2f186790b3607147d280f101de2a9c55b85bd1472245c0d645e395ba12740e28a9c881f15e42bb8ab68753214c44a426995ba0f5c3fb87f3108a09a41b783a9081e018c31b8c09184a25ba207c91700762b7420780f1184a025c09784c318ce33da1d4c3a901de103a1d4c071004614d40a783fb01c909a656e807100462bc41348baf0a6a053c1fd82ef06df071c0cd42ef945a0cbc07283bc84d32b7457881c70336173c6128b9922fa2e2a106c1c9028e1fd412b820d05de0cbc3fa8257028e072410681c504d2178a177c2ef10d20b4c01d9205038a178a177c83505de071c16842ef87ae01c4011803b06a60bbc17bc1e9136d0b461eb803314c9083641a8add03ba0f5c038802300760d645b28bb715da08345878b5105a20dfc3cd88b5116e22fc46e896b209a0f4451d8ab315462eac1778a2c841b20d45da8bb70fea1fcc008803b00e20cbc10685190ee6057c745420d95662b7457683b702fe2edc41a87f70fe601c45d583fb12820bda0e4c1470fea095c0e483d703ba08345bf8845065e2dec5ad803b06b20dcc5a39197053e44544c4420d87ae2d6c5bb87f70fe600ec1ac883516f6) (ReplayFast.packedGroup 6 0x20c00580f100ce012404880710046004401d88290f462cfc30681eb0396089409489b30cd60ccc94441ab812201c401180110ffa3c442db81ab08d21e7c4d490d1196106ae41594b319fa51420cdc09100e24bb455f816282ef0184038833902e6008c6ad9301160d020e0308679002201840338e712b1a15dc0cc81770d122b840d5800b0092020c0cd92d715de33f45e741ab95c624844928951123a33a457a947b065e1d8c8a08ade83370cbc02481771ab6160404886890b92019c00580611ce2066467a8ae100762b8cac6801100e22b7ca52829f06fe3ea420583bb0ca62b92041cd5b0b0201c4261819b02aa130c030958d00e2008c04193b31a3e03b4018419b804647944eb812e82ef01841bc837500e20664030803b1ce256342bb8aeb15c62b840548af5005e01240088177103a2b7c0a1837f046a477c56d882b050e20b20bbc0710332018401d8e712b1a15dc5758ae315c202a457a802f0ee616ec00580490022303c9c086d102ee347c0cd8bcf19fa363c66c419b898e14f492d417783322bac0308ae32b1a39c401d857715c202a457a80110f4a05dc0058ca512862b9c577884b09be160c27a8d6d21890666030883a8217475c8e68304818b056c2aa81628017002c0e5810b00c2265c0fe8a59149629542bb8a490022066ca668a4706fe00ec501868900ce0124038802303d207ac10f9409148608d4529858128f61deca5285c7018a3d32085c0490022042c08b81111b85042e00580490022364c08e8e1680db15045b2400b80c2092c5968049002200ec0fe81730016065c03682e5114e042c0cc80d5035e08a49c79363151225ea0ccc10b00c2092c0058011007607f40248b2d00da0b943a8876302e6065c2c18581035e004401d938f079a4adc5b88b6f194e2dda085c0610496002c00881fd00922cb403680671a92177434487eb0ffa30f40388173032e160478891df0366406408594b308d20404a9a410b80c2092c59681fd02e606cc1be800b002200ec024806d05ca1d4445386890ffa1fac0cb85830b0215ac6a485dd00e2008c06a90fd2752035c3f68123122a29645248a5314860d9c11a8a4680db01841258b2d001607f40b980670d12004401d807106de06ac0d994b119463cb43af8cd880171a241258049002200ec038800b2a2e336401787cb0336146c386811d19d5002e596819300c2019c82481fd0bba1a243f5824b0ffa30f4038800b0bae018412581fd0016019c82485dd0d121fac3fe8c3d207211ac00885190a5e0fdc036810b122e3b0c1f58ff0821714bc0308067209207f42ee86890fd6092c3fe8c3d20722cb48ae85b30936130c0388023009e002c4898c1517aa1d8c0488011299a246c08587ff0da219640cc85d503ee290a0ccc06103322dec2f187af11de25c406291128333004401d81c716462d941848b5080db1a243bd806100ce41240fe85dd0fd6092c3fe8c3d20720fdc0388023165a119c0058173012200440cc94cd1236042c4bb806d0ad2239c8f487fe83332cb40309534809301840cc81270092265a106c04701560bb2024c1950332083402491e503fa01c401182e5114e2c1498a420d833208740248011007606ac10681fd141a1d7c98a8cd90d1108fe0f1933c841b049c0cc4049833206440388061067219e40c88851026e057c02494791d5a25040938bff063244748d94199812208740cc41cb812206660338256812b019c0488011206a3cfc71c80952029060e033809100223a347008e811ca2025633b8117063902460e581830d12019c122806100e2008c0088095041a25ec0cc82230122066c0778ce5077a52441b78a2d1e2102460488c588333072c30440958332072c030822706b202520ccc1cb03060914030822706b22b74ac68ae115e22bd41c28199180607f2106c32f0305072e4fd80110d121f24417827b00221a243e48183041a088c41591df0d12004403087c9105e365446880712702083410c82230cb220ac3cf82b30bc2176c0e5823f035e182a11fc14300e20acc11f8061002200ec76c823d1e221c345a6860504ce2c8c52181c70c95072e0a1879303061a2411f824500e2008c008803b01c603a4097823d08ce130c0d780f11a523c441d0870d169a16e40e58c750c0a099c5918bcb064918160088be90075072e0c180610d4e1c040e5420d80e2004434487c92702060c030882b0f3e0acc417837d0ace154c3ea8067048a008c01d87450aae2ef45da8b530aee18146ca8b2516ce2de414f81c7046a386c7da8a57058e2eb49808795012e2f44235814f0419181603880110d121f249c0818300c220ac417823f077209d43ff8d4b03f9060e1bc801100e2060c6298a5e8307181403081828c0b198c4fd86050cb219b420781c5156e2a9c5508ea7157519b65918b65176e2acc6818bba8cc701845bd8b5b16322dfc5bb85771d4e1964304c9fb0c0b019c00887450fc2155e2ab902d20561c647c345f7807e204484880be83a700f40e945f59b4a044c70145eb96e22deca1b92b68bc7004401d8c3f18320c2461c45d594ea292a2e3c071004600446154557a9523e3438a87231f2114fe29f8b7c8a0317f42fa89b1182d12f67a98ce11eb112d65758bab037e4ada252cca916a5116641a880287f71b2412b43d780e2008c1de83bf00162c221d6c9e91d2d)))) (q (q (ReplayFast.packedGroup 6 0x223c85288831142073414a8fcd2a060b42000c00b1eae0f340e58dd70da20f7400082231fba0b4440591688397047497b41bb816a06bc1d0419b80163f5c0cd8dd70da23d5c38f82230e8e00d410a419b80163d5c0058eb71fae1c7c09082131fba08640bb4183801655c40e68fdd2a063f32093c41f06a1036e3138c5680fb064c5da4035801601f40878f57006a04ac0948dd704b2036c0938cf31cee12dc82d863b1f823bf41e6805f04ca07fa093c00b006a04a412d81bb043e0b4201ac00b039601847eb8f5700fa066c38f826f1fca3f743228e730016072c7eb807d00c2066c1378fdd089204bc069800b03963f5c03e80db00c2066c1378fdd089204bc7ab871f1fca211440d8847001601f4030819b04de3f74314805325d2202400581271bae014c64c807d0fe20b8490d8e750afe062c0c18379006a41120e5c00b1fae06ec7ab871f1fca036c0308c9900fa34ec42288472136206c7e083cd16f631ac0e584bb136d072e5f08a61112e4c0a0ddc07d035701840cdcbb516f2064e0df81c517be2ad20c1c0e901c62a1456c88c482db099c4a682970012117c452407d801601f47ee8193033605b40c1825b0cde19ac8e08fcd1fae375c2148eb7021e086477e805f1139066e005807d04463f7203ec6590016060c12d8f57024e04a41128747055201f418a83cd1f81064e00587431fcd060e00581830016064c0b68713021e087c1088fdd1dfa037c7e689c32139064e0058f570e26043c1208f29043a375c005821f04223f7477e863f00be097c9914183843a375a03ec193043e002c7ab8713021e0a6c452885b2192064c0f381eb00a201840b68fdd024e375c0cd818300f9066e005841f085610047e6419380163d5c389810f1d6e096c0c98fdd0c2e197c01b81271bad064e005825b1d6e3d5c0b68713021e19ac33791c11f9a188c022865e830706141088339073e3bf20b6c00b152612740b6837882ef3bf413390b921d505b6005818509fa3f5c235810f01a6388404b8dd7043e3f74216800380fa2164431800281b7002c7f340c18652062205fce9f057a3d1a04ac061108d02462ac81ba8107002c20d866080e31b3c1ef853e80cf29b453b838114f10126005825a8077002c12a40358b02280453d401184c6251a005c0110092002c0878067006a050c06080830076092c8ef8091042205cc0cb8581222e426403080bf043e01c4433802f10560b540b687130356038c07881af0d12036c19887d5012a064c30c90591292214c84788ab052e097c6d68f032a7e3c1a06dc0710fd61ff47889348818301840388339017f00ec01a81430106002c038802303d22212048c07100460bda01dc035028600ec0058083039601c401188a701d2275a01dc00b017e072c06980cf006a050c0418067012201c4011801100760b944e5824701e226dca2280ef02520c6c30080c104be257a060c011075a00ea05fc0bf006a050c041801100761d4417289ca817f002c0e5808300ce01c400880bf18a6036a05fc0830016072c06480710046033c54280d3006a050c030804900760ce40cb9117136e15ac2c0837d0182020c01a81430016445c01d8c3501de02fc5918b25164e2c542c38b1a8183287c5bc40bf851a2d9c5a98235177900d6060832f006a020c00880710182314c033800b017e072c0bb80db8fc203bc00880db025226620bbc00b0396034c0338049002251140c1822522c21c4c17f80670016043c0248091002205dc79c8db31d323cc476e861b11b608042148f3d0e723cca0bbc2ff00ce002c0878049002207dc0bb8df703363c220fbcde71e06066e12f805f2169060e0338091002208641fd41778c3619dc00880610016043c0bb869f0faa0dd20bbc94910a627cc45581cd052e097c74b40bf80e2018401a80830022030462980670016043c024824b0422087c2e780ef017e42740bb87130e9a13dc0c18689122e057c3ea8c5b0a32064c0d5819b1b2638c471480df1c0d06ae6fb90132056037c784419b814a1a243ea8061122e002c0878011058e17dc4748f0304be2c8a0c9c0670016043c04880111e7238247988475058d05de041801100e2314c00585cf0092019c125821f01de02fc3f0816d0aad02fea2287e101b6155a01ac035065e030201ac0c105fe002c0248071002200ec7318dc302be146401a824b01a6234c3868ea505c23dd494a842902523dfa01ac0490022002c6e180911e36019c08782571c2e084410f80a5006a3bac7c380bf271a23aa060c0c102ee020c00580711b561a2403380610046004419c819319ca0dbc09c83d7145a066a0bbc0c100c2020c005807100220ce43ca85811cc6192c1e68e7f035e3392060c071005e020c03380610016043c024801106720614077875302ee030474691df1cfe366c41581f71152392416a81aa83ef017402f82831c9906ae0088e630106002c88b81730092092c43081830e2605b2060c061010601240058071005e1a240bb864b067205cc07180ef00761774033810f0122008c0088dab032655240cd80190a2e04e40788c2d0356078c887880103ee20ac328841d083e2674353890d25d20914125821f025e130c38082ed018234447a6829f16950bb6391839b051a37dc1b18f08848b020c00580f100c2004401d81cb0e1a04a4409828d2512132458e41f79be2) (q (ReplayFast.packedGroup 6 0x1a86005955485b3002c16c469f8016355234bc00b15991a260058c5080ef002c03b4679801624621edc00b07b519de00591328cdb002c421419d80160672331c00b19910dde00583768697002c1a5425980160962330c00b12f1197e0058c708ca7002c71e464b801640f2311c00b295d18760058c608c33002ca1d46098016509a302c00b13cd180600593528787002c1e145f7801649622f1c00b180908de00582368bc3002c91345d78016277a2eac00b19dd171e0058e448b67002c70f4587801634da2acc00b1df515560058d408a87002c402454180163efa29fc00b1f89146e0058ef48993002c7e844bb80163eea250c00b1fa511ce0058dd088d3002c7a8445f80163e5a22cc00b1f9511260058ef68847002c7e4441d8016202220dc00b100510660058fce882f002c7ec440b80163d621fdc00b1bb10fde0058fe887cf002c7ef43d780163faa1ddc00b1f850eb60058f9a873f002c75e439b80163ac21bac00b1f310dbe0058f4e86cf002c7de4363801635121acc00b1cf10ce60058f948667002c6e24331801634ba192c00b1a850c260058f4085ef002c6e742ef80163f52176c00b1ba90b960058f5485ab002c7f042d180163d6a163c00b1d750af60058ee0854b002c7a942a380163be214dc00b1c390a660058d8c852f002c6e94295801636a2141c00b1c1509f60058db484df002c792426b80163c4a132c00b1b5d098e0058e2284c3002c7ed425f80163f8a12dc00b1bb9095e0058fec84ab002c7cf425380163d72125c00b1f8d091e00585cb136209143be8804848b002c4d886ad221508fe005825283fb323c0fe4239a47a057a10ac00b08c21bc418191d88427002c129849104a9083620b8ccc83ff002c0ff8c331cdd08060698b2c83ff07fc72082bf1d5107fe16492a680db01b452441fd935220c20fbcac9256d06a6069825082c31b0c01d41098f9e4f7a033c6f70dd2524400581fd10461cec39b86f50dee0114000825900a2019c7aa8f53182a06a40e58ee1047236d2033c00b008a096402881fd0e761cdc37a86f70e26000460a81a900ce36a40fb8daf0c2218fc33b95a3045a107c426873480cf002c37a86f704b2108c03581fd0e6e01140288c15015652ac0848823103e1cec41c883500ba014437b81d50e2607ac0f3956d0bf2145432881ff05fe0cbc35e811d001605842bf82011df63be477a842d00cd08060058b03216905860058a3d14a629c40b0937a83ff0ac419c8acf151907f600586f50dde1bdc02281d51eba07ac0f389a70bf227ec7958109295606a415b8ddd280e0ac408e8a6914d63e7a0fbc00b1bba1cdc6ea41cb801609ac77041a9801601945ff91b104b101160248045028f002c12a827b04ee326437b8233033608940a380472811066e33589e117d9051e005825504ee02bc37b8747044a4cf427792b0808b002c54c800b009209540cd804517fe051a022c04903360004337804500160bbca8185031eba3af47f58fd308d60a62022c00b04aa012464c80af033601840fe823d0ce6180c4f091b50cde01144068713000241bc23581a90bf20acc1118219193a0a8c0ff8e9c8353002c00082bb039606a475c418380161162022c00b009232640cd8713030619bc4f08045106a509c250404580160954057823d0ce6000402281f70576072c7ec8eb9035229f46ac8b8683ef49cc11e41cb800219d415d81cb035211ac83741cb80160184759908b122906a630e93312825011600582ef2a06140c75e8feb10563f4c23586751916011415d8c488307002c0248255015e1d1441a823d00c2060a0cdc00b04aa018402480ab0dea0e64468819b192e0a9420c82250e863654918419b80160954a4886730c0617ec1cc86f50092129c38980fd236a083c0e5801900a6013c02382b9044a258c0fb80610dea0004261819b0e9206a441a812124e60cd466f8a4a8397002c33986f51932129c024880d0e2600045808acd034211ac8b7849509de1d1c11181cb033606a415181ff9d2a24ec75c41f783961d0c7ae8feb1bba502c77f41cb8016374c7ec8ef928163d4a0d4c00b12663a720cdc00b1bb236a46cf8db51ba211bc0d44183a4e605de19a8996806b018441f400180c2002c0008fe50306066c7e08287006a05dc52a800b030600d40bb81c5147a0cbc0008fe51fce066c8518fc08337002c1e68f56830705dc01a8a4a82ef002c0008fe503063f9c39d8035096e4acc283846b083e066c75b825b091a05da0cdc00b03063d5c0008fe503364e6c6eb824108e5066e0058183006a00047f28fe70e764acc12c848d0a863bf40558f571cee3f047948261096e11ac64c819b1676375c11f820c8337002c7ab8221023a375a0c1c00b07ce3d5a0bbca2b1f99000600581831bae3d5c08e80010da2087c10882d102ed060e10e80018016096c12a8f571932066c01a8d3b1a7a00040c18efd00d20a940e5820d160a08a46eb8053009e304c08e8fcd147a05cc0cb8a4f140a1604a1541cb854a078c07081bb114e123ca8b41838016000412d81831bae072c64b41838016096c7ab819b1d6e43ac49e81828397002c0008c991eae096c0e58fc104fa09540cd80351a7634f40dd848f2561072e005837d079a072c6eb820d03c6325a000c00b04b609547ab819b1d6e1b4412e827704f63bf47e083cd0002) (ReplayFast.packedGroup 6 0x52841c484d902ee4adc5a7835b0f3606242f5ca2f08971d8c18543898b2e4b7c304883500da12b44e28b4b06b61e6c0c4807f145e1acc3b1877d24b655b4261874882ef20d40bb835b194e309c0c4417780c215ec96f8609106a2d1c0bb87a10bd61dcc03f890920c623fc4b591ff0cb2112ca9085ce82ef01844dd883502ee1b4437786e90dea1e0c2e78389083505de03089bb07ca21dc0c187630a3e242447f952116e6250c0bb459780c200b489692df00da1d4c5a88b2316ee1e6c4e986610c122e542bd8835175608d40c486b300fe28bc3b1877d0ade55b4831896b0b2e1eca0a3cb25156a55fc5a9406d80c201b417c81a7005a051c5b58b65136a18c40778b1701e22d843538b670c1219845af8b6321c61fc2353c65d051a361c9e2463185f60be22e7c06116e50cde0308aa885f301845ad4147828e2d920f9c4e92655051e03087d5005a15d42df814716b62d9c0d390af0cba2494493891d12ba448c5a2952327762c5c3688336828f01840a382f916b5019e3998066828f01845ad802d01e22d8426681a7005a15ec984892111fe051ca9086f116bd051e0a381a7005a01840f985bf261a03bc491889121e61e840e281c7066a28f20f9c25d01de071c366414782022d8403081a7005a051c37b81f30f26133448387a10b430cd44ed41f3877216fc080883316c216843dc802f261a248c44887df188e1d8c5b1910713b5051e030802d034e0d843d0835d028e0edc1dc8b45038e1e6c4c281f30de2266c5af840109b233fc9d78b630ec64dc44ed414780c21f544a783610f420d742e78b61028e071c4c281f3136d051e03085bf005a4c3449088ff08120d843d0835d01de4e7c5af86bb03ce051c02445cf838e03c44c2459581d2275c024438784b208fc31886c4834f2edc42a80ef005a03041c38b27034e2edc2ba8b690702165426680f1174916565db913926110e1e59380c1176e16fc016828d177a03c45d2930d0de22484aae8b98834f0d745b440c1976e00b40e281c713ba2f0c55b8a5901de2da459380f1174a0cbc5aa80c1177a20d4304866117322ebc65388190ec628bc9ed40c1818216342ca90af239a4a1a060c0610dba283c5cc828d099a0304490930d1922162c5d78c79217e1e82060c061051a23fc943859318f2310c3d0402d834e1a9c5c580c1171a00b45c381a715ca1a9c0e387868183018435380c113820e1c3308b850ae2069c57292df16921e6c3048b810b8244b458d8373106a2d7411a85f90d662e1c3648a2f0b3e1d8c3be925b2ada130c5438d728a73018429c824a818303045c443878b9e2e3a0d3d3fb0d4d03060608a4d0d4e071c5c340c19716018437280c101de2c6a060c1a7170e15dc353881d0312270414680e301d203045a48387038a2aac5ae8825046a41e45c2876308ce14d20d3c1a70d4e2e34078802c903b2e1c40e83351555173e35385cf171520760e286a68b9f2e1c0e38a4d00c22e1c0df880d15ca207438980e3108a2d742e78b8d06ba20222e7c5dd0aee2034674898f125246045c085cb0b9e0584385870d0b5a03bc1d0481d80c220a43cb8b870aee27045c48b5d171a2b94674898b123a20743d080a9038a2e143d881c715561d8c526853501c603a4233481d96ba33a44c78929170e207455590bf170a071c6488a4d195e03c46b98b80905320345c387d5005a2b94078819e903b07145c346a999da05ac5e040c1970e07141978aaa8117018415b91b5108e0b0c033402d970e2b946c18b8701161aa45a48b8f005a0302354c06101162e3c5c389c10faa0bfc1c59151033e2e14077887a81172e1c0458b850d522d245ae949b0fe11aa64e083b7145a071c526408b96ba1db45c3857713822e0c9e889831302071c494891d149a464c984914117020c845a483b7011505062d781408bab248440e8bbd176e24244ee81c5037e2adc578911701e228dc0a18335174a2ebc93791930b761d8c3548b990a422f0c1f185d4903b2edc4ee9181173207140df8ab715e2016c0788c5f175d206e24e86ac9033107c23583e50c02128239fc73d0e7e2002408c2a504fa10a4234447588e611d414c480b80c22c62404c06115a5201e023804b009120160308b7c8d4f01845b744d780c22dcc26b8b7886b3018435342cf86b20b3c12b47fb8ff61fe2401c06114452006250825b085209823fec27900751fee16582c91d211fe676b839f059a3922256c06116e10ece0df8bb6864337ac1908b888657018419583b917762ddc5b283b316a2232c4c888e5131a240c4c588c3131243843ce87c506fa29543fb87a106b6059c82783d10b2a151c09184ad1cb91fde0308176865701844cb8b6516ee078c1958b510feb0cd403087a105620dda3f9c57101511fc619a81888fdb07540ec81608a0301845bd400b8016140225ec00b09791fae0058bf28fcf002c44542e380160b8a3dec00b19311eee0058a988f2b002c5894779801632da3afc00b12c51a2e005868a8ea3002c3dd4735801630c2387c00b165502ee00580ba83eb002c0fa470d8016254a385c00b19ad1c1e00587bc8e03002c60d46f1801631da1d1c00b07451b6e0058c6e8d9f002c60b46c9801630ba35ec00b19691ab60058a928723002c1c846a7801624aa23fc00b08fd0076005801c87a7002c1e943c580160f120dac00b0369))) (q (ReplayFast.packedGroup 6 0xbc9d68c53236a022c161873b0e6e00043dd82e505de1504407909d08b211bc1e684ac82cf0184016802b006e25b40a383b70cb20c9c01793ad18a646d404582c30e7634b43dd87eb101e42720acc061034e2dea0a3c061064e01c20a0c6f529fd034603084e7099a292c03ec0f10b9d00de030802b00da00b401b81a7108e01f41ae878907be253c5df80d1299a2d5a068c65d09ca071c0e88a5b0b7216ec0e28bb1153e2ae2060d3f101a100de03080c1168e00b401b880b02020c84015880517ce2dec3cd90bd12e624a4985878915a5030601b880b00560184a91407d8056202201bc061005a00ac01b80f1149601f43498be7051e050403080c1100901f60308be7006e03c4525828f00562014016807d000203063c485bf286a2dea03ec06117ce00dc0788a4b051e00ac03e80c10f120502060c02b01820506030884704a50306030802b100a16fc5f3802d0fb22dec9dd85ed0f362d1a03ec061006e03c45f38a4b051e00ac402802d0da201f43c4836d124e257489d8b7a80fb018401b84b701e22654015884704c100de030802b100a2f9c01683210b9e1e4447f892126162dda015c0610f9205dc0158be716f600b432e807d006e1d4c060880b14960a3c34885cf132a05044b8895d0e5a1b443978693028e52445378d170df609340d78508828f1ef407b803b04b207a406c8b010b96145c0d090fc828301845f3814100590306030802b00fa202c5bd8037168e1e6c016817717ce03042e78791259624020a0d411168d0306030802b16f600dc5a3879b005a05dc5f390bd005632944b9892900c200b4256830516ed01f6030802b0202173c5bd8037168e1e6c0bb8be7005a03bc525807d0da242f44b4808191fe4bd203ec06100562dec01b8b470f3600b40bb8be720ee01843e483b910661e7c0bb810101de141c0158a4b005a173c2048321006e2dec5f3806d18da163c55481e300c22d1c15c833500461e8406b829f06ea07a408e80be806f01840158b7b005a05dc5f3865d0f920edc9dd86d1006e040419085cf08120c9c10181e31d5a1ae45fb86770d2645ec22e86cf095900de030817700562dec0168be70f92202c01b85cf0d22292c1db896d010226dc06781e9047d00de030802b065e200c0788a4a805705dc036802d034e00ac01b8bab00fa051c5a880c1065e2aca060c06102ee030401b802d00da069c0158bab00fa051c5a893bb02fe06142c285db028206ca0a3cbb50f36051c55981c102d629545ec8ba1194a10d45ca414785fe078c3fa407d834e00b40bb8037176a19740158bab0af601b41be83b707722d445919123051a08d44b8818912ba4f145d093d901e233ea01bc02b034e05dc01b83b70772064c0168147124a24740e2807c828f13940e38c9114a62c8407886a7173d01f6016865d0af6448c5a78aa5066a01849d587a0806f00ac0d3806d005a00dc1ad818900fa13940a38c91124a2474193865d0af6448c5f180ef162a1a9c4d14147838a139432e89cd15620cbc5a781d1038e528452986c3157a26da03ec177032500de0d38177005a00dc32e8192806f01b403e8037070207140a38b15065e2a820a3c06102ee00ac03e81c50bb6051c2c28aa51d5a05fc3d293bb0b5e4e8a0a3c0ef065e2f8a01bc1770326150403e81c7043e0864111836f0736146c17b828d006e017c0fd889310ba434a03ec02b005a069c2bd817700da0dfc8918973038e064c494836f0fde0a343b0855a805700b40368177034e051c03e81590056059c27285c90a221f242ed832b07020f34252913b0e5e1b443498833083a154c2b3878126ba0b92252c4e512b607143db85810eea337a195c02d00da05dc0d3814700fa056401581670f9215049b08a6f003a26a4853867082cf17241be83b70772059c58a828d09ca0f440e288df154a16043db416789ca27ac0e8896912ea07142c6858b119223940b383d103120a3485f8aa08057056403e8147005a069c2bd8177094a0cac0158539076e4e4c5a8453982ee0564195802b00fa12941b7432b81de0caa252c06115460a340778b2282b301f40a381a70f9201b4016835b031242fc3c28a170d9e1a4c2528b9509b642fc4e987c9142e1a4c3c2857b079e337c397869912c215143cd88f7085e2d441f183b7299605644db44a580c20f3c7d285bd286901f60bb807c828f069c0bb802d0cba01f2060c06102ee1f24036802d056e03042e489ed0b2a1e841e98147034e0d6c12f85390d41051e0308b4717ce2dec14f865d1f61030603087d5018201843e482b702ee01b401685970bd619742528b11176a0dfc33c8601172e0f941828ca7103245f47f889210ec6213c0a18335077222fc519829d028d17ae2ca802d0af619e4300900f281e448c4b989290bd62e545cb94a1215d17ae1f283051755165e0bb85950f9200b45f3865d0e1600b430084ad201e0f9495b45958f9217843a74539853e12920bbc0610faa05dc060c0c116f505de030912d25be01b43a988350c120e24300802d0b2e05dc250953b0a7216545a78b930f3613642f545958c1220d41f284ad138a01fc51781c705be0bcc17a8a4f114e165229cc061094215ec3d085390c620f942568235169518c6a5092b7169e2e4c0e384d914a6074404b864a871320d43e489ed004619820bbc59725be182441a806d005a) (q (ReplayFast.packedGroup 6 0x29240a38a530712296c0458cdf130a15dc0848a4f0a12019c0ab9391130253fc11a415782e6022c2bf85110bb61d8c3b4910726e2055c2d1819722ba208422345099326176c0848a4f01160e2452d8509066a1da2284c5770f1e4e444c094cd046b247462a414794921e3c52a89930b7615b4284860925be44b45278373148e290c045879b046a06240a38d010bfe2942284ca490f1e29540158a5b130a337c3df81730b06022c65c81431a65140613f823e89ab18f42af8864894b1aec3618034893b332c0fd41fd866a17e2030c06103f9125603088b286a701841a9447d80c22f3a22fc061179104160308104875701841d543d980c20f62210c0610ffd0ab603082ac881f0184409440180c21b1a1f0c0610f1108ee030823a86e701841b943df80c238321e4c06117990f060309416814f018405343bf80c221e21dec06112f50ece03086e6875b018448b437580c220c21acc06121350d460308fa4869f0184aa0433380c20f22198c06128d90cae03093ce8643018454d42d980c22d1a169c06110890b0e03083c0857301841de42a180c20efa126c6192049029635d804900761d24aa9874d092a121c289860d18ae029435d874d0cde1d5c38586bb0092121c24a8c6306a21dfc1ac85f8831b0184420417980c21d4a09ac0ef06f1032e2ee8378814b209c446407d8f7a1d5c03e874d0fc61d2203ec0610fca210201cc51101964262009c06112422544009802b0071004e030892112a2004c01cc1ef11962d6a009c06115521e6c2bb8925123a1ed432c912f0ec621d449188fb02d6265c0098be701e213fc1c4818327e6173c95b8693095a15cc210401380c22aa43cd8577124a24743da8659225e184c49189970cb601f403089970f921d8c83188fb155205ac3cd8a230aee1744269824d256e142c291876711e210340098b310a3a00e46218fa48073134c82f8421017a05e2009c061083e21d483188fb02d626e44de818d0a4215cc01c84fb00f212b442b885916b611742f78695026a1f1c369867d08fa0294009424d8b9215fc6ef841d2a8612b4349941c849701844dd41fb80c22b8a0f7c06116fd07b6633808a836b0264016407180c201c20d3c4530059064e50d8b5e82f31a4c5184159813a00b2045c08b174a14045db81c7037e29640788af0828f00ac41a8987192a1acc4d4408b8a020ecc04540fb899a4442045c08b164e03ec36e8bbd15e2129c6088bb702b200ac280808b13ba071c0e28a59156e28dc4ce40fb95e2051c07d8bb701161404593817909f62e649c48bc516d20e040e28ab7222e0cd419781431b564f6c37e81b5067205f641183ac82f33484280414795e2051c5de8bb709a603ec28088550a0216442809117066a0cbc6d593db0dfa0dd20a3cbb7028e05645cc84c702f220d428089dd04c2408c9ed86ef0dd21e0c6804179976e05645cc84c7011614045938bc316d20e041ae836704c2208c20b4159976e140404581c70d7a29620a3c50115e203ec5db808b164e2f141c79389173205640a394f916d105664ee85bf0b762f0c2988bae828f263c49489510a022edc0458b27178a4e245cc85dd028e135452c8591176e177428089dd02122ebc2b685d4828f277464885df175e103c084c05b07c103ee5db808b0a022c9c016802b099a15d45e2838f01f633542c9858914cd03ee47f890312422634986858b2635022e030808b16f62edc077885481172edc732850080db018403f86f7270a25fc8968605252e04243d1859f0bc218341198b42808b479c0164037822e094a019c06116ed00ae030808b005601b401987a102b200dc4028b4729362dda01bc06100661e84045803702b200b42bd802b00da01c4068804502e603ec5ab837f0f360a7c0e38a5b012e03bc0788b29174e08d42668bb105b21af42c093011736529420085bd08be0ccc2158bca81f73d942df94571306071c4948a47261a268a068cbb91eca2d42022c68d1eca059a019c02b00da01140f3803700661ab401680f100c21e2419a80d106ba1a32068c80501a212b42e78cc3261500ce030802b008a1e2419a8cdf0065011607d83b9006e00b40a38211042e08640228177139e08fc34286bb047a005c90041778e0e1d043f54045806e1eec022804902521d1a0a3c03703ce051c0bb80e9008905de01681590af60cd407d83b906fa022c01b802b00da176c0a387bd0f7600ec0228049044e02bc37889d70a2e06841d085cd135a229c14e834f119a24740b3879b0f6a196463f822482cf01841698b46828f03ec1dc8037005a0b6435d81670036076420081470e7e10920b3c03701f60ee419a86ab0d760a841128147047a038c5474147a62a08fa07dc037066a059c0bb86f703c606cc44c85b510661e7c3d180fb01ae07b40a3417780c2022c01b85db0ea6092c198836f03260eeca8788330aa62fbc13389e50a35059e030808b006e01b42b2856702fa059c3a9824b066a064c41981790fa2076c0ea81d90f7a0ce40bb873d0bc5064e01686e90e761ccc39b806706ce08dc2a0849d084e427425d4179866a20cc3e889e10a8205dc0f782110cae269a0bbc02d046e1d041b38427085a12ec17b95010de246da0b3c17902fa159c2b280370dee226441987cf13c249544d381ef028f07d454589d70089022e193806102ce00ac01b8147076e) (ReplayFast.packedGroup 6 0x1fc0a285a70f9226c462684c3077a09540338505187603dc07c82c284ab455c5838264828b150c04ec3330c15026612a8099013a427204cc255009a026404e91708133095404c91f7032214d204cc255009a051404c869685973b1c165901a828b09540a2918c84ab0cb410e804d04aa1a5a188c31306210cb6a80809b16590c96ac2941e862f16ac01c849a85db199452042e584ee0892167cdf70856404a162c5fd0a2a26fa160c37505a50ad625684e1006506b627384dd172905f68fe8432805700ac5dc405b8ba655cc2a5402b835a2ca415a8bbf00b62e6c26f85bd100a071c03381bf15e6071455c8b6b058200ac671833501e202642c18b570bf201c4a528ba7053e01dc1bb86dd02f90b065e382bd91f2022a0d6c805038e019c0df80ef15e501be0d6808a80b720140df8af3038e019c0778805037e2bcc0e3806700b603c45d3405b900a0ad45948bbf00b600b4353808a80b70ad45df84d3100a14b459481c700ce06fc57981c51572278c04c911700b613ec0a1806f17610ad640281c700ce06fc579881b100a06fc57981c700ce03c45d38b9b056a00ac5e3938901de2ca215ac805037e2bcc4f181c51572071c0338a3701de267214bc1e700e10a56160853f07360b1419c40dd84660372141d40d04b109f63fc87fb059d09be2fa8ea484d7043c12841518b0600b2079cf7f079e098206ec5f30bf6181c079823f01ba03bc01d826f0c062a2c4d28a9102a209ac64991df06f109ae3038603007617ec4d28a8b012903ce06e80f30c0e08fc07589d68243356c1bc40f3807608fc2fd86070c06269435580dd0356048413e849901de0a84053812901e609aa13ec517024200ec340868304fa0a842ee92b484fb00ec11f86ab0bf6181c30189a501ba048409480f301de029c0d5827d04d700d45f88ff682a3181c301803b0bf608fc4d28151151603740d581210d1600d407782a1014e0a2480182191585054601d823f050604e434085170d06176c2db85fb0c0e180c2448a8b134a17340a8826b10110a0e303823f009e039406e427d81a608fa06ec03b0d6200ec11f86ab0c0e180c2fd80dd012a08fc79681210c061fdca8b82b50c4617e2090c23f00760484137c6b12629048630185fb0be6181c57f868b0076080c193938b051209ac18b8319151626943f09379006a0d8c1298325087a0482135c6030c0e17ec4d2807084cb06ac04582d3199601dc5738aed03f62bd457485bd0aee0f2c3cb86d884ab01240699314849f15dc2b88baa845b1284131847104c1073e7c1842b1ee1072e1968f80839320cc1694043808652620b6c455005905a622f8ae68243098438f83d6823713e401640d9825208940288241049e000408d81211cee072c0558c9b01b211ac3ca412182520894127800100ce1c8c08e82ec823f1f2420e411b86a6102c39183e681bf048406f8129044a037c033811f02d2046c08e896704c905a608f812100ce037c3a080010e761c4ca2d8169083e04740b6411f8242019c06f874100021cec389827d05ca0af4205811f28b609ac063c26d018d047e246811e837309f41fd82e48237037c090848d09f200b412a873b0656099c1ed846b0e8200043898227045a046c063861b08b105b613e829505da099430881c882d300b484e850304aa0cac253867507b605a413e826504ce49f446c889482d305a4a05826d04d5037e090874100021cec02480df00ce05b4088c11d02220a0a063c6750c22017c0e780c7111e203448f85e7031905b6033813584fa045c14c40df8e26043c27e84ff213a00b412a832b01be09f414c847308ea00fc0b640df80be04d417280df08d104d613390b907b90486090812f01a6089412787470da2089411a909d239e15fc22b855d0aca022449a923f0072109402980ab185255ac56c8135021a26dc0d788230e221a1c833860b0a560f642f288a7053a059c2cd835103722ee43548ab2824308d40338113044a3574089824f00021c4c23582410236048417282bd054a2844135412182420a8c1778b3704dd046e13e829505da2cdc13241138236044c15281150505044e09081130535046e13e829702360a622afc2f31901156e024862d028d1566024934d047d14e63a080348a630e7c1e78ea48a4718fc86145098a121c9438b840a8a131424152451b963a1364591451393520632284c719082d0fce5918adb037e202a091c12307e5047e13e8469023e0a9427c8743005a10ac172445386260bf2223c3290bf10fee215846887e70a9408f827c8247048c08e829682ef1cfc0bb43859b4e10ac77143538e321c54172432b87f6106421583e684ab0a54224842b0ab108d622987eb0059067e27f802c8313173c269803282af079c52f414780924a1411f4109882200b2054caf70655019e033878f14aa067c033878f14ba29544c98a49070a1fdc0c48147147a042452785bd037e28fc0b9808b0aee02a40d68a53148a289c26385c91cf606ac528891302020fcc15c41098212022a0a3ccf90f1d0426033878f0fee062452e8a490f8a0e1452a89930aee02a46748a5313162cb4128891d241e1d8c8768ddf005a44c40d586b70cee45741978a970571019e1288a4902120cbc084806700561e3c0b98a55066a062469a835b14060d4c6d582548213337c3c740678f1e29544c9802b0bb6))))) (q (q (q (ReplayFast.packedGroup 6 0x65c0a980d6810f03d404980871162500401882db0ab1134e0da84d280db01fc3de806c82ab167c2d8841c803b00742e485db0b02144429a8089083a550c0aa82490d5e26a46d58afb02f648f2166c175059913760cc8aec80db20d403640ad9196262c4618c87015a3172269c3250615134626884e71741122e2458248894f155c3a281aa87f70fec0f0408d8492033c04644998076125c11f408d80ce026c046824889131d340d54475855606aa239c9fd00cd117e05788b0882b10540d5445986ba064a22bc6fb08ab1d1c0d5445382120c641d1445187820264016444f92aa0b32222c4b729fd0be6a75808a83272d9417c8193154d110e0a08ce284431cf4110804885f3071417c419385f2064c1978b44833f067c0d34441833e06aa1fcc7970b7a538c66e8143078d0c2e069806685ff1aec0d542fb8c660f6a166c1810ad1064e5b281c707f22a9c0c9802b16ca0bec5b185bb011606fc3cd8ae1251a48bc0b9814312e60f1c494930d01e22d820c9cb6513b60c2c17d8b6303262d940df8ae102e60bfc5af83c722fa329c1668442878f05440da819685ff2d940df8ae105f62d8c2dd82ff0b961b0c06983c70ec6111430480ef0356022c58b879b24b61104269915316c11116361844510d61c3421cc42505a50c2e5b281c506162a9a1e3c6c3011219dc222430b85f62d8c19a814316ca2cbc902808a85f726d417f8b6505f617240e281bf154e2b842c090bf02e639ec04585770f3610e43b1914112e624a4226814f10920f1c5af830b23260c142618b61036a04241d143c78d86034c8f783c6889b025c0cb4441883e0c943538b60887317240b98e7b217e1604288853500c636ac22087c9011237c400e824908720092220c66d08890bee5b281930b4201c20c9cb65038e52740c982fb136a16040b98097032e356c0aa80e3078f03a4018419396ca15245b1844116ca15b417f808b0f36071c0e28aa703262db41e3802b088a19b43b18b3d241e41e4261896912d6254483188150a3e1c7c1f181ab00fe000444b846f16bd11168ae80ef0571064e5b28b630882071455381c70ada03bc58b819303560a3483c877308870cd4597419396ca2d8c0e3879b0b7603c45b084430056060c30487630325110e5b28b63038e1e6c3b68ac1257a4ebc1f186930986131c5af80d3093d110617f817916ca071c07743b58f4a0ed450982030eb219a221fc17b078110f60c783390a6510ee0168d3f074510e60bd80e4821f043c2864437821e43ba219c10f11d90fbe08783ee825f043c2824107821e041a033c12f00cd0c96192806686330c64033419f833e019a04dc09b00cd06d60da806681a7034c033442589fa019a20fc4f100cd105627b8066825304a4033412b8256019a096c12d00cd0236046806681df03bc03340e981d2019a075c0eb00cd03b6076806681e303c403340e381c6019a064c0c900cd033e067806681cf039c03344138b8a46ea0ddc27b03750e4e1c98bd6858b1fb416240bf817e0a92208c45314110ab60d082ac86830d0412942478fda091a122c7ed0489100e2e587e687ff1d5c3e943fd8c0e34a21cac07f07290c5e2ce831687f7185c65943f58b7a28620cec7ed03390fc63618f9c830701fc0c143ef883e141a1f6c41f0b090f7620f83fc87b7107c20143d9883e0ffa016c45700590f06227802c87471144016439989da00b21bac4f300590d8e220802c86a7110c016433987da00b2196c3f100590c9627d802c863313d40164313888a00b2171c43b00590b8621c802c855f10dc01642ab8cde00b204dc09b00590996333802c84ab0fbc0164251889a00b20e4c43f0059021e043802c8127024c016418f8afe00b20c0c415005905ee209802c828b008c306411f8c06267a065c7ed158902de389809481670e8c11b4097812e019a056c65903f20892044c5cb0d86047a012c9b10289007e05980cb0166055c8e780590c6e4ba410f909d0afe00e40ea809902f6507c3bd818f078a26c418189a5016e02b400f8089266e009464d8319069e096427f823300ce0eb461d40ad8132075402c8039239e427431b92e90166157c10f8157031e26c40bd941f06061dec4d280b7078a022c1f181810ac6104421b8251017a02b401883c103922bb454e8ae715d215e42de845d098e327c8c941c98342229c83383210e8e0722128c25901721a3c119839d0556229c08641818afe115c1888569069e13fc1fa80f704b2229c1198d76816f060405b418fa39e02cc84e857f00721cc41bc417ba39e016431b92e90abe02cc84e857f00720754170816f10fa0c948ac89b1055e05164d2841c81ff0b8c00040f9857e3d1a05bc56112aa05ec05680f68167026402c8039239e427431b92e9016e02cc2bf81d51a0a356c0cb803102e603dc064825081ef0e7412c40b3a83e1dec0ea86af0fd226944d9841318f634146ad91df006208440598cd10cad03962ed87a30ad102de8e7814f05c2016431b92e9213a15fc0ea8099016e007c10f956b1936039420e85430d5e01fc19993971b8e0b4a072c14f0afe007cab584c3065e1f24053825900fe0ef412a80670a0a30ec07f8b010585029e1cc8a8304f60394053836900cd02de8e780590c6e4ba484e82e10072075404c8467043e02dc0648d5c816f063c197814f0afe02d405980b704b2) (q (ReplayFast.packedGroup 6 0x1b0c06140c583920d4c061c80323ca065c0b880f680d7120402a82410072017431a85cb0a5e049c424811b03920abc09b813900d6241416940a782a216041ed406ba4fe1c2a02ec05d01121b0c27a841a80bb1b0c20d8089087217e436785a70b5a1b0c33b80890046002c02a80270b960174329806b07421a2439a80c50042106c01182d30e8618e40128207021e1082035c68904d101763618155011201542e58241018607ac36d83db00ba08c40358535100501ae1d6816f065e0ae41b4405d8046002c2e581eb004a1b3c2d380550b5a1b0c33b83a1040e055406182410db60f6c2fc841b0326022401382d319061d0c9dc8de500ba00cc0e18337065e351c053405d86b6087406f405589861b0c02e80550112106c0c985f905a61d0c035411f80664adc0f785bb037a319c47c81fb02860d1c405406b82c2022c108821d01be0d6c6b3811e80ab0acc0b18803011617e401181610c6a017433d89b10e161e343aa90db00d61d8c26180550e86047a063c08b0af64a8406387b1038e25a45dd8951024b33a40c9411f8b961b24108821d018e037c06cc35b032501560b081e90046172c4d88a7b02c6015410483ee80d71b0c2e5816100aa017403586350ec6008c33d89b100ba015438583ed0a9e15340b18161004e1b0c12c93a90bf2022c5fd811f035619740ca821101b2049415f8dc9023a3d22092cd99023a396a08fc08b07da172c364870b0ad605840ca8211065e037c95087b112d2254403940c780664adc59e81ee80e7064c1de835b232e07ba035c6350cf6096497087430bad017602e858104150176361805d2a86123412c405d8b96144402a8161004618d43bd820b05660334246853308ce05d4122805d0e864b84199864880bb14440b086350ef6082c01180550d86172c67a82b3019a12342998467048a05d40b1806b00d20cbc02e8bf50ca2082427381310512330202ec5cb02c2082c01180550bf20acc066848d0a66119c0428069065e144431a877b048a1f9402e8143017a022c2bd81630ec607743c987b112d225ac4b888ff116e21b416b807306061ea440f811e80e71e4c0c2851909861b0c3ea846b0c761e8c326826d035613bc039812510be04740e581cf070a031c78a4125824a332c1e781ef0b9e07eca7d8a97101501ce2bd807302fa36f41e785ce80e701cc08e81cb1eda1a747c1426d8cba37cc08e81cb1eda3e0c78b8ee70d4a19d413683a8848b05d436180230e1609142d383b1094e19345fa42b38d860962105c80302c71b0c069825880ab0584192811b00aa063c19c95430c6a1dec0b18245043a02a20b1c2d30666200c0c783392a861f940b085cb087a1444361802302b2053c0548303023e118c40f84a3059a2c12054c17b04ca05b202ac0a900a902768f2880280ab046c0b086c3013a01540ce863524fe082c2ed90db02c604e49d482588417058408d819d0c6a49fc169870a833b1b0c09fc08905a6106a04ec19302360c9404e81ab02c2009c361802304b212342fc8211043e087406c816d06b606040198b05037a229c0fd409d82c21b0c385926b0835009e2e586c3004e0e4421e820b013a45fc013811b07321d6409ec70b0b4e19e4361870d0b961e3433d862720da129a072c15110050276013809d015305444018324813b082c3f2802702360274054833322fe4ea204ec6c3013a0122065c023027a255498b409d804e082c2e586c3013a032c251833905cd032e04e8039041618d4013811b0eb2172c011848108c61194306817b05a60b9c07287990a66255417440398b961b0c2d580390945027610587e5004e046c24180a9013a0b9a054c0d5019a008c2d785a9027e4c5c582834f089d009e1058a25004e082c2e586c3015216b42d387cd0f920ffc1c8948517ee04f42fc82b3080614cc06980cb033a19ec18840cb83560fbca1980cb01b618d4045865d04be3a241648ece85671b0c054820b17ee04f4a4287cd0f920ffc0138759004618cc12283b10f4e44f432784a68153082c05484810566182c2ee82f194c65212159c20b0c66487a054c0270416172c054820b17aa0bc42fc81ab0e16082c199808b1e2219ec173865d01b60acc66285870592336a178c027084a0bc427893c285e3109410586c301160bc417380492752177466583d398fa07ea178c5cb01532f54299402784161d6426185cb0a9a009c3f283d30f1a1604279813f20324c0c22d80a910061092054c08b0ec6008c0d582d30cba1ebc4b488ff09560bc4054948489572e8455781c50b9d0bc60d584090956462c36e82f1101513ce5fb820a89cf1cec25b83ee87a7082c01387e50a9e153431a8a2505671b0c9d48048804f153c2a687590b961b0c38683d307fa2fdc010802700320acc31385f70c6a100c0b080d3047a129c13c810e85671b0c3c6832f0a4a0804201420b8b961b0c011800b0112106c15984f309ce009416985510e861cec10544f38d86106c04484f309eb046c16944f38b961b0c1c88de50046002c24980190566139c1ed86db01a613c6197880289db173c0f788171015043e112832f021d139e361841b0112139c3a182d289cf07ac36186890c7113862e382d51d0e0b247664311a90a2fdc010889b06210b6e02888b080531424000401b8052006c458847e82a7044c07a88b0810f05cc0a88087285a) (ReplayFast.packedGroup 6 0xbec041905d0e21020e04586c90bf24e0c268819301060b9c5fb948500420c3c087408385f6008c08f835b046a087440181910105022601480230c4e26c4385873701120274361823328cd027604480290046189c4d8870b0e6e017432c80d501a61d8c2e586c90bf2009c36180db060608540a283db0eaa126c2d2809d01160354a0089d904f60d1c3d78161028625a44b581dd12a222dc03982d6813b189c86d85f9043e200c1978373054207fcaa4889b2479022601480230c4e26c4385873700ba1b0c044809d0b9600a436482c3047617e401386c308c6519c24d8241024e0bc40ff40898c4e436c02e86c30112027610f82368113177406980270b961b0c0118f1108c60ff424d81a1024e149404e8b0480bb00a41558029004e1b0c011805d08ae1bb4181808901a61b0c01384570152058413c80c3044902a604480d501a600a436180270e9a1f942e58023062e200c0ac815114f6069c01684870aba16dc5fd8196811300a401386c3050501762e580290d92009c361802308ae017418187110bb24174a1f8461065a095462b8145019a0b145fd80a90112034a054c8a7160102260d280210205017601385cb0d8602fc7884029804e1b0c014805d08ae067405480890f7502a6361802700ba115c32781ab011600e4014808129b6172c33d8339087a149c1e040898d86009c02e8457035603fc01c80290102008c0448635015226c4275870b06b23d7c06287591e8e0cec0c940c5804600a4361802700ba115c04481ab011600e404094db0b96183405f878c8113172c00580890e12009205fc339234902a6361802700ba06ac07f85f901b200ca02ec21f0d861cd40d58039005202042fc80270b96012402e80cd09d2187468980bf1a2a0a9474f86270eb2032c16492e10f1a19242938e5881030a44147880a80bb00a406685cb0d861874013802304ca0174788823680bb172c3618303138e4692014c6c3027e1b0c39a87630072022c2fc81ab004e172c011805d074a126c230846308ca020432c86270f5e25a44b98951125202a410f819300520d6c2e784d702ca07bc1da8105290a020a054c6270e16191488c830318ae0ed4411819301520ddc0e38b508153135c95b8c910065020636185cb093611843b181ab08ae1b4404080c3034d020632e94db0f5e0a444b480810b9d017636187350072022c0d58027004618cc02e845701520f6c3bd8c8f05a607ca054c6c30152009c22b86330072008c19c867b13621c2c13f8161018e087406284d703e1031e0118633067219ec4d8870b06663c4462b86c3004e115c0d580ff21b600e42fc85cb04b202f424385b717f6031426b80f91bf9031638282d281531b0c01381ab01fe01ae06c85f880bb1b0c2fc81ab004e087c0b080dd032609fc02e835b00510176111821f007217e40d580270d86017409384e92082020c03a9485065e0cda02ec21f0c66436c01c85f9004e008c19c826505c21e344d88c5700ba1d543858083066608e202ec1ab00ab13ac01940398d86034c01c821d009100e618580278b9600e403584250d12017401395471005009e02e803900d6009c3a184ef084a015401188030d86012406685cb0d92119c04284d504490176035805d0b961b24212811b0ec6130c27880c6804f00e4361806b009203342e586c9084a046c2fc805d0ec6015401384c300461c3438583c30c4616b43e583a10152057c19780c681531e0417683c480d7022c01c85f900ba015401384c30b961b0c01181ab00d61c343858679032616b42d387cb0c4602a4093865d10e2034c06680d507420fbc07b8527018903de04585f900461e3408f862706b6097a062c781078a1c0c58584a7026e0ec2054c06b004e00e42fc86230e161f2c2d6805d0d86008c1cc813d06721e0429383c510e209940bd80a901aa129c0ac815b0c9a28d205ccd5b140d01ae01c86c30092034c03582d309e200e43618049019a1a24045805d00aa009c2e5802314be551c78880b90aa60eac11e40b981a647946658b05114e0f4a035c5cb00ba00e436180490e6a034c06684830d120ccc3f2808b0bf2015401194890b6e2feca3c852708ce0cbc0c882d30ec6089c08281ab0326528c0bc80fd07de06040b686590f5e25a444f806b05225012035c5cf04e6202a01cc06b084a06ac20f832500ba015412085f90ec6130c361808b0cba031401c8679080601dc19783e300e6478c4c5403980ba1d8c0358325084a06ac045865d0f5e015403584250666090401c85cb00ba1f9405c82d309861d8c192841f043a031431a802301ee04c408681bb04090436011805d00aa090431a806b064a08742618763083e109406282d3026203dc4b9892912d223fc19980390b961f9405c81e90d8604345fa8581014e128c22d84b5231e32445d041318b961b0c8ef89a9024e546a07bc23313520eaa062c1ab011619742bd85cb0d861ebc4b4897111fe23d42558409085e0f8c251845b231d01ae10e806a81870564401406b8d86015412085cb00d6128c23184610b4a1de48f7803900ba18d440180c302360544054814505a61d5416683ab020d030e02a824100d6200c36185cb0946118422d805d0ec6130c045857b07de1b2419792a10f6225a447f918f1742071c2e7406b83d20154120805d0c6a1b0c03580c507b614940f48241043a))) (q (ReplayFast.packedGroup 6 0x19c0268065003e1562048c0d301d6024434f40eb81a6127c12180d301d6025407b406580ca038c0f1803081f3034c039c6bb00e502961bc80d3014903de06980eb047e036e0f380da81d71b0c03940d7812a2d02064c28d1645030e3229082817f03c4058c19903f50276129825f0e4e0982048cbeb01de022c04e80910d761b0c0d580950056521c1ef8ccb06f216fc57480fb09a5029e0a881b50745029604b8066813b034c11180668123034c039c115093d00a638e871f0595006641e874b0355000e0818145003e037404e88990122000c0c389a903360b02001c0b1003e040c0a2809d051222640488223032601cc05280030092014c1ed82ab0051000e00f8103029203dc1978019066a27d41ed85f908d61aec36180028033006402b83350bf20ac432940a5803e037400f80a500a6015c02480a707ba09941558c5705a6156c31187830bf1029e19686bb0d86466497040a58cb20f8c4fa83db04ca0aac30682d30eae1c2c03b802b06ba02fa039c01f01ba040c0a2809d1132024432c80a70a4a14a40398019014a092413282ab01860c0c0d583830df102960458339020a0634052807703560f84272813e818709941558303006901ce04880b10206027411180a7011619643b1889905121ebc4b489510186014c033880302260cd419780730bf1029e0588103028a027414488990122088c05380eb0192160406b805301ed035e06b837881d7015c06140c98206007c6f48de50b92030c0298049028e1cf413e85f9066a03da061c0d7073a09ac07540a7803e03740818145016202741448899012208c400c80a70186092418982ab1bca06ac16992e90d8a1be2061d0ed0929029e01089ad027604dc2fc8295077a1ddc19140918162027414482311132040c0a2801f01ba115c1128149009a0484053807f0d7647dc124818f05c6026c28980910ca209aa053c0b1013a2264144810308ae0524090801f044a064c0a280dd07c606ac02c80c30d8603e40158071014e056c1ae83270cae08342e782d90116101c064817a8243007c1128103028a2be43a580f9018702640a3402985a600a204ec0c3003e058c0908053013a03ba07cc10308ae129407c40c38162040c0a280c302ca01341ed815282cb007c11281210352391a090c01f0241030e00f80c302c709ec24c40c3803e030c13d823f00a602ac458808b01d60de466581fb1aae05866ad803082a705641bc40c3803e030c090c27b047d0326267879b0971030e0819315092e088c22b40b1803e05940588103003e030c06481210292086422b4121825a048411440c98206086c22b84972629030e00f810e816305840818145003e03740b18275077208fc24c805302de068c06480b1018609d40a28499025a00ec1dc85dd0c161b1410c818d0e95030e0c981d7040e080c0fc89b10056085c0a9807106ba0cd4061808a82df014c45880ee82c7007c0b1816580a6043a0b1c1d7280105860eb8103028a007c06e837d0406081c1de815b935220da0a2c62f0c52115a09ec80b0dba173a098c75f08221d74249412d8076321411f412782e6200a08fc24b038e274a087c277047d040e0708353003e0d8c1128c9b047e012413b907281c3007c09e810f00a603843a8804d05ca040c9ab8048821f007c0878c9b0091038609e81d90116047c00f81ab0cba04c40878127086609c412491250c6613842fc82fd009204b411280e11226373209fc57b07c61d8c08291e3005624949844131826204f600f813d00a608fa09ec10f007504e619a88028263014c081801f0d120124219827117d64d5a081c0170205047e08f80570207043c00f810301920122081c10f0205049e00f8688823f015c087811f0207007c3448102823f015c087801f023e1234a81812d07b209243de803b044a17cc11e827526ea00c42338494823f015c0878115803e0122087c62f091504361d981fa820b18cc17d82490f0a002a081c0490076014c22f40ff816a03f6032810680b3016425e87270e3e0f9a07bc80300cd007e10e80f703ce007c04a8211043e01c406f40f9a8d220f40d540f783ce007c06dc07100ed036612f872304a500a637c81aa800700ac0c28159011602543b780291bf6000c71c40cb80e2031e40480df04ad007e005801e818b0dd40d540c3866e07bc46382d8817f022c01592b70802170a054c4eb07c1029e4d48034813b02ac45840898356025441e408385ee10ac25d407d8cea0c7202ec4370e8605b202cc4bd05de1c7420b40299c7237ec08a9024804f076c0ec81930696009c19e833b1e41009e0ed81d903263ad41a5402583d60122005c0290016199401380250d860fc4014800b08ca17f42f882591906115a012c00b004e00a4a728029004e002c36180d501a617c42e586c90046016433d90db00fa200c53d8581004a1bcc326864f069215a202cc02901a60354066800b0be2009c36180230d9e0e9433284570de619346608357014e200a012c66508ad002e01385cb0d86008c02c800b0d9e00941d286370c5205844fd845680b3009c361802300ba020c5f283f108c60c0c17d80590091020e02e80290b961b242fc80270d86034c045808908ae020c2f986eb0dda436c268834907fa33040c983ad09da0d6c0d7836681071b0c013808908ae0354069805d0b9600a436480230606) (q (ReplayFast.packedGroup 6 0x2c0028027093e02dc17f4019804e01840108193010a001402a802700e6027400c8017007213a41438ad0810b001402a802700c2006400b81d5003e127c3608acb00e600e408081ab01ca10fa030c055000a006400b80270a01005e00b8005004e01ca00bc00b016e001401c801701023dfa00bc02700aa005c71887271c2d005e08c8038802b005400b4027800a015401382ff09120214005806110460632030c03904d6009c17f88030f7a0354a008085000a1eec00f8c8922b9009e00580b700c202a401380d301aa00e4a0080808153021401c80a9050e0202054c00b0152285403040a9810a208c0304085800a015422b82ff0016022202ac0391006088c005802b0cb2001401c8335065e17e4045876f0f5e25cc494805508ea0db4019836102450156045800b005619640c2836105b200cc65080550071018e0e08ab280c3002c00280391efe02a41294021800a007c121849e800b0014005848f01aa0334081803900420184401826b023e0cd405b808b028600ac26185f90ede018c3c5808506c2095a031c063029e119c19781d8810b07dc0194061807209ac2ee8021000a124424780d5019a00e43de80611006056404281bd0062244c28b81ba80c3001424880210016123c0818039100600ac19a95470f1602dc012811d0e1d0086002800b0056124406a80cd0072045c08d87bd039217e40e581cf01161dbc13581d701721e2c0108031020e229c0f1819300c20c6c1af80c6804317e4015808b0ede0cbc01080690562194c10f80ca83af001406a84910f7a033401c800b0392072c0e7832f04d6123c08181d71ab6018c23381d9a9121774114833119161a8c21041d78072001406680d50016045c24887bd0392073c2fc802b01161dbc08d95490f16041c9a08193280201841af8281018d073e0e58005019a12443de80d5010a00c428b848f007209ac2ee81e3037706ec10e803a83970804002400b8016072609c803883571c4c153407380e606aa044c713011101b603681aa83871c4c21941bd8e260fba0d4c71304e1017602e81aa825f1c4c09741a58e260e9a0cfc71325c1046e08d81aa833b08840d5419b833e06aa0cac7130ab505060a081aa828f1c4c0a341918e260e1a06fc0df035505de0bb81aa830f0e240d541858e2620220c1c183035506060fa81aa82fb1c4c207417b8e0206aa03fc07f035505d61ca81aa82e34eb40d5416f93f206aa0b2c7132335058e54581aa82b71c4ca744153a5be06aa09fc713250504ee3898484826f1c4c92f41359aa606aa090cd970355045e27781aa822b1aac0d54111906a06aa087c7430355041639d81aa81ff1ce40d540f98e6e06aa07bc7330355036e37b81aa81b31ad40d540958e7a06aa03ac71305a50186030803901220fba030c65909861c4c277866b0cca1ce43a1808b00c2002c2fc802b00ea096c1b0809480eb001424884c3007211ac03a80db06c2087c06c40db8ede00cc19b930b124a2474a1e832f05b10186002808b0af612442478103098600e423581e7064e091c0c9802b00c201d406c83e106ba4c2c16c8337124a1e6c4a2891d077e1eb206cc39f00020c041eb406184b60d7404a402580ee3e343ec8f92800b00143608024806b49ec12f4005806a036440480d900c200e400286bb04b2044407f813481b300e44018035066a01c2030c039100600d4277833500e2202201ac00502061b0c2e584a311a20962002c103007200d43f686c300161b6c3bc86e328e600143be83fd01b20b4c03083b904d5036601a86c3001600e41d78259150609aa069c26b007100d601c803501230404135403581b2034c081803908d609ac01a875105a60fbc0488251145609ba06cc66308fe00e41358803006a0ee48ae85010b6a2fb2069c03904d600e401a80eb0426012435d810107de2a0c049c093100500d6081803903ce00d435d86e304b2200c13d915c806b11fc0f49409006a01c401bc03704c5005e00b81068183035c06c800081233dd408b8e28809b1dbc0454039809a024401c86c301a6040c36d82f3009102562e7803301824c2a048c09501de0de4069809701b60254048829701d7043c11240db809a109440440d7852e012204ac04d084a20240158459012a0134192841f084a06ac26185cf0066202c09e8d8701a60124349944f0115030e22c802a812b0244026842503560c9404580950cba0a5c12f40838e0e208c04140a59eea370c2158f868107020c2a0409181ae034c0268425064a00ac06186450122012431292e08123035c01580c30da2034c32c804d084a06ac20f83250986079c2fc80a504b21a4c394896112524c2c0198ba106c21024048917a814b035c01580c304fe029206bc0d300721b0c51840c3814a034c331847f009a040c21287d5018621c4024862b01ae1f5401a80da81871f5432c804d084a107c19284c30d26030c29c807703261f540d583e106ba4c2c1e48bfc81870294069847f009a109419286250d261f540d584c301160254565847707be064c3df930b12462494448891d28960d744f582d8814b196402684250356107c19284c3014a1a4c36180c3005603ac064930b124e2574394813d08b22022064c0c9006503ae015872f12c224a49858b2317421b741f0840a814b034c10f804881231624842404d81f2034c052847f0122) (ReplayFast.packedGroup 6 0x5cc00c801700620edc0a9844329fe53341bd802b020a005407e88b106ba044a018c00b032600bc00c8031030e012c5a88b2317560e4c0fe404b803200e60e380168063006400b81c7032600bc00c80d103f900be4018016803300140458017056a12b4019801905b21e6c017844b030500be00b802b1006001400c82d9011600cc2bb84ad002e0ad496b8925123a4f8c0fe4019800a12b400b82b50042022c019857725ae248447f81530886173c95686d129fd002e00b826b011601b401580db077200642fc802f02e220cc3c98193251e002a00cc0170032049c01c4019800a0ee40808031002e006c06d85b50346068441985530ac61e7c3d180030032058c458804700a2013c02e80dd0262115c313860c80730ee40d94031804204840b783b92a0d008613580178042025c00b4021802e0084013821d0ab1009e00293148043001400b9315002e11fc010804b00c90086024823f0d0a02d405c4017802e11d402a8017088201f40ba802b08b201f402a8017088205d4015819b003e089403380cf0452064c01081e301164e9c53182a915be0dfc7b2836f0a820e6c66983ba8043005c22080550336007c1128069062a0a04154820f007200840134017800a005c02a80730062020c06584bb094205dc08780f9017e087c10c803b00c209ec28d4083800a020a018c00500e6005c018808381c218a405d8248806301541e7803100f901ce00b807d00aa020c1e78073006300c47ba4073803e01cc112408380aa020c383825f04b6038421680f28107037c039823502ee0844094804880e70014070801f011a02cc06c82850f75005e03e83e30196005c0398235010605dc19580010cea0c7404a81290b6502561f18235085604a414c4073802e0f8c03e8055079e0294018c1110185005e02a86590062005c1e78dc3085203cc07f81351f2219d418e81291c2d005e01883e3100205dc07f80010252005a018c07d01f200c4a7f8a628063001402a807d021e03e404a87bd0116332c32c8111005611640008067015602ec2ed80cd01e203bc07485e90062145c0d0821f007601cc1d081c50b9a356c1a89561155d03360028ae715da2b7c2de846f03a1032e02a83cb079a094c408810f037102ce0028145011901f603e80b309b902fe7b583cf084502ee0678066814f029c1bc40b3800a01f44e98b951776015407880e301de03a45d08b2308ba0e3c37082f9131a240c2579521098602cc067803103c6001407480e300fa274c01881b100aa2eec0778b23071e03c45d086e105f2262c4c68b951206548422e84af098612cc2a3853b01664c5420388c31312418c05f80bb055a26b45d585c10a420f8c045819b0cb249c205dc00500aa01f40778bbb16460e3c0788ba10dc20be44c588c3172a2634481952108ba12cc2038547036203a407189d30062145c25784c3016606bc98a80cb017610ec0a8815e817700142ee818f0ca20e8c01686470c52007c29580bb189e1d6a065c8a7053a2fe41868b50817f145c2ee8bbb02860f1c15688a7161a0a745d58bf9031e0c7c5a840b38136019a04fd4f705f101f6002807d013e2e445ce89c500aa02cc07180ef01d22c741c786e105f226244c6898f20c6240c494835102e602fc23383c7099a45b205fc00502e652845c9930d0ada06d41e381430a420f8c23a819a8167001403e8168813f001403e80f108f9025e04b837880fb02cc02a88f300aa02cc03e8beb069a10541bc83f31aae029c182892112a2027a053c00501da039c08481b502a2029c033802d00a60584723409f85f21b44492891d011601542bb8797013e00ac03f949508ad01f6059807d00aa06fc57440b381de03c405f807d13922ea405980ab01d2032c5578173078e013c2338031173e05342fc83f90115032e0e28054816701f458f8ba909b202ca05fc07d0b7a03c458f8ba9032602fc26c82bc817f01542208067036a35ea059c5bd010b0af40c9407d810a01540e2837901de01f2042c4c70b7a558422081b500ce02f4042809d8bbe15dc0454085aac2131c2de8921124623fc47d939f20be101c1f180a680ab001401980bf00aa173c04284ad0b7a027405e808b0aee464c490892311fe23ec82f83e3016655840538407273d02161bc8005006612b40658005006612b4042956101e2173a042c08b006603c419b8579000a021416c879b095a00cc2de809d017a173c02a845d23262f2c491865911f611e41f180c78136069a04ec0c70bf202140598067019a00ac01982d901161e6c24e809d120d033610e817a8197105422095610b9d031e0f380bf0166012408a823f000a173c05a8067095a00ccab081b506f202e6077823c8167001425684c3082a11042e780330aea0d5496b40a9800a35c2042c08b0162064c04281ef01de202c0198005095a16f447c809d81e20152042c0050162092c25694cd01de53fc0a983b7028200cc36880f701f227ec1fa85cf016609645ff801f01f6066a02ac00500a901f65509389157501ce0028b23172a0f845d08073098a11d2039c2a3082e099c152406188321124133846880ab12b426385ce80731eec22b402780fe00ac1ae8235003e089411f865514510086220819b08aa007c600869e803311fc0c0401787ae128403e826280170344019400581a6009c00b80050006007c28040058032)))) (q (q (ReplayFast.packedGroup 6 0x264ab7803d1112217402c812f13f637b202cc00900fa00fc02c89fb20110166004806100fa0264ab7888710e6185c0e9800f007a00fc32c862f0152049c02b851913f6016474182c9029502660a4803f13f638b2031c00900c20524342803f013202bc14d8e2700c60732057c00900c21964ab7806313f60162031c88311460f3c9ac829280c300fc1218049001201f4030404982560122030c9fb1d91012632c814904860122004c14904861964004804981d641ca004c009048600fc0958e9e8013052400480491b16026c02ec047011501260048149007e38440818e0f0d0a10ac44e805f1c0a09dca4840098092028432c80090486014e342822504ee08f2004c03d007e0124050800926ae0974291812b04ee3b92024c61703a500fe02e8063007e01243428053013227ec7b840538092052403184c308e501260318061009200fc7b7801f098603e432c822504f21eea024c11900c600fc0308f6f003e0124029809b015e04c208cc03900ca002a01fc615084e00fc08c865907c6130c0d3806300c2009c7094119884e1854031805d029200fc4fd8e14807f0464238803f240d026604c862f00d104be53981d2816f18bc05b8087008901d60e3812f10062eec045807503260dac0fe412f832604bc0058051164609ac4018193070205141db813f06ce0d6c22341459006064c03a8b51028a04dc0a8833502b217e4a52829f06b60c220a2c8030326002c028807502830a9419a835b0bf104be135800b00a201d408083b9025e200c1978b5106fe3d7a09fc445025d030614e8a330bf1000e06080028193032400140898112000a014c029000504f609e800282771be40014005800a092209bc0050386000a09ac003000a06a202cc059000504be0018005025d04c600288b0824f00141ee4125834a000a091c00508a104860cf80028133001404c40818102000a08fc0051695047600180050329046e0018005028d045e0028b1c822b00140c880028227001423e4111800600145f8410f830a000a083c22f000504164f5800281ff062400140fd82fa000a07dc3d5000503e63d5800281ef00144e240f5a262000a079d13b000503b693c800281cf541400140e5a20a000a070c1650005037e821800281b700141a840d9a6da000a06ad1790005034e002815b00050346a438002819b17b400140cba89e000a062d435000502fe3db80028177000c002813e8173343400140b78276000a05ac003000a04da059c003000a1b2a055c72b0005029621a8002813f30dc00140978d32000a04accbf0005024e6738002812332f4001408d9956000a043c003000a4d3a042d0af0005020e36b800280ff1b54001407d8e3a000a03ac291000501ce38a800280db1c8c001406b8d36000a034c00513e2000a033c0051559019626d800280c71c9c00140618e42000a02ec71b0005015626f800280a3138c001404f800a2e42025c7290005011e32e8002807313940014037816e000a017c6dd0005008600284ac80371cb40014019851a000a00bc075000500563978002801700145ca4003800a0054256800b03de00dc2e7800305b21e7400d80330b7a064c4658397131a495c481801880070054005800310160eb4002800b002a07bc01b85cf0dc212b400b8d190a7a00ca001c005002a092c01089d902fe00dc00d8003002e00cc21b8093005e2b540438151032e4adc2fc814303d900de0c98005002a00dc405801b095a00cc2de800b057a07ba01bc1010041006e0028015056a005a001c005002a12b401985bd0006202c005808503dd000e00a8017000602442e74003802e09ac0028015095a000c4c6898f120624a40199193003314ec9cf4003805e005400580191242006c3688002803700140f784ad29a61f140c94019802a00cc00581ef049632440c992b711962b5416c40039246000c0c9800511fe005425680330b7a00bc00c8151001607bc3e2939f080e14ec2a284a907460f0492b9315067e06741164019802e005413581010b9e001400a84ad2ac200ca00ac0171006001400b801b035a006400a828b054a0cd4035401b800a006401c8b95002e006c2658ba1021200dc017847502b200b201bc039002e0544031401b800a00e400d8ba10212006400b80150516002c7bf818d1006054423a84508037001400a803900162eec1c78b950036005a00cc005002a00e40058bbb071e2e5400b84c3003203145d0801b8dc234642a2809e8033022c01c800b177615ec00c8bab024a001400a803900162eec1c78b9513162474081802f0b02483c3b1954326e200ac68e85f88033005c00d80191005006e002803900162eec5ca8015071e0e341f285c1098627544e88017051633a41b882f90b261f0c3e086df003615bc825890f080a23f200dc1030ee21dcc49b88d706ca11a200cc03900162eec4c5891d1a6207f200ac01500722c8a00ac0170072002c00a83e10032063401b801680330014135880302e603d44588047009e048c0cb8101086e054200ac005002e09ac401817301ea00e40058bbb032601fc04580151162201c02781970b022eac3f981fc802b001401c800b1776005c045826b01ea01fc00a89fb0006006c0bd80190063079c2fc40198326200c13587f3175616042e48a970a650056002803b05b60962005c08b000a002c0108193005e) (q (ReplayFast.packedGroup 6 0x16f422e8094801300b4081816c800f008401e811301ee001c033817301c603a4004858108ce1132004c11301e2044400380670012047c005808f1922249448e808b001b28ec0fe4009800e0cbc0334007838a002a002c7c501e9000e3ea800180021964002802b0006022c01b8039004200cc03585c500aa53b40e890351796249c16c876f0f2e25742fc81ef01be0ca436894ff06f1000600080050056000c01b8035003e00ac01d803f02060932000c0050056000c000802100d6001c10e8009256e022c01b8035206a0b3c3b7818f0a6e17e2003c003001200140034009800a00ac000802100d6000c28c83bf0019000600280030002002403a802b01161db40078011002a011c039806d013601247c782250ffa045a00ac45905a900468088ed12052011c515400f8056022c3b6806b001b00dc81a40098002001400180078056022c01b8035004a011c0368107252a3b4a000c02b000a000c04581e70bf20d843b7800105a201b416a4005800e0014015808b0ede00c2003c00d0012001c008400d804e001c006803704bd00360068005000e009c00a80090056000c045876f0eda17e401483fb1102221c84a8873008a0b7401b8f871d1253140a5800f0c82235479a81491c610116003802b000a009c045876f000600a41fd8881212a003400a8009006e03447c38fb104563cd40a48e3103a6028409580528053009c00380371d9d0056310861f1d890036015803d0b8a003403a80270012001c002869300060efc0198045026e024c00a82ef005217e2022c027000e0014015808b006e1db480792951d9d009e0048007000a00ac03e808b0eda011c00880371d4a4a547ba40118da2040c044400d80a200f2004c007000a1a4c0158003001a052408d860f0c5e01342fc8059002200240278027008a012a013c05f004e031a02fc065018d013e010804f0b8a38ac177804b1d8e35848038d6311aa1f5c4ae846d01461662008c075002101660158005001a01342fc8139098601342fc86930012012c4b08929008a00842e2807a808b256c48e8327066a022c02280670a1e047a022c959112202440c9400d801a00ac0268004801b17e400680398056116408740278072002a006c0050d2600ac010800d010e18bc0138045009f015401940458042171404583bf00f6248c49388fb12ba197c065845d031e173c04d8452804f0034043862f000a000c0158011802a0efa006c02b0042171411f80bd000e00143498003001a0144022801111f611ec32f83e308ba173c084802702da063c1df40118042014400840458042014402288fb12b2032c045404580420144073847b256e0f8c00ad37110050036010823f017a1a4c0158003019e00340548065002a23ec07392b726e20cdc0198431124e257407d808a802b008403280118b8a0042006c02b00421714003800d0b9e03fc22e865f11f60046491807a801b0c640444007800a02ec349802b0cb2034c312867f0d06013c05980dd002a022c090876f002217e41938335000e03fc09e82d9066e012c88d850e800f034c33f804f0166037400a802b0176189434286810d060484002808b0ede1dac1118219002201642fc8335064e1d943398659006e3a4c415882f0f260df402280e51afe25a445f853103c2001c7758c5d00322c52003c643110222241f485ef10ba36cc003800d00f101660c68125008b3b546fc8f0d00be079200ac0d3009e02cc06e86590d2600ac01e807500a202042e2801512c224a403d401186320112002c0050022013e312821f02350046008803d00ea013c01584f1011617e401e805100ea0b643cd89070065013e19380630115004600286930056000c02780210b8a01640048115047e19fc10881e70022202c5f580ef0b9e07ec22e819300e215546844059800600dc817404f800a000c02782d5079e3e12027c02b0012045411f867f03ce17e41b082d100fa0fda002c061005600142e2804f124625ac03484c300ca0144088809b016e01640d34069805601a42fc836100f702740194069864e0cd404594ed156644bc5a84061800600dc12b4005809e248c059802b000600f4030800b019e0b1c2df8005010a28ac26440618186008202cc04f12d619643d7808a809f224434980590055012600c8ea314563dca002c0210166040c05480b70c5e013c034808701ba045c00c802f1f1d000e3b180030cb200ac04587af12d6224410f811d017a0124002869300b31f7402c8192809300f4028806b08250016001821f023a02f43b186590056022c3d7896b0c4e033c0308121000a46648f886450a320cd401b804902763b4c80984c308260faa030c003043e047405e87630cb2022c3d7896b00c217e4015810f06c20084019806b00aa104a030c003043e086411182bb05ea0cd401b80491da63a347848df700be062c03d4003800601c4087400380c2000c046862d010e04a4044408d85e600ec01b89fb094d018e16c879b011a00ca030c06105e60472030c02b0bf201841b0810e80c302d4015802100d6035c0004003806e00ac01e80510116171403a876300c6018405a800280c70c9c16c879b24b600ca030c0bd0ec600ac045803d00ea014403585c50826248ca76803280b31efc1ae802100d61f6a024c02b00d6036a01ec07500410026024800900c2185c03e803f00c6) (ReplayFast.packedGroup 5 0x2a940048abb29fe1b440278055155e04045504009800e2acc02e892112a200dc0c940078332064c00580130022001c0048ba10116013400ec0ef1645002600580f0800f002c0788119001604d4077800701fa0022008c00100262bb402e8925003a2bac2e485810022022a00ec3350bf201140454013866a002c01185f9003e004c00e80e302e60f1c0748466803b000400585f9003e01dc00b8013065e1f240458023002a04445768adf005a1e6c92d87630039005618c800e8027022c0308027005a53b4492891d00262bac51d94ac8027009c01694ed125a239400581b502a20cbc0778173032e05e40a1801318ce00545904061849e002c5768bab065e03bc3b9817916a2032402c400982820022003d561000d016e02d80068007000c695405f8b36002202ec305000d016683c800880ab0024076800680a7348c003405181c2001a027c10b000d013600380d50011012e05c800680934e640034045a1c6001a01fc0ab000d00f605280068073027c003403799d2002201ac3e5000d00ce22e800680631704003402d8b7a001a015c38b001100a61bf8008804f0154003402583820022010c1c50011007e1ad800880330e04004401580320022009c3d10011003e0048075001d00460038065017d003e0cc80f117d62684053800f000e1964045857b06f22bb41828925123a448ca56400f8012001c0328adb003201747bb400d836e0022005c075001302c400380330012002c0f794ff00221b4495785cf097e007a004c001000e005401980550b7a0b6404585770f3653b4492891d002600343b187ad019a1964004400d800e004c16c8033001e022c02a85bd29da249448e800b03de1f2420e85c9001a4ada009c00705b200cc058808b00aa16f400994ec801f022c003800f0b9e00cc02a85bd0162002c0f794ed124223fc01083b9013e202a010c007006601542de94ed001e173c49088ff0496002c0f786af0d7e26a43e488330da24ab2007c015006602c4007801f820203c404086d1096e200c00f8151000e01542de808b000653b401589270246257432c801a803f001c2de8085124e2574079808a801f02c408080f10102005401982d9001e04dc26080070b7a022c001879b018a00ac06686930ec60552007c0b1002a03c401982d91006003c004401585b200540848007006616f40428925123a04140454015800e0044203803300aa45ac2e74011800e00cc02a85bd11fe248404e400982a20564004400f800e01542de808b0cb20742005c007101a064c01985bd00aa002c086806e8017064c019800b0b9e003c080880a801f001c0c9803300aa16f415e400b800e))) (q (q (ReplayFast.packedGroup 4 0x3c7400a8ba1003a00243cd816b04ba00bc02d801b081a19640f3809b044a458c6e0889d1d4100a6003800100162d44045801300220064001876313aa27440138e591caa040c0ab8a5f10460ee4a658e571c760aec72f8b231756187c5e9808300fe4932001c0090ec62d44013808b0286062c01488bf12d2036404d80031b7614740818db8805300240a1876301161e6c0b583071b42030200cc0290325002e00383790032002c07780c8803300240108019088a003a00ccba101de2c8c00c8693007d006600083b70f9246d4077819316461eec00c81e706de007c2fc401b8036255c4ad88ff123a2a5425840278986003c0884023802a2e82009c023002603bc00840238002001c3e482b706f1004e0bc800714be008c0098f6880470004003800903ce0aec04587c90326004c7528023004e1d8c19082f51e9a398c099804103be221c439814b0096026c0c58dc2804f000420d8f9302924d5c3108e170142074a011c00700023a944f6823f025a00ec067869306823dd40ae82df1cc61bfc2a18f9300862eac2dc80c48027002401080c88023001c1bc400b80420026003800b156601440168009002a2abc0088aa1011653b449088ff00710046003800b033203bc54e40098116001c559805d124e2574492891d0aea066454e80472246) (ReplayFast.packedGroup 3 0x840048001019200340778aec8003002401080010012002c013808b0afa1f245a8816b0f3600640018059208e25a44b588bf20c60c1c0c9801f068a0d0c2fc800f00222eac01e80530045004600087850039003e000802707c6040c0248f7d0f0a2eaa001c00b16a2004c008801913a6009c01480030206015c0078f5f28122e844118b23005e3dea001c001000e0024014800b16a2022c2be801900061d8c3cd80270f9200745d5815f0a1600c401e801b002a343c23485211742064c16e890900660bac7a2401d800217246d8841d031e1a4c023809680370024003857d00162d440458011004e142c28c803502be)) (q (ReplayFast.packedGroup 1 0x415d8a5e8003002401280070002000c2fc808b00be059c0c98009005600140f3809b0159000e0c983270bf2007c000801700ed000600480250012) (ReplayFast.packedGroup 0 0x70006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40794 : (runProg 6 (evenMask 217) (s40794,get4 s40794 0) p40794).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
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
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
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
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 30] [40] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6593 := (m.poolC false [29, 57] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [33, 54] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6653 := (m.poolC false [39, 51] [40] 0 0 (by decide))
  have Z6655 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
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
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h22 h64 h71 h78 h84 h88 h92 h93 h112 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u80 := (R u16 Z777 16)
  have u20 := (R u84 Z989 84)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s40794 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3205,Z7813,(R u1 Z3 1)⟩,⟨(R Z960 u20 20),Z4423,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1780,(R Z5439 u22 22),Z1780,Z1780⟩,⟨(R u113 Z2514 113),(R Z6916 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z172,Z3488,Z172,Z172⟩,⟨(R u71 Z1191 71),Z4864,(R u71 Z1191 71),(R u71 Z1191 71)⟩,⟨Z1970,Z5980,Z1970,Z1970⟩,⟨(R u113 Z2712 113),(R Z7277 u64 64),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u71 Z346 71),Z3683,(R u71 Z346 71),(R u71 Z346 71)⟩,⟨Z1371,(R (R (R Z5093 u14 14) u22 22) u78 78),Z1371,Z1371⟩,⟨(R Z2096 u112 112),Z6440,(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨Z2831,(R Z7545 u64 64),Z2831,Z2831⟩⟩,⟨⟨(R u107 Z558 107),Z3876,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1574,(R (R Z5157 u14 14) u78 78),Z1574,Z1574⟩,⟨(R u107 Z2272 107),(R Z6698 u64 64),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z2989,(R Z7678 u88 88),Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3244,(R Z7839 u64 64),(R u65 Z25 65)⟩,⟨(R u84 Z1031 84),(R Z4632 u112 112),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1838,(R Z5574 u124 124),Z1838,Z1838⟩,⟨(R u49 Z2531 49),Z7005,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z194,Z3545,Z194,Z194⟩,⟨Z1258,(R (R Z4907 u14 14) u78 78),Z1258,Z1258⟩,⟨Z1993,Z6044,Z1993,Z1993⟩,⟨(R Z2757 u22 22),(R Z7431 u88 88),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨Z372,Z3758,Z372,Z372⟩,⟨Z1403,(R (R Z5109 u14 14) u78 78),Z1403,Z1403⟩,⟨Z2177,(R (R Z6490 u64 64) u88 88),Z2177,Z2177⟩,⟨Z2852,(R Z7587 u64 64),Z2852,Z2852⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4122 u14 14) u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1590,(R (R (R Z5173 u14 14) u78 78) u112 112),Z1590,Z1590⟩,⟨(R u109 Z2316 109),Z6787,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u107 Z3041 107),Z7706,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z3313 u112 112) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1127,(R (R (R Z4753 u14 14) u22 22) u78 78),Z1127,Z1127⟩,⟨Z1875,(R Z5713 u93 93),Z1875,Z1875⟩,⟨(R u49 Z2587 49),Z7194,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z270 u22 22),Z3574,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1314,(R Z4991 u93 93),Z1314,Z1314⟩,⟨Z2043,(R Z6188 u88 88),Z2043,Z2043⟩,⟨Z2779,Z7466,Z2779,Z2779⟩⟩,⟨⟨Z455,Z3800,Z455,Z455⟩,⟨Z1471,(R (R Z5125 u14 14) u78 78),Z1471,Z1471⟩,⟨(R u43 Z2216 43),Z6593,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2880,(R Z7634 u88 88),Z2880,Z2880⟩⟩,⟨⟨(R u16 Z794 16),(R (R Z4154 u14 14) u78 78),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R Z1622 u93 93),(R (R Z5189 u14 14) u78 78),(R Z1622 u93 93),(R Z1622 u93 93)⟩,⟨(R u45 Z2334 45),(R Z6826 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u45 Z3117 45),Z7772,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3372,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1150,Z4776,Z1150,Z1150⟩,⟨(R u109 Z1918 109),Z5792,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2651 u20 20),(R Z7236 u88 88),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R Z299 u78 78),Z3617,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1338,(R (R (R Z5062 u14 14) u78 78) u93 93),Z1338,Z1338⟩,⟨Z2064,Z6340,Z2064,Z2064⟩,⟨Z2807,(R Z7503 u88 88),Z2807,Z2807⟩⟩,⟨⟨Z509,Z3831,Z509,Z509⟩,⟨Z1532,(R (R (R Z5141 u14 14) u78 78) u93 93),Z1532,Z1532⟩,⟨(R u107 Z2237 107),Z6653,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2942,(R Z7662 u88 88),Z2942,Z2942⟩⟩,⟨⟨(R (R Z905 u20 20) u22 22),(R (R (R Z4180 u14 14) u78 78) u124 124),(R (R Z905 u20 20) u22 22),(R (R Z905 u20 20) u22 22)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5270,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2490 49),Z6859,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3182 u64 64),Z7789,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3209,Z7820,(R u1 Z8 1)⟩,⟨(R u84 Z970 84),Z4492,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u43 Z1789 43),(R Z5490 u22 22),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2518 113),(R Z6970 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3495,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R Z1196 u88 88),Z4872,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1979,Z6000,Z1979,Z1979⟩,⟨(R u113 Z2719 113),(R Z7286 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u71 Z350 71),Z3707,(R u71 Z350 71),(R u71 Z350 71)⟩,⟨(R Z1384 u28 28),(R (R (R (R Z5097 u14 14) u22 22) u78 78) u112 112),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R Z2101 u112 112),(R Z6460 u88 88),(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨Z2835,(R Z7563 u64 64),Z2835,Z2835⟩⟩,⟨⟨Z567,Z3882,Z567,Z567⟩,⟨Z1578,(R (R Z5161 u14 14) u78 78),Z1578,Z1578⟩,⟨(R u45 Z2299 45),(R Z6712 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z2994 u124 124),(R Z7682 u88 88),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3255,Z7844,(R u65 Z29 65)⟩,⟨(R Z1063 u22 22),(R Z4656 u112 112),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1850,Z5590,Z1850,Z1850⟩,⟨(R u113 Z2551 113),(R Z7021 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3550,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1279,(R (R Z4911 u14 14) u78 78),Z1279,Z1279⟩,⟨Z2008,Z6068,Z2008,Z2008⟩,⟨Z2762,Z7436,Z2762,Z2762⟩⟩,⟨⟨(R u71 Z383 71),Z3762,(R u71 Z383 71),(R u71 Z383 71)⟩,⟨(R u92 Z1442 92),(R (R Z5113 u14 14) u78 78),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨Z2198,Z6510,Z2198,Z2198⟩,⟨(R Z2861 u64 64),Z7601,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z750 u7 7),(R (R Z4134 u14 14) u78 78),(R Z750 u7 7),(R Z750 u7 7)⟩,⟨Z1604,(R (R Z5177 u14 14) u78 78),Z1604,Z1604⟩,⟨(R u109 Z2321 109),Z6797,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3047 u124 124),(R Z7711 u64 64),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3318,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1131,(R (R (R Z4757 u14 14) u78 78) u93 93),Z1131,Z1131⟩,⟨Z1879,(R Z5756 u112 112),Z1879,Z1879⟩,⟨(R u113 Z2604 113),(R Z7201 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z276,Z3589,Z276,Z276⟩,⟨Z1324,Z5012,Z1324,Z1324⟩,⟨Z2052,Z6220,Z2052,Z2052⟩,⟨Z2783,Z7476,Z2783,Z2783⟩⟩,⟨⟨Z483,Z3813,Z483,Z483⟩,⟨Z1475,(R (R Z5129 u14 14) u78 78),Z1475,Z1475⟩,⟨(R u43 Z2224 43),Z6608,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z2890 u88 88),(R Z7638 u88 88),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R u16 (R Z798 u14 14) 16),(R (R Z4162 u14 14) u78 78),(R u16 (R Z798 u14 14) 16),(R u16 (R Z798 u14 14) 16)⟩,⟨Z1627,(R Z5209 u22 22),Z1627,Z1627⟩,⟨(R u109 Z2361 109),Z6834,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u109 Z3134 109),Z7776,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3378,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1157,Z4814,Z1157,Z1157⟩,⟨Z1939,(R Z5802 u112 112),Z1939,Z1939⟩,⟨Z2666,Z7242,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z331 71),Z3633,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1343,(R (R Z5066 u14 14) u78 78),Z1343,Z1343⟩,⟨Z2068,(R Z6356 u88 88),Z2068,Z2068⟩,⟨Z2815,(R Z7510 u88 88),Z2815,Z2815⟩⟩,⟨⟨(R u43 Z519 43),Z3858,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1556,(R (R (R (R Z5145 u14 14) u78 78) u93 93) u124 124),Z1556,Z1556⟩,⟨(R u107 Z2241 107),Z6664,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2950,(R (R Z7666 u64 64) u88 88),Z2950,Z2950⟩⟩,⟨⟨(R u84 Z921 84),(R (R Z4188 u14 14) u78 78),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1755,(R Z5280 u112 112),Z1755,Z1755⟩,⟨(R u49 Z2496 49),Z6869,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3189,Z7794,Z3189,Z3189⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3234 u64 64),Z7828,(R u1 Z14 1)⟩,⟨(R u92 (R u84 Z1017 84) 92),Z4600,(R u92 (R u84 Z1017 84) 92),(R u92 (R u84 Z1017 84) 92)⟩,⟨(R u107 Z1815 107),(R Z5521 u93 93),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2523 49),(R Z6976 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u84 Z181 84),Z3501,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1221,(R Z4884 u112 112),Z1221,Z1221⟩,⟨Z1985,Z6008,Z1985,Z1985⟩,⟨Z2731,(R Z7292 u64 64),Z2731,Z2731⟩⟩,⟨⟨(R u16 Z364 16),Z3716,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u92 Z1389 92),(R (R (R Z5101 u14 14) u22 22) u78 78),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6468 u88 88),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2839,(R Z7567 u88 88),Z2839,Z2839⟩⟩,⟨⟨(R u92 Z605 92),Z3886,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1582,(R (R Z5165 u14 14) u78 78),Z1582,Z1582⟩,⟨(R u45 Z2308 45),Z6725,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z2998 u124 124),(R (R Z7686 u64 64) u88 88),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3262,Z7849,(R u65 Z34 65)⟩,⟨Z1071,(R Z4696 u112 112),Z1071,Z1071⟩,⟨Z1859,Z5613,Z1859,Z1859⟩,⟨(R u113 Z2555 113),(R Z7030 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3557,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1301 u93 93),(R (R Z4915 u14 14) u78 78),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨(R Z2021 u7 7),Z6080,(R Z2021 u7 7),(R Z2021 u7 7)⟩,⟨Z2770,Z7453,Z2770,Z2770⟩⟩,⟨⟨Z406,Z3767,Z406,Z406⟩,⟨(R u92 (R u84 Z1450 84) 92),(R (R Z5117 u14 14) u78 78),(R u92 (R u84 Z1450 84) 92),(R u92 (R u84 Z1450 84) 92)⟩,⟨Z2202,Z6572,Z2202,Z2202⟩,⟨Z2867,(R Z7617 u64 64),Z2867,Z2867⟩⟩,⟨⟨(R u71 Z767 71),(R (R Z4142 u14 14) u78 78),(R u71 Z767 71),(R u71 Z767 71)⟩,⟨Z1608,(R (R Z5181 u14 14) u78 78),Z1608,Z1608⟩,⟨(R u109 Z2325 109),Z6812,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3075 u28 28) u64 64),(R Z7726 u64 64),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3324,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1141,(R (R Z4761 u14 14) u78 78),Z1141,Z1141⟩,⟨Z1885,Z5760,Z1885,Z1885⟩,⟨(R u113 Z2614 113),(R Z7226 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z286,Z3598,Z286,Z286⟩,⟨(R Z1328 u28 28),(R Z5018 u124 124),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2056,(R Z6304 u88 88),Z2056,Z2056⟩,⟨Z2787,Z7484,Z2787,Z2787⟩⟩,⟨⟨Z495,Z3821,Z495,Z495⟩,⟨Z1488,(R (R (R Z5133 u14 14) u78 78) u112 112),Z1488,Z1488⟩,⟨(R u107 Z2228 107),(R Z6628 u64 64),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u49 Z2902 49),(R Z7653 u88 88),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4169 u14 14) u78 78) u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1647 u28 28) u64 64),Z5225,(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6849,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u109 Z3145 109),Z7780,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨Z141,Z3415,Z141,Z141⟩,⟨Z1166,(R Z4835 u124 124),Z1166,Z1166⟩,⟨Z1956,Z5819,Z1956,Z1956⟩,⟨(R Z2675 u124 124),Z7259,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u71 Z335 71),Z3642,(R u71 Z335 71),(R u71 Z335 71)⟩,⟨(R u92 Z1347 92),(R (R (R Z5070 u14 14) u78 78) u124 124),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨Z2079,Z6380,Z2079,Z2079⟩,⟨Z2819,Z7520,Z2819,Z2819⟩⟩,⟨⟨(R u107 Z542 107),Z3862,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R Z1566 u78 78) u93 93),(R (R Z5149 u14 14) u78 78),(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,⟨(R u43 Z2245 43),Z6676,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2960,(R Z7670 u88 88),Z2960,Z2960⟩⟩,⟨⟨(R u84 Z925 84),(R Z4337 u22 22),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1770,(R Z5293 u112 112),Z1770,Z1770⟩,⟨(R u113 Z2506 113),(R Z6873 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3196,(R Z7802 u64 64),Z3196,Z3196⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3238,Z7834,(R u65 Z21 65)⟩,⟨(R u92 (R u84 Z1024 84) 92),Z4620,(R u92 (R u84 Z1024 84) 92),(R u92 (R u84 Z1024 84) 92)⟩,⟨(R u107 Z1828 107),(R Z5546 u112 112),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2527 49),Z6983,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z185,Z3519,Z185,Z185⟩,⟨(R Z1225 u22 22),Z4899,(R Z1225 u22 22),(R Z1225 u22 22)⟩,⟨Z1989,Z6022,Z1989,Z1989⟩,⟨Z2746,(R Z7422 u64 64),Z2746,Z2746⟩⟩,⟨⟨(R u16 Z368 16),Z3733,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R u92 Z1393 92),(R (R Z5105 u14 14) u78 78),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨Z2155,(R Z6476 u88 88),Z2155,Z2155⟩,⟨Z2844,(R Z7576 u88 88),Z2844,Z2844⟩⟩,⟨⟨Z618,(R (R Z4052 u14 14) u78 78),Z618,Z618⟩,⟨Z1586,(R (R (R Z5169 u14 14) u78 78) u124 124),Z1586,Z1586⟩,⟨(R u45 Z2312 45),Z6759,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u43 Z3007 43),Z7699,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3299,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1091,Z4716,Z1091,Z1091⟩,⟨Z1866,(R Z5667 u112 112),Z1866,Z1866⟩,⟨Z2574,(R Z7036 u64 64),Z2574,Z2574⟩⟩,⟨⟨(R u65 Z237 65),Z3566,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1306 u93 93),(R (R Z4919 u14 14) u78 78),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2034,Z6096,Z2034,Z2034⟩,⟨Z2775,Z7458,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z437 65),Z3793,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R u92 Z1462 92) u124 124),(R (R Z5121 u14 14) u78 78),(R (R u92 Z1462 92) u124 124),(R (R u92 Z1462 92) u124 124)⟩,⟨Z2206,Z6584,Z2206,Z2206⟩,⟨Z2872,(R Z7629 u64 64),Z2872,Z2872⟩⟩,⟨⟨(R u16 Z784 16),(R (R Z4149 u14 14) u78 78),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1618,(R (R (R Z5185 u14 14) u78 78) u112 112),Z1618,Z1618⟩,⟨Z2329,(R Z6822 u88 88),Z2329,Z2329⟩,⟨Z3105,(R Z7732 u64 64),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3352,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1145 u88 88),(R (R (R Z4765 u14 14) u78 78) u124 124),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1889,Z5770,Z1889,Z1889⟩,⟨Z2628,(R Z7232 u88 88),Z2628,Z2628⟩⟩,⟨⟨(R Z295 u78 78),Z3613,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u92 Z1334 92),(R (R (R Z5058 u14 14) u22 22) u78 78),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨Z2060,Z6328,Z2060,Z2060⟩,⟨Z2795,Z7490,Z2795,Z2795⟩⟩,⟨⟨Z505,Z3827,Z505,Z505⟩,⟨Z1519,(R (R Z5137 u14 14) u78 78),Z1519,Z1519⟩,⟨(R u107 Z2233 107),Z6644,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u113 Z2928 113),(R Z7657 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4174 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1675 u80 80) u88 88),Z5248,(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6853,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3176,Z7784,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3460,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1187,Z4859,Z1187,Z1187⟩,⟨Z1965,Z5956,Z1965,Z1965⟩,⟨(R u49 Z2694 49),(R Z7264 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u71 Z342 71),Z3671,(R u71 Z342 71),(R u71 Z342 71)⟩,⟨Z1352,(R (R (R Z5089 u14 14) u22 22) u78 78),Z1352,Z1352⟩,⟨Z2087,Z6420,Z2087,Z2087⟩,⟨Z2823,Z7533,Z2823,Z2823⟩⟩,⟨⟨(R u107 Z551 107),Z3868,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R Z1570 u78 78) u93 93),(R (R Z5153 u14 14) u78 78),(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨(R u43 Z2249 43),(R Z6686 u64 64),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2971,(R Z7674 u88 88),Z2971,Z2971⟩⟩,⟨⟨Z936,(R (R Z4360 u22 22) u124 124),Z936,Z936⟩,⟨Z1775,(R Z5431 u22 22),Z1775,Z1775⟩,⟨(R u113 Z2510 113),(R Z6882 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3201,Z7808,Z3201,Z3201⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3206,(R Z7816 u64 64),(R u1 Z4 1)⟩,⟨(R u84 Z967 84),Z4455,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1781,(R (R Z5440 u22 22) u124 124),Z1781,Z1781⟩,⟨(R u113 Z2515 113),(R Z6945 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u84 Z173 84),Z3489,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1192,(R Z4865 u124 124),Z1192,Z1192⟩,⟨Z1973,(R Z5984 u88 88),Z1973,Z1973⟩,⟨(R u113 Z2713 113),Z7280,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u71 Z347 71),Z3684,(R u71 Z347 71),(R u71 Z347 71)⟩,⟨(R Z1381 u28 28),(R (R (R Z5094 u14 14) u22 22) u78 78),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R Z2097 u112 112),Z6444,(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨Z2832,(R Z7551 u64 64),Z2832,Z2832⟩⟩,⟨⟨Z559,Z3878,Z559,Z559⟩,⟨Z1575,(R (R Z5158 u14 14) u78 78),Z1575,Z1575⟩,⟨(R u107 Z2277 107),(R Z6700 u64 64),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z2990,(R Z7679 u88 88),Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3246,(R Z7841 u64 64),(R u65 Z26 65)⟩,⟨(R u92 (R u84 Z1035 84) 92),Z4636,(R u92 (R u84 Z1035 84) 92),(R u92 (R u84 Z1035 84) 92)⟩,⟨Z1841,(R (R Z5578 u112 112) u124 124),Z1841,Z1841⟩,⟨(R u49 Z2532 49),(R Z7008 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u1 Z199 1),Z3546,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1261,(R (R Z4908 u14 14) u78 78),Z1261,Z1261⟩,⟨Z1994,Z6048,Z1994,Z1994⟩,⟨(R Z2758 u22 22),(R Z7432 u88 88),(R Z2758 u22 22),(R Z2758 u22 22)⟩⟩,⟨⟨(R u16 Z373 16),Z3759,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1412,(R (R (R Z5110 u14 14) u78 78) u112 112),Z1412,Z1412⟩,⟨Z2178,(R (R Z6492 u64 64) u88 88),Z2178,Z2178⟩,⟨Z2853,Z7597,Z2853,Z2853⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4124 u14 14) u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1591,(R (R Z5174 u14 14) u78 78),Z1591,Z1591⟩,⟨(R u109 Z2317 109),Z6791,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u107 Z3042 107),Z7707,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3314 u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1128,(R (R Z4754 u14 14) u78 78),Z1128,Z1128⟩,⟨Z1876,(R Z5716 u93 93),Z1876,Z1876⟩,⟨(R u49 Z2588 49),Z7196,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z271 u14 14) u22 22),Z3575,(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨Z1315,Z4992,Z1315,Z1315⟩,⟨Z2049,Z6208,Z2049,Z2049⟩,⟨Z2780,(R Z7467 u64 64),Z2780,Z2780⟩⟩,⟨⟨Z459,Z3803,Z459,Z459⟩,⟨Z1472,(R (R Z5126 u14 14) u78 78),Z1472,Z1472⟩,⟨(R u43 Z2219 43),(R Z6598 u64 64),(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨Z2883,(R Z7635 u88 88),Z2883,Z2883⟩⟩,⟨⟨(R u16 Z795 16),(R (R Z4156 u14 14) u78 78),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1623,(R (R (R Z5190 u14 14) u78 78) u124 124),Z1623,Z1623⟩,⟨(R u45 Z2335 45),(R (R Z6828 u64 64) u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u45 Z3119 45),Z7773,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3373,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1152,(R Z4779 u112 112),Z1152,Z1152⟩,⟨(R u109 Z1924 109),Z5796,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2660,(R (R Z7237 u64 64) u88 88),Z2660,Z2660⟩⟩,⟨⟨(R u71 Z328 71),Z3618,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1339,(R (R Z5063 u14 14) u78 78),Z1339,Z1339⟩,⟨Z2065,(R Z6346 u64 64),Z2065,Z2065⟩,⟨Z2809,(R Z7505 u88 88),Z2809,Z2809⟩⟩,⟨⟨(R Z510 u78 78),Z3833,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R Z1540 u14 14) u22 22),(R (R (R Z5142 u14 14) u78 78) u93 93),(R (R Z1540 u14 14) u22 22),(R (R Z1540 u14 14) u22 22)⟩,⟨(R u107 Z2238 107),Z6655,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2946,(R Z7663 u88 88),Z2946,Z2946⟩⟩,⟨⟨(R (R Z906 u20 20) u22 22),(R (R Z4182 u14 14) u78 78),(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨Z1731,(R Z5272 u112 112),Z1731,Z1731⟩,⟨(R u49 Z2491 49),(R Z6862 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R Z3184 u64 64),(R Z7790 u64 64),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3210,(R Z7822 u64 64),(R u1 Z9 1)⟩,⟨(R u84 Z971 84),Z4556,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u43 Z1801 43),(R Z5510 u93 93),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2519 113),(R Z6973 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z178,Z3496,Z178,Z178⟩,⟨Z1209,Z4876,Z1209,Z1209⟩,⟨Z1981,Z6005,Z1981,Z1981⟩,⟨(R u113 Z2720 113),Z7288,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u71 Z351 71),Z3708,(R u71 Z351 71),(R u71 Z351 71)⟩,⟨(R Z1385 u28 28),(R (R (R Z5098 u14 14) u22 22) u78 78),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6464 u88 88),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2836,Z7564,Z2836,Z2836⟩⟩,⟨⟨(R u16 Z576 16),Z3883,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1579,(R (R (R Z5162 u14 14) u78 78) u124 124),Z1579,Z1579⟩,⟨(R u45 Z2300 45),(R Z6719 u88 88),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z2995 u124 124),(R Z7683 u88 88),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3258,(R Z7845 u64 64),(R u65 Z30 65)⟩,⟨(R Z1064 u22 22),(R Z4676 u112 112),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1853,Z5594,Z1853,Z1853⟩,⟨(R u113 Z2552 113),Z7022,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3551,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1280,(R (R Z4912 u14 14) u78 78),Z1280,Z1280⟩,⟨Z2017,Z6070,Z2017,Z2017⟩,⟨Z2764,Z7438,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z386 71),Z3763,(R u71 Z386 71),(R u71 Z386 71)⟩,⟨(R u92 (R u84 Z1444 84) 92),(R (R Z5114 u14 14) u78 78),(R u92 (R u84 Z1444 84) 92),(R u92 (R u84 Z1444 84) 92)⟩,⟨Z2199,(R Z6530 u64 64),Z2199,Z2199⟩,⟨(R Z2864 u64 64),(R Z7604 u64 64),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u71 Z761 71),(R (R Z4136 u14 14) u78 78),(R u71 Z761 71),(R u71 Z761 71)⟩,⟨Z1605,(R (R (R Z5178 u14 14) u78 78) u112 112),Z1605,Z1605⟩,⟨(R u109 Z2322 109),Z6800,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3054,Z7714,Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3319,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1138,(R (R Z4758 u14 14) u78 78),Z1138,Z1138⟩,⟨Z1880,Z5757,Z1880,Z1880⟩,⟨(R u113 Z2605 113),Z7213,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z277,Z3591,Z277,Z277⟩,⟨Z1325,Z5013,Z1325,Z1325⟩,⟨Z2053,(R Z6230 u64 64),Z2053,Z2053⟩,⟨Z2784,(R Z7478 u64 64),Z2784,Z2784⟩⟩,⟨⟨(R Z484 u14 14),Z3816,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1477,(R (R Z5130 u14 14) u78 78),Z1477,Z1477⟩,⟨(R u43 Z2225 43),Z6616,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z2891 u88 88),(R Z7641 u88 88),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R u16 (R Z801 u14 14) 16),(R (R Z4164 u14 14) u78 78),(R u16 (R Z801 u14 14) 16),(R u16 (R Z801 u14 14) 16)⟩,⟨(R u16 Z1628 16),(R Z5216 u22 22),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u109 Z2363 109),Z6837,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u109 Z3137 109),Z7777,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3380,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1159,(R Z4815 u93 93),Z1159,Z1159⟩,⟨Z1943,Z5803,Z1943,Z1943⟩,⟨(R u84 Z2667 84),Z7246,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u71 Z332 71),Z3635,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u92 Z1344 92),(R (R Z5067 u14 14) u78 78),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨Z2069,Z6368,Z2069,Z2069⟩,⟨Z2816,(R (R Z7511 u64 64) u88 88),Z2816,Z2816⟩⟩,⟨⟨(R u43 Z522 43),Z3859,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1558,(R (R (R Z5146 u14 14) u78 78) u93 93),Z1558,Z1558⟩,⟨Z2242,Z6666,Z2242,Z2242⟩,⟨Z2957,(R Z7667 u88 88),Z2957,Z2957⟩⟩,⟨⟨(R u84 Z922 84),Z4224,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1756,Z5281,Z1756,Z1756⟩,⟨(R u49 Z2499 49),Z6870,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3191,(R Z7795 u64 64),Z3191,Z3191⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3235 u64 64),(R Z7829 u64 64),(R u1 Z18 1)⟩,⟨(R u84 Z1018 84),(R Z4604 u112 112),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u107 Z1818 107),(R Z5532 u93 93),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2524 49),(R Z6978 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z182,Z3505,Z182,Z182⟩,⟨(R (R Z1222 u20 20) u22 22),Z4885,(R (R Z1222 u20 20) u22 22),(R (R Z1222 u20 20) u22 22)⟩,⟨Z1986,Z6012,Z1986,Z1986⟩,⟨Z2734,Z7398,Z2734,Z2734⟩⟩,⟨⟨Z365,Z3719,Z365,Z365⟩,⟨(R u92 Z1390 92),(R (R Z5102 u14 14) u78 78),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6470 u88 88),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2840,(R Z7569 u88 88),Z2840,Z2840⟩⟩,⟨⟨(R u92 Z607 92),(R (R Z3978 u14 14) u78 78),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1583,(R (R Z5166 u14 14) u78 78),Z1583,Z1583⟩,⟨(R u45 Z2309 45),(R Z6730 u64 64),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z2999,(R (R Z7687 u64 64) u88 88),Z2999,Z2999⟩⟩⟩,⟨⟨⟨Z35,Z3263,(R Z7850 u64 64),Z35⟩,⟨Z1072,(R (R Z4700 u112 112) u124 124),Z1072,Z1072⟩,⟨Z1862,Z5616,Z1862,Z1862⟩,⟨(R u113 Z2556 113),Z7032,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3559,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1302 u93 93),(R (R (R Z4916 u14 14) u78 78) u112 112),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨(R Z2022 u7 7),Z6084,(R Z2022 u7 7),(R Z2022 u7 7)⟩,⟨Z2771,Z7455,Z2771,Z2771⟩⟩,⟨⟨(R u1 Z414 1),Z3769,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u92 Z1451 92),(R (R Z5118 u14 14) u78 78),(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨Z2203,Z6576,Z2203,Z2203⟩,⟨Z2868,(R Z7622 u64 64),Z2868,Z2868⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4144 u14 14) u78 78),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1615,(R (R Z5182 u14 14) u78 78),Z1615,Z1615⟩,⟨(R u109 Z2326 109),(R Z6817 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3076 u28 28),Z7728,(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3328,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1142 u88 88),(R (R Z4762 u14 14) u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1886,(R Z5763 u112 112),Z1886,Z1886⟩,⟨(R u113 Z2616 113),(R Z7227 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z289,Z3601,Z289,Z289⟩,⟨(R Z1329 u28 28),Z5019,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2057,Z6316,Z2057,Z2057⟩,⟨Z2790,(R Z7485 u64 64),Z2790,Z2790⟩⟩,⟨⟨Z499,Z3823,Z499,Z499⟩,⟨Z1489,(R (R Z5134 u14 14) u78 78),Z1489,Z1489⟩,⟨(R u107 Z2229 107),Z6632,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2916,(R Z7654 u88 88),Z2916,Z2916⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4170 u14 14) u78 78) u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u92 Z1652 92),Z5234,(R u92 Z1652 92),(R u92 Z1652 92)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6850,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3153 u93 93),(R Z7781 u64 64),(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩⟩,⟨⟨⟨Z154,Z3417,Z154,Z154⟩,⟨(R Z1172 u7 7),Z4836,(R Z1172 u7 7),(R Z1172 u7 7)⟩,⟨Z1959,(R Z5828 u112 112),Z1959,Z1959⟩,⟨Z2681,Z7260,Z2681,Z2681⟩⟩,⟨⟨(R u71 Z336 71),Z3654,(R u71 Z336 71),(R u71 Z336 71)⟩,⟨(R u92 Z1348 92),(R (R Z5071 u14 14) u78 78),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨Z2081,Z6388,Z2081,Z2081⟩,⟨Z2820,(R Z7521 u64 64),Z2820,Z2820⟩⟩,⟨⟨(R u107 Z545 107),Z3863,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1567 u93 93),(R (R Z5150 u14 14) u78 78),(R Z1567 u93 93),(R Z1567 u93 93)⟩,⟨(R u43 Z2246 43),Z6680,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2962,(R Z7671 u88 88),Z2962,Z2962⟩⟩,⟨⟨Z926,(R Z4338 u22 22),Z926,Z926⟩,⟨Z1771,(R Z5418 u22 22),Z1771,Z1771⟩,⟨(R u113 Z2507 113),Z6874,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3197,Z7803,Z3197,Z3197⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3239,Z7835,(R u65 Z22 65)⟩,⟨(R u84 Z1025 84),Z4624,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u107 Z1830 107),Z5550,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2528 49),(R Z6991 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u84 Z186 84),Z3521,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R (R Z1227 u20 20) u22 22),(R Z4901 u124 124),(R (R Z1227 u20 20) u22 22),(R (R Z1227 u20 20) u22 22)⟩,⟨Z1990,Z6024,Z1990,Z1990⟩,⟨Z2748,(R Z7423 u88 88),Z2748,Z2748⟩⟩,⟨⟨Z369,Z3735,Z369,Z369⟩,⟨Z1397,(R (R Z5106 u14 14) u78 78),Z1397,Z1397⟩,⟨Z2174,(R Z6480 u88 88),Z2174,Z2174⟩,⟨Z2846,(R (R Z7577 u64 64) u88 88),Z2846,Z2846⟩⟩,⟨⟨(R u45 Z634 45),Z4082,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1587,(R (R Z5170 u14 14) u78 78),Z1587,Z1587⟩,⟨(R u109 Z2313 109),(R Z6763 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u43 Z3009 43),Z7702,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3305,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1093 u93 93),(R Z4724 u124 124),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1867,Z5671,Z1867,Z1867⟩,⟨Z2575,(R Z7190 u88 88),Z2575,Z2575⟩⟩,⟨⟨(R u65 Z239 65),Z3569,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1307,(R (R Z4920 u14 14) u78 78),Z1307,Z1307⟩,⟨(R u71 Z2035 71),(R Z6098 u64 64),(R u71 Z2035 71),(R u71 Z2035 71)⟩,⟨Z2776,Z7459,Z2776,Z2776⟩⟩,⟨⟨(R u65 Z440 65),Z3794,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1467,(R (R (R Z5122 u14 14) u78 78) u112 112),Z1467,Z1467⟩,⟨(R u43 Z2212 43),Z6586,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2874,Z7630,Z2874,Z2874⟩⟩,⟨⟨(R u16 Z785 16),(R (R Z4150 u14 14) u78 78),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R Z1619 u93 93),(R (R (R Z5186 u14 14) u78 78) u112 112),(R Z1619 u93 93),(R Z1619 u93 93)⟩,⟨(R u45 Z2330 45),(R Z6823 u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u45 Z3108 45),Z7769,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨Z87,Z3353,Z87,Z87⟩,⟨(R Z1147 u88 88),(R (R Z4766 u14 14) u78 78),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1890,(R Z5779 u112 112),Z1890,Z1890⟩,⟨Z2633,(R Z7233 u88 88),Z2633,Z2633⟩⟩,⟨⟨Z296,Z3614,Z296,Z296⟩,⟨(R u92 Z1335 92),(R (R Z5059 u14 14) u78 78),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2061,Z6330,Z2061,Z2061⟩,⟨Z2796,Z7499,Z2796,Z2796⟩⟩,⟨⟨(R Z506 u78 78),Z3828,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1520,(R (R (R Z5138 u14 14) u78 78) u93 93),Z1520,Z1520⟩,⟨(R u107 Z2234 107),Z6648,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u113 Z2930 113),(R Z7658 u88 88),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4176 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5257,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6854,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R Z3179 u64 64),(R Z7786 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3464,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u71 Z1188 71),Z4860,(R u71 Z1188 71),(R u71 Z1188 71)⟩,⟨Z1966,Z5964,Z1966,Z1966⟩,⟨(R u49 Z2700 49),Z7267,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u71 Z343 71),Z3672,(R u71 Z343 71),(R u71 Z343 71)⟩,⟨Z1353,(R (R (R Z5090 u14 14) u22 22) u78 78),Z1353,Z1353⟩,⟨Z2088,Z6424,Z2088,Z2088⟩,⟨Z2827,Z7534,Z2827,Z2827⟩⟩,⟨⟨(R u107 Z554 107),Z3873,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1571 u78 78),(R (R (R Z5154 u14 14) u78 78) u124 124),(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u43 Z2250 43),Z6692,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2978,(R Z7675 u88 88),Z2978,Z2978⟩⟩,⟨⟨(R Z957 u20 20),Z4392,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1777,(R (R Z5432 u22 22) u93 93),Z1777,Z1777⟩,⟨(R u113 Z2511 113),(R Z6883 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3202,Z7809,Z3202,Z3202⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3207,(R Z7817 u64 64),(R u1 Z5 1)⟩,⟨(R u84 Z968 84),Z4456,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1782,(R Z5465 u22 22),Z1782,Z1782⟩,⟨(R u113 Z2516 113),(R Z6947 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u84 Z175 84),Z3491,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u71 Z1193 71),Z4866,(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨Z1975,Z5988,Z1975,Z1975⟩,⟨(R u113 Z2714 113),(R Z7282 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u71 Z348 71),Z3686,(R u71 Z348 71),(R u71 Z348 71)⟩,⟨(R Z1382 u28 28),(R (R (R Z5095 u14 14) u22 22) u78 78),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R Z2099 u112 112),(R Z6448 u64 64),(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨Z2833,(R Z7556 u64 64),Z2833,Z2833⟩⟩,⟨⟨Z565,Z3880,Z565,Z565⟩,⟨Z1576,(R (R Z5159 u14 14) u78 78),Z1576,Z1576⟩,⟨(R (R Z2294 u112 112) u124 124),(R Z6708 u64 64),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨Z2991,(R Z7680 u88 88),Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3248,(R Z7842 u64 64),(R u65 Z27 65)⟩,⟨(R (R u84 Z1038 84) u88 88),(R Z4640 u124 124),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1843,(R Z5579 u112 112),Z1843,Z1843⟩,⟨(R u113 Z2549 113),(R Z7015 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3547,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1266,(R (R Z4909 u14 14) u78 78),Z1266,Z1266⟩,⟨Z1995,Z6052,Z1995,Z1995⟩,⟨(R Z2759 u22 22),(R (R Z7433 u64 64) u88 88),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R Z376 u7 7),Z3760,(R Z376 u7 7),(R Z376 u7 7)⟩,⟨(R u92 Z1440 92),(R (R Z5111 u14 14) u78 78),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨Z2195,Z6501,Z2195,Z2195⟩,⟨Z2856,Z7599,Z2856,Z2856⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R (R Z4130 u14 14) u22 22) u78 78),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1592,(R (R (R Z5175 u14 14) u78 78) u124 124),Z1592,Z1592⟩,⟨(R u109 Z2319 109),(R Z6792 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u107 Z3044 107),Z7709,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z3315 u112 112) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1129,(R (R Z4755 u14 14) u78 78),Z1129,Z1129⟩,⟨Z1877,Z5754,Z1877,Z1877⟩,⟨(R u113 Z2602 113),Z7197,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3578,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨Z1316,Z5001,Z1316,Z1316⟩,⟨Z2050,Z6214,Z2050,Z2050⟩,⟨Z2781,Z7469,Z2781,Z2781⟩⟩,⟨⟨Z474,Z3810,Z474,Z474⟩,⟨Z1473,(R (R (R Z5127 u14 14) u78 78) u93 93),Z1473,Z1473⟩,⟨(R u43 Z2222 43),(R Z6600 u64 64),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z2888 u88 88),(R Z7636 u88 88),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u16 Z796 16),(R (R Z4158 u14 14) u78 78),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R Z1624 u93 93),(R (R (R Z5191 u14 14) u78 78) u124 124),(R Z1624 u93 93),(R Z1624 u93 93)⟩,⟨(R u45 Z2337 45),Z6830,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u45 Z3121 45),Z7774,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3375,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1153,Z4780,Z1153,Z1153⟩,⟨(R u109 Z1925 109),(R Z5797 u112 112),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u84 Z2661 84),Z7239,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R u71 Z329 71),Z3619,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1340,(R (R Z5064 u14 14) u78 78),Z1340,Z1340⟩,⟨Z2066,(R Z6348 u64 64),Z2066,Z2066⟩,⟨Z2810,(R Z7506 u88 88),Z2810,Z2810⟩⟩,⟨⟨(R Z511 u78 78),Z3847,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R (R Z1544 u14 14) u22 22),(R (R (R (R Z5143 u14 14) u78 78) u93 93) u112 112),(R (R Z1544 u14 14) u22 22),(R (R Z1544 u14 14) u22 22)⟩,⟨(R u107 Z2239 107),Z6656,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2947,(R Z7664 u88 88),Z2947,Z2947⟩⟩,⟨⟨(R Z907 u20 20),(R (R Z4184 u14 14) u78 78),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1742,Z5273,Z1742,Z1742⟩,⟨(R u49 Z2492 49),Z6863,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3185,Z7791,Z3185,Z3185⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3211,Z7825,(R u1 Z11 1)⟩,⟨Z980,Z4592,Z980,Z980⟩,⟨(R u43 Z1802 43),Z5515,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2521 113),(R Z6974 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u84 Z179 84),Z3498,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1210,(R Z4878 u112 112),Z1210,Z1210⟩,⟨Z1982,Z6006,Z1982,Z1982⟩,⟨(R u113 Z2725 113),(R Z7289 u64 64),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u71 Z352 71),Z3710,(R u71 Z352 71),(R u71 Z352 71)⟩,⟨(R u92 Z1387 92),(R (R (R (R Z5099 u14 14) u22 22) u78 78) u124 124),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6466 u88 88),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2837,(R Z7565 u64 64),Z2837,Z2837⟩⟩,⟨⟨(R Z589 u28 28),Z3884,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1580,(R (R Z5163 u14 14) u78 78),Z1580,Z1580⟩,⟨(R u45 Z2301 45),Z6722,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z2996 u124 124),(R (R Z7684 u64 64) u88 88),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3260,(R Z7847 u64 64),(R u65 Z31 65)⟩,⟨(R Z1065 u22 22),Z4680,(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1856,Z5597,Z1856,Z1856⟩,⟨(R u113 Z2553 113),Z7024,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3553,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1283,(R (R Z4913 u14 14) u78 78),Z1283,Z1283⟩,⟨(R Z2018 u7 7),Z6072,(R Z2018 u7 7),(R Z2018 u7 7)⟩,⟨Z2768,Z7442,Z2768,Z2768⟩⟩,⟨⟨Z392,Z3764,Z392,Z392⟩,⟨(R u92 Z1445 92),(R (R Z5115 u14 14) u78 78),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨Z2200,(R Z6532 u64 64),Z2200,Z2200⟩,⟨(R Z2865 u64 64),Z7607,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z762,(R (R Z4138 u14 14) u78 78),Z762,Z762⟩,⟨Z1606,(R (R Z5179 u14 14) u78 78),Z1606,Z1606⟩,⟨(R u109 Z2323 109),(R Z6805 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3073 u64 64),(R Z7717 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3320,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1139,(R (R Z4759 u14 14) u78 78),Z1139,Z1139⟩,⟨Z1882,(R Z5758 u124 124),Z1882,Z1882⟩,⟨(R u113 Z2612 113),(R Z7214 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z283,Z3593,Z283,Z283⟩,⟨Z1326,Z5014,Z1326,Z1326⟩,⟨Z2054,Z6296,Z2054,Z2054⟩,⟨Z2785,Z7481,Z2785,Z2785⟩⟩,⟨⟨Z488,Z3817,Z488,Z488⟩,⟨Z1481,(R (R Z5131 u14 14) u78 78),Z1481,Z1481⟩,⟨(R u107 Z2226 107),Z6620,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z2892 u88 88),(R (R Z7642 u64 64) u88 88),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4166 u14 14) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u16 Z1633 16),Z5223,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R (R Z2381 u78 78) u112 112),(R Z6838 u64 64),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨(R u109 Z3139 109),Z7778,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3395,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1161,Z4817,Z1161,Z1161⟩,⟨Z1950,(R Z5807 u112 112),Z1950,Z1950⟩,⟨(R u84 Z2670 84),(R Z7247 u64 64),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u71 Z333 71),Z3639,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u92 Z1345 92),(R (R (R Z5068 u14 14) u78 78) u112 112),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨Z2076,Z6372,Z2076,Z2076⟩,⟨Z2817,Z7514,Z2817,Z2817⟩⟩,⟨⟨(R u43 Z528 43),Z3860,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1560,(R (R (R Z5147 u14 14) u78 78) u93 93),Z1560,Z1560⟩,⟨(R u43 Z2243 43),(R Z6670 u64 64),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2958,(R Z7668 u88 88),Z2958,Z2958⟩⟩,⟨⟨(R u84 Z923 84),(R Z4316 u22 22),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1768,(R Z5287 u112 112),Z1768,Z1768⟩,⟨(R u49 Z2500 49),Z6871,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3193,(R Z7796 u64 64),Z3193,Z3193⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3236 u64 64),(R Z7832 u64 64),(R u65 Z19 65)⟩,⟨(R u84 Z1019 84),Z4608,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u107 Z1819 107),(R Z5538 u93 93),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2525 49),(R Z6979 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u84 Z183 84),Z3506,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R Z1223 u20 20) u22 22),(R Z4891 u124 124),(R (R Z1223 u20 20) u22 22),(R (R Z1223 u20 20) u22 22)⟩,⟨Z1987,Z6016,Z1987,Z1987⟩,⟨Z2737,Z7402,Z2737,Z2737⟩⟩,⟨⟨Z366,Z3721,Z366,Z366⟩,⟨(R u92 Z1391 92),(R (R Z5103 u14 14) u78 78),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6472 u88 88),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2841,(R Z7571 u88 88),Z2841,Z2841⟩⟩,⟨⟨(R u92 Z611 92),(R (R Z3980 u14 14) u78 78),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1584,(R (R (R Z5167 u14 14) u78 78) u112 112),Z1584,Z1584⟩,⟨(R u45 Z2310 45),Z6753,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u43 Z3002 43),Z7697,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3292,(R Z7851 u64 64),(R u1 Z36 1)⟩,⟨(R Z1089 u93 93),(R Z4704 u112 112),(R Z1089 u93 93),(R Z1089 u93 93)⟩,⟨Z1863,(R Z5653 u93 93),Z1863,Z1863⟩,⟨(R u113 Z2557 113),(R Z7033 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3563,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1304,(R (R Z4917 u14 14) u78 78),Z1304,Z1304⟩,⟨(R u71 Z2029 71),Z6092,(R u71 Z2029 71),(R u71 Z2029 71)⟩,⟨Z2773,Z7456,Z2773,Z2773⟩⟩,⟨⟨Z429,Z3771,Z429,Z429⟩,⟨(R u92 (R u84 Z1453 84) 92),(R (R Z5119 u14 14) u78 78),(R u92 (R u84 Z1453 84) 92),(R u92 (R u84 Z1453 84) 92)⟩,⟨Z2204,Z6580,Z2204,Z2204⟩,⟨Z2869,(R Z7626 u64 64),Z2869,Z2869⟩⟩,⟨⟨(R u16 Z782 16),(R (R (R Z4146 u14 14) u78 78) u93 93),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1616,(R (R (R Z5183 u14 14) u78 78) u112 112),Z1616,Z1616⟩,⟨(R u109 Z2327 109),(R Z6820 u88 88),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R (R Z3077 u28 28) u64 64),(R Z7729 u64 64),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3337,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1143 u88 88),(R (R (R Z4763 u14 14) u78 78) u112 112),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1887,Z5764,Z1887,Z1887⟩,⟨(R u113 Z2617 113),(R Z7230 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z292,Z3602,Z292,Z292⟩,⟨(R Z1330 u28 28),Z5020,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2058,Z6320,Z2058,Z2058⟩,⟨Z2791,(R Z7487 u64 64),Z2791,Z2791⟩⟩,⟨⟨Z500,Z3825,Z500,Z500⟩,⟨Z1490,(R (R (R Z5135 u14 14) u78 78) u124 124),Z1490,Z1490⟩,⟨(R u107 Z2230 107),Z6636,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u113 Z2921 113),(R Z7655 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4171 u14 14) u78 78) u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u92 Z1658 92),Z5246,(R u92 Z1658 92),(R u92 Z1658 92)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6851,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3158,Z7782,Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z159,Z3434,Z159,Z159⟩,⟨Z1185,(R Z4838 u93 93),Z1185,Z1185⟩,⟨Z1962,Z5839,Z1962,Z1962⟩,⟨(R u49 Z2682 49),Z7261,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u71 Z340 71),Z3656,(R u71 Z340 71),(R u71 Z340 71)⟩,⟨(R u92 Z1349 92),(R (R Z5072 u14 14) u78 78),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨Z2082,Z6392,Z2082,Z2082⟩,⟨Z2821,Z7531,Z2821,Z2821⟩⟩,⟨⟨(R u107 Z547 107),Z3864,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R Z1568 u78 78) u93 93),(R (R Z5151 u14 14) u78 78),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u43 Z2247 43),Z6682,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2965,(R (R Z7672 u64 64) u88 88),Z2965,Z2965⟩⟩,⟨⟨Z927,(R Z4339 u22 22),Z927,Z927⟩,⟨Z1772,(R (R Z5420 u22 22) u93 93),Z1772,Z1772⟩,⟨(R u113 Z2508 113),Z6875,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3199,Z7806,Z3199,Z3199⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3241,(R Z7836 u64 64),(R u65 Z23 65)⟩,⟨(R u92 (R u84 Z1029 84) 92),Z4626,(R u92 (R u84 Z1029 84) 92),(R u92 (R u84 Z1029 84) 92)⟩,⟨Z1833,(R Z5556 u124 124),Z1833,Z1833⟩,⟨(R u49 Z2529 49),Z7003,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u84 Z187 84),Z3525,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1254,(R (R Z4904 u14 14) u78 78),Z1254,Z1254⟩,⟨Z1991,(R Z6026 u64 64),Z1991,Z1991⟩,⟨Z2755,(R Z7425 u88 88),Z2755,Z2755⟩⟩,⟨⟨(R u16 Z370 16),Z3738,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1398,(R (R Z5107 u14 14) u78 78),Z1398,Z1398⟩,⟨Z2175,(R Z6484 u88 88),Z2175,Z2175⟩,⟨Z2847,Z7580,Z2847,Z2847⟩⟩,⟨⟨(R u45 Z637 45),Z4084,(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1588,(R (R Z5171 u14 14) u78 78),Z1588,Z1588⟩,⟨(R u109 Z2314 109),Z6782,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u43 Z3018 43),Z7703,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z3311 u112 112) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1094 u93 93),(R (R Z4733 u14 14) u78 78),(R Z1094 u93 93),(R Z1094 u93 93)⟩,⟨Z1869,(R Z5709 u93 93),Z1869,Z1869⟩,⟨(R u49 Z2576 49),Z7191,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z247,Z3570,Z247,Z247⟩,⟨Z1312,Z4967,Z1312,Z1312⟩,⟨(R u71 Z2038 71),(R Z6100 u64 64),(R u71 Z2038 71),(R u71 Z2038 71)⟩,⟨Z2777,(R Z7460 u64 64),Z2777,Z2777⟩⟩,⟨⟨(R u65 Z446 65),Z3795,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1468,(R (R Z5123 u14 14) u78 78),Z1468,Z1468⟩,⟨(R u43 Z2213 43),Z6588,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2877,(R Z7631 u64 64),Z2877,Z2877⟩⟩,⟨⟨(R u16 Z786 16),(R (R Z4151 u14 14) u78 78),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R Z1620 u93 93),(R (R (R Z5187 u14 14) u78 78) u124 124),(R Z1620 u93 93),(R Z1620 u93 93)⟩,⟨(R u45 Z2331 45),(R Z6824 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u45 Z3113 45),Z7770,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩⟩,⟨⟨⟨Z88,Z3357,Z88,Z88⟩,⟨Z1148,(R (R Z4767 u14 14) u78 78),Z1148,Z1148⟩,⟨(R u45 Z1892 45),Z5789,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2645,(R Z7234 u88 88),Z2645,Z2645⟩⟩,⟨⟨(R Z297 u78 78),Z3615,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u92 Z1336 92),(R (R Z5060 u14 14) u78 78),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨Z2062,Z6332,Z2062,Z2062⟩,⟨Z2797,(R Z7500 u64 64),Z2797,Z2797⟩⟩,⟨⟨(R Z507 u78 78),Z3829,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1523,(R (R (R Z5139 u14 14) u78 78) u93 93),Z1523,Z1523⟩,⟨(R u107 Z2235 107),(R Z6649 u64 64),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u113 Z2934 113),(R (R Z7659 u64 64) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z883,(R (R (R Z4178 u14 14) u78 78) u124 124),Z883,Z883⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5258 u93 93),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6855 u64 64),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R Z3180 u64 64),Z7787,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3465,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1189,Z4861,Z1189,Z1189⟩,⟨Z1967,Z5972,Z1967,Z1967⟩,⟨Z2705,Z7270,Z2705,Z2705⟩⟩,⟨⟨(R u71 Z344 71),Z3675,(R u71 Z344 71),(R u71 Z344 71)⟩,⟨Z1358,(R (R (R (R Z5091 u14 14) u22 22) u78 78) u93 93),Z1358,Z1358⟩,⟨Z2091,Z6428,Z2091,Z2091⟩,⟨Z2828,Z7535,Z2828,Z2828⟩⟩,⟨⟨(R u107 Z556 107),Z3874,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1572,(R (R Z5155 u14 14) u78 78),Z1572,Z1572⟩,⟨(R u43 Z2252 43),Z6694,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z2979,(R Z7676 u88 88),Z2979,Z2979⟩⟩,⟨⟨(R Z958 u20 20),Z4400,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1778,(R Z5433 u22 22),Z1778,Z1778⟩,⟨(R u113 Z2512 113),(R Z6905 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3203,Z7810,Z3203,Z3203⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3208,Z7818,(R u1 Z7 1)⟩,⟨(R u84 Z969 84),Z4484,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1784,(R Z5484 u22 22),Z1784,Z1784⟩,⟨(R u113 Z2517 113),(R Z6958 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z176,Z3493,Z176,Z176⟩,⟨(R u71 Z1194 71),Z4868,(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨Z1976,Z5996,Z1976,Z1976⟩,⟨(R u113 Z2718 113),Z7285,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u71 Z349 71),Z3688,(R u71 Z349 71),(R u71 Z349 71)⟩,⟨(R Z1383 u28 28),(R (R (R Z5096 u14 14) u22 22) u78 78),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R Z2100 u112 112),(R Z6452 u88 88),(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨Z2834,(R Z7560 u64 64),Z2834,Z2834⟩⟩,⟨⟨(R u16 Z566 16),Z3881,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1577,(R (R (R Z5160 u14 14) u78 78) u112 112),Z1577,Z1577⟩,⟨(R u45 Z2298 45),(R Z6710 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z2993 u124 124),(R (R Z7681 u64 64) u88 88),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3252,Z7843,(R u65 Z28 65)⟩,⟨Z1042,Z4648,Z1042,Z1042⟩,⟨Z1849,(R Z5587 u93 93),Z1849,Z1849⟩,⟨(R u113 Z2550 113),Z7016,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3548,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1275,(R (R (R Z4910 u14 14) u78 78) u93 93),Z1275,Z1275⟩,⟨Z1996,(R Z6056 u88 88),Z1996,Z1996⟩,⟨(R Z2760 u22 22),Z7435,(R Z2760 u22 22),(R Z2760 u22 22)⟩⟩,⟨⟨(R u71 Z380 71),Z3761,(R u71 Z380 71),(R u71 Z380 71)⟩,⟨(R u92 (R u84 Z1441 84) 92),(R (R (R Z5112 u14 14) u78 78) u124 124),(R u92 (R u84 Z1441 84) 92),(R u92 (R u84 Z1441 84) 92)⟩,⟨Z2197,Z6508,Z2197,Z2197⟩,⟨Z2859,Z7600,Z2859,Z2859⟩⟩,⟨⟨Z724,(R (R (R Z4132 u14 14) u22 22) u78 78),Z724,Z724⟩,⟨Z1603,(R (R Z5176 u14 14) u78 78),Z1603,Z1603⟩,⟨(R u109 Z2320 109),(R Z6794 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u107 Z3045 107),Z7710,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z3316 u112 112) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1130,(R (R Z4756 u14 14) u78 78),Z1130,Z1130⟩,⟨Z1878,Z5755,Z1878,Z1878⟩,⟨(R u113 Z2603 113),Z7200,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z273 u14 14) u22 22),Z3579,(R (R Z273 u14 14) u22 22),(R (R Z273 u14 14) u22 22)⟩,⟨Z1317,(R Z5002 u93 93),Z1317,Z1317⟩,⟨Z2051,Z6216,Z2051,Z2051⟩,⟨Z2782,Z7474,Z2782,Z2782⟩⟩,⟨⟨Z475,Z3811,Z475,Z475⟩,⟨Z1474,(R (R Z5128 u14 14) u78 78),Z1474,Z1474⟩,⟨(R u43 Z2223 43),Z6604,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z2889 u88 88),(R Z7637 u88 88),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u16 Z797 16),(R (R Z4160 u14 14) u78 78),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1625,(R (R Z5192 u14 14) u78 78),Z1625,Z1625⟩,⟨(R u109 Z2360 109),Z6833,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u45 Z3125 45),(R Z7775 u64 64),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3376,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1155,Z4813,Z1155,Z1155⟩,⟨(R u109 Z1930 109),Z5798,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u84 Z2664 84),Z7240,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u71 Z330 71),Z3620,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1342,(R (R Z5065 u14 14) u78 78),Z1342,Z1342⟩,⟨Z2067,Z6352,Z2067,Z2067⟩,⟨Z2811,(R Z7507 u88 88),Z2811,Z2811⟩⟩,⟨⟨Z512,Z3854,Z512,Z512⟩,⟨(R (R Z1545 u14 14) u22 22),(R (R (R Z5144 u14 14) u78 78) u93 93),(R (R Z1545 u14 14) u22 22),(R (R Z1545 u14 14) u22 22)⟩,⟨(R u107 Z2240 107),Z6660,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2949,(R Z7665 u88 88),Z2949,Z2949⟩⟩,⟨⟨(R u84 Z920 84),(R (R Z4186 u14 14) u78 78),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1754,Z5276,Z1754,Z1754⟩,⟨(R u49 Z2495 49),(R Z6868 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3188,(R Z7793 u64 64),Z3188,Z3188⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3232 u64 64),(R Z7826 u64 64),(R u1 Z12 1)⟩,⟨Z988,Z4596,Z988,Z988⟩,⟨Z1807,Z5517,Z1807,Z1807⟩,⟨Z2522,(R Z6975 u88 88),Z2522,Z2522⟩⟩,⟨⟨Z180,Z3500,Z180,Z180⟩,⟨Z1211,Z4879,Z1211,Z1211⟩,⟨Z1984,Z6007,Z1984,Z1984⟩,⟨(R u113 Z2726 113),(R Z7291 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z353,Z3712,Z353,Z353⟩,⟨(R u92 Z1388 92),(R (R (R Z5100 u14 14) u22 22) u78 78),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6467 u88 88),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2838,(R Z7566 u64 64),Z2838,Z2838⟩⟩,⟨⟨(R u92 Z594 92),Z3885,(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1581,(R (R Z5164 u14 14) u78 78),Z1581,Z1581⟩,⟨(R u45 Z2306 45),Z6723,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2997,(R Z7685 u88 88),Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3261,(R Z7848 u64 64),(R u65 Z32 65)⟩,⟨(R Z1067 u22 22),Z4692,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1858,(R Z5604 u93 93),Z1858,Z1858⟩,⟨(R u113 Z2554 113),(R Z7026 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3555,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1296,(R (R Z4914 u14 14) u78 78),Z1296,Z1296⟩,⟨(R Z2020 u7 7),Z6076,(R Z2020 u7 7),(R Z2020 u7 7)⟩,⟨Z2769,(R Z7443 u64 64),Z2769,Z2769⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z3765,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u92 (R u84 Z1447 84) 92),(R (R (R Z5116 u14 14) u78 78) u93 93),(R u92 (R u84 Z1447 84) 92),(R u92 (R u84 Z1447 84) 92)⟩,⟨Z2201,Z6570,Z2201,Z2201⟩,⟨(R Z2866 u64 64),(R Z7611 u64 64),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u71 Z764 71),(R (R Z4140 u14 14) u78 78),(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1607,(R (R (R Z5180 u14 14) u78 78) u124 124),Z1607,Z1607⟩,⟨(R u109 Z2324 109),Z6809,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R Z3074 u28 28) u64 64),(R Z7722 u64 64),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3322,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1140,(R (R Z4760 u14 14) u78 78),Z1140,Z1140⟩,⟨Z1884,Z5759,Z1884,Z1884⟩,⟨(R u113 Z2613 113),Z7225,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z285,Z3596,Z285,Z285⟩,⟨Z1327,Z5015,Z1327,Z1327⟩,⟨Z2055,Z6300,Z2055,Z2055⟩,⟨Z2786,(R Z7482 u64 64),Z2786,Z2786⟩⟩,⟨⟨Z489,Z3818,Z489,Z489⟩,⟨Z1487,(R (R Z5132 u14 14) u78 78),Z1487,Z1487⟩,⟨(R u107 Z2227 107),(R Z6626 u64 64),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2893,(R Z7652 u88 88),Z2893,Z2893⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4168 u14 14) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u16 Z1639 16),(R Z5224 u93 93),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨Z2382,Z6848,Z2382,Z2382⟩,⟨(R u109 Z3143 109),Z7779,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3405,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1163,Z4826,Z1163,Z1163⟩,⟨Z1955,(R Z5818 u112 112),Z1955,Z1955⟩,⟨(R u84 Z2673 84),Z7257,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u71 Z334 71),Z3641,(R u71 Z334 71),(R u71 Z334 71)⟩,⟨(R u92 Z1346 92),(R (R Z5069 u14 14) u78 78),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨Z2078,Z6376,Z2078,Z2078⟩,⟨Z2818,Z7518,Z2818,Z2818⟩⟩,⟨⟨(R u43 Z531 43),Z3861,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1563,(R (R Z5148 u14 14) u78 78),Z1563,Z1563⟩,⟨(R u43 Z2244 43),(R Z6672 u64 64),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2959,(R Z7669 u88 88),Z2959,Z2959⟩⟩,⟨⟨(R u84 Z924 84),(R Z4318 u22 22),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1769,Z5288,Z1769,Z1769⟩,⟨(R u49 Z2505 49),Z6872,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3195,Z7799,Z3195,Z3195⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3237,Z7833,(R u65 Z20 65)⟩,⟨(R u92 (R u84 Z1023 84) 92),(R Z4612 u124 124),(R u92 (R u84 Z1023 84) 92),(R u92 (R u84 Z1023 84) 92)⟩,⟨(R u107 Z1827 107),(R Z5541 u93 93),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2526 49),(R (R Z6981 u64 64) u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u84 Z184 84),Z3517,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R (R Z1224 u20 20) u22 22),(R Z4894 u112 112),(R (R Z1224 u20 20) u22 22),(R (R Z1224 u20 20) u22 22)⟩,⟨Z1988,Z6020,Z1988,Z1988⟩,⟨Z2742,(R Z7410 u64 64),Z2742,Z2742⟩⟩,⟨⟨(R u16 Z367 16),Z3722,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R u92 Z1392 92),(R (R (R Z5104 u14 14) u78 78) u93 93),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6474 u88 88),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2843,(R Z7573 u88 88),Z2843,Z2843⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4050 u14 14) u78 78),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1585,(R (R Z5168 u14 14) u78 78),Z1585,Z1585⟩,⟨(R u45 Z2311 45),Z6758,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u43 Z3005 43),Z7698,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3294,(R Z7852 u64 64),(R u1 Z38 1)⟩,⟨(R Z1090 u93 93),(R Z4712 u124 124),(R Z1090 u93 93),(R Z1090 u93 93)⟩,⟨Z1864,(R Z5662 u93 93),Z1864,Z1864⟩,⟨(R u113 Z2558 113),(R Z7035 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3564,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1305 u93 93),(R (R (R Z4918 u14 14) u78 78) u124 124),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u71 Z2032 71),Z6094,(R u71 Z2032 71),(R u71 Z2032 71)⟩,⟨Z2774,Z7457,Z2774,Z2774⟩⟩,⟨⟨(R u65 Z434 65),Z3774,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u92 (R u84 Z1456 84) 92),(R (R Z5120 u14 14) u78 78),(R u92 (R u84 Z1456 84) 92),(R u92 (R u84 Z1456 84) 92)⟩,⟨Z2205,Z6582,Z2205,Z2205⟩,⟨Z2871,Z7628,Z2871,Z2871⟩⟩,⟨⟨(R u16 Z783 16),(R (R (R Z4148 u14 14) u78 78) u93 93),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1617,(R (R (R (R Z5184 u14 14) u78 78) u112 112) u124 124),Z1617,Z1617⟩,⟨(R u109 Z2328 109),(R Z6821 u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3078 u28 28) u64 64),(R Z7731 u64 64),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3351,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1144 u88 88),(R (R Z4764 u14 14) u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1888,(R Z5769 u112 112),Z1888,Z1888⟩,⟨Z2626,(R Z7231 u88 88),Z2626,Z2626⟩⟩,⟨⟨(R Z294 u78 78),Z3604,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1333 u28 28),(R Z5042 u112 112),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2059,Z6326,Z2059,Z2059⟩,⟨Z2794,(R Z7488 u64 64),Z2794,Z2794⟩⟩,⟨⟨Z501,Z3826,Z501,Z501⟩,⟨Z1491,(R (R Z5136 u14 14) u78 78),Z1491,Z1491⟩,⟨(R u107 Z2232 107),Z6640,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u113 Z2924 113),(R Z7656 u88 88),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4172 u14 14) u78 78) u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u92 Z1664 92),(R Z5247 u93 93),(R u92 Z1664 92),(R u92 Z1664 92)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6852,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3165,Z7783,Z3165,Z3165⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3437,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u71 Z1186 71),(R Z4850 u93 93),(R u71 Z1186 71),(R u71 Z1186 71)⟩,⟨Z1964,(R Z5843 u112 112),Z1964,Z1964⟩,⟨(R u49 Z2688 49),Z7263,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u71 Z341 71),Z3658,(R u71 Z341 71),(R u71 Z341 71)⟩,⟨Z1350,(R (R (R Z5088 u14 14) u22 22) u78 78),Z1350,Z1350⟩,⟨Z2085,(R Z6404 u88 88),Z2085,Z2085⟩,⟨Z2822,Z7532,Z2822,Z2822⟩⟩,⟨⟨(R u107 Z548 107),Z3866,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R (R Z1569 u78 78) u93 93),(R (R (R Z5152 u14 14) u78 78) u112 112),(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨(R u43 Z2248 43),Z6684,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2968,(R Z7673 u88 88),Z2968,Z2968⟩⟩,⟨⟨Z934,(R Z4355 u22 22),Z934,Z934⟩,⟨Z1774,(R Z5423 u22 22),Z1774,Z1774⟩,⟨(R u113 Z2509 113),(R Z6880 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3200,(R Z7807 u64 64),Z3200,Z3200⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3242,Z7837,(R u65 Z24 65)⟩,⟨(R u92 (R u84 Z1030 84) 92),Z4628,(R u92 (R u84 Z1030 84) 92),(R u92 (R u84 Z1030 84) 92)⟩,⟨Z1837,(R Z5563 u124 124),Z1837,Z1837⟩,⟨(R u49 Z2530 49),Z7004,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z189,Z3536,Z189,Z189⟩,⟨Z1255,(R (R (R Z4906 u14 14) u22 22) u78 78),Z1255,Z1255⟩,⟨Z1992,Z6036,Z1992,Z1992⟩,⟨(R Z2756 u22 22),(R Z7428 u88 88),(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R u16 Z371 16),Z3756,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1399,(R (R Z5108 u14 14) u78 78),Z1399,Z1399⟩,⟨Z2176,(R Z6488 u88 88),Z2176,Z2176⟩,⟨Z2850,Z7584,Z2850,Z2850⟩⟩,⟨⟨(R u45 Z638 45),Z4108,(R u45 Z638 45),(R u45 Z638 45)⟩,⟨Z1589,(R (R Z5172 u14 14) u78 78),Z1589,Z1589⟩,⟨(R u109 Z2315 109),Z6784,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u107 Z3037 107),(R Z7704 u64 64),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3312 u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1126,(R (R Z4751 u14 14) u78 78),Z1126,Z1126⟩,⟨Z1874,(R (R Z5712 u93 93) u112 112),Z1874,Z1874⟩,⟨(R u49 Z2579 49),Z7193,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),Z3572,(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨Z1313,Z4969,Z1313,Z1313⟩,⟨(R u71 Z2041 71),Z6184,(R u71 Z2041 71),(R u71 Z2041 71)⟩,⟨Z2778,Z7462,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z449 65),Z3799,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1469,(R (R (R Z5124 u14 14) u78 78) u124 124),Z1469,Z1469⟩,⟨(R u43 Z2214 43),Z6592,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2878,(R Z7632 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u16 Z787 16),(R (R Z4152 u14 14) u78 78),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R Z1621 u93 93),(R (R Z5188 u14 14) u78 78),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u45 Z2332 45),(R Z6825 u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u45 Z3115 45),Z7771,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3359,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1149,Z4775,Z1149,Z1149⟩,⟨(R u45 Z1899 45),(R Z5791 u112 112),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R Z2650 u20 20),(R Z7235 u88 88),(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨(R Z298 u78 78),Z3616,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u92 Z1337 92),(R (R Z5061 u14 14) u78 78),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨Z2063,Z6336,Z2063,Z2063⟩,⟨Z2805,(R Z7501 u88 88),Z2805,Z2805⟩⟩,⟨⟨(R Z508 u78 78),Z3830,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1526,(R (R (R Z5140 u14 14) u78 78) u93 93),Z1526,Z1526⟩,⟨(R u107 Z2236 107),(R Z6652 u64 64),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u113 Z2937 113),(R Z7661 u88 88),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R Z904 u20 20) u22 22),(R (R (R Z4179 u14 14) u78 78) u124 124),(R (R Z904 u20 20) u22 22),(R (R Z904 u20 20) u22 22)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5267 u93 93),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2456 u64 64),Z6857,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3181 u64 64),Z7788,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3472,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u71 Z1190 71),(R Z4863 u112 112),(R u71 Z1190 71),(R u71 Z1190 71)⟩,⟨Z1969,Z5976,Z1969,Z1969⟩,⟨(R u113 Z2708 113),(R Z7271 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u71 Z345 71),Z3680,(R u71 Z345 71),(R u71 Z345 71)⟩,⟨Z1360,(R (R (R Z5092 u14 14) u22 22) u78 78),Z1360,Z1360⟩,⟨Z2094,Z6432,Z2094,Z2094⟩,⟨Z2830,(R Z7538 u64 64),Z2830,Z2830⟩⟩,⟨⟨(R u107 Z557 107),Z3875,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1573,(R (R Z5156 u14 14) u78 78),Z1573,Z1573⟩,⟨(R u107 Z2270 107),Z6696,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2982,(R (R Z7677 u64 64) u88 88),Z2982,Z2982⟩⟩,⟨⟨(R Z959 u20 20),Z4421,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1779,(R Z5435 u22 22),Z1779,Z1779⟩,⟨(R u113 Z2513 113),Z6906,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3204,Z7812,Z3204,Z3204⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40794 ok40794)
