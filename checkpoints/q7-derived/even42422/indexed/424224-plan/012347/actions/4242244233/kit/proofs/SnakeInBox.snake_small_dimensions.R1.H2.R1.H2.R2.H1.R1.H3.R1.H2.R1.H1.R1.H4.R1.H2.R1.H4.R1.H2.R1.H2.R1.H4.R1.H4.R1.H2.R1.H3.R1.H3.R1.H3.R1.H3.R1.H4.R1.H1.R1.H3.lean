import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s29262 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 201607) (lf 3589) (lf 3589)) (node (lf 85543) (lf 14045654587408) (lf 85543) (lf 85543)) (node (lf 34275686071) (lf 14045658257438) (lf 34275686071) (lf 34275686071)) (node (lf 62772939) (lf 9017388024473608) (lf 62772939) (lf 62772939))) (node (node (lf 27022144137) (lf 26221245468) (lf 27022144137) (lf 27022144137)) (node (lf 45438605) (lf 7471064494922776) (lf 45438605) (lf 45438605)) (node (lf 28088907) (lf 6556823253969964) (lf 28088907) (lf 28088907)) (node (lf 34021419701) (lf 9020275853130772) (lf 34021419701) (lf 34021419701))) (node (node (lf 4464141) (lf 14182435036224) (lf 4464141) (lf 4464141)) (node (lf 13217941246096) (lf 12804386476060) (lf 13217941246096) (lf 13217941246096)) (node (lf 15725791765) (lf 8881053681887278) (lf 15725791765) (lf 15725791765)) (lf 34560929471)) (node (node (lf 48053911) (lf 8877338803584016) (lf 48053911) (lf 48053911)) (node (lf 25817600152) (lf 17344721098780) (lf 25817600152) (lf 25817600152)) (node (lf 67219664) (lf 17344200505402) (lf 67219664) (lf 67219664)) (lf 213303))) (node (node (node (lf 6836920372497540) (lf 13420736819216) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 14103629349) (lf 11977602119704) (lf 14103629349) (lf 14103629349)) (node (lf 67470015) (lf 13767024859176) (lf 67470015) (lf 67470015)) (node (lf 17349179185324) (lf 6202638773266444) (lf 17349179185324) (lf 17349179185324))) (node (node (lf 53302923) (lf 13425303909406) (lf 53302923) (lf 53302923)) (node (lf 8468057615) (lf 7260508016634904) (lf 8468057615) (lf 8468057615)) (node (lf 5984586549879670796) (lf 8950047768608812) (lf 5984586549879670796) (lf 5984586549879670796)) (node (lf 66973415) (lf 9023439096567844) (lf 66973415) (lf 66973415))) (node (node (lf 28089589389) (lf 17345008171086) (lf 28089589389) (lf 28089589389)) (node (lf 15717393941) (lf 14591636559900) (lf 15717393941) (lf 15717393941)) (node (lf 36375) (lf 7190830224801844) (lf 36375) (lf 36375)) (lf 33880641)) (node (node (lf 49102491) (lf 6415394811697168) (lf 49102491) (lf 49102491)) (node (lf 8809174868251802) (lf 8878027877404702) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 120515) (lf 7473268886903872) (lf 120515) (lf 120515)) (lf 206149))) (node (node (node (lf 51726981) (lf 26894737424) (lf 51726981) (lf 51726981)) (node (lf 23800924809) (lf 6555171302161432) (lf 23800924809) (lf 23800924809)) (node (lf 28642218693) (lf 6768203829113896) (lf 28642218693) (lf 28642218693)) (node (lf 17486885526702) (lf 8174887770284044) (lf 17486885526702) (lf 17486885526702))) (node (node (lf 14038137640068) (lf 17480963652648) (lf 14038137640068) (lf 14038137640068)) (node (lf 8386960926004390) (lf 8950045084254232) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 6020685853485730830) (lf 13768100177966) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 33355379) (lf 8315767530480688) (lf 33355379) (lf 33355379))) (node (node (lf 7400970914441363) (lf 6765864145661968) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 64318117) (lf 14042952394780) (lf 64318117) (lf 64318117)) (node (lf 23374361) (lf 6768205708162102) (lf 23374361) (lf 23374361)) (lf 218385)) (node (node (lf 13078081645710) (lf 8878438315219984) (lf 13078081645710) (lf 13078081645710)) (node (lf 33873291436) (lf 7471065300229150) (lf 33873291436) (lf 33873291436)) (node (lf 64346853) (lf 7473270497516620) (lf 64346853) (lf 64346853)) (lf 210263))) (node (node (node (lf 5509489161) (lf 13216056901656) (lf 5509489161) (lf 5509489161)) (node (lf 8245948290520738) (lf 6415395885439000) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 8106588688450694) (lf 8881052876580904) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 12956659544530992) (lf 8598062579612686) (lf 12956659544530992) (lf 12956659544530992))) (node (node (lf 23529857679) (lf 17480967322678) (lf 23529857679) (lf 23529857679)) (node (lf 17064489) (lf 11840967949340) (lf 17064489) (lf 17064489)) (node (lf 21274129) (lf 7471892081439790) (lf 21274129) (lf 21274129)) (node (lf 13378874294458460) (lf 9023990462998576) (lf 13378874294458460) (lf 13378874294458460))) (node (node (lf 14592728181394) (lf 14038120544272) (lf 14592728181394) (lf 14592728181394)) (node (lf 48058007) (lf 14593515615260) (lf 48058007) (lf 48058007)) (node (lf 128723) (lf 7473130105772086) (lf 128723) (lf 128723)) (lf 197927)) (node (node (lf 85667) (lf 7471613176998928) (lf 85667) (lf 85667)) (node (lf 17062196783) (lf 7260508821941278) (lf 17062196783) (lf 17062196783)) (node (lf 60657319) (lf 14523476500522) (lf 60657319) (lf 60657319)) (lf 211313)))) (node (node (node (node (lf 71301) (lf 215421) (lf 71301) (lf 71301)) (node (lf 5299825683971458054) (lf 17481628449808) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 25683648159) (lf 17481632119838) (lf 25683648159) (lf 25683648159)) (node (lf 121453) (lf 6203875186985992) (lf 121453) (lf 121453))) (node (node (lf 7048439726935172) (lf 52512284) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 31856089741) (lf 6556683130660888) (lf 31856089741) (lf 31856089741)) (node (lf 53843595) (lf 8878991829134380) (lf 53843595) (lf 53843595)) (node (lf 17350255028404) (lf 9023574388038676) (lf 17350255028404) (lf 17350255028404))) (node (node (lf 10876100105) (lf 17343530989632) (lf 10876100105) (lf 10876100105)) (node (lf 25146780339) (lf 14178781253660) (lf 25146780339) (lf 25146780339)) (node (lf 16796599297220) (lf 13768370187316) (lf 16796599297220) (lf 16796599297220)) (lf 17626477223102)) (node (node (lf 9857674860046344) (lf 6344751189086224) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 11056284949046314) (lf 17482429013020) (lf 11056284949046314) (lf 11056284949046314)) (node (lf 67219664) (lf 7473268081597498) (lf 67219664) (lf 67219664)) (lf 210235))) (node (node (node (lf 9710085) (lf 26210220048) (lf 9710085) (lf 9710085)) (node (lf 6587435529) (lf 13214557419544) (lf 6587435529) (lf 6587435529)) (node (lf 131777) (lf 6415535471877160) (lf 131777) (lf 131777)) (node (lf 33349199) (lf 8595176093132812) (lf 33349199) (lf 33349199))) (node (node (lf 10342375949) (lf 26894744606) (lf 10342375949) (lf 10342375949)) (node (lf 32124526251) (lf 6768201681630232) (lf 32124526251) (lf 32124526251)) (node (lf 28105345677) (lf 17344196835372) (lf 28105345677) (lf 28105345677)) (node (lf 33876585) (lf 8315628749348902) (lf 33876585) (lf 33876585))) (node (node (lf 23794621065) (lf 17345813477460) (lf 23794621065) (lf 23794621065)) (node (lf 21181182003220) (lf 12805191785500) (lf 21181182003220) (lf 21181182003220)) (node (lf 111303) (lf 8950048842350644) (lf 111303) (lf 111303)) (lf 67501761)) (node (node (lf 7616021) (lf 7189451003418640) (lf 7616021) (lf 7616021)) (node (lf 49113773) (lf 13767022237726) (lf 49113773) (lf 49113773)) (node (lf 8530729332999330) (lf 8951424842508352) (lf 8530729332999330) (lf 8530729332999330)) (lf 216397))) (node (node (node (lf 10231303) (lf 17336668014096) (lf 10231303) (lf 10231303)) (node (lf 46486153) (lf 7258858749180952) (lf 46486153) (lf 46486153)) (node (lf 28642216581) (lf 7190828614189096) (lf 28642216581) (lf 28642216581)) (node (lf 29153841) (lf 9019312706707468) (lf 29153841) (lf 29153841))) (node (node (lf 14041896524420) (lf 26894752814) (lf 14041896524420) (lf 14041896524420)) (node (lf 90673) (lf 17344191592472) (lf 90673) (lf 90673)) (node (lf 28105870991) (lf 8949223403317294) (lf 28105870991) (lf 28105870991)) (node (lf 32298555) (lf 9020279611227184) (lf 32298555) (lf 32298555))) (node (node (lf 11415071237) (lf 7469551592681488) (lf 11415071237) (lf 11415071237)) (node (lf 64318101) (lf 12806265531420) (lf 64318101) (lf 64318101)) (node (lf 56994457) (lf 8879268049220662) (lf 56994457) (lf 56994457)) (lf 212253)) (node (node (lf 8139281) (lf 6767788291024912) (lf 8139281) (lf 8139281)) (node (lf 8740697631) (lf 6556683935967262) (lf 8740697631) (lf 8740697631)) (node (lf 64342693) (lf 8951426721556558) (lf 64342693) (lf 64342693)) (lf 210267))) (node (node (node (lf 9291426235945476) (lf 14044985595928) (lf 9291426235945476) (lf 9291426235945476)) (node (lf 88621) (lf 7189452077160472) (lf 88621) (lf 88621)) (node (lf 31327621829) (lf 6556273498151980) (lf 31327621829) (lf 31327621829)) (node (lf 64874163) (lf 9023985899595790) (lf 64874163) (lf 64874163))) (node (node (lf 27824823947) (lf 26894758970) (lf 27824823947) (lf 27824823947)) (node (lf 25950510765) (lf 12803044293660) (lf 25950510765) (lf 25950510765)) (node (lf 54894225) (lf 7190829419495470) (lf 54894225) (lf 54894225)) (node (lf 67500789) (lf 9023580025183294) (lf 67500789) (lf 67500789))) (node (node (lf 77335) (lf 17474107488272) (lf 77335) (lf 77335)) (node (lf 48065193) (lf 14044563013660) (lf 48065193) (lf 48065193)) (node (lf 128667) (lf 8881054755629110) (lf 128667) (lf 128667)) (lf 199979)) (node (node (lf 7125357093) (lf 13768897623056) (lf 7125357093) (lf 7125357093)) (node (lf 17062194719) (lf 6768202486936606) (lf 17062194719) (lf 17062194719)) (node (lf 53801) (lf 14527771484202) (lf 53801) (lf 53801)) (lf 218023)))) (node (node (node (node (lf 71303) (lf 210303) (lf 71303) (lf 71303)) (node (lf 24607805063) (lf 7473262444452880) (lf 24607805063) (lf 24607805063)) (node (lf 8950050334534830) (lf 8880639217540126) (lf 8950050334534830) (lf 8950050334534830)) (node (lf 28613165) (lf 8597099701624840) (lf 28613165) (lf 28613165))) (node (node (lf 3938827) (lf 27431573532) (lf 3938827) (lf 3938827)) (node (lf 62216845) (lf 7260370577680408) (lf 62216845) (lf 62216845)) (node (lf 10891859525) (lf 7260785578898476) (lf 10891859525) (lf 10891859525)) (node (lf 126583) (lf 6204153822991396) (lf 126583) (lf 126583))) (node (node (lf 10876099081) (lf 27701380686) (lf 10876099081) (lf 10876099081)) (node (lf 32664022707) (lf 11980286482460) (lf 32664022707) (lf 32664022707)) (node (lf 16796195850388) (lf 8949361647578164) (lf 16796195850388) (lf 16796195850388)) (lf 33881725)) (node (node (lf 29165431433) (lf 13766481694736) (lf 29165431433) (lf 29165431433)) (node (lf 5660817893911712794) (lf 6063278089326622) (lf 5660817893911712794) (lf 5660817893911712794)) (node (lf 124645) (lf 14045667170368) (lf 124645) (lf 124645)) (lf 209815))) (node (node (node (lf 39129733) (lf 13422884311056) (lf 39129733) (lf 39129733)) (node (lf 44388005) (lf 14588952197144) (lf 44388005) (lf 44388005)) (node (lf 38467) (lf 8878441536445480) (lf 38467) (lf 38467)) (node (lf 34288293551) (lf 6696319497816076) (lf 34288293551) (lf 34288293551))) (node (node (lf 4830535838627795972) (lf 17343522076702) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 32128197295) (lf 7471889128649752) (lf 32128197295) (lf 32128197295)) (node (lf 14321218848908) (lf 8880503657633836) (lf 14321218848908) (lf 14321218848908)) (node (lf 25854391406680) (lf 8389845784776742) (lf 25854391406680) (lf 25854391406680))) (node (node (lf 12114126772360) (lf 10464695169040) (lf 12114126772360) (lf 12114126772360)) (node (lf 47539877) (lf 14179586563100) (lf 47539877) (lf 47539877)) (node (lf 126675) (lf 17344198932532) (lf 126675) (lf 126675)) (lf 205711)) (node (node (lf 81439) (lf 8948669620967440) (lf 81439) (lf 81439)) (node (lf 66421429) (lf 8878302755313694) (lf 66421429) (lf 66421429)) (node (lf 27576869) (lf 17344741046348) (lf 27576869) (lf 27576869)) (lf 216399))) (node (node (node (lf 43848327) (lf 17476662393872) (lf 43848327) (lf 43848327)) (node (lf 87595) (lf 6063277284020248) (lf 87595) (lf 87595)) (node (lf 8036632260609156) (lf 8950047231737896) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 28627537) (lf 8317824282959884) (lf 28627537) (lf 28627537))) (node (node (lf 10611335695) (lf 13218341486644) (lf 10611335695) (lf 10611335695)) (node (lf 8737021481) (lf 8950869717981208) (lf 8737021481) (lf 8737021481)) (node (lf 16383207118022) (lf 7190142224722990) (lf 16383207118022) (lf 16383207118022)) (node (lf 66975419) (lf 8319478382252080) (lf 66975419) (lf 66975419))) (node (node (lf 28628560531) (lf 11564209944592) (lf 28628560531) (lf 28628560531)) (node (lf 10911423350197270) (lf 14180660309020) (lf 10911423350197270) (lf 10911423350197270)) (node (lf 47691) (lf 7261199237939254) (lf 47691) (lf 47691)) (lf 210207)) (node (node (lf 17054233) (lf 7471475738044432) (lf 17054233) (lf 17054233)) (node (lf 17062723127) (lf 7260371382986782) (lf 17062723127) (lf 17062723127)) (node (lf 27037223) (lf 14523468636172) (lf 27037223) (lf 27037223)) (lf 220075))) (node (node (node (lf 27022135943) (lf 17480959458328) (lf 27022135943) (lf 27022135943)) (node (lf 6051088909) (lf 8948670694709272) (lf 6051088909) (lf 6051088909)) (node (lf 8177645701663940) (lf 7259960945171500) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 32827989) (lf 8596276678510612) (lf 32827989) (lf 32827989))) (node (node (lf 27829018247) (lf 17479754382394) (lf 27829018247) (lf 27829018247)) (node (lf 25950510737) (lf 14177439071260) (lf 25950510737) (lf 25950510737)) (node (lf 14390073069712) (lf 8950048037044270) (lf 14390073069712) (lf 14390073069712)) (node (lf 130687) (lf 9023445002147920) (lf 130687) (lf 130687))) (node (node (lf 14433815) (lf 6344063994313744) (lf 14433815) (lf 14433815)) (node (lf 48059033) (lf 17480549957660) (lf 48059033) (lf 48059033)) (node (lf 24422941) (lf 7190831030108218) (lf 24422941) (lf 24422941)) (lf 216367)) (node (node (lf 5263726381305709572) (lf 8879262948946960) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 34276212411) (lf 8879264827995166) (lf 34276212411) (lf 34276212411)) (node (lf 31333126312) (lf 16795916888106) (lf 31333126312) (lf 31333126312)) (lf 211321)))) (node (node (node (node (lf 75403) (lf 217471) (lf 75403) (lf 75403)) (node (lf 8104935117636742) (lf 8954167179147280) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 17331158577) (lf 6345029288220712) (lf 17331158577) (lf 17331158577)) (node (lf 34019318445) (lf 8601222870259720) (lf 34019318445) (lf 34019318445))) (node (node (lf 53287563) (lf 33865660444) (lf 53287563) (lf 53287563)) (node (lf 14911036967) (lf 6556820569615384) (lf 14911036967) (lf 14911036967)) (node (lf 5984586550283113540) (lf 7190829151060012) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 60983) (lf 8174890991509540) (lf 60983) (lf 60983))) (node (node (lf 21242377) (lf 34143831678) (lf 21242377) (lf 21242377)) (node (lf 8527424074368146) (lf 13217241782300) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 45591) (lf 7471892886746164) (lf 45591) (lf 45591)) (lf 33881665)) (node (node (lf 15481371) (lf 8878025998356496) (lf 15481371) (lf 15481371)) (node (lf 49112731) (lf 6766965536346142) (lf 49112731) (lf 49112731)) (node (lf 124647) (lf 17481641032768) (lf 124647) (lf 124647)) (lf 217409))) (node (node (node (lf 43326085) (lf 13425300239376) (lf 43326085) (lf 43326085)) (node (lf 44387977) (lf 6062590089247768) (lf 44387977) (lf 44387977)) (node (lf 100933) (lf 6556822717099048) (lf 100933) (lf 100933)) (node (lf 17486886587598) (lf 8315212942824460) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 27552717445) (lf 26894749736) (lf 27552717445) (lf 27552717445)) (node (lf 32128196263) (lf 7190826466705432) (lf 32128196263) (lf 32128196263)) (node (lf 106063) (lf 8954170937243692) (lf 106063) (lf 106063)) (node (lf 33356411) (lf 9019316733239338) (lf 33356411) (lf 33356411))) (node (node (lf 13380115) (lf 6132545443344400) (lf 13380115) (lf 13380115)) (node (lf 92837) (lf 12531118139420) (lf 92837) (lf 92837)) (node (lf 126615) (lf 8880642170330164) (lf 126615) (lf 126615)) (lf 222127)) (node (node (lf 21381065870) (lf 6767375974161424) (lf 21381065870) (lf 21381065870)) (node (lf 17343126792364) (lf 6556271619103774) (lf 17343126792364) (lf 17343126792364)) (node (lf 62247653) (lf 17482448436302) (lf 62247653) (lf 62247653)) (lf 214357))) (node (node (node (lf 43855495) (lf 13422886408216) (lf 43855495) (lf 43855495)) (node (lf 5372023466279846922) (lf 7470652178059288) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 20745735) (lf 17481634741288) (lf 20745735) (lf 20745735)) (node (lf 12956659814027344) (lf 9023435875342348) (lf 12956659814027344) (lf 12956659814027344))) (node (node (lf 23526186635) (lf 26894756918) (lf 23526186635) (lf 23526186635)) (node (lf 12869137) (lf 8881050729097240) (lf 12869137) (lf 12869137)) (node (lf 16383071587470) (lf 8949360842271790) (lf 16383071587470) (lf 16383071587470)) (node (lf 6849983639570143324) (lf 8390122004863024) (lf 6849983639570143324) (lf 6849983639570143324))) (node (node (lf 28635902613) (lf 12526286288912) (lf 28635902613) (lf 28635902613)) (node (lf 10915272581729302) (lf 13219120837660) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 38427) (lf 14045664548918) (lf 38427) (lf 38427)) (lf 199973)) (node (node (lf 20003) (lf 6767925729979408) (lf 20003) (lf 20003)) (node (lf 8471211567) (lf 6556821374921758) (lf 8471211567) (lf 8471211567)) (node (lf 61197991) (lf 14522665423892) (lf 61197991) (lf 61197991)) (lf 207203))) (node (node (node (lf 27022135941) (lf 24176781340) (lf 27022135941) (lf 27022135941)) (node (lf 14642600485) (lf 6767377047903256) (lf 14642600485) (lf 14642600485)) (node (lf 8177645701663880) (lf 6767792049121324) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 16807930421) (lf 8315626333429780) (lf 16807930421) (lf 16807930421))) (node (node (lf 7259957204161670) (lf 26894762048) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 25950507665) (lf 11842310131740) (lf 25950507665) (lf 25950507665)) (node (lf 124627) (lf 17481636314158) (lf 124627) (lf 124627)) (node (lf 6886012573489609790) (lf 8601373730987116) (lf 6886012573489609790) (lf 6886012573489609790))) (node (node (lf 40185479) (lf 13765139512336) (lf 40185479) (lf 40185479)) (node (lf 50680473) (lf 33875359772) (lf 50680473) (lf 50680473)) (node (lf 48719) (lf 8950049647657018) (lf 48719) (lf 48719)) (lf 214325)) (node (node (lf 8034429471640226) (lf 7261194137665552) (lf 8034429471640226) (lf 8034429471640226)) (node (lf 34276212399) (lf 7261196016713758) (lf 34276212399) (lf 34276212399)) (node (lf 62773995) (lf 16798746208360) (lf 62773995) (lf 62773995)) (lf 217465))))) (node (node (node (node (node (lf 5639) (lf 211325) (lf 5639) (lf 5639)) (node (lf 7394316839) (lf 14183093541904) (lf 7394316839) (lf 7394316839)) (node (lf 25684696735) (lf 14183097211934) (lf 25684696735) (lf 25684696735)) (node (lf 62772907) (lf 5851894024521736) (lf 62772907) (lf 62772907))) (node (node (lf 5921439234722948) (lf 25812566044) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 46488229) (lf 8878439388961816) (lf 46488229) (lf 46488229)) (node (lf 20223499) (lf 6767929488075820) (lf 20223499) (lf 20223499)) (node (lf 32943483573) (lf 8388194101403668) (lf 32943483573) (lf 32943483573))) (node (node (lf 6581132813) (lf 14594341644352) (lf 6581132813) (lf 6581132813)) (node (lf 91699) (lf 13216704909340) (lf 91699) (lf 91699)) (node (lf 6128983214411523140) (lf 8951422426589230) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 34560925375)) (node (node (lf 48049799) (lf 8947707548285968) (lf 48049799) (lf 48049799)) (node (lf 25817075864) (lf 17482160576540) (lf 25817075864) (lf 25817075864)) (node (lf 110800) (lf 17481639459898) (lf 110800) (lf 110800)) (lf 214327))) (node (node (node (lf 3412485) (lf 19336542224) (lf 3412485) (lf 3412485)) (node (lf 6587436553) (lf 12389920552984) (lf 6587436553) (lf 6587436553)) (node (lf 50691761) (lf 7470929203451944) (lf 50691761) (lf 50691761)) (node (lf 8882779749193900) (lf 8172963624921100) (lf 8882779749193900) (lf 8882779749193900))) (node (node (lf 7118946179815563) (lf 13215362729502) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 14910508559) (lf 7471614250740760) (lf 14910508559) (lf 14910508559)) (node (lf 5984586550283110412) (lf 14045661927468) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 66973367) (lf 9023988852385828) (lf 66973367) (lf 66973367))) (node (node (lf 23794622089) (lf 17482447125582) (lf 23794622089) (lf 23794622089)) (node (lf 15717386773) (lf 17340426115100) (lf 15717386773) (lf 15717386773)) (node (lf 60951) (lf 7261198969503796) (lf 60951) (lf 60951)) (lf 66113)) (node (node (lf 49100435) (lf 6556132301101072) (lf 49100435) (lf 49100435)) (node (lf 50689717) (lf 8948396622106654) (lf 50689717) (lf 50689717)) (node (lf 120483) (lf 8880643780942912) (lf 120483) (lf 120483)) (lf 209221))) (node (node (node (lf 6907426824589445) (lf 14044983498768) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 44386953) (lf 6766277536267288) (lf 44386953) (lf 44386953)) (node (lf 30791799493) (lf 13768903914536) (lf 30791799493) (lf 30791799493)) (node (lf 29153897) (lf 8315625259687948) (lf 29153897) (lf 29153897))) (node (node (lf 7189451020506244) (lf 14182429793324) (lf 7189451020506244) (lf 7189451020506244)) (node (lf 8385998717799566) (lf 14045656684568) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 32132931275) (lf 7190004785768494) (lf 32132931275) (lf 32132931275)) (node (lf 33355371) (lf 8597242509288496) (lf 33355371) (lf 33355371))) (node (node (lf 76309) (lf 13764334202896) (lf 76309) (lf 76309)) (node (lf 64318101) (lf 14592710305820) (lf 64318101) (lf 64318101)) (node (lf 45593) (lf 7190418176373814) (lf 45593) (lf 45593)) (lf 218393)) (node (node (lf 8141337) (lf 8948807059921936) (lf 8141337) (lf 8141337)) (node (lf 97855) (lf 8878440194268190) (lf 97855) (lf 97855)) (node (lf 62245573) (lf 8881057708419148) (lf 62245573) (lf 62245573)) (lf 213335))) (node (node (node (lf 4757210232804084740) (lf 13426107645976) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 8245123388097674) (lf 6556133374842904) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 28104298181) (lf 8951421621282856) (lf 28104298181) (lf 28104298181)) (node (lf 30729779) (lf 8389842563551246) (lf 30729779) (lf 30729779))) (node (node (lf 27824824975) (lf 13219146793018) (lf 27824824975) (lf 27824824975)) (node (lf 12866065) (lf 11978407427100) (lf 12866065) (lf 12866065)) (node (lf 21273105) (lf 8879266975478830) (lf 21273105) (lf 21273105)) (node (lf 67500795) (lf 8386961177345074) (lf 67500795) (lf 67500795))) (node (node (lf 7471476828873860) (lf 14175560022032) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 64843431) (lf 17342305170460) (lf 64843431) (lf 64843431)) (node (lf 108187) (lf 8880504999811126) (lf 108187) (lf 108187)) (lf 200999)) (node (node (lf 87715) (lf 8878988071037968) (lf 87715) (lf 87715)) (node (lf 17062196767) (lf 7471615056047134) (lf 17062196767) (lf 17062196767)) (node (lf 119401) (lf 14523744937002) (lf 119401) (lf 119401)) (lf 213361)))) (node (node (node (node (lf 75397) (lf 217469) (lf 75397) (lf 75397)) (node (lf 24607806119) (lf 7473125005498384) (lf 24607806119) (lf 24607806119)) (node (lf 34275684015) (lf 7473126884546590) (lf 34275684015) (lf 34275684015)) (node (lf 28628557) (lf 8174200038640648) (lf 28628557) (lf 28628557))) (node (node (lf 7048439728771718) (lf 52463132) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 45435533) (lf 6767789364766744) (lf 45435533) (lf 45435533)) (node (lf 54367883) (lf 6768204365984812) (lf 54367883) (lf 54367883)) (node (lf 16868812368052) (lf 9023986704902164) (lf 16868812368052) (lf 16868812368052))) (node (node (lf 12853775) (lf 17480559688768) (lf 12853775) (lf 12853775)) (node (lf 32662973107) (lf 14591099686940) (lf 32662973107) (lf 32662973107)) (node (lf 14872050501780) (lf 7190143030029364) (lf 14872050501780) (lf 14872050501780)) (lf 17626476174526)) (node (node (lf 20574972553) (lf 6415119933788176) (lf 20574972553) (lf 20574972553)) (node (lf 11056284949046298) (lf 17345794844700) (lf 11056284949046298) (lf 11056284949046298)) (node (lf 6381115388755739682) (lf 8881055292500026) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 212283))) (node (node (node (lf 18098693) (lf 11222518873104) (lf 18098693) (lf 18098693)) (node (lf 14105727525) (lf 26883405848) (lf 14105727525) (lf 14105727525)) (node (lf 67470001) (lf 6767379195386920) (lf 67470001) (lf 67470001)) (node (lf 33349167) (lf 9017388561344524) (lf 33349167) (lf 33349167))) (node (node (lf 10346570253) (lf 14044987168798) (lf 10346570253) (lf 10346570253)) (node (lf 25682075303) (lf 13768899720216) (lf 25682075303) (lf 25682075303)) (node (lf 31864494733) (lf 17481635789868) (lf 31864494733) (lf 31864494733)) (node (lf 13238135866576984) (lf 8597241167111206) (lf 13238135866576984) (lf 13238135866576984))) (node (node (lf 28089588361) (lf 17483252431956) (lf 28089588361) (lf 28089588361)) (node (lf 92851) (lf 13217510218780) (lf 92851) (lf 92851)) (node (lf 126681) (lf 14045664024628) (lf 126681) (lf 126681)) (lf 67500737)) (node (node (lf 7616013) (lf 7259819748120592) (lf 7616013) (lf 7616013)) (node (lf 66418357) (lf 7189452882466846) (lf 66418357) (lf 66418357)) (node (lf 117349) (lf 8954173621598272) (lf 117349) (lf 117349)) (lf 218445))) (node (node (node (lf 18632199) (lf 17339223439376) (lf 18632199) (lf 18632199)) (node (lf 61170345) (lf 7469964983286808) (lf 61170345) (lf 61170345)) (node (lf 8036632798268098) (lf 7261197358891048) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 33873513) (lf 8315762698642444) (lf 33873513) (lf 33873513))) (node (node (lf 73231) (lf 14042169907246) (lf 73231) (lf 73231)) (node (lf 6589012521) (lf 17481630546968) (lf 6589012521) (lf 6589012521)) (node (lf 32132931215) (lf 6556823522405422) (lf 32132931215) (lf 32132931215)) (node (lf 66976507) (lf 8387373225773104) (lf 66976507) (lf 66976507))) (node (node (lf 11422413333) (lf 8876926486720528) (lf 11422413333) (lf 11422413333)) (node (lf 32930876053) (lf 13218583964700) (lf 32930876053) (lf 32930876053)) (node (lf 111305) (lf 8949636793922614) (lf 111305) (lf 111305)) (lf 215325)) (node (node (lf 17055257) (lf 13768092313616) (lf 17055257) (lf 17055257)) (node (lf 17062723131) (lf 6767790170073118) (lf 17062723131) (lf 17062723131)) (node (lf 60132005) (lf 8954176305952852) (lf 60132005) (lf 60132005)) (lf 212315))) (node (node (node (lf 20573393543) (lf 14182424550424) (lf 20573393543) (lf 20573393543)) (node (lf 6588487205) (lf 7259820821862424) (lf 6588487205) (lf 6588487205)) (node (lf 28104297097) (lf 6767379732257836) (lf 28104297097) (lf 28104297097)) (node (lf 8813030826419378) (lf 5992633124538388) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 27829018251) (lf 14182433463354) (lf 27829018251) (lf 27829018251)) (node (lf 23802501777) (lf 13215362726940) (lf 23802501777) (lf 23802501777)) (node (lf 54893257) (lf 7261198164197422) (lf 54893257) (lf 54893257)) (node (lf 67500781) (lf 9023992342046782) (lf 67500781) (lf 67500781))) (node (node (lf 8139287) (lf 5921851526102032) (lf 8139287) (lf 8139287)) (node (lf 48065177) (lf 14182002491420) (lf 48065177) (lf 48065177)) (node (lf 33609585818) (lf 8951423500331062) (lf 33609585818) (lf 33609585818)) (lf 208171)) (node (node (lf 5262036981152760836) (lf 7190413076100112) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 17062190623) (lf 13768901293086) (lf 17062190623) (lf 17062190623)) (node (lf 31333140680) (lf 15971283161130) (lf 31333140680) (lf 31333140680)) (lf 219505)))) (node (node (node (node (lf 75399) (lf 211867) (lf 75399) (lf 75399)) (node (lf 6415535501558918) (lf 8951006083193872) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 8949980942916766) (lf 8881051534403614) (lf 8949980942916766) (lf 8949980942916766)) (node (lf 16805829165) (lf 8315762161771528) (lf 16805829165) (lf 16805829165))) (node (node (lf 19682827) (lf 27700010012) (lf 19682827) (lf 19682827)) (node (lf 8315629705185420) (lf 7471476811786264) (lf 8315629705185420) (lf 8315629705185420)) (node (lf 14649955909) (lf 8879266707043372) (lf 14649955909) (lf 14649955909)) (node (lf 61043) (lf 6696735035905060) (lf 61043) (lf 61043))) (node (node (lf 12853773) (lf 28506687060) (lf 12853773) (lf 12853773)) (node (lf 6556824359486610) (lf 12392604915740) (lf 6556824359486610) (lf 6556824359486610)) (node (lf 45651) (lf 6768205439726644) (lf 45651) (lf 45651)) (lf 33881725)) (node (node (lf 14863981684872) (lf 7189176125509648) (lf 14863981684872) (lf 14863981684872)) (node (lf 50165427) (lf 6133646834028574) (lf 50165427) (lf 50165427)) (node (lf 117443) (lf 14183106124864) (lf 117443) (lf 117443)) (lf 211265))) (node (node (node (lf 43324037) (lf 12391421077520) (lf 43324037) (lf 43324037)) (node (lf 46486183) (lf 17337741752344) (lf 46486183) (lf 46486183)) (node (lf 101059) (lf 13768098605096) (lf 101059) (lf 101059)) (node (lf 32139746991) (lf 8314800625960972) (lf 32139746991) (lf 32139746991))) (node (node (lf 23257750155) (lf 17480961031198) (lf 23257750155) (lf 23257750155)) (node (lf 32124526223) (lf 8879264022688792) (lf 32124526223) (lf 32124526223)) (node (lf 16245767640204) (lf 8950872402335788) (lf 16245767640204) (lf 16245767640204)) (node (lf 25855734108248) (lf 9023989120821286) (lf 25855734108248) (lf 25855734108248))) (node (node (lf 14313150027912) (lf 5569595485728784) (lf 14313150027912) (lf 14313150027912)) (node (lf 47539861) (lf 14591904996380) (lf 47539861) (lf 47539861)) (node (lf 108183) (lf 17481637887028) (lf 108183) (lf 108183)) (lf 206083)) (node (node (lf 16530959) (lf 6345163505949712) (lf 16530959) (lf 16530959)) (node (lf 66421421) (lf 8948671500015646) (lf 66421421) (lf 66421421)) (node (lf 30722629) (lf 17482180000844) (lf 30722629) (lf 30722629)) (lf 218447))) (node (node (node (lf 52236935) (lf 17480957361168) (lf 52236935) (lf 52236935)) (node (lf 7931189803) (lf 6344752262828056) (lf 7931189803) (lf 7931189803)) (node (lf 8036632797480068) (lf 14045660878888) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 28627505) (lf 9021511729979404) (lf 28627505) (lf 28627505))) (node (node (lf 10615529999) (lf 14182431890484) (lf 10615529999) (lf 10615529999)) (node (lf 12869161) (lf 7473263518194712) (lf 12869161) (lf 12869161)) (node (lf 14321487285390) (lf 7260510969424942) (lf 14321487285390) (lf 14321487285390)) (node (lf 65922747) (lf 8389847126954032) (lf 65922747) (lf 65922747))) (node (node (lf 28635900563) (lf 11839088900112) (lf 28635900563) (lf 28635900563)) (node (lf 10915272581735462) (lf 14592978742300) (lf 10915272581735462) (lf 10915272581735462)) (node (lf 63069) (lf 7472305472045110) (lf 63069) (lf 63069)) (lf 217375)) (node (node (lf 17054225) (lf 8878850632083472) (lf 17054225) (lf 17054225)) (node (lf 8740691487) (lf 7471477617092638) (lf 8740691487) (lf 8740691487)) (node (lf 62771943) (lf 16246153205772) (lf 62771943) (lf 62771943)) (lf 197987))) (node (node (node (lf 20573393541) (lf 26213891100) (lf 20573393541) (lf 20573393541)) (node (lf 14641550885) (lf 6345164579691544) (lf 14641550885) (lf 14641550885)) (node (lf 7614145052117128) (lf 7471067179277356) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 32827957) (lf 9018489146722324) (lf 32827957) (lf 32827957))) (node (node (lf 27829026447) (lf 17480968371258) (lf 27829026447) (lf 27829026447)) (node (lf 25950509737) (lf 14589757504540) (lf 25950509737) (lf 25950509737)) (node (lf 43603) (lf 14045662451758) (lf 43603) (lf 43603)) (node (lf 6886012574028586078) (lf 8601235755161704) (lf 6886012574028586078) (lf 6886012574028586078))) (node (node (lf 14429703) (lf 6414432739015696) (lf 14429703) (lf 14429703)) (node (lf 50686633) (lf 27432884252) (lf 50686633) (lf 50686633)) (node (lf 32815693) (lf 7261199774810170) (lf 32815693) (lf 32815693)) (lf 197939)) (node (node (lf 24338846373) (lf 8949631693648912) (lf 24338846373) (lf 24338846373)) (node (lf 25954184863) (lf 8949633572697118) (lf 25954184863) (lf 25954184863)) (node (lf 31332602024) (lf 17620550615082) (lf 31332602024) (lf 31332602024)) (lf 213369)))) (node (node (node (node (lf 99979) (lf 219519) (lf 99979) (lf 99979)) (node (lf 86569) (lf 10878086297624) (lf 86569) (lf 86569)) (node (lf 22007429495856) (lf 6415398032922664) (lf 22007429495856) (lf 22007429495856)) (node (lf 17349179197644) (lf 9023985094289416) (lf 17349179197644) (lf 17349179197644))) (node (node (lf 44899979) (lf 33874049052) (lf 44899979) (lf 44899979)) (node (lf 6319525391) (lf 6767926803721240) (lf 6319525391) (lf 6319525391)) (node (lf 5984022775292528652) (lf 7261197895761964) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 33353271) (lf 8315628480913444) (lf 33353271) (lf 33353271))) (node (node (lf 10884489737) (lf 14595952257100) (lf 10884489737) (lf 10884489737)) (node (lf 92725) (lf 26888656924) (lf 92725) (lf 92725)) (node (lf 42567) (lf 8879267780785204) (lf 42567) (lf 42567)) (lf 33881665)) (node (node (lf 15482395) (lf 8948394743058448) (lf 15482395) (lf 15482395)) (node (lf 49108635) (lf 13766485364766) (lf 49108635) (lf 49108635)) (node (lf 118467) (lf 7473131447949376) (lf 118467) (lf 118467)) (lf 220481))) (node (node (node (lf 51714693) (lf 13216054804496) (lf 51714693) (lf 51714693)) (node (lf 61166247) (lf 6132958833949720) (lf 61166247) (lf 61166247)) (node (lf 13578312261) (lf 6767928951204904) (lf 13578312261) (lf 13578312261)) (node (lf 17486886587566) (lf 8385581687526412) (lf 17486886587566) (lf 17486886587566))) (node (node (lf 27560059533) (lf 14182428744744) (lf 27560059533) (lf 27560059533)) (node (lf 32123997839) (lf 7261195211407384) (lf 32123997839) (lf 32123997839)) (node (lf 6020685853485732934) (lf 6415948594047022) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 32831091) (lf 8316591358901290) (lf 32831091) (lf 32831091))) (node (node (lf 39660179) (lf 6343651677450256) (lf 39660179) (lf 39660179)) (node (lf 92821) (lf 12805997094940) (lf 92821) (lf 92821)) (node (lf 16934037458070) (lf 8881054487193652) (lf 16934037458070) (lf 16934037458070)) (lf 206089)) (node (node (lf 25543128214) (lf 13767287004176) (lf 25543128214) (lf 25543128214)) (node (lf 33873294516) (lf 6767377853209630) (lf 33873294516) (lf 33873294516)) (node (lf 64344805) (lf 17345814788180) (lf 64344805) (lf 64344805)) (lf 217429))) (node (node (node (lf 52252295) (lf 12391423174680) (lf 52252295) (lf 52252295)) (node (lf 25144679083) (lf 8948395816800280) (lf 25144679083) (lf 25144679083)) (node (lf 54366919) (lf 7473128226723880) (lf 54366919) (lf 54366919)) (node (lf 12956659814027312) (lf 9023985631160332) (lf 12956659814027312) (lf 12956659814027312))) (node (node (lf 27821153931) (lf 14182432414774) (lf 27821153931) (lf 27821153931)) (node (lf 12868137) (lf 8951419473799192) (lf 12868137) (lf 12868137)) (node (lf 107089) (lf 6768204634420270) (lf 107089) (lf 107089)) (node (lf 13378874296035436) (lf 8601228238968880) (lf 13378874296035436) (lf 13378874296035436))) (node (node (lf 28635900549) (lf 12801165244432) (lf 28635900549) (lf 28635900549)) (node (lf 50163379) (lf 26892334108) (lf 50163379) (lf 50163379)) (node (lf 63003) (lf 14183103503414) (lf 63003) (lf 63003)) (lf 204069)) (node (node (lf 22051) (lf 13768360750096) (lf 22051) (lf 22051)) (node (lf 8471211551) (lf 6767927609027614) (lf 8471211551) (lf 8471211551)) (node (lf 62770887) (lf 14522669618212) (lf 62770887) (lf 62770887)) (lf 209251))) (node (node (node (lf 22722978441) (lf 24470383644) (lf 22722978441) (lf 22722978441)) (node (lf 14642600461) (lf 13767289101336) (lf 14642600461) (lf 14642600461)) (node (lf 8177645701662856) (lf 13768099653676) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 6705727163172169780) (lf 8597101312237588) (lf 6705727163172169780) (lf 6705727163172169780))) (node (node (lf 7259959083474570) (lf 14044585826368) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 13217941772456) (lf 11979749609500) (lf 13217941772456) (lf 13217941772456)) (node (lf 108179) (lf 7473129032030254) (lf 108179) (lf 108179)) (node (lf 6885977045520137278) (lf 9023998516062316) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 48050839) (lf 7188488930737168) (lf 48050839) (lf 48050839)) (node (lf 25817606312) (lf 34143796252) (lf 25817606312) (lf 25817606312)) (node (lf 65119) (lf 14045665597498) (lf 65119) (lf 65119)) (lf 219445)) (node (node (lf 8033879178167428) (lf 7472300371771408) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 34276212383) (lf 7472302250819614) (lf 34276212383) (lf 34276212383)) (node (lf 65919723) (lf 17624163474515) (lf 65919723) (lf 65919723)) (lf 219513))))) (node (node (node (node (node (lf 4650039322884967428) (lf 212349) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 13838868007) (lf 14595410405392) (lf 13838868007) (lf 13838868007)) (node (lf 34275686063) (lf 14595414075422) (lf 34275686063) (lf 34275686063)) (node (lf 61707947) (lf 6203737748031496) (lf 61707947) (lf 61707947))) (node (node (lf 7047339141565572) (lf 26222821404) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 46488205) (lf 8948808133663768) (lf 46488205) (lf 46488205)) (node (lf 54368971) (lf 13768368090156) (lf 54368971) (lf 54368971)) (node (lf 17350255036628) (lf 8600949602963476) (lf 17350255036628) (lf 17350255036628))) (node (node (lf 4464137) (lf 14594751899712) (lf 4464137) (lf 4464137)) (node (lf 7933291059) (lf 26887606300) (lf 7933291059) (lf 7933291059)) (node (lf 6128138514200037396) (lf 8954171205679150) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 17626477227246)) (node (node (lf 78361) (lf 6063276210278416) (lf 78361) (lf 78361)) (node (lf 95803) (lf 14596199980060) (lf 95803) (lf 95803)) (node (lf 131288) (lf 7473130642643002) (lf 131288) (lf 131288)) (lf 219447))) (node (node (node (lf 9703941) (lf 21915252752) (lf 9703941) (lf 9703941)) (node (lf 14105727527) (lf 12527360030744) (lf 14105727527) (lf 14105727527)) (node (lf 67470015) (lf 8878304097490984) (lf 67470015) (lf 67470015)) (node (lf 17349177612460) (lf 8313701114325004) (lf 17349177612460) (lf 17349177612460))) (node (node (lf 72205) (lf 13215363530782) (lf 72205) (lf 72205)) (node (lf 5444222897855679502) (lf 8878989144779800) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 28105348805) (lf 14183100881964) (lf 28105348805) (lf 28105348805)) (node (lf 64868023) (lf 6697147621204006) (lf 64868023) (lf 64868023))) (node (node (lf 28089589385) (lf 17345794844707) (lf 28089589385) (lf 28089589385)) (node (lf 21172725499924) (lf 17477865592860) (lf 21172725499924) (lf 21172725499924)) (node (lf 6165082517612825622) (lf 7472305203609652) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 67501821)) (node (node (lf 49100427) (lf 6767238535206928) (lf 49100427) (lf 49100427)) (node (lf 50689709) (lf 6133921711937566) (lf 50689709) (lf 50689709)) (node (lf 124611) (lf 8951012525644864) (lf 124611) (lf 124611)) (lf 211277))) (node (node (node (lf 3936775) (lf 14182422453264) (lf 3936775) (lf 3936775)) (node (lf 61166245) (lf 13765141609496) (lf 61166245) (lf 61166245)) (node (lf 28641168005) (lf 7471891276133416) (lf 28641168005) (lf 28641168005)) (node (lf 33873517) (lf 8385994004389900) (lf 33873517) (lf 33873517))) (node (node (lf 14041896524426) (lf 12805219316782) (lf 14041896524426) (lf 14041896524426)) (node (lf 8386960926004366) (lf 14183095639064) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 28105873039) (lf 7260373530470446) (lf 28105873039) (lf 28105873039)) (node (lf 33355323) (lf 8316592164207664) (lf 33355323) (lf 33355323))) (node (node (lf 7121154581) (lf 7188076613873680) (lf 7121154581) (lf 7121154581)) (node (lf 47532693) (lf 17341499861020) (lf 47532693) (lf 47532693)) (node (lf 111317) (lf 7260786921075766) (lf 111317) (lf 111317)) (lf 220441)) (node (node (lf 8141329) (lf 6415944567515152) (lf 8141329) (lf 8141329)) (node (lf 8740697655) (lf 8948808938970142) (lf 8740697655) (lf 8740697655)) (node (lf 62245541) (lf 8951426453121100) (lf 62245541) (lf 62245541)) (lf 214359))) (node (node (node (lf 9291425160367108) (lf 26894741528) (lf 9291425160367108) (lf 9291425160367108)) (node (lf 8245948021818506) (lf 6767239608948760) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 27030030985) (lf 8954170400372776) (lf 27030030985) (lf 27030030985)) (node (lf 64875251) (lf 8600948797657102) (lf 64875251) (lf 64875251))) (node (node (lf 27829019279) (lf 13426116558906) (lf 27829019279) (lf 27829019279)) (node (lf 17064465) (lf 12390725860380) (lf 17064465) (lf 17064465)) (node (lf 54894285) (lf 8949635720180782) (lf 54894285) (lf 54894285)) (node (lf 66451181) (lf 8599305972654142) (lf 66451181) (lf 66451181))) (node (node (lf 14592727393412) (lf 14587878455312) (lf 14592727393412) (lf 14592727393412)) (node (lf 8668436843023510) (lf 17479744648220) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 128715) (lf 8950873744513078) (lf 128715) (lf 128715)) (lf 202023)) (node (node (lf 91811) (lf 8949356815739920) (lf 91811) (lf 91811)) (node (lf 8470158879) (lf 8878989950086174) (lf 8470158879) (lf 8470158879)) (node (lf 53863) (lf 14525355555882) (lf 53863) (lf 53863)) (lf 215409)))) (node (node (node (node (lf 83589) (lf 219517) (lf 83589) (lf 83589)) (node (lf 23532490375) (lf 8880499899537424) (lf 23532490375) (lf 23532490375)) (node (lf 34275683999) (lf 8880501778585630) (lf 34275683999) (lf 34275683999)) (node (lf 32823885) (lf 6697143594672136) (lf 32823885) (lf 32823885))) (node (node (lf 7048439728771716) (lf 52528668) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 62216869) (lf 13768094410776) (lf 62216869) (lf 62216869)) (node (lf 8247326714725514) (lf 13768904963116) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 8883330578753716) (lf 6203878945082404) (lf 8883330578753716) (lf 8883330578753716))) (node (node (lf 4463113) (lf 17480969944128) (lf 4463113) (lf 4463113)) (node (lf 25146254995) (lf 17339889242140) (lf 25146254995) (lf 25146254995)) (node (lf 16796599297172) (lf 7260511774731316) (lf 16796599297172) (lf 16796599297172)) (lf 17557085609150)) (node (node (lf 40185493) (lf 6555857423192080) (lf 40185493) (lf 40185493)) (node (lf 11056284949042202) (lf 17483234322460) (lf 11056284949042202) (lf 11056284949042202)) (node (lf 118501) (lf 8951424037201978) (lf 118501) (lf 118501)) (lf 215355))) (node (node (node (lf 18106885) (lf 13421542128656) (lf 18106885) (lf 18106885)) (node (lf 14103628297) (lf 14039194286104) (lf 14103628297) (lf 14103628297)) (node (lf 67470001) (lf 13767293295656) (lf 67470001) (lf 67470001)) (node (lf 29138479) (lf 5992632050796556) (lf 29138479) (lf 29138479))) (node (node (lf 10346576397) (lf 14182426123294) (lf 10346576397) (lf 10346576397)) (node (lf 23802498703) (lf 7190414149841944) (lf 23802498703) (lf 23802498703)) (node (lf 31863442061) (lf 7262022529488940) (lf 31863442061) (lf 31863442061)) (node (lf 25855734114408) (lf 8386959566732326) (lf 25855734114408) (lf 25855734114408))) (node (node (lf 28097979021) (lf 17488612752508) (lf 28097979021) (lf 28097979021)) (node (lf 47539861) (lf 26889182236) (lf 47539861) (lf 47539861)) (node (lf 111255) (lf 14183102979124) (lf 111255) (lf 111255)) (lf 34560669888)) (node (node (lf 7612941) (lf 7470925982226448) (lf 7612941) (lf 7612941)) (node (lf 66418349) (lf 7259821627168798) (lf 66418349) (lf 66418349)) (node (lf 30724709) (lf 14183645092940) (lf 30724709) (lf 30724709)) (lf 210255))) (node (node (node (lf 37556871) (lf 17336668030480) (lf 37556871) (lf 37556871)) (node (lf 61166217) (lf 8877339877325848) (lf 61166217) (lf 61166217)) (node (lf 7473132551373956) (lf 7472303592996904) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 29151793) (lf 8316587332369420) (lf 29151793) (lf 29151793))) (node (node (lf 10607664651) (lf 14182430317614) (lf 10607664651) (lf 10607664651)) (node (lf 8737021485) (lf 7473126079240216) (lf 8737021485) (lf 8737021485)) (node (lf 32132404879) (lf 6767929756511278) (lf 32132404879) (lf 32132404879)) (node (lf 66451131) (lf 9020691928090672) (lf 66451131) (lf 66451131))) (node (node (lf 11422415381) (lf 8947295231422480) (lf 11422415381) (lf 11422415381)) (node (lf 93751) (lf 26891283484) (lf 93751) (lf 93751)) (node (lf 111257) (lf 13769712894006) (lf 111257) (lf 111257)) (lf 217373)) (node (node (lf 17055249) (lf 7190000759236624) (lf 17055249) (lf 17055249)) (node (lf 8740695599) (lf 13768095983646) (lf 8740695599) (lf 8740695599)) (node (lf 27577895) (lf 14522662278152) (lf 27577895) (lf 27577895)) (lf 218459))) (node (node (node (lf 22722974343) (lf 14594741413912) (lf 22722974343) (lf 22722974343)) (node (lf 6588487181) (lf 7470927055968280) (lf 6588487181) (lf 6588487181)) (node (lf 31325522569) (lf 13767294344236) (lf 31325522569) (lf 31325522569)) (node (lf 125557) (lf 6203739358644244) (lf 125557) (lf 125557))) (node (node (lf 23529856647) (lf 14594750326842) (lf 23529856647) (lf 23529856647)) (node (lf 25950510761) (lf 26884979740) (lf 25950510761) (lf 25950510761)) (node (lf 54893201) (lf 7472304398303278) (lf 54893201) (lf 54893201)) (node (lf 66448109) (lf 9023443391535172) (lf 66448109) (lf 66448109))) (node (node (lf 14430743) (lf 6062589015505936) (lf 14430743) (lf 14430743)) (node (lf 50687657) (lf 14594320924700) (lf 50687657) (lf 50687657)) (node (lf 24422989) (lf 8954172279420982) (lf 24422989) (lf 24422989)) (lf 211245)) (node (node (lf 5263725831013024772) (lf 7260781820802064) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 25954186927) (lf 7190414955148318) (lf 25954186927) (lf 25954186927)) (node (lf 31333140648) (lf 16246161070122) (lf 31333140648) (lf 31333140648)) (lf 221553)))) (node (node (node (node (lf 83591) (lf 213375) (lf 83591) (lf 83591)) (node (lf 8104935923207842) (lf 8881049655355408) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 98881) (lf 8951420279105566) (lf 98881) (lf 98881)) (node (lf 6561611424266754092) (lf 8386955540200456) (lf 6561611424266754092) (lf 6561611424266754092))) (node (node (lf 37558923) (lf 28496930844) (lf 37558923) (lf 37558923)) (node (lf 89647) (lf 8878851705825304) (lf 89647) (lf 89647)) (node (lf 10891856397) (lf 8949635451745324) (lf 10891856397) (lf 10891856397)) (node (lf 65143) (lf 8315216164049956) (lf 65143) (lf 65143))) (node (node (lf 21242381) (lf 33875396220) (lf 21242381) (lf 21242381)) (node (lf 8527424343074466) (lf 12530044393500) (lf 8527424343074466) (lf 8527424343074466)) (node (lf 45639) (lf 13768907060276) (lf 45639) (lf 45639)) (lf 17347443265)) (node (node (lf 79387) (lf 7259544870211600) (lf 79387) (lf 79387)) (node (lf 50165419) (lf 6344753068134430) (lf 50165419) (lf 50165419)) (node (lf 117411) (lf 14595422988352) (lf 117411) (lf 117411)) (lf 213313))) (node (node (node (lf 51712645) (lf 13424763366416) (lf 51712645) (lf 51712645)) (node (lf 23800925833) (lf 17475181230104) (lf 23800925833) (lf 23800925833)) (node (lf 102083) (lf 8878853853308968) (lf 102083) (lf 102083)) (node (lf 34288291503) (lf 6204150601765900) (lf 34288291503) (lf 34288291503))) (node (node (lf 27560057483) (lf 12392097146920) (lf 27560057483) (lf 27560057483)) (node (lf 32123999911) (lf 8949632767390744) (lf 32123999911) (lf 32123999911)) (node (lf 16245364197516) (lf 8880641096588332) (lf 16245364197516) (lf 16245364197516)) (node (lf 25855733583960) (lf 6697148158074922) (lf 25855733583960) (lf 25855733583960))) (node (node (lf 14317311564936) (lf 5921439209238544) (lf 14317311564936) (lf 14317311564936)) (node (lf 64318131) (lf 17340694551580) (lf 64318131) (lf 64318131)) (node (lf 126663) (lf 7473129837336628) (lf 126663) (lf 126663)) (lf 209815)) (node (node (lf 5155429569463331854) (lf 6415532250651664) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 66415277) (lf 6345165384997918) (lf 66415277) (lf 66415277)) (node (lf 30722597) (lf 14596230391886) (lf 30722597) (lf 30722597)) (lf 211285))) (node (node (node (lf 43851399) (lf 26212317208) (lf 43851399) (lf 43851399)) (node (lf 7931188747) (lf 6766964731039768) (lf 7931188747) (lf 7931188747)) (node (lf 101959) (lf 14595416696872) (lf 101959) (lf 101959)) (node (lf 33870385) (lf 8390117173024780) (lf 33870385) (lf 33870385))) (node (node (lf 10615537167) (lf 14594748753972) (lf 10615537167) (lf 10615537167)) (node (lf 8737021457) (lf 8880638412233752) (lf 8737021457) (lf 8737021457)) (node (lf 16383207117966) (lf 7471617203530798) (lf 16383207117966) (lf 16383207117966)) (node (lf 8954181570909370) (lf 8600953361059888) (lf 8954181570909370) (lf 8954181570909370))) (node (node (lf 24333593221) (lf 11976528377872) (lf 24333593221) (lf 24333593221)) (node (lf 10915272581735446) (lf 17341768297500) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 47643) (lf 8879680366084150) (lf 47643) (lf 47643)) (lf 218399)) (node (node (lf 17052177) (lf 8949219376785424) (lf 17052177) (lf 17052177)) (node (lf 17062723119) (lf 8878852511131678) (lf 17062723119) (lf 17062723119)) (node (lf 64869095) (lf 16374054823436) (lf 64869095) (lf 64869095)) (lf 200035))) (node (node (node (lf 27015844485) (lf 26216517660) (lf 27015844485) (lf 27015844485)) (node (lf 14641550861) (lf 6415533324393496) (lf 14641550861) (lf 14641550861)) (node (lf 8177095005538440) (lf 8878442073316396) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 30722613) (lf 6204151675507732) (lf 30722613) (lf 30722613))) (node (node (lf 6132957785691270) (lf 26893910051) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 23801975441) (lf 17338547059740) (lf 23801975441) (lf 23801975441)) (node (lf 109267) (lf 14595418269742) (lf 109267) (lf 109267)) (node (lf 6886012574028577854) (lf 8601373194116200) (lf 6886012574028577854) (lf 6886012574028577854))) (node (node (lf 40185491) (lf 6555170228419600) (lf 40185491) (lf 40185491)) (node (lf 50686617) (lf 27701320732) (lf 50686617) (lf 50686617)) (node (lf 24418845) (lf 7472306008916026) (lf 24418845) (lf 24418845)) (lf 205107)) (node (node (lf 30783396517) (lf 13769702932496) (lf 30783396517) (lf 30783396517)) (node (lf 34276212407) (lf 13769706602526) (lf 34276212407) (lf 34276212407)) (node (lf 29152811) (lf 16795922131006) (lf 29152811) (lf 29152811)) (lf 214393)))) (node (node (node (node (lf 83603) (lf 221567) (lf 83603) (lf 83603)) (node (lf 6587436581) (lf 11565283686424) (lf 6587436581) (lf 6587436581)) (node (lf 99007) (lf 6556135522326568) (lf 99007) (lf 99007)) (node (lf 17349179197612) (lf 8313288797461516) (lf 17349179197612) (lf 17349179197612))) (node (node (lf 53288587) (lf 34134096924) (lf 53288587) (lf 53288587)) (node (lf 14910510631) (lf 13768362847256) (lf 14910510631) (lf 14910510631)) (node (lf 5984585725245949964) (lf 7472304129867820) (lf 5984585725245949964) (lf 5984585725245949964)) (node (lf 66973427) (lf 8597240898675748) (lf 66973427) (lf 66973427))) (node (node (lf 4902734445166467080) (lf 14595960645708) (lf 4902734445166467080) (lf 4902734445166467080)) (node (lf 7126927893) (lf 14041878648860) (lf 7126927893) (lf 7126927893)) (node (lf 61011) (lf 8949636525487156) (lf 61011) (lf 61011)) (lf 66173)) (node (node (lf 41760403) (lf 6133919832889360) (lf 41760403) (lf 41760403)) (node (lf 25684694683) (lf 7189178004557854) (lf 25684694683) (lf 25684694683)) (node (lf 118435) (lf 8880506341988416) (lf 118435) (lf 118435)) (lf 222127))) (node (node (node (lf 43330181) (lf 13426105548816) (lf 43330181) (lf 43330181)) (node (lf 31317118601) (lf 6344065068055576) (lf 31317118601) (lf 31317118601)) (node (lf 11406618723124228) (lf 13768367041576) (lf 11406618723124228) (lf 11406618723124228)) (node (lf 16455422287022) (lf 6697144131543052) (lf 16455422287022) (lf 16455422287022))) (node (node (lf 27560057477) (lf 14591120418856) (lf 27560057477) (lf 27560057477)) (node (lf 32128196239) (lf 7472301445513240) (lf 32128196239) (lf 32128196239)) (node (lf 6020121941324106766) (lf 6556686083450926) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 32831083) (lf 8598066337709098) (lf 32831083) (lf 32831083))) (node (node (lf 40708755) (lf 6414020422152208) (lf 40708755) (lf 40708755)) (node (lf 125621) (lf 13218315528220) (lf 125621) (lf 125621)) (node (lf 111193) (lf 8951423231895604) (lf 111193) (lf 111193)) (lf 206093)) (node (node (lf 25543128206) (lf 7259957187075088) (lf 25543128206) (lf 25543128206)) (node (lf 33873294508) (lf 13767290674206) (lf 33873294508) (lf 33873294508)) (node (lf 61196997) (lf 17483253742676) (lf 61196997) (lf 61196997)) (lf 218453))) (node (node (node (lf 6977933276680327) (lf 13424497027096) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 25144153739) (lf 6133920906631192) (lf 25144153739) (lf 25144153739)) (node (lf 60658375) (lf 8950871865464872) (lf 60658375) (lf 60658375)) (node (lf 12956659814015024) (lf 8595176361568270) (lf 12956659814015024) (lf 12956659814015024))) (node (node (lf 21378702983) (lf 14594749278262) (lf 21378702983) (lf 21378702983)) (node (lf 17064493) (lf 8954168252889112) (lf 17064493) (lf 17064493)) (node (lf 21274189) (lf 13768905487406) (lf 21274189) (lf 21274189)) (node (lf 13378874296035420) (lf 9023440707180592) (lf 13378874296035420) (lf 13378874296035420))) (node (node (lf 12389946041476) (lf 13213483677712) (lf 12389946041476) (lf 12389946041476)) (node (lf 48064167) (lf 14043757704220) (lf 48064167) (lf 48064167)) (node (lf 6237280849675981850) (lf 17344199456822) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 207141)) (node (node (lf 26147) (lf 7190138198191120) (lf 26147) (lf 26147)) (node (lf 17062196791) (lf 13768364420126) (lf 17062196791) (lf 17062196791)) (node (lf 62770855) (lf 14523474927652) (lf 62770855) (lf 62770855)) (lf 203117))) (node (node (node (lf 27017945737) (lf 26220194844) (lf 27017945737) (lf 27017945737)) (node (lf 14641547789) (lf 7189589516114968) (lf 14641547789) (lf 14641547789)) (node (lf 104011) (lf 7190004517333036) (lf 104011) (lf 104011)) (node (lf 34021435093) (lf 9019313780449300) (lf 34021435093) (lf 34021435093))) (node (node (lf 7259959083474566) (lf 14044996081728) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 13217941772432) (lf 12392068042780) (lf 13217941772432) (lf 13217941772432)) (node (lf 109141) (lf 8950872670771246) (lf 109141) (lf 109141)) (node (lf 34560931567) (lf 9023998784497774) (lf 34560931567) (lf 34560931567))) (node (node (lf 41758355) (lf 7258857675439120) (lf 41758355) (lf 41758355)) (node (lf 25817606296) (lf 14183613110300) (lf 25817606296) (lf 25817606296)) (node (lf 48671) (lf 14183104551994) (lf 48671) (lf 48671)) (lf 220469)) (node (node (lf 8034428933981316) (lf 8879675265810448) (lf 8034428933981316) (lf 8034428933981316)) (node (lf 25684700847) (lf 8879677144858654) (lf 25684700847) (lf 25684700847)) (node (lf 62248651) (lf 8313150821636104) (lf 62248651) (lf 62248651)) (lf 221561))))) (node (node (node (node (node (lf 69253) (lf 213919) (lf 69253) (lf 69253)) (node (lf 5299825134215644166) (lf 17344189495312) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 34275686047) (lf 17344193165342) (lf 34275686047) (lf 34275686047)) (node (lf 8812479994762410) (lf 8174062599686152) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 7048438653193348) (lf 52446748) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 62218925) (lf 6415945641256984) (lf 62218925) (lf 62218925)) (node (lf 61709003) (lf 7190141956287532) (lf 61709003) (lf 61709003)) (node (lf 17350255036596) (lf 8601224480872468) (lf 17350255036596) (lf 17350255036596))) (node (node (lf 6581132809) (lf 17343120734272) (lf 6581132809) (lf 6581132809)) (node (lf 5516420955041973266) (lf 14041341775900) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 6128983214411523092) (lf 6556824327711796) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 17626477227198)) (node (node (lf 6564361) (lf 6133644954980368) (lf 6564361) (lf 6564361)) (node (lf 11052161375425562) (lf 17344989535260) (lf 11052161375425562) (lf 11052161375425562)) (node (lf 131280) (lf 8950874281383994) (lf 131280) (lf 131280)) (lf 220471))) (node (node (node (lf 9705989) (lf 19344930832) (lf 9705989) (lf 9705989)) (node (lf 14103629321) (lf 12802238986264) (lf 14103629321) (lf 14103629321)) (node (lf 98993) (lf 8948672842192936) (lf 98993) (lf 98993)) (node (lf 122479) (lf 8384069859026956) (lf 122479) (lf 122479))) (node (node (lf 6047408653) (lf 13426109218846) (lf 6047408653) (lf 6047408653)) (node (lf 23802500751) (lf 8949357889481752) (lf 23802500751) (lf 23802500751)) (node (lf 27567950477) (lf 14595417745452) (lf 27567950477) (lf 27567950477)) (node (lf 17487962426550) (lf 8174891259944998) (lf 17487962426550) (lf 17487962426550))) (node (node (lf 28097979023) (lf 17345794844739) (lf 28097979023) (lf 28097979023)) (node (lf 21181182010388) (lf 12530312829980) (lf 21181182010388) (lf 21181182010388)) (node (lf 111315) (lf 8879680097648692) (lf 111315) (lf 111315)) (lf 34560932545)) (node (node (lf 12803069781130) (lf 13767018567696) (lf 12803069781130) (lf 12803069781130)) (node (lf 66421435) (lf 6767240414255134) (lf 66421435) (lf 66421435)) (node (lf 124579) (lf 8881056097806400) (lf 124579) (lf 124579)) (lf 212301))) (node (node (node (lf 10228231) (lf 14594739316752) (lf 10228231) (lf 10228231)) (node (lf 31317117577) (lf 7188490004479000) (lf 31317117577) (lf 31317117577)) (node (lf 30791801541) (lf 13769709223976) (lf 30791801541) (lf 30791801541)) (node (lf 29153873) (lf 8597100238495756) (lf 29153873) (lf 29153873))) (node (node (lf 14041895736452) (lf 13217536180270) (lf 14041895736452) (lf 14041895736452)) (node (lf 8386960926002318) (lf 14595412502552) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 32132931271) (lf 8878854658615342) (lf 32132931271) (lf 32132931271)) (node (lf 32302651) (lf 8598067143015472) (lf 32302651) (lf 32302651))) (node (node (lf 11416121877) (lf 7258445358575632) (lf 11416121877) (lf 11416121877)) (node (lf 64318117) (lf 17478939338780) (lf 64318117) (lf 64318117)) (node (lf 56994505) (lf 7471893155181622) (lf 56994505) (lf 56994505)) (lf 211229)) (node (node (lf 17055261) (lf 6556682056919056) (lf 17055261) (lf 17055261)) (node (lf 8740697647) (lf 6415946446563358) (lf 8740697647) (lf 8740697647)) (node (lf 64342725) (lf 8954175232211020) (lf 64342725) (lf 64342725)) (lf 218455))) (node (node (node (lf 9291426235945478) (lf 14040690628632) (lf 9291426235945478) (lf 9291426235945478)) (node (lf 8245948290253962) (lf 13767020664856) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 28104298121) (lf 6415536008748076) (lf 28104298121) (lf 28104298121)) (node (lf 64349875) (lf 8601361114520590) (lf 64349875) (lf 64349875))) (node (node (lf 23529856651) (lf 26892387898) (lf 23529856651) (lf 23529856651)) (node (lf 23802501801) (lf 12528165338140) (lf 23802501801) (lf 23802501801)) (node (lf 54894281) (lf 13769710796846) (lf 54894281) (lf 54894281)) (node (lf 34560404205) (lf 8600955240108094) (lf 34560404205) (lf 34560404205))) (node (node (lf 14592728181380) (lf 17336668010512) (lf 14592728181380) (lf 14592728181380)) (node (lf 50687669) (lf 26893910044) (lf 50687669) (lf 50687669)) (node (lf 104091) (lf 7473267544726582) (lf 104091) (lf 104091)) (lf 197931)) (node (node (lf 84517) (lf 6768200607888400) (lf 84517) (lf 84517)) (node (lf 17062194735) (lf 8949358694788126) (lf 17062194735) (lf 17062194735)) (node (lf 53861) (lf 14526160865322) (lf 53861) (lf 53861)) (lf 216433)))) (node (node (node (node (lf 99973) (lf 221565) (lf 99973) (lf 99973)) (node (lf 24606232199) (lf 8950868644239376) (lf 24606232199) (lf 24606232199)) (node (lf 34275679903) (lf 7473264323501086) (lf 34275679903) (lf 34275679903)) (node (lf 32823853) (lf 8174887233413128) (lf 32823853) (lf 32823853))) (node (node (lf 71179) (lf 27423184924) (lf 71179) (lf 71179)) (node (lf 31855037069) (lf 7190001832978456) (lf 31855037069) (lf 31855037069)) (node (lf 105037) (lf 7190416834196524) (lf 105037) (lf 105037)) (node (lf 17350251358388) (lf 8174203796737060) (lf 17350251358388) (lf 17350251358388))) (node (node (lf 6581131785) (lf 27432945228) (lf 6581131785) (lf 6581131785)) (node (lf 25146779283) (lf 17477328719900) (lf 25146779283) (lf 25146779283)) (node (lf 8599858840176788) (lf 8878992902876212) (lf 8599858840176788) (lf 8599858840176788)) (lf 131713)) (node (node (lf 40184457) (lf 6766963657297936) (lf 40184457) (lf 40184457)) (node (lf 11056284544029722) (lf 17488603052060) (lf 11056284544029722) (lf 11056284544029722)) (node (lf 120549) (lf 8954172816291898) (lf 120549) (lf 120549)) (lf 220475))) (node (node (node (lf 37032581) (lf 11566787350544) (lf 37032581) (lf 37032581)) (node (lf 14105727497) (lf 14176633763864) (lf 14105727497) (lf 14105727497)) (node (lf 35395) (lf 7471066642406440) (lf 35395) (lf 35395)) (node (lf 17074789935) (lf 6203738284902412) (lf 17074789935) (lf 17074789935))) (node (node (lf 4829408839209325572) (lf 14594742986782) (lf 4829408839209325572) (lf 4829408839209325572)) (node (lf 32124526247) (lf 7260782894543896) (lf 32124526247) (lf 32124526247)) (node (lf 16245767640260) (lf 7473128763594796) (lf 16245767640260) (lf 16245767640260)) (node (lf 25855734114392) (lf 8598065800838182) (lf 25855734114392) (lf 25855734114392))) (node (node (lf 28097979017) (lf 17488621141116) (lf 28097979017) (lf 28097979017)) (node (lf 64318131) (lf 14042147085340) (lf 64318131) (lf 64318131)) (node (lf 108231) (lf 14595419842612) (lf 108231) (lf 108231)) (lf 203659)) (node (node (lf 9998687764228108) (lf 8878300876265488) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 50686637) (lf 7470927861274654) (lf 50686637) (lf 50686637)) (node (lf 27576901) (lf 14595961956428) (lf 27576901) (lf 27576901)) (lf 213327))) (node (node (node (lf 39654023) (lf 17343518406672) (lf 39654023) (lf 39654023)) (node (lf 8174891678910600) (lf 8947708622027800) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 8036082504795268) (lf 8879678487035944) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 33872489) (lf 9020274779388940) (lf 33872489) (lf 33872489))) (node (node (lf 6316368399) (lf 17480965225518) (lf 6316368399) (lf 6316368399)) (node (lf 12869165) (lf 8880500973279256) (lf 12869165) (lf 12869165)) (node (lf 32132402831) (lf 13768368614446) (lf 32132402831) (lf 32132402831)) (node (lf 66975475) (lf 8599304093605936) (lf 66975475) (lf 66975475))) (node (node (lf 24333593235) (lf 10877012555792) (lf 24333593235) (lf 24333593235)) (node (lf 8470160935) (lf 14043220831260) (lf 8470160935) (lf 8470160935)) (node (lf 56988313) (lf 7190830493237302) (lf 56988313) (lf 56988313)) (lf 220445)) (node (node (lf 7614993) (lf 7260369503938576) (lf 7614993) (lf 7614993)) (node (lf 8740695583) (lf 7190002638284830) (lf 8740695583) (lf 8740695583)) (node (lf 29150759) (lf 14522663326732) (lf 29150759) (lf 29150759)) (lf 207763))) (node (node (node (lf 27017941639) (lf 17343520503832) (lf 27017941639) (lf 27017941639)) (node (lf 14642600491) (lf 8878301950007320) (lf 14642600491) (lf 14642600491)) (node (lf 31327621769) (lf 7189592200469548) (lf 31327621769) (lf 31327621769)) (node (lf 30729813) (lf 8314801699702804) (lf 30729813) (lf 30729813))) (node (node (lf 27824823943) (lf 17343529416762) (lf 27824823943) (lf 27824823943)) (node (lf 23802499729) (lf 14039999593500) (lf 23802499729) (lf 23802499729)) (node (lf 54891153) (lf 8879679292342318) (lf 54891153) (lf 54891153)) (node (lf 17626208790764) (lf 9023580830489668) (lf 17626208790764) (lf 17626208790764))) (node (node (lf 14429715) (lf 6132957760207888) (lf 14429715) (lf 14429715)) (node (lf 50687641) (lf 17343110479900) (lf 50687641) (lf 50687641)) (node (lf 32815701) (lf 13769713942586) (lf 32815701) (lf 32815701)) (lf 219437)) (node (node (lf 5263726380768838660) (lf 7471888054907920) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 25954186911) (lf 7471889933956126) (lf 25954186911) (lf 25954186911)) (node (lf 16042568028328) (lf 16383600024618) (lf 16042568028328) (lf 16042568028328)) (lf 205173)))) (node (node (node (node (lf 99975) (lf 215423) (lf 99975) (lf 99975)) (node (lf 8104385361822854) (lf 8951418400057360) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 17071665) (lf 8954169058195486) (lf 17071665) (lf 17071665)) (node (lf 31869737645) (lf 8389841758244872) (lf 31869737645) (lf 31869737645))) (node (node (lf 40704651) (lf 28505319452) (lf 40704651) (lf 40704651)) (node (lf 6589009423) (lf 8949220450527256) (lf 6589009423) (lf 6589009423)) (node (lf 14649952781) (lf 13769710272556) (lf 14649952781) (lf 14649952781)) (node (lf 61031) (lf 6697147352768548) (lf 61031) (lf 61031))) (node (node (lf 12853769) (lf 34143815294) (lf 12853769) (lf 12853769)) (node (lf 8527149196461202) (lf 12804923349020) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 61017) (lf 7260786652640308) (lf 61017) (lf 61017)) (lf 66175)) (node (node (lf 8141339) (lf 7470651104317456) (lf 8141339) (lf 8141339)) (node (lf 49112747) (lf 6415121812836382) (lf 49112747) (lf 49112747)) (node (lf 120551) (lf 17344202078272) (lf 120551) (lf 120551)) (lf 215361))) (node (node (node (lf 39131781) (lf 12803737941008) (lf 39131781) (lf 39131781)) (node (lf 31319216807) (lf 5921852599843864) (lf 31319216807) (lf 31319216807)) (node (lf 104131) (lf 8949222598010920) (lf 104131) (lf 104131)) (node (lf 34288279215) (lf 6696731814679564) (lf 34288279215) (lf 34288279215))) (node (node (lf 23257750149) (lf 13216730873896) (lf 23257750149) (lf 23257750149)) (node (lf 32123999887) (lf 13769705029656) (lf 32123999887) (lf 32123999887)) (node (lf 16245767637132) (lf 8881053413451820) (lf 16245767637132) (lf 16245767637132)) (node (lf 128635) (lf 8315629286219818) (lf 128635) (lf 128635))) (node (node (lf 14317311563912) (lf 6062176698642448) (lf 14317311563912) (lf 14317311563912)) (node (lf 32930883221) (lf 17478134029340) (lf 32930883221) (lf 32930883221)) (node (lf 102039) (lf 8880504731375668) (lf 102039) (lf 102039)) (lf 220075)) (node (node (lf 25677346447) (lf 6556269740055568) (lf 25677346447) (lf 25677346447)) (node (lf 25818654892) (lf 6415534129699870) (lf 25818654892) (lf 25818654892)) (node (lf 26511909) (lf 17345009481806) (lf 26511909) (lf 26511909)) (lf 212309))) (node (node (node (lf 52240007) (lf 13421544225816) (lf 52240007) (lf 52240007)) (node (lf 14376787499) (lf 7189177199251480) (lf 14376787499) (lf 14376787499)) (node (lf 27041351) (lf 17344195786792) (lf 27041351) (lf 27041351)) (node (lf 27566641) (lf 8601223407130636) (lf 27566641) (lf 27566641))) (node (node (lf 21378702987) (lf 13218609922102) (lf 21378702987) (lf 21378702987)) (node (lf 17064495) (lf 8951007156935704) (lf 17064495) (lf 17064495)) (node (lf 16383207115918) (lf 8878992097569838) (lf 16383207115918) (lf 16383207115918)) (node (lf 129661) (lf 9023165829271600) (lf 129661) (lf 129661))) (node (node (lf 28628560517) (lf 12388846811152) (lf 28628560517) (lf 28628560517)) (node (lf 10915271640894486) (lf 17479207775260) (lf 10915271640894486) (lf 10915271640894486)) (node (lf 63051) (lf 8950049110786102) (lf 63051) (lf 63051)) (lf 198949)) (node (node (lf 18979) (lf 6556819495873552) (lf 18979) (lf 18979)) (node (lf 17062723103) (lf 8949221255833630) (lf 17062723103) (lf 17062723103)) (node (lf 61198023) (lf 14522663851022) (lf 61198023) (lf 61198023)) (lf 204131))) (node (node (node (lf 27017941637) (lf 24172840476) (lf 27017941637) (lf 27017941637)) (node (lf 6588484109) (lf 6556270813797400) (lf 6588484109) (lf 6588484109)) (node (lf 8177644761352328) (lf 8948810818018348) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 30714421) (lf 8315214016566292) (lf 30714421) (lf 30714421))) (node (node (lf 7258857692533894) (lf 26893911616) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 25950509713) (lf 17475986537500) (lf 25950509713) (lf 25950509713)) (node (lf 108227) (lf 17344197359662) (lf 108227) (lf 108227)) (node (lf 6886012574026480702) (lf 9023997979191400) (lf 6886012574026480702) (lf 6886012574026480702))) (node (node (lf 41759383) (lf 6766276462525456) (lf 41759383) (lf 41759383)) (node (lf 47534745) (lf 28506630172) (lf 47534745) (lf 47534745)) (node (lf 32815645) (lf 8879680902955066) (lf 32815645) (lf 32815645)) (lf 212277)) (node (node (lf 6345029317903492) (lf 7190825392963600) (lf 6345029317903492) (lf 6345029317903492)) (node (lf 25954180767) (lf 7190827272011806) (lf 25954180767) (lf 25954180767)) (node (lf 28087851) (lf 16386429344872) (lf 28087851) (lf 28087851)) (lf 215971)))) (node (node (node (node (lf 99987) (lf 11221713563664) (lf 99987) (lf 99987)) (node (lf 5513169417) (lf 11840162641944) (lf 5513169417) (lf 5513169417)) (node (lf 50691761) (lf 6767241756432424) (lf 50691761) (lf 50691761)) (node (lf 16317982808236) (lf 5780426305054732) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 44906123) (lf 34142485532) (lf 44906123) (lf 44906123)) (node (lf 14910510607) (lf 7190139271932952) (lf 14910510607) (lf 14910510607)) (node (lf 5984586550283113484) (lf 8879679023906860) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 64874167) (lf 8389845516341284) (lf 64874167) (lf 64874167))) (node (node (lf 19499129481) (lf 14596229081166) (lf 19499129481) (lf 19499129481)) (node (lf 15717393957) (lf 14179318126620) (lf 15717393957) (lf 15717393957)) (node (lf 60999) (lf 13769712369716) (lf 60999) (lf 60999)) (lf 33880641)) (node (node (lf 41760395) (lf 6345026066995216) (lf 41760395) (lf 41760395)) (node (lf 33738815147) (lf 7470652983365662) (lf 33738815147) (lf 33738815147)) (node (lf 124651) (lf 8950875086690368) (lf 124651) (lf 124651)) (lf 198981))) (node (node (node (lf 51718789) (lf 26886348816) (lf 51718789) (lf 51718789)) (node (lf 46486181) (lf 6414433812757528) (lf 46486181) (lf 46486181)) (node (lf 11406619796866052) (lf 8949360036965416) (lf 11406619796866052) (lf 11406619796866052)) (node (lf 17486886575278) (lf 6908250365648908) (lf 17486886575278) (lf 17486886575278))) (node (node (lf 11839114384516) (lf 14594745608232) (lf 11839114384516) (lf 11839114384516)) (node (lf 6697148857535630) (lf 8879676339552280) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 6020685853485732878) (lf 6767792317556782) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 32831035) (lf 9023439901874218) (lf 32831035) (lf 32831035))) (node (node (lf 47000211) (lf 6554757911556112) (lf 47000211) (lf 47000211)) (node (lf 47532693) (lf 26890758172) (lf 47532693) (lf 47532693)) (node (lf 45653) (lf 8954172010985524) (lf 45653) (lf 45653)) (lf 216337)) (node (node (lf 25543126158) (lf 7471063421180944) (lf 25543126158) (lf 25543126158)) (node (lf 33871718572) (lf 7189590321421342) (lf 33871718572) (lf 33871718572)) (node (lf 61196965) (lf 17488622451836) (lf 61196965) (lf 61196965)) (lf 221525))) (node (node (node (lf 70153) (lf 13425302336536) (lf 70153) (lf 70153)) (node (lf 6556273527833738) (lf 6345027140737048) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 52792967) (lf 7473265665678376) (lf 52792967) (lf 52792967)) (node (lf 12956659812966448) (lf 8174888038719502) (lf 12956659812966448) (lf 12956659812966448))) (node (node (lf 23526186631) (lf 17479217511478) (lf 23526186631) (lf 23526186631)) (node (lf 12868113) (lf 11566088993820) (lf 12868113) (lf 12868113)) (node (lf 10892384785) (lf 7190417102631982) (lf 10892384785) (lf 10892384785)) (node (lf 13378874296031324) (lf 9023578146135088) (lf 13378874296031324) (lf 13378874296031324))) (node (node (lf 14588969297028) (lf 26881308688) (lf 14588969297028) (lf 14588969297028)) (node (lf 50163367) (lf 14181197181980) (lf 50163367) (lf 50163367)) (node (lf 108235) (lf 17481638411318) (lf 108235) (lf 108235)) (lf 208165)) (node (node (lf 84643) (lf 7260506942893072) (lf 84643) (lf 84643)) (node (lf 8471207455) (lf 7190140077239326) (lf 8471207455) (lf 8471207455)) (node (lf 64868007) (lf 14522670142502) (lf 64868007) (lf 64868007)) (lf 205711))) (node (node (node (lf 27022140041) (lf 25007256604) (lf 27022140041) (lf 27022140041)) (node (lf 10562739784406028) (lf 7259958260816920) (lf 10562739784406028) (lf 10562739784406028)) (node (lf 20748875) (lf 8878854390179884) (lf 20748875) (lf 20748875)) (node (lf 34021427925) (lf 8598063384919060) (lf 34021427925) (lf 34021427925))) (node (node (lf 74257) (lf 14182024780864) (lf 74257) (lf 74257)) (node (lf 13217941770384) (lf 12529507520540) (lf 13217941770384) (lf 13217941770384)) (node (lf 15726848581) (lf 7473266470984750) (lf 15726848581) (lf 15726848581)) (lf 34560931519)) (node (node (lf 41758343) (lf 7469963909544976) (lf 41758343) (lf 41758343)) (node (lf 24474898584) (lf 14595931543580) (lf 24474898584) (lf 24474898584)) (node (lf 67482321) (lf 14595421415482) (lf 67482321) (lf 67482321)) (lf 210231)) (node (node (lf 8034429470852228) (lf 8950044010512400) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 25684700831) (lf 8950045889560606) (lf 25684700831) (lf 25684700831)) (node (lf 65920747) (lf 8595175556261896) (lf 65920747) (lf 65920747)) (lf 199555))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7f9d92e2f9838a4d24e672a68e667ef5fe33309fdf3fa8fee3f24e670e28b064d289de64b400b0028f9e3995f533409f517f6c3260bd86f5063ca9e03e826e09a812a063807601b88e67f5ca6e0c95fbf7ef974e7f583a64b65fd72f997513fccd663148fcf3f38ff13decfa23de5fd32a68b097f3c0ae07c4f5b4098f597efdfbe7f383a60e8926e2f994cd7f3dfbe0d0930a2a682ee7af8b067d68b0a0dc878620189b638785c27f483a67f35fd37b982ee092832619d86f57f3d33a2f493627eecaf634a9fb97efdfbe4c25fcb1f39fa97efdfbe7f1d4ca0e7934a7f0cbe664b5fbf2a69ee67af9f5a2c18b0a6418786201994226d8e1e34c98d62bd85a62f49fbb3158cbe37c9fb77c18fc17ecca3228b86b17ebc9e629f829a33b8ae22835f2327a9f212f0c9ea2f04fcf32f8a133f48fcd221c8862845d4b2039ebd706dc1a752843e74b5fab10186b13b8cfd23b85fa707999357e8cd5e7e0df824025f9f7bc8f297e6ca862bb89e60a38ce22839f9760f8d5d7d8c9e60a39f617e4c3027e3c3420e05f8b2428ad57e1ccfa2d44f6f2b78f6d7e0d00e3f94f6f35c8d2a2798a7e3388f6d7dfcd7e7decce636e5f773518e4f39397217d9c9e67d8cce22834a1b27a8d022865eb72009eb53dbca0e3db8f7a4038fa23f9902a4068d563798c8636c583f7928fe557cc0e60358041528ccee357530b57c930a528839e7d8530b4c29f661b7983d7dcc3367dac6aa7d5c716787cf02612d00e3c5584735c9efd3bfd0263bf58377c18fe13e0d0263e08a4934ecd3a3508b513cdcf3a3cd583340c8f633f48f615c8cd96383530b57c983660c930a5c858433398d5d60ecd32787530b0e3838660f94a22a6983a0e3983e0e194a22a69f6e612838a4c28e2e35c9efe408902640198423a89f4e611584327798417d3caee613cce236e583360c8a96610583357c98367da983260ed84e3948b0960ccd322bd9f6e6128d722bb8e227d3930a0e794a20bb9f4660e87ba37a902240a902640390063c58dba78c8cda3389f5660c5f6f3958b0978cc60a78c5f6b57c983e7d9c3a67d8df4e4c25f5f2039e257d6ce4a2c25f576119f5327a82b22865f4f2f998417d2cb7e0fc5f471f79e257d0c9da2c15f3f1aa8f073fb8f057cecc1a77d5ecb7b290217cdcf2620d5f331fd9f2f3838ad20dd4bdf2dc8bdd7cacda22038e197c9c9ea2865f232208a117c7c9ea284411b09f8625045c116003811931acc4e32f4c633188c6a2d45f1b35f8db97c5c7e67c4c3020dd5f0f0cf81ae0dc4f0f3ce8f0d7c2ded63db5f0740990217c0caf634d87a237a5eff2bd8d361f48de97becd361e89edd7bdc8b623c5ef340390097bbd0127ba8a0d3dccf7236e8fee4045eeb3fb8f717b9c7fe7b8c3027895edf2bd8d7238a9ec637a9edb4029ed740390297b4cba63825ecf2ad8db93aacfa23aa4e934038e917b2d0263c95ec738a9ec335c8db97afc2ee7895ebb0cf83750f6c05a0f64bc32208a15245c91678e4bbf2f08bbe29d5eb736886c73518e0d02dc3c21bd86c629d8bc202d5eb301b818d7abc6863434e873e88e857aac06e04c817d7a9c4b61e05ea32ec9e75311cdda2e08c45064c13e2b5418b06280120645e970f29e957a7cb8e343446f1568bb211b8fb57a6c38a5145e9709f866e77a40b702d842d7a4c1320635e8f20a86f53b3cece3ab465f0f2865e333862d3d0cf9e3d05e8b3b08ead253c94e2b55e870c286f9211c84617f5e8322f804179fc85e280887d79eca8e29d5e772dc8bd90d2c34a0d180413b9c82a1be495b01c83be3b948a7219895a2294ee719c83fd3a2cffe3b94e7339c8e8979cc8662294fdf02d8a753efcfbe3f75e6f0ef807214583ed3edc0aa10b4fab2e483be1a083f13bacb163b190023ea4ec33ff8ec13b2c3be0208b960fe4e5f3978ec93b5ced639acb1639a8fb5267c86a02b899e2ed88c12fdcbf62fe8ad53b4cec64008ed1398ce623ba5e6b21980822e5889d798c8660208b962284ecf3ff8ecd39ecf9e39e5deb33386316d6c3be0208b960fd44cb30281421324ea32a28b05312c522310cc422c78c4907ed0263a841f707d802207e54036d6940226e94056d6c9c62709b59322ddea7989de63229ded77ade6277a5e670238b9a1035e637988c9e3219df9798ddf23259df5797cfea3fb8f2d796cbd25cd4be72a589de2c14be32f98b1a2f85e5727a8a8a29d5c0f112843a7035e53272890a269456b15a8c0631e5e4f78b838223dc33e01048eb23d8a5223a4bff3008bfe2b55e4b4038f6d791cf723fb8e9524dc8fe24d4f6724589b139bce6e3d95e4312d85ce1625e3f22d89ad78ec8b627389a578dcda23844c832758b0131fcc822cb8c7d78cc3321c547371cd813e1325e2f0be833a0e05e2b2dd8bd5789c3420dd5e231e29e1f18286a9786ca6a295810223b5e17182864d784ca863575e0f0c980f61bd5e0b0dd833a0ae413304b81322b55e072d18b1e01e83fd780c27e18b5dff0eb83d9) (ReplayFast.packedGroup 6 0x73c1ce076804183ec6e26414cd703d85de09846231888cd5815cd3681560f72e59e71645df063d68d723148de628f898130fcbf230f574f7f18c5234d9ed637c99161e187d27af974d83cc8723369f1d80ace4a80a60ef20683757f1dfc658c60eb3d8903237c60e77e58a0d838e09240c60df25d983237960db2ab8db1835cade0a58cf228360d3351881a38660cf0268109832ce3a35ca0af34aa0ad831c80e82e60c3042a0bf00982b982ecda23834ea73d88ea582dcc5637b60b32918d5d82bcc5237960ab01a805e25b60a7243895d185cd3e1858cd5828caae379418704c8185827ca8a2c0609b40a9ef279960972a198d5824cf6225f608f35c8d2a379608b7bf98367844f8727988f223a88aa21c8f867928a05821c0320ae4e6f39b9019820cfc632e499b2ff899a246491701a889906dc1b6245607f7e4992d33fdf222208cfd81ecf92359607760c89753ddcf523dd60733bf983981bc98260c8ded81acaba40d60672a29f59818c97632c8fd739b8fd5817c2fa010605b34aa05735c8de9814cace26c604f0dc8342208604b3068cb9051c1460104d1f2e3889d344cd1e2c88d117f2c2fa0a05fbb06589793e5cd96384400b0028f95286ca8a2865ec73628de97a6ce4a7ad5e672bb9f19703c0822e583fd409cd96382500f23f8975400cf5a25d4fff2ab8dbd3fbc07e2274feb31587ce37c4fd3018806a28543070c18fb30298a753ebce2e7ee4fa734d9fc93dbce2e3db4fa30e49e990f6cb6e0f64f9f2bb9ec53cec446703487b1139e65183c3ba183440f0ec840d12cc3b612c485f217887921fc85e21f43e30eb83e125ecaf225e4a0f2798a0d281c9e62814deb2bd8de90dacafa0da4def2bd8ded379caf63794df72bd8df5260caf226049772bc897525fcaf225f43df0eb83dd0f5c3ae0f54f1f3ce8f1d3becf3a3be4abb3e88ab93e3cfa23e34e833e88e813acd0023ac4f533f48f5139fcfd239f4a4b3fb8a493e4cfee3fa4ef33fb8ef13e2d00e3e24f4f4038f4d3bbd00e3bb4f474098f913c4d0263c44f233c88f4539dcf9e39d4f9b3ff8f992c5cfae2c54f9b3e98b153e5cfb22c54abb3e68ab93e4cf922ae4f8b3e58ab9292cf8a2924f8f3e38a493e1cf8629244132e683b21045f232a39f21805c2ee0dd4df32bd8df1784cd327845feb2a79fe9046c3ca0464fb70f08fb577ac3ca77a456b2ee85690ffc3be0ff43fb0ef83f9225c86622548a321988a1335c9f233547370f187350a0c9f60a043f30ef83f10fdc3be0fd43ef0ef83ed10cc3c210c44bf0f184bd10bc3c210b442b0f08429109c3c21094a2327a8a21285c9ea2854a1f27a8a1d246c86e246489b2198899227c86622748c321a88c1133c3c613344c30f184c1131c3c613146330f2863118bc3ca18b46270f2862518ac3ca18a5e030f29e017e4ca9680547ff1ff9f917ddc7ea7dd446f0f0846d132c3c61324c832a58c81811c2ea0c960432a58b0980fc8ba29d603b23f893180dc90a2596033070a02f0d088060de5ed360d8d5d33fcdce25b488727a8cfe2214d433509ed180acd96720602722d8a7564fccf264f60233149936807c9ce2c15fff1718cbd7f0d01a3d5cfa23d5593f2798aee64f5eef3de901964fcdba0a69eed532dfc2532930a158993e38e8bd264ba01e64e85624c28ea22f989d64d286021719ffd807ca863389f6260f8d69806d83e35841af06b81ba0105f632a18aee7d85fc31589fc21de60172758b057ffd34a64f9932310818a30681527215fc37ff9d4a7f0600b34c8d5d7ffc56264f99423888d2a80294ca7e6993a2a29ffd804df8236e600b7ff8a9e64b5fff1588e5a2c25daf272895d635cd2a3888d722bb8ce67e88db9531cfe6355500b34a8e2235c8a7e3388d5e3f98e67403900a7d34563635930a39994c61708a563658e4a2a58e462f48e0e3828be21589dad7fcde5e20d5f4b0ef9f49531df5a399d8d6399930a7fc94c60e894e238ca0017fcca9a6359ff24c283a68029ffe2f993617ffcd8a1e58b0a3879ffd803deca20d600b6359ff24c28b0a387a0026556007204837d800cd8a1e59fff7fd902340890263c99ffb17088357fdcaf634a8de97fcd8d639983a62c1934627799193a7cf3a3a75fef0e983a249b54c70e894c57fac2ee03e83257f9cd663f890262bd902237a5ed73628af61ee8d3637a4f177b58f157e9cd8a1ee9e31035c26a0dc80d6039833a23d58d739999164c298d65328a862f49fa66508d963929fea5d39c821c05fa72bd8d8a34a8e2e3598fe2409902237a87ba1f199065d383027e958d76359fc37f9974d635d8d66509fbf3929fd17d4cd323595cbf2a49f51720c81a1b158d70bb8e66645930a34a9fd23878bd22a68b0626d9fc24d286021719fa640890263f08cbe3158c52635993627381e62728be272f818a0809c817e9cd8a2bd8dea37987861f08c520df9fa66355e3f0799e3d282c9e62824e677ef838e399456315885f5399dfbe3999feb0e194c9)) (q (ReplayFast.packedGroup 6 0x34c82925188cee29f8d6251a8e2e3578fe23f981fa3bf9f067bca16e513858e50d9f462969f6e5198ade7b0458f1b686f251287d27bf86b237c8ab61008c4e315836a510819617687da1634d6339482d781094550b3c2ce1b6829235882d6822e0425bb42d71b682920b38d620b58d3281096990b5c6da0b382923588cee0a5a206822a1fa2c38b0a8108a560b58ada57696e627683924af42d70a58cee2a18a0e8398f6a38e8efe5bc95da5a6874e39382d65ad878660e62072c3a04234a8a8638ba0e63578aa62b68fe27c18de631496e627296e9822e0425bd4d63387884a3948e563588cee0a5a08a871cd3234a96ad822ca868398ef62b69702759df925bc4d632a196a685f971a5c582da3398d72357a08a3f895e63bf9f0685ba0ca37996c25c28c560d0a1e259942cf2149d6687e8d620a4828a85d86da871839e2c38b0a2969f4688193c250b93de1ee82cd881e1fa274a20a31fa206744a20f6e48c5a681620b1fb81c20df620731f9d12880cc5631499fd87ecb0a7ccca562969f313e3cf8e35961c77598d6238b8b0a2958a5a7cca1b38109b79858d82a8259825759cd620a4828a2a1a1761b983866028a967db8d1260998d63398e3a60a8e527454d630a4828a2a186da33b9fae7928fe62149d660e1a1623589e120e78c9e32aa1b281092f186ce1761b985f273c9cf63768d11858c38681097b9759c2920a2a1761b986da8588cee3488d3234a9d667458d127dba0422969f326af61630a48a860a28ae233b86da8399d677eb8f7e3be8cee8108b0a2958a5a7cc9f4686c8e2e7859b05751ca9627788f152fce2e38e94313e6caf62bc9425354c7ee0df42938718a7e214a1761bc86e61b68d5234482922b88f9a54a950e3388e3a34c8d5e3f99ef23709e6630795121d294bd3e6c6e61b68f9970dc9de03f8a9623c4f9b0a38f9a687a16243cce3a7454f9b34c90ee0e78f9943bce3a7e64f9b69893a62d7ca962778b110a4ca7e10d968a59c90ee43c94462b78ce238e8d327458d5e0c382923f99c367929ef21248472121849a2819dc27599d4677b8b5e3298b9a0f78db23ab8d7a35d8f99354c8521b9a04259f8852810a1c61bc86e61b6874e684951a7db8a5a295a0422c386e687e839e0a38ae229f89e6881a20a699a2022838d522bd9a2a4e583327b58d8a27689d240a9a5669688fe3e262033da9f06880620b29f9f5238b9a65881cfe27c19a66880da2a87fce2e7b5601b29fa01a28361fb7cc83865e661f71f88da23838a562c261f320e8e4d87bc9da2c361eb35fa1e73068dbd871c6e61bc95265a1a1c60e793a1878c1e60de61df526a1db0b887b660e61d72ae90193afca0e193cebe19361d33098dbd873cd3234a9ad9872ca5a2c261c72f99a5d856cce68564b332cc8d15870c07a86fcb920ff47d786f87d61f097b186fd76e1f1999586ee1b61ee87d25dc61b71f287b21f397e586cce2e6af61af03f88e986ac07e79c5d0338b9d01869d8363594baf2b68a0d2eacbae2ea8a75161cc7216161a32b6983e2834f772b6893e3dd8a0d867c3b613583d9147cb8a14783fd866cd2a34c93c9865c2da60e619329fa18f33b8ada839618b7bb9ec1861ccee4e961833399ed335c9ed237a617f34a8d326b5617b34a8d3255361771bc86e600561732148b093bdca7e3388ade8394ebf3de8ef539ace6a3af616f1ee983985accee33995b1859d8367b561633389a1d857df067b5615b7e89f7d855c2da7cfcd327b587ba1829f3e40b615338895b5787c2da18287ba34d9fa678786a9853d3a62f99a61740ded27b542cf214883a74042c335c87c67999eda37a40170b380160b0612b3388d5d83ee12a5d5607f3158df181dc5b23158cbd808c0e20105fc735c993d766cd8a1f08de9650c86e2b5593721c896164cca720e0592f1f0a0b5641cd2a357574f2fc8b5158cc7f238354cb15d8c793c8cf223af534b7668a0273e493724d8e1e7f49fc53fdcb862274d6334c8d61074c33e074837124dd92e7f18a9a5328ff67d6994258c856281f99323a889b6273a02264d88fe1b889366418a2a81d974d24de07e64c9fc653296322f9934a0548ea227399362a68ff67d699421588aea26d86e2641974e40a902e3d38f9224da0f283e4ff77f194ca3fd82b21e059173148d727c1991637ba14b06587860df593b086835d3fdd92e7f18a9a5328ff67d6994281f963215899322ba8a1621c8ea226d8be6273934a64d815224d86e23d299067c1974d63cc8c229d54cb64e8ff658c9fc62a69f5a6508d2a29f94ca63c8cee7e59fad851d00636c61433d5903584fca0660f8d5584ecd7e3d154cb7f196321bb94c93fddfc658c94ca1bb87813e3cf8e3fd613721c896984ccb32343612f2e3889584ac152849cc1a72c61231c58f1f3c7901d847c12a05f611b3688e1983ee0fa7f1611722d89a1844c0da0bc832583ecd5e34ca0f9843cbd235a610b2ab893d836cc1a8368931841c8fe3d161032e388a183fc382) (ReplayFast.packedGroup 6 0x31ddeee36d444f2c98b420448c3a30d886621b844e74c81762768961113cc762c98b360448b4230d9f922f58866007802e7f4a2ca2a68a161ba8c8a21682921b783fa10c844e418838a43a4c8b007802e0a4810d31dc1122d08b2630d88662d28c8a3948c762a29f1e7d08d0e3cec2b274c4c770a19f922be8c7648a4dcb44f838a4294c8b007803e7f4a28e0af4c774898f6e48c43170c58a75178c1028c143f70728c76268411321b89ee00d803e0d88e567db8a562c39fd274c89d20fd81121d3834e2b58b362d08c722a58b262f58a8a2d286ce3458dca32285e242e8cee4364e0b1b38d150fdcb36365963238241133959fd27db8a962cd9d322c389d23ce8a8a2d08c7204482920fd45ef43285e30e191190fdd0b20e190e9044cb262cd8bd6007802e10d81122f4802e2cd843610c801e2c99c1617b85e20fd9c2e3168c524675c2f70b9d6210f9d3d705c02e2cd843610c9d1e3149c1574cdd3242a83924145d330e1838a4105d1f44f83864385c1770b9d621119da53ced1260e190d5113c44e74c8f3a74784527056307219886a2a788ed1cec73a2b561673a7835d812c9ee21a9f033519f01753cd9a2b55d331139c1e74c843e7535f030bd8a75370c9c6812471338a9f011c3c7122ad870d301c5be3014db736d8aa63704c073078cb9131c13630184c5303ca868599f51229c0762e188a521ecc0e2d443b30ec88798c0c41a02e62e7331860d11ec47a8b962ff24b99458bed6a65b087ba5c662f70e191618bccbb210c62ef0e293fd8bac6561b262e72ec80a210c62e32ee84298b7c0aa10962db028842d8b5c0a210945477a285458b4c7ae1e887965ec62cf0d6815d2e7c08e2e754cb2ee842d151c0921518b9f2e7840d3b3d2824bb83864ae4a472ee8fb51a9cece12c46a31a98a461a8456f2fc8bba26594c9131c56e13142cf1fb82cd8b2ca9a7d062c73178ded89dcd2a38b8de558ccb4289d963231c605b388a059236c8da2de806a228592f362992d8b0ca9203982ae0c9623b34aa239704c4067535c072f49609113c44e115844a1179c05113c44e1168442704444f1139c098afd34658b81526474d3b00a802e34e62bb2f495fd8adc9ca2c062b38ac815a05393d58a9ccee8a962b34ad81565ae62af0a486fd8aae2561bf4e4f3938a567db62a77eb829a876cf7e3be8651746c4ca30187362b544c330184c1113c44e746448312083ed3c0c33687687b63c062a38889eba010629f04c88f605f601b33ba0198a6cb8a0fc629701b82c93c0cf02612870d8a4caea056835d8a3ca8a2c2628b378a1798a1cce65595ec734a9ec58a0c07604a818189fc3c20ef849d88acbc688a627b01e808228562772cd8b4231e62732ca801a2d382ba3439f2589be26e3078c1a63e626f69b8c2263f626b31b9e3583ccae683c5a172ab8975684da167e49a11899c37e2b38a6e26c62632f99a6583ccd723068a8a2c28e1e3a889b623fa0ca40a8f4e7bc893283c8db1897c8fe314893e8508de5892ca8a8918cce780a249896cb8234362570a4a2532a2a171893ca8a890df1e8909f25892cd0e2e38a15891df267c7827e890c07e0ae623f3888d7288ecd5e60d8de588dcace0e04bc32a38bc123dc06e01d8a1506be22206b81bf888837e0de82fe23d41b306c81be010451f01c851d88cc12a07c622f0d0837988aca5a29b88ed889cb3e34562230ce82fa0dd621b3c8885d7f2c33a7f262130cd8d7e7d54f0b1ed82e287683363c28eaa0da62071f7837987fcd5e7e08dc1193c64e28361fb33b9fae0a6864f182864d85ddfa63c59ed5817c8fe25f5dd738e9dd5163c2fe81742cf07083790a4c6f21b682920b3858e881a1fe886a176877df6e295a1f185dc58e0a486da1b986f20b3a20687f8cee2b8829a884a1763449d168778e3a55261df0a486da1b986f20b3858e881a1fe33b8ae20a6a212344a21a87e9fae3da8efe888a1de559622316382921b686f20b3a20687f8cee85d8ae20a6a21243c621b0a68ae229f8cee85ea0e6884a21987fd546558a22285a9f6e295a1f256d9fa6612902a87f6223551a22256c8e56810958d888c33235f9f56525a22240a8d6256da1527b562236129ef27e99e6656d8e1e87e5f5718287b67d5a1d9881c2ce1bca20688894967d18a5a85c6223881858e0b382921bc86da29f8cee2b8829a884a22287e8da21f8947e3838d32295a0e67db8e3a52662231b686f20b3829233b858e2b8829a8848a7e85ea0e6886e042886621329f8e1e394a17a8396207214858e0b386f2884958e2a58b12277a205884c6f20a482ce884858e85d86e60a6a2222a59f6e2c48d122779d160e28e3a4a5622316382920a68ae229f86f20b3a2121b6a1f685ea21a839621f2748b0d886ce2e5655cbb0a69cba0d99cfd885ca7e56362131d3a169881c38a4a45d030e29289163c2920b386f25188cee29f86da512858e0b482e250d9f4651385da51a8d63394a1f9176cd32740458f1bc82ce1b6944a))) (q (q (ReplayFast.packedGroup 6 0x26e8c9a25d63ff2718156308893d8feca363e263f73f98f4e24c63f323fa1458fbc19678e63eb21ca3e73369d3d8f8c9d23a84f730a58f718f7ce5a8a34bd72dc8bd58f6c8fe3fc61d32b9a1d181ecd8a81a9e79818c9ba06aa3553f2cbd23f24ea726e81aa0da8ea68d54fcb32ca0623f28a3e81e63d728b9fde32c63d323f8f5a3d1a3cf28d900d2d3cb2a2d38d0d84ccb1a84c61238489f198f2cb262d28d0d8f1dcf67438ca674263c32cd8b4a353a33d161c3c216163bf3389a79839ca7e83963bb1e19ec583dcafa0cd8d7e2494083020a0f58edcbd286863b334aa315869c8fe3fc9029868cd2a36287c67f94723868a10d10ac67e01e83f90eec8de2f843b70ed83ba1c843ff01e83fd109cd2a7fd8bd286940b3109842a02c8bbd8ebca8a8eadf263479fa1227c8d63f4889d8e9cc22732c5be0559c85132c4ca2b549477738366732493b24e8aa225161f7394a1f577ccbd262a586777c9015196cbd2619427f09f865a18b5f6729f9f658e8c98a2b54b8b2e283f98e7c9d2246639b2c78b3e343625b06889792c8cb228964dcb35c8dc91b1ce521fa86c58d1cb1e2cf8d09860c5b6768460f2c8860d851cd7e84ea145372cdca8164b232c88b3e30d613b2bea1390ffcb8a0ff4ba38d18d5d26bcb920fe49ab34aa181183cb8234240cf1aa86b21838ba203341cb07289a9078c4b616041d707589ae07880418e5c7e278d61d335fa1d18e4c7c67b1638f1f8a0b98e2cc26055893d86acb8686a49277bc9e4a2b98a7e3388a063fc892636c62272c7a2258e1c7f2393638312987198dfcfd20c9637b339a3778d2a3737e08a2d8dbc5ae1e38c5a20d8cbe8daca123cc63672f493218b4c79e1e49a958ace2d28ac97e58d8c8367e78db58d7cc5a8d58fd632e635b2718c5a8d58fd63706357316a05d7bdca962739ef57f8dfe2359635317085ba4c2634f8428dbd37acfc23f19f063d38dea842caa684260232a589ce22d88e223c806a808634b3398c1a36d572339297218d1df8236c634334c8d2a6ab4b3b2ce8ce63389a492ceda4e33b9b4d161cb3a0f18b46161633f21a89ee29d63033088cb989fcb2a2ce8bd689f4167059816e01060472a482a2811629b157855638661db18682812ebe1da2eb42eb7238a0271042830ba828102ec2f202e48bf22fa3017f5e29a0fc8b923775c3f7129c3e13c9c41294ca527f562b31e4a2b18cec8f22398b7a79c6337026805e04363332a7832604086f5528ca7e528512b79e8d8a18290fb40a984a1c54ff32798ada3e24e6344a912e0104d6b43e90f60104d5b31480d232f8a2a4008fc12c5e05e3f58cbd034cd2a3fc40cf3988b15000c0ce00080d128bcd5a28b8d698cbcd2a8cacc5237c9832817622b33b8a7e1708bd23f3a10d84ec33684e4f6729f8ce22818d6a21ca229075c1d63d94e0f2c28a56383631b1e5a319872e1ca0df4e0f365881e3835edf34a87ae7b763273388a7e34a87ae7b4632334a8d8a314a0dd8c7c5ba20d631b34a8ada3389edd807ca9680763172a182968636313526839a4a5630f0df8a5a2c1630b1e5878a5ab60070c0a0058c1deee28162bf0728c6e26b4c1723f8c5237c902e40c8f923c18f62284897632f8cba2908a2a22b88b22f48bce30586aa1ac8d5e3318eeb3ba840d269c9d22c18a5229689a62b383718acc78a1e597cd897e2b28af623f34aa23d3c0c60a3c061eb2b9a1e97d5c3367d561bb2a1a10d3facd363fa47d71f58de286e62172a19f513e8c39a3e85e7b38c9e791c4cd721c44483019848183bca8688560d70c0a0ed0f6ca8283543af0eb83d93dbcaf63db61c30bb9f457e8ca8a2855f972a69f6d1a5c69687048872a3888579ecd8a1e59ff5685cc526858ded77cca123305de727a9e7976bcce27e58a05266cad604e899974ccd2a7e89ec1734c0a623288c1467c34275350b30d08371423ce568a34f7333c8f71418deee2834f733dc8a0d3cecce277d4dcb40a9ef236c45ef26ea25d113c1122198b4a2c985ee1138d0a3438a8a3ce8a15113c5ee0448b4200d8b3600b836211381ee4188e3a423919e0e291260689cd239490b2372519f04490624239d32414908a4678dca733ce527f4519f2bb8e3a832917340a9ef27b050b331c8c52733444f1139d1e17b919e044906245c90b1747c86621b9dad45cc5ee4239171467c86621a8b362c98a9627388e22398bda0409d31423c86674f8ce2423838a44b51732c98b362f58c1a2199d3e1139de62f4829245c45ef11381124678e520fd9c1658c9c2e487886674785ee4899d3f2a29f1d17bcb262198b4a3428d0e2a28a160ac85ed747cb4a2c989fa3429d1d0fdc86e2d0886a2cd89d20fd89a5747cc1a2cd8b4231c92324888ce23149df170bd63248a5c17219886e276895d58cc86621a8b362c98a9627788e223980fe2f6519f2d28b268a3a1ee2d78d0a48a921e30692263388e3a77d50b3448838a4215063427838a44d4c8b2198b4a2c98a922859f1e0ac8d0d) (ReplayFast.packedGroup 6 0x5b942d38d3a45a0e385360b49d8f0a182b22f98a535a68d323bd96ed0b4c38e916a34e29485361bb82d28368be67019d8e1cb60db2a68ea27c989de3369c061cb5ecf2b9a0d9294c7921e796910b4e2ca2a6838e164882e0b48d1e27780fa063826e294816e8ce4d1f17096090b4e2ca2a68ea27e89f262778b8e3368d1e701a406227a2c228b82620b48fe23f9819607e9ef20da8aaa7b3646b29f8ade338a00a919df827c6646329f8ce280263138c48ea1916c5361b5a34f0e5838e0e6a34e498644f7e494558d3cbe651563132779455876c346876612b16b85ca4e060272768ea17d9cce27c65edf1e99995773ca7e84a5dcb3078db576ae00a763cce25bb41eb02a81e9222c8f606040872228fd223da27a0215d5f3a68e9e3d4901e8d34c6331888b523ac5ca16b927114dc82a14d9d7a23a49ab2b79f6523ac8ea0e3839651148eb14d882a75e88ea75783620e5a31123add5e14d882a23a89aa75ece5a7f449ab20aa3de7e4a0ee26a839a0e5929923add5e23a839a0e392c1757c8ea07f9d7a0e383967575d7b20a85368f78ce6763a2ca0e383965189d7a51a5d8f20a85368f788ea339838e5c196fe75ecade7b749ab1eb89a914dc5360e3839a4ab85360e5838e75ea2ca5115d7b23a838e5a0853714d83960e3839a23a9d5f5c092ce8b294656fcc17625b49477e08db514dc53623a89456fad3ba88493d5251c38e0e689467e4a2ca0e394070e692bd251d2c22f996e514dc5363b9472f7fc8a2d14dc9461cb8d1214d9f92339839a6fa8a9a8b28b0626d89ca6fc87a616ba4628d88f263ca8f2e3d69ef23e4a44e28b8c8650181aa25f5bf30e693760bd8d46339839a20586e22f8a36628b9dce6fc8fe23f987920d98a763d69ef24f688aa91389796fac9461cb85367e48ce60e59bea9188f2a7bc95565639cc32b79f196fac9461cb8d1214d9f9233983960e6882a1c194f620592862769f9220a85de6fa9dca763877232b8176773849a09b5beb0e5879255549471cb8d1214d9f92339882a0d8880275e8a9a8b282f62c189b6272894614a87a607d9bea73086e202d85fe757852e76349472008d463688e1a313839a251937e88a86e24c349470e686e22f8a366773882e2515d7b0e59f92583c38e515472f14d9f920e3839a3a889da4af4537339a45a57d8d1235183960e388ea36888023869daa14a87a66fa85362a5945a0bd86e229da0262ed8c7a2c78bda7738bd258345376fa852a20a95862a682f61b880b629d86ca757899e1cb9cc214d9d7976acd120e3839a23a9daa2f992c176ac38e0e599e62008d463688e1a5169daa1b885c25835dab1b88be225198a72f498a5251c9461599da9916c38e0e688ea91696e5918c7a6917c5ae20d645b3a889de4b064572728b05914c9de3a8488f2239d3d913caae2a89f793f5ccbe3f589818e7d28627095898dec9da8e74fcf90b85c22f48fcd8c9d2c627392bd7a7ca167a79f2523ac8ea0e6838e4ab8be659f603f3d39ef2400a3ea36d50032b98dbe2ab893125dca1240548eb80f88ea0e6838e0e58ce62b98ea226d89768c989de27392b24b18d321e78c1a8d2a37a23fa1fe8d8900628a8c9a4006327339a326306a37a326969a1e7a3618c9c9b6339a34a40190125a692be3d68f92274a00a5ba8a2a40349773a8897627792628de8bd21b892a182cca3282c603f23a839a0e392ce7a3cea227796f123ac8ea57dc82a1dd49778de9c061b8945523ac8ea25d838e5bb497723a89760e38396515497723a838e5bc967e338838e2b68a7e25d969a3d9cd32306a1fd25de37a1b89c0523ac97623a838e0e5946123ac9763d98ce20e6838e0e5926251189de8d2a37a4068bc62f48f7a50ea03e03f887223a4f670e3839651949773d995f60e6838e4b2968603e9e8e8d2a37a1b890064078bc65a98f5a3cd9ef6751879e20d970a22a89757a3e44658555f73d9838e5c54f67344a44e0e6838e3d98be64ab4f6757d8f660409e8d3d9cce22b68a7e20aa34a40690123de8f922838f66584c2868cc55f78c9838e0e6882a57d8e5a2d792d157dc39a0e386e233896121e9882e914a44657d64531b8882a1e0a452916a4564a8645b35188028468c4e914a229915c9de1759d9d914ca9e26d8b05584cd46200a11a31386e2338961277289de88a92a1584c2f63518a9e2009bea80986e291189ba584644f0e6838e2f992cd912c8fe1708d59911cbd28de64432f4988d909c8fe909603f29f8ada2814d4b352a03d90fcd46200a11990ecd327c69006404901e3bf8f923cd86b228b844a20d5f9f7e7883590dcd3287f643379e9eca8c7613f29fa13d2c0ca962738b0190bcbd228b4c0b302891982ccf9282c63078c18db590acfc6370642726f8979250e3ea25064237a0a339907cc1a308935d906cb1a31e64172a29f25904c4921c15e8321a9e818efcce68ef640f27185b28d7640b21c8939901ca8a23da3ad900c15672c48b7351881638641d722d81d525dc8fe)) (q (ReplayFast.packedGroup 6 0x7c60eb26ea0e98cbc9ba8cb645b8598f7d912cc52260644787a88fe279a1d590ece3a91160bb203834282e9e3629c84c60e0640734a8d3268863f7799a37f4048f927736377019a3572df83f98d3c13612f633727d89ea0b263072a482ae8df40d70bb80d58c0c3360b887b60da62d300481f164cc99a64c40872a38085260cf5a7c1898126bce528a346831a089ad14bc09214b840d63cca021919a692efcbbe63c62b334d86b18abc27a0ae4d1b27a89f234660a31eaa07d813c2ee81398e1756c82a38c81a963ae2aa1be58e73518e19260c98225f8a3e82849a707189a5638c2ee0df58df1f3840675658db4ce839e58858d32f998d9633c3a6588574b0aca415176e2ae7e598ea17698e63a898de83c98e227398d9176df9663a8ade3388a7e1b798ce8ac974a87085da63462b338987d23728c1a637a2af7e498d922fe2ae1be40e303888bd383ce4a383629f26ea3557f7dfde8ac4347390a1e90a0c3460a0627308fa33584fc9ea8a7403b00ea271645ce2664547a71e993697eac80a8465a1735c8dbd650c9f627c862d47bcdf228f9a15318cd46205a04631851eb1ef9a8131acbd21718c693ebc9ee650461f2c98b4a345428318782813baccee8024d8735f8d833078dbd02ec41a02e48932248a15350c5be8c04ceb35187ea38541ab350a2ca06a48b333b9fae7928fe628b41b306c826122bdfaa40a41ab06a8d4230585362a69fbe2f98b066cc9b226ca89d234a8a7e6c996ce31488ae6a687d237c902a40b9e4a3e49fae7d49a3e1bb988d22bca7e34a86d684f9a3d06ae30614d8c16350a2d22be9fbe2f98ea28d09b326c891ea47b9a9a26d89d21f496ce0b89b2683aa32e0cb8aea31488fe28a8a3622b88b206a8df240a902e3e28f923c18d86360a00a7d486b233a8ee9169c5a63eb633b1d6a29224d630735086e214d8c167ef8be63a89b326c8988e26d89d22f49b2623f8d5a16d89368ce8a2a8c8a3058ced88e2f48d5a16d8936868a3071d69add8b4dcbe863cbe668f60eb314a0ea403613f0a6a18d81ecd8a4435f532f49f517f9cc525b5401b006803a0ae4d433058be655b83863504a237c98a222a39e697ead84a1c65e2b0a18311350cc1635d4bd73508bd678a8ddd7b7c166098560f1e79edd445c7921eb96c9443cd2a7f94c170e3960e2a6a2d21b885362c189d226d8be67efa2ca7ea910e44596f65b996ea84f969a34aa32e06a8c1616e875a58d5fab1b88afa7ea96b65bd96e65ba96ee0cd88fe2b689e681e5fab7ea9cbe5ad96f659f969a0cd91298b4c5365838a9a2c189d226d8be67efa2ca0e396f65829c065b9a44a5ba61db0a7a1d984fc79e1eb96ad843c4b615f60db2a782ae02160470f283c21b2603f17582617f7c7ae8b45fab1e487ae6c1560f0e58be6583589b20297237d68a565c8462333e8621624c4462e7472f1708bd21cb426b17a8269335d68e0a5971914dc5363358be66cb4f0f3a889de6cb4cd7335a2ca3c34f831bb96053c3ccd63c38536355df9255b4cd73c385363358f8255c9b363559b2160fc9d22c14e673999029355cce22b78d565b49a9e1b886d6624983e6904f832f98f81355c0fa2778a7e2798a9a2be82e234c8d553e0dfaa62685365b38c1a3e09a997eaccd614d9f0b2f99b297b3cb7a2f65e8f0569ca1626de8e14d989a1b88be633896ce62386d668f983f7eb983e90b589b7a386e233585366268bd21b58b3a8dd9a497a3cf0e14d8f872f9956d3d9deee7eb4cd714d8ea22779b223a889d227789b63c385362be8ae63e19e8e3d98a2628a96ce6c9832e30688fe7b39a3e8d2a03e401901a3f98f5e3d18f5690ba06225ea10a62399ce065814a3355ecf3a889de2749b2623f89b61bb82b26239fa22f48a2e21ca3f53d9c5363c39e8e3a889de3e19ece2b98f666a65ecf3a889de26d86e26238c1a843a03e3f95e8f3a889de55b4f872a28cda3399f2655b82b268f4f8334c8a7e3388aee87f4d573e18bc6355a13e3f888723e088aa2395dab052835d763e046010504f0b887ca7ea50472e18b827c74f8f339a0093c3c3863c34f737e496cd3c3c53635dcbe65b34cc33a889de5b34ba330488728c14a538169f0a26a494730789451aacade3dc45370e6838e03392ce03383960e3946614d86d65aa879e1aa48773968b5d1aac6d65aa86ee58685c22f49e8e5c58a7e7fc9f510b4c09a01040cf0e3839a14da45a8d382d24ac8d3203382860ac8ef64b240cf4ac82e21e78afa0339f924af40cf4ac8d32411904e18d92c22b98c1a1aa92ca1bb89e629f8ce23bd92a28029dae2e8a43a2f480cd1aaca9a3a89f2626d8cda1bb92a21708bd23309fde28b42d38d3a45a0e385367638be60e3a45a8d385361bb82d21c2a2ca18d8afa7b39c06294969a1e782e25b98d322b98c1a44391165bb89e629f8ce276a9dae2e880cf3e38ffa21d8d7a35d8f0e03382721aa5ecf0e3a34e14d86ee8b28a9a3a89fa27c989b621c8cda7018a2e3f98f4e7bc9ece) (ReplayFast.packedGroup 6 0x38e99118e8c3920b0638b387a04258d6187387a042532a1867dd8e2e655601b2b8a0198bcc38658d62e70e2926d861ce3a8618e2e65c618739189361b7a2f238e8d628b9a1858bcce3a53762e73878b5e8a0ce3a65461874d783925d85f731829f71843e28e22f60e319e8ddd834ce1e1c994c979fc3aa4a954cb3918935253ce1e7f447278a3829118ac7261958629061c55e532407701d894e06140570159e7d09cc2728b94ff701a8ff581ce072053815a4a260b305582c181ed2ae33992cd81cd2620559459793cc9a20d5b670739e4d3c8d7063c88be66d9606f8028ffa3cda45d3c8c3a650741eb15681e921fcb6e21f8f220eb5fff39181a97f0e0d62b4a0d17dec1c28014c5f317a06d7dac8fe8e25ed33388d2a7b45eef2019ebd282c28e2825e1f07081ae23d8fd20985d237d7880e3688a729298379700dfc236f49433a68e9e3d4901e36f8db62ab894163bc1960de4f772ac8f75021c2b602158db3958b0d354c2ee35458d31f0902a612a381633c2ee7c3a46e57c584735f89e63388aba4069cc15eccc6e3844c033008919254c9528a04e1b2658c7d2b2c81e0798e1a2b28ad226c8a6e0e0560f36b80cd52eccee839542f2f49ffd50ac9c203453c34fd93c1508c3ca0f187413c6c2ee0dc4aab4f180ce4b9471735f8ce61828d321c58aaa7dea15a4018a3281c471734c87167daa0b23c6540b8d4893616d85be4c753c34f097a94fdcce633b98251e4c7924fd97b21e3976d4fdc78a1e697714f0cce25e953a33518a753eccc1a5f642f30bc8fb11e4c79258344eb13a9d214dfc21a4cbd32e0b0535b23380a6230533b3388ce65e94bff66d97761ed9999255c95631249872ff8986246532f338a1854b2cd2a528436f0dba3a1176c5da52e98d263645db634933a2a68b0a17692c94bfc19681352cb6338935176c5da39498ed4a4cce27999eee26a47e325581891b0c7e239343f311da2f102dc47e0fc40b302c86c202d504f0bb90b13aacc5e069a0e23794c2f31489c235c8dc23f08a3f3d69f060dad00e28f8de50b0c36a50293f60b08c2e50b87e23939e1d0dac7da4e8940a4fd82c230b942e1f88e4e50a8ce60da8d120a4884e1d2932e77085b64d64c2f1f693a20b0940a4fd8e2e1d3942a4b28d72339a0962bb8dba4a490068709f064bf984692847db50293f61d182c10dad2ca30b93c250293f60b0942287092fe3878e5650a8e5250b984640d8eaa40b8f0640a9ef235c87d20b88d320cb836a0658d824d6a4b24cb904e8ac937e10087da174a10d360caee36054234a4a07a50a9c02508607b5028e564fd542350293f6394942e35c8c2e4f08a8634c8e1e0b08d664438fe21f487ce7c192fe4dfa0ca0d0a1e25084c2f92b8c2e4a453df01882c930bc2c230b9ee64bf42c30b0a4aa81e42c370093de40b8f9292a942e34a8d6650293f60b08a869245c0392c8bd24cb53df92a942e4f7940a4fd9c020b064b350282924fd64ab50293f60b092ca35892fe0e1a4931ba9291700ded61b393c10b0c2c27009e1f38e9429700d40a4fd9c024bf9f9678742c370092fe4f793a20b09e1f30b92910b0d40a4fd82c2733942d0b0d40a4fd9f9650a8ce634a82c24b25c03787940a4fda4aa358942e1b792ca4e8940a4fd9292005a0960a2942a395a0420a4a4920459c0192bd40a1b793f592ad40a4fd8d6281ece2e50b5e1f4e893de50293f64f09e1e81e92fe4b283327e58d6250a942e35f87ba38890f981ed3c24f79e1e4e8940a4fd9f968849429787d29281e93c24a493a24f792ca50293f67878d6250b50fb18290fa7b563830cca381928c6de4f0649f35fa381764c83a214884e76460b735ca0b5925dc822b4a0d5502d40a4bf838e4b2540b9279409505ca967d6540b50ba4964f087a22bd8e4634c940a4b2a4a20ca83424f79e7a36290367e4a01e50594222ba88fe83a8a362ae64a392593c21e88e4650292ca0e892927e4a01e0bb94165088372065a32d927ce464b2a49692a942a92793de2039ebe92864ab4b28e4a7f4a4a1929c99a38664979298a9a7b993de92a942a7d68b0a50b8e1e79e879640e8f3620d85c292564ab9299ee620a8dae7f3c6d61dd49932a68302351881a83598e27ae8ac62c18a762649fcd927d3c21e2870a20aa4aa50583464078f3620d85c24cba4a61bba49d92adf9250264a74a483a24b264a30e89291927cdae1dd612335fa121926cd7e182a121925c6e24cb607b4bf8c2f0e192c9184c6121d043eb3f4a3ad05ecd723898de505ac3ea30b852605a817a0104e071f0a07915ece0615e8c7d21ec9ee27c8abe2b08879924d58e62a80c25024b132a68b110fcc50619c83f1151c43a15183dd923c17e04b8371922c39a4b380cf38f80cd921c022004810d920cb620f7647f38a9a158b1ca9e7a0804203788e5878c7ee878583360ca2c591ec7f6393647740a9ef287a647330685ae8d7646f092833a0dc632b0bc81ba0dc5e0326ea32919bc66e78040270098032)))) (q (q (q (ReplayFast.packedGroup 6 0x1fb87f61e1935266c9976593829a2949f9666b53534d387ee1fd878629f93526649f9666393573889ed14d4d34e1fb87f687e966e4d3a1fa29f87ee4d48e227e596694d4ded660d8ee94d3c7ee4d1c84a8a38b5e67a53430cc8d8a43e533f7db8a5a7d151ef203972144ae36a32e503786f839a0e995c12f5cd962f543070c18fd20414f3b0a28ae252e47ff0a68ae234a94b9184c7fe0d0a43e36884c6184878137dc81e305c1c263849277c18f5a31489c247b45db1e89129081c56617e418f2498206176818e24d8c160e9839a5709d4a7af904e7b9964a1e1819658a8d367e4963a5329e0237d4c1706389365328f3a0e38c164a94f3b3ce9d4a7af904e7b987860658be67e494ca4d493624d08d36780995d3cecbe64b64abb26e8c1a35ca47e3148a3e401418f8708aba3ce818e4b64f3b7e4a1c22ae97567e5976253281fe570818a4d3a01e394975a30b97652aecafa7e59f92532818e2ae92a64d4935e2ba832e3ce8e524d8995e3e6cd7234a89ba23fa0ca31498ee8374f3b7e59f920638aba4d4a41e4d78c42532a28e0b087464cf8cf23449df52aedf927e58c42532838a58e9646306a01e58f8c2e5928e5226b86ea5908d123ce45db24982062ae85d930bcd7230b4abb7e49f96532943e3e68aba58e962e591964a35f8c2e37de01e58f4c2f2b98c1a27188fe3148c2e28f82263d2893d2aed43e3e69f92063818a7e58c425328aba64a9926647a25e2bb8c1a35c89c61b79ca264089ce34d85ee6484abb0e29f967e494ca2ae8ea280789b640d9962659975665682ee1b78c52645990e40187ba37d9e6663e8cda5d250372ae8ea226da01e0cc9f927e58c425328aea4d5997265a8af636288fe31498f689d4abb0cc9f927e58c42532a01e4d18aea4d5997265a996e2bd8d8a23f89e61b78aba64490367b5535705494ca3069cb22159c86171822e4c281026fe53477e4996665686de314990e1ee8df61ba98f93e6c18e4d192a68079f967e48f9a91493524d8935e83c93553e6c3327e59f92532818e4d493624d793563e682c22ba8d8a91154cf875a1e9063df922778b5e216818d50fce52810534f31094ca0e2a0fa5d845db24982061769fbe1de45db4d38be624d9f924a9839a58e962e24da01e4a98a9a2c189b6532964a58f95c234a9e7a1e58d8a23f8c5283a9e023aa902e40c8a4206585da3c18a12801942e58a930a85b86ee589534f2f989367e48a9a0e993524d1877a7d6936224d94ca79e902a6129ef287a935e15886e21bb93427e9933d249c2065329636249893653399562bd943e6518aea0e383a65d4934e26994d2652991a26e88fe79e8d8a0cc98f78c898ef8fe9029534cd2a53281aa5d49ebe41389a61e18196780994950fc92624d9636081a2ca50f54cf0819fbe654892624d80ce5d49d4a1de543f0e9934d249c2067e5995258d94ca2499752358a1c2655991a50f90067c19ed61b7990950fcaee5329e667df8cda33898f65d2994d249c2062499cce65549270819f96654943e249994950fd6368a082067e5995258d8aee532a2ca27499463a88c1a6538ce237286de1f49909249cd7258d832e2be8206532a0ca40a838a4d3a2ca651892683c994d081d43e533820624d83a258d543f08189365348be650f54df29f8ce290d543f7fb943d534c20624d8be653454d77a283b1534c3a279f4207081a0691f6c8fe34a8d722bda08e837902a40c8a3653442070818a967db87da5378be62a59f6e86154d33e28f620ca98ee81747db08194d22ba8a967db9f92310a2e635894ca30687da5388d7234a9e3e062926e05489c617b9ca227394d578fcd2a35c8c1a2ba94ca91489a653694d63db835a17b47db3588be60e79362825933e8bc87da83c995f8079355534c2068b99f925348d627e499662a59f6e65894ca657a0ca823995a3138c562739e3e176595f2a59f6e7e4996240a9e4a7d8995e914a45d081df9258ea2e62a59f6e5918d625928d2a3068d722b98a96532a01e2c18be658f89b64a9a0ca23f8c5217b8c2e40c820682462e78b995c29068be64a9641b0e4943d8b9e41a51c8be68b9641b0e783864b6a41a2d78e525d9641b2a59f6e4b69762914975e8bcc28e3db606b533963690696368bc975235889a6655994a81a9952832902a7929f62653a0f2809994581acd626558af6269994a5329f6e3958a5a2a2a1ee34a9f46882994e651991a17689e62b888fe0cc8d8a81a9d99906c39e4d361bf91b92a5827c9ce8274c3f2fca41a30f4fdf89ea1bd2efcfde2ef646f0e392d93c5c38a4d44df734d8d8a7e98f1637d5f730b89f7119bccce19b4fa70b68fa5830c06283062e31afa2e1226c07e22661870e7935d0d3c03600f834e3eb601b34ca019834e1ee63fc39e0b054cb63fa0d286194ca7e587621bf645f0e793518e2c38a0b062830e2934d63fd4ca8e28e1e8a3a186834930a917a46e8a08b5e2f48d328068e3a63f935e1ba839e537601b0a6a01991bce3a65b645f) (ReplayFast.packedGroup 6 0x7998d7e4019f0682b89ae438434f17882c6279834e42190d635f8ce236a90aa0cc9e6646c90064349f0682b90e23948c824324dab27e8b4a2c990d636b8d0a3388d7e29f85e20b1924641a8e5236a506b36b8b422c9906a4488c367ce50d70d385e243591264379c2e0e7909d449c01e27e803e0d382be178870a0b18b422cd8e563fc8c724d490eb43a828e43250eb7448c5248c50d744d935244650872b68ae22b7912244d8e5641acc82446434f0d385e136ad13e314a2390d3cb4a7e58a9a1c28b421b79cce36aa3c20bb834d3fce47a49047f71fda0152a3e37e7d945e33fc96323fc91d60b18a8e17883324358e462a5908641a9125421caf242991b63629e7a869908541ae04a7ef906a91a909d435c3a6178d0523918a7e2bc801e00f803600b90d644888fe2b685e244d92223389cc2611913e404832a4668f92802a0d635a45e317883aa42a45e327085ca3919fbe44f87962498c523f0942e32f90ea2f185e12a3d1d60b18a8e44b90522199d3e7e88b4a2c99eae1728e464879fbe44f87962499f352a3d1d62a392030e982c1435c866007886e00d89d6258895e148817d2a3d1d62a38c8a43551270e890412a3cff22a388667c78dd28a34ff34758ff24499201531dfa274f86860ae52034809119487c866007803e7e89d3e34082b9449dfbe3918c8a44951b335f8af223f94cd449c86a27b8a9a7c09fbe48a91b291a92253fcd1d63fc8e5a44992323919e7a40a9ef2446a28e48a9f4e4894ff30b1886e27b962a2b5832a48c8d8a79e94c640a911a5708af22198dd63749c1674f8ff2487562f0e890e158ad11a37195c37f49201531d0820e99119488de7a40a9ef238c8866007803e00d802e8c68ae67b0a3e63984f1b0708f19435c3a243552030e890c9475d1d6387922241e9fd248051d753191d657082ee2a6a33e7ef910a3489212322920a338a3f5570d222534d20241e51d748891d641e54c7453922241e838a44252470a39291490cd960d3523f38b81a91a5dfa21a59d3d488d63247c5203431839e44251fb36e9ef253151d70b1921a3148d8a89d91f240a8b422cd8c7207f8af20078036442833246d91fa06088fe0548aea6ea8f8946dc866007886e00d8c822758e5a258895e30c817d469c57607c4eeb3ba9d2e74984da718519b0cd833243951770e69051456ccf27be51273628d7e49750d70e99041422ce36390925d3fcc8fe3fc922537bcd8a3148ded3edc3a244b4d0f366861d0b1c2c648091260e9922258c9089187c3423eb42c70b1861e4908d9a3ed90d63eb91260d08d0d3edc2c61878fb6490461f4498dae0b188660fe90d6187a3ca0e19d3e4569ee622f461f0fe90d60b1861e46d9ee6343c386456461f21991860fe90d634c90ee48f43fb2a6a1710b1d1260fe915a0e190d60b186ea46943fb45d92420fe8e2218743fb0b191a6343917649091260fe91b634c82c646988667e6923e461dfa21a19d3d45dce568109221343c6ea435461f35892450fec2c61b391a50b1cb4a2c986360b1923e0fe908e34343fb2199d3d0b1c03e2d2863618c91d60078b362c9802e27e8cee18782c646d860a0a4917610c83fa7559d3a101843a0f4919a76185d246142c747582c64908d7e29f86de435934338e86a90b1c63627e861e33b801e00f8b260a486de45d83fa43582c60a5876673883d2461448f123a3753ede1c204491593baceea13b84e275a4eeb71e84d671b4db31d3874a3104b5b1568fb5294cb5a015426b03f82691a0c4861a0484b1bb930d1c9c7e61fb87f61e1884a1c98a967db8a5268299ae38b9ec640b8f925709a0229f8eea7d4998e1b99861294d5c22128d7e29487e61fb87f638e934266c9a0667e8d322b78ce2306a37e36c534338e884a29487ee1e1a05a40a9ef24d08ade4d18ce23728c1a597534338ea1ea67d4727294884a1fb87f61e199f26798e2e7b1902a7bc872687a99ed1c9c78621287f61fb99f238b9ec640b8f921f987266674a5321287e61fb87f61e19f9266799f238b9ec640b8f9229499ee1c9df6e3958a7a1c94a531e1884a1fd87ee7e499f229499ea4d19659294c78621287f61fb9f9267c8e2e7b1902a7bc87e66678a524dd965a4d09e660e79982336974a53d53532a59f6d212c84a1f787ee294936e2c28a9a53b839e59442cb0b2800e8b4534f05681564aa5347388a05a338a099294c9a64d48a521f787e61fb87f61e1934666599b26698d8a3898c524d38ded4d1d35229487ee1fd87864d194d1570c84a8a3534734c8e3a7e69345534d66e3898a867b4935f596a45259953531fb87f64d49a0a7db8a9667c535338b87de1fb93526719f6e2a599b94d4cd8a29487e61fb87867fd934f40b8f922128b5e2a1999e1c9df521c99859294ca521fb934e5419f6e2a594f54d3c7f61fb8a5254287de53b87e653a8e227b5902a7bc8e225109e6687a8ce253ea0265404a531ba934e1f787ee1fd8a52672997a29f96526359f966714a534d387e6)) (q (ReplayFast.packedGroup 6 0x20c865619d9bc66ec8cc62808cf520cc9ea2299bce27c8fba6ec8a0233d9a766928cc63759bc66f9862a20c9bc9409c9ea18d863e1919bc66ec902665050af09c870a1de4b7327c89ee2dc974d42ac9ea016804e6f388a66e7508b2809be1083c08a08380c93eec06e8cd4b833768b810b4c05e27b89f604a82d13bdca4e2b54ed30e580c5136ced213b84f61369d293b4ced271984d671c4ed313784f27164e5f0e298252facf226cf4b832e08d191cfce3e3bd473b2dd8d1514ece5e3ee446b2fa853a2e78ed212c42231cf8739011c04608880c9061c46a06150870ba9c7d143c50e17e507b007a01e464506b04a824226580aa4694bff1e48bfd1c5ce3e1c5472f391872d372c5b23724d432b78d41287c05a287444f2b9844d178ce2e17840db38ba0ad02ec0da02e487f016887d369c82a7ff4a0b2a08a092d9ca8a0fa46b738da0a115cc5728b84273190827118ac6b618a49530908951015cb660154c0b388a08d188cda618843f70fd801d1a0c0661a041430508c09410dd1e00750271b880153edc74e8ce40d338b80d1356ce2e3564faf2bca3d1399c9ba8d74e6338ba321372c1a68d64b1726e8b1535ace4688a4d4329f9dad34fc9c63504d0b2a198412d2c1a69034b433888dc92cdce2e8cb4b2738ea3492b2ce4690b462334f86212a7c2ee8b081ad291c05e84745031408189287cb6e88683ad061c0a2061467f01e867e0fb482720887262094a1715d8a451f6d34a77046872b58a660dd453738e9db9113c9be7da43832a780ee0c9434f1979ee677a42c739087aa82d411331b8ac903acc6e0bb881e0798aca0e08a6a81440cf03a81ad00fc9da8c3403725381a9007c01e00f80ce00d838e0e2838641e90c62538535033c036442803e00780ce44d403f007803e0b1834e04491090d3c01e044838a486923e41e42c7007838e20a9ffe45d403f00f8b422cd989a7d68e4a31e8183295902500fc34e00d91ca44b801d00dc44e007c34e0b1801e2d0803e2cd8182287803644087da4798a1648791da0af86868108e651a1ca1e0d3803642f91022858e561a14a1700d834e0608a1e1f691e644090be4778a168bc91d9285c34e00d82c60608a1e1f691e642f8a862199d3e3368c5288f47db44090be35886870e891c900dc1827b982c60608a1e4398a5a0d0915a2858b2635887de1a187da00d9f9244690ca41aa2f248947db437909e0e7913500dce3a00d90e241090aa4348c522708aee1f64037007803e00d802e2d291c235aa2f246e4b4b2a1801e00f803600b8b4a44f8e623148ce288f4b4b34c8e3a2bb90ee495923a0b08c5226f87d91a1c8661a14b272858b2628794d1285cb260608a1e58c91f2285874622f4b2728781820d0915a3eb908a20a82c6219801e2d08b4a00f8b362c986fa4618d0a31c8e5a0af90ae3ed8c5277e90867774fb73ed90d93ebc1820d08fad439c1827d781820d0915a8f08a7a2a290e67d19e26484920a48687864d550e7060a3c22a28a9629e83424568a1e789922a1e1882a42b8e3e007803e00d802e7b490da0e88e61287c1820bb8a1e43a8a9a43950eb0609d4a287c1820d38a1e47291d24408be60e99071287c2ee2a6a33e2d28b3635886de3534a177d18a5a2198d0e1a1c2ba1a188667c746871a18a150aec866007803e0aea3ca28750e77b9a3c142bd21a58b913d421ca027444f9f3e79f293fce0c63e7ca727d74183439818245383a64168be64544c373388e3e34aa37e3e74183060915e30d91627e5921d30dc182457886674f9fa22d28b2636b9ead060d0e60608c36458418306089fa439834e45082c60078b4200f8b367e58e561b082be3209166399cc7238b90e930dc34e45082c638ea1f64598d72399a0c9060c9fa439801e2d08b4a00d8b26455915258c905a0608152421916230d8ff23428ce272b508745590e60b1834e450918245496324168152007803606089fa2d0803e2cd9f961b090ae0af8c72421518331391823149165460ce528e5515b21b89ee753512f0e39101449cc5238d8df1448cade45650d70559ca130bce2630b50870a39c4d3fcd15630691613ebcda23eb4dab0d0a205178cd8a82b434f178834e253870a38e8e2e36a91363fc913d36ace2e387870a36a8ff2810923141ac39e4294dab38b8e3a437925e358a2f50d3c5e20b1801e00f803600b834e41a8daa398921e26b91362a2913e2c1a0f244889d64464dab0b185e20d3906a36a801e2d0803e2cd90864358c7244992520af92563958c52744828a1d891a9449c2c6178834e41a8866007803e53150d742182c6178834e41a8daa1c28d623fca2f5421c2c6178834e41a8daa4218d6226b8386457508735f833236a8866007803e4219fa274f82ba3369e6640190127c18f9282ba1ba1b99181421caee2bc92568328f9a40a923a7bc8dbe304839e70582c141acaf27e58c8a44b92520cc8aee41a92563e6923a7e4922541acd62113915d36ac86643690aa74f921e33690de) (ReplayFast.packedGroup 6 0x18e834e6f140070f3827200080566f8808e01480466f58b6213489f227a89f601aa1022e388d679c9bd224780aa12480060f8863618e8d1a6f1875a18c4007000806a0119bd63ae8e7a00183c26ef8442031905d001c002001811d02ac0466f580026f084560eb815e6ef8c9a11c8211023c24608f805b1628525015c002293805a015824a2c14057016827213480520119bd62d886460f88eba3d09bae02380aa0159bcd02ac00209c8ac62af89ee27d806a0579bbe0f080a20598145023c05a07f827213480520119bd62d886460f88eba39e80020949b9e048a2cd016c27213480520119bd62d886460f88eba39e8eae3b080020169bce01a80aa0239bbe1108b9a057849204a905e0479bae02480cb032840d047c00209c84d227b89f602682d20109b9e0478161057c0466f58b9a110800201a8eae3b082720f389ea6f0852e6eb815e22888d632b9bd1057cb2a2e182d2149412b0119bd62e684420319bae024852e1039bc2032c52a15088466f240c7000806a0119bd627a809a04388d66f4822a3289b9e2299bd9023c00201a80a211c808e04340ab00089ea2478916023c8d618a405b09c84d201480466f58b620234047000827213489ea2369bce0168b6e0119bb20229be2023c6460f88eba3d08055022c67a11e404701180021268a4e0c781162378b05011c3ce09c80022dc9bb227a88da6f38b6e016849a0229bd209788de09280462f79bc26eb858a2ec8ba66f89bbe6f78646151408b000808e2dc9bb26e789ea2369bce0d68abe26d892a258808a5bf867a422408f0008a4e0958b05022c00227a88da6f3847a63c9be1011c25e0958525001c2d208a9b9d000db9a01283ce0119bc211483ae3ae8e76022808e6f5820e0009bae12780aa41a800502adbc209c83ce149856e001cc9a6f740036e680466f0808a01284520eb8eba39d8e7a09c84d2293820e6eb80aa0319b9e087a172032800262380060e8815d031c24208b932102ac0466f09b9a114804a0eb8eba39d820e6eb808e0228a5e29389de27588ee254804a6f084520eb8eba39d8e7a09c84d20f389ea6e78526087a1aa03280020b09bb2001828e057408f6f0808a01284520eb8eba39d8eae3b08ac62b08a4e0839bae0239bde0319bbe11d8bb202a843210b86be1ae88b66f2874207d89ce277812a6e7821e85c931e4cd87964c6412b01284520eb8eae3b0808e6f780c66ef84762ec8eba39d820e6eb80aa10c86be2b18a6604a837607b41f707d9bc1023c45201283ae3ae8e760839bae08d9bbe023822e032423711d8a15084ca166f741f701284520eb8eae3b080c66ef84762ec8bde3249bd9031c532624408b6f48cae6f5823601284520eb8eba39d820e0329bae0239bbe11d8bb22859e766f78c8e6f640476e6804a09c873a022843612585ce17a84660eb9bd66ef8eba0238e760319bd232880466f685126e740c7084804a0eb8eba39d82720319bda2b18ac22af80ca321820a6f79bae265857a1a181f5084c04a0eb8eba39d82726f98c9e6f680c71449b9e08680c9022c5926e68ac62b08abe27a8a5e2988a6603185fe08489b6022845a10f9bd66ef83c22ec846e8a6855e1558be27a8887a6eb837226c9bca2348b7608283666f39be20b093064be89fe034408b0128ac629983ae3ab8eba3b08e760969bae0dc808a08292d63b4931d0ebc27213483ad084db9a012827213483de08483af77f83d62da8b6218d9be211e9bd5084dbd23ab8eba3b08e760969bae0228212032425b14a85661569bde2e79bbd031c25a6e781fe6e68ac6299862a09389de27683726eb808a04880c61168be26f540c7012827213489ea0318eba77f83ae2d588966f340c739e8e7605780c60e183a25cc462b2938b050f7db9a2978a4e116843e6f59bbe2f88bb220c42732978a4e09c87720f7843618a9b9a116843e6f59bbe2f88bb218089de20cdece239462b0f784361dc8272180843b293825e2c143df0f7804a0149b9a2dc9bb10f7c77210e827227a83de20c9bd62e0860217e8492119852a6e69bbe0ec8ec63aca48218d862a4df9b9d2e0cb8207f827210e8b6a4c29dfe12484663ae9b9a6ef8e7602380c92e0c2720969b9e0f78a4e13e9bda7d08c4120cc4962f88be618043df20c877209c818e2e09b9e09686021249b9a12583de6f5425b293825a2c143df1dc843a2da827218085fa119902614a9bbe53583dd2e0c4fa3759bd92dcc9ea27d86764f748332938b091dcc2721ceca4e2168b09162c67a2e0443b6f8843a09c447b27c89ea1ce443b19e884e29387823748b0909cc9ea6f082726f8867a2e09bda13c94ca6f98dd234442736f0818e13b84f26e79bda09c8436115843a1149bd66ef9b9a0f08bb211ea2da0b48b721af858909cc62a293a17209c462b18d86463ee9bb109cc9ea2299bce42a8b6a27c83de3ab8eb63a28fbe20c8dae3318fba1dc9bb21c28a0209c9a4a6f1882e18a9bc9331c65619d9bc642b9bb120cc9ea2299bce))) (q (q (ReplayFast.packedGroup 6 0x16c14608a825a0328146394810608a818602a805a3678d96339808234481620a290f1058caee38e81ea4048f9290b829252c40cb0518106058822a06180aa27e80160328d4622f40cb36589fa344829a33c8d6239487f22bb8e162c2a0422968a7a22f82923af80ca181824615d86c9058c22a05880160418146016818602a822e08d838608482d3884954508dc3861fa8d963948d1208d829a54087be3399dd508dc23654087be3399cfd08dccf243c422f08a81620418146061805a02a822e3589496084c29a084422f051822a0588016041818602a8d960a28e5235893f634490f1041c22e08a810508bc0aa38e822e08a8146016818602a8e5208d8be654642370e1a28e49197a508bc22a061823608a818608b947909ccbd2087400f847800e88c425b26b8015094c00e82f424733c9cb908dc3860e2927508bc39e4b8422b7338145087e372799421338e9291004c012821420f3b3839e07dc38a52141ef0bd8bbe1b241eb38e9f7d016c0aa0618aee0168da235b81ea6898ce638e8dba40690123de8f927eb9aea07b97d22a28da22b48b0a8358dfe6a0a016784955107bc386554838a00d93cd07ac1ea36881863589cce5e4838654441eb02a81867338aee3688d6e3398e3a36e901a3de9fae07a8d6226b97dd07acda20e189ae558418707a8e527f481860b541eb06180aa0168da22b496b259e945207b8dfe07d969688481e907dc05a02a967a06194521b8960690e8f725b441ef01681867f4945107ae0165754187016818659e8e5235895ca368967602a8d9626b8e3a3449686338a25657e8bd286e9dee3f98be283d8c825a041870518d623658162344830a005814602a8d6e2a181864d095e5061ca8635b81864d0a3a1061cce63948be643c82965bb416326b8145057c30a63a40ab02a8d965bc80aa365805a50f96dd048cc5a77140ab2b480aa04887f6051cd963688775048c0aa365805a0489cce00d812b0e293f9048cd9673397f9031cb7a2dd9f1d02ac0aa0318e5233a89ae22f40ab04180aa0168d96047c3865fe41073588ad283586f902ac0c602a805a365957e0418d6252641073658da25598d6e3948cea7d59549031cd9637e80c67f4a04256440c737ea28e37e80c62d7830a00580aa0a28d963688b0a34487767cca10e1b68386032cbe24fd9e5a74240c737e8d963688b0a1dd9f3202dc39e0e1930102ac05a3659a4e02a8d625ea40ab365968a02a8d960169cce69340ab0e19529024cce25a1408f57c8325022c3a20e98ea249989de52240832a29e9d01cc3a2526405b3688d9657d405757a839a4b3405330698660d140473069639001c8d624540030009bb6014800619c848d001c0026ed805201980066f08abe27c89ea27d9bd60159bce0119b9e1a09be22dc86721219bb22e28a026f6896a24b98b669a844a1909bbe6f186ba18b4047011800219c9bb5015c0026ed8b960158516256405727a80026ed9e6201488d60208abe259851a19c9c0d014c0066f080026ed80560009bb619c9b9a0019bc22af89ea2df808a12280526f89e6e7d28eca10a800e6e7851a6f3896a6ec9bda24b8a0262d9a6a11186426ef9bc61ae83f1015dbd6016851a015405b6f5805a0009bb619c8a5e2939c0e23b808e16283fe6f880726ec408f6f39b9e0019bc22af9bda25a84f68bf40736e680026ed86727039bce0019bc211789ea2808a5262a994e3cf82921188ec26ca9bbe16683b1016c0066f080026ed867214780573299bd9011c0026ed80720118053122a355011c0066f080026ed851e6f68ca66f540070009bb614180026ed80063ea800211f9bb5001c0026ed9be2001847e000867e6ed40070009bb60019bd62df80b5001dbb20009bb611f9b5a6f38a020018a6629383262978a4e0018bc623b9b9a27a830e56340070009bb60018672120400700085066ed40030019bb22dc8001001c0466f5800209c83ce2b189ee27d8a6601480566f880066eb83720249bc2016845608583ae3ab8ec20239bbe0f0847202881664b583663269bca15c9bdd024c00210e8ac629980060dc9bae0159be200082722b08abe27d8a5e29880926ef81866f789b202a8556174a29a6f28366031865e1d09fde5fc8c525ff40c700081866f780566f880466f58ac62b086ba1d08c9619e9be6374877502ac0a212489f227a842e8b585fe2c68e09024c00212480066eb80520119bd61108b9a02483ae3ab8ec2032408f2e6852d001c3ce09c80020159be2023809a0119bd627c89ea02a800610d845611081066f09bbe1568b5a8b58b1a1b58d15001c0566f8800209c83ce27c89ea001849219e858a1498d162ca82d1001c0520eb8eba3d080066f380020159be20119bd62d8885e04782d20319b9d047c0566f883ca6f1863a19e916902ac0066f380020159be20179b9e02a80c724b858a6f640ab00480066f383ce09c80020159be202380520119bd62d884d227d885e2878f4211584423ae9bc26ef83e207a8636) (ReplayFast.packedGroup 6 0x15c839e52546470e7958d190d5e687b863b15c82c118cdf925bb462f0cc8aee155462b634992d183c38a60a45f31ee87c65f1440f1b3840d16dc386602459b518839257945977e49a5d162d5e6858949515cc3920e29461157c55e6b5442388881ce0df416b1088d46639a29a3188c6e15a816915bcb4601045677b5855f64b99a9156cd8a35f9b95155cd863c7a49d151c7b28e045331ba968514bdeca3fa451f3159781145c7a21ea99a9144cbf2149450b38e95b1141d7de0e195610a7c51e14598161419b8648d850a3949b365bf852e5668a9a14482ee7529ac26c2878a1c59a6a0e982c27c39b5e7fa80fa27782aa0a7a42114bc51e1428e5214b450b6e2850a6cd85066e196fe151959a8259a6a14c86ce6b045336e28546566851660585321ee87ce6c299f680c98fd14cc546566851e1429b361419b866e2a09669a8a8635c8e1e4438bd214c4547147850a6cd9b8a387851660585128709ac26c2a1761ba9a69142c506142422f368822d147dfd2566852e2c385166059fd2566854667d872687281c214745471419b8614598163589b8a3899fd2566855636aa1ca6c287e664b9ac240ba1563c18545155c5166058d626e28c5614a85066e18e2638685566c29ee61f79ac21f39dd1155c51660585066e18d626e28e26315852a3869fd2566992e1f0902e7748f061f99ac285585473e99a6a14cc6e662d451f14c82c1145c5160b0838a5bf4507147850656685330e796fd141df966cd8516141452f6cd83a25bf422f0d0880e831822e78d451f0b085172f99b5d144dee61b79b0a6cd86e262d851e6e18516144451f2a69f5a7f49b8a387a001146d0227b145172a682f63588d462069fc28359b360df8c4e2b18b061b881962658e3e29d89b662d9b8222a8bd21708fd5144cdae142c82a5bf83a275e9599141c2c20e996fd140c8fe6e484fb0e783860b089a660a422305082210b2cd727bf82ca40a44f71f18ded13cc74a06344eb308a181139caf63628aea138c5e223f98ee39843d72a28b22411822901adf162b387e60c089a60079f4287b89da295a04606b8172258806a216826d099c63622f406f2a683d5018c06e01882650c7ca920c783e9136c9ea23d9e91132c86a21b89a200743771d88376589448b2bca3d9117c45e736447f05b826111ec9ea2b543ef0a69fae791a2910c8c762214837611f84890c5c3228cd83150ddc3761d885b60fb4377132847a0dd876257287c638b9d91132e1de1d8968e11f9f9654b44bf0a68ae2125e45a7eb448f07381bd119ca92119448b7e5a042546447f0dd87620e18e5681097990ddc83a1d88e56810967e39587620dda1ca070a0427e5951a395a0421d8839e4e543772139f9611e874e1d987620dd43ef89595f90dde47a11f8e567db8a8a8728b0e29680168d3a2560dd8ad27f5848a12983ee5a39a7a61b828e1659ce9122ce5681099810fbc4a61f09d2675a8eea0fb82421f8447f511952e539833234a8e2e11f405f0178a4692343af13683ad120c33211f413f12fa34e04f837111fcd8a12987c222b9d9911ec74e1d88e568109a2911dce5687b4467703846511bc29a0a295b5119cfde7c743af0eb846613e84e9119dc5e1399c69118c46265e87ba65d44631f087ce683445f11484de737445b8cd8ad50fbc4f21359d75019c0660fb44571399cf1114dcee73a84f2735444b30885ed111c09e79541830608b09110dfc2285837d10fc1a68a7443b0b88ea510ccfc232e442f35c91727fd442b0cca121103c05a1b143ff7ad86fd0fcc1a631742cb7bc8dbd08de4767b5418700982c9058c6f21b881622099fbe1bb8775058ca9a06181622c29f6e2f98e1e06a9779058c6ee06186e21bc823605881a908dc2365dc97765db97861c59769061c6f21bb877641e81862f980f689f8a9e7f48e1e1bb86e28b29fbe10a83fe1039fd23878a9a03d82ee0c986f21b883f21e587ba666442b66f99fa668965e85d99850ffdfbe41e81862f980f689f8a9e1bb86e20ff840f67299b259b999287e9a050ffdfd238798e20658a9a03d86ee0bb832626986e20fc8b36598998a85d99a5061ca9a0ff818663843ff17c8be600d97790fcc6e26658d361bca2ca66f918a41e82861bb997a06aa1925dc8a9e67043e32718c1a05143df2a9a2390f5c2ee0c9417b05e9fb632c43cb2728b0d0eccda21d043af1369d3675b84e272143672b78d7238a8d2a0d3cce28049dcd096c83e39342471cd84c908dc7922ff82361ec87ca5f4423747a97b508bca6264c422b74f8fee90542133068e4236d413704d81f107acb621169dfd072d442316945d061c24e2c141633918e3a67741472ac8ab6700893d041c39e2bb8dae38e8106271a1ea30681524068f568a3893a24f8902241814638e8dae0589cb21838c4272d875e4ce416307f8956140818a142851676e9d7e1349d4216c85c61a9a19d051dde23129ca5041ce3a35f948e8a3981629f993e1ba979d032cd067c940ab27481c9)) (q (ReplayFast.packedGroup 6 0x7d78a5a7d0450b26ea05d141c80a2748c6e8af8a6a846450332e8fc23f18f5a7bc8ffe25f44fb2038342368a22e7d78f9e2968a667d089990b2cfae40141073918e3a6d3406b206830235189d68359fc20df8ac62b4899e7208afe29d403f041806a00f9f965c5403f13e810600f829e3068ae601a82ca579a1c2358971a8be8b4233985310b2c06a7e581065c5803e0a78c1a2b9806a38e85021b796a60b2a1f65c64503041971601a96c21b786ea5a9a2125a1417b2f485a5041c06a7e5806a041a1c213e85020a486ea14782c2397829201a86ea14782c21568106870803e0a7850605e8509141c03e0a7829201a86ea14782c2054855a141885a17485f1141c10600f829e01aa1c21478c1a1d28505147c03e2f99b760a798aa90e9a5d05ec9c6306a17e2f4838a60a851e05e450b0e2973d141c29e0b08152310818a0e29c8616f975d140e1f604144fb1b78069041c06a7e584fa0419b161408e263589b19140c03e0a784fa6c58c1a0418aea01a8d621b79b1a6a38d7234d855e0b0815227185ee6c4850231585b21f38dea370450367081e61a944fb01a9f9600f829e01a81061428de2156803e0a7806a1b7850637884fa14081e6354458b0cc8aea3068547757835d142cd626e582921ba98c690e9a79141dad285d86ea69d410714282c2141803e0a7810601a858a1519f96609458b8e2850b01a9f96142855f2f99afd142c06a041803e0a7850a609854738982361b797c5142c10600f8be60a78de21568aea3629b763068dbe13fdeda8e4410701a9f9604142cf0568c22129859e13f8eda3b78f123d5a10a151410700f82ce0b08106141c38a5f741071838e5e394838a04143571fc97b10b3c06a2f99cce6de406b01a82ce5c58e5682242cf01a8506358971a00f829e0d582c20b38c2e8079709141c06a579863a0d5cbe60b3d6ee01ac03e0a782ce0b0815201a83567b9933e0d08d622ba89c614195b214295b65518c1a35c8d3617b95a6878950216c8c561f38dea32e450763f82cf00f806a0d583420b38d622698c7e0ff87de7898a5a36a81967b9933e0a78be62c19b7a26d82928b7850667f98be6379acd141e05e3d890323029b7510ecc2272a43570d5874e01a43ff880a20d0d5c06a0ff94968e295b20d5a15256c835656d8d7252582922f994b22f4a0ee635910e54987d21b395450d5ce520d543ff63f83860dacbe660243571d182920ff406b0da806a3588356395a04210e406b01a83563958506190949510ece2e6de406b162836a0d5803e0a78506525843a01a450763f855e0d5436b0d58e56141a0426bf8e56810958e0cc803e0a78aea63f9f6e2968e568108d62269a20a31f9b6a63689b63958af223f85963628c526fd8f8a3d7902a0da4597395a1b1141c3561628506395803e0a78aea165949618c8643569a21e18e46332be88fe26e843a56d8d8a31484f616dd02a40c8f8a3d8a3cd10edf76393a386551878610e9501165d8fe157ce562d785b50d5c55e1658355157c6be38e8355103c9be3eb43571038d6200f829e2ba835655895b256d833208d8af687a954640183021f99f060df992e54081e63e695a513ec23687a9eda15743571038d6218c83566c59ad26e58c0e2f48292630435700f829e13e98fe35c8af600f829e2ba89a61909b1234a8c1a3e6835617b464300f829e140c3322bd8aea08d8f9a6b344fb3588aea6c68502306833235f84fa36f9b926de900626e91b23d68fae0e78a3631682c225e872627781968c346331038d6200f829e7c5832a0e782c22699f7a2f985722ba9b7a2bd86323e69b1118ccaea2bda1ea4019f0664b8f9a67f45732f99b75103c40e56c9562525803e0a7a1ea4019f068e495b639485720b08b5e563440f00f829e0e197de609863260a840e08d97c518cc3860e782c23948b5e602458b0cb83325f7440f0e1840e16245f30a78c42062a125166c7ce2cd4567065a29d00fc03e3879fd200f8e1e87b82c218c856617c859918cc06a142a47a1a0459b5c58e2e5c6a47a16645f300f8e1e83445973588559159ce3a00f455b38e8e2e6e5406b38b95b500fc03e7e4806a156a1c2602455b7e496ee01a9f9200f85667d18a5a7d08559159df92602406b7e4806a8b2a38a5bb406b7e496ee7e48386563403f00f80690b4c852745406b7e49afd00fc3fa7e496ee7e4958e1598e5600f818e1d798fe0b49f926de8596825a1766b4838601a9825159df9287b85590b4ce523209cce358803e87b82c215987661d7805a1b19a5e16686be0e782d252545675d78392536403f0fe86327e4803e11d855b19182c100fc6427e484d21c2877e156865e21086ce1a1803e6e59ed66b4403f6de9ed615995460e7a05a0b085f2070803d197c55a2c3a1ee27282c2197839e56c465f36090060e79f0656985e256d46433588e521908e52358a1ee19782c11afd8260e195b11aecd8225d8c051a9c726638468740a9ef23609b751a0c572525458b16286ce5e9465f) (ReplayFast.packedGroup 5 0x12ada0667f978214592fe2cd44078b2829e2a68e467d6840626997825f1982616b879a30688368d88f263cb93c23bf8f9201386ee5cf44072a69f5a8b2829e101853e752855e16b8e461509a8e6c584aa6c4454316b8e461e388363c98f2a3cb8efe7bc8f92150455f16ba2ca0a78e4603d806e1bb82861579a8e6c59a32159c79a3068ce68d8455f16b8e461e388363c98f2a3bf8f123a48eee7bc83466b4924a4939a7634c8009150ce461e383466b4804e630453f16b8e465f1982660784ab1e68c1a26e8c5a44a8835101ca9a7d6a2ca0a78e4667f978268089ba7528162670985e17082df2f4805102cc0d614c810600f92020e38a9a39186e20b78be62c19df22f889b62748c7e0ff99ea16b8cbe7698fda0938f367319bee1b580b2758854220d42df8b2829e1b89fbe15784aa4048f9210189a61b582dd101c6e28b2829e7ef855e14f8405157dee61b5973e609a43a5e9453f16ba2ca0a78e4612a90064078f5a3cd88361e1878e5f79b1215998e112adfbe8b2829e15c8e4687a8b261b59a31101ce46680985e67f97821708bd226e9ee601499c1035c5320359eee041803e4808e4606a8369035c10614c92020e3a2ca0a7840603597de6228df626985c22f49b1a6c488fe26e8d59035e2ca0a78aea0cc80d60da8df630587862f98e4620d8f267c19e7a6de40d78b2829e16485c25cf917e45e8df626981c203598c662f840b26d84e1101c38e0da826303d85de0bb81c201b837209886ee0cea2950b9c06a2c142df5cf93c22b2404f1019fb27d4400b0cc879a1829e2278c864a78586a21c382de0b98aa63638d922da840a12a835e013800910fcd2a1ad410714c803e0419b5234a8e2e14f99da7c282c218c829e0e297f6157a07e40c9b2a3d8a01e10f9b41157c7861f09ebe6ba453f14c8a9a00f81066d4853e5fd9eee2c19aea26d833218c829e2ba84e26d0a01e6ca453f00f81066d48e2e15741070419fbe14c410714c803e75e853200f85a65fd9b4e0419d4a6ba833235f85f2676860e0b085b22649aa61ec86320a789c6054a1ea162900640690160a18f123a08a1201b871a37080be14f823918cdf926ca460f35f83322bba2ca269829e6d089ba87a82cb31682c917cc03e14c85a65fd9d4a0bb920a481881e10887760bb82aa0e09b29169c03e041855f06aa38914cc53215783a65638be60b04597079a23678e455f0e88531156c76a063453300f957a0e79f0a0b044e33628af6138451f))))) (ReplayFast.packedGroup 2 0xd723f89ba2ba8c562bd833264b8d8a16d40b314c803e04180d602c92022a6983e0e384068b2829e2a68e4631f83fe12a85ae0daa04e1458e5a2f98b06093824a090806e722889a765892e3759db1145cb120939dbd))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,55399466),(1,14596634151561),(2,52272995156245085371353926624376011284),(3,7259960962522765),(4,24199113355),(5,28501422229),(6,24201998485),(7,105667),(9,14179604701327),(13,25809986079),(14,8881333809006232),(15,55673428),(17,7189448461932572),(19,6784329799341727273),(20,1182847085213703763504),(21,8877338803601948),(22,66975412),(23,6062658566560393),(24,14313687686277),(25,12392635386505),(26,17551571906207),(27,21380802696),(28,4545198017200012317),(29,4511001906371960973),(32,17349844756628),(33,28641159813),(34,7505149350394909),(35,1021823418201088482419338),(36,7471473196558364),(42,16383071575697),(44,55617565),(45,8877338803583513),(46,6978554304994439),(49,31332872405),(50,15765807131284),(51,3627732947076719241),(52,4475573913034288),(53,2310316863657893405),(54,51304526927),(56,7084107420474503),(58,17551295594137),(68,17556538482335),(69,13766483845257),(70,12806297577109),(71,4546394698167630361),(72,4294124118639928367),(74,4546393736094957085),(76,33609554571),(77,7259960828305030),(79,6556273527832214),(80,27702433451),(81,1182847226776231622156),(87,47802393),(88,6556273120453166),(89,3500891359399975558),(90,42450425644029097958551255910047100050),(94,8738127240745),(96,34426714862),(97,3826312857559310479),(98,27425579149),(99,88108),(100,17208107947659),(106,25807880223),(107,6838846670840452),(108,917765569384857591681156),(109,27835835019),(111,6838846670838916),(114,7259958269458456),(115,3500961729889246852),(116,27824827531),(117,1125845420372546715985028),(120,4294124750164023974),(122,10281058110280196),(123,1163698193431330440438937),(125,3464334098568589329),(126,211743),(129,8422282870464655),(131,6766277557256221),(132,26130208823873),(135,4512205158512157),(136,7402901781444267),(138,16798209906888),(139,17626465138335),(141,4512343798347319),(145,8812201614334123),(148,24199113351),(150,34291942065),(152,7471135515816593),(153,28501946421),(154,7332185273344654),(156,4512205146706461),(159,32528492181),(160,12875144177811),(164,55673513),(167,28507678796),(174,8881333812947096),(176,28491950096),(177,26267918565935),(178,3516305745130240106010),(179,1443865139252845085),(180,8598269546522644),(181,34399598616),(183,1182846240581003010089),(185,17552511430303),(186,2253678528049456635916),(188,8670227166728839),(193,1163698247614092265201801),(197,4438520929086411396),(199,14664681468553),(200,34007705645),(209,26130198594107),(210,6838640511356036),(211,4512205967505493),(213,9024756330103471),(217,17078463041),(219,4511002735713009295),(221,17411976751132),(224,13833189533829),(235,8315629300946989),(236,8985096728695962),(237,11056284949038618),(238,31327604873),(242,67215053),(245,8882776924328116),(246,23381421615641),(247,4512342599055960),(248,2310247388258509324),(250,7614489052653705),(251,2995970152610330),(252,605636478632801317969425),(253,66684561),(254,98969),(258,3769484036552291866),(259,3811454284452924240913),(260,10351428197436934),(264,3501490389229841540),(265,4512343398579241),(266,1182847508248787706909),(267,4512343808587838),(268,14504772185923632),(270,4295739992580577804),(271,51304497711),(272,4600369248871464598),(273,16933631627911),(274,605636479970702022433292),(275,11689812091492881),(276,2179892327468521247764),(277,2179891545427051039252),(278,8809998556146308),(279,2179892327468521244692),(280,3357094071376838196),(281,14661452909209),(282,2001149307240846345),(283,4583126770577062421),(285,34010923665),(286,33610372250),(287,6204357455974533),(288,2310319541298420253),(290,14680278366460442),(291,3501490389229839492),(293,1660318980531300364),(300,10492233332577802),(303,5848276677644),(304,16448965138603),(305,32123213455),(306,62496963),(307,16105367754378),(310,8810965071124621),(312,2291071081117939226),(313,2290648799660227098),(314,4259572931169114665),(316,50689580),(317,13449243297347103),(318,34274623121),(319,26199333828127),(320,605617816702002612953102),(321,17551298748049),(322,22967089928718),(323,16312332278928),(324,4313721689099290764),(326,4512335741351465),(327,17551030304401),(331,22076165221935),(333,9023440706394160),(334,187175),(337,310076303416028462630578188),(341,1182846661761867471386),(342,66415148),(344,8914863407519773),(345,1182846134201909272623),(346,32132126375),(347,8281678651395204),(350,17693037657743),(353,8951010391049870),(355,6836922120737924),(357,7297003184537238),(358,4473854443150862),(374,4472889954560538),(376,51304504891),(379,605636479971803279432204),(388,2356506266303645702303),(389,17212682104501),(391,33605645983),(392,17418698454711),(393,12806297577106),(394,2310319816176327197),(395,2310245324263545373),(403,1071571583011858967060),(406,13768098632244),(411,32931145365),(415,23129574037),(421,28639844517),(424,21311373730854),(426,2310249451334429209),(429,26267916730927),(430,1182847720594383059473),(432,34291942075),(433,34291155639),(451,21586252686378),(452,26267918565943),(453,4402521614085685),(456,2309930455118664212),(457,25954172462),(459,15586327593),(463,8605794599444),(484,6556823548625471),(489,1681793287073035730448),(501,6556823548657215),(502,2365585662922591349296),(511,8813160983069),(530,3266738744379068432),(541,17488622747793),(543,5781708623909),(545,34017225417),(546,7614489037970058),(547,32809265869),(548,14872049166469),(551,4114897349886708361),(553,31865277069),(556,8810073975325),(559,28501960856),(560,15833181032070),(570,6132545448337944),(573,29046938245),(582,16108059989642),(585,14539958832102417),(589,25814925356),(590,11688643994617868),(592,2632502609590212401676),(593,25924455426093),(595,78465),(597,33885102733),(606,11757088458443790),(608,7444458926201937422),(609,4312844351709197450),(612,8984613942538896),(615,32130567823),(617,54345361),(618,45666839060),(641,11970670340647492),(642,11969020128410137),(643,11970670340647444),(644,217969),(646,34013014676),(648,16796194261652),(651,50499479656),(655,3811562971044052508237),(657,11839114910345),(658,7588219999861902358),(675,4512205423815227),(679,3843905729190507153),(682,4546042857131371536),(686,2310320026772347457),(690,50496307753),(704,67215049),(708,67215513),(709,2309720447592456206),(712,17350253713588),(713,51035544117),(716,16867335973044),(717,8737996962830),(718,8881056112503360),(722,4511031954267665),(723,33887185059),(727,67211921),(729,14664681465993),(744,2189492521446105198677),(746,16042699105430),(747,2092772303347927060),(752,28642218644),(757,17626478006984),(760,61182120),(761,103057),(762,17482177903692),(765,31871313050),(768,16451657373322),(769,6633810855836277265),(770,51304528494),(771,4512340975054361),(773,13080230441617),(781,8744173077021),(783,8425379147635884),(784,33885100204),(785,16868142848172),(786,33885100173),(794,12964290084491793),(797,23450554263660),(799,34154060974),(800,67214025),(802,33878804121),(816,14663056392220),(821,4583128694715855381),(831,4638616728295019148),(834,13238136806599193),(835,34008299167),(836,33887201460),(839,13766460989980),(846,17556679805063),(847,12956659805870609),(848,8812901214788),(850,8142461598002838),(853,14113302413336),(854,4475572839027760),(856,66945695),(858,3876132839778857),(861,25807847452),(864,13378874295999005),(873,38044191),(874,25953123982),(876,31863177915),(877,26130613856364),(882,4512200185372177),(889,13449243308649582),(892,13449243307596862),(893,17546996429457),(897,4512340982658607),(899,34291932831),(902,17486880005263),(921,2309648360585321998),(922,5282237079677338658),(923,195407),(924,221977),(927,217873),(928,219921),(929,219929),(932,213789),(935,221981),(936,109264),(938,605636479969877387927057),(947,6766277557256208),(949,5390323470734230562),(952,217903),(953,24474890305),(955,213813),(956,215861),(957,33611420826),(958,222005),(959,211767),(960,4061845017631),(961,215863),(962,4061845011982),(963,8881124822808640),(964,211771),(965,3680998913750351389),(966,12047289496209),(968,17482160576577),(973,222017),(974,4511719948040729),(977,7444245549811274778),(979,213837),(980,217933),(981,219981),(982,211791),(984,217935),(985,51159263773),(987,17078462996),(988,27564998684),(989,548792224456107522533388),(990,219989),(992,6767858218455068),(993,13214578671640),(994,7516303143849202714),(995,13238136798735925),(996,215929),(997,17626478009534),(999,34288006815),(1000,25809665553),(1003,3811454284453059009050),(1004,3681492463625991198),(1005,2624001886067233141780),(1010,1182577010523712033833),(1011,4511585871626793),(1012,29046936197),(1020,34426680991),(1021,16313948932745),(1024,3510866666514041313860),(1026,17078463005),(1027,11759150178277958),(1037,11840994181676),(1040,61971139),(1041,31869743317),(1043,25140474510),(1048,13413229596289556),(1054,51207214),(1057,2254039801739206746124),(1059,66431681),(1068,25140472974),(1077,2180467728832252893713),(1083,8605794581017),(1086,1182883746090051201562),(1091,4512343402786878),(1093,8949621073919516),(1096,4477016615448117),(1097,13449173369913918),(1116,13484427681523804),(1127,17414266386079),(1132,1182846663138949232154),(1147,34291938975),(1150,1182847721148986210392),(1159,34013021848),(1169,4512200985950745),(1188,4512200985950740),(1202,25855736457781),(1227,8881054492453392),(1231,34007774879),(1233,4477016614663709),(1235,6131986694953485),(1238,15833585258121),(1239,11976672566300),(1256,8986886527348374),(1264,8881054496123422),(1280,14183645126737),(1281,13763239755292),(1282,13217269096497),(1285,66976457),(1288,17205419656858),(1290,2310318583126450193),(1291,12956659806654993),(1320,25855734098485),(1326,4511720895965716),(1327,17488607773200),(1330,45154860),(1335,4512204081637943),(1404,3500503712831706249),(1411,32801311),(1412,3627662030991076373),(1490,32805055129),(1548,6039335844072684591),(1549,196473),(1550,10911423888386582),(1553,1182846734195692697114),(1554,213819),(1555,13378874296023125),(1574,34291938991),(1577,14045660893772),(1587,3771846210603000457),(1590,66429121),(1592,25543127694),(1601,25855736473688),(1605,7445551224578154575),(1611,26268053304879),(1613,14321218820165),(1614,5119328135284793865),(1615,2310249451334429213),(1668,12531123907636),(1669,13378874565253212),(1753,917894696594267584400516),(1786,965081593399941067456016),(1788,8317833030228625),(1793,26887639580),(1795,26488166565),(1796,2142998694447963725353),(1798,1755617073034107052073),(1805,15969948357265),(1807,2179892115261703333900),(1824,17626477194911),(1839,34013014681),(1842,4257600132967848465),(1844,15833180768905),(1856,3680295226305165848),(1862,8812545211717803),(1864,8986473402285722),(1868,4512343808587864),(1871,64072388),(1873,15969948344968),(1874,34274623129),(1878,19494896159),(1881,33876670492),(1886,34157461657),(1891,1968078747561822850180),(1894,13449243307570735),(1898,10002063475094548),(1906,26130613856301),(1907,25855735950421),(1913,16933632445590),(1920,2310319543990647822),(1921,16173281397397),(1922,3429079850614860420),(1923,1995713540420252805265),(1924,25855733558809),(1925,10844765995952660),(1926,8706509853774489),(1927,1021999240034153128345233),(1930,9861875204631560),(1931,25543124622),(1933,17626474052795),(1936,4294124750029279886),(1938,213845),(1939,11267810087174718),(1940,27836910734),(1941,33073499286),(1942,13766485398046),(1943,193345),(1945,13378874294433309),(1946,27432946341),(1950,51304497723),(1952,7085755747341444),(1953,25817606169),(1955,2180467728832252893725),(1957,32932193941),(1958,34291938999),(1959,8883120926714004),(1961,8879681051909803),(1962,8810547236905101),(1964,14041897835146),(1965,34426681015),(1966,25543126155),(1967,25550470809),(1968,13378874565257308),(1969,26268053306427),(1973,26268053304887),(1975,917765533356060573241478),(1976,25550483103),(1977,49114783),(1978,215893),(1979,25144671897),(1980,213885),(1981,31192879752),(1984,8986886527348377),(1985,211839),(1987,21380014731),(1988,25549422234),(1989,25952075418),(1990,13378874294450235),(1991,32805857988),(1992,32805067465),(1994,17556546614943),(1995,9024755788758678),(1999,4512334934206998),(2000,56728209),(2001,25953123990),(2004,25855726218793),(2006,66976472),(2007,34274623126),(2008,23381421603353),(2009,13378874288155195),(2011,66433217),(2012,2201912642604132895),(2013,34291942071),(2014,24607800977),(2015,13378874288141877),(2016,195449),(2017,2337934901938287379618),(2018,17208109275802),(2019,13081841052814),(2020,105161),(2021,66421401),(2022,4512205421951513),(2023,26199317576752),(2024,55937172),(2026,17556546614959),(2027,45656336925),(2030,11761417921008710),(2031,66976409),(2032,34288004767),(2033,2310320026237037085),(2034,23932512403),(2035,17343126793881),(2036,131225),(2037,4620604868639412389),(2038,3897877869583739016),(2040,2310002200805417008),(2041,7261191864614940),(2042,13833995626641),(2044,25924439669808),(2045,26268053337150),(2046,22007429495849),(2049,24607800974),(2050,25855733575735),(2051,26336756530224),(2053,25543128217),(2054,7158248532509),(2055,106185),(2056,2143558378454864438410),(2057,55941777),(2058,34291936927),(2059,25144671886),(2060,25144671889),(2061,16245768166028),(2062,5984586550283639364),(2063,6169173083887752),(2064,131273),(2065,16930540701334),(2067,4582425151189889678),(2069,13449243309407287),(2070,51304528446),(2071,11759150178277902),(2072,22962928639519),(2073,66976469),(2075,2309930452430384687),(2076,7188076605747213),(2077,6633810992469925393),(2078,8878850630236176),(2079,13449243307572271),(2080,14645509674278960),(2085,8744164669977),(2087,34415681225),(2089,16249392306884),(2090,16245767606917),(2092,7468993781979661),(2094,9024747865200287),(2096,7049264363806857),(2097,17626476148383),(2098,51304528463),(2099,7047339143139972),(2101,34273574554),(2102,28641145477),(2103,605636479971939107771462),(2104,17626208786613),(2105,4511724119042580),(2106,2310319543990651966),(2107,28506665049),(2111,917894696594268122326148),(2113,3811453721503374023194),(2116,14866129954951),(2117,16383207118025),(2118,17556546616507),(2122,8878438315229745),(2123,16864779538629),(2124,33887211188),(2125,16245364168773),(2126,7444350964144305695),(2127,8810965062721677),(2128,196429),(2129,605617924788393936975391),(2130,21379972623),(2131,17341499861008),(2133,4512334934207001),(2134,2310249176994182709),(2135,28398357083703),(2137,15241159205464076),(2138,8881050727246360),(2139,10915890654374422),(2141,4512334934207005),(2142,17479214624280),(2146,12006684053792860),(2147,13218336768052),(2149,10911423888386585),(2150,17479212527120),(2152,4512340982658591),(2155,8177095005000337),(2157,8949633556180527),(2158,25855733551641),(2160,25953123993),(2161,34139074076),(2162,34409627278),(2163,17488617732215),(2164,13378874284209709),(2166,25146241683),(2168,14250881662618),(2169,13378874296023117),(2170,26130613836347),(2171,67213969),(2172,34291969217),(2173,66945723),(2174,5849088813597),(2175,2310249180220667992),(2178,13286388870289),(2180,8597867883039),(2181,25855730413081),(2183,67214993),(2184,49888915),(2185,32945055924),(2187,25550470798),(2190,4512343405943896),(2192,8599858832289938),(2193,8599858832303768),(2194,8881123489834648),(2195,16796187963538),(2196,109249),(2198,6019629290723229201),(2199,7190416852022285),(2200,17478944357428),(2201,8388131031955086),(2202,9024750554281647),(2203,8880504743975476),(2204,13766481484425),(2205,51304526958),(2206,29046950533),(2209,4546183178677152280),(2210,12527379213848),(2211,131285),(2212,9997659120350228),(2213,14592727393421),(2215,22962928639502),(2216,3501489495471623300),(2217,11422418973),(2218,25951824024),(2219,12390349482628),(2220,10915891057019926),(2221,34416467661),(2222,12529520897052),(2225,984109663875323186975876),(2226,53818001),(2229,12530342776457),(2230,15828877659785),(2231,12530342776463),(2234,8668436843809942),(2235,4582422533382356509),(2240,19661703626254),(2241,28628561029),(2242,8949346196026908),(2243,27967176334),(2244,14657687664664),(2245,4511719954344473),(2247,22007429495853),(2249,14381718452240),(2250,10947106513543),(2252,3627662030991076500),(2256,17480564665920),(2257,33887213268),(2260,23129522737),(2264,2310249041696685104),(2265,13766481728016),(2267,2309507692089341487),(2268,51170568296),(2270,16108462350986),(2273,34291942063),(2275,17626476151483),(2276,26268053304863),(2278,33887213236),(2279,7261744984531480),(2281,8315625251559953),(2282,7614489052653700),(2283,14664681465988),(2284,4512338429635097),(2285,4512338827563551),(2286,26276509318715),(2287,8951423231916661),(2288,17483789331606),(2289,4403832714706348052),(2293,4511585878986832),(2295,34157472448),(2296,55942801),(2298,55896645),(2299,27836125711),(2300,310076377491657696407221791),(2303,11687544079538705),(2304,2365439574105761536529),(2305,17479221964340),(2306,11694763786934796),(2308,13218345201801),(2309,64072340),(2313,11757019469455886),(2314,7498501984290627601),(2315,50499479593),(2316,4512335741351469),(2318,16797428265),(2319,34288006839),(2320,13769709244992),(2322,14539958832373262),(2323,27554494488),(2324,55939729),(2325,56729293),(2328,25855735933495),(2329,13273321178183739),(2332,1182846240720054148622),(2337,13766481745545),(2338,17336652545564),(2341,34426678943),(2342,605617924223379307260442),(2343,5660923447027194394)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s29262,get4 s29262 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s29262 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x250461338b9429163ce4291c456f38f8a8d132cade53744bb38a8ab90b2cd7e7dc42b71ee90f9075c4ca07541ef38f9f65043ca821aa408b0a594b9002e28e387882a002808a91481aa603800a20aa28e387808a06aa4525ee810e002802220aa28e387808a06aa4521f2878a1c5979a1bb974a7968cda087410f002882a8a38e1e02281aa91482a5022c00a00883a62aa838e4c092ea1e287160e892e20ad858e1cb80371bb92d5002c0222a2882a00d82ee8c1800a809a4528ea82b21dd400b00883a600d82ee8c18c8a8a38e1e20a8e5a043808a4f19096424909a4f893a634c85a61e2a12a4e088363c98f2a3bf8f123a48eee0029612503408b00d8c8a20aa28e396810e00883a60bba3063878ea226d8aee0229f9280781ee4eb93ba4ef938a0cc8c1a46c8ce62898a3a87f41ef2bb81ee0cc8d7e1e28716419939a4e785a687a82ca4d941ef41b93d64e385a63068ce620184ba4db408b00d8c8a20aa28e396810e00883a64ed93d24e5878a1c540370e8808a00da452564408b20aa28e00d8e5a91480220e8953a0e88aee3a889d2007a452809a28e38789b62a28d32555833235f878a0228f92561958a23fa1ea46c88264018a263ca8fae7938d65022c78a3cb901220d9ffa0d185ae43394fa1f794ad00dc3a61928ee600883a68a38e1e3a889b620a8aee39683a249f927a40f878a4a19f9280780864a2928e16988fe23a8826184402315b8036022a28e3a88a8a27a882a809a4522748e5a3688d4690f88027c081ee2ed88c20088c021cc8ad515bc0367b983a61a080360229ee60e9a28e3878ea226d882a583858e396a43e31386e23f392d50add2965839265022e28e38780367b9808a914882a06a82a70e89489022c0367b983a615b80367b983a658382b500dc82a02282a622888ae914803660348af0e98681228c08a0a9a28e387882a22881aa01c48a30e9856f4c083864a5408b02288ae8f883a60a988a20bca4525838aee3a889b627e9802601979a30688fe3398b2690e901a4048f563bc893e24c835a056856d22bc3a62bb82a602288a220aa28e396960e3878ea226d87a62aa8d32306858e084a1fe401901a4048a2a3d68f563e492f22b28a2e80792d62f192fa23f900e24c8c4e31688724b79e1a7ea48a3583889f8b29f924bc458f3368ce65d292e1022c2a658380890adc3a249942a78a3882a163a28e27a882a0a9889639642a78a38ea22a2a4562768e5a0ad82a51d0cbd262b42a736883427b982a67d7880e0dea24a0bf81361d042f319e9749043c2b27e8a28e3a88a8a27a82ee01ba30623586ee043802a0bc809a222ce0206f42a727a88967b982a504cc132222488f2f086927c845ab4f985aa67242fb0be9a0a1e39b1d201c78a1e6936d1f2c38e5f547a70e392f51a5c6960e3879a4b746971e992e519ac38e520466770386950adc60e203834236889ea0ad9f8a0a987c9186c89e7e8458f7528e590ecc66619aa4150adc9ea0d08da22b5890e244880e508861e2a282b616380427e380ae7958d3a341888d0a9c8060d08da218794222019eee0d08a8a27a8da20ec8ad60ad8912163a0fe0a98619226c94a74f48970d09d21186c61a7f243b389283b121fc9ba23f912685089310ecc80a7a983b10adc2b6224487b27a8c82220a0da2758cfe04ca2c5205c4162058d461b286d28918cce7a59e9d0a0c2a20a0486f2f19c3521ac81a0c08be67f0899e0df485f0bd885b2048421211c8f689e8525023c2ee7c3808d210c2ee783483b8a382c120cc1ce80148273068f4e7bc89321fde3ea08447eb4c6a1764c447e317a9edd1f7c81e1779e1d10acaee10a44bb16ba36106cd5f206c42af0ab88910d2c34a01084ba0ec430727a83051f2c02678b456f21f8651073c2a20ab81cd0bec7aa0be41c70bb9f0e0d08d9a071a32a2b5856e246457f0f083c615f47bf68e9e6669f47732fd8c39101c3a210146bf1b586ee208a04e88881ba092824e8b786be0ef9c191cec1ba1afc2ee7c389a600786bd1cdc67601b46ff2bca1051b9d8ce2c146bf57c80420aa806d1a9c6a66a5878e66c46a71e6878a67241c7071904d14bc7aa38d85ae14b46870e8927d10cc9c2314892610c452f14b88351a0c38e4c046632979e51197c3a64a6464b0e89295191c39e50c46430e983a24a642fb1e599c50afc9da6fc41df2049f11018c9fa52795a239089a680c8c1a56b8c7e54289ba31685ae91c8cba0658fc656590b207789de0be9d0601882bd18ee18a283463319883ad184cf2a20d460f206875218445f317a870116dc9ca80d45a72078112888801e123411320781120798a720df458b2958a5a7cb455f1579f29160c80e78d4573831855f2038a727e3454320383421d0453f16b85c25c944a3128858114cd3ae1e39369145c81e10844070e9840512ac3a20e99295101c38e49943ff2069ee10dacc1a32d41df7bc8f4e30682122809001074c1d20778041041ca9a206a0d67f098e22f98ac62679f01) (ReplayFast.packedGroup 6 0x59d1639687760ff86f9038c00a38c8d2a01080b102ed432866873d01ac00a02c40432b8829a52e400b0e383a602e8042075800a01a9cbe03881220cc81b22f9939a2ba8ea280789b6138939d06cc06a0029cbe01083a65e681b2269939506cc06a0029cbe0e980ba0108ea226d81d603881220cc9a562ba84e269641234e38be668a40e372fa2ca7e4939502ec00a01a9cbe01080ba2f99fd239283a64ea40bb010800a01a9cbe7f48e4a69940430e3812234a8e3201a83a602ea0da2f986b601083320ad9e7a1e5903a3a89f928078f3626d801e20d85c203886e24c3905e21792d5038c3324ee84e64ef40430488d2a38c86b601a80ba2f9a0da0e981d60029cbe20a90724ba906e4db82ee1088ea27e4a01e20489b64f593da4eba33223f82a207388260dc87ea0cf80e201040bb0e9812234a8e3201a86b606c80ba0cc82b679e879640e8f3620d85c20ab97ba1b897350abcea226d82ee8c1a3ae0aba3e21619f7a1b89859161c3326ac84e66ad42af4ed908241f88324dd40bb06c83a607597d60488d2a38c86b637881d6002806a72f82ee8c1a3ae0a893d28f883f602e9f7a66e40bb34a8e321ad8de220a82ae305878620a8de234a8e321ad82ae07082ee7c3a3064739af66be804283a86f622a80b90abc8224628a9d09dd07241b84224db41b30488d2a38c86b60e981d601a800a8b282ae1e981b20cc82b622782ee4ed907e216937506ce2ca4f441230e381d601a800a2a283a606c8be609d8e462f9a0da72f9fd20bb8e4a3a8a01e4f990a242989b650981221b893362f4a36e2169385048d0a642893e60bb882a8cc93ca0a8811a182878a048825307383720cf9e8201080ba1bd412350993862088c7e04841b30e9800a01a825206c9fbe60441b301a800a7f48e4a06c89a650441b301a8ea226d800a7f48e4a39181d627881b27de86e26c19b7267c98b20a0cbd28db41b301a82ee3a889e27c3801e8c1a3ae0a882860029fd23928f222ba81d672f882a0a08f1a0708c160ca878606c8ef248b9b066af98ce0109e161bd8cda177841a00841b30078e463cb8e9620d835e164814a16181b10a0c01e20a882248b8a9d094c3a609442777d69305094c00a01aa2ca7f48e4a50441d70e38e4609d8d2a1ad806a19782f62a289ea2198d4a00288862f9a0da0e982821888252366905641692de21e92f607592fa23f89ba20588272f48825219c38e09d83a601a865e094889e3a888668f892f1219c9b61b89e5a60198025cd88fe209c5c235646b716b86b61eaa00d1e9ca8a219801e4109f1e373a2b509dc3a6197800a094838e7a68275075c9ce2d48c66075465f0e3865d1a0d2e22f99799197c06a0948e460e9865e2278d2a2a286822f9a01e1e992e64be8aea1e8a0ea4498a2a40b903a3e48f363578d6620d8cda3299f1e21c887d1a0c06a09483a6197889e1a097ba8f88d2a39187a2600980683a91262908a2a40b903a3e48f063cd8d5e359a2b220d8cda796840216480f6008468309483a64bc465f0028a8a7d683a609482774c18be660442530028d9a01a8a8a27a8d0e7f482ee0d09ee67af904e752a3062b58ea20db813a02b891a2528dd27c740af27a8b2e2d18b3e3538a7602b935a763406b0e8800a01a8d0209482760e383a63a889b61978682101948252389d20cc8aea13894911a0c00a01a8d0209483a61978ea226d82762098be6807928a49f86824a34827002806a3408ea209483a619789b609d928626995865558682562465f2a29f227d0928514bcf5224e4277002875601a4253002a0660e9929a2f9959501ac25201a8be6101406b0e882522f9806a09d852e19783a63a8a01e4a2927e4a389b61a0caea209452f819800909dce460948be601a800a09d865e34a83a68079ee64a2928e49e87a214b9e0249c819680b42530e8825109dce4a08b4253094838e522425301a82522698ea226d8276561958a2ba868255588270cc84e11a0e0327b994f614b953909dc00a2a29f5a56542530e9928501ac00a4878a8a27a868232089d62218bc27c8888233f8012094801a33e8dce25788f6010890e09d80691a0c3a680983a24a1408780a86f901acb5222e8baa23840232a29f1e08a9e6a2de849d002c82a002a28e387802201a8e5a0218be606a810660340878a3882a396806a00282f68c18c8a00883a6425868201cc2f6150881a108406b008a28e387800a20a8e5a02181aa01c8d462a289ea0c0886a29d4023002802220a9fce01a48171b892d501ad60e01a80861f7cbe60a94087101806b8a3800a2a289ea20a830201a8e5a21a93a101ac00a0c0a28e3a880222a289ea20a8e5a835881a3519fc201a833e0ce837e8118a7626389e202b9e8207c80862058705163c9ba163456f2b7856d12ecae612e42cb1ed82c90adcd8a0ad47cb2af8985150c10626441ef2b781ed0ddcda215041eb1d98375060ce4a060404b01281e908fc23e29147172b88a091aac03e5b642af2a482ad192cae6)) (q (ReplayFast.packedGroup 6 0x14593c60aa86ee0e08d321e293328d982ae359404f03a808e00d80ba01382760588106075416302e803602380ea01381625ea97861e497ca16b8e4605c416303a894e2f989a603aa2ca023803601a8a7e02e9b020589a621bb9b626db98ae26e8281058c16266b98621e282fb7d482af7979ff909dc82a60b9a7e68282fa39686ee16b8b121af98c9013c0ba0e9803602380ea4e994324f893024e0a12a1e3854239193c620d8f263cb8efe3e4804e1bb933103ac0ea00d82730e88be656440eb00d84a9023c38e02380360e9806a29f80ba09c80ea7bb930260b97aa5f2a2ca141981a60889ba0488d323918bd21709fe2308875206340eb02e8036023827239180e909cdee6075c6d65ea40eb02380360e980ba20a80ea75297aa5e197ca1e685ae05cc8363c98f2e3bf8f9201381231bb974103ad43260b925a69f82ae813408f0e380360e9882a0e895ba4a5949a3e79f5e80c9ee6269880e1478e463138a6e54195aa88b959e16b81962c5959221b870100dc38e00d40637bc81ed00dce3e01a83a629f80ba00d80620238a9a03a82f604881d6155a2ca1b88e3e1b5850690f979e5ca97a23138c1a26e88fe3f2412320a9d4a7f340eb38f80ba03aa2ca37d84fa34c84ca15b8fb23068c1e5e787525d540eb38f80ba03a92e64b88d32132856e4ba8c1e1d492d903ac52a38f8ce229f881e75280ea04881ee4048f928028aca0ff9389048ca9a8058b062b398e20bb8e3e4eb938e09d8d3213286ee0aa83823508c1201b89e221ca27225a408f018803601a83a233883a602e81220239f7a51e842a38f86d21d4946e51c89462b2408f38f882a49d808e1b4927e09c9269048ce3e048817251f8d321328d4230488723068c1e52382be51c4173207a032070a30e277853e54e412338f927649e836a1d484ca307926d018c062039c82a75e40e330684c9018c03601a83a20e9929a038a0327de812100dce3e01a83a602e806200d80e605c8a9a15082f614c855715592920a186d60c980fa5e645571b5979114cc06a0e9806200d80e605c854202e81d71b592e105cc06a0e9806200d80e60e88ce202e81d605c947a10ad48207b90123e48aca1b4946d05ccd460e88e3e3388ae229f830220689a6811801e835a4960df81ae2b18ace2f9886a0658a762bf817253d9586163958905cc1722588ba225941d735183a238f8ce249d926649c927e0c0881a1e3842a18186ca06cc6d211040e738f8ce229f80ba06c81d68b280e61e484fa0998d3215b85ae5dc40e78b28a9a2b880ba26980e638f8ce220a85324a4821e0a18bd27fa88421bb987914cd9966a29a866838c5a26e8c1a1bba3d62f49871039c9a6007a2ca38f8ce229f8d32132a0e615b828601b80e614c826616b8c1a66f45331e1879a06b8c1a46541d706c8ce202e81d614c938a1cb83ff1bb9315075ce3e3388a7e34c8806099856e16b936d06cc3a20da81d619a81b251f41d70e881d616b83fd075c1d653a453f34c856e55543ff26983a238f8ce22b88a7e27983fe54c94ea550833207b878e1558af240694c26118f7a46c88fa281858654f43ff38f8ce229f8d32099856e1e694ed0dad27a06c927d00dc06201a83a233883a62b880ba00d836a75286d64b8a2ca1b8979e5ca82127e08ac90dae43e3138e3e3388a7e20a808e7b9947616b83fe52382124069012405948a3de8f9228489de2818aca0da887251b8bc686b43ff7b99f92522408f49d860e49940370e880ba0239d4a00da2ca13e83fe16886ee14f45a316b976913ecce25ef978e08490123e48aca1bb972d0ffce3e3388a7e13282661e68c1a5df403702e83a20239d4a38f8ce229f92de4b986964b882661688035023ce3e3388a7e02384fa51d947e1e6a06d023d27a49c879a23a8265018c3a601a80ba018808e16a85de0ff806a02e86224068f7a26a82861b59fea699462338f8ce21b587bd177c6d64ea45ab018806a0e88ce20e98ae229f89e64a680e2542956a269833235f81ee1e395ae401901a2bc8f121bf8f463dea49e3c888fa28194e2161c9da05d9935023ce3e3388ae229f80ba20a81221a988222a6858634c8266839856e16a82865f991e2479a22202345874f297ce68891be813a2221ce406320a8e5a7f4882a396806a0e883a64a6a1ee01843ff1b597ad0abe1da1ce42677fca009075d4ee06ccd3215b41230e8a17a15b9569038c3a252740bb0e3800a0e980e239180b222c80422f48d3202e83a20488d327ef81b22f998b21b89abd06ce19a1b89335048c122527941652241230488be654ea02a5654123099a02a4a640bb038800a02c9fae7ba9012391804234c88b22f4829a0e9812202e81b28b281d61b897422c99739075d7ca2c997bd06cd2d61b892e502ec63620a80ba1dd9ee675288766af40bb18d882a1dd9ee675280b9048c6360028d1202c8e4633b829a20a801674587061be87761e08e5a2009cfe048840617a882e73d412320a8e4618d800a34480b233b829a) (ReplayFast.packedGroup 6 0xbec7ee88895ba553956a54b8aee0cc8d7e182a17a010806a856803e4018a328938efe3c486ae565a1328e6871e100a01e31c84a10aec1221dd42af00291c646ba17646842ab2bb9ec10a9c00a0a94123048874a75e423740682863d5a40a7e841231d2800a560953634d951601080d38f7957900ec0d200e86de75e40eb6bc800a6d5806a4068f7a7eba3de6d4403b03a800a00e951651e94e6544952e54a9f161f0833a0be82aa061403b03a82360489f160c087e60cf833a0df827200e95665418d8a1f0842a7fd42ab336a24e00f403b2bb8ce67b090064069f063de8c0a7eb803e2a282ba3a8a24e00ea39a1338c5653b85e221394fe27281d280783d6211427356e956a339806a4048f9290b86da52d4237002955255f94f20e0958103ac00a08d9ee603a86de5e540eb1b79ee600297765ff800a7b980ea5fe423708d9ee651e42377b98123526949e51d80eb2bb8ce67b090067c18c5630240d303a82aa08d80d20ab87d604897ca0da97a9048c12209c436b85d836a5f842af60b97ce5e297ae5f98aee86d83320ab40d30e98d2a03483fe68799766839d9a40a9ef287a9a110ffcd2a0ff9a9266b9d9a10ad02a79284078949fae00f43ff2bb8ce67b090064049f063e48c0a90b8c561bc9851034c3b611883fe663a25200f8a7e03486f261a43ff0618ce20e343b734a83a10e9c3a66a59a226b68ce601a90123e4a42e1bc987d0e9c3a669f9a3a35f8aee34ca25200fa3be29f929247e82866998bd201b810261b43a734c83a3010838f894803d08dc0ea08d42b751f949e51ea17652042370ad823654c94ea543954a0e0c7c20dacce606142370da951254a82365479f92546436b85da28655994ee1f381850bed5124d195290add5ba542954e55a952e2bb83321ec82af339a4990aadd7a09d42a75ed97d25ffa1765e5428366699b60ad997d09dc00a554951654da17656040eb1d280e9048df92048977a1f397b909ccaee35ca05a061902a3399ef2879979d048df926038186339979903ac0ea0489ebe1e1a3de002a3422ce81720619b4e0109a4d061caee10b4173002a34269480426d4416360ca29d049cc1a55c40eb00297b65dd97fa5ff80ea5e54123002957e54594f254d958203acaee33987ce45ca055039c3022068d468ba40d334aa07e60d9f51031c32a0d740bb0318bd9023cd9212b871901acaee7df400b0e3800900dcae22ba829d002c06a02380ba00d83a61a086ee02380ea01a8be602e80360e9868279697361b5808e2a68b0603a89d226d800a02c8a7e01a803617080e603497c103ac06a00d808e0e980ba1a086ee02e806a00d808e0e986824b580e61b592e5039c06a1e8800a02c8a7e075408f023806a00d87dd023c06a10180372bd80ba002808e2a68b0602c89e62b880360398be6269a2ca03a83323629e7a1e5902a6128f8a0ed871a2188bee0499e7a40e8f3640b8f921e58a7e34a8e3235986b6641a31e2f38bca04840eb26d9a2a6be9af61bb88fe2099885039c0ba0238a9a2c189b600280b200d83a603a852a2b88a7e2798e322bd80e60cc8d8a79e8796443902a40b903a2f38bca6128f8a3e48f360ed871a2188bee04999068c781233378ed612c40e72a68b0626d938e4f4a01e7e486ee4f693d6039931903aca7e03a8d8a1e58d2a38c86b644393662f4884903ad38e4db87aa05e86ee4c640e723f882500dc0360238d2a38c80ba7af904e1e181960398be6269a2ca1d59a567809a59039c82a00280ba02382ee7b9904e7bb83a62a680b27af8786039819629f8b0626d80ea8079f921bb812205e85c22f480d24de41234ca8b364c940eb20a800a02e808e0bb9ee64139eee0e98a9a7af87860398b0626d937605e86ee4c840e74e5a01e061a331023c00a02c8ae20e983a202380e62f9955679e903a3cd879602e951a38c80368c78559039d28649f8a968079f920cc8b064a3840a4a2408f0e883a600d80ba0238be61d59519023c75649d406b01a808e00d9fbe2f9800a02c8a7e02e9a661bb875662c9b061b59abe1e281d5023c06a00d808e0398e4a2d782a5023c06a00d80ba2f980ea0238e4a3659c82383a1ee2c389b60e8958654e951a53d82ce15640eb01a80362f980e647b83a255540e701a808f2f983a2565406b00d806a0239fbe0e980ea03983a200d8e0e49940eb00da02a10140e703a83a600280b200d80ba0e88a7e3658e4a20a927223a927649e878e39182663368dde1da850e4a1818e0398c8281c40eb0e98685039dc9219d88a61f6408f01a80ba002864202c8a7e0e993e64ea86d64f2878a07586ee4cd406b00d80ba0e9806a7ef87564ea406b0e883a600d840647b9299013ca7e338863900dc04e00d8de2039404f013827212a804f00d800a30d80b100dc38e03a808e00d806a02e882a013816205c97aa5f881221b597c9048ca7e1e28122075ce460be417337d9d79058c06a29f83a600d80ea013808e02e93a650c909e42593e24c082ee1b58e46))) (q (q (ReplayFast.packedGroup 6 0x7929eea3f990123e38b266b2433f86680410bec38a00642d304a95ba538a25200f846e4a4874a55a412b04a800a0aec1aa0e2939104ac00a0238e5a04a8aee8a380b20a6804d0ade28e02c412b06a81290abcc5214242a70e293b104ec00a04a408f00281aa8bb401b04e801a00ec766063401b00e800a006a18e002808d006c13a0068039089cae22799e4a3e2871623ea135006c01a078800a2f997e9006c2260029e867b9801a2698be68099b320029b222ba9ade0cc82826c9401b00289360c29e867b98a8a27a830200282a6352801a0e793ee4ff93ce2ba83320a0a01e4fc401b221921e30c8bc27c882ae0069f850abc882275a0a50a9c00a0e793e9089c0b20898be6076800a6cc422707682250a0c9ba13842773158c5267542733a8822a2c7a379089c00a0e793fd078c00a069c39e4bb415f002839e4f3413b00e813a05781a65ea82265eb41a70a2815e0c2a2520058d124f082d1057c1a60789a7e0579ee67c59a360caa25200f8ae26988a967e4a01e2c19a6e1029a71094e4067e641e32bb81a60789ee6894803e0a3804e4a49a39078c1a607842272bba25200f828e01341e39019f9a0e341a706982262f981e2191413712d8135089db7e078e25200f81db34a8f39074e1ce0e841a70a2830a894803e0058d1233c82d1058c30a8aa413b00e813a00297965fea0965ff413b7a19ee61dd408f0e7939100ec03a063800a0589f96023813a5ff817a7e5800a5f483322a68b0626d97ea8079f925fc84e65fb417b1d6818d04ec18e1d6809602c818e1d69f960318ae22a68b0626d9f9600287fe689833268fa01e7e49a461389a41031c00a0789a51025c2ee8c19f9600280d6031809604e817a85d81d105edaa28079a99031c2ee8c18a9a2c189b6002817a0319a2668f83327e484e6690417b25c801e3149f7a801885e065907626086e23f0942e45b40c725c801e3148d2a0bba3062a68b0626d800a0ab84221e18df240a8e9205e9ade0318be64f3417b002833285d9a9a7e484e66a740c70bb800a6b79f928cc9ae20a181ce2ba8152031837104ec812801a22207981da00791fe6d940d70bba306002921648680d26cca3320a88251023df962a6818e002808e5dd97fe1d697d20a987c22c186e226d817a5cc408f063875a02e808e02c9f960028d2a04e9f9600280d6069992e40a9e4a7eb81d3691a01e68f41a70028095035ca9a2c1800a069992e035902a7929fae69089d668f41a734a800a0109a25023c18e1d680ba0bba3062a68b0626d9f960028226023907a46399b60cc81a667589a6807a4564dc99d28eb8aea05482860a8835e0748e8e6389f068ee41a731485e240c8a12673a4521b8937250b9855023c2ee8c18a9a2c189b67e58dae002808e02583321f0992e05e902a3a481a6807a4566c8a3ae2ba82860d789a605493e9069c6e262540976b9a01e6b7408f2a68b0626d800a023a2ca2f99ade0359b21023cc561a6800a09c833236287c264b80d640a90326128ee2284808e02593ea7e493ed025c17a31585b206983f281d843215280962f38c2a14e841109cd3ce6b785b20699f921b89ae26208bd22c542270bba3062a68b06002a04e208a3c20ab8196386a0168889eba2a7832a1bd81d207c8282026a1120a182266919aa285d9ae5089cc5634a89b600289823a3822636287c20359c2a09c93ee27593e909cceaa2a89939089da826b787ce7e48b366b840bb7e5800a69480ba02c81e305c9fae33b9e4a3f9a42e1b898a102edf9600299e22a68b060bb89ea8c181e26cca01e352a4521b88c7e6d293fe17f98a202e8c5a16c8bd276941e36bc921a4859a5267882ee81388226ab8e1a88887b218286260749dc63169b4904ec04265f40af7b9904e0d08d9a1879ebe2a68b060bb9f96002817227aa30611e836e04e80ae24689d66cc41631d981620029516560948634a875a09d81e20109579078c8122a28b0a8888dd2890416300281621d99485058c76600294f2545958234a806a5548d8a1f09d9a40a9e4a7eb957a55ba01e9149f9255d928255c81a6058406b7b986f900ec18e01a8039048cd7e64f40d30bba306217406b04881e203482261b79482526947a01a901a3de8405089c5d27de86de80181de079832a09ca25200f801634482b62b8952a4a5829a85a9fae73d8f7e089a1650adcaee35c82b6548984e4019f0683242b729f9fc509cc6de09c952d034c00a0349d7a52140d3002830203492124839b56693957e34a885e010a3066d340d375e800a554951601a901a3de9fae03442ab27183e215141e3048874a1fe800a7b997965fe97fe35c8d2a33982aa40190127c18f923798c4e0ae81e210582b50aec5ce0ade42e5cc412304882ba17483fa0ad82fa0da8aee35c833e00f8a7e6139fc6401950e85795110dad566552a17654a433f1fba2228938cda8a28d720aa90067c18de6313836a0e09ed60cf95110e0e0ca550436b1fba1e2079a2650cfe1768329556807955d) (ReplayFast.packedGroup 6 0x89caf60029ade36282fa0cc822640a42fb3629ed60369aa1089c28e2b88e9276a82250b4c45e11484d611542bb00295722ba800a55c95520568c2234a8d8a17b957626981aa52142ab2869c4a0a380b10a9c00a0e842732b889aa3df9eea3a790120d78ab66134253362848a40a84f5090caee30681520aa41f700282a65ed41db00297d20e293cd058c00a07d9281013c00a4bb81525fb40330e197ed006d3fe0e297fd000c00200684d2002803201383221db9e867b983865e5404f000801a0588032134878200f828e2b88a821df83860e781da0139ee64f097aa18e97ad013c03e0a38ae22a0824201393c218e97a9013cdaa7d189a680c81962969f420139a1e6639a6e1669a71090c25269f41db4cb93aa18e93a5058c01a134a2521e04033000830a006828a00c8162090885209c803e00583861b6884e73e82ba076a2a60f497450aec4d27c5832a2b49fd673984ee12f42738948031090c16200c80020a2830a00684d21df88527b9a28e0058d1274583864f041e34118771058c032058800100cc00200681e2090803207680b100cca8a2c282ba13487821db8d9a0c28dd2893a41600c827a11e8be680982710aec1c61349ee61db4243134876e0029ee60e197fd078de8600041c70e181e106dc4d20c8877d023c3d21944003023801a00081b609083223959f960cb82ba423803e005829a0718b5e0fb95850aece5632084767e582b9090c1b609083b60b4a25200f80360be8be60d39a610bec4d289b8c420e284d20628d124e6932e0569cad0b4c3b62a6a2ca7e4a4566988d7236090067c1838a036939d090c2fa894803e0058d1221482410aec38a4a141b706d832206d8e567e582ba423803e005829a0719f6e636a0422748a5a0b4a20a52242d331f9d123158c5253f42bb3959f9611d8c82423803e005829a4a185be2139cf9071c4d281c818a71541b706da2520ae83b61348c4289b8d1207193c25e7815a72b979a2f981890aee2522a6a2ca7e4a4562c189b60b49a6235c8d8240182ba7c182ee87086de6459a2e7b59a190b4df9200f82d20a68f6d0aec2ba4b842d36039f9287086de6aea1766c042bb35c86ba3149805071c4d2870877d06de25200f8ae200584d234481c631082ba54a90b642e947a547a26e35c8d2a3388a7e061815a47e85ee1e19cae5468bc62f49522888818a06da02252942bb1348c420a6a16a743827f3078c2256742430a6a16a74541c77e4951a00f9f923448016134829a85a9d161df885673d85be4a19f422968a7a7d19fc652640af7e49285000c01a00080ae071824200d80b206a800a0ae80d60cb829a125424306a824109ddc6618f9c95090cea226d8a8a2c280d6134832e002876e374a41674f828621c838a4fb8fb6308852e3a641c706a800a7e4838a4fa41738ad8dd616d40af3969fd20cf40973078c226ce4003023801a00280ae2a680962c180b226d817200097965fb829a29f8cee051c15a0fb8c223dd4003006808e02b817205180020bb9f0e2a68b067f484d21db8dc67b9904e0d09e0e093824201ec12a781807a8de8459000c4d206280d6000400f0cc8281000ca9a2c19fd2134876e3718dd67af9eee413872a17e800e0db80026e884de6e940d700280d505cc09602c800a7e487fe68f400f7f484d2002876e3759ebe7bb904e1ca857a17e82760039caa72284de71d41471348781035c14e05693ed025ca9a134800a27aa3de025a2ca0fda4525fa82ee8c1a3aa0a881c61db40978f784d21998ea28a3800a035818a02597964bb97ee0538c224bb85be1348dd2375a41674f9cae7219c6618f860272586e20c6827e5fa8cd22319de5025c4d2062a3de199a28e02585fa04ac4d21db8dd67af872a0eb40d78f78ea28a384d20029f9203597e9025deee02540d727a876e374889a46740af0029486134806a1db408f006808e02b40bb3088939023c08e03580b903acc2672c40d70b49f96894803e0cb838a0fb80ea50ca2ca6e340bb54b808e02e908e00f874e05c40bb54b808e56ea25204a40af00680ae54b97ae0029a52870814502bc01a02e80ae035803e05c9f9603a9b1e1b7a1fa6b641730a68ae255a9fae0cc92923df83ee56e8e9e568835e11d814e4a641471349f961df40d702b8a8a02e84d27db877d031c1468a440bb02b80d603180ba04ac03e03accf20a689aa7ba901277240d77e5933e52740c760ba1c256e40bb89480af002958200297fe02b80ea02e80d603180b103ac00a03a80af7b980ae8f78171006c01a0e1801a04a818e1d9808e05e838a00281aa0e383a37e493e90e3c32e00281aa4f393ee2ba83830a0836b4fca01e4fa413327a81310cfc00a06a838a4a041d321e82a22f0412b006812a074801a894838a0cfa14e1ff803d0d3cd7234a8a7e33891fa1bc86590cfd00a00f42fb54a8aee35c8d2a894834e00f404f2b8804d074c01a07482d3898838a4ea41d3006812a0b482fa89486de00f81d20cfa2ca00f829a26a8a7e)) (q (ReplayFast.packedGroup 6 0xfc818e583929e577815672183ff1bb86010cec7520c9c80e3e784c688b41cf7b9833906cc00a06c83fe1cd960e4a795ce574832617281cd0ffc00a07992c24ad92b24988c1a87a8d321e282da2a19006404901e13281d63bf8f923cd82c24a886b288588360d384022f1859212741e700285ca0ea944a51681e651341b3002882a06c833b1b583f106cc0e60c0881a06c432b093800a4a795de57495be0b7c9c60b74327577a1ea57442c700285ba17292a5098c00a4b1839a578424f00285c217292a102ec9a600280ba12e90067c182c61c496627de96a1046c11a4ab419b3069ef21fd8199079e1ea073c78a7e7419b3d39ef2400411b0f682c1034cc522708c0502ecc1a0ff407b070a03d008c00a20a8e1e14f8a9a1758dd63718e4a02e8736008968e01e875a7b99eee7af818e87187861ca85ba20d8f2e3e494a25bd971a2f9846684f85a101ec00a1cd806e20a876e13480d201e92d22f996f5034c00a5a3913e44e82860bb882a1e18476125a016888842203486e22b3a29601f971a587896a29f8cee1c8970501ec00a172968e44f913a2a68b0626d806e20d8f263cb8f323bf8f123d68f9228496f68079f925c4970601e86e2587872e50b8cee10b88325c6407b00296ca5a3882a5ab811a1bda1c6182983a10d86a21c38a322908d66909900e321819a11a9c25008c5d614f8a9a02e8b0601b82ee1cd8e4a3718dd220a8e1e073a2ca7c380221d68342413818e7ac824e01e40231cd806e07383f620a876e2f9a2ca2a68b0626d806e0028d2a07986b60b88592170965a444960a3c681c209880220ce841a1f841cf2a68b0626d800a20a81ce7bb9ebe41384621e1819620d8f267c1a44a002843e598a01e59641cf2a68b0626d82ee002882a07982e217085ca11892a24ad92ae414904a1b89e7a4ac902e1768f920ca85460738371079c00a20a878611d84961e598e21b890fe440967607381e658096c212a8d690b8cd2a00288363c99f0679e91265afa01e5ad40bb1758e4a0028e1e02e87561da818e0b882f757b855a57442e320a8e1e06a85d61d5800a392876a0638e1e189800a0e6821b15692b502ec5d63928dc6374853e2a6800a38782e21d6818e18f95ee57280ba2f995d902ec00a16e882a4a780ba20d87a257382f60c986e219f95be18083d26ee9c0a7aa821a71740bb3ca8f2e3d38f924b295e65769f1e220887257789c605580b918fc82a38781aa1758e4a0028626175875a063853e38785ba1eb8a9a34a863b20d8f267c1912618dc00a0e6a3262c142e31758e4a14f800a38782e257b95d279e879640e8f3620d95da1728be64a742e320a8e1e06a800a0b886270e692d10b8c82a002842a38782e218986e2146c00a0e692b614692a10b8c00a0b8839a4ad9f3e4ab4627002839a4ac45d7002853e20a8e1e39685d6752850d175c00a20a87761cd850d174c9c2912453f20a853e17785d61748e1e14f85de1758dd2392800a0ea827a2f996b6189876a161818d189cbe600286235bd861f0028d2a1ad879679e902e3c1967e596a1967de969909ec00a20a92d24ad8d2a1ad9e7a156819240b818e3e4876a15192ae905a24e855827a07792b1181df5e2998895131c4c61958375175c00a0ea853b14e92cd11fc5a617581c211f45df002882a387946639285b6174c75601a45b7002946a513879679e903a3cd800a20d94561728be6498453f14f85b5173c5ce576453f14f85cf002882a2f983f116dc00a387943616ac00a20a81aa0fc45a317e83ad166c9c630890d5161d6f615ec00a5ad855b1e5a431155c39657b454b0029455150c5427e4800a0ea92bd151d2ae4b282c1150c00a913453f0028396576453b2f996f114cde2a90541630e181aa058452f0ea92d114accda19da415143d5ea06a8409142c3aa4b3450729f8ce22b78639139c4e64fe44fb5b784f70e297f913bc39e56044e755f839e5b744e302c86a9137cade61344cf00292d213392cd135c00a0fc44cf0d982c1088cade3388a7e74c41934dc800a4aa4143050822206444b74b48e324ae44b35b78e225b8445759584565ac44af070881e87244ab1e58c525af44a37f996e1125c4968c296ca1e89691125d6b25b887ba5a5448b0ea92b511bc48a11b96521e2964d122d6b259587b25a5447711d878e1ea96c911dd6521e5966d11bc78e1e69691118c46259585ca4aa446316c85ae4ae445f59594420ea92a910cc432514445b0ac8b65115c4a624d445351495d610cc39206a92b910bd66e3169711064c192133442b44596b21f196e1105d2ba06896d5104cce21aa440b4b3839a5b74407338a3710ffcae668543fb5fb8c1a5fe43f30fb95d64a783aa50d43ef3e883e34ae83964984047011818e3089701011cc1e01143d74b395ea0e494650edd45a57783924b043a75678386606438f053815a506434f1a3868a288433f0e294990cbc00a6b783320cb413f7de830204f432f0029ade0be902a3a4a2926c8431b06a97f9) (ReplayFast.packedGroup 6 0x58186e25a5404b21480c20088e1e0008e4a1dd81ba06f804a047c06a047404b387802203088520008e4a06e81be1dd8782012810f27a81aa809a45222597e9012c4d22ce8d1202c801606a806a521914a451979643b828a043a2a622c8d2e3499bfe35e8b6239a804906fc776000a2ca752831a06a97965fb8b264068f7a7eb80b291497e906ec0c22148e1e0008e4a1dd878200881ba1be81be7b98ecd06fce4a387813506ec0c22148e1e0008e4a1dd8022752813e0308852387800239287761e0802206f939275292ee06e80b23a889b60e893ee90e8b264c7900640486e23d68f924ec93ea3e3a01e28a93f223fa062403897a4dc8c4e065880a79041bb22c80422f48d3206e931d06fc022030885238780023928776752838a5e581be02c8ea226d81f65fb804e0fe824208d8b2507ddf925fa41bf22c80422f48d325cc81bb1b881f504dc38a0e794865459ee60d09f5e3e7880e54d837a0bf8d3201080b23a8a24a26581360dd413f13d93f9030c022387885208c813e5b78e4a35d80c21aa816719d8a19030c76a24d92ba16f87565ac96e236289e629f8166514843257581ba1b4830258186022f480c21848e064439c1e5b596561e185962f841bb5ac96e234a8af65a582da7b58c0e40b90322f196ce2928a127bd8a9622a84a223c8d3e27596d1059d6b25b88736575a1a22f48f8104fc23221482aa04f81bd047c11e55f413f1c282aa19e867690580b229f867208c88520088e1e0c381663758e4a1da893606e89a62f9956e0a3822604f9f7a1b485f60b442276cc828e089832d06ecbe611041670aa867619582322148022484920e396877a55f83865fe83c27f2870217a9b2e277826a09b81ba059430f0088e1e1cd81aa1b586ee5fe8e4a10942ab00888520c387560aa93ce07687360f642ab00888520c38e4a375867a19da41602c8e1e11a87361da867a19da41602c82aa123c4ee4ff42ab0cc89362b8847e0e782a606280d64fb8c220aa447f355957255b8282807957511aca7e08386d61bb846a109d7fe5ed973236287ba109446b0e293fe8ed931d06fc02206f87562f99add06fc0223878e5a0c69aee269851e80c834220387526d19b3a677837a24d8c2206f44435fa843f0e1956d10bc9a61c28bea099832e7de99d10f6c39e554430f08c885200893fa0f684e508cc8520088e1e36b8e5a08c867a19da416110867a19da41602c821e90580b23388dae06a846a10b84361d489363108c1e70c9d0e132830e10f446b338a2ca10d875214789365218c1e119cc767d8421f491821d110c022214823236b8e5a38786aa0af96960f081aa57542bf34c84ca3508c123068c1e21c96d20af893510fd4860f0953510dcdae5f495520f09f9a34c9a8110bcdae1cd86d65ed83fa132442313297b5087c70a08786d61bb82e9106c7520dd85fa154854e15742332148dae3968022387867a19da41608c86aa1048ade10687525ac9f1a4048f927738a2e34c8bd2107d6961b49605106cdae24d877a30784ca073969508cc67a19da41602c841a08c867a19da41602c8422107423319e867690580b208c8936108c752108821f3389552799821e4048bd23e494aa77386d234c9535108c7361b586ee07682eb3389e6608790122f48f92918987508ce41602c8ce229f8aee36b8c1e1328db64068f7a28182324a086d64ec423316f814e7089db60ba82322559d9d107c9361808c1e1b484ca54d93b21cd838a5ed441b0c28dae7e6924634c839e3b393ce18393b10f9e22212343db1cd84f5099cd8a18a41c30e293ed06fc1961678e6505dc602721416f0a3829d024cfe679283da014407b00285ba16b9621014e026579402300880920148be61064053024802236b882a39680528b289da147877a1dd81760f085f209b4053387802236b882a3968092014802236b882a39686061dd405336b882a0f0833a269801e36b800a20a877a014859216b826634c807a594856e4d7407b20781c201e857e05b81bd099d0f611f964d014c82a36b877a1cd89a6002805234c83e651696ba2a1878a15b826614a829d0f9c00a20a8c1a13283e620d878a11b90fe5b0807a1698a8a23d43e70028f2a7bc83465b0a4525ad4053002969e5a496a223f89ba014a1ea2f18bd25a6900657f89de7518f5a09a88aa7ee43c3269801e7b99f7a03983022069fc21de83c22ee8442107856a8888c7a17a83e60598511098c1961634093008800a02482627e48421106c00a10842630088dae20a8e5a098841a1dd426302480220029f92098842358395d9098c73615041b319e861505ac81a0c0857678b8169024c02236b882a396800a38781b21dd84220fc960e572929e5778ce62c9a43a1728ae6306821227180928d8901a56f8c4e3f987863d58a2e8468bc65769e1a7bd887280e8261108c82a106dd4a01a4403002960e5774213172a42a024def200289c62c98212066809106cc02236b882a396800a38781b21d48046310818a0b1833a)))) (q (q (q (ReplayFast.packedGroup 6 0x1d413f0029f920b74073001800a03288520048e1e396813e01c95ea0029d4a5b182ee4b39702271913644c86ee5868bd25bc80ee80785165c3a36e59a413f001800a0329d6501cc00600280ca2148409001c0ca2a688520048e1e00181aa01c910644286e6575407300480fa03d8a9a21480723758e4a1da85622c183f609782565fa98ce0ef83c60eb407303e9b2d001c0ca214801200196de4ae8dd61da89363dc96d20628c227328602006c1025b3400703288520018e4a2a680120068b060bb93fa48392121bb83ba6278bd21719b2e03b80721459aaa67785fe8b59c11012df52627401b2148e4a04f40072a6885200480be3878e5a3748dd61d5876a72f893602c8a7e00682ee0178b0601280d600181da4fb8c221bb8175076c93629f8ae226d804a03582ee16f81ee0a182b2076821e2fa42b324d9ae2087c6ee308860273241db0cc81da0d741ef0ff9085076ce8e3a69f0639f9ec68528239012df926cc9f922a6a45634a9ade012902e3e486ee9108d65012c6d60be401b3968e1e0cb801a72f80b201293ee09a92ee0788369012c18a24d80d6012860204081d9012c5be721838a01241db0e28245041c4fa4fe40cb21480123878dae39680ca03d80fa0bf81aa076800a09181067528df611b83a20028ce207b872e58041db06a82fe8b280fa5fa9d4a138821e5b340cb2148dae396801238781da1d486d675280ca00282c60ac82e60628c4201182ea040860272182f20a7a0b259042eb116836d0b9df92076885236b8e5a75280ca00282df50195d90acc00a29f8ce240d8c1e36d90123e4a00a2b295fe0409699032c85236b8e5a0769d4a1b587522a68012387893630782e60628c420b782ea1aa82ae0ac80ca18642df06289363078a7e3388db64048f920b782eb36b8c4224d80d60c3810205dd40a05d42e707687522148dae3969d4a0048e1e0b9837a0ba86a90dec85202c888e0c342e724d8c1e1b58a7e3388db64048f920aa82df5b396960409f5258142ab752832d076c01238781da00282aa0b982f20b796ba5b08c1a3388db65ad90120408f922b296010b7c1ee0de8102093800a0a782c20b796150dec45a0e841ef0028a7e33881ee4048f928028aca1b586ee57f42e7002885236b8e5a2a68e1e0b99f920bc83a20de96b50e8c00a5bb437b0028a7e33881ee4048f9280296990aac1da214801238782aa583832a04082450dcdfa22d988ca779436f0b0839a09b42ab07688525839f9209141db2148dae1de8e5a0048e1e07696b20aa95d63dc96d287a90123e482f2442910610486aa29f96ce03b807280296950aac8524ae801238782aa0db82f21aa436f5b4a1ea4058a1240189c62b9833627996ce46ca13a04096d623e96062738c6a84542ab21482aa0bac88e5b342ab35f885238784121aa89e629f8ade1379006406a13a3de88fa28188720aa89d65b341db2148dae396801238781da0db82ea087c21e6b791c64729ae203b8c1a01c84ca6a0436f2148e1e7e482ea0879add076c85200481da0bac2f202c41db387836e04081da1b582e90dbc2460e282410cbdf920c3d3ea0e297e90bfe2ca03e84590abd6d224d859a4ae42ab2578522258427747d800a447426f5fd800a579426b4f3800a4ad42534bb800a4a742475fa800a57642434fa800a4af423709183ad08cd4e2491992902acc4e02a420b0e1980d07dc39e56e40db35c84de4019f0603698068e49af9020df922a288929059fa2020a456042a1327348cca11141e30cd8251077e43a5cc41d30e2949d06ed57a1329535049c4225fd40c310184dd01bc12655f404b30897ed008c9ea07840130088e1e0308852012806e0048e4a01fc7761be9ee611440273a18531004c04a008885201b80c23878e5a3748dd637180261d68d7624d967a4ae81322a29f1e3a8a41684f807e004a2ae11e96ce252a01e5b487ca128815610e41335b88d2a51484e204c8aa6022402735d94525b8967a5aca1565a584325758302362813227a8a8a7c78ea2905a24e01fa2ae7828372077836e009413307d84e101bc02221480c20128e1e06e8dd23758dc639296e22a6967a2c189b635d92ba01b86aa7c7a41607488725b4813208c875a24d86660558c226fe893a72b820a3d282761749c3a1cc96d6262847908cd6e235d8a9a2c196b208d8232575406f5b88d2a2a6967a33b92ca07d8fe23f98aa62ab8d8a3d3a0e65ac82861d69fda01b89361b895d68ff96965b487d291589265b542375b4967a5b896b236281f61aa89b634a910644292ba5b3a01e5b584a217888fe40ba0de3aa8f06290965685b88325a541d3441910a07496cd08cc1aa8e490323d896ce7e4a01e5b496d610582ad07dd6e229f8cee88e84a206fe01e5b341bb214802201280c259e8e1e39687765b79d4a57581ba06a92ba3a889b63dc96d290e8b2658190064048f5a3e496ce80786e25b5969623fa25a28a8f8d06ec04a008885238780c259e96de1aa8f725b48c1a90e84ca) (ReplayFast.packedGroup 6 0x980b22a29f1e3a888d655b40275608ae2554833211f402300188523878dae009807e013885200995d636b8e5a38780220f096960af8cc21384023013885200995d60018dae396801238792ba00a8752203834218389365a58c1e16f84ca1388a8a0ec80221069d8a760869e1c08472754402b013885200995d636b8e5a0048e1e00a8a8a3f492ba4418f7216996d25958dca06f96d500ac85200996b235f80065148e1e10486aa2b7984e4048f9286e9e1210740272148dae396804e001801238780261e0877600a806a0158dae5e5828a339810e344801602c802e1c1849a1248c128f1405736b94861479ee601b810e06e402b0158029017c01a22540570e7806a3b3402b36b8e5a38781364a040272148dae396804e387802600a8056017875224d8c1e00b80b227a889630788520048e1e5fb815a1928a8a2bba4523a883ea26d8286031405f015802a009885236b8e5a0138012387877a01c89a6007805e02c807727a8a8a3f4a4523a8834e0fa8256097869274f822a3fd8b1e2ca852616981ae37f8141017c8520098dae3968e1e001804e017805501ccdae0fe802e019c0b29148245015c02a009885236b8e5a01380060048e1e521957201b89a655d89ba01595521d4880e88b8936310823e0929e8d015c9ba4308aee35f833287a91b240189e63eb80b23168a8a3f485a653c402b0098852387802a019875224d8c1e00b8055019c02a009885236b8e5a0138006387a02602c805f4918435015e02602c402b214800635540272148dae396804e00180261d48936307802a31080d60629ba6015889606940570358c1e6e98896521402b21480261d489363078dae396804e0018012387802a00b80b22a28fd2223a0ce042809e0299e563809f8e069402f338846500ac852009875224d8c1e36b8e5a368804e0018e1e52192820d0860e16f814e0158c1e06e40272148dae396804e001801202f8e1e00a802e01980b22a281a60098d4603984720c140272a18aee214801202f8e1e0e793ce4ec93ee0b68d32306a1ea87f901a336802500bcaee36b94864a0955255c806e87a89c6054901a3d58e8224f88fa23f957604494f216c956e8fb823900ac85236b8e5a01380060048e1e01781a601980b22a28fd2223a0ce042802a00b809e029888a7954067491815d017c85235540570ec841a2a2a13e0089c85013c04e0d8800638785a9013c006214804e3878431013c36200188523878161006df928308081001c8520048e1e2a68006006800a0138dd23758e4a0158072017875a06380663c895ee3089eee4138b0608f824a4b485fa7324067006804e387801221480063748e4a0158072017875a0638dd60028a9a34a80761ad809a03d80fa0198b06097825604a95d9026c2527bb819101dcd2a00281fe06286b601d9eee03295dd01dc1fe06285fa8e9965d017c00a2a68b0626d805e5a3913e44e96ca57b8172040a01e03b88d658797127c78bd25c6a36e33b966e1cb87860f9405f002809a01780f603e96b63478075017c00a4ad8076017824d026c00a17282e201d847612590fe44095d221780ee5ad40730138e4a006800a2a6885238781aa01c875a0b1839a4b48d2a1eb863901cc85238781aa0138e4a006800a004842a0e692d2146805f0408241015ce1e006804e392805600280122a68dd6371a2ca21480de1d680720639f9257682ee7bb9ebe413805e17e872a02681f20eb848692140df8b29f9209085ca0029f925ad96f601dc7960b840732728075015e2ca21480567e48241015c39a006404f006800a001885238787763969d4a143804e00188521dd8e5a752801a002801258395ca577a43a56f8102576404f00188521dd8e5a752801a002a2ca015800621487763969d4a006800a0139f92576404f583801b0018852387801a0138e4a0008d75013c01a8b2801203d8006214877601396de59e960690e96d1013e2ca03d8e1e0009d4a0c681aa5e581de5fb401b00188520048e1e0068dd639280024ae804e5b480721d6893606280cb8e9849218040733928e1e5b896b23628a9a2c181be4ae96d227196e212896d62788a3e0408fc250b9605013c01a39288520018e1e0008f71006c00621480121e087763969d4a01c8106013967a5b4a43a0069605013ce1e3969d4a01380b2032a01e0c7404f01393ee4e48f662c940cb0078a9a27a8fd23a889e223380de2359f0274f9fa22d382a219b83163808349013c38a5e5804e0a6827101cc8523dc80062148e5a0aa8775001ca9a214801238780ca001800a01c80f603ea2ca06a8be2701812e3758e4a1da8b060fda352063825e76895da3088276633412f03e96f101cc0060028a9a214801238780723758e4a1d5876a72f818e04b82ee017813e1bb817608692d105dc00a180a3a65ae855a3c8413f7e4813e05cc00a5bd413f7e4857904bce4a387813e04b800a0b092c24b492b64a781e218d412f002839a0bd407782a890a05c895e08f817e04b8662)) (q (ReplayFast.packedGroup 6 0xf2802a01480ad00ac0068a3802901cce3a38b95b9012c05a1b188bd00ac02a01c8d6201280520018c820e2948901cc02a00f80520128072000807e01e8e22074407b000807e0018c8201e874e0cf407f0018c822c28a5a7d1807b01e8e3a564407b1d994ca0c8814e01dc4be0cc955501cc04a00a803e01480061d887461d780720018c820cf838a5278e3a036407300f8c822c2a39e2969592338807601c958901dc7861c9807655a94e238e862d01dce22061407300f8ae20df819638e818e16f8c1e1408c525654053001a28e2a1802a0148d62012803e2b8828e0e780721d387667dd818e0c8838633b92ea19392e501cc02a01280520e7803e358a1f602d8386017d2ea015ce3a4914053012802a00180521d8876600094ca8a3832200fa2a60f4839e38b82924cd40530128006320802a0e78006503941238880021d193d2491804d012c006320945600a8006320804a07a80068a3803e2c28a565ba802687c96f5009cc5238b8025012c04a00a404f8a3803d012c00632096f24af96ea01296f63588392576404b38e8d2a832902e40c8f922848d0a034967e1d7963500ac02a0028006320956e0018c82090839e00ac00632096ce0018c82515800632083aa090401f12c801d009ca8634a808a33b83dd008c55651a401f5b8801b08886a9004c4de4048f921b5a3427734007214801201380220028056392801a009800657a801e5aa9ee60f08775007c00a44d91322a1801e58681d61e180ce5bc401f03f96f1001c022009801a0158e4a01380062148012387801e1dd806a00295ca00a95de90e95be03f95d900ac00a572804a5738802014800a5728ce627e8296344801673f882e00a404b2a180923e3401f015801e1d48326012401f0098a86008801a0158e4a00288520048e1e1de804a0f08072007805e5a496c203896b9017c05e01e401f269801e01d801101ec00a5a983a21e280fe0759615017cd7e002805e15b80c203f8d328ae4073002a0267e480670e896b6017c00a15b8d325a6402700680563928022002804e00188525199436269945e0098776147a032203a22e51682625104027008800a001801a0139436269945e0158e4a519885238783c25128026513851e1d4a032203a22e516804601e81ca0658ae626e8501009cd32002856e8c49461006c0560068e4a214805e1dd80220018025017c0220178056392800a142801a008800a21481ce015801a3518022392800a00188520048e1e1de84d62068302039a04619d80a2019905209a80724b0837287a82c24048ce23e48aca09092a203ca2a101cc02200290520068056351881a0c0a04603980127f08dfa2ee81b205a86d28b6401b0178056392802200280060048e1e01f8072019a07a4ab92b27848fe67929ef20468b2600692c101cc0220158e4a017807e2148006135833a01c407f002850901cce1e0048852001802213580560028066412826a4ac8d3215b82c22a28fd209085428078ea216992c24b189b611892aa3068c5a066a081019c0220ea805f008800a013800650d80667b9804e00180220029436019805639294660048e1e5128072152807e51889ea017407f00284ca3069f925164073008800a001804e50d80660ce8055019c022001800a498804e50d8056392946621480123878776513806651286760c08d4635f800a01c807e51880c22f486d250e407f2f0837101cc6d20454067172800a34c878a15b88365188f2a7bc8346515888e5164057015804a7b9885201980061be4057019804a008800a38780722f996b6188805501cc022001804a2148e5a3748e1e01583aa09e40672148e5a008800a38787561da818e0198be616140672148e5a1da818e1d580220028e1e015852e002855a12240572148e5a36b804a0088006177404b008800a0138006173402b572943600595e633b82969049cf5009dee61354023214802635d802621480225b78dd2001801200a804a2a29f1e905a0c22358ea1012d67a3928e1e04c402b214802600896de059802621480225b78e4a5b887565ac8d8a1da89364ae8d2a3758e1e1aa96ce7e496d206282ae0558c222b689ce17b96d5009c022001885238780260008e4a0478775009c0062148012387802600a804a3748dd63718e4a1d5876a24d80562f9806602c89ea2a28a1a8098ea21a2822a136825e2c78235019cbe626989360899f7a6b78be66cc8be609999cd015c852012876a24d87563928dd6001804e009802a38797fe5f482665dd80660cc89e62b8828e0158e8e3daa2920d787165fb814a21c89da25b40573628af67c18f46178a27623e80aa5fc404b001804e008802600a88520048e1e5fe8e5a0f09aaa0128f0e02c404b0b68a8602f828e0c49b2e39c80fe3fe804900ac8523e140272148012009802a37480562a29f1e0e78ea223593e9015c02a1d58e4a009800621480b22b8839e12393ce0cc82a60e093ed00ac022001885213940270088006214801255f8dd23928756) (ReplayFast.packedGroup 6 0x7ef8e0e17e8462117806639192ba115815671a40670629d7272484a6897406300180020188b5e5768b5e8a38d623fca4965b380665bc4063001a28e02f802a01895e657a929e29f8ce238e8c1a36d95da40690122c08f563e495e2113818e1d78752575a00a0ca86d2573406300180be0008d6202580625b792ba5958e3a372808b5b38b025b54063001a28e0008ff2925808a025806200a8e467f4808d025c81e1628b09023c1e649840630008d62118846e0008d6239188360ea8f2a0b0806209a408b81096f1020c81e31b8f9501ec18a310a3a6063406b2778b1100cd3ee0e79571008c00a083401b24d8c42025a401004c15603a400f0e695dd000c01a00a8006000800e00487667db98da532a28e29e89b60c8803e0a68cee051803e0a68cee7eb8f7e3be808e38b829262e401300180122d78002006800a01e401f0028441004c002006800a01a8e2e4ff400f0008e3a004800e0018081004ce2e000400f01a94be000c01a002806a0018002003876200780124ff401f0068002003876a06387561d8806a00a800600780222d79fd20ae8aea0029ade0cc83860a082462699b25008cb5e7f4800a55c9ae200c842e8a3816d007cd2a1da818e1d58762002802a00193ee09a80d62ba8d8a0908b0211293f1003c01a000802a001801e00380221d1875e2d7a25200f808202286ea5658232309802d022e25200f8b5e0009b0e49186ea56540832d79b7d008c00e007801a0028006004cb5e6cc400f004a25200f822200a801a007801200180021d186ea89480362d79b6200389a60829591003db020039b6d004c01e0068006008801200182b5004cd72000800a141828e004800a2d7956d008c01a00780060028b5e6cb401f006800201a802a001801e1d7818a00894324d8941e05680a5008c06a001883a0888021009cc42062926e09fa07272c4023006800200786ea01a801a000801e1d7818e00a838e06280064a5828e19d9c55007c01a002806a00193fe20e800a08893f9006c01e01a802a001801a07aa0420088e2e5bd40238a3803e8109f96008a21e5bd8d2a009a316515402751680265be40234b092d28ec9261006c01a0338e2e006c0068a3801e01a800600f80222d796f62d7801a5bc40234b482224b3401f007806a00a800600880827f48b5e8a3809e02296e216a95ed022cd2a02296d259e86aa8c59451022c5aa57640834a792ba0e59fd24984023007806a00a80060088b5e02287767b996f62d7a28e02296f202080b202e80a902cc29e5a096d2448969d022cb5e7f4808a5bd809e5b3854a18796b5022cb0a2969f0e2c3a28e0d08d9a3bda37a8898bfa37740234ab92d234a84b600a92c20019fd2498a31620e401f01a802a001801e00887621d1875e031808a2d7a25202c8e225bd40b35bd801b20a8019022d2c24a792d24a992b638884fe87440230019fd20078006022809e11480228109d5a576408b007806a0f8929d007c0068a380ca007882a1aa8dae01a80060228b5e02c82225bd408b4b48e22088401f032808236b806a00a800602280d22d7801e02e96f5020cdae02040d313392b9022c08a5b440cb01a8006032876203140cb01a80ca034876a06380da027ce4602740db00180da2d796f60018b5e15e96cd036d2d24ae855a09a40d301a8539032c06a0018756031d2ce030cb5e5bc406b001a28e01a40b338880cd01ac09a01a40a30cc84bd01dc38a606407307f818a063815672d406b01a81fe00a800603080721d387621d99f6e005818a063803e8108a7a0c88156024807651540930c88cee0a58bae714884e0f38dda70f407302880720e78091028c0c202480b201a81fe00a80021d1875e06280c607d8ce20288231031c02a07f809201a80021d7818a030815202c80c634a802a07f806a000875e0628746001818e0e79566120838a526872672787ba1b39549024c0ca38e80925c740cf38e971d032c06a00f809203080060328d125c78ce2005946a3359d15032c06a07f802a1d7971e062964a33880a1024ce2e01a803e0308d2a01a8092088968a8c59465024c02a001875e02440c7338818e028c02a0018156028409307f818a024818d030c06a00a829e02f80c21d387621d980025328322053839e12f833255640c302f802a030839e56840c300a80be0a780c638880c1031c02a08880c30e7959d02fc02a001a0425b940af2788b0d02ac0025b340a33099cb672ca346311406b01a809b0019fd1024c046024406b01a809a001a04255b403300c96d1026c06a001839e81096cd01ac00a01a83aa51a8e3216d406b001a28e02681fe00a84e201a84e602895825148e2202a875200040ab5608e2255c8936062a072029cc263109cb1028c39e5b884b2088406b0018756810956e07f839e01a83f1027ce2e5b8409b0ea800600282d5024cc42900408b00297025c183660a7402b0019fd2001a1ee00a408338f84b101fd7fa00295e901ece2e6cc40533388ade9199dcd00ac006))) (q (q (ReplayFast.packedGroup 6 0x7118caa7154013007800a00180128a3802634486de003803e00a8036008874a012932e01193a64f8a1fa4f1404729f800e001804638e8c1a36d835a418404b002874a0008d62003800605480460e297aa02897e1011cce238e8c1a72d852277d4023007802600380068a3802a310818a00c818e344815a8e9932e3089cad007c026000800a00180121b7800e8a3803e358802a00780221d280464e6941a6fa92f5011c07629f8e3a0e2979e04897d9007c00a00380068a3803e0098002358802a134877e8e38d2200c84d2007939a5068e3a01040332138009009c00a1ba8011008cf165d5401f0e2801d004c0068a38011007cc424bd981a5d58c1e0184013000800a012800a003803e0008d6200a80061d1875e007818a3108022004839e01780b5008c38a0e1929638e8025004d49a499801251c401f01e800b00c80027ef800e000800a00180220198b5e007402300380220028006019800100cc00a1dd8002001809a011400b001800e0ad80020159fbe0158032003800a001806e01a81aa38e9b2d01bc06e00c800e04e8ce20158a7e00380320028c1a38e838a36d90123e486d680293b101bc00e00c800a00a9b3a38e81aa070405700380320028006810843d00cc00e00182b6003800a00c8056001a0425fa40570019fd20018b5e00084ae9258ff2003800a00a80561da8b0e06389b601b9ade6a682ce673406f0029b21015c00a015806e3068e3a00b956d01bc00a6cb405700295726b880566ce4033003800200a803201b9fbe00289fa01f83fa38e86d6049406f00281c652140330019fd2003800a001803281093e900cc06e1da818e000a02a1d58032003800a001808a020839e021408b00a800681080ad021d53653c955227182cd01bc00e002808624d875201b826a4a080564fe406f003800a001806e0e78b0255b406f003800a00c800200a80060e784e6025806e55d94f238e8b49021c00200a8006134877a0628c4215c858282e820618c837500cc00e002802a00c407b003802a0008d6201cc072523839e4bd40730e19d01014c05252340670169c821be40530c289fa22f401b338829d003c00e00680020019fd2013e252012400f001800e0138b5e5b3404f00180020039fd200686fa2d7a4963698245011deb61be400f003801a000805a0118d621b1803a019804e4b392b64ab929e88492b1013c01a000805a01186c6358802a00180661df807201e8d32021808a01382ca3c2819e068966a0d5970d013d5ea38e8052013408b5b18c1a38e84ca0134087001802a000801a358805a1b1877e01e8072572968a59d8c1a2b98e3a35f8dbe40181fa8c08216080884e76e8c4a724407b01c805a5aa95ce59c96922b98ce638e8d7e0cda43a3068b2657f9006179807a59385b276e8b22770407b0d587f25a88e12313840d01cd6825c096ba577a2125a74067011800e13c4047001800200680461dd80667f48085011c00e000800605e80464b392ba5838ff2094404700180027ad801a00a80463fc807201e96965b796563068e3a2d284ca5b586aa82796cd01ec462391839a57a95ce57285665714073202807a78d89c6313807259e95d65b784165b58b2639ba05d01cc80a78d8c4e391839a08495e9011d6d25c08ff2100400f003802a134818a0068002016807235886c6011877e06da386022a25e055934e4a792b21298f01022c01a7e580068a38016810a0ee20a86aa0249455011c01a0008072003802a134818a001a38e1b08d22011808a4b392ae81e8ae690e8e3a87f92a22a186f2498408b00a8db2213a3a501cc4d2006800200a80061db9eb608b80724a792ba4ab92b216e8e4634c879e20d8f2e3e494a220e407300184d2006878200a80021db800e062815601c967a16f989a17ea3a6376a28e7238cee1aa407300384d200a818a0e6800600084d2006876e055802a1e0822e5728c223919cb2376a28e01c8cee09b40677ef83f1003c4d200a92c216f802a006800200396d235880661df9f960ed406700a800200186c236c97020118e3a2139db9003c02a4b0801a000800620a876e08b800d018c5be14d401b0008006018801a1d89fbe81083ee36996cd006c0060068b5e8a3806202f802a01987461d7803e011808a8878ada2798ce238e96b68fc96e9022c0060308019019c01a018806638e81a9019cda65b7401b00a808a1d78c420628006006806202f808e2c080a61b7809e019818d029cc4206283620f5809f06392be004ce3a004406700a8046310818a5b192ce01996aa055883e1ed9c99023c02a022875e0118c42062800602fa04250089e24af9de216694c9022c01a001806202f808e5b796b20cda28e1aa8ada2798e3a46c8089006c0be00a80061d18752062808e5b792ba38e8019023e48a018407b202a269019c07a4b34063001a042576800600080622c380662748d961da818200a8e0e30fa0e1019c0060188b0a29387560008d961da81827469fbe1d880be00a83f2062818e) (ReplayFast.packedGroup 3 0x69a6e8069ac5006c01a38e9ded009c00a003a25200f800200a80061df8c428e39df6348804289b40230148386547959e54f8e3a34c8041007c01e002875e1d1800e004802a00180021ba8c42063815a894803e2d78d6230880226038d628948b5e00f815a30880220e19591008c9e600d8ce238e802e77d8272522955684b835285191b2776892256289d2778401f00786ea002401f00287460038012894803e0018b5e0008d6200a83a638e95860e192465f64013000800a358800e00a800600487621d387667e5825a00ea04206d818a8a38bd600f80160a680720569c42)) (q (ReplayFast.packedGroup 2 0xa800e007801a01686c6894803e1d0802e1d29a626c0a1fa6ae402f001800a1bc8b5e00a8c42063803213a98ad009c0120018002002802a003801e006a252344800a003a25200f8ce200a803638e80460094023000800a007804d006c05a1b1a252344803e2d78d6200886f22f898a6) (ReplayFast.packedGroup 1 0x68d961d8874e1d99f968e1825a00e81828878c3e00583221308dde0a682d28898b922cc8c79006c026001800a0048b5e00080221bc8be2))))) (ReplayFast.packedGroup 0 0x2800e000802a0018012894803e))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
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
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z283:=zu 5 1 [4,21,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z292:=zu 5 1 [1,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z304:=zu 6 0 [7,4,38] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z367:=zu 7 0 [5,15,23] (by decide)
  have Z368:=zu 7 0 [5,15,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z376:=zl 7 0 [6,5,3,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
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
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z672:=zu 13 0 [12,15,9] (by decide)
  have Z673:=zu 13 0 [12,15,5] (by decide)
  have Z682:=zu 13 0 [15,9,5] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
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
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z954:=zu 18 0 [22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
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
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1056:=zu 20 0 [22,28,4] (by decide)
  have Z1057:=zu 20 0 [22,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1135:=zu 21 1 [23,29,5] (by decide)
  have Z1136:=zu 21 1 [23,29,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1228:=zu 23 1 [22,21,19] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1230:=zu 23 1 [22,21,7] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1235:=zu 23 1 [22,31,7] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1241:=zu 23 1 [21,31,7] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1328:=zl 25 0 [24,27,29,17,9] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1334:=zu 25 1 [24,27,29] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1339:=zu 25 1 [24,29,9] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1344:=zu 25 1 [27,29,17] (by decide)
  have Z1345:=zu 25 1 [27,29,9] (by decide)
  have Z1346:=zu 25 1 [27,29,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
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
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1491:=zl 28 0 [29,24,20,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1546:=zu 29 1 [28,31,25] (by decide)
  have Z1547:=zu 29 1 [28,31,21] (by decide)
  have Z1549:=zu 29 1 [28,31,61] (by decide)
  have Z1550:=zu 29 1 [28,25,21] (by decide)
  have Z1552:=zu 29 1 [28,25,61] (by decide)
  have Z1554:=zu 29 1 [28,21,61] (by decide)
  have Z1556:=zu 29 1 [31,25,21] (by decide)
  have Z1558:=zu 29 1 [31,25,61] (by decide)
  have Z1560:=zu 29 1 [31,21,61] (by decide)
  have Z1563:=zu 29 1 [25,21,61] (by decide)
  have Z1566:=zl 29 1 [28,31,25,21,13] (by decide)
  have Z1567:=zl 29 1 [28,31,25,21,61] (by decide)
  have Z1568:=zl 29 1 [28,31,25,13,61] (by decide)
  have Z1569:=zl 29 1 [28,31,21,13,61] (by decide)
  have Z1570:=zl 29 1 [28,25,21,13,61] (by decide)
  have Z1571:=zl 29 1 [31,25,21,13,61] (by decide)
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
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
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
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1652:=zu 31 1 [30,29,27] (by decide)
  have Z1653:=zu 31 1 [30,29,23] (by decide)
  have Z1655:=zu 31 1 [30,29,63] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1662:=zu 31 1 [29,27,23] (by decide)
  have Z1664:=zu 31 1 [29,27,63] (by decide)
  have Z1666:=zu 31 1 [29,23,63] (by decide)
  have Z1669:=zu 31 1 [27,23,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1748:=zu 33 0 [37,41,49] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1944:=zu 37 0 [36,39,33] (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1968:=zl 37 0 [36,33,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2169:=zu 41 0 [43,33,57] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2478:=zu 47 1 [43,39,63] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2633:=zu 51 0 [50,55,59] (by decide)
  have Z2639:=zu 51 0 [49,55,59] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2737:=zu 53 0 [52,55,37] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2780:=zu 53 1 [61,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2829:=zu 54 1 [52,38,22] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2862:=zl 55 0 [54,53,51,63,23] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2959:=zu 57 0 [59,61,25] (by decide)
  have Z2961:=zu 57 0 [59,49,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3158:=m.sepC 61 (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3180:=zl 61 0 [60,63,57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  have Z3188:=zu 61 1 [60,63,29] (by decide)
  have Z3193:=zu 61 1 [60,53,29] (by decide)
  have Z3195:=zu 61 1 [63,57,53] (by decide)
  have Z3197:=zu 61 1 [63,57,29] (by decide)
  have Z3199:=zu 61 1 [63,53,29] (by decide)
  have Z3202:=zu 61 1 [57,53,29] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3239:=zu 62 1 [63,60,54] (by decide)
  intro h16 h36 h56 h60 h78 h92 h94 h110 h112 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u30 := (R u94 (m.sepC 29 (by decide)) 94)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u111 := (R u112 (R u109 (R u107 (zu 46 1 [47,44,42] (by decide)) 107) 109) 112)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s29262 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(m.conC 1 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z936,(R (zp true [7,35,37] [] 0 0 (by decide)) u36 36),Z936,Z936⟩,⟨Z1611,(R (zp true [14,35,37] [] 0 0 (by decide)) u36 36),Z1611,Z1611⟩,⟨bk113.2.2.1.2.2.2,(zp false [3,9,63] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z187,(R (zp true [13,28] [32] 0 1 (by decide)) u78 78),Z187,Z187⟩,⟨(R u94 Z1129 94),(zp true [11,22,41] [] 0 0 (by decide)),(R u94 Z1129 94),(R u94 Z1129 94)⟩,⟨bk45.1.1.2.2.2.2,(zp true [21,26,28] [] 0 0 (by decide)),bk45.1.1.2.2.2.2,bk45.1.1.2.2.2.2⟩,⟨Z2991,(zp false [9,30,63] [] 0 0 (by decide)),Z2991,Z2991⟩⟩,⟨⟨(R u16 Z355 16),(zp true [31,38] [32] 0 1 (by decide)),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R Z1253 u120 120),(R (zp true [13,19,28] [] 0 0 (by decide)) u78 78),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2175,(zp true [22,41,61] [] 0 0 (by decide)),Z2175,Z2175⟩,(zu 62 1 [63,58,30] (by decide))⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [7,14,61] [] 0 0 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R (R u92 Z1464 92) u124 124),(R (zp true [13,37,61] [] 0 0 (by decide)) u78 78),(R (R u92 Z1464 92) u124 124),(R (R u92 Z1464 92) u124 124)⟩,⟨(R u112 (R (R Z2482 u110 110) u111 111) 112),(R (zp true [28,35,61] [] 0 0 (by decide)) u36 36),(R u112 (R (R Z2482 u110 110) u111 111) 112),(R u112 (R (R Z2482 u110 110) u111 111) 112)⟩,(zb 26 1 (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(zp true [7,11] [32] 0 1 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z993,(R (zp true [11,13,22] [] 0 0 (by decide)) u78 78),Z993,Z993⟩,⟨(R u94 Z1655 94),(R (zp true [19,21,35] [] 0 0 (by decide)) u36 36),(R u94 Z1655 94),(R u94 Z1655 94)⟩,⟨(R Z2784 u120 120),(zp false [5,9,23] [] 0 0 (by decide)),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨bk65.2.2.1.1.1,(zp true [14,28] [32] 0 1 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1165,(zp true [11,26,38] [] 0 0 (by decide)),Z1165,Z1165⟩,⟨Z1968,(zp true [21,31,62] [] 0 0 (by decide)),Z1968,Z1968⟩,⟨bk107.2.2.2.2.2.2,(zp false [17,53,63] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨Z383,(zp true [38,61] [32] 0 1 (by decide)),Z383,Z383⟩,⟨Z1317,(R (zp true [13,21,41] [] 0 0 (by decide)) u78 78),Z1317,Z1317⟩,⟨bk43.1.2.1.2.2.1,(zp true [25,31,37] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,(R u56 (zu 63 0 [61,55,31] (by decide)) 56)⟩,⟨⟨bk109.1.1.1.1.1,(zp true [7,21,26] [] 0 0 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1518,(zp true [14,19,61] [] 0 0 (by decide)),Z1518,Z1518⟩,⟨bk113.1.1.2.2.2.2,(zp true [31,38,41] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(zb 33 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(R (zp true [7,35] [32] 0 1 (by decide)) u36 36),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1027,(zp true [11,14,28] [] 0 0 (by decide)),Z1027,Z1027⟩,⟨Z1768,(zp true [19,28,31] [] 0 0 (by decide)),Z1768,Z1768⟩,⟨(R Z2838 u120 120),(zp false [5,23,51] [] 0 0 (by decide)),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨(R Z295 u78 78),(zp true [19,62] [32] 0 1 (by decide)),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1196,(zp true [11,31,62] [] 0 0 (by decide)),Z1196,Z1196⟩,⟨Z2021,(R (zp true [22,25,35] [] 0 0 (by decide)) u36 36),Z2021,Z2021⟩,⟨bk45.2.2.2.2.2.2,(zp false [23,24,53] [] 0 0 (by decide)),bk45.2.2.2.2.2.2,bk45.2.2.2.2.2.2⟩⟩,⟨⟨Z455,(zp true [7,11,31] [] 0 0 (by decide)),Z455,Z455⟩,⟨(R u92 Z1348 92),(R (zp true [13,25,37] [] 0 0 (by decide)) u78 78),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨bk43.2.1.2.1.1,(zp true [26,28,31] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(zb 7 4 (by decide))⟩,⟨⟨(R Z776 u111 111),(zp true [7,22,61] [] 0 0 (by decide)),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u94 (R Z1571 u78 78) 94),(zp true [14,22,41] [] 0 0 (by decide)),(R u94 (R Z1571 u78 78) 94),(R u94 (R Z1571 u78 78) 94)⟩,⟨bk113.1.2.2.2.2.1,(zp true [37,38,41] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(zb 42 0 (by decide))⟩⟩,⟨⟨⟨Z158,(zp true [11,31] [16] 1 0 (by decide)),Z158,Z158⟩,⟨Z1090,(zp true [11,21,26] [] 0 0 (by decide)),Z1090,Z1090⟩,⟨Z1833,(zp true [19,41,61] [] 0 0 (by decide)),Z1833,Z1833⟩,⟨(R u56 Z2866 56),(zp false [6,30,57] [] 0 0 (by decide)),(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨Z334,(zp true [26,62] [32] 0 1 (by decide)),Z334,Z334⟩,⟨(R u56 Z1219 56),(R (zp true [13,14,21] [] 0 0 (by decide)) u78 78),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u56 Z2059 56),(zp true [22,28,41] [] 0 0 (by decide)),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R Z3184 u30 30),(zp false [23,57,63] [] 0 0 (by decide)),(R Z3184 u30 30),(R Z3184 u30 30)⟩⟩,⟨⟨(R Z508 u78 78),(R (zp true [7,13,37] [] 0 0 (by decide)) u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u92 Z1394 92),(R (zp true [13,28,41] [] 0 0 (by decide)) u78 78),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨bk109.1.2.2.1.1,(zp true [26,37,41] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zb 18 0 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [7,26,41] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1587,(zp true [14,26,38] [] 0 0 (by decide)),Z1587,Z1587⟩,⟨bk113.2.1.1.1.2.1,(zp false [20,23] [40] 1 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,(zb 55 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 61 2 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z960,(R (zp true [7,35,62] [] 0 0 (by decide)) u36 36),Z960,Z960⟩,⟨Z1615,(R (zp true [14,35,62] [] 0 0 (by decide)) u36 36),Z1615,Z1615⟩,⟨Z2734,(zp false [3,18,23] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨Z191,(R (R (zp true [13,35] [16] 1 0 (by decide)) u36 36) u78 78),Z191,Z191⟩,⟨Z1137,(zp true [11,25,28] [] 0 0 (by decide)),Z1137,Z1137⟩,⟨bk109.1.1.2.1.2,(zp true [21,26,61] [] 0 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨(R Z2995 u124 124),(zp false [9,54,63] [] 0 0 (by decide)),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z360,(zp true [31,61] [32] 0 1 (by decide)),Z360,Z360⟩,⟨Z1281,(R (zp true [13,19,38] [] 0 0 (by decide)) u78 78),Z1281,Z1281⟩,⟨(R Z2202 u110 110),(R (zp true [25,26,35] [] 0 0 (by decide)) u36 36),(R Z2202 u110 110),(R Z2202 u110 110)⟩,(R (zl 62 1 [63,60,54,46,30] (by decide)) u111 111)⟩,⟨⟨(R Z589 u28 28),(zp true [7,19,25] [] 0 0 (by decide)),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R Z1488 u30 30),(R (zp true [13,38,62] [] 0 0 (by decide)) u78 78),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u112 (R (R Z2486 u80 80) u111 111) 112),(zp true [28,38,41] [] 0 0 (by decide)),(R u112 (R (R Z2486 u80 80) u111 111) 112),(R u112 (R (R Z2486 u80 80) u111 111) 112)⟩,(zb 28 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1001,(R (zp true [11,13,31] [] 0 0 (by decide)) u78 78),Z1001,Z1001⟩,⟨(R u94 (R u92 Z1664 92) 94),(zp true [19,22,26] [] 0 0 (by decide)),(R u94 (R u92 Z1664 92) 94),(R u94 (R u92 Z1664 92) 94)⟩,⟨(R u56 Z2795 56),(zp false [5,9,57] [] 0 0 (by decide)),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z262,(R (zp true [14,35] [32] 0 1 (by decide)) u36 36),Z262,Z262⟩,⟨Z1178,(zp true [11,28,31] [] 0 0 (by decide)),Z1178,Z1178⟩,⟨Z1982,(R (zp true [21,35,61] [] 0 0 (by decide)) u36 36),Z1982,Z1982⟩,⟨(R u60 Z3063 60),(zp false [18,23,53] [] 0 0 (by decide)),(R u60 Z3063 60),(R u60 Z3063 60)⟩⟩,⟨⟨Z391,(zp true [41,61] [32] 0 1 (by decide)),Z391,Z391⟩,⟨(R (R Z1333 u28 28) u30 30),(R (zp true [13,22,28] [] 0 0 (by decide)) u78 78),(R (R Z1333 u28 28) u30 30),(R (R Z1333 u28 28) u30 30)⟩,⟨bk107.1.2.2.2.1.2,(zp true [25,31,62] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,(R u112 (zu 63 1 [62,47,31] (by decide)) 112)⟩,⟨⟨(R u16 Z672 16),(zp true [7,21,37] [] 0 0 (by decide)),(R u16 Z672 16),(R u16 Z672 16)⟩,⟨(R u94 Z1550 94),(R (zp true [14,21,35] [] 0 0 (by decide)) u36 36),(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R u113 Z2521 113),(zp true [31,41,62] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(zb 37 3 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zp true [7,61] [16] 0 0 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R u92 Z1032 92),(zp true [11,14,38] [] 0 0 (by decide)),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z1775,(zp true [19,31,37] [] 0 0 (by decide)),Z1775,Z1775⟩,⟨(R u56 Z2844 56),(zp false [5,23,63] [] 0 0 (by decide)),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R Z299 u78 78),(R (zp true [22,35] [32] 0 1 (by decide)) u36 36),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1201,(R (zp true [11,35,61] [] 0 0 (by decide)) u36 36),Z1201,Z1201⟩,⟨Z2029,(zp true [22,25,62] [] 0 0 (by decide)),Z2029,Z2029⟩,⟨bk45.2.2.1.2.2.1,(zp false [23,30,63] [] 0 0 (by decide)),bk45.2.2.1.2.2.1,bk45.2.2.1.2.2.1⟩⟩,⟨⟨Z474,(zp true [7,11,41] [] 0 0 (by decide)),Z474,Z474⟩,⟨(R u94 Z1352 94),(R (zp true [13,26,28] [] 0 0 (by decide)) u78 78),(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨bk107.2.1.2.1.1,(zp true [26,28,61] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(zb 13 1 (by decide))⟩,⟨⟨(R u16 Z782 16),(zp true [7,25,31] [] 0 0 (by decide)),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1575,(zp true [14,25,28] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨bk113.1.2.2.2.2.2,(zp true [38,41,62] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zb 44 0 (by decide))⟩⟩,⟨⟨⟨(R Z167 u36 36),(zp true [11,37] [32] 0 1 (by decide)),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1095,(zp true [11,21,37] [] 0 0 (by decide)),Z1095,Z1095⟩,⟨Z1875,(zp true [21,22,28] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨bk113.2.2.2.2.1.2,(zp false [6,57,63] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨Z341,(R (zp true [28,35] [32] 0 1 (by decide)) u36 36),Z341,Z341⟩,⟨Z1229,(R (zp true [13,14,28] [] 0 0 (by decide)) u78 78),Z1229,Z1229⟩,⟨(R u112 Z2084 112),(zp true [22,31,37] [] 0 0 (by decide)),(R u112 Z2084 112),(R u112 Z2084 112)⟩,⟨(R u94 Z3197 94),(zp false [30,54,63] [] 0 0 (by decide)),(R u94 Z3197 94),(R u94 Z3197 94)⟩⟩,⟨⟨Z512,(R (zp true [7,13,62] [] 0 0 (by decide)) u78 78),Z512,Z512⟩,⟨(R u92 Z1441 92),(R (zp true [13,31,37] [] 0 0 (by decide)) u78 78),(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨bk109.2.1.2.1.1,(zp true [26,41,61] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zb 20 1 (by decide))⟩,⟨⟨Z894,(R (zp true [7,28,35] [] 0 0 (by decide)) u36 36),Z894,Z894⟩,⟨Z1591,(zp true [14,28,31] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨(R u60 (R u56 Z2646 56) 60),(zp false [20,39] [40] 1 0 (by decide)),(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩,(m.conC 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 62 0 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z979,(zp true [7,38,41] [] 0 0 (by decide)),Z979,Z979⟩,⟨Z1620,(zp true [14,38,61] [] 0 0 (by decide)),Z1620,Z1620⟩,⟨(R u56 Z2750 56),(zp false [3,23,57] [] 0 0 (by decide)),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(R (zp true [13,37] [32] 0 1 (by decide)) u78 78),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨(R u94 Z1141 94),(zp true [11,25,38] [] 0 0 (by decide)),(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨Z1944,(zp true [21,28,38] [] 0 0 (by decide)),Z1944,Z1944⟩,⟨Z2999,(zp false [17,20,23] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨Z366,(R (zp true [35,38] [32] 0 1 (by decide)) u36 36),Z366,Z366⟩,⟨Z1293,(R (zp true [13,21,22] [] 0 0 (by decide)) u78 78),Z1293,Z1293⟩,⟨(R Z2206 u110 110),(zp true [25,26,62] [] 0 0 (by decide)),(R Z2206 u110 110),(R Z2206 u110 110)⟩,(R u60 (zu 63 0 [62,61,59] (by decide)) 60)⟩,⟨⟨Z606,(R (zp true [7,19,35] [] 0 0 (by decide)) u36 36),Z606,Z606⟩,⟨Z1492,(zp true [14,19,21] [] 0 0 (by decide)),Z1492,Z1492⟩,⟨bk113.1.1.1.2.2.2,(R (zp true [31,35,37] [] 0 0 (by decide)) u36 36),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(m.conC 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zp true [7,19] [32] 0 1 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R u92 Z1017 92),(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(zp true [19,22,61] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,⟨Z2828,(zp false [5,17,30] [] 0 0 (by decide)),Z2828,Z2828⟩⟩,⟨⟨Z270,(zp true [14,61] [32] 0 1 (by decide)),Z270,Z270⟩,⟨Z1183,(zp true [11,28,41] [] 0 0 (by decide)),Z1183,Z1183⟩,⟨(R Z1991 u110 110),(zp true [21,37,61] [] 0 0 (by decide)),(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨(R u60 (R Z3076 u28 28) 60),(zp false [18,51,54] [] 0 0 (by decide)),(R u60 (R Z3076 u28 28) 60),(R u60 (R Z3076 u28 28) 60)⟩⟩,⟨⟨(R Z400 u80 80),(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u94 Z1338 94),(R (zp true [13,22,38] [] 0 0 (by decide)) u78 78),(R u94 Z1338 94),(R u94 Z1338 94)⟩,⟨bk107.1.2.2.1.2.2,(R (zp true [25,35,61] [] 0 0 (by decide)) u36 36),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(m.conC 3 (by decide))⟩,⟨⟨Z724,(zp true [7,21,62] [] 0 0 (by decide)),Z724,Z724⟩,⟨(R u94 Z1558 94),(zp true [14,21,61] [] 0 0 (by decide)),(R u94 Z1558 94),(R u94 Z1558 94)⟩,⟨bk49.1.2.1.2.1,(R (zp true [35,37,61] [] 0 0 (by decide)) u36 36),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zb 38 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zp true [7,62] [16] 1 0 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1042,(zp true [11,19,21] [] 0 0 (by decide)),Z1042,Z1042⟩,⟨Z1781,(zp true [19,31,62] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨(R u56 Z2852 56),(zp false [5,39,53] [] 0 0 (by decide)),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z309,(zp true [25,31] [16] 1 0 (by decide)),Z309,Z309⟩,⟨Z1206,(zp true [11,37,62] [] 0 0 (by decide)),Z1206,Z1206⟩,⟨(R Z2043 u111 111),(zp true [22,26,37] [] 0 0 (by decide)),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨bk109.2.2.2.2.1,(zp false [23,51,53] [] 0 0 (by decide)),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨Z489,(R (zp true [7,13,19] [] 0 0 (by decide)) u78 78),Z489,Z489⟩,⟨(R Z1381 u28 28),(R (zp true [13,26,38] [] 0 0 (by decide)) u78 78),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨bk45.1.2.2.2.1,(zp true [26,31,38] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(zb 14 0 (by decide))⟩,⟨⟨(R u16 Z789 16),(zp true [7,25,41] [] 0 0 (by decide)),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1579,(zp true [14,25,38] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨bk49.2.1.1.1.1,(zp false [5,23] [40] 1 0 (by decide)),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩,(m.conC 10 (by decide))⟩⟩,⟨⟨⟨Z177,(zp true [11,62] [32] 0 1 (by decide)),Z177,Z177⟩,⟨Z1101,(zp true [11,21,62] [] 0 0 (by decide)),Z1101,Z1101⟩,⟨Z1884,(zp true [21,22,38] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨(R u60 Z2958 60),(zp false [9,17,57] [] 0 0 (by decide)),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z345,(zp true [28,62] [16] 1 0 (by decide)),Z345,Z345⟩,⟨Z1235,(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),Z1235,Z1235⟩,⟨(R Z2098 u120 120),(zp true [22,31,62] [] 0 0 (by decide)),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨Z3211,(zp false [39,53,63] [] 0 0 (by decide)),Z3211,Z3211⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [7,14,25] [] 0 0 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R u92 Z1447 92),(R (zp true [13,31,62] [] 0 0 (by decide)) u78 78),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨bk45.2.1.2.1.2.2,(zp true [28,31,37] [] 0 0 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,(zb 22 3 (by decide))⟩,⟨⟨Z908,(zp true [7,28,61] [] 0 0 (by decide)),Z908,Z908⟩,⟨Z1602,(zp true [14,28,61] [] 0 0 (by decide)),Z1602,Z1602⟩,⟨(R (R Z2679 u120 120) u124 124),(zp false [20,57] [40] 1 0 (by decide)),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩,(zb 59 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 62 3 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z986,(zp true [7,61,62] [] 0 0 (by decide)),Z986,Z986⟩,⟨Z1634,(zp true [19,21,25] [] 0 0 (by decide)),Z1634,Z1634⟩,⟨Z2780,(zp false [3,53,57] [] 0 0 (by decide)),Z2780,Z2780⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(R (zp true [13,61] [16] 1 0 (by decide)) u78 78),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1155,(zp true [11,26,28] [] 0 0 (by decide)),Z1155,Z1155⟩,⟨Z1964,(zp true [21,31,37] [] 0 0 (by decide)),Z1964,Z1964⟩,⟨(R u60 bk43.2.2.2.1.2.1 60),(zp false [17,23,51] [] 0 0 (by decide)),(R u60 bk43.2.2.2.1.2.1 60),(R u60 bk43.2.2.2.1.2.1 60)⟩⟩,⟨⟨(R u16 Z371 16),(R (zp true [35,62] [32] 0 1 (by decide)) u36 36),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1305,(R (zp true [13,21,31] [] 0 0 (by decide)) u78 78),Z1305,Z1305⟩,⟨bk43.1.2.2.2.1.1,(zp true [25,28,41] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,(R u60 (zu 63 0 [62,59,31] (by decide)) 60)⟩,⟨⟨bk45.1.1.1.1.2.1,(zp true [7,19,61] [] 0 0 (by decide)),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨(R u94 Z1498 94),(zp true [14,19,31] [] 0 0 (by decide)),(R u94 Z1498 94),(R u94 Z1498 94)⟩,⟨bk113.1.1.2.2.1,(R (zp true [31,35,62] [] 0 0 (by decide)) u36 36),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zb 31 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zp true [7,28] [32] 0 1 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨(R u92 Z1023 92),(zp true [11,14,21] [] 0 0 (by decide)),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1731,(zp true [19,26,28] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨(R Z2834 u120 120),(zp false [5,20,53] [] 0 0 (by decide)),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z286,(R (zp true [19,35] [32] 0 1 (by decide)) u36 36),Z286,Z286⟩,⟨Z1192,(zp true [11,31,37] [] 0 0 (by decide)),Z1192,Z1192⟩,⟨Z1996,(zp true [21,61,62] [] 0 0 (by decide)),Z1996,Z1996⟩,⟨bk45.2.2.2.2.1.1,(zp false [20,23,63] [] 0 0 (by decide)),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [7,11,22] [] 0 0 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R u94 (R u92 Z1344 92) 94),(R (zp true [13,25,26] [] 0 0 (by decide)) u78 78),(R u94 (R u92 Z1344 92) 94),(R u94 (R u92 Z1344 92) 94)⟩,⟨bk107.2.1.1.2.1.2,(zp true [25,38,61] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(m.conC 11 (by decide))⟩,⟨⟨(R (R Z772 u80 80) u111 111),(zp true [7,22,31] [] 0 0 (by decide)),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u94 Z1567 94),(zp true [14,22,28] [] 0 0 (by decide)),(R u94 Z1567 94),(R u94 Z1567 94)⟩,⟨bk113.1.2.2.1.1,(R (zp true [35,38,62] [] 0 0 (by decide)) u36 36),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(zb 41 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zp true [11,19] [32] 0 1 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1065,(zp true [11,19,41] [] 0 0 (by decide)),Z1065,Z1065⟩,⟨bk43.1.1.2.2.2.1,(R (zp true [19,35,62] [] 0 0 (by decide)) u36 36),bk43.1.1.2.2.2.1,bk43.1.1.2.2.2.1⟩,⟨(R u56 Z2861 56),(zp false [5,53,63] [] 0 0 (by decide)),(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨Z329,(R (zp true [26,35] [32] 0 1 (by decide)) u36 36),Z329,Z329⟩,⟨(R u56 Z1211 56),(zp true [11,41,61] [] 0 0 (by decide)),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R Z2048 u111 111),(zp true [22,26,62] [] 0 0 (by decide)),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z3179,(zp false [23,53,54] [] 0 0 (by decide)),Z3179,Z3179⟩⟩,⟨⟨Z501,(R (zp true [7,13,26] [] 0 0 (by decide)) u78 78),Z501,Z501⟩,⟨(R Z1385 u28 28),(R (zp true [13,28,31] [] 0 0 (by decide)) u78 78),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨bk45.1.2.1.2.1,(R (zp true [26,35,37] [] 0 0 (by decide)) u36 36),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,(zb 17 1 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [7,26,31] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1583,(zp true [14,26,28] [] 0 0 (by decide)),Z1583,Z1583⟩,⟨bk113.2.1.2.1.1,(zp false [9,20] [40] 1 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,(zb 48 4 (by decide))⟩⟩,⟨⟨⟨Z183,(R (zp true [13,25] [32] 0 0 (by decide)) u78 78),Z183,Z183⟩,⟨Z1108,(zp true [11,22,31] [] 0 0 (by decide)),Z1108,Z1108⟩,⟨Z1888,(zp true [21,25,31] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨Z2965,(zp false [9,23,53] [] 0 0 (by decide)),Z2965,Z2965⟩⟩,⟨⟨Z349,(R (zp true [31,35] [32] 0 1 (by decide)) u36 36),Z349,Z349⟩,⟨Z1244,(R (zp true [13,19,21] [] 0 0 (by decide)) u78 78),Z1244,Z1244⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp true [22,35,62] [] 0 0 (by decide)) u36 36),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z3236,(zp false [53,54,57] [] 0 0 (by decide)),Z3236,Z3236⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (zp true [7,14,35] [] 0 0 (by decide)) u36 36),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R u92 Z1456 92),(R (R (zp true [13,35,61] [] 0 0 (by decide)) u36 36) u78 78),(R u92 Z1456 92),(R u92 Z1456 92)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp true [28,31,62] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zb 25 2 (by decide))⟩,⟨⟨Z931,(zp true [7,31,38] [] 0 0 (by decide)),Z931,Z931⟩,⟨Z1607,(zp true [14,31,38] [] 0 0 (by decide)),Z1607,Z1607⟩,⟨bk113.2.2.1.2.1,(zp false [51,57] [40] 1 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩,(zb 59 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 61 0 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z941,(R (zp true [7,35,38] [] 0 0 (by decide)) u36 36),Z941,Z941⟩,⟨Z1612,(R (zp true [14,35,38] [] 0 0 (by decide)) u36 36),Z1612,Z1612⟩,⟨bk113.2.2.1.2.2.1,(zp false [3,17,18] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z188,(R (zp true [13,31] [16] 1 0 (by decide)) u78 78),Z188,Z188⟩,⟨(R u94 Z1132 94),(zp true [11,22,61] [] 0 0 (by decide)),(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨bk45.1.1.2.2.2.1,(zp true [21,26,31] [] 0 0 (by decide)),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,⟨Z2992,(zp false [9,39,54] [] 0 0 (by decide)),Z2992,Z2992⟩⟩,⟨⟨Z356,(zp true [31,41] [16] 1 0 (by decide)),Z356,Z356⟩,⟨Z1254,(R (zp true [13,19,31] [] 0 0 (by decide)) u78 78),Z1254,Z1254⟩,⟨Z2176,(zp true [22,41,62] [] 0 0 (by decide)),Z2176,Z2176⟩,(zu 62 1 [63,54,30] (by decide))⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [7,14,62] [] 0 0 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R (R u92 Z1465 92) u124 124),(R (zp true [13,37,62] [] 0 0 (by decide)) u78 78),(R (R u92 Z1465 92) u124 124),(R (R u92 Z1465 92) u124 124)⟩,⟨(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112),(R (zp true [28,35,62] [] 0 0 (by decide)) u36 36),(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112)⟩,(zb 26 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(R (zp true [7,13] [16] 0 0 (by decide)) u78 78),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z995,(R (zp true [11,13,25] [] 0 0 (by decide)) u78 78),Z995,Z995⟩,⟨(R u92 Z1656 92),(zp true [19,21,41] [] 0 0 (by decide)),(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨Z2785,(zp false [5,9,51] [] 0 0 (by decide)),Z2785,Z2785⟩⟩,⟨⟨Z244,(zp true [14,31] [16] 0 0 (by decide)),Z244,Z244⟩,⟨Z1167,(zp true [11,26,41] [] 0 0 (by decide)),Z1167,Z1167⟩,⟨Z1969,(R (zp true [21,35,37] [] 0 0 (by decide)) u36 36),Z1969,Z1969⟩,⟨bk107.2.2.2.2.2.1,(zp false [17,57,63] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨Z385,(zp true [38,62] [32] 0 1 (by decide)),Z385,Z385⟩,⟨Z1327,(R (zp true [13,21,61] [] 0 0 (by decide)) u78 78),Z1327,Z1327⟩,⟨bk43.2.1.1.2.1.2,(zp true [25,31,38] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,(R u60 (R u56 (zu 63 0 [59,55,31] (by decide)) 56) 60)⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [7,21,28] [] 0 0 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨(R u94 Z1546 94),(zp true [14,19,62] [] 0 0 (by decide)),(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨bk113.1.1.2.2.2.1,(zp true [31,38,61] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,(zb 33 5 (by decide))⟩⟩,⟨⟨⟨Z87,(zp true [7,37] [32] 0 1 (by decide)),Z87,Z87⟩,⟨(R u92 Z1029 92),(zp true [11,14,31] [] 0 0 (by decide)),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1771,(R (zp true [19,28,35] [] 0 0 (by decide)) u36 36),Z1771,Z1771⟩,⟨(R u56 Z2841 56),(zp false [5,23,53] [] 0 0 (by decide)),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z296,(zp true [21,38] [32] 0 1 (by decide)),Z296,Z296⟩,⟨Z1197,(R (zp true [11,35,37] [] 0 0 (by decide)) u36 36),Z1197,Z1197⟩,⟨Z2025,(zp true [22,25,37] [] 0 0 (by decide)),Z2025,Z2025⟩,⟨bk45.2.2.2.2.2.1,(zp false [23,24,57] [] 0 0 (by decide)),bk45.2.2.2.2.2.1,bk45.2.2.2.2.2.1⟩⟩,⟨⟨Z459,(R (zp true [7,11,35] [] 0 0 (by decide)) u36 36),Z459,Z459⟩,⟨(R u92 Z1349 92),(R (zp true [13,25,41] [] 0 0 (by decide)) u78 78),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u60 bk43.2.2.1.1.1 60),(zp true [26,28,37] [] 0 0 (by decide)),(R u60 bk43.2.2.1.1.1 60),(R u60 bk43.2.2.1.1.1 60)⟩,(zb 11 4 (by decide))⟩,⟨⟨(R u16 Z778 16),(zp true [7,22,62] [] 0 0 (by decide)),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1572,(zp true [14,22,61] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk113.1.2.2.2.1,(zp true [37,41,61] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(zb 42 1 (by decide))⟩⟩,⟨⟨⟨Z162,(zp true [11,31] [32] 0 1 (by decide)),Z162,Z162⟩,⟨Z1091,(zp true [11,21,28] [] 0 0 (by decide)),Z1091,Z1091⟩,⟨Z1864,(zp true [19,41,62] [] 0 0 (by decide)),Z1864,Z1864⟩,⟨bk49.2.2.2.1.1,(zp false [6,51,54] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z335,(zp true [28,31] [16] 1 0 (by decide)),Z335,Z335⟩,⟨(R u56 Z1220 56),(R (zp true [13,14,22] [] 0 0 (by decide)) u78 78),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u56 Z2065 56),(zp true [22,28,61] [] 0 0 (by decide)),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u94 Z3188 94),(zp false [24,30,54] [] 0 0 (by decide)),(R u94 Z3188 94),(R u94 Z3188 94)⟩⟩,⟨⟨Z509,(R (zp true [7,13,38] [] 0 0 (by decide)) u78 78),Z509,Z509⟩,⟨(R u92 Z1395 92),(R (zp true [13,28,61] [] 0 0 (by decide)) u78 78),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨bk109.1.2.1.2.2.1,(zp true [26,37,61] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zb 18 1 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [7,26,61] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1588,(zp true [14,26,41] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨Z2628,(zp false [20,24] [40] 1 0 (by decide)),Z2628,Z2628⟩,(zb 55 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 61 3 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z967,(zp true [7,37,41] [] 0 0 (by decide)),Z967,Z967⟩,⟨Z1616,(zp true [14,37,41] [] 0 0 (by decide)),Z1616,Z1616⟩,⟨(R u56 Z2737 56),(zp false [3,18,51] [] 0 0 (by decide)),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z192,(R (R (zp true [13,35] [32] 0 0 (by decide)) u36 36) u78 78),Z192,Z192⟩,⟨(R u94 Z1138 94),(zp true [11,25,31] [] 0 0 (by decide)),(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨bk109.1.1.2.2.2.1,(zp true [21,28,31] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R Z2996 u124 124),(zp false [9,57,63] [] 0 0 (by decide)),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u16 Z361 16),(zp true [31,62] [16] 1 0 (by decide)),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1284,(R (zp true [13,19,41] [] 0 0 (by decide)) u78 78),Z1284,Z1284⟩,⟨(R Z2203 u110 110),(zp true [25,26,37] [] 0 0 (by decide)),(R Z2203 u110 110),(R Z2203 u110 110)⟩,(R (zl 62 1 [63,58,54,46,30] (by decide)) u111 111)⟩,⟨⟨Z593,(zp true [7,19,26] [] 0 0 (by decide)),Z593,Z593⟩,⟨(R Z1489 u30 30),(R (zp true [13,41,61] [] 0 0 (by decide)) u78 78),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u49 Z2505 49),(zp true [28,41,61] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zb 28 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zp true [7,14] [16] 1 0 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1002,(R (R (zp true [11,13,35] [] 0 0 (by decide)) u36 36) u78 78),Z1002,Z1002⟩,⟨(R u94 Z1666 94),(zp true [19,22,31] [] 0 0 (by decide)),(R u94 Z1666 94),(R u94 Z1666 94)⟩,⟨(R u56 Z2796 56),(zp false [5,9,63] [] 0 0 (by decide)),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z263,(zp true [14,37] [32] 0 1 (by decide)),Z263,Z263⟩,⟨Z1179,(R (zp true [11,28,35] [] 0 0 (by decide)) u36 36),Z1179,Z1179⟩,⟨Z1985,(R (zp true [21,35,62] [] 0 0 (by decide)) u36 36),Z1985,Z1985⟩,⟨(R u60 Z3073 60),(zp false [18,24,57] [] 0 0 (by decide)),(R u60 Z3073 60),(R u60 Z3073 60)⟩⟩,⟨⟨Z392,(zp true [41,62] [32] 0 1 (by decide)),Z392,Z392⟩,⟨(R u94 (R u92 Z1334 92) 94),(R (zp true [13,22,31] [] 0 0 (by decide)) u78 78),(R u94 (R u92 Z1334 92) 94),(R u94 (R u92 Z1334 92) 94)⟩,⟨bk107.2.1.1.1.1,(R (zp true [25,35,37] [] 0 0 (by decide)) u36 36),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(R u112 (zu 63 1 [61,47,31] (by decide)) 112)⟩,⟨⟨(R u16 Z673 16),(zp true [7,21,38] [] 0 0 (by decide)),(R u16 Z673 16),(R u16 Z673 16)⟩,⟨(R u94 Z1552 94),(zp true [14,21,37] [] 0 0 (by decide)),(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨Z2522,(zp true [31,61,62] [] 0 0 (by decide)),Z2522,Z2522⟩,(zb 37 4 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zp true [7,61] [16] 1 0 (by decide)),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨(R u92 Z1033 92),(zp true [11,14,41] [] 0 0 (by decide)),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z1778,(zp true [19,31,38] [] 0 0 (by decide)),Z1778,Z1778⟩,⟨(R u56 Z2845 56),(zp false [5,24,53] [] 0 0 (by decide)),(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨Z300,(zp true [22,37] [16] 1 0 (by decide)),Z300,Z300⟩,⟨Z1202,(R (zp true [11,35,62] [] 0 0 (by decide)) u36 36),Z1202,Z1202⟩,⟨Z2032,(zp true [22,26,28] [] 0 0 (by decide)),Z2032,Z2032⟩,⟨bk109.2.2.2.1.2.2,(zp false [23,33,54] [] 0 0 (by decide)),bk109.2.2.2.1.2.2,bk109.2.2.2.1.2.2⟩⟩,⟨⟨Z475,(zp true [7,11,61] [] 0 0 (by decide)),Z475,Z475⟩,⟨Z1353,(R (zp true [13,26,31] [] 0 0 (by decide)) u78 78),Z1353,Z1353⟩,⟨(R u112 bk107.2.1.2.2.2.1 112),(zp true [26,28,62] [] 0 0 (by decide)),(R u112 bk107.2.1.2.2.2.1 112),(R u112 bk107.2.1.2.2.2.1 112)⟩,(zb 13 2 (by decide))⟩,⟨⟨(R u16 Z783 16),(R (zp true [7,25,35] [] 0 0 (by decide)) u36 36),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1576,(zp true [14,25,31] [] 0 0 (by decide)),Z1576,Z1576⟩,⟨bk113.1.2.1.2.1,(zp true [41,61,62] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(zb 44 1 (by decide))⟩⟩,⟨⟨⟨Z172,(zp true [11,38] [32] 0 1 (by decide)),Z172,Z172⟩,⟨Z1096,(zp true [11,21,38] [] 0 0 (by decide)),Z1096,Z1096⟩,⟨Z1876,(zp true [21,22,31] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨Z2942,(zp false [9,17,20] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨Z342,(zp true [28,38] [32] 0 1 (by decide)),Z342,Z342⟩,⟨Z1230,(R (zp true [13,14,31] [] 0 0 (by decide)) u78 78),Z1230,Z1230⟩,⟨(R u112 Z2086 112),(zp true [22,31,38] [] 0 0 (by decide)),(R u112 Z2086 112),(R u112 Z2086 112)⟩,⟨(R u94 Z3199 94),(zp false [30,57,63] [] 0 0 (by decide)),(R u94 Z3199 94),(R u94 Z3199 94)⟩⟩,⟨⟨bk43.1.1.1.1.1,(zp true [7,14,19] [] 0 0 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R u92 Z1442 92),(R (zp true [13,31,38] [] 0 0 (by decide)) u78 78),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),(zp true [26,41,62] [] 0 0 (by decide)),(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩,(zb 20 5 (by decide))⟩,⟨⟨Z904,(zp true [7,28,37] [] 0 0 (by decide)),Z904,Z904⟩,⟨Z1592,(R (zp true [14,28,35] [] 0 0 (by decide)) u36 36),Z1592,Z1592⟩,⟨(R (R Z2675 u120 120) u124 124),(zp false [20,51] [40] 1 0 (by decide)),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩,(zb 55 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(m.conC 6 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z983,(zp true [7,38,62] [] 0 0 (by decide)),Z983,Z983⟩,⟨Z1624,(zp true [14,41,61] [] 0 0 (by decide)),Z1624,Z1624⟩,⟨Z2754,(zp false [3,24,53] [] 0 0 (by decide)),Z2754,Z2754⟩⟩,⟨⟨bk1.2.2.1.1.1,(R (zp true [13,38] [32] 0 1 (by decide)) u78 78),bk1.2.2.1.1.1,bk1.2.2.1.1.1⟩,⟨Z1144,(zp true [11,25,41] [] 0 0 (by decide)),Z1144,Z1144⟩,⟨Z1949,(zp true [21,28,61] [] 0 0 (by decide)),Z1949,Z1949⟩,⟨(R u60 bk43.2.2.2.2.1.1 60),(zp false [17,20,30] [] 0 0 (by decide)),(R u60 bk43.2.2.2.2.1.1 60),(R u60 bk43.2.2.2.2.1.1 60)⟩⟩,⟨⟨(R u16 Z367 16),(R (zp true [35,41] [32] 0 1 (by decide)) u36 36),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1301,(R (zp true [13,21,25] [] 0 0 (by decide)) u78 78),Z1301,Z1301⟩,⟨bk43.1.2.2.2.2.1,(zp true [25,28,31] [] 0 0 (by decide)),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,(R u56 (zu 63 0 [62,61,55] (by decide)) 56)⟩,⟨⟨(R Z613 u80 80),(zp true [7,19,37] [] 0 0 (by decide)),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u94 Z1493 94),(zp true [14,19,22] [] 0 0 (by decide)),(R u94 Z1493 94),(R u94 Z1493 94)⟩,⟨bk113.1.1.1.1.2.2,(R (zp true [31,35,38] [] 0 0 (by decide)) u36 36),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zb 31 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zp true [7,25] [16] 1 0 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨(R u92 Z1020 92),(R (zp true [11,13,61] [] 0 0 (by decide)) u78 78),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [19,25,35] [] 0 0 (by decide)) u36 36),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨Z2829,(zp false [5,17,53] [] 0 0 (by decide)),Z2829,Z2829⟩⟩,⟨⟨Z276,(zp true [14,62] [32] 0 1 (by decide)),Z276,Z276⟩,⟨Z1184,(zp true [11,28,61] [] 0 0 (by decide)),Z1184,Z1184⟩,⟨(R Z1993 u110 110),(zp true [21,37,62] [] 0 0 (by decide)),(R Z1993 u110 110),(R Z1993 u110 110)⟩,⟨(R u60 (R Z3077 u28 28) 60),(zp false [18,57,63] [] 0 0 (by decide)),(R u60 (R Z3077 u28 28) 60),(R u60 (R Z3077 u28 28) 60)⟩⟩,⟨⟨(R Z401 u80 80),(zp true [7,11,14] [] 0 0 (by decide)),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u94 Z1339 94),(R (zp true [13,22,41] [] 0 0 (by decide)) u78 78),(R u94 Z1339 94),(R u94 Z1339 94)⟩,⟨bk107.1.2.2.1.1,(R (zp true [25,35,62] [] 0 0 (by decide)) u36 36),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(zb 0 4 (by decide))⟩,⟨⟨(R u16 Z732 16),(zp true [7,22,25] [] 0 0 (by decide)),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u94 Z1560 94),(zp true [14,21,62] [] 0 0 (by decide)),(R u94 Z1560 94),(R u94 Z1560 94)⟩,⟨bk49.1.2.2.2.2.2,(R (zp true [35,37,62] [] 0 0 (by decide)) u36 36),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(zb 38 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zp true [7,62] [32] 0 1 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1044,(zp true [11,19,25] [] 0 0 (by decide)),Z1044,Z1044⟩,⟨Z1782,(R (zp true [19,35,37] [] 0 0 (by decide)) u36 36),Z1782,Z1782⟩,⟨(R u56 Z2853 56),(zp false [5,39,63] [] 0 0 (by decide)),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z310,(zp true [25,38] [32] 0 1 (by decide)),Z310,Z310⟩,⟨(R u56 Z1208 56),(zp true [11,38,41] [] 0 0 (by decide)),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R Z2044 u111 111),(zp true [22,26,38] [] 0 0 (by decide)),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨bk109.2.2.1.2.2.1,(zp false [23,51,54] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨Z495,(R (zp true [7,13,21] [] 0 0 (by decide)) u78 78),Z495,Z495⟩,⟨(R Z1382 u28 28),(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨bk45.2.1.1.1.1,(zp true [26,31,41] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,(zb 14 3 (by decide))⟩,⟨⟨(R u16 Z791 16),(zp true [7,25,61] [] 0 0 (by decide)),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨Z1580,(zp true [14,25,41] [] 0 0 (by decide)),Z1580,Z1580⟩,⟨bk113.2.1.2.1.2.2,(zp false [5,53] [40] 1 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(zb 48 0 (by decide))⟩⟩,⟨⟨⟨Z178,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),Z178,Z178⟩,⟨Z1102,(zp true [11,22,25] [] 0 0 (by decide)),Z1102,Z1102⟩,⟨Z1885,(zp true [21,22,41] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨(R u60 Z2959 60),(zp false [9,17,63] [] 0 0 (by decide)),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z346,(zp true [28,62] [32] 0 1 (by decide)),Z346,Z346⟩,⟨Z1238,(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),Z1238,Z1238⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp true [22,35,37] [] 0 0 (by decide)) u36 36),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z3232,(zp false [51,53,57] [] 0 0 (by decide)),Z3232,Z3232⟩⟩,⟨⟨bk43.1.1.1.2.2.2,(zp true [7,14,26] [] 0 0 (by decide)),bk43.1.1.1.2.2.2,bk43.1.1.1.2.2.2⟩,⟨(R u92 Z1450 92),(R (R (zp true [13,35,37] [] 0 0 (by decide)) u36 36) u78 78),(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨bk45.2.1.2.1.2.1,(zp true [28,31,38] [] 0 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,(zb 24 0 (by decide))⟩,⟨⟨Z920,(zp true [7,28,62] [] 0 0 (by decide)),Z920,Z920⟩,⟨Z1604,(zp true [14,28,62] [] 0 0 (by decide)),Z1604,Z1604⟩,⟨(R (R Z2680 u120 120) u124 124),(zp false [20,63] [40] 1 0 (by decide)),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩,(zb 59 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zb 62 4 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z989,(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),Z989,Z989⟩,⟨(R (R Z1647 u28 28) u30 30),(zp true [19,21,26] [] 0 0 (by decide)),(R (R Z1647 u28 28) u30 30),(R (R Z1647 u28 28) u30 30)⟩,⟨(R Z2781 u120 120),(zp false [3,57,63] [] 0 0 (by decide)),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(R (zp true [13,61] [32] 0 1 (by decide)) u78 78),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1160,(zp true [11,26,31] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨Z1965,(zp true [21,31,38] [] 0 0 (by decide)),Z1965,Z1965⟩,⟨bk43.2.2.2.2.2.1,(zp false [17,23,53] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨Z372,(zp true [37,41] [16] 1 0 (by decide)),Z372,Z372⟩,⟨Z1307,(R (R (zp true [13,21,35] [] 0 0 (by decide)) u36 36) u78 78),Z1307,Z1307⟩,⟨bk43.1.2.2.1.2.1,(zp true [25,28,61] [] 0 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,(R u56 (zu 63 0 [62,55,31] (by decide)) 56)⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [7,19,62] [] 0 0 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R u94 Z1500 94),(R (zp true [14,19,35] [] 0 0 (by decide)) u36 36),(R u94 Z1500 94),(R u94 Z1500 94)⟩,⟨bk113.1.1.2.1.2.1,(zp true [31,37,41] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zb 31 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zp true [7,31] [16] 1 0 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨(R u92 Z1024 92),(zp true [11,14,22] [] 0 0 (by decide)),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1748,(zp true [19,26,31] [] 0 0 (by decide)),Z1748,Z1748⟩,⟨(R Z2835 u120 120),(zp false [5,20,54] [] 0 0 (by decide)),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z289,(zp true [19,38] [32] 0 1 (by decide)),Z289,Z289⟩,⟨Z1193,(zp true [11,31,38] [] 0 0 (by decide)),Z1193,Z1193⟩,⟨Z2017,(zp true [22,25,26] [] 0 0 (by decide)),Z2017,Z2017⟩,⟨bk45.2.2.2.1.2.2,(zp false [20,30,53] [] 0 0 (by decide)),bk45.2.2.2.1.2.2,bk45.2.2.2.1.2.2⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zp true [7,11,25] [] 0 0 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R u94 (R u92 Z1345 92) 94),(R (zp true [13,25,28] [] 0 0 (by decide)) u78 78),(R u94 (R u92 Z1345 92) 94),(R u94 (R u92 Z1345 92) 94)⟩,⟨(R (R u107 Z2241 107) u111 111),(zp true [25,41,61] [] 0 0 (by decide)),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,(zb 3 4 (by decide))⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R (zp true [7,22,35] [] 0 0 (by decide)) u36 36),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u94 (R Z1568 u78 78) 94),(zp true [14,22,31] [] 0 0 (by decide)),(R u94 (R Z1568 u78 78) 94),(R u94 (R Z1568 u78 78) 94)⟩,⟨bk113.1.2.2.1.2.1,(R (zp true [35,41,61] [] 0 0 (by decide)) u36 36),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(zb 41 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zp true [11,25] [16] 1 0 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1070,(zp true [11,19,62] [] 0 0 (by decide)),Z1070,Z1070⟩,⟨bk107.1.1.2.1.2.2,(zp true [19,37,41] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨(R u56 Z2862 56),(zp false [5,57,63] [] 0 0 (by decide)),(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨Z330,(zp true [26,38] [32] 0 1 (by decide)),Z330,Z330⟩,⟨(R u56 Z1214 56),(zp true [11,41,62] [] 0 0 (by decide)),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2049,(zp true [22,28,31] [] 0 0 (by decide)),Z2049,Z2049⟩,⟨(R Z3180 u30 30),(zp false [23,53,57] [] 0 0 (by decide)),(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩,⟨⟨Z505,(R (zp true [7,13,28] [] 0 0 (by decide)) u78 78),Z505,Z505⟩,⟨(R u92 Z1387 92),(R (R (zp true [13,28,35] [] 0 0 (by decide)) u36 36) u78 78),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨bk45.2.1.1.2.2.2,(R (zp true [26,35,38] [] 0 0 (by decide)) u36 36),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(zb 17 3 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [7,26,35] [] 0 0 (by decide)) u36 36),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1584,(zp true [14,26,31] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨bk113.2.1.1.2.1,(zp false [17,20] [40] 1 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,(zb 48 5 (by decide))⟩⟩,⟨⟨⟨Z184,(R (zp true [13,26] [16] 1 0 (by decide)) u78 78),Z184,Z184⟩,⟨Z1111,(R (zp true [11,22,35] [] 0 0 (by decide)) u36 36),Z1111,Z1111⟩,⟨Z1889,(R (zp true [21,25,35] [] 0 0 (by decide)) u36 36),Z1889,Z1889⟩,⟨Z2971,(zp false [9,23,57] [] 0 0 (by decide)),Z2971,Z2971⟩⟩,⟨⟨Z350,(zp true [31,37] [16] 1 0 (by decide)),Z350,Z350⟩,⟨(R Z1249 u120 120),(R (zp true [13,19,22] [] 0 0 (by decide)) u78 78),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp true [22,37,41] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z3237,(zp false [53,57,63] [] 0 0 (by decide)),Z3237,Z3237⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [7,14,37] [] 0 0 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R (R u92 Z1461 92) u124 124),(R (R (zp true [13,35,62] [] 0 0 (by decide)) u36 36) u78 78),(R (R u92 Z1461 92) u124 124),(R (R u92 Z1461 92) u124 124)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp true [28,35,37] [] 0 0 (by decide)) u36 36),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(zb 25 4 (by decide))⟩,⟨⟨Z932,(zp true [7,31,41] [] 0 0 (by decide)),Z932,Z932⟩,⟨Z1608,(zp true [14,31,41] [] 0 0 (by decide)),Z1608,Z1608⟩,⟨bk113.2.2.1.1.2.2,(zp false [54,63] [40] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩,(zb 59 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(zb 61 1 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z954,(R (zp true [7,35,41] [] 0 0 (by decide)) u36 36),Z954,Z954⟩,⟨Z1613,(R (zp true [14,35,41] [] 0 0 (by decide)) u36 36),Z1613,Z1613⟩,⟨bk113.2.1.2.2.2.1,(zp false [3,17,23] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z189,(R (zp true [13,31] [32] 0 1 (by decide)) u78 78),Z189,Z189⟩,⟨(R u94 Z1135 94),(zp true [11,22,62] [] 0 0 (by decide)),(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨bk109.1.1.2.1.1,(R (zp true [21,26,35] [] 0 0 (by decide)) u36 36),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R Z2993 u124 124),(zp false [9,51,57] [] 0 0 (by decide)),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u16 Z358 16),(zp true [31,41] [32] 0 1 (by decide)),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1255,(R (R (zp true [13,19,35] [] 0 0 (by decide)) u36 36) u78 78),Z1255,Z1255⟩,⟨Z2177,(zp true [22,61,62] [] 0 0 (by decide)),Z2177,Z2177⟩,(R (zl 62 1 [63,60,58,54,46] (by decide)) u111 111)⟩,⟨⟨Z565,(zp true [7,19,21] [] 0 0 (by decide)),Z565,Z565⟩,⟨Z1466,(R (zp true [13,38,41] [] 0 0 (by decide)) u78 78),Z1466,Z1466⟩,⟨(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112),(zp true [28,37,41] [] 0 0 (by decide)),(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112)⟩,(zb 26 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(R (zp true [7,13] [16] 1 0 (by decide)) u78 78),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z996,(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),Z996,Z996⟩,⟨(R u92 Z1658 92),(zp true [19,21,61] [] 0 0 (by decide)),(R u92 Z1658 92),(R u92 Z1658 92)⟩,⟨(R Z2786 u120 120),(zp false [5,9,53] [] 0 0 (by decide)),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z247,(zp true [14,31] [32] 0 0 (by decide)),Z247,Z247⟩,⟨Z1173,(zp true [11,26,61] [] 0 0 (by decide)),Z1173,Z1173⟩,⟨Z1970,(R (zp true [21,35,38] [] 0 0 (by decide)) u36 36),Z1970,Z1970⟩,⟨bk107.2.2.1.2.2.1,(zp false [18,23,30] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨Z386,(zp true [41,61] [16] 0 0 (by decide)),Z386,Z386⟩,⟨(R (R Z1328 u28 28) u30 30),(R (zp true [13,21,62] [] 0 0 (by decide)) u78 78),(R (R Z1328 u28 28) u30 30),(R (R Z1328 u28 28) u30 30)⟩,⟨(R u43 Z2225 43),(zp true [25,31,41] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u112 (zu 63 1 [62,61,47] (by decide)) 112)⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [7,21,31] [] 0 0 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨(R u94 Z1547 94),(zp true [14,21,22] [] 0 0 (by decide)),(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨bk113.1.2.1.1.2.2,(zp true [31,38,62] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(zb 37 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zp true [7,38] [32] 0 1 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R u92 Z1030 92),(R (zp true [11,14,35] [] 0 0 (by decide)) u36 36),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1772,(zp true [19,28,41] [] 0 0 (by decide)),Z1772,Z1772⟩,⟨(R u56 Z2842 56),(zp false [5,23,54] [] 0 0 (by decide)),(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨(R Z297 u78 78),(zp true [22,28] [16] 1 0 (by decide)),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1198,(R (zp true [11,35,38] [] 0 0 (by decide)) u36 36),Z1198,Z1198⟩,⟨Z2026,(zp true [22,25,38] [] 0 0 (by decide)),Z2026,Z2026⟩,⟨bk45.2.2.2.2.1.2,(zp false [23,30,53] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨Z471,(zp true [7,11,37] [] 0 0 (by decide)),Z471,Z471⟩,⟨(R u94 Z1350 94),(R (zp true [13,25,61] [] 0 0 (by decide)) u78 78),(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨(R u112 bk107.2.1.2.1.2.2 112),(zp true [26,28,38] [] 0 0 (by decide)),(R u112 bk107.2.1.2.1.2.2 112),(R u112 bk107.2.1.2.1.2.2 112)⟩,(zb 11 5 (by decide))⟩,⟨⟨(R u16 Z779 16),(zp true [7,25,26] [] 0 0 (by decide)),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1573,(zp true [14,22,62] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨bk113.1.2.2.1.2.2,(zp true [37,41,62] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(zb 42 2 (by decide))⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (zp true [11,35] [32] 0 1 (by decide)) u36 36),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1093,(zp true [11,21,31] [] 0 0 (by decide)),Z1093,Z1093⟩,⟨Z1867,(zp true [19,61,62] [] 0 0 (by decide)),Z1867,Z1867⟩,⟨bk113.2.2.2.1.2.2,(zp false [6,51,57] [] 0 0 (by decide)),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨Z336,(zp true [28,31] [32] 0 1 (by decide)),Z336,Z336⟩,⟨(R u56 Z1221 56),(R (zp true [13,14,25] [] 0 0 (by decide)) u78 78),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u112 Z2077 112),(zp true [22,28,62] [] 0 0 (by decide)),(R u112 Z2077 112),(R u112 Z2077 112)⟩,⟨(R u94 Z3193 94),(zp false [30,39,57] [] 0 0 (by decide)),(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩,⟨⟨(R Z510 u78 78),(R (zp true [7,13,41] [] 0 0 (by decide)) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1412,(R (zp true [13,28,62] [] 0 0 (by decide)) u78 78),Z1412,Z1412⟩,⟨bk109.1.2.1.2.1,(zp true [26,37,62] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zb 18 2 (by decide))⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [7,26,62] [] 0 0 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1589,(zp true [14,26,61] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨(R u60 (R u56 Z2633 56) 60),(zp false [20,30] [40] 1 0 (by decide)),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩,(zb 55 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 61 4 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z968,(zp true [7,37,61] [] 0 0 (by decide)),Z968,Z968⟩,⟨Z1617,(zp true [14,37,61] [] 0 0 (by decide)),Z1617,Z1617⟩,⟨(R u56 Z2748 56),(zp false [3,23,30] [] 0 0 (by decide)),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z193,(R (R (zp true [13,35] [32] 0 1 (by decide)) u36 36) u78 78),Z193,Z193⟩,⟨(R u94 Z1139 94),(R (zp true [11,25,35] [] 0 0 (by decide)) u36 36),(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨Z1939,(R (zp true [21,28,35] [] 0 0 (by decide)) u36 36),Z1939,Z1939⟩,⟨Z2997,(zp false [17,18,23] [] 0 0 (by decide)),Z2997,Z2997⟩⟩,⟨⟨(R u16 Z364 16),(zp true [31,62] [32] 0 1 (by decide)),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1286,(R (zp true [13,19,61] [] 0 0 (by decide)) u78 78),Z1286,Z1286⟩,⟨(R Z2204 u110 110),(zp true [25,26,38] [] 0 0 (by decide)),(R Z2204 u110 110),(R Z2204 u110 110)⟩,(R (zl 62 1 [60,58,54,46,30] (by decide)) u111 111)⟩,⟨⟨(R u92 Z594 92),(zp true [7,19,28] [] 0 0 (by decide)),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R Z1490 u30 30),(R (zp true [13,41,62] [] 0 0 (by decide)) u78 78),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨bk113.1.1.1.2.1,(zp true [28,41,62] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zb 28 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zp true [7,14] [32] 0 1 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1005,(R (zp true [11,13,37] [] 0 0 (by decide)) u78 78),Z1005,Z1005⟩,⟨(R u92 Z1669 92),(R (zp true [19,22,35] [] 0 0 (by decide)) u36 36),(R u92 Z1669 92),(R u92 Z1669 92)⟩,⟨(R u56 Z2797 56),(zp false [5,17,20] [] 0 0 (by decide)),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z267,(zp true [14,38] [32] 0 1 (by decide)),Z267,Z267⟩,⟨Z1180,(zp true [11,28,37] [] 0 0 (by decide)),Z1180,Z1180⟩,⟨Z1988,(zp true [21,37,38] [] 0 0 (by decide)),Z1988,Z1988⟩,⟨(R u60 (R Z3074 u28 28) 60),(zp false [18,30,54] [] 0 0 (by decide)),(R u60 (R Z3074 u28 28) 60),(R u60 (R Z3074 u28 28) 60)⟩⟩,⟨⟨Z395,(zp true [61,62] [16] 1 0 (by decide)),Z395,Z395⟩,⟨(R u92 Z1336 92),(R (R (zp true [13,22,35] [] 0 0 (by decide)) u36 36) u78 78),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨bk107.1.2.2.2.1.1,(R (zp true [25,35,38] [] 0 0 (by decide)) u36 36),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(R (R (zl 63 1 [62,61,59,55,31] (by decide)) u120 120) u124 124)⟩,⟨⟨(R u16 Z682 16),(zp true [7,21,41] [] 0 0 (by decide)),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u94 Z1554 94),(zp true [14,21,38] [] 0 0 (by decide)),(R u94 Z1554 94),(R u94 Z1554 94)⟩,⟨bk49.1.2.2.1.1,(R (zp true [35,37,38] [] 0 0 (by decide)) u36 36),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(zb 38 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zp true [7,61] [32] 0 0 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R u92 Z1035 92),(zp true [11,14,61] [] 0 0 (by decide)),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1779,(zp true [19,31,41] [] 0 0 (by decide)),Z1779,Z1779⟩,⟨(R u56 Z2847 56),(zp false [5,30,53] [] 0 0 (by decide)),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z304,(zp true [22,38] [32] 0 1 (by decide)),Z304,Z304⟩,⟨Z1203,(zp true [11,37,41] [] 0 0 (by decide)),Z1203,Z1203⟩,⟨Z2038,(zp true [22,26,31] [] 0 0 (by decide)),Z2038,Z2038⟩,⟨bk109.2.2.1.2.2.2,(zp false [23,33,63] [] 0 0 (by decide)),bk109.2.2.1.2.2.2,bk109.2.2.1.2.2.2⟩⟩,⟨⟨Z478,(zp true [7,11,62] [] 0 0 (by decide)),Z478,Z478⟩,⟨Z1360,(R (R (zp true [13,26,35] [] 0 0 (by decide)) u36 36) u78 78),Z1360,Z1360⟩,⟨(R u112 bk107.2.1.2.2.1.2 112),(R (zp true [26,31,35] [] 0 0 (by decide)) u36 36),(R u112 bk107.2.1.2.2.1.2 112),(R u112 bk107.2.1.2.2.1.2 112)⟩,(zb 13 3 (by decide))⟩,⟨⟨(R u16 Z785 16),(zp true [7,25,37] [] 0 0 (by decide)),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1577,(R (zp true [14,25,35] [] 0 0 (by decide)) u36 36),Z1577,Z1577⟩,⟨bk49.2.1.1.2.2.2,(zp false [3,20] [40] 1 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(zb 44 4 (by decide))⟩⟩,⟨⟨⟨Z175,(zp true [11,41] [32] 0 1 (by decide)),Z175,Z175⟩,⟨Z1098,(zp true [11,21,41] [] 0 0 (by decide)),Z1098,Z1098⟩,⟨Z1879,(R (zp true [21,22,35] [] 0 0 (by decide)) u36 36),Z1879,Z1879⟩,⟨Z2946,(zp false [9,17,23] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨Z343,(zp true [28,41] [32] 0 1 (by decide)),Z343,Z343⟩,⟨Z1232,(R (R (zp true [13,14,35] [] 0 0 (by decide)) u36 36) u78 78),Z1232,Z1232⟩,⟨(R u112 Z2090 112),(zp true [22,31,41] [] 0 0 (by decide)),(R u112 Z2090 112),(R u112 Z2090 112)⟩,⟨(R u94 Z3202 94),(zp false [33,53,63] [] 0 0 (by decide)),(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [7,14,21] [] 0 0 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R u92 Z1444 92),(R (zp true [13,31,41] [] 0 0 (by decide)) u78 78),(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨bk45.2.1.2.2.1,(zp true [26,61,62] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(zb 21 0 (by decide))⟩,⟨⟨Z906,(zp true [7,28,38] [] 0 0 (by decide)),Z906,Z906⟩,⟨Z1600,(zp true [14,28,37] [] 0 0 (by decide)),Z1600,Z1600⟩,⟨(R (R Z2676 u120 120) u124 124),(zp false [20,53] [40] 1 0 (by decide)),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩,(zb 55 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 62 1 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z984,(zp true [7,41,61] [] 0 0 (by decide)),Z984,Z984⟩,⟨Z1625,(zp true [14,41,62] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨Z2759,(zp false [3,30,54] [] 0 0 (by decide)),Z2759,Z2759⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1148,(zp true [11,25,61] [] 0 0 (by decide)),Z1148,Z1148⟩,⟨Z1956,(zp true [21,28,62] [] 0 0 (by decide)),Z1956,Z1956⟩,⟨(R u60 bk43.2.2.2.2.1.2 60),(zp false [17,20,53] [] 0 0 (by decide)),(R u60 bk43.2.2.2.2.1.2 60),(R u60 bk43.2.2.2.2.1.2 60)⟩⟩,⟨⟨(R u16 Z368 16),(R (zp true [35,61] [32] 0 1 (by decide)) u36 36),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1302,(R (zp true [13,21,26] [] 0 0 (by decide)) u78 78),Z1302,Z1302⟩,⟨bk43.1.2.2.2.1.2,(R (zp true [25,28,35] [] 0 0 (by decide)) u36 36),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,(zu 63 0 [62,61,31] (by decide))⟩,⟨⟨Z618,(zp true [7,19,38] [] 0 0 (by decide)),Z618,Z618⟩,⟨(R u94 Z1494 94),(zp true [14,19,25] [] 0 0 (by decide)),(R u94 Z1494 94),(R u94 Z1494 94)⟩,⟨bk113.1.1.1.1.2.1,(R (zp true [31,35,41] [] 0 0 (by decide)) u36 36),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(zb 31 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zp true [7,26] [32] 0 1 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1021,(R (zp true [11,13,62] [] 0 0 (by decide)) u78 78),Z1021,Z1021⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [19,25,61] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨Z2831,(zp false [5,20,23] [] 0 0 (by decide)),Z2831,Z2831⟩⟩,⟨⟨Z283,(zp true [19,25] [16] 1 0 (by decide)),Z283,Z283⟩,⟨Z1187,(zp true [11,28,62] [] 0 0 (by decide)),Z1187,Z1187⟩,⟨(R Z1994 u110 110),(zp true [21,38,61] [] 0 0 (by decide)),(R Z1994 u110 110),(R Z1994 u110 110)⟩,⟨(R u60 (R Z3078 u28 28) 60),(zp false [20,23,30] [] 0 0 (by decide)),(R u60 (R Z3078 u28 28) 60),(R u60 (R Z3078 u28 28) 60)⟩⟩,⟨⟨(R Z404 u80 80),(zp true [7,11,19] [] 0 0 (by decide)),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u94 Z1340 94),(R (zp true [13,22,61] [] 0 0 (by decide)) u78 78),(R u94 Z1340 94),(R u94 Z1340 94)⟩,⟨bk107.1.2.1.2.2.2,(zp true [25,37,41] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(m.conC 5 (by decide))⟩,⟨⟨Z750,(zp true [7,22,26] [] 0 0 (by decide)),Z750,Z750⟩,⟨(R u94 Z1563 94),(zp true [14,22,25] [] 0 0 (by decide)),(R u94 Z1563 94),(R u94 Z1563 94)⟩,⟨bk49.1.2.2.2.2.1,(R (zp true [35,38,41] [] 0 0 (by decide)) u36 36),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(zb 41 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1056,(zp true [11,19,31] [] 0 0 (by decide)),Z1056,Z1056⟩,⟨Z1784,(R (zp true [19,35,41] [] 0 0 (by decide)) u36 36),Z1784,Z1784⟩,⟨(R u56 Z2858 56),(zp false [5,53,54] [] 0 0 (by decide)),(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩,⟨⟨Z320,(zp true [25,41] [32] 0 1 (by decide)),Z320,Z320⟩,⟨Z1209,(zp true [11,38,61] [] 0 0 (by decide)),Z1209,Z1209⟩,⟨(R Z2046 u111 111),(zp true [22,26,41] [] 0 0 (by decide)),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z3153,(zp false [23,51,57] [] 0 0 (by decide)),Z3153,Z3153⟩⟩,⟨⟨Z499,(R (zp true [7,13,22] [] 0 0 (by decide)) u78 78),Z499,Z499⟩,⟨(R Z1383 u28 28),(R (zp true [13,26,61] [] 0 0 (by decide)) u78 78),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨bk45.1.2.2.1.2.2,(zp true [26,31,61] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,(zb 14 4 (by decide))⟩,⟨⟨(R u16 Z794 16),(zp true [7,25,62] [] 0 0 (by decide)),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1581,(zp true [14,25,61] [] 0 0 (by decide)),Z1581,Z1581⟩,⟨bk113.2.1.2.2.1,(zp false [5,54] [40] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,(zb 48 1 (by decide))⟩⟩,⟨⟨⟨Z180,(R (zp true [13,19] [32] 0 1 (by decide)) u78 78),Z180,Z180⟩,⟨Z1105,(zp true [11,22,26] [] 0 0 (by decide)),Z1105,Z1105⟩,⟨Z1886,(zp true [21,22,61] [] 0 0 (by decide)),Z1886,Z1886⟩,⟨(R u60 Z2961 60),(zp false [9,20,23] [] 0 0 (by decide)),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z347,(R (zp true [31,35] [16] 0 0 (by decide)) u36 36),Z347,Z347⟩,⟨Z1239,(R (zp true [13,14,61] [] 0 0 (by decide)) u78 78),Z1239,Z1239⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp true [22,35,41] [] 0 0 (by decide)) u36 36),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z3234,(zp false [51,54,57] [] 0 0 (by decide)),Z3234,Z3234⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [7,14,28] [] 0 0 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R u92 Z1451 92),(R (R (zp true [13,35,38] [] 0 0 (by decide)) u36 36) u78 78),(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨bk45.2.1.2.1.1,(zp true [28,31,41] [] 0 0 (by decide)),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,(zb 24 3 (by decide))⟩,⟨⟨Z927,(R (zp true [7,31,35] [] 0 0 (by decide)) u36 36),Z927,Z927⟩,⟨Z1605,(R (zp true [14,31,35] [] 0 0 (by decide)) u36 36),Z1605,Z1605⟩,⟨bk49.2.2.1.2.1,(zp false [30,57] [40] 1 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,(zb 59 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.2,(zb 62 5 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z990,(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),Z990,Z990⟩,⟨(R u94 (R u92 Z1652 92) 94),(zp true [19,21,28] [] 0 0 (by decide)),(R u94 (R u92 Z1652 92) 94),(R u94 (R u92 Z1652 92) 94)⟩,⟨(R Z2782 u120 120),(zp false [5,6,53] [] 0 0 (by decide)),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨bk65.2.2.2.1.1,(R (zp true [13,62] [16] 1 0 (by decide)) u78 78),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1161,(R (zp true [11,26,35] [] 0 0 (by decide)) u36 36),Z1161,Z1161⟩,⟨Z1966,(zp true [21,31,41] [] 0 0 (by decide)),Z1966,Z1966⟩,⟨bk107.2.2.2.1.1,(zp false [17,24,57] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨Z376,(zp true [37,41] [32] 0 1 (by decide)),Z376,Z376⟩,⟨Z1315,(R (zp true [13,21,37] [] 0 0 (by decide)) u78 78),Z1315,Z1315⟩,⟨bk43.1.2.2.1.2.2,(zp true [25,28,62] [] 0 0 (by decide)),bk43.1.2.2.1.2.2,bk43.1.2.2.1.2.2⟩,(R u60 (R u56 (zu 63 0 [61,59,55] (by decide)) 56) 60)⟩,⟨⟨bk109.1.1.1.2.1,(zp true [7,21,22] [] 0 0 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1506,(zp true [14,19,37] [] 0 0 (by decide)),Z1506,Z1506⟩,⟨bk113.1.1.2.1.1,(zp true [31,37,61] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,(m.conC 11 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zp true [7,31] [32] 0 1 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1025,(zp true [11,14,25] [] 0 0 (by decide)),Z1025,Z1025⟩,⟨(R Z1754 u36 36),(R (zp true [19,26,35] [] 0 0 (by decide)) u36 36),(R Z1754 u36 36),(R Z1754 u36 36)⟩,⟨(R Z2836 u120 120),(zp false [5,23,30] [] 0 0 (by decide)),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨Z292,(zp true [19,41] [16] 1 0 (by decide)),Z292,Z292⟩,⟨Z1194,(zp true [11,31,41] [] 0 0 (by decide)),Z1194,Z1194⟩,⟨Z2018,(zp true [22,25,28] [] 0 0 (by decide)),Z2018,Z2018⟩,⟨bk45.2.2.2.1.2.1,(zp false [20,30,57] [] 0 0 (by decide)),bk45.2.2.2.1.2.1,bk45.2.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [7,11,26] [] 0 0 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨(R u94 (R u92 Z1346 92) 94),(R (zp true [13,25,31] [] 0 0 (by decide)) u78 78),(R u94 (R u92 Z1346 92) 94),(R u94 (R u92 Z1346 92) 94)⟩,⟨Z2242,(zp true [25,41,62] [] 0 0 (by decide)),Z2242,Z2242⟩,(zb 5 4 (by decide))⟩,⟨⟨(R (R Z774 u80 80) u111 111),(zp true [7,22,38] [] 0 0 (by decide)),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u94 (R Z1569 u78 78) 94),(R (zp true [14,22,35] [] 0 0 (by decide)) u36 36),(R u94 (R Z1569 u78 78) 94),(R u94 (R Z1569 u78 78) 94)⟩,⟨bk113.1.2.1.2.2.2,(R (zp true [35,41,62] [] 0 0 (by decide)) u36 36),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zb 41 4 (by decide))⟩⟩,⟨⟨⟨Z139,(zp true [11,25] [32] 0 1 (by decide)),Z139,Z139⟩,⟨Z1076,(zp true [11,21,22] [] 0 0 (by decide)),Z1076,Z1076⟩,⟨bk107.1.1.2.2.1.2,(zp true [19,37,62] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨(R u56 Z2864 56),(zp false [6,9,57] [] 0 0 (by decide)),(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨Z331,(zp true [26,41] [32] 0 1 (by decide)),Z331,Z331⟩,⟨(R u56 Z1216 56),(zp true [11,61,62] [] 0 0 (by decide)),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u56 Z2052 56),(R (zp true [22,28,35] [] 0 0 (by decide)) u36 36),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R Z3181 u30 30),(zp false [23,53,63] [] 0 0 (by decide)),(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩,⟨⟨(R Z506 u78 78),(R (zp true [7,13,31] [] 0 0 (by decide)) u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u92 Z1388 92),(R (zp true [13,28,37] [] 0 0 (by decide)) u78 78),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u45 Z2312 45),(R (zp true [26,35,61] [] 0 0 (by decide)) u36 36),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(zb 17 4 (by decide))⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [7,26,37] [] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1585,(R (zp true [14,26,35] [] 0 0 (by decide)) u36 36),Z1585,Z1585⟩,⟨bk113.2.1.1.1.2.2,(zp false [17,23] [40] 1 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,(zb 53 2 (by decide))⟩⟩,⟨⟨⟨Z185,(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),Z185,Z185⟩,⟨Z1114,(zp true [11,22,37] [] 0 0 (by decide)),Z1114,Z1114⟩,⟨Z1890,(zp true [21,25,37] [] 0 0 (by decide)),Z1890,Z1890⟩,⟨Z2978,(zp false [9,23,63] [] 0 0 (by decide)),Z2978,Z2978⟩⟩,⟨⟨Z351,(zp true [31,37] [32] 0 1 (by decide)),Z351,Z351⟩,⟨(R Z1251 u120 120),(R (zp true [13,19,25] [] 0 0 (by decide)) u78 78),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2155,(zp true [22,37,62] [] 0 0 (by decide)),Z2155,Z2155⟩,⟨Z3239,(zp false [54,57,63] [] 0 0 (by decide)),Z3239,Z3239⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [7,14,38] [] 0 0 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R (R u92 Z1462 92) u124 124),(R (zp true [13,37,38] [] 0 0 (by decide)) u78 78),(R (R u92 Z1462 92) u124 124),(R (R u92 Z1462 92) u124 124)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp true [28,35,38] [] 0 0 (by decide)) u36 36),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zb 25 5 (by decide))⟩,⟨⟨Z933,(zp true [7,31,61] [] 0 0 (by decide)),Z933,Z933⟩,⟨Z1609,(zp true [14,31,61] [] 0 0 (by decide)),Z1609,Z1609⟩,⟨bk113.2.2.1.1.2.1,(zp false [3,5,53] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩,(zb 59 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.1.2.1,(m.conC 7 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z959,(R (zp true [7,35,61] [] 0 0 (by decide)) u36 36),Z959,Z959⟩,⟨Z1614,(R (zp true [14,35,61] [] 0 0 (by decide)) u36 36),Z1614,Z1614⟩,⟨Z2731,(zp false [3,17,51] [] 0 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨Z190,(R (R (zp true [13,35] [16] 0 0 (by decide)) u36 36) u78 78),Z190,Z190⟩,⟨(R u94 Z1136 94),(zp true [11,25,26] [] 0 0 (by decide)),(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨bk109.1.1.2.2.1,(zp true [21,26,37] [] 0 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨(R Z2994 u124 124),(zp false [9,53,57] [] 0 0 (by decide)),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z359,(zp true [31,61] [16] 1 0 (by decide)),Z359,Z359⟩,⟨Z1279,(R (zp true [13,19,37] [] 0 0 (by decide)) u78 78),Z1279,Z1279⟩,⟨Z2178,(zp true [25,26,28] [] 0 0 (by decide)),Z2178,Z2178⟩,(R (zl 62 1 [63,60,58,46,30] (by decide)) u111 111)⟩,⟨⟨(R u16 Z576 16),(zp true [7,19,22] [] 0 0 (by decide)),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R Z1487 u30 30),(R (zp true [13,38,61] [] 0 0 (by decide)) u78 78),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112),(zp true [28,37,62] [] 0 0 (by decide)),(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112)⟩,(zb 26 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(R (zp true [7,13] [32] 0 0 (by decide)) u78 78),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z999,(R (zp true [11,13,28] [] 0 0 (by decide)) u78 78),Z999,Z999⟩,⟨(R u94 (R u92 Z1662 92) 94),(zp true [19,21,62] [] 0 0 (by decide)),(R u94 (R u92 Z1662 92) 94),(R u94 (R u92 Z1662 92) 94)⟩,⟨Z2787,(zp false [5,9,54] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨Z261,(zp true [14,31] [32] 0 1 (by decide)),Z261,Z261⟩,⟨Z1177,(zp true [11,26,62] [] 0 0 (by decide)),Z1177,Z1177⟩,⟨Z1976,(R (zp true [21,35,41] [] 0 0 (by decide)) u36 36),Z1976,Z1976⟩,⟨(R Z3047 u124 124),(zp false [18,23,51] [] 0 0 (by decide)),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z389,(zp true [41,61] [32] 0 0 (by decide)),Z389,Z389⟩,⟨(R (R Z1330 u28 28) u30 30),(R (zp true [13,22,26] [] 0 0 (by decide)) u78 78),(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,⟨bk107.1.2.2.2.2.1,(zp true [25,31,61] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,(zu 63 1 [62,61,31] (by decide))⟩,⟨⟨(R Z665 u78 78),(R (zp true [7,21,35] [] 0 0 (by decide)) u36 36),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u94 Z1549 94),(zp true [14,21,31] [] 0 0 (by decide)),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨bk113.1.2.1.1.2.1,(zp true [31,41,61] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,(zb 37 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zp true [7,41] [32] 0 1 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1031,(zp true [11,14,37] [] 0 0 (by decide)),Z1031,Z1031⟩,⟨Z1774,(R (zp true [19,31,35] [] 0 0 (by decide)) u36 36),Z1774,Z1774⟩,⟨(R u56 Z2843 56),(zp false [5,23,57] [] 0 0 (by decide)),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R Z298 u78 78),(zp true [22,31] [16] 1 0 (by decide)),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1199,(R (zp true [11,35,41] [] 0 0 (by decide)) u36 36),Z1199,Z1199⟩,⟨Z2028,(zp true [22,25,61] [] 0 0 (by decide)),Z2028,Z2028⟩,⟨bk45.2.2.1.2.2.2,(zp false [23,30,57] [] 0 0 (by decide)),bk45.2.2.1.2.2.2,bk45.2.2.1.2.2.2⟩⟩,⟨⟨Z472,(zp true [7,11,38] [] 0 0 (by decide)),Z472,Z472⟩,⟨(R u94 Z1351 94),(R (zp true [13,25,62] [] 0 0 (by decide)) u78 78),(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨bk107.2.1.2.1.2.1,(zp true [26,28,41] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(zb 13 0 (by decide))⟩,⟨⟨(R u16 Z780 16),(zp true [7,25,28] [] 0 0 (by decide)),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1574,(zp true [14,25,26] [] 0 0 (by decide)),Z1574,Z1574⟩,⟨bk113.2.1.1.1.1,(zp true [37,61,62] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(zb 42 4 (by decide))⟩⟩,⟨⟨⟨(R Z166 u36 36),(zp true [11,37] [16] 1 0 (by decide)),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1094,(R (zp true [11,21,35] [] 0 0 (by decide)) u36 36),Z1094,Z1094⟩,⟨Z1870,(zp true [21,22,26] [] 0 0 (by decide)),Z1870,Z1870⟩,⟨bk113.2.2.2.1.2.1,(zp false [6,54,57] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z340,(R (zp true [28,35] [16] 1 0 (by decide)) u36 36),Z340,Z340⟩,⟨Z1228,(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),Z1228,Z1228⟩,⟨(R u112 Z2080 112),(R (zp true [22,31,35] [] 0 0 (by decide)) u36 36),(R u112 Z2080 112),(R u112 Z2080 112)⟩,⟨Z3195,(zp false [30,51,57] [] 0 0 (by decide)),Z3195,Z3195⟩⟩,⟨⟨(R Z511 u78 78),(R (zp true [7,13,61] [] 0 0 (by decide)) u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u92 Z1440 92),(R (R (zp true [13,31,35] [] 0 0 (by decide)) u36 36) u78 78),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨bk109.1.2.1.1.2,(zp true [26,38,41] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zb 20 0 (by decide))⟩,⟨⟨Z883,(zp true [7,28,31] [] 0 0 (by decide)),Z883,Z883⟩,⟨Z1590,(zp true [14,26,62] [] 0 0 (by decide)),Z1590,Z1590⟩,⟨(R u60 (R u56 Z2639 56) 60),(zp false [20,33] [40] 1 0 (by decide)),(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩,(zb 55 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 61 5 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z970,(zp true [7,37,62] [] 0 0 (by decide)),Z970,Z970⟩,⟨Z1618,(zp true [14,38,41] [] 0 0 (by decide)),Z1618,Z1618⟩,⟨(R u56 Z2749 56),(zp false [3,23,51] [] 0 0 (by decide)),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z194,(R (zp true [13,37] [16] 1 0 (by decide)) u78 78),Z194,Z194⟩,⟨Z1140,(zp true [11,25,37] [] 0 0 (by decide)),Z1140,Z1140⟩,⟨Z1943,(zp true [21,28,37] [] 0 0 (by decide)),Z1943,Z1943⟩,⟨(R Z2998 u124 124),(zp false [17,18,51] [] 0 0 (by decide)),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z365,(R (zp true [35,37] [32] 0 1 (by decide)) u36 36),Z365,Z365⟩,⟨Z1292,(R (zp true [13,19,62] [] 0 0 (by decide)) u78 78),Z1292,Z1292⟩,⟨Z2205,(zp true [25,26,61] [] 0 0 (by decide)),Z2205,Z2205⟩,(m.sepC 63 (by decide))⟩,⟨⟨(R u92 Z605 92),(zp true [7,19,31] [] 0 0 (by decide)),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R Z1491 u30 30),(R (zp true [13,61,62] [] 0 0 (by decide)) u78 78),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨bk113.1.1.1.2.2.1,(zp true [28,61,62] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zb 28 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zp true [7,19] [16] 1 0 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z1008,(R (zp true [11,13,38] [] 0 0 (by decide)) u78 78),Z1008,Z1008⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [19,22,41] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨Z2807,(zp false [5,17,23] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨Z268,(zp true [14,41] [32] 0 1 (by decide)),Z268,Z268⟩,⟨Z1181,(zp true [11,28,38] [] 0 0 (by decide)),Z1181,Z1181⟩,⟨(R Z1990 u110 110),(zp true [21,37,41] [] 0 0 (by decide)),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨(R u60 (R Z3075 u28 28) 60),(zp false [18,30,57] [] 0 0 (by decide)),(R u60 (R Z3075 u28 28) 60),(R u60 (R Z3075 u28 28) 60)⟩⟩,⟨⟨Z398,(zp true [61,62] [32] 0 1 (by decide)),Z398,Z398⟩,⟨(R u92 Z1337 92),(R (zp true [13,22,37] [] 0 0 (by decide)) u78 78),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨bk107.1.2.2.1.2.1,(R (zp true [25,35,41] [] 0 0 (by decide)) u36 36),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(m.conC 2 (by decide))⟩,⟨⟨(R Z696 u30 30),(zp true [7,21,61] [] 0 0 (by decide)),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u94 Z1556 94),(zp true [14,21,41] [] 0 0 (by decide)),(R u94 Z1556 94),(R u94 Z1556 94)⟩,⟨bk49.1.2.1.2.2.1,(R (zp true [35,37,41] [] 0 0 (by decide)) u36 36),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zb 38 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zp true [7,61] [32] 0 1 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1038,(zp true [11,14,62] [] 0 0 (by decide)),Z1038,Z1038⟩,⟨Z1780,(zp true [19,31,61] [] 0 0 (by decide)),Z1780,Z1780⟩,⟨(R u56 Z2851 56),(zp false [5,30,63] [] 0 0 (by decide)),(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨Z308,(zp true [22,62] [32] 0 1 (by decide)),Z308,Z308⟩,⟨(R u56 Z1205 56),(zp true [11,37,61] [] 0 0 (by decide)),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2041,(R (zp true [22,26,35] [] 0 0 (by decide)) u36 36),Z2041,Z2041⟩,⟨bk109.2.2.2.2.2.2,(zp false [23,39,57] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨Z488,(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),Z488,Z488⟩,⟨Z1371,(R (zp true [13,26,37] [] 0 0 (by decide)) u78 78),Z1371,Z1371⟩,⟨bk107.2.1.1.2.2.1,(zp true [26,31,37] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(zb 13 5 (by decide))⟩,⟨⟨(R u16 Z788 16),(zp true [7,25,38] [] 0 0 (by decide)),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1578,(zp true [14,25,37] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨bk49.2.1.1.1.2.1,(zp false [5,20] [40] 1 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(m.conC 4 (by decide))⟩⟩,⟨⟨⟨Z176,(zp true [11,61] [32] 0 1 (by decide)),Z176,Z176⟩,⟨Z1099,(zp true [11,21,61] [] 0 0 (by decide)),Z1099,Z1099⟩,⟨Z1882,(zp true [21,22,37] [] 0 0 (by decide)),Z1882,Z1882⟩,⟨(R u60 Z2949 60),(zp false [9,17,53] [] 0 0 (by decide)),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z344,(zp true [28,61] [32] 0 1 (by decide)),Z344,Z344⟩,⟨Z1233,(R (zp true [13,14,37] [] 0 0 (by decide)) u78 78),Z1233,Z1233⟩,⟨(R u112 Z2093 112),(zp true [22,31,61] [] 0 0 (by decide)),(R u112 Z2093 112),(R u112 Z2093 112)⟩,⟨(R Z3205 u110 110),(zp false [33,54,63] [] 0 0 (by decide)),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨bk43.1.1.2.1.2.1,(zp true [7,14,22] [] 0 0 (by decide)),bk43.1.1.2.1.2.1,bk43.1.1.2.1.2.1⟩,⟨(R u92 Z1445 92),(R (zp true [13,31,61] [] 0 0 (by decide)) u78 78),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨bk45.2.1.2.2.2.1,(R (zp true [28,31,35] [] 0 0 (by decide)) u36 36),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,(zb 21 4 (by decide))⟩,⟨⟨Z907,(zp true [7,28,41] [] 0 0 (by decide)),Z907,Z907⟩,⟨Z1601,(zp true [14,28,41] [] 0 0 (by decide)),Z1601,Z1601⟩,⟨(R Z2677 u120 120),(zp false [20,54] [40] 1 0 (by decide)),(R Z2677 u120 120),(R Z2677 u120 120)⟩,(zb 57 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 62 2 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z985,(zp true [7,41,62] [] 0 0 (by decide)),Z985,Z985⟩,⟨(R u16 Z1633 16),(zp true [14,61,62] [] 0 0 (by decide)),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨Z2779,(zp false [3,51,54] [] 0 0 (by decide)),Z2779,Z2779⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1154,(zp true [11,25,62] [] 0 0 (by decide)),Z1154,Z1154⟩,⟨Z1962,(R (zp true [21,31,35] [] 0 0 (by decide)) u36 36),Z1962,Z1962⟩,⟨(R u60 bk43.2.2.2.1.2.2 60),(zp false [17,23,30] [] 0 0 (by decide)),(R u60 bk43.2.2.2.1.2.2 60),(R u60 bk43.2.2.2.1.2.2 60)⟩⟩,⟨⟨(R u16 Z370 16),(R (zp true [35,62] [16] 1 0 (by decide)) u36 36),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1304,(R (zp true [13,21,28] [] 0 0 (by decide)) u78 78),Z1304,Z1304⟩,⟨bk43.2.1.1.1.1,(zp true [25,28,38] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,(R u60 (R u56 (zu 63 0 [62,59,55] (by decide)) 56) 60)⟩,⟨⟨bk45.1.1.1.1.1,(zp true [7,19,41] [] 0 0 (by decide)),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨(R u94 Z1497 94),(zp true [14,19,26] [] 0 0 (by decide)),(R u94 Z1497 94),(R u94 Z1497 94)⟩,⟨bk113.1.1.2.1.2.2,(R (zp true [31,35,61] [] 0 0 (by decide)) u36 36),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zb 31 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zp true [7,28] [16] 1 0 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z1022,(zp true [11,14,19] [] 0 0 (by decide)),Z1022,Z1022⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [19,25,62] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨Z2833,(zp false [5,20,30] [] 0 0 (by decide)),Z2833,Z2833⟩⟩,⟨⟨Z285,(zp true [19,31] [16] 1 0 (by decide)),Z285,Z285⟩,⟨Z1190,(R (zp true [11,31,35] [] 0 0 (by decide)) u36 36),Z1190,Z1190⟩,⟨(R Z1995 u110 110),(zp true [21,41,61] [] 0 0 (by decide)),(R Z1995 u110 110),(R Z1995 u110 110)⟩,⟨Z3105,(zp false [20,23,53] [] 0 0 (by decide)),Z3105,Z3105⟩⟩,⟨⟨(R Z405 u80 80),(zp true [7,11,21] [] 0 0 (by decide)),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1343,(R (zp true [13,22,62] [] 0 0 (by decide)) u78 78),Z1343,Z1343⟩,⟨bk107.1.2.1.2.2.1,(zp true [25,37,61] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(m.conC 10 (by decide))⟩,⟨⟨Z764,(zp true [7,22,28] [] 0 0 (by decide)),Z764,Z764⟩,⟨(R u94 (R Z1566 u78 78) 94),(zp true [14,22,26] [] 0 0 (by decide)),(R u94 (R Z1566 u78 78) 94),(R u94 (R Z1566 u78 78) 94)⟩,⟨bk49.1.2.1.1.2.2,(R (zp true [35,38,61] [] 0 0 (by decide)) u36 36),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(zb 41 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zp true [11,14] [32] 0 1 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1057,(zp true [11,19,37] [] 0 0 (by decide)),Z1057,Z1057⟩,⟨bk43.1.1.2.2.2.2,(R (zp true [19,35,61] [] 0 0 (by decide)) u36 36),bk43.1.1.2.2.2.2,bk43.1.1.2.2.2.2⟩,⟨(R u56 Z2859 56),(zp false [5,53,57] [] 0 0 (by decide)),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z328,(zp true [26,31] [16] 1 0 (by decide)),Z328,Z328⟩,⟨(R u56 Z1210 56),(zp true [11,38,62] [] 0 0 (by decide)),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R Z2047 u111 111),(zp true [22,26,61] [] 0 0 (by decide)),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z3158,(zp false [23,51,63] [] 0 0 (by decide)),Z3158,Z3158⟩⟩,⟨⟨Z500,(R (zp true [7,13,25] [] 0 0 (by decide)) u78 78),Z500,Z500⟩,⟨(R Z1384 u28 28),(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨bk45.1.2.1.2.2.1,(zp true [26,31,62] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(zb 17 0 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [7,26,28] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1582,(zp true [14,25,62] [] 0 0 (by decide)),Z1582,Z1582⟩,⟨bk113.2.1.2.1.2.1,(zp false [6,20] [40] 1 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,(zb 48 3 (by decide))⟩⟩,⟨⟨⟨Z182,(R (zp true [13,25] [16] 0 0 (by decide)) u78 78),Z182,Z182⟩,⟨Z1107,(zp true [11,22,28] [] 0 0 (by decide)),Z1107,Z1107⟩,⟨Z1887,(zp true [21,22,62] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨(R u60 Z2962 60),(zp false [9,20,53] [] 0 0 (by decide)),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z348,(R (zp true [31,35] [32] 0 0 (by decide)) u36 36),Z348,Z348⟩,⟨Z1241,(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),Z1241,Z1241⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp true [22,35,61] [] 0 0 (by decide)) u36 36),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z3235,(zp false [51,57,63] [] 0 0 (by decide)),Z3235,Z3235⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [7,14,31] [] 0 0 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R u92 Z1453 92),(R (R (zp true [13,35,41] [] 0 0 (by decide)) u36 36) u78 78),(R u92 Z1453 92),(R u92 Z1453 92)⟩,⟨bk45.2.2.1.2.1,(zp true [28,31,61] [] 0 0 (by decide)),bk45.2.2.1.2.1,bk45.2.2.1.2.1⟩,(zb 25 1 (by decide))⟩,⟨⟨Z930,(zp true [7,31,37] [] 0 0 (by decide)),Z930,Z930⟩,⟨Z1606,(zp true [14,31,37] [] 0 0 (by decide)),Z1606,Z1606⟩,⟨bk49.2.1.2.2.1,(zp false [51,54] [40] 1 0 (by decide)),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩,(m.conC 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.2.1.1.1,(zp true [7,11] [16] 1 0 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z992,(R (zp true [11,13,21] [] 0 0 (by decide)) u78 78),Z992,Z992⟩,⟨(R u94 Z1653 94),(zp true [19,21,31] [] 0 0 (by decide)),(R u94 Z1653 94),(R u94 Z1653 94)⟩,⟨(R Z2783 u120 120),(zp false [5,9,17] [] 0 0 (by decide)),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1164,(zp true [11,26,37] [] 0 0 (by decide)),Z1164,Z1164⟩,⟨Z1967,(zp true [21,31,61] [] 0 0 (by decide)),Z1967,Z1967⟩,⟨bk107.2.2.1.2.2.2,(zp false [17,51,54] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨Z380,(zp true [38,41] [32] 0 1 (by decide)),Z380,Z380⟩,⟨Z1316,(R (zp true [13,21,38] [] 0 0 (by decide)) u78 78),Z1316,Z1316⟩,⟨bk43.1.2.1.2.2.2,(R (zp true [25,31,35] [] 0 0 (by decide)) u36 36),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,(R u60 (zu 63 0 [61,59,31] (by decide)) 60)⟩,⟨⟨bk109.1.1.1.1.2,(zp true [7,21,25] [] 0 0 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1507,(zp true [14,19,41] [] 0 0 (by decide)),Z1507,Z1507⟩,⟨bk113.1.2.1.1.1,(zp true [31,37,62] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zb 33 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(R (zp true [7,35] [16] 1 0 (by decide)) u36 36),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R u92 Z1026 92),(zp true [11,14,26] [] 0 0 (by decide)),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨(R Z1755 u36 36),(zp true [19,26,62] [] 0 0 (by decide)),(R Z1755 u36 36),(R Z1755 u36 36)⟩,⟨(R Z2837 u120 120),(zp false [5,23,33] [] 0 0 (by decide)),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨(R Z294 u78 78),(zp true [19,41] [32] 0 1 (by decide)),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1195,(zp true [11,31,61] [] 0 0 (by decide)),Z1195,Z1195⟩,⟨Z2020,(zp true [22,25,31] [] 0 0 (by decide)),Z2020,Z2020⟩,⟨bk45.2.2.2.1.1,(zp false [20,53,63] [] 0 0 (by decide)),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [7,11,28] [] 0 0 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R u92 Z1347 92),(R (R (zp true [13,25,35] [] 0 0 (by decide)) u36 36) u78 78),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u60 bk43.2.1.2.2.1.1 60),(zp true [25,61,62] [] 0 0 (by decide)),(R u60 bk43.2.1.2.2.1.1 60),(R u60 bk43.2.1.2.2.1.1 60)⟩,(zb 7 3 (by decide))⟩,⟨⟨(R (R Z775 u80 80) u111 111),(zp true [7,22,41] [] 0 0 (by decide)),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨(R u94 (R Z1570 u78 78) 94),(zp true [14,22,37] [] 0 0 (by decide)),(R u94 (R Z1570 u78 78) 94),(R u94 (R Z1570 u78 78) 94)⟩,⟨bk113.1.2.1.2.2.1,(R (zp true [35,61,62] [] 0 0 (by decide)) u36 36),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(zb 41 5 (by decide))⟩⟩,⟨⟨⟨Z141,(zp true [11,28] [32] 0 1 (by decide)),Z141,Z141⟩,⟨Z1089,(zp true [11,21,25] [] 0 0 (by decide)),Z1089,Z1089⟩,⟨bk107.1.1.2.2.1.1,(zp true [19,38,41] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨(R u56 Z2865 56),(zp false [6,23,51] [] 0 0 (by decide)),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨Z332,(zp true [26,62] [16] 1 0 (by decide)),Z332,Z332⟩,⟨(R u56 Z1217 56),(R (zp true [13,14,19] [] 0 0 (by decide)) u78 78),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2053,(zp true [22,28,37] [] 0 0 (by decide)),Z2053,Z2053⟩,⟨(R Z3182 u30 30),(zp false [23,54,63] [] 0 0 (by decide)),(R Z3182 u30 30),(R Z3182 u30 30)⟩⟩,⟨⟨(R Z507 u78 78),(R (R (zp true [7,13,35] [] 0 0 (by decide)) u36 36) u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u92 Z1391 92),(R (zp true [13,28,38] [] 0 0 (by decide)) u78 78),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨bk109.1.2.1.2.2.2,(R (zp true [26,35,62] [] 0 0 (by decide)) u36 36),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zb 17 5 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [7,26,38] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1586,(zp true [14,26,37] [] 0 0 (by decide)),Z1586,Z1586⟩,⟨bk113.2.1.1.2.2.2,(zp false [18,20] [40] 1 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,(m.conC 3 (by decide))⟩⟩,⟨⟨⟨Z186,(R (zp true [13,28] [16] 1 0 (by decide)) u78 78),Z186,Z186⟩,⟨(R Z1119 u30 30),(zp true [11,22,38] [] 0 0 (by decide)),(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨bk45.1.1.2.2.1,(zp true [21,25,61] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2989,(zp false [9,30,57] [] 0 0 (by decide)),Z2989,Z2989⟩⟩,⟨⟨Z353,(zp true [31,38] [16] 1 0 (by decide)),Z353,Z353⟩,⟨(R Z1252 u120 120),(R (zp true [13,19,26] [] 0 0 (by decide)) u78 78),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z2169,(zp true [22,38,41] [] 0 0 (by decide)),Z2169,Z2169⟩,(zu 62 1 [63,60,30] (by decide))⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [7,14,41] [] 0 0 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R (R u92 Z1463 92) u124 124),(R (zp true [13,37,41] [] 0 0 (by decide)) u78 78),(R (R u92 Z1463 92) u124 124),(R (R u92 Z1463 92) u124 124)⟩,⟨(R u112 Z2478 112),(R (zp true [28,35,41] [] 0 0 (by decide)) u36 36),(R u112 Z2478 112),(R u112 Z2478 112)⟩,(zb 26 0 (by decide))⟩,⟨⟨Z934,(zp true [7,31,62] [] 0 0 (by decide)),Z934,Z934⟩,⟨Z1610,(zp true [14,31,62] [] 0 0 (by decide)),Z1610,Z1610⟩,⟨bk113.2.2.2.1.1,(zp false [3,9,57] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩,(m.conC 0 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
