import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit333356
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
def fstPort (b : Bool) : Nat := if b then 0 else 31
def sndPort (b : Bool) : Nat := if b then 48 else 47
def common (b : Bool) : List Nat := if b then [16,32] else [15,63]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [23,27,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [39,43,45,46]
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
    (degree : ∀ p ∈ [0,31,47,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit333356
namespace Q7.Orbit333356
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

end Q7.Orbit333356
namespace Cert333356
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
end Cert333356
namespace Cert333356
open Q7.Orbit333356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,31,47,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,55,59,61,62]
  else [3,5,6,9,10,12,17,18,20,24,33,34,36,40,51,53,54,57,58,60]
def which (s t x : Nat) := if x = 16 ∨ x = 15 then s else t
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
end Cert333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 31 47 48 = [3,3,3,3,5,6] := by decide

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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,31,47,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit333356
open Q7.Orbit333356 Cert333356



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
private def s20902 : Store4 := (node (node (node (node (node (node (lf 40133852274697) (lf 801729254693158938) (lf 40133852274697) (lf 40133852274697)) (node (lf 32439015923739) (lf 9002956941965119864846) (lf 32439015923739) (lf 32439015923739)) (node (lf 14832804045) (lf 9003083075740035301450) (lf 14832804045) (lf 14832804045)) (lf 7526956208386795044880)) (node (node (lf 119309428007063) (lf 1098987169387544646) (lf 119309428007063) (lf 119309428007063)) (node (lf 1515697) (lf 765694402843934742) (lf 1515697) (lf 1515697)) (lf 16175161517) (lf 8043618169236979400728)) (node (node (lf 30239724216359) (lf 1126008766681628680) (lf 30239724216359) (lf 30239724216359)) (node (lf 100949364644900102929432590) (lf 7453286331179692605466) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 17114751191) (lf 9371729710346070769708)) (node (node (lf 11879702673) (lf 1099009158747635724) (lf 11879702673) (lf 11879702673)) (node (lf 122609976631447) (lf 9224173768856100552742) (lf 122609976631447) (lf 122609976631447)) (lf 3449251) (lf 17247141896))) (node (node (node (lf 43433863553039) (lf 141300532297764) (lf 43433863553039) (lf 43433863553039)) (node (lf 4094124085) (lf 91262015537172) (lf 4094124085) (lf 4094124085)) (lf 17114587355) (lf 9150287701274697891856)) (node (node (lf 981886983952629915) (lf 1157562557281550418) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 5771952199) (lf 7305676347593705472022) (lf 5771952199) (lf 5771952199)) (lf 69826438094895) (lf 9297933718055750565916)) (node (node (lf 1400875) (lf 1098956382188716044) (lf 1400875) (lf 1400875)) (node (lf 8781650092566125297806) (lf 9224470999834437779482) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16712114393) (lf 9371927869829187059758)) (node (node (lf 133053390700723) (lf 6272568603073497448462) (lf 133053390700723) (lf 133053390700723)) (node (lf 14564384969) (lf 7305712387385840779306) (lf 14564384969) (lf 14564384969)) (lf 3440961) (lf 93469293232140))) (node (node (node (lf 82209907429036952849072140) (lf 945847192018108454) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16980091061) (lf 945849385739436052) (lf 16980091061) (lf 16980091061)) (lf 1810641) (lf 8043564121643404345360)) (node (node (lf 52228882915351) (lf 945838390622994440) (lf 52228882915351) (lf 52228882915351)) (node (lf 1777865) (lf 9224281846451064619030) (lf 1777865) (lf 1777865)) (lf 1974481) (lf 9150566931048665137180)) (node (node (lf 103365905588394) (lf 111055640756236) (lf 103365905588394) (lf 103365905588394)) (node (lf 1728595) (lf 891810587452260388) (lf 1728595) (lf 1728595)) (lf 140204578660539) (lf 8043699252721969889338)) (node (node (lf 1499191) (lf 1098956382188896270) (lf 1499191) (lf 1499191)) (node (lf 67626072694859) (lf 9002956957358282653738) (lf 67626072694859) (lf 67626072694859)) (lf 3359067) (lf 765700456868823054))) (node (node (node (lf 47281013456919) (lf 1098971778372239402) (lf 47281013456919) (lf 47281013456919)) (node (lf 12819292319) (lf 1126010965704917012) (lf 12819292319) (lf 12819292319)) (lf 16644964552) (lf 9298140877041540218896)) (node (node (lf 8191210140627843104910) (lf 909818389160312840) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 14832738507) (lf 6272640667264605274138) (lf 14832738507) (lf 14832738507)) (lf 66528305913909) (lf 8855274911780210950174)) (node (node (lf 131403384971407) (lf 891810587452260364) (lf 131403384971407) (lf 131403384971407)) (node (lf 14564368595) (lf 1098993765584617508) (lf 14564368595) (lf 14564368595)) (lf 14093889002893577273406) (lf 9371909873022863589454)) (node (node (lf 8120639541) (lf 9224137726864941989902) (lf 8120639541) (lf 8120639541)) (node (lf 9224371956933029675162) (lf 9224317890641246437426) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3473785) (lf 115459526115348)))) (node (node (node (node (lf 39585103085577) (lf 945844442769276954) (lf 39585103085577) (lf 39585103085577)) (node (lf 103916399583387) (lf 9224470993237368012814) (lf 103916399583387) (lf 103916399583387)) (node (lf 14832738461) (lf 9224471030620763357266) (lf 14832738461) (lf 14832738461)) (lf 5829873768000938803216)) (node (node (lf 1269787) (lf 945866983227408458) (lf 1269787) (lf 1269787)) (node (lf 2105521) (lf 945838390623109142) (lf 2105521) (lf 2105521)) (lf 16980517037) (lf 6862900449926877265948)) (node (node (lf 100617059377319) (lf 1071972167417741320) (lf 100617059377319) (lf 100617059377319)) (node (lf 114912858267791) (lf 9224173762259030786074) (lf 114912858267791) (lf 114912858267791)) (lf 139654621708502) (lf 8855364991469339918380)) (node (node (lf 16174686377) (lf 78067741655054) (lf 16174686377) (lf 16174686377)) (node (lf 14967038151) (lf 9002902911963730853926) (lf 14967038151) (lf 14967038151)) (lf 3490065) (lf 97867339808776))) (node (node (node (lf 42884040622095) (lf 115459526115364) (lf 42884040622095) (lf 42884040622095)) (node (lf 4094074925) (lf 111055640756244) (lf 4094074925) (lf 4094074925)) (lf 14967038111) (lf 7526983229984559317008)) (node (node (lf 15944730714125) (lf 1157562559563251828) (lf 15944730714125) (lf 15944730714125)) (node (lf 14362935495) (lf 9002776802378071228438) (lf 14362935495) (lf 14362935495)) (lf 140203773485231) (lf 8043591149838238384156)) (node (node (lf 3892690987) (lf 801723200399654924) (lf 3892690987) (lf 3892690987)) (node (lf 5436465225) (lf 909818389160312868) (lf 5436465225) (lf 5436465225)) (lf 69827377979451) (lf 8043618184630142189620)) (node (node (lf 29140480991253) (lf 6125012664882062114830) (lf 29140480991253) (lf 29140480991253)) (node (lf 14564368537) (lf 9002812842170206535722) (lf 14564368537) (lf 14564368537)) (lf 3547567) (lf 111061479538700))) (node (node (node (lf 46731190542357) (lf 1125991177113255974) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228341791) (lf 891810587452260372) (lf 4228341791) (lf 4228341791)) (lf 2105561) (lf 7527091316375616405520)) (node (node (lf 52228882882575) (lf 909811792090447880) (lf 52228882882575) (lf 52228882882575)) (node (lf 6040436811) (lf 9003083047152732979222) (lf 6040436811) (lf 6040436811)) (lf 16443662547) (lf 9372080982320913285148)) (node (node (lf 25841409253391) (lf 801731996492808204) (lf 25841409253391) (lf 25841409253391)) (node (lf 6040502355) (lf 1098976173398310948) (lf 6040502355) (lf 6040502355)) (lf 2072701) (lf 9298086856935755857978)) (node (node (lf 12416639155) (lf 7305658328797149446158) (lf 12416639155) (lf 12416639155)) (node (lf 104576584825608357357961242) (lf 9224471008630530801706) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3440993) (lf 1157536164438687758))) (node (node (node (lf 118209782161559) (lf 1157536166854606898) (lf 118209782161559) (lf 118209782161559)) (node (lf 17114325151) (lf 1099009158747635732) (lf 17114325151) (lf 17114325151)) (lf 1958123) (lf 5829873772398985314328)) (node (node (lf 270365) (lf 909820588183601160) (lf 270365) (lf 270365)) (node (lf 1810637) (lf 7748380193164053757978) (lf 1810637) (lf 1810637)) (lf 136905641320661) (lf 7600977379558972555294)) (node (node (lf 8781505959783715651750) (lf 1098976173398310924) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16443482325) (lf 1126034055449444388) (lf 16443482325) (lf 16443482325)) (lf 17114718399) (lf 9372081013107238862932)) (node (node (lf 12416639145) (lf 8781451897892126474254) (lf 12416639145) (lf 12416639145)) (node (lf 6241869909) (lf 8781560015069509140550) (lf 6241869909) (lf 6241869909)) (lf 3416479) (lf 765700457405693974)))) (node (node (node (node (lf 42334217707533) (lf 1157559254988521498) (lf 42334217707533) (lf 42334217707533)) (node (lf 138001260109979) (lf 1125982378402168852) (lf 138001260109979) (lf 138001260109979)) (lf 6376087583) (lf 6641530507245635469328)) (node (node (lf 50031738740763) (lf 1098989370558283850) (lf 50031738740763) (lf 50031738740763)) (node (lf 1679561) (lf 6272640665065582018582) (lf 1679561) (lf 1679561)) (lf 138554573144236) (lf 8855148809891132719132)) (node (node (lf 1384489) (lf 1126030756914511880) (lf 1384489) (lf 1384489)) (node (lf 131406606491851) (lf 9224263834251578359834) (lf 131406606491851) (lf 131406606491851)) (lf 139654218825910) (lf 9371927868729675431980)) (node (node (lf 31889461510195) (lf 891790796242714638) (lf 31889461510195) (lf 31889461510195)) (node (lf 5973401673) (lf 9002920926362240368678) (lf 5973401673) (lf 5973401673)) (lf 3490077) (lf 115457378631688))) (node (node (node (lf 113260302041231) (lf 141303216980004) (lf 113260302041231) (lf 113260302041231)) (node (lf 8389107757) (lf 137447141048340) (lf 8389107757) (lf 8389107757)) (lf 778329) (lf 6420241635954756255760)) (node (node (lf 51131384569883) (lf 1071934784021839880) (lf 51131384569883) (lf 51131384569883)) (node (lf 48933166964745) (lf 8781451902290172985366) (lf 48933166964745) (lf 48933166964745)) (lf 1144046262788374702) (lf 8855274910680699322396)) (node (node (lf 128654538801323) (lf 747682203089190924) (lf 128654538801323) (lf 128654538801323)) (node (lf 7583965201) (lf 1125991174495322148) (lf 7583965201) (lf 7583965201)) (lf 69277555056698) (lf 9372026952319524274228)) (node (node (lf 134702591025331) (lf 9224065669270903930894) (lf 134702591025331) (lf 134702591025331)) (node (lf 51133398278219) (lf 8781541985277836836906) (lf 51133398278219) (lf 51133398278219)) (lf 3457359) (lf 134151224066060))) (node (node (node (lf 46182978224149) (lf 891806195512819754) (lf 46182978224149) (lf 46182978224149)) (node (lf 4228243487) (lf 909835981346619412) (lf 4228243487) (lf 4228243487)) (lf 9445732885817342951584) (lf 9297996761853464100880)) (node (node (lf 86441664369572614550765582) (lf 97859890610184) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 128657491869899) (lf 765696601867190298) (lf 128657491869899) (lf 128657491869899)) (lf 1990835) (lf 8043555122140730982430)) (node (node (lf 61026049777679) (lf 1098969576328445964) (lf 61026049777679) (lf 61026049777679)) (node (lf 133055538430163) (lf 1071965570347876388) (lf 133055538430163) (lf 133055538430163)) (lf 14020102025498824769596) (lf 9150566947541339553850)) (node (node (lf 105015642841239) (lf 9002758783581515202574) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610245066955) (lf 9002902918560800620594) (lf 122610245066955) (lf 122610245066955)) (lf 3539297) (lf 88520752545812))) (node (node (node (lf 963870386419859607) (lf 1157559256599134258) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1564857) (lf 6272586621870053474326) (lf 1564857) (lf 1564857)) (lf 16846282987) (lf 8043483061248158040088)) (node (node (lf 1319069) (lf 1125993373518610440) (lf 1319069) (lf 1319069)) (node (lf 44535523139599) (lf 6567806586843004485658) (lf 44535523139599) (lf 44535523139599)) (lf 1135043461982863572) (lf 9150566932148176764958)) (node (node (lf 8781505959233624260750) (lf 1098987168514752524) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 52232641470535) (lf 7748398214159633039398) (lf 52232641470535) (lf 52232641470535)) (lf 1056893) (lf 9372063014101892137072)) (node (node (lf 12416524441) (lf 8781541969884674048014) (lf 12416524441) (lf 12416524441)) (node (lf 6241820749) (lf 9002956972751445442630) (lf 6241820749) (lf 6241820749)) (lf 3383707) (lf 1071945232067444758)))) (node (node (node (node (lf 41784394776589) (lf 97865192325156) (lf 41784394776589) (lf 41784394776589)) (node (lf 9224227824150620029082) (lf 909811792090447892) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 6375989279) (lf 7600761199080276983824)) (node (node (lf 49481915809819) (lf 1098993765584617505) (lf 49481915809819) (lf 49481915809819)) (node (lf 1630279) (lf 8781397859094644441110) (lf 1630279) (lf 1630279)) (lf 1957999) (lf 6641602571436743295004)) (node (node (lf 31338833174537) (lf 78067741605900) (lf 31338833174537) (lf 31338833174537)) (node (lf 131405532684431) (lf 9002956948562189631514) (lf 131405532684431) (lf 131405532684431)) (lf 13872528070710125068344) (lf 7822347324439237607470)) (node (node (lf 102266796671155) (lf 1098956382188765198) (lf 102266796671155) (lf 102266796671155)) (node (lf 8120901717) (lf 9224317884044176670758) (lf 8120901717) (lf 8120901717)) (lf 3522847) (lf 141297310679052))) (node (node (node (lf 1187857) (lf 765703206922960934) (lf 1187857) (lf 1187857)) (node (lf 12685107357) (lf 1098969576328445972) (lf 12685107357) (lf 12685107357)) (lf 1827025) (lf 7895981161854204739600)) (node (node (lf 990895282853224602) (lf 97859890479112) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1646791) (lf 9002902903167637831702) (lf 1646791) (lf 1646791)) (lf 1974385) (lf 7600977378459460927516)) (node (node (lf 24741897609229) (lf 1125984577425457164) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027448465) (lf 945849385739436068) (lf 14027448465) (lf 14027448465)) (lf 139105067163867) (lf 9371846809433940754486)) (node (node (lf 1098981675520925874) (lf 891790796242845710) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 52232909905995) (lf 8781559999676346351658) (lf 52232909905995) (lf 52232909905995)) (lf 3490133) (lf 725162012908371982))) (node (node (node (lf 47830836387863) (lf 1157536166317735978) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819325103) (lf 1126008766681628692) (lf 12819325103) (lf 12819325103)) (lf 23891705892) (lf 9150503874056812068880)) (node (node (lf 105014031999119) (lf 130849265975304) (lf 105014031999119) (lf 105014031999119)) (node (lf 12249052440094493458444) (lf 945840589646364698) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 2007157) (lf 7600878300367170224158)) (node (node (lf 105015105904807) (lf 909820588183601164) (lf 105015105904807) (lf 105015105904807)) (node (lf 51132995624981) (lf 1071967769371164708) (lf 51132995624981) (lf 51132995624981)) (lf 9445872513900345000124) (lf 9371927886321861476428)) (node (node (lf 12819292327) (lf 7453250295785603809294) (lf 12819292327) (lf 12819292327)) (node (lf 138003407855771) (lf 9002920932959310135346) (lf 138003407855771) (lf 138003407855771)) (lf 3482023) (lf 93461307203604))) (node (node (node (lf 13745439023113) (lf 1157540566243360838) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548473) (lf 8781343815899115896854) (lf 1548473) (lf 1548473)) (lf 16846250155) (lf 8043492068447412797464)) (node (node (lf 3557105701) (lf 1098976173398310920) (lf 3557105701) (lf 3557105701)) (node (lf 61029271330891) (lf 8781415875692177211418) (lf 61029271330891) (lf 61029271330891)) (lf 1135043461982617780) (lf 6862999535715749363752)) (node (node (lf 7583703085) (lf 1126010965704917004) (lf 7583703085) (lf 7583703085)) (node (lf 14564384979) (lf 7453286337776762372134) (lf 14564384979) (lf 14564384979)) (lf 2105597) (lf 88521021857818)) (node (node (lf 33539064487979) (lf 8781559984283183562766) (lf 33539064487979) (lf 33539064487979)) (node (lf 14832853205) (lf 9224471024023693590598) (lf 14832853205) (lf 14832853205)) (lf 5756068777307456864272) (lf 1157562553255018518))))) (node (node (node (node (node (lf 40134926082057) (lf 891801247240732698) (lf 40134926082057) (lf 40134926082057)) (node (lf 67623924949035) (lf 9224317870850037137422) (lf 67623924949035) (lf 67623924949035)) (node (lf 16980353237) (lf 9224444004624952574026) (lf 16980353237) (lf 16980353237)) (lf 7600743184681767469072)) (node (node (lf 972878685320454294) (lf 1157559257941311558) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 1515681) (lf 801723200399769622) (lf 1515681) (lf 1515681)) (lf 16980467917) (lf 9372026936926361485336)) (node (node (lf 3087335463) (lf 1071967769371164680) (lf 3087335463) (lf 3087335463)) (node (lf 114912858300615) (lf 7748434236359582302234) (lf 114912858300615) (lf 114912858300615)) (lf 17114751159) (lf 9371765739143089799212)) (node (node (lf 11879686313) (lf 1126030756914511884) (lf 11879686313) (lf 11879686313)) (node (lf 14430134471) (lf 7453376409769309945894) (lf 14430134471) (lf 14430134471)) (lf 3482023) (lf 88520752545800))) (node (node (node (lf 43433863667727) (lf 111061479538724) (lf 43433863667727) (lf 43433863667727)) (node (lf 4094124077) (lf 93461307228180) (lf 4094124077) (lf 4094124077)) (lf 14967070879) (lf 9371648630159615164432)) (node (node (lf 119859250954395) (lf 1157559260625666158) (lf 119859250954395) (lf 119859250954395)) (node (lf 5772001351) (lf 7453250300183650320406) (lf 5772001351) (lf 5772001351)) (lf 61580100878382) (lf 9371720694350722990108)) (node (node (lf 32438747504683) (lf 108856348934156) (lf 32438747504683) (lf 32438747504683)) (node (lf 8781650092566125265038) (lf 765703198936973348) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 16712114361) (lf 9372080992216517935150)) (node (node (lf 1482805) (lf 9002686725987477143566) (lf 1482805) (lf 1482805)) (node (lf 14564384921) (lf 7453286339975785627690) (lf 14564384921) (lf 14564384921)) (lf 3473729) (lf 97867339808780))) (node (node (node (lf 936845490254913678) (lf 1071947981584711718) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 12684992669) (lf 1071950177184858132) (lf 12684992669) (lf 12684992669)) (lf 2105565) (lf 6862999522521609830416)) (node (node (lf 52228882915343) (lf 1071939182068416520) (lf 52228882915343) (lf 52228882915343)) (node (lf 1663051) (lf 8781596017478249103382) (lf 1663051) (lf 1663051)) (lf 1974449) (lf 9298140883638609985564)) (node (node (lf 1433647) (lf 115454224138252) (lf 1433647) (lf 1433647)) (node (lf 50033618231379) (lf 909824986230177828) (lf 50033618231379) (lf 50033618231379)) (lf 138004481663163) (lf 9298077849736501100602)) (node (node (lf 34638307680279) (lf 1125977980355772430) (lf 34638307680279) (lf 34638307680279)) (node (lf 50033349713947) (lf 9224317886243199926314) (lf 50033349713947) (lf 50033349713947)) (lf 3473755) (lf 801729253887852558))) (node (node (node (lf 47282624069655) (lf 1157559256062263338) (lf 47282624069655) (lf 47282624069655)) (node (lf 17114325175) (lf 1071972167417741332) (lf 17114325175) (lf 17114325175)) (lf 16644964520) (lf 9371927853336512643088)) (node (node (lf 8191210140627843072142) (lf 945847186716147720) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1679563) (lf 6567788572444494970906) (lf 1679563) (lf 1679563)) (lf 8389566517) (lf 9150422816960100646942)) (node (node (lf 105015105872015) (lf 909824986230177804) (lf 105015105872015) (lf 105015105872015)) (node (lf 14832804051) (lf 1126015363751493668) (lf 14832804051) (lf 14832804051)) (lf 14093889002892771967038) (lf 9150566958536455831630)) (node (node (lf 3825541145) (lf 7305712371992677990414) (lf 3825541145) (lf 3825541145)) (node (lf 9224371956933029609626) (lf 9003083062545895768114) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3506553) (lf 141303619682324)))) (node (node (node (node (lf 39585103151113) (lf 1157540563290570778) (lf 39585103151113) (lf 39585103151113)) (node (lf 105015911211163) (lf 82465788182548) (lf 105015911211163) (lf 105015911211163)) (node (lf 16980353181) (lf 9224471046013926146158) (lf 16980353181) (lf 16980353181)) (lf 6198808649475800924176)) (node (node (lf 32437673631771) (lf 1157540566511796298) (lf 32437673631771) (lf 32437673631771)) (node (lf 2105505) (lf 1071939182068531222) (lf 2105505) (lf 2105505)) (lf 16174915757) (lf 7526983236581629083676)) (node (node (lf 11678318759) (lf 1098993765584617480) (lf 11678318759) (lf 11678318759)) (node (lf 122609439695047) (lf 7748524308352129875994) (lf 122609439695047) (lf 122609439695047)) (lf 139654621708470) (lf 9298086849239174463532)) (node (node (lf 16174686353) (lf 747675606019375118) (lf 16174686353) (lf 16174686353)) (node (lf 14430036119) (lf 9224263840848648126502) (lf 14430036119) (lf 14430036119)) (lf 3408153) (lf 111061479538696))) (node (node (node (lf 42884040736783) (lf 115457378631716) (lf 42884040736783) (lf 42884040736783)) (node (lf 4094074909) (lf 115454224138260) (lf 4094074909) (lf 4094074909)) (lf 17114587343) (lf 7600770206279531741200)) (node (node (lf 33537051025429) (lf 115454223941640) (lf 33537051025429) (lf 33537051025429)) (node (lf 14362984647) (lf 9224137731262988501014) (lf 14362984647) (lf 14362984647)) (lf 131407411798191) (lf 9371765730346996776988)) (node (node (lf 102816082665643) (lf 909809593067159564) (lf 102816082665643) (lf 102816082665643)) (node (lf 5436448841) (lf 945847186716147748) (lf 5436448841) (lf 5436448841)) (lf 68727731871803) (lf 7822320306140008218676)) (node (node (lf 64324987412517) (lf 6272586617472006963214) (lf 64324987412517) (lf 64324987412517)) (node (lf 14564270233) (lf 9224173771055123808298) (lf 14564270233) (lf 14564270233)) (lf 3457353) (lf 141300800765964))) (node (node (node (lf 46732801187861) (lf 1125991174965772326) (lf 46732801187861) (lf 46732801187861)) (node (lf 8523341883) (lf 909824986230177812) (lf 8523341883) (lf 8523341883)) (lf 1777825) (lf 7822257235954015617040)) (node (node (lf 86441664234464075638292494) (lf 1071941381091704840) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 120410416455883) (lf 9224443976037650251798) (lf 120410416455883) (lf 120410416455883)) (lf 16443662515) (lf 6862963501421172195358)) (node (node (lf 61026049810471) (lf 891803990382395404) (lf 61026049810471) (lf 61026049810471)) (node (lf 120410953392339) (lf 1125997771565187108) (lf 120410953392339) (lf 120410953392339)) (lf 68727732084797) (lf 9371873833230728282170)) (node (node (lf 101717107859607) (lf 7453232281387094294542) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733439179) (lf 7453376416366379712562) (lf 121510733439179) (lf 121510733439179)) (lf 3473761) (lf 945844441963970574))) (node (node (node (lf 118209782210711) (lf 945853789087875122) (lf 118209782210711) (lf 118209782210711)) (node (lf 516145) (lf 1126030756914511892) (lf 516145) (lf 516145)) (lf 2056427) (lf 6346382606463792283672)) (node (node (lf 270361) (lf 945849385739436040) (lf 270361) (lf 270361)) (node (lf 1695823) (lf 8781397861293667696666) (lf 1695823) (lf 1695823)) (lf 139104664576213) (lf 8043699237328807100446)) (node (node (lf 8781442908838841073806) (lf 1125997771565187084) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1098999269854716114) (lf 6567806593440074252326) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 9445881521099197104318) (lf 9372026971011221946454)) (node (node (lf 12416639129) (lf 9002812826777043746830) (lf 12416639129) (lf 12416639129)) (node (lf 6241869901) (lf 9002920943954426413126) (lf 6241869901) (lf 6241869901)) (lf 3473789) (lf 801729254424723478)))) (node (node (node (node (lf 42334217805837) (lf 1125988427864424474) (lf 42334217805837) (lf 42334217805837)) (node (lf 138001260044443) (lf 84664811470868) (lf 138001260044443) (lf 138001260044443)) (lf 6376054863) (lf 6715317483540607893520)) (node (node (lf 31887850700827) (lf 1126010968322555978) (lf 31887850700827) (lf 31887850700827)) (node (lf 1745097) (lf 7305658333195195957270) (lf 1745097) (lf 1745097)) (lf 131957100478636) (lf 9150296715071022415900)) (node (node (lf 31338833174565) (lf 1126034055449444360) (lf 31338833174565) (lf 31338833174565)) (node (lf 122609439694991) (lf 9002920919765170602010) (lf 122609439694991) (lf 122609439694991)) (lf 1693423836756607064) (lf 8043618181331607306286)) (node (node (lf 3624304691) (lf 909805195020632078) (lf 3624304691) (lf 3624304691)) (node (lf 8120901719) (lf 9224281855247157641254) (lf 8120901719) (lf 8120901719)) (lf 3359007) (lf 88520215609356))) (node (node (node (lf 113261375783055) (lf 141303619682340) (lf 113261375783055) (lf 113261375783055)) (node (lf 8389107741) (lf 765703198936973332) (lf 8389107741) (lf 8389107741)) (lf 106390194915959185433296928) (lf 6715389541134645952528)) (node (node (lf 85837127663781805736280076) (lf 1098956382188716040) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1477229061658452038) (lf 9002812831175090257942) (lf 1477229061658452038) (lf 1477229061658452038)) (lf 1080995317913600174) (lf 9150422815860589019164)) (node (node (lf 128655344107691) (lf 765696601867108364) (lf 128655344107691) (lf 128655344107691)) (node (lf 14027448525) (lf 801734195516096548) (lf 14027448525) (lf 14027448525)) (lf 68177976049722) (lf 9372080995515052818484)) (node (node (lf 134702859460787) (lf 747675606019506190) (lf 134702859460787) (lf 134702859460787)) (node (lf 67626206978123) (lf 9002902914162754109482) (lf 67626206978123) (lf 67626206978123)) (lf 3391829) (lf 141303619682316))) (node (node (node (lf 46182978256917) (lf 891806193365336106) (lf 46182978256917) (lf 46182978256917)) (node (lf 8523341871) (lf 945864778902454292) (lf 8523341871) (lf 8523341871)) (lf 1990891) (lf 9371783738148436525072)) (node (node (lf 87421577519247) (lf 108856349065224) (lf 87421577519247) (lf 87421577519247)) (node (lf 1679437) (lf 801725399423025178) (lf 1679437) (lf 1679437)) (lf 16846315731) (lf 7600842271570151194654)) (node (node (lf 97318524510375) (lf 1125991174495322124) (lf 97318524510375) (lf 97318524510375)) (node (lf 133055538446547) (lf 1098987168514752548) (lf 133055538446547) (lf 133055538446547)) (lf 16980599029) (lf 9298140900131284402234)) (node (node (lf 12282388647) (lf 9224119712466432475150) (lf 12282388647) (lf 12282388647)) (node (lf 122610245001371) (lf 9224263847445717893170) (lf 122610245001371) (lf 122610245001371)) (lf 3457381) (lf 88521021014036))) (node (node (node (lf 117659959230615) (lf 909835987185123398) (lf 117659959230615) (lf 117659959230615)) (node (lf 1564849) (lf 6567734527049943171094) (lf 1564849) (lf 1564849)) (lf 16040943819) (lf 6641539518842936737816)) (node (node (lf 1319065) (lf 891810587452260360) (lf 1319065) (lf 1319065)) (node (lf 52232104534087) (lf 7305676349792728727578) (lf 52232104534087) (lf 52232104534087)) (lf 1135043461982863540) (lf 9298140884738121613342)) (node (node (lf 3288719377) (lf 1126008766681628684) (lf 3288719377) (lf 3288719377)) (node (lf 47834326425623) (lf 9002776811174164250662) (lf 47834326425623) (lf 47834326425623)) (lf 1056889) (lf 9372081028500401651824)) (node (node (lf 16711622825) (lf 9002902898769591320590) (lf 16711622825) (lf 16711622825)) (node (lf 8389369933) (lf 9224317901636362715206) (lf 8389369933) (lf 8389369933)) (lf 3473791) (lf 1157555956185153558)))) (node (node (node (node (lf 1171471) (lf 108856349065249) (lf 1171471) (lf 1171471)) (node (lf 9224227824150619963546) (lf 1071941381091704852) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 8523603999) (lf 7822122127965194256400)) (node (node (lf 120409073901723) (lf 1098993768604794962) (lf 120409073901723) (lf 120409073901723)) (node (lf 47834058006599) (lf 9002758787979561713686) (lf 47834058006599) (lf 47834058006599)) (lf 69826572574799) (lf 6862963500321660567580)) (node (node (lf 11879653543) (lf 747675606019325964) (lf 11879653543) (lf 11879653543)) (node (lf 8781650092566125297862) (lf 9224317877447106904090) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 2040053) (lf 7896134300734210031662)) (node (node (lf 1089973376620331187) (lf 1125977980355641358) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 8120901705) (lf 9003083055948826001446) (lf 8120901705) (lf 8120901705)) (lf 3457325) (lf 88521021014028))) (node (node (node (lf 9346855575561) (lf 1157518573862993958) (lf 9346855575561) (lf 9346855575561)) (node (lf 16980091067) (lf 1125991174495322132) (lf 16980091067) (lf 16980091067)) (lf 2105567) (lf 9150359758868735950864)) (node (node (lf 120958896832669) (lf 108856348934152) (lf 120958896832669) (lf 120958896832669)) (node (lf 14027399367) (lf 9224263832052555104278) (lf 14027399367) (lf 14027399367)) (lf 13577380161132323012656) (lf 8043699236229295472668)) (node (node (lf 11068316686594672508940) (lf 91262015537164) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 14027432137) (lf 1071950177184858148) (lf 14027432137) (lf 14027432137)) (lf 139105067032763) (lf 9371900852629469298742)) (node (node (lf 134152768102578) (lf 909805195020763150) (lf 134152768102578) (lf 134152768102578)) (node (lf 67626341195851) (lf 9002920928561263624234) (lf 67626341195851) (lf 67626341195851)) (lf 3359063) (lf 725164211931660302))) (node (node (node (lf 47832447000599) (lf 945849391041364010) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819325087) (lf 945866977925742612) (lf 12819325087) (lf 12819325087)) (lf 16712081609) (lf 9371864802941729341456)) (node (node (lf 122606218043535) (lf 134148203511816) (lf 122606218043535) (lf 122606218043535)) (node (lf 1495245659191222284) (lf 1071941381091786778) (lf 1495245659191222284) (lf 1495245659191222284)) (lf 8389599349) (lf 7527109338470707314718)) (node (node (lf 96218744414351) (lf 945849385739436044) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327135158293) (lf 1098989367538040868) (lf 64327135158293) (lf 64327135158293)) (lf 2089087) (lf 8043744299713359953998)) (node (node (lf 12282290327) (lf 7748398200965493506062) (lf 12282290327) (lf 12282290327)) (node (lf 138003407790235) (lf 9224281861844227407922) (lf 138003407790235) (lf 138003407790235)) (lf 3408249) (lf 97867339808788))) (node (node (node (lf 31337759301653) (lf 1071965573770756166) (lf 31337759301653) (lf 31337759301653)) (node (lf 1548465) (lf 9002704744784033169430) (lf 1548465) (lf 1548465)) (lf 15772246187) (lf 7527046284777389129752)) (node (node (lf 3557138469) (lf 1125997771565187080) (lf 3557138469) (lf 3557138469)) (node (lf 52232104534031) (lf 9002776804577094483994) (lf 52232104534031) (lf 52232104534031)) (lf 17114800371) (lf 7527055302971760164908)) (node (node (lf 7583703057) (lf 1071972167417741324) (lf 7583703057) (lf 7583703057)) (node (lf 14564384967) (lf 7748434242956652068902) (lf 14564384967) (lf 14564384967)) (lf 2105593) (lf 17247076360)) (node (node (lf 67624059232299) (lf 9002920913168100835342) (lf 67624059232299) (lf 67624059232299)) (node (lf 14832853197) (lf 8781596046065551425610) (lf 14832853197) (lf 14832853197)) (lf 6346364587667236257808) (lf 88521021095962))))) (node (node (node (node (node (lf 21991843299337) (lf 909815645750247450) (lf 21991843299337) (lf 21991843299337)) (node (lf 67623924949019) (lf 9003083042754686468110) (lf 67623924949019) (lf 67623924949019)) (node (lf 14832803997) (lf 9224471026222716846154) (lf 14832803997) (lf 14832803997)) (lf 7822104113566684741648)) (node (node (lf 972878685320454294) (lf 1126008769299300422) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 2105529) (lf 891795194289356822) (lf 2105529) (lf 2105529)) (lf 16980467885) (lf 9372080980121890029592)) (node (node (lf 3624206375) (lf 1098989367538040840) (lf 3624206375) (lf 3624206375)) (node (lf 131405666967755) (lf 8781451904489196240922) (lf 131405666967755) (lf 131405666967755)) (lf 16309215415) (lf 8043618180232095678508)) (node (node (lf 11879686289) (lf 1126034055449444364) (lf 11879686289) (lf 11879686289)) (node (lf 118211661586583) (lf 7748524314949199642662) (lf 118211661586583) (lf 118211661586583)) (lf 3514795) (lf 91270269943816))) (node (node (node (lf 25290780835855) (lf 141300800765988) (lf 25290780835855) (lf 25290780835855)) (node (lf 4094124061) (lf 97859890610196) (lf 4094124061) (lf 4094124061)) (lf 14967038159) (lf 6346391609265000529936)) (node (node (lf 119859250970779) (lf 1157562559160598638) (lf 119859250970779) (lf 119859250970779)) (node (lf 118211393167559) (lf 7748398205363540017174) (lf 118211393167559) (lf 118211393167559)) (lf 69276682272814) (lf 7527055294175667142684)) (node (node (lf 3087368235) (lf 111055640625164) (lf 3087368235) (lf 3087368235)) (node (lf 8781650092016033906830) (lf 801731996492808228) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 2056315) (lf 9371765743541136310324)) (node (node (lf 31339638579237) (lf 9224047654872394416142) (lf 31339638579237) (lf 31339638579237)) (node (lf 14564368585) (lf 7748434245155675324458) (lf 14564368585) (lf 14564368585)) (lf 3506497) (lf 108862456250380))) (node (node (node (lf 114361021759633) (lf 1157555957258895398) (lf 114361021759633) (lf 114361021759633)) (node (lf 16980091053) (lf 1098971775351734292) (lf 16980091053) (lf 16980091053)) (lf 1810593) (lf 7822230214356251344912)) (node (node (lf 52231030431771) (lf 1098960780235292680) (lf 52231030431771) (lf 52231030431771)) (node (lf 5235114059) (lf 9002956946363166375958) (lf 5235114059) (lf 5235114059)) (lf 2007283) (lf 9371927859933582409756)) (node (node (lf 26941189349415) (lf 130849265975308) (lf 26941189349415) (lf 26941189349415)) (node (lf 5772050515) (lf 945853783786012708) (lf 5772050515) (lf 5772050515)) (lf 9372081034555501134010) (lf 7896134307331279798330)) (node (node (lf 30239992635415) (lf 6272640660667535507470) (lf 30239992635415) (lf 30239992635415)) (node (lf 67626072694811) (lf 9003083058147849257002) (lf 67626072694811) (lf 67626072694811)) (lf 3375457) (lf 891801246435426318))) (node (node (node (lf 47282624118807) (lf 891810593559330866) (lf 47282624118807) (lf 47282624118807)) (node (lf 12819226783) (lf 1098993765584617492) (lf 12819226783) (lf 12819226783)) (lf 16107765928) (lf 9372026932528314974224)) (node (node (lf 1318945) (lf 1125991174495322120) (lf 1318945) (lf 1318945)) (node (lf 14832738507) (lf 7305658335394219212826) (lf 14832738507) (lf 14832738507)) (lf 68727329169461) (lf 9297996769550045495326)) (node (node (lf 131403384938639) (lf 945853783786012684) (lf 131403384938639) (lf 131403384938639)) (node (lf 16443416787) (lf 1099009158747635748) (lf 16443416787) (lf 16443416787)) (lf 17114816751) (lf 9298140911126400680014)) (node (node (lf 8120639513) (lf 7453286324582622838798) (lf 8120639513) (lf 8120639513)) (node (lf 9224362949183415074970) (lf 9224443991430813040690) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3539321) (lf 725164212468531222)))) (node (node (node (node (lf 24740957921293) (lf 1071945232335880218) (lf 24740957921293) (lf 24740957921293)) (node (lf 102816351084699) (lf 765694402843820052) (lf 102816351084699) (lf 102816351084699)) (lf 6376087639) (lf 6346382602065745772560)) (node (node (lf 50029859676187) (lf 1071967772794011722) (lf 50029859676187) (lf 50029859676187)) (node (lf 9445588753034933305504) (lf 1098960780235407382) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 16980222125) (lf 7600770212876601507868)) (node (node (lf 12215189671) (lf 1126015363751493640) (lf 12215189671) (lf 12215189671)) (node (lf 131405532717255) (lf 8781541976481743814682) (lf 131405532717255) (lf 131405532717255)) (lf 136355683942582) (lf 9371873825534146887724)) (node (node (lf 1466419) (lf 765690004797292558) (lf 1466419) (lf 1466419)) (node (lf 8191327264458147414166) (lf 7748542329347709157414) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3490073) (lf 115454224113672))) (node (node (node (lf 113811198828687) (lf 130849265975329) (lf 113811198828687) (lf 113811198828687)) (node (lf 8389107765) (lf 130849265975316) (lf 8389107765) (lf 8389107765)) (lf 14966972575) (lf 8043492064049366286352)) (node (node (lf 51129237069845) (lf 891790796242665480) (lf 51129237069845) (lf 51129237069845)) (node (lf 1646665) (lf 7453286328980669349910) (lf 1646665) (lf 1646665)) (lf 140203773255855) (lf 7527109337371195686940)) (node (node (lf 129205167055019) (lf 1071939182068416524) (lf 129205167055019) (lf 129205167055019)) (node (lf 5436448785) (lf 1071947978161569828) (lf 5436448785) (lf 5436448785)) (lf 69827243499579) (lf 8043708256622689763380)) (node (node (lf 64324987412501) (lf 6567734522651896659982) (lf 64324987412501) (lf 64324987412501)) (node (lf 16711884953) (lf 7453376411968333201450) (lf 16711884953) (lf 16711884953)) (lf 3391821) (lf 115459526115340))) (node (node (node (lf 28589181566997) (lf 1157562554328760358) (lf 28589181566997) (lf 28589181566997)) (node (lf 4228309039) (lf 945853783786012692) (lf 4228309039) (lf 4228309039)) (lf 2105553) (lf 7896044212248988041232)) (node (node (lf 86441664369572614550798358) (lf 1098962979258581000) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 128656686547147) (lf 9224470997635414523926) (lf 128656686547147) (lf 128656686547147)) (lf 2056435) (lf 7527046288075924013086)) (node (node (lf 34637770743823) (lf 909818389160312844) (lf 34637770743823) (lf 34637770743823)) (node (lf 119861130461395) (lf 909835981346619428) (lf 119861130461395) (lf 119861130461395)) (lf 14020102025499227619420) (lf 8043735281518988918842)) (node (node (lf 12416639143) (lf 7748380186566983991310) (lf 12416639143) (lf 12416639143)) (node (lf 121510733439131) (lf 7748524321546269409330) (lf 121510733439131) (lf 121510733439131)) (lf 3490145) (lf 1071945231530573838))) (node (node (node (lf 100066162573463) (lf 1157555958064201778) (lf 100066162573463) (lf 100066162573463)) (node (lf 96718788214909369626001440) (lf 1126034055449444372) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 1925323) (lf 6862891440528599253016)) (node (node (lf 270353) (lf 1071950177184858120) (lf 270353) (lf 270353)) (node (lf 44535523139655) (lf 9002758790178584969242) (lf 44535523139655) (lf 44535523139655)) (lf 139104664576181) (lf 8043708244528061857822)) (node (node (lf 8781505959783715651726) (lf 945864778902454284) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1761367) (lf 7305676356389798494246) (lf 1761367) (lf 1761367)) (lf 2105473) (lf 9298239996915272777818)) (node (node (lf 12416622761) (lf 9224173755661961019406) (lf 12416622761) (lf 12416622761)) (node (lf 8389369947) (lf 9224281872839343685702) (lf 8389369947) (lf 8389369947)) (lf 3506557) (lf 909815645481811990)))) (node (node (node (node (lf 24191134990349) (lf 97859890610209) (lf 24191134990349) (lf 24191134990349)) (node (lf 7010609527555859234970) (lf 747682203089190932) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 8523604055) (lf 6862891436130552741904)) (node (node (lf 49480036745243) (lf 1071972170840522834) (lf 49480036745243) (lf 49480036745243)) (node (lf 1745101) (lf 7453232285785140805654) (lf 1745101) (lf 1745101)) (lf 138554170245292) (lf 9297870667660967264284)) (node (node (lf 22542605918217) (lf 78066667864076) (lf 22542605918217) (lf 22542605918217)) (node (lf 131405532717199) (lf 9224281848650087874586) (lf 131405532717199) (lf 131405532717199)) (lf 13872528070710125068344) (lf 9297996778346138517550)) (node (node (lf 3892740147) (lf 945833992576466958) (lf 3892740147) (lf 3892740147)) (node (lf 5973401625) (lf 8781596026274342125606) (lf 5973401625) (lf 5973401625)) (lf 3408159) (lf 10804690956))) (node (node (node (lf 927837191354318991) (lf 137449758998564) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12685107381) (lf 891803990382395412) (lf 12685107381) (lf 12685107381)) (lf 1827037) (lf 7527046280379342618640)) (node (node (lf 85837127663781805736230924) (lf 1125977980355592200) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 14027399367) (lf 9224173760060007530518) (lf 14027399367) (lf 14027399367)) (lf 1144046262788145326) (lf 9297996768450533867548)) (node (node (lf 128655344124075) (lf 801725399422943244) (lf 128655344124075) (lf 128655344124075)) (node (lf 14027448521) (lf 891806189405683748) (lf 14027448521) (lf 14027448521)) (lf 69277487677498) (lf 8043618185729653817398)) (node (node (lf 103366442524850) (lf 765690004797423630) (lf 103366442524850) (lf 103366442524850)) (node (lf 51133398212635) (lf 9224263843047671382058) (lf 51133398212635) (lf 51133398212635)) (lf 3424597) (lf 137449758998540))) (node (node (node (lf 1237015) (lf 1157533967294447658) (lf 1237015) (lf 1237015)) (node (lf 8523341855) (lf 1071965570347876372) (lf 8523341855) (lf 8523341855)) (lf 1982698) (lf 7600977371862391160848)) (node (node (lf 122606218076311) (lf 111055640756232) (lf 122606218076311) (lf 122606218076311)) (node (lf 44535388921869) (lf 891797393312612378) (lf 44535388921869) (lf 44535388921869)) (lf 16846315699) (lf 8043564129339985739806)) (node (node (lf 97318524510351) (lf 801734195516096524) (lf 97318524510351) (lf 97318524510351)) (node (lf 1744981) (lf 1126008766681628708) (lf 1744981) (lf 1744981)) (lf 16980549853) (lf 9371927876426256826426)) (node (node (lf 12282388631) (lf 6567806580245934718990) (lf 12282388631) (lf 12282388631)) (node (lf 138003407855819) (lf 7748542335944778924082) (lf 138003407855819) (lf 138003407855819)) (lf 3408241) (lf 91270269943828))) (node (node (node (lf 117659959279767) (lf 1157536168196784198) (lf 117659959279767) (lf 117659959279767)) (node (lf 1564833) (lf 7305604289999667413014) (lf 1564833) (lf 1564833)) (lf 16040943787) (lf 6862900447727854010392)) (node (node (lf 1319057) (lf 909824986230177800) (lf 1319057) (lf 1319057)) (node (lf 61028197556295) (lf 7453250302382673575962) (lf 61028197556295) (lf 61028197556295)) (lf 1117027414004367540) (lf 9371927861033094037534)) (node (node (lf 3288703017) (lf 945866977925742604) (lf 3288703017) (lf 3288703017)) (node (lf 12617996333166656897046) (lf 9224137740059081523238) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 1056881) (lf 9372081032898448162936)) (node (node (lf 16711622809) (lf 9224263827654508593166) (lf 16711622809) (lf 16711622809)) (node (lf 6241755165) (lf 9003083073541012045894) (lf 6241755165) (lf 6241755165)) (lf 3506559) (lf 1098966829831716886)))) (node (node (node (node (lf 25840603766799) (lf 108862456250404) (lf 25840603766799) (lf 25840603766799)) (node (lf 9224218816401005428890) (lf 1098962979258581012) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 14967070935) (lf 7895909104260166680592)) (node (node (lf 102265185861787) (lf 1098993766457311314) (lf 102265185861787) (lf 102265185861787)) (node (lf 47284235075655) (lf 9224119716864478986262) (lf 47284235075655) (lf 47284235075655)) (lf 69826572574767) (lf 7600833263271384809500)) (node (node (lf 12416524455) (lf 891790796242665484) (lf 12416524455) (lf 12416524455)) (node (lf 8191291231262545068174) (lf 9003083049351756234778) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 2040025) (lf 8043708253324154880046)) (node (node (lf 133053122248883) (lf 675618011847245838) (lf 133053122248883) (lf 133053122248883)) (node (lf 8120901657) (lf 9224443984833743274022) (lf 8120901657) (lf 8120901657)) (lf 3375425) (lf 91270269943820))) (node (node (node (lf 26939175854093) (lf 891803996489564198) (lf 26939175854093) (lf 26939175854093)) (node (lf 12685058221) (lf 891806189405683732) (lf 12685058221) (lf 12685058221)) (lf 1826977) (lf 9371720687753653223440)) (node (node (lf 1302559) (lf 115454224007176) (lf 1302559) (lf 1302559)) (node (lf 14564270279) (lf 8781559988681230073878) (lf 14564270279) (lf 14564270279)) (lf 1657395039200477232) (lf 8043735265026314502172)) (node (node (lf 11879686315) (lf 97859890610188) (lf 11879686315) (lf 11879686315)) (node (lf 14027432081) (lf 1098971775351734308) (lf 14027432081) (lf 14027432081)) (lf 140204578791643) (lf 9372062982216054931510)) (node (node (lf 134153036538034) (lf 945833992576598030) (lf 134153036538034) (lf 134153036538034)) (node (lf 52232909840411) (lf 9224281857446180896810) (lf 52232909840411) (lf 52232909840411)) (lf 3424599) (lf 88520215789582))) (node (node (node (lf 47832447049751) (lf 945849388893880362) (lf 47832447049751) (lf 47832447049751)) (node (lf 17114325179) (lf 1071967769371164692) (lf 17114325179) (lf 17114325179)) (lf 16712081577) (lf 8043708236831480463376)) (node (node (lf 7010483411371519295630) (lf 137447141048328) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 14027432139) (lf 1098962979258662938) (lf 14027432139) (lf 14027432139)) (lf 68727597867093) (lf 7896044219945569435678)) (node (node (lf 131403384971431) (lf 1098971775351734284) (lf 131403384971431) (lf 131403384971431)) (node (lf 12544308438262711230546) (lf 1126010965704917028) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 69827243663455) (lf 8855401038958056620110)) (node (node (lf 7010591510958326464662) (lf 8781415869095107444750) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029675210) (lf 8781596032871411892274) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3424633) (lf 108862456250388))) (node (node (node (lf 48929945346069) (lf 1157555959406379078) (lf 48929945346069) (lf 48929945346069)) (node (lf 1548449) (lf 9224065673668950442006) (lf 1548449) (lf 1548449)) (lf 16980517099) (lf 8043555118842196099096)) (node (node (lf 28590255439909) (lf 1071965570347876360) (lf 28590255439909) (lf 28590255439909)) (node (lf 61028197556239) (lf 9224137733462011756570) (lf 61028197556239) (lf 61028197556239)) (lf 17114800311) (lf 7600842279266732589100)) (node (node (lf 11879702701) (lf 1098993765584617484) (lf 11879702701) (lf 11879702701)) (node (lf 119311441649815) (lf 8781451911086266007590) (lf 119311441649815) (lf 119311441649815)) (lf 2105585) (lf 88520215609352)) (node (node (lf 67624059232283) (lf 9224281842053018107918) (lf 67624059232283) (lf 67624059232283)) (node (lf 16980353243) (lf 9002956974950468698186) (lf 16980353243) (lf 16980353243)) (lf 6641512492847125954576) (lf 747686059164614682))))) (node (node (node (node (node (lf 39584029343753) (lf 1157536165243994138) (lf 39584029343753) (lf 39584029343753)) (node (lf 67623924883483) (lf 9224443971639603740686) (lf 67623924883483) (lf 67623924883483)) (node (lf 16980353229) (lf 9003083080138081812562) (lf 16980353229) (lf 16980353229)) (lf 8043465042451602014224)) (node (node (lf 118759605141657) (lf 1157562556476244038) (lf 118759605141657) (lf 118759605141657)) (node (lf 1450145) (lf 909809593067274262) (lf 1450145) (lf 1450145)) (lf 16980517069) (lf 6346391615862070296604)) (node (node (lf 3624255527) (lf 1126010965704917000) (lf 3624255527) (lf 3624255527)) (node (lf 114912858300559) (lf 9002812833374113513498) (lf 114912858300559) (lf 114912858300559)) (lf 17114521783) (lf 7600977387255553949740)) (node (node (lf 11879653521) (lf 693632409685622798) (lf 11879653521) (lf 11879653521)) (node (lf 14430134423) (lf 8781541983078813581350) (lf 14430134423) (lf 14430134423)) (lf 3547567) (lf 93461307203592))) (node (node (node (lf 42882966880271) (lf 115454224138273) (lf 42882966880271) (lf 42882966880271)) (node (lf 8389107771) (lf 108856349065236) (lf 8389107771) (lf 8389107771)) (lf 17114587351) (lf 6862900443329807499280)) (node (node (lf 1286173) (lf 1126034058066739316) (lf 1286173) (lf 1286173)) (node (lf 13826064583) (lf 8781415873493153955862) (lf 13826064583) (lf 13826064583)) (lf 140203907735787) (lf 7600842270470639566876)) (node (node (lf 3892674603) (lf 747680004065902604) (lf 3892674603) (lf 3892674603)) (node (lf 5436465229) (lf 891803990382395428) (lf 5436465229) (lf 5436465229)) (lf 69827377979483) (lf 7822257255745224917044)) (node (node (lf 33538661834789) (lf 693632410356760590) (lf 33538661834789) (lf 33538661834789)) (node (lf 16711885013) (lf 8781451913285289263146) (lf 16711885013) (lf 16711885013)) (lf 3522881) (lf 141300532297740))) (node (node (node (lf 29139004497941) (lf 1125991174495322145) (lf 29139004497941) (lf 29139004497941)) (node (lf 16980091037) (lf 1125993373518610452) (lf 16980091037) (lf 16980091037)) (lf 1777873) (lf 8043591143241168617488)) (node (node (lf 34636696838159) (lf 84664811470856) (lf 34636696838159) (lf 34636696838159)) (node (lf 6040420427) (lf 9224317875248083648534) (lf 6040420427) (lf 6040420427)) (lf 16846332147) (lf 9372026939125384740892)) (node (node (lf 34637770743847) (lf 137447141048332) (lf 34637770743847) (lf 34637770743847)) (node (lf 6040485971) (lf 1071954575231434788) (lf 6040485971) (lf 6040485971)) (lf 9298289549712696230074) (lf 8043708259921224646714)) (node (node (lf 101717107957911) (lf 6567788565847425204238) (lf 101717107957911) (lf 101717107957911)) (node (lf 67626072629275) (lf 9224443987032766529578) (lf 67626072629275) (lf 67626072629275)) (lf 3408225) (lf 909815644944941070))) (node (node (node (lf 118208171548823) (lf 909824992068845618) (lf 118208171548823) (lf 118208171548823)) (node (lf 17114325167) (lf 1126015363751493652) (lf 17114325167) (lf 17114325167)) (lf 16644636840) (lf 9372080975723843518480)) (node (node (lf 270367) (lf 891806189405683720) (lf 270367) (lf 270367)) (node (lf 1712333) (lf 7453232287984164061210) (lf 1712333) (lf 1712333)) (lf 7852433461) (lf 9371783745845017919518)) (node (node (lf 7010555477762724118670) (lf 1071954575231434764) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16443449557) (lf 1126030756914511908) (lf 16443449557) (lf 16443449557)) (lf 17114718431) (lf 9371927887421373104206)) (node (node (lf 12416639157) (lf 7748434229762512535566) (lf 12416639157) (lf 12416639157)) (node (lf 9224371956382669815962) (lf 9224471013028577312818) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3391869) (lf 88520752660502)))) (node (node (node (node (lf 42333143965709) (lf 1098966830100152346) (lf 42333143965709) (lf 42333143965709)) (node (lf 138001260109995) (lf 1098960780235292692) (lf 138001260109995) (lf 138001260109995)) (lf 8523604059) (lf 6420169578360718196752)) (node (node (lf 50031738724379) (lf 1157555959674814538) (lf 50031738724379) (lf 50031738724379)) (node (lf 14295867593) (lf 1125982378402283542) (lf 14295867593) (lf 14295867593)) (lf 138554573144268) (lf 8043492070646436053020)) (node (node (lf 12215238823) (lf 1099009158747635720) (lf 12215238823) (lf 12215238823)) (node (lf 113813078204559) (lf 9002902905366661087258) (lf 113813078204559) (lf 113813078204559)) (lf 139654621479094) (lf 9298140892434703007788)) (node (node (lf 32439284441139) (lf 801718802353127438) (lf 32439284441139) (lf 32439284441139)) (node (lf 5973401685) (lf 8781559997477323096102) (lf 5973401685) (lf 5973401685)) (lf 3391773) (lf 115459526115336))) (node (node (node (lf 95668115996815) (lf 130850541649956) (lf 95668115996815) (lf 95668115996815)) (node (lf 4094009373) (lf 134148203511828) (lf 4094009373) (lf 4094009373)) (lf 17114587295) (lf 7527028265980833103888)) (node (node (lf 51129237069837) (lf 945833992576417800) (lf 51129237069837) (lf 51129237069837)) (node (lf 44535120453641) (lf 7748434234160559046678) (lf 44535120453641) (lf 44535120453641)) (lf 1144046262788374734) (lf 8043618171436002656284)) (node (node (lf 102266259734699) (lf 84664811470860) (lf 102266259734699) (lf 102266259734699)) (node (lf 7583965257) (lf 1098969576328445988) (lf 7583965257) (lf 7583965257)) (lf 69277555056730) (lf 9371873829932193398836)) (node (node (lf 64324987297813) (lf 9002704740385986658318) (lf 64324987297813) (lf 64324987297813)) (node (lf 1794139) (lf 7748524317148222898218) (lf 1794139) (lf 1794139)) (lf 3457357) (lf 141301337702412))) (node (node (node (lf 46181367611413) (lf 801734202965245994) (lf 46181367611413) (lf 46181367611413)) (node (lf 4228309023) (lf 1125997771565187092) (lf 4228309023) (lf 4228309023)) (lf 1712289) (lf 8043618164838932889616)) (node (node (lf 86441664369572614550798350) (lf 1125984577425457160) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 128657491853515) (lf 747682203089272858) (lf 128657491853515) (lf 128657491853515)) (lf 1990867) (lf 7600833264370896437278)) (node (node (lf 61026049810447) (lf 945847186716147724) (lf 61026049810447) (lf 61026049810447)) (node (lf 133055269994707) (lf 945864778902454308) (lf 133055269994707) (lf 133055269994707)) (lf 14020102025499227619388) (lf 8855419042361449857082)) (node (node (lf 12416639127) (lf 8781397854696597929998) (lf 12416639127) (lf 12416639127)) (node (lf 121510733373595) (lf 8781541989675883348018) (lf 121510733373595) (lf 121510733373595)) (lf 3514795) (lf 1157555955648282638))) (node (node (node (lf 117658348617879) (lf 1098976176418750514) (lf 117658348617879) (lf 117658348617879)) (node (lf 1564861) (lf 693636808403271702) (lf 1564861) (lf 1564861)) (lf 1925291) (lf 7526974227183351070744)) (node (node (lf 1319071) (lf 1098971775351734280) (lf 1319071) (lf 1319071)) (node (lf 61028331806795) (lf 9224119719063502241818) (lf 61028331806795) (lf 61028331806795)) (lf 139104664330421) (lf 8855419026968287068190)) (node (node (lf 8781505959783715618958) (lf 1071965570347876364) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 48934106587207) (lf 7453250308979743342630) (lf 48934106587207) (lf 48934106587207)) (lf 1056895) (lf 9372081016405773746266)) (node (node (lf 12416622745) (lf 7748524301755060109326) (lf 12416622745) (lf 12416622745)) (node (lf 6241869853) (lf 8781596043866528170054) (lf 6241869853) (lf 6241869853)) (lf 3359103) (lf 945844442500841494)))) (node (node (node (node (lf 41783321034765) (lf 97867339808804) (lf 41783321034765) (lf 41783321034765)) (node (lf 9224227824150620029098) (lf 765696601867108372) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 8523604047) (lf 7526974222785304559632)) (node (node (lf 49481915793435) (lf 1157555960211685458) (lf 49481915793435) (lf 49481915793435)) (node (lf 14228750536) (lf 7748380190965030502422) (lf 14228750536) (lf 14228750536)) (lf 138554572898476) (lf 9371657643955939688476)) (node (node (lf 26940786663433) (lf 693632409685573644) (lf 26940786663433) (lf 26940786663433)) (node (lf 122609439662223) (lf 8781596019677272358938) (lf 122609439662223) (lf 122609439662223)) (lf 1693423836756377656) (lf 9371783754641110941742)) (node (node (lf 3892756531) (lf 1071934784021889038) (lf 3892756531) (lf 3892756531)) (node (lf 5973385289) (lf 9002956955159259398182) (lf 5973385289) (lf 5973385289)) (lf 3490079) (lf 88520752545804))) (node (node (node (lf 113261375897743) (lf 141304022384676) (lf 113261375897743) (lf 113261375897743)) (node (lf 12685107373) (lf 909818389160312852) (lf 12685107373) (lf 12685107373)) (lf 1827033) (lf 7600833256674315042832)) (node (node (lf 121508719730843) (lf 2416082952) (lf 121508719730843) (lf 121508719730843)) (node (lf 14564270279) (lf 8781541974282720559126) (lf 14564270279) (lf 14564270279)) (lf 1144045712696787118) (lf 9371783744745506291740)) (node (node (lf 1417261) (lf 1098962979258581004) (lf 1417261) (lf 1417261)) (node (lf 16174948559) (lf 909820588183601188) (lf 16174948559) (lf 16174948559)) (lf 140204713140467) (lf 9371783759039157452854)) (node (node (lf 1098981675520925874) (lf 801718802353258510) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 67626206978075) (lf 7748542331546732412970) (lf 67626206978075) (lf 67626206978075)) (lf 3473749) (lf 88520215658510))) (node (node (node (lf 30238650343447) (lf 909820594022334506) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819325111) (lf 1098987168514752532) (lf 12819325111) (lf 12819325111)) (lf 958501) (lf 7896125277042280857616)) (node (node (lf 122606218076303) (lf 115454224138248) (lf 122606218076303) (lf 122606218076303)) (node (lf 51132458688525) (lf 909811792090529818) (lf 51132458688525) (lf 51132458688525)) (lf 16309182643) (lf 7600869293167915466782)) (node (node (lf 97318524477583) (lf 891806189405683724) (lf 97318524477583) (lf 97318524477583)) (node (lf 48933972369429) (lf 945866977925742628) (lf 48933972369429) (lf 48933972369429)) (lf 16980549821) (lf 9372081006510169096264)) (node (node (lf 105015642742935) (lf 7305676343195658960910) (lf 105015642742935) (lf 105015642742935)) (node (lf 120410684874907) (lf 8781560004074392862770) (lf 120410684874907) (lf 120410684874907)) (lf 3457393) (lf 141298384551956))) (node (node (node (lf 1253401) (lf 945864784204152902) (lf 1253401) (lf 1253401)) (node (lf 2105535) (lf 7453178242589612261398) (lf 2105535) (lf 2105535)) (lf 16846250187) (lf 7600770210677578252312)) (node (node (lf 3020234789) (lf 945853783786012680) (lf 3020234789) (lf 3020234789)) (node (lf 43435743043599) (lf 7748398207562563272730) (lf 43435743043599) (lf 43435743043599)) (lf 1135041812513849524) (lf 9372026940224896368670)) (node (node (lf 3288702993) (lf 1098989367538040844) (lf 3288702993) (lf 3288702993)) (node (lf 12617996333166656798742) (lf 7305712385186817523750) (lf 12617996333166656798742) (lf 12617996333166656798742)) (lf 2105599) (lf 10805583884)) (node (node (lf 1531963) (lf 7748542316153569624078) (lf 1531963) (lf 1531963)) (node (lf 8389369885) (lf 9224444002425929318470) (lf 8389369885) (lf 8389369885)) (lf 3539327) (lf 1125988427595989014)))) (node (node (node (node (lf 43432789811215) (lf 108860308766756) (lf 43432789811215) (lf 43432789811215)) (node (lf 9224227823600260169882) (lf 1125984577425457172) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 14967070927) (lf 8043483056850111528976)) (node (node (lf 119857371906203) (lf 1126015366369067090) (lf 119857371906203) (lf 119857371906203)) (node (lf 5235081287) (lf 6567806584643981230102) (lf 5235081287) (lf 5235081287)) (lf 62129856700463) (lf 8043555121041219354652)) (node (node (lf 101166882300070) (lf 1071934784021839884) (lf 101166882300070) (lf 101166882300070)) (node (lf 8781587041621250719886) (lf 9224443978236673507354) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 2039993) (lf 9298140893534214635566)) (node (node (lf 133053390684339) (lf 6124994650483552600078) (lf 133053390684339) (lf 133053390684339)) (node (lf 14564384981) (lf 9224471006431507546150) (lf 14564384981) (lf 14564384981)) (lf 3408193) (lf 93461307203596))) (node (node (node (lf 26939175854089) (lf 909818394999078950) (lf 26939175854089) (lf 26939175854089)) (node (lf 12685058205) (lf 909820588183601172) (lf 12685058205) (lf 12685058205)) (lf 1810649) (lf 7527055287578597376016)) (node (node (lf 17044242358287) (lf 134148203380744) (lf 17044242358287) (lf 17044242358287)) (node (lf 1712329) (lf 9002920917566147346454) (lf 1712329) (lf 1712329)) (lf 1974511) (lf 8855419025868775440412)) (node (node (lf 12684992683) (lf 108856349065228) (lf 12684992683) (lf 12684992683)) (node (lf 16174948497) (lf 1125993373518610468) (lf 16174948497) (lf 16174948497)) (lf 140204578791611) (lf 9372080996614564446262)) (node (node (lf 134153036562613) (lf 1071934784022020110) (lf 134153036562613) (lf 134153036562613)) (node (lf 67626341195803) (lf 8781596028473365381162) (lf 67626341195803) (lf 67626341195803)) (lf 3473751) (lf 747686058359308302))) (node (node (node (lf 29688827412503) (lf 1071950180607967274) (lf 29688827412503) (lf 29688827412503)) (node (lf 12819292335) (lf 1098989367538040852) (lf 12819292335) (lf 12819292335)) (lf 16174882985) (lf 8043735258429244735504)) (node (node (lf 8191210140627843104918) (lf 891803990382395400) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14027432139) (lf 1125984577425539098) (lf 14027432139) (lf 14027432139)) (lf 68727597867061) (lf 8043618172535514284062)) (node (node (lf 105015105904783) (lf 1125993373518610444) (lf 105015105904783) (lf 105015105904783)) (node (lf 12544308438262711230484) (lf 1071972167417741348) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 69827243663423) (lf 9298122896727891165262)) (node (node (lf 3825655833) (lf 9002776797980024717326) (lf 3825655833) (lf 3825655833)) (node (lf 8191345281055680184474) (lf 9002956961756329164850) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3449251) (lf 111061479538708))) (node (node (node (lf 84628054252200188107210772) (lf 1098987168514752545) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 2105533) (lf 747680004066017302) (lf 2105533) (lf 2105533)) (lf 16175161549) (lf 9371765728147973521432)) (node (node (lf 1368103) (lf 1098987168514752520) (lf 1368103) (lf 1368103)) (node (lf 61028197523471) (lf 7305712378589747757082) (lf 61028197523471) (lf 61028197523471)) (lf 16711868599) (lf 8855220876281263800364)) (node (node (lf 11879702697) (lf 1126015363751493644) (lf 11879702697) (lf 11879702697)) (node (lf 14564384919) (lf 9002812839971183280166) (lf 14564384919) (lf 14564384919)) (lf 3416479) (lf 78073982730248)) (node (node (lf 34638576115755) (lf 8781596013080202592270) (lf 34638576115755) (lf 34638576115755)) (node (lf 14832853149) (lf 9224317903835385970762) (lf 14832853149) (lf 14832853149)) (lf 6862873421732043227152) (lf 765700457674129434))))))
set_option maxRecDepth 524288 in
private def p20902 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x47c231473b807600a2399c56d1106115c4104731878a0d1a2dfc57b0aee112421d84d1182e142a2d8c5b10bb216fa392c3d705a11c6e392871b10f91c9617e82ff10e91c3e17b870e8e370bdc447467f8e3619fc405471b878a0f04403403d8afa15e401e876d0a521d3a387c5790aee1d7c3b085270eb51bfe44b83730fe51bf61e082c88def0f1c16446b78afa15dc35b871a8deb04e409346e786e60a8a36ac0d300e91b2606980a48d8f0dcc1a446b78ec212743ae46a381a600da34bc36d05450006296852b00011a1634187670a521d92341c5790aee1d1c3a585270e91199637f849b0df919060e081068c7f149c296874289431c14294870e893f128424f803c8c7b18fc32a80230c51188e311862d00461902311c01f00421b52275c4eb08a9179e121859e83a307440d0825b00d90cee19d83fb08a112ee2ba84ba8b5713bc20185588b3f03c405d459989a20d4a2cac4cd18a1164e1d08425066a11422c8c469096d162e0738327004610cc2c980d0816b03b400783f501691386074822f001a02d20ccc1ab035e2922000c1990af215dc2bd877505161134224844305120a1413f80bb008a06fc04386c90cce1ccc34280470fc61e0427080010ed20a4c3ab458982b604d22c3c5cf0b1101060bd83310081066660c829303310e161c2806e8aff173c2c8456d898a115226fc4cb08a908b611686c50d6e024434b44318afa15ec615422d845a1b9c04687548727161c2cc426b987a12f2127c32103c108b6047808b0de9078615c82a6817311b46134085840e049a041c0830c46004c31e4083801e0044351403d8afa15dc221828b04fe00f405d86c6807b15dc2bd857d0ee209fc14285790ee6020c01e84df037e1cc201ec5770af615f43b8828904ee09fc142803d00aa316434181e5073a15e43b9856d0e6d020e2bb857b0afa1dc4144827704fe0a1401e805518b21a0c0f2839d0af21dcc11983f70ada1364392406988da1152021c46d007f0b8c167403d8af215dc2be877304660fdc2bd87710ada0a1413f803d0afe179c11685510b561cc201ec5770afa15ec3b885db007a1cc401f8683073a07942b6828504fe010a033c4c509e1010e0df84d90a2900fe224828b050a021a01ec59f0b2a162c2bc85770afa1dcc11980e90af61dc42b6844d05160a240f0873f0d061cec21883930ed6020c03380690dee02e4127826d01a2006c0218665007e15f42bb8449050a09ac01e80d10dee019c042403f8aee15f42bd87710e760e4c3b584310b161cfc34181e10b3e16542bc8773046603a42b6879900ce01a437b80b9049e09b4068803f0ef51cee2bb857d0af61dc40f085790ee6137c39d473f83c203a41ce804700fd1cf62bd857718d112be23484ae8b7311a425845858b0a16e2041c28b050a1124041458f81d20234208858f016516362e7858c845b137c11645dd8afa15ec2bc84f108a612422c9c5c50be2164a2d0c3c106911466219851918c217222c0c26d0b4216042ee85188e7715b462d473988ea304a355c44d05160a2402245838b06175a2d5c4d9037d0e662ec85aa833315ec2bc828504fe13e427884cb036902e60cc85770af61cf42be8579091e0e6405c467f878e222a26ec17b066212f2116c22d0aa102e605c857708860a2c13f84dd0d5615dc2bd873d0af21cfc2b6844905160a1439b81e5010e19fa26ec5770af61cf42bc873f0892110c26c84dd18611cde11983f70e4b14642a885db073717a42f3439987320e6c39d828f0e711c0e26b8454817315f42bc8199092215dc2bd873d0e7e0a1413f82770f66115426b84d318a61c9426f80b90e061cda3d9c4c908a9066623781988e6f085c39b47039152218c1018870833315dc2bd873d0af21cfc2be828904fe0504248849708a6118414784f10e76137438140b98aee0a1413f80b90fc620cc0df81988d5702ec35540b990221ecc2bb844304fe0a2c05c86ab01521f8a0ccc725035221c410681988e07218c3d98577051209fc419814102721c0a638c4d504220682637c211013930fe069809e8d430714083469b87820d1a118c231044e088c35042318d3608c435a45ef886630fc2f785c48a2f09b428b85a08b3b167420b4c6d81e208e412b828c98d7131c22a459d8b3a09b2634c4c50a15319e101819698cb161c2e84c638212077228bc51718c316042ee458f8866163c2f485c68b6717a42d945cd8b0a17342194c5f886e0c722cec59d0bdf17c42f74c5d96c60f0c5ae4c5b8bb6145241bc46b092920d641a883705193166079808508920a3262bc4cd08a9315623c845498a708f40db4c5188d611523ebc7d50fae0a3241dc83910760a32042c0f301090376077825b01b9313e1b982a0989b11ec22a4c4b88ea1152624c4d5188f11dc22a4c4588f60b42621c47108a9310628d850c8ac7159428844178ade105c2b14c3f8ade158a61ec26d0bae17642d14c3b89a211522ddc5f10b7530e626881a0986f05240924c35829204a2619c2ad053d30c61b5873a984f15f42bc8c26985f02a404b4c2d82561242615c2b908c130a60a58124984f0b8c2474c2582a2041a611c0a900a530862358c1f89a6115260ec1ab0329306e0888102983315f42bd8460982f14240ea838c982b0bd41514c138afa15dc0ae84b09823052c0944c0f8296041a606c2f50591) (ReplayFast.packedGroup 6 0xb346228c3d854e0aac19dc41d067530c62148854985b11d409844098812167a613c4050b3d30660b2810e982f0ccc1904c13885615aa454c1f100d9229603c800a90e3056c23a88710b1108de09a82370261228e23a84b686770e8419d444d88f2057422648a185c20adc10f489788f6223e09a8871821604c412b81e910e1222e09a88710261221e130806b0852038a441c2fd05911f2623a87c890fb11ec099487985d621d601c803290e3060c11b821c8fab1ff405487d490db03bc078820d0139216607a80ef1063056c0174825842e0272410c4d7069d101e20385588f93057409a47ab884a087a03bc2a1001604141b68077038201ca3d3c1c502091c5e022818102611c561c384cf069d0eb6171886c83eb0eb40fa80868317062c02243a3875a0e8c287471387160aaa386c2c108cd0f561ea82ce896712fc2594709897e124a2c9c11d039a0432000c0010f910cee000833a88a300042c9428d800231b210fc00108a10876000828c837b0874137821e837706f413c81ba8e0304f409846f3800204c4085810f027a07a414646d1875e0bac168427f84fe1bca35ac08d0d691b2e38a87170a4e1c4a332c30f05a115f635d86eb01161d022bdc3d9013d15e634386d1011e1b2a2bbc207025110c611385a6851307140c9427f8ea6022c361427787ae0b3a05cc1c10a0900062be8579051209fc21880010172050424840b98af615dc229857d08c602e41448431000209dc23481690212142a2eec46908a916fe0a881028b7311bc22a449f8736169205cc43101711136109813488771c4c294871e851f083409a40b98b7202e4418857b0afa1184000828904fe05042be8579092e0a3c2ee8457114502e62be857b08c20ab405c844d0b7210ec18d8001051209fc3328141093e16fc17a829e8b7f16fc41081390f4d1996000828904fe050405c88250002216422685b908760c6c24f81390f55127e2be8577093d17ce2c185f2893f127c3328700893f127c2be85770e12127438645b98afa15dc2dc486d88da0b32434c3f907c5218e016885584ca0382426c1f1010d211626983d906a120ce15684649023067c0fb8c10901700dc403c0310ff3060402247f382861bfa3f1c2f505891f3e03683a3010d1d861ec87608f9308f40be828c8f5f1ebc3d6828c8f33202c404828c8f03318428a477b866e0a9a3bac355068d1dce1b68c148ee30d941a8476b812200aa3b4c3af06da1d823b3c3990b8d1d961b2834e8ec3134c1a9475f823a042a3aec11d039604323adc2ad052d1d5e2388c6a8e97046c0854749856a0a9a3a3c2b9052d1d160a781248b2f165c136473f8292041a08cc1190b4d1cf615c82a88bab0e6c2ea473983ee07040d04737875e0b1a399c11102191cb603c80628e1f034c017440b8a6e1152123c40b048e167a37fc1c1021d1b76164836d05d60aaa35bc3c3054e1aae17582c88d070594085467f86b60d122fac143024917c60a1810e803300ec00c45e98222050c085458b84a2162a2efc5cd0be9176626a8211033d174e1e182c88ba30f0c1a445cf85ee0a8a2e5c5710e6d163e1f7858e8b9307a463145138ae6144a059c0e9016515862b785608a2b15cc28a454f8ae2153a25ec575097901fe075807e8aa315c42a8454d8ae215322cbc5cf0b2d11662ec84588b5f17642d7459b8bb2166a2dec5df0b7916d62ef85b48b5b17a42d645c18be2170222cc5d308b110ce2e884328b8f172c21945c58b9210ca2d2c5c70865168e2e2843284db169413640e78b4609b2065c0e70195033607380cc819f039c06740d181ce03422d5c5790b550106076804089bb15d426e404581ea0112071c0ef01c5037e07780de810f03cc04340e181de03822b5c5770ad515662bc85588b7f000442a45a784da10cc63285a68b5309b42d485a68893034c018432586320aaa18fc151029e2db20b8c32508720c7a0b5c16b04e605c2000c46f0002110e267845480030004145c47918ad0a1623d868280030004142847b0e650a16000888710f221d41e0857b0aee1ccc229871b0a1102ee1028534800315f42bd85770892110c21d828508a611ec23183dd022216fc284850b071a01ac0e081db01760004082884c800316fc39c80010db902ee145844304fe09dc10c80bb013d0a1639c844d08761cfc35583230d061cfc35587390af615dc35b81db0a1e0db414288a50cfe0a8a142c57d0e7e1adc0ed810f0e7a110c21d83dd089a1ce435583230b7e15e41428c2d00010a1613f8285036e21b444b888f0f9e228c41883c105ee06ac39646b7888610ec1ee844d0e721cfc35583230b7e15f42bd857708920a1413b838d0a1e118423182ad18c61bfc45288a10ff219fc1b986b68dff112421d838d089a0c8c37f867f053d1bfe44787cf0dfe1c3a355c739089a10ec3558c2706351aae0ad86ab00651cfe144857d0af60a1439f47438382065a36ec845112e223c1e086dd0e370db41a446dd8afa15ec2bb850f03821a1623181110209175e19884330b9617642eb84dc8d070b8c166467f8e360bd43e4464d8dba1d1400f864c8a0b056c087403d80da14140374001888610ec29283dd089a1ce418d80010e360bd443487c90d92110c21d852507ba15dc33f8807007a081424d875480031a0c00085790aee1a1239cc57d0af60a2414287390e7f)) (q (ReplayFast.packedGroup 6 0x16542ac8283050e09d441a807f087a03bc0788275078e1ad4116856b08d212fc24782e3104502d62ca88a704fa11142ac807f087a03d407780f104ea02d4236846f08d22244430856b078e081c11686af0c9e1d4c11983f70aa217ac2c184dd0e9e1204250800d0f6102d62ca88a704fa11142ac807f187621bc10280b5093212fc24781b9078e0b8c44841b981ea03c4357864f0ea61d3c11983f70aa205ec19885d5097502d6453807f187621bc102827d088a156421e80f501de03c413a80f30ad608b435a86af0d02193c3a9845504660fdc2a884cf0bd617b42c1857f09ba1d3c0dc84e1016a1c14245857c8373112c141827d088a012402381b906d61c9a22ec0ef01e21b02205c46b081502be235845c80ff03bc07880a100fe32ac057445d897e11540568537091d10ee264877084a70bdc164407f81de03c4050807f0ffe11bc3fd856d08ae203a01fc46f007d034607a80ef0dda197400e871c80ff034403f819b88d215b2068c0ef01e20284057c80f08ae1fea056c469097e12c203fc47d01de03c40508813087a09f422282750ad601fc0568559015e066c365852d01a1066e40680f501de053c01787ba81a31b2c2958722815f03bc07880a1101e20343bc80e501e6034440082030d961a043a9875504a605cc24e814b0a961d3c3fe810b015e11743a840d181de03c4050880d09a20344390814b0342074c3fe40d181de03c4050880d01a2053c21d40d181de03c4050880d0aba157c3bc80e501e6066c36586df0d021d4c0b9814b0a9603443fe81d30e69066e07780f101422034294871f024612740a584a10eda1ff4240819a890b0c54651447d88fa0484143827509a2120c28b8168890713442ee447d81de03c405088131002080c23e80ad01de03c40508801101e06540d687d288fb03bc07880a11026048421e828301ea09f4143827501e615ac25484ad08fa1eec0b3819b1002080c22a84cf0a02140c3cc82ab00e2193440183730fc9066e141827d09a2074c0cd856d037d11f623e80ef01e202840a1843d04ea15ac0b287fd1002120c2548454890703bc07985010a0601c435087e488fb10f413a856b095230ea056c4c50a4e01fc07780f1014211f42c3845508fe1204056870488fb149c03f80ef01e2028440985dd024207ec07780f10142080c40084830a520a1c13a880d0936146c28581d30ffa05a40a5871f08fa1152241c4d901e209f414386c508aa120c3b783f70aa217b42bf80b3001a0504388448381de03c405080f5090612143ac80830f35126e22a80ef01e2028440680ef01e202842368805058e0b2424d86bf001e1e6a2c3c0ef01e202843aa874f08aa11b42348805101a126c164452781de03c40508813098a1dc4141827d050e09d42c6451783a60682056c0f10f36004400686ac80ff03bc07880a1102603d413e84450b0e145c2ac80ad09da132c03f8800815b03bc07880a1102602b403f819f100101fe07a80ef01e2028407982030bfe185403f8642815b09f407780f10142204c07a85870a2e03cc2d585271002080c2ff8615015a192a293c27d01de03c4050881301ea161c28b8283050e09d4293858d8f320f0403488048b0f03bc07880a1102603d413e80f30c3e181c32786630a5219842c385ab015a197a2c3c0f301ea181c078861f01de028403f86468a4f067c2d583508a2f145c29585270ca5145e328852d0ccd031628d84608187146c23140c185fa0b12057c1e5073a145a056c0490fa501fe02387d280830304198817b0b4e09b405680af0b0e163402080bf00fd03060bd80c50186030413685870b1a1bc22dec4d90a290dd62e285bd06e91b8e07780f10122023c29586948d6703bc07886e3011a1aca31fc0ef01e218fa33ac0ef01e203cc336808d0ce91bc602080a900fd1b06360808b0de119e623a856c8b2f03bc07880f30cf2022c33840d180ae077c2cb80d08dcb03bc078852d0a5209fa35ac0ef01e2149c31fc6b50dc915f607780f10c7e15f235bc2b90d6d0e961d2821e997703a40768014997307bc1d48086996f056c08540df829e128a035c06b0852037a65ac47b059932ce0c2804486d30d9c1b4821e996311d40b08134995f076c60c423d847a06d20bec24502fa0502656c2cf06660b42655c46b098e154c2a34ca980a6329e047819482bf1c941eb845306a505560af8155043932960cf81e70341328e23982d099430eb420f82ce993f07240d8819a993b0ae42324c9b83821ccc07e4c9981de03cc1c5806e992f07dc0ca4c9581ea03bc0184c9381de03cc0ed806c99230dcc33f4c8f855a04442334c8d88f615b2645c0f501de32261878030990f06a40ca438581de03cc1c244f38a3613ca642c4cb0339320e1758030990301241a24c7f83d6043263ec1ed03ce043263dc453047a090424a4c7981a61b241ffc09d07fe167a070c32d07e2171206ec4d718f6068406e825b01c20e0463c4c7b89ae098444380e118f3108c1a94c7788a6043c086819d034209640bf81ed036608721d2c3a5073e0aa263ac43508820c82639c30f059912d61558507096931b623983150599075e0eb810e98d30dcc1a24c65883e0c8a62dcc5b18c7318c17e82ff1795318e5eb82f7179d318619c804498b727a44f182f513c9316623d826704ba04d212bc47b04be095c09a4c5388f6) (q (ReplayFast.packedGroup 6 0x12d232fc46b18d5194e1698137092519460a1824a8c9f0f7c020464d88da15b2325c1c5032d191e1e782ce8c871b741a4463f838a303a2ddc5bb06ed189e1018c348c3f052c2a043e584ea111413e821907c918561e088828bff06b41ea45f5884e15aa2f5cbbd098e2eea2f3c2bd0a4211822f2c0bf0131158e2b185088bc7053c2bb45e1843201022edc15d08ea0cfa2eac4c50ba9175e1c985f68bab146c27a45cd832e172e0a181f70445172628d85088b8b135462a44b58632059425a8c18891b11cc24645ad8a9216b22dec201040a2cfa2dac477183d16b60d184f6825f04dc09745ab835a2d4a192c38b0649166e0fb81968b2f06b40c9458d840204a218bc389062e0aaa2c3c1370be9160e05380528b030f6c167433b99160cea2bec30f1916314a2bcc2051769158e286826318250b2e1658c3c8abb0dec154433b98e60c3c153833b0555153e1ad83468a970dcc2e84541840604a229dc1f7196114de17586968487090c099452d835606a4522452b82ba02c2258c1ad096114a60a781288a4f050c058451984ba08620f3c1e70a19145e10081268a2b0ebc1a44501835a0142277c3c3068d138e21a8441063513860e9850489bb057408744db84360682168c2d1059a10741fd83e08977075463844b384ce142a11dc53b04761562258c201032912b61688cad0f55072e0e588a90219016e02e805b0ce5128613280e2893f099c2b5449d8726179224dc1d30339123618682d1187a0b32245c1f703c9122615e837d055110061fc8401059d121e0d5828889030a8c368834888c70f0c163445d87160aa2208c55b0a69103e0fb83f7828604d21f7c143096d0fb61b983e7878a0d221f2c3e100810f56102819486770cec16843bf886e0f821dbc46f0de505ee076817a87570ad4450433f911e043a198c4c90ec90cb61718ca085b311c462b427f99661c5a135c897021d09862658c9e849711a4259424990e23062119c47707a908c62668562845b0574451422b84be1722112c47b059d022e12e808a80d70984035418b867e062a111c47b026908861d5884c83fb135c0d041e589ae067a0dcc4050bcd04ee1d7836d06a5039e25f846281c308d40df40b587ce10d41f240b183b6043a055c4d103aa0672047c3fd0ab1022e2a0807f884215aa020c07f01ea03bc07280f101e602d426c8cab0372023c22e857303fa022c36f86810c9e12041ce822d08360104117822b016202ac11987050e521d4c277848d0e9a1d0407085b506bd010604780ef01161b7c078807f016a32ac240822d04aa06e422e80f30d0207941ce80f50c9e15cc26c80e500821c140bb85808083023c04580e500fe03bc36f80f50c9e07f40798681037211742b981e501e202d46558481045a09541ce80410e9e106c26c8489091609fc3a083f70aa20cb424f408b83fa06e4047845d016a136403f8597073a079404585cb04fd022e03f808f01ca06e422e81fd044a165c0f280f501de022c31680f1016a32ac240822d0496088424d8573090e12243758579001e05dc3da80e7040e166c09d42218ae605ee0bd833104d507f60dc808f08ba15cc05a8cab09b201fc07a80ef01ca03c407986af0c3e19c4347839d03ca1204116841b03fa088c11382210d3e1b0c354848d09de1aec35e878101c107f60fe80ef01e2023c347807f016a32ac240822d08361abc12481b908ba03cc33881e5073a03d430f857309b2039416c817702f608c434f849b04fe122c2a786bb07360cb41f985a485b315cc072858083fb03bc078807f016a32ac0478481045a1abc347824903721174079867103ca0e742b984d901ca07f43728581046303c407a861f0d5e01fc0bb817b0d3e122424d408f816a32ac03f843d01de03c413a8231011e14b423e822c811f01fc118808f01de03cc07880910cd206e434981e5073a15cc07a8609016a32ac26c843d01ca09d416c868b065a0fac28a85e10bc6160c2e684dd081e1a4411684bf0ad50b6607780f301e219a434981e5073a136428a80f101ea03bc30485db0bc20e6c2c183bf0d2a121c26e8690846306e405a84d900fe03d407886750d660e740f282d90c2a08c41db86ad0a2a176c2f0839b0b06137435884870c7e0efe1f6854c876f03bc0788689082203d430a867503ca0e742b980e5065a0fac28c423181de03c416c8689082203d430a807f0cea06e435981e5073a15cc05a84d901ca0edc11886ad065a1462118c07f076e03bc07882d90d12104407a86150cea06e4359839d0ae602d426c80e5077e176c2f1839b0b9a0cc43588487091618fc1188550877f01fc33a81b90d6607941ce85bd01690b6603f867503721acc0f2839d0ae603d407780e5011a0fbc313849d0c7e12841e383bf05b21b6c24385d70dc10b66196800f0b4a16b416c44a181de03d431380b51956136403f80f10a2a17842c184dd0dc2121c24486db0af200443da449d80fe19d40dc86b303ca0e7405a84d90b95126e07780f10d7e022c3774481887a09d423ec19b0ad506e628d80b5850609f4222828704ea16542ac80b508ae06e413f84db09c6117441a847d037e1ca223ec07f01de03c43728205045a205c27e84fb0341117603f845d0ea109fe03f80ef01e209fa0dcc0b508ae09f422285950ab201fc141828704ea06e43718834837302d422b827d088a) (ReplayFast.packedGroup 6 0xa964128801011a186c3fa877105a610f407a80ef089e1eac35a883506ca0cc414b8031054a0c6c430c4c90bb9213e1a3829f0eb70d543ad45fd811a03bc0788127010a17f23b8c08d0ee21fb4412c46d1049213609c8124904b023430d856d0fe91dc642688250586023430d87f50eae1dc2426c0f501de320c162483382721f9a412c2c3100203bc07887d3102f1cdc04f4801811a186c36287f48fb7132c2dc47a3899216e23c4c08d075e0f1c45187e48df71f9405480148d4b0d6c4384631811a18c43e8465d90da1faa32bc0ef01e20272322c3d7114518c661187e48bfb1f940fb809c809303d407880f30bfa0124308461b811a115c3f34605835a06522b2c2eb1865011e07a80f101e6191430d80470c090236318808c870b13442dc4215838201b2046c215011a11ec07780f3007a1152046c8610f46218404687c31932195a046c08d075e218443382150aca20041c287988acb02341d7886110ce10f42228089070a0f7a1f7c56507dd023643088a31002219c21e844f1932219432b87c3063a0bdc046803b0f11023607a80ef01e21864315808d0cb9195e10a8623887a03d4077844f192a00bc0b0831a88ef188c41942158c6211dc02080ef01e209f413a809f042911de31884768c7311cc61d461d8c3a18e400986568c7b03d407780f10c1e18f43ed86fb001a1a923edc01d00421ba23c0c3af058e0b24175860e8c9f07040fb81fc88ef11dc3f884770c9e21844278817109a1e8c34cc1f70de9193e1eb83db10490e161c2878088ef21843d18897087a11141f0884f08ee04e440b447790c2205c43087a30c9e11dc13e828702822184400828301e209f43ed81b501521a640d78c6b10dd2186430889781de03cc44b48a78352064a451c0ef113703c404f4897870e01ba14ac29506a11ef63db81a90f79222e1b2871490c3225c445886111350f962ca83e4912f03bc079806f00da0db40e08349075e166c0204891822a040a445c891098a06344458825189a1e62445c8911926222c33182d9112d228608a8104912f210407980ef00da070407a828704ea22540b48c25005e1f2a445c0ef01e601bc1b6888a9123063442c488f875e027a445c0ef01e2145404f485990b20f9243dc1c1032521c61d78346904b0f9407780f104fa09d4412486188ae20a242ccc6b0cc611dc32743e5887a0f9222ec2b908b9213621e80ef01e21114020809d07bd12ae21e80f501de113c18e84ab005d1fee28586a7894e1182318c0ef01e61fea307c0f501de1a9c426860f0026189401186308c1f03d407780f10c1e008c304484d81de03c4008801f001e1a1a353c637001e1a9a31bc0f501e218dc0098618906f219c3ef81ad112120d621e80ef01e211143e983dd013d1e2e3c580790fbd1dc63b887ec9067052442f479b906621cc3cd887a90670bdc17f888c90230164151480f8f9a1f0440887be8ff7075403646a781de03c4353801d0d191f4e21e827d088a09d43e9464f887a09f422282750c9d1fc607780f104fa09d42bd88248fa7086c1f180408f6b10f407780f104fa111413a8217008202741f147b1887a11141ef821107b9188e141827d050e09d431147ab84fa0a1c0a04623829e054441d40d181ea03bc31180d08f370bd417e87c48f3310f407780f1088a027c04e821307b9193e10a864e8f03094c432477b9082216c60888948ef310f407a80ef089e00bc018816506351dc63f880c10f711dbe12e821a82ff04340bf810e89eb061c0224403840e080c569439f873e100c10f430185360c02120c4bf08c9019e27a824100cd13d626284f48edb10141b54765847e167a3afc23f184d1d660a581028eab154c2358cab0a8a10841fc83de8ea7080428b875181f606523a7c1db02191d36265819e8e83135c39681c1033a068c3754735994e0d1a393c72715be2b641e08ad68e4f31741e383c516ad1c8e5b38adb078e2d621d2c3a506451c8626b8350895b1004256471f88f604c238ec3fb07c501c638a838703aa02ac65c80708e0b1c1405a471789a2074c2884243848602721dfc3f9077e0daa388c2eb075907be0e381ef00d91c161f083fb19691bce26b819c8de310bc2b546ef89a2312a375c07900a1156625f8493091e09142018558895b0e7c25646e587f20e7c20e821e8a5f0f0429746e3884a0c8215dc2bb0ef61182370c3c50bc9173626884c517c5162e2e681068aeb10642c5417b8aea05ea24dc4cf09350cb6236832c8493216412446df82c2092a36ec02b075e1b6e0fb80bd01491b461d780a48d97052c502448186e612020adc47718ad04660ad88590ebe0462362c4c50b71172e0e2864b0b96041a048c1c506e60d24048864a8d8711b419d433f82b62164237833e8d8311dc63546bf82861af6175824a8b1311bc2c44119996e056c0b1888a822f045c08c46bb8cc219ca35ac553106d1ace25f84608d63115c5d44673853e19cc081458188ee1602048c09100c91abe237846d166d058e0ec8163021d1ab6237846d175914c62b785710a611aa617a86e68d3f11cc2b645498a9213ce26284f28d2b131428d84f08b5b06542d685328d27134462646918aa6123a347c46f027e0824099468989961772340c2eb0e2519d609b81268ce704444194669840a192a333c2010c95198e2638c548cc312e425144b5897e)))) (q (q (ReplayFast.packedGroup 6 0x3e07886550c6e0044007869c806300d402d83af001a0a6421e80f501de113c018831b0956077438187f083bb10f402d844f075e003414c80f501de00c418d820f0ef20234225828304ea20d43d8838d03ba08c2107c6570069016e01a80ef01e2027401a858118da09d421e856b04fa085c01a808d087a191422580f501de32241c6828704ea00bc38b8168801b0034068803501de03c402d886510da21443d2809d03ee049c09c881c80b700340688047031a0a0c077827d01e61f741078193036a016a107c00d01a206a440e40d186da1cf2011c2c90f51003601a8089001a008c1a4865c8047008c01a800d0c8a011c1ed820f01a20a921edc0350c8a0a0c13e828704ea0d243d742a5806a191464583e5007603d407980350c0e0f6c1a480350c8a0a940fb80f101e603d42fc885b0cea17ec00982e30c01008e01a800d0c8a011c436820f049e008c23b80d180f2034223bc063008d093e1a4886a8047070401a800d0c8a008c64583e5041e011c1a481c50f5a210401d810d0222093c1c1c0790009093e00680350c8a0342011c00d006a1914011400d801a0a2c127400d849e00d407a80ef01e200342bd803105d60d24164888880470d2443b400d849e003406880350ec20e0c3ee400d849e00d407780f1001a0d242bd8876801b00d400683490f960e0c3b0400d801a215c44182d910bd00363d5800d03ee11da006c03501ea03bc26d83d9001a008c1648129004218b2006c0470f16003226dc047041e01e4030802306922222011c023059111de02387ab006a0a1c13a804107b2083c03c872d03820d2444487ad0f0200ec0b387330009093e21e844f08e211dc1278873110a0c743e282c9058e1e6c26d87ab10a21e94307814308d2150422a84d710c9136e4428035008e21b432b886503ee14d4325855b045a20f2127c471049e00d432b81f710da136c4338195106e0e0c19844db85920bac3c1424f88e200d421e844f0fe2135c22a8469049d003607a80f101e619c4303867d001a1ea223bc04701ea03bc23b878b0d5600c223bc0350cae07dc023847710e61de441e868700c60714428886d10c911de3708471806a10f422283dd11450f961a487ca87bf03bc44d8034841f0d243c740d186921f8205fc2f7058900d610786e107ca0344107828304fa0f7c01a81bf09a20cc41b283510a8614e436981fc806b10f41f280d1041e16d422783df08e20c6c23c84d101ea03bc14382750de6126c0e08169017e00d44078477020d0f7e61d83e4817f03d4077828704ea05a401a80bf0f7d083e06883e51892136c1f280d1087a11141ef82d90082083c3ff81f70252050c2fe86310ff9136e06883e5087a111426d863907be010416c81f7041e216c30d877a8c73034462483e489b70f9426880d1188e03441f2843d088a0f7c16c8041041e07dc26d8857111a304441f861b83a6043c2f2c1430251136e1e186ab0082083c64a8047008207dc1e185e5050e09d40b687c10f9a304431887be81a30f942688047087a09f4227827509b60a940fb821b0dde30ec626812d0e0e0c8406886b90f961f1c2a586b70f8903464098809100a03443dd44ed85ea1bda26dc27d04ea136c020821b070a0f9226dc3e509a210f413e844504ea0f8c27681d3189a136a276c3e5087a11141f1869304ea10f41f2844507c618e413e8287043605a40fe81c10c361c1c276461b84ea09f410d8047050603c414380f30f3a1f5c3c287d50c3601e433644ed820e13b439f814b0f991dc6171846d091d17861e082c687cb10f413e844504ea0f942678771189a0a2c2f0477187ca133c22a846d0ee11e0e1c182aa8ee31f4c61083e48bc30f8c2f0470781ea03bc01746d389fe13c205fc047050603bc13e828704ea20fc3fe883b10860bf405f814f0da51b861c1873c809b01e402646cd85a60b12345c139003119ee314866b001e19be00985fa8cd703d407880f30c5219ac00885f88c83004c04b46259822052c0fb86410341182630486248c5303c4079866f01ea03cc33d800d0c01182607a80ef01e21824345800d0c51182607a80ef01e2004c00886088d73011c36688890d72227a366c0470bca1b841e188928d730f1c2f2468781ea03bc094814305920bac01a462581ea03bc07886cd0d0e003c3124023804604a232ac0f501e21954383800d0d711bee07880f30cd6003c33d465d90ee1914401463183a6043a04ac0bf0129186e41c87fd040e21222fec7ff02962032276c7c1184a217a152c041087a03bc0788445013a0f82095c7e1035220a2068c43d088a0d041e083dd01a101261008528808f023414182a50f7217f427687e70fa21e5c3c1803b008e04ac43687eb047a06a4024412b811a0a943dc87970f0600ec3e884ed026e1bea023c08d054a1ee409587970f0600ec3e884ed0bfa0a0c02381a3047a21b4318412b89da17f404682a50f72186c3fa88250fda10f422283650fde1e643f283df0786010409580d105d61bf43fb85c510b113b62fe808d0c361fd43b882d308de125427584ed011a186c3fa88250fda1dc416987970d6a17f423787e70fee1e2415287b90fa204cc3c181f7007630bc02380490fca06a432e44ed811a1dc4169861b0fea17f4237849509da16e22fec08d0fd21e5c419808d0c361fd43b882d30f561ad43fb85fd0fd1) (q (ReplayFast.packedGroup 6 0x1512197c57106560fcc2d2839b0a9908362a9869482f305e419784bc81170754011838701160832217c49b03a610ba106c4d70a210006106828f000204ca255c3c3110507660ec81cd008112360d881b3008111f623d844287f3133c1a9430d8afa11b401a8043065a0eb4018830d07f203ba141c3af110504c60b08131050600ca23cc4cf0bb911de5468a83035a282a0d7c1a9035e2aca238ca2b14ca06ac52644158ade10542f7425584aa1582228c439088e0e32227c2dd008d10260ed8408889707d403944458a36031423381898312047a21ec55709e231ec27c442f847207f201ac303006910a619680b3060e0eb220bc50d0a1609742fa423982fe043c63e8258805b10b401684a081d70d942648295052d013e027878681d330fc36482390b3d013e07580e9082e0d5402787d8882f1e7c07580ed082e0ab40034417852e0b4c07480ed002d102603981f50a190fd62628c4087df0ebc12943e58406049a1efc7cf0da90f6e35185370da90ede2238c5e8757108c1d583e1016a00b41fd82cc8757108c42a43a98076009a1d2c46f0e01078e07581e2873f107c1998046869f133c1a8834f07960de4023415f885210b40af439d814a027c11c8408861b0c3403d40218042040a1cac2e318d90da60ed80b110aa01d2071c09f01c6028a1b1c21319610ca660381ab16bd067e20f83cf060e011a010c0210011037604d80dd00e100060cf8ca500010c9e0f4804084fb0ca413e427b84de09ec0b642e18572078439e8489084a0c0c059804705c20a5a18dc1a9035a2b7210bc933042e24e2180c363099e0d420bec48f02fa124a165c45717a10a961d0804683e707cc020428784ba11f212dc521008d03361c980cc81c7096c0714283867a32ca13ec4130601096611a8259008109d60ca834709ca14ca136c4bf095d09ae19c84f484d30364069802d026a08dc10c424f85fe054401442438a6a04a42ad81430b2108be0ff841b0402080c06685d70ac108a650e81a9160d087e52781ab14d9087610b896b040224e210bc207040624d2107cb1316320f0459041e3872a169204ac41f055501be0548094801f01bc03a83a9001d05de069806e813701c41c38023013616620bac423085216620b3c42f04d2055623c84750ad5053610681a082830824121412d825a234446d81ad116d04b609688f9035e22e2096c1ab035222fa095c1c118cd042658d8203160503d617b86fc801b00341cf40f3801a12b2078c00d0dc903be00683a481cb00342ed40c9801a0b2a063c00d091902ce0068368811b00340aa4083801a31da03ec00d075501ee0068c5280b700341354059801a0eda000c00d0001015e0068450808f003410f4041801a087201ac2dd059900c617187468047075461c401f81ae202a00ec2f7053d004e06986d5002301bc007c1eb010d0036008800d001e00d41a08798801f083c0fb85950025003601a800d03ee195a006c00d05a60a94008800f006a03bc07880130af611ac444885b0fc60b14094889505d60fba009c00d00220a9416983df075e0b1c3da80350cae0f7c3d884d70532215c09485dd10ae10f4227831b192a22340a787c6801f00d4436846f041e07dc0078867032a15b441b401185c60032007c03501de03c440b400d806a003c008800d075e228a008c0f501de004c418828b006a21b40088047087a11141ef83af07ba007400f85cb1081007e36380468027004400f8012800b0444002401f806a00441618798802700d40238013042616040208889075e1b1c0064013806a21b402380ef01e2004c00683af014208940fb8867032a192c0cb8837107e07042b6812d021d004e01a80ef01e2223c14c803510da10f42278471196a0bac1918013003b011c4358373049d004e151804706e604ac0238195051207dc3e48840802300d443680ef01e21914451809d075e07dc0098011003a007c3ef81950352208a00fc03511460ebc129800c803b00341298866802700d445183af001a191414c8622802300d407780f1013a07dc43687c30f7a0652007c03100b60f6c018800f003e00443d287a10eee00d4023843d01ea03bc078844f01e6191418e87a90f2a0bdc01183af01420b140fb8129024e00743018619002601f4117832b0b1d007e1ed800f0f4a1e843bb8031006a0224023843d01ea03bc07280f1089e03cc00f86450f560c743d4879505ee1ba436780230c561a340bb822f07d602cc01586770afe053403d826c803f003c008c7ad07b61e9402383730a2a0f7a007c3db006200d4046844b087a09f4143800f0c8a0f7c1c683af02820042009c04700b20a72008c00d008e18241f2801f10220042007c047087a03d407280f1089e0a1c13a87ab063a1824007863d0192031c3cd801f02ce126410b805707ca004c31a860d0c660c9c1fa84ff0a0e18ec0418573073a177c20b401387ca1824023821700ae03d407280f10026185c324822f021213fc283862f0cb2196c0f181750ae61672009c28301ea0394078827d0026184c08484ff0a0e074c3058621010606d40f181750ae6105c30885f7045216a21f2c0470c12085c02c80f501e218721edc299054b00341d783de842f03d407986290cde19aa0eec4d31885016e3c9877d008e03d407987ab0f6e01e433d4031806a03bc0788031013d004631480110df5) (ReplayFast.packedGroup 6 0x100c30c8a1b0c0e2c12201c619163d0dc628d84c515f20bd4151836d0a1a070429c41678c362bca065c3e3084206d42ca8341016a1c9c2018ad101960d043938add0a9e284a065c4d9098a146c2b686370cf22b5456d86a905ea0a8c1b6836f06e214dc286856302ce07043b18c250dda144c24e80ca88072b4c2ca8adf080614f456e84e7032914f626286370c5510861f184d1088a14f42dc8421090618c422b8237163910862688341036a1c9c210864315aa18642418ada8a7b06d41f1844509a218dc29e86330b72120c31486350c7208dc3168b1e8c7308dc586463595e61aa457c4633836a2b7c56a8a6f0c5b0dcc2d043e38b2a18b41f1863316362c0c27984c50c6918de15c81ec8c6b17742dc8b170c3e2bda319c62d0b2a18bc26785dd0b72115c5838b21163a187c57d462f899e0d940758695057e0cc41a883fd05490f8e316862f07c613cc26881fd038217742dc8631020e04140a58115119518c622b8afa87c730ec0da83e30c622c2a29cc539053d105e2688417034118c626885dd0b722c5c30c8af687c70d9421d8331083a0f8a317c2b90dc207b4279462d836a2b6437084cf0c572b542ee85b915b6186456844218b722b420fec6f3084207f2314ca7514f21864538456983a2086a11bcc2901ee1d6210cc46f1962058411b80ad0ad20862311c7750b59188601181d5082d187626785b88c372c44586861f15fd18660a582f50d7501c61c380708c2f115c32f8aec8c23115c57644e989d216e2075c36501d60cc414b841d0e3917d622b8b0e8b37115c59045038d522b52279c457163113561d78c0c86330c6436f448b8346122a222c4d518a110ae28180ac863b10ac18e425980da30c4039411b8e9e02c40558023023609620dacad7036a1842213c203183906d60da851b098a066c32f86c5162a2bd41c481c103a6319c58043898a16109c24f810e8577146c262873d04b60aec2c9838902361114059806684b7078439e842505723274233833704b602cc259c2e9052d11160ec80410966043a10ec4d103a60872205c1a30ba909ce0fb802284c3159c05641b5836a29dc5738ad7119204541308b01038a09ca0f6c4c50a3615b4222846704e207a40f684270a161fec279840b0ad509ce0828ae684c306d453b8ae715ae232408a8a1908ae2c4c130826f855a2292130c51b18761344222846704f207a40aa8260836b2b5c3088ad70a7a2c0450c8ae71192045445381c10352131428d850d084e142c0cd865f0b720a1c2fa8b1515ea09bc1388273040606d408f86f88a7b134401180ab03aa1086227845502aa146c2cd4155884e05520c4c467031211820bac4cf0e2a076c1fc8511084221a429e845480e31664410808b03aa01c411881748c27019c0da85d48107020c22a459b8a3e06fa29fc2a10a73323c082425d8b3604d20aac50b04ba14fc0aa876e87c71a5439083fd0a720f8a308c4571625183e17b8adb195e269a306c2eb0dcd182e1b683308c1309bc63c46078352180e101819484fb0e4413e42a5883a0a92300c437010d16c625f832286ef0ffc052427d88260a6c13e85b106ed17f61f080428bf726ac17b8af48bf30f041e38b028bef115c58340f3899e0d4407983f8853b0bdc14e44e789ce0d1a272c1e105d61bf2181c139186d05d60ba8868856b0ad418182a687170e2c03a434d89ca09da02bc05706990d3e267834f07a20d42188c305062117be19583748adf0cdc1d6449386ca0cc402bc057052d023e23687710086023c249448f860e15ba122c493091e023e122808e87030e040a8814f16dd0e064e5814b13b1036e1c080db001d17a621a843706d5160e1e58300856f0adc14b4011802201d20c3c583014501160c3833d0089177e1b082388af3177c5d0857915e5177e2f485df040e2f4a2f4caff04062c422efc20504022ed2272c45306a10cce220844706d60ad414b83330e910dee1c4837a806b06e4272403188da00c401a80f100850cd614b83350599176e0dc8247092d175e40386a28b930d9410645bb8dae08bc397444f834208d40ce423987a208e2172c2e5089d16ae22b8a7a857b0af402345a985721482127c03b049d16760c786d883e7060c0f9459198da121418a83fb0d4600dc06d83e088e313640d684708b1f0db436a4419986a1ce439f41e58e4207943af80a287df0fbc21d43a18bd2213210ec21d033909660f68258819f1064067438d88a61d7408e851f0a1a109c23383a1071915fe23487088af70524081457385fe0a7a2b7c313008d15862368c3a86230c44023455d856e15720f8c1f118fd15662ab8be1078e2f522abc3c3078a2f6a2a6c3c30a9d151e1ad86ea80a71cd4029426398b215aa11cc3cb008d01fe28d85370a1a098c03f421d8472068210bc21d042e2554102895e8a8b076c03a45438eaa0832098c4750261007e21c801e883711a42ac42558836095229bc4c50b91148618c82a6873f0fec1cf423b87fa08ea033c51b00cd109e28684270a1514562ab84f2832308040c843a582a60e92228c45101e1000e150806300060412283c3f10ece0aca257c1ad095d13e619b832089cb091c24a44db88ae2eca25ec45717210dee1bd8046833312b45e88199168112be0d48b64895b12b40d481ab14ad12b62d58a268937115c5bf43f38b76168a1cdc5470842))) (q (ReplayFast.packedGroup 6 0xa3c1908297185613a4199425b8dc2096c154845d15110aa6370825b16720aa40e2863f18ce2d7c16c8b6285531b8412d8b2b167210842ca8b6284b70aa412d86e1093a101422b85d9060225f2202c45d0809127637083e5929e04e422b8b970cbe0f945cc44058dc2238c32e88c10406192a154c6e108ae0c045e0425b8c361274154845703c20bac39e842505721b84336866b027210140d481270406096c2ca8c08880b1b845328405132919ae370866a8cdb19b434c83248cdb1b8422b866b884225f432f897e8ccf220c17e814f0dba14a230dc49d0dc222f40d488ab0272115c485825b84b6044407e449d8dc223ac154873d03c2290417584250352256c22b8bc1093a276c273cc970649127615c8405861202cc24e43258752186c16442a985861b8405a82a9080a2cac59c86e109ce199c2c689bd1512052c1928b5e8cbb165448642a9880a1b8459c82c3055202d2202c2c3016a1d4c16180b50dc2115c5e0865f080a2f0a154c2010551075e020815903ad141e069800e83630f1c1038c2e833b06c40ce412f828604ba135c26b005d06ae0d581a90a0d0aa62c681430e86043a03ec2a905560c2c03e444388da110a32dc1a907a919665a189bb166e2d7431bc2030a5118860df82710435141e0d68b2e835728840d58a3888e311bc00044358c2226da207c64b081e1a820aac45302a90e5e1958396879b10d41e6421f831a087a20ec4d10c410e360c68470811f0b8c04741cd839a0e32006c43500190c0615d863680af0c0402b433585ba0cd204dc3d70739025620e809480e3026c03844518696114227cc4c517b10e5e1cb8506851f13e40f0425f88ae2b220a6c457179100060a6800104be0a3a202c6f705d607821e6c3cd080a1c82006c3fd001a1c8210fc1a9043d101620280e284870bac12146418c82049a184c3090e91195e09c85168b57229c0e285aa8cab115c52f464988ae2aa2322cc3f080a03a231ec1c5114d18ee31289088bb3045409c823f0bb2049a2ebc0d30bad18e60e282890c6b03e408245d9831e041211fc1390326213408080fc842308442ec80d318f208fc637463388ae29a2317c45712e118ae2d48bdc8b0f092c2c3857e8c530ab400e461b817a1b4230bc2f7097e0524339461188ae27aa2f9c45713bd09562f982548c1f0bd42e945fb855a07b210cc2f5043117e62ee8bd68beb115c53245bf86560e441ba45ab88ae2afa2cdc2fb07e5158e22b8bba8a8f0f0c129454385fe054435d453d88ae27ea29cc45717b1140e0fb84c70a85014e0d4805289eb0bfc15144f385c61602098c315026231b2273c201186913564dc80c7137d125e2b68ac4885b0b8c02183ad075e0bac42743f58ada25a21c5c4bf02fa02ba1c4cc3701ee15ea1bdc45717e90dc622b8bde849304542df420f88ae301a0fec45717e1074e0b08c2c837b135421d417588ae2c7205ac595037a02d40da837100d605d4124867903a617d40da8457041e094c4d741d395be2b6456a80f5134d05d62ca8371016a06f40358175036a0cfc0e986c503f9074e56c81d314dd01ae15d873d03c20ccc1bd80e500d631d21b8c61d0379074e2818ada82eb02d42ca81bd03b605d4295850503a60c6c0fec1b508ae07f4107888316390c6e262838883fb1b144d741d3837a02d40ed85050a5605d42ca81b50e4e2b6c44189a680d732dc282830909ea01ac41841bd816a06d41c5831b0b2a0fd41b881bd03a607f421683c10d8e080c60e8c67161e116e0e084c503360e2628d8388885b07f45888373182a2c7c0cd859a83fb108453e41d388422c6c317859a837b0dc40da859506360e2c05a81fd068210b40de8b0915fe17e436341bd89a217740e984d10712146c1a08457036a083c0de442d94e6074c26885dd0712146c2d541fd8b2a0c6c0fe8b030c5e17da0fec595063602d40fe848309a2074c1c4851b09e50dc60da83f50b2a0c6c1c580b5043a10b437081e105760bac1b884e70356139453e88cf0a8e287a216c21d16121b842fc864316050fd60da859506360e2c5388afd07ea2bcc3168af70c5e18c21facafd09ca1b8457b4229835608a218dc38b016a06d45688a6f043a2b4c2ca8adf06362b64393862d0c862b5218dcadf040618bc509831b032907f60e984d103f90e2e05a81b5016205d40a183f50b2a0e2c2168421109a24e2216c5950716046c0588143024a04e449a438b87162b7c56c8ad50dfa0bd430743f5816a2b44216838b15e6076c151845706da0fd457d442d87162bcc0da85fb05ea32bc57c438b8162076c389838b085a218a1b8cb1b02120dc211ec45b047a125a289c2c5068a0b4c1aa8296892312fc24844e78dfa2c8224ec6cd052d055e0ab874a8843080c1b8441186da0ebc1fc437198ce1fcc094421985461da41644175870e05d20decb0f181a2c7205ac1b5016a06f410c8acf0c222bbc1b88ae503362bac201c2f50df90f8e10185ac86e318dc57683c10a9e285210cc0b5037a2b3c574862f0c2106f605a8617159d059e0f781be819707dc20840b587c610842ca80cb016a1b140b3859b036a0f0422b8b0f05920bdc17a89af04322c720b3c45d0b5617dc22b88cd022a1e9a05ac0cb07c610840da859502ce06d431881bd068202d42cd83c1037617dc101845704521ca20b3c5950c6e13142ee816706e2) (q (ReplayFast.packedGroup 6 0x7fe17a82ff1375070e06986c902820ffa0dbc73b128506ae27a82a305ea26ea0c0c143026e1c7a094c5930c25033e1eb80d3073a19141a64071899e0e1c2044061891a321202ac061019e135c02a88d9167601c4545842f165a04a420c89be8253018402a8b3b03562d640c083af059204a40a18a2d00f200e2094c1290c9e041a0c0c7210b320d541b68741145901c60308071019d05c619e839f0891033e02a8061167606ac5a3817100aa01845a380cf1516236459d8a2d00f206045b284af0a0206541aa8203108a2d9a0c0c365099210ec42283af07c62d9a067c055168e018459d81ab019e05c605a8201128a28b461784b10e4617245b240cf80aa05c45a3406180aa2d7c0308055167606ac5ac80cf15b606042a58a8a8303008c0fb894502370f0c3208462819f01540d58b59019e2a2c1b985a1088a2d9a067c05503562d6408d8b2d11b22cec4a280cf137e05a617b81490e75033e02a81ab16b208445b383c102d20b22030c055168e01545af8b3b03562d640308adb040225141e18c2f1459018602a81ab16b205c45af8a8b11b21b9c1b98089105a20bc17b82f305da28b463486c700f21cb41ab83e900c2070c2198393019d05c602a88d9167606ac14c8171165a05a40c089bf02921cec4a2418196b206dc164416980aa2cec0d58b5905d60bdc4df86a30892050c0c0812902d207dc3044171884216545b3405580aa06ac0ff8171167101c60d5807083ff0154271417f870e0fe2041c36102da0d2c009405580aa05ac0414055810601540d58b4309ae024c0418055035610bc5a14083810601540bf8b45043a1864595417f810601540d581ff02fe18643548a7e82ff05fc13d83d98c1e02d214ac883136509ee25d80e083ff020c02a81ab043a07fa133c5d3016907fe0bf86a9150505fe17a82990ba602d40bf8667136d020e0d58b570356235402a81ff150e2d0c0418b2904ce132c31240838106099e5ad8c911451020e51484cb06e61cb40e0808283ff06ac02a8b4302362ca40fcc4d10c49024e3128b2880ab024c0d5805502e305ac59b409380aa024c0b5c2f5022f0b2420882a2812701540d5858f0126045c17f89bb11aa2a1c4a08a2902d606d410084b1185e12545ad416b945201e401c8143025207dc1018b5d09a60f64422846b01460a5401a403985d600dc01980bd0072018414d80068127024c08bca2905460db4210833116ba2d6c3b084b10369024e14c82eb05fe26ec4a08a290126050c2c68129016a080c0b683d916b9024e3518037036a02f410080a9012501560b58b3900aa2cac0d58b5711ae052c17a882710560b1416482a3053e04a4081894305ae0b54206839103fe07e408b416b80aa06ac0b58b3716461aa454081ab166e0bd40b889b502a230541b68c25094a07042ad827b0a22133459f417183562cdc17a829902fe2cda0b5c0550b3a0bd4354816b0dfa1654547416b80aa167417a81ab0532099c0b8816b182a16ec0a585d305920b1409480b5075e0d0c16981f701461c6425184b90bb516ee17a86fd0b2a2cc22cec1ab0b1f2ca42c7863f150d163e0d5814b0d76052c17582ff137604a4101820116ba02d423584490d46062c3fc82e702f9015602a8b3909c709ec2ca8b3e84f706ac59b86a915020f0413388831369099e17a829902fd01562ca805508422d8a0dbc3af02d901562ca805482ff0b242e983af016a05b6074844109c6175a02ac5e505ea1bf42f282f50cd617940d5866d16d20bd40c6829900aa02c40ed814302fe163c0b889c304f605b4138826704ca06dc29484a5045e16742dd458f9462153c151858f0e4d19b617a86fd0b0219ae3738a8e8cc30f0413a45e58356165411945df8bca02c2119c42116b906ae2b082e30356177c11982388bbf010c1d78a25168a19342a78b488b07010c3528a248357110c0d5423987be0b8c021808f0ade08e42ef838d85820a5a0d5c38d14460e3423681ab167215b459e8595167e0a641ad85ff15a20eb4196808f05d615bc1518c6906460db454081db0da90e362ca864d085a2d845b18203071a0652249c205092516060ed831a835719342c1856103562d1c5b28a2d0b2a2d9c10186048357160c2b08661164a2cbc51081ab05c6180c598858109622b3a330c583029616541d6808f05d619822c1c64d167a1584599859505c62cfc14c8a23035a19ac59c8c910bfe2a0456883ad00860cb404782eb079e15bc15183230b06011a335c2e308da09dc1ea8ad0883b0f5c21d40e1883a02ac011851f0a3603822c1c0d305820db4007829681bf0bfc06f43df85c6160c1ef4495875e10ea11dc23b0929124e1e28c2e833b07240ce43df89260eb20f7c0ab03aa034c0f783de8cbb11b4247835385ca0b32045c4d7070e022c1a9464b8572144e39e81e106da0bac289461b909a167e3f9819289d3053c426406b80d61b84147845d151207141808b61093b0e340c9406b8dc20b0c14788d704b62cac39e80e503c228ac1b68b5f128601ac22e849d151226f405c872c893b0bac161801b11060ea41928c75075e02f4202c2090b3e027a147c28f0dc211741808457158a07144538a64851f096c370828f01ca1012147c6e1051e1016180832188ae2e5a147c25b05860cfc39e81e1084a0ae4370828e85531b84072873d03c2109415c828f982e) (ReplayFast.packedGroup 6 0x1f45a6888305fa0ebc21d8199032a07dc192893e80fb1b841eb801880df00b400886e102be2d042c481f70172065a016c15f00221b8459a81d716810046016801100fa02045a28a251696070c4db8ad316860f142a78b49127a01bc1708a82810301f40168011010202d40648095016a03bc4c48493123103be25581d8812b270c2558b5c809708141e2804b0e610206018802c80fb00b4008807d01022d1404a809789ca2d0a04acb4515a60f14187871b055502060168011012e025404080c980d62d5a04ac47b061e199404a8704812f00b4040825b0d862d5a040c01100fa00b436180b501021adc5144081816a17fc35b81068097012c04b407d96c6004456f802d02be1adc0d58b5c8097012c1ea402d82be2d04513801115aa24fc0af8b5509262d3a008c02d0022084400881e9005b00440db815f144e2d045a7815f16aa00b4593893f0782207c40d82c906920bbc17c846f058e1a6c20782d706ae0fca016c3c111060cfc4dc4011802206dc016830d168500b60408011036e00b418688d5165226ec4a081510d421cec3408a86805b00b446a89bb128207841758c75075202f403e841f07b901f620280a4805b0ad402d807b061601f40168181079e032402380ef056d06061ce822480fb01ec18582b500fa08941e78489008d01f603e837d05c905660a182eb0e75020600881b7010215f45a14081810200440db857d145215f4594845d150e07142cb810786022d6a040c33f036d00460af8b4d036e057c4698b4f002226e400c83d302be26e400c83af08f60d1c1aa833506460eb200cc225188a0b4c175893f0032060439d401182be2d040088b2700860f3c04085cb1509020623d815901a60c1c247814104fe00bc0a1808d020e020410a41c3968a2d2c30a89b6836f070c0db81e904232d142728b4a83ff139459f41f19386237417e814f0e76251a0f4c64b00d5070e0af8b4116aa2cd40e1815f03af10845aa41b7836e19640af81d7006300c439e41d796822d5459a86371371071e0d18549095906de0db81c7166e2d0c5ae861f1651071e0af81ab0d86070e5a08b350c3e2c9a0dbc1b7166e08cc5a141b782be06dc229833b16aa114c19d84c5038d06de0af81c30356010c1e783d3036e071e5a08b350332180a0e1c15f0356010c1d783cf07a606dc5a08b35040610a42d641b7861e0ad415e82a683571b0c5aa418989ae11c2001c271000505b61d38508819f134c62a406188f60182041c0cf0105057e000861d00a9047619881ed057e0a92041c0830e2903561ef81528137010c19682e3079619741b0838c80c30f5c3928277195a0c8c0af809a80070a040e38060800303540008b5f00aa04745ac816d000626fc07a828b16cd000e5458373168e015446c833f00062cb20b6c001023a2d7c0c489bf02da315c5ac82f70dfa2d9a0c4c001023a2d645af8b47128a28b40c48adb0786124c2a68c2f16ce140c5b2418980aa2d642378a2d038607dc109819516ce12bc1e084c50c450476000842d16bd004623d81188003004402a828b00022d1406ac38500a901ce2688470800301540398001070a1aa45a1400180e6015406a84d1023a2a1c17a846f0002099a08ec07301c203565a58403168501ce02a847b0ada30ec2c18b4880bb0e943ae81d6802301cc00880d5023a26f417f805511ae05b44a1873b0752050c0d5805d04b905b62378054823b01cc06a801100aa11ec4de856d16c2235c4a182ff075213d402e849c81ab01cc008803f03fe1b9a039c01100e6015419f8b2b08de103a039c055007e1b9c17a88d506e601cc594850503821cb4514407386e6000e0e28002807f18341d6401180220154145816d03fe00fc5448a8f0dfa2a1a01fc1ff007e26f40db88d6807f07fc03982a306da00fc0ed80b10e9e0da412c811d0c0101ce0ff8073007f00fc0ff80d503fe150c37e89ba81ab1bf4594407383b602c40d5836d0a8a01cc06a81f5093e143a0b6c16d15122a3c2018a8682db05b4415882716ae235c4a182f50fc60b2414f82a307d60b5420682b106e905b60c4816d016a174c5ae81d99282124c514416d853205b4151836d002610fc21b83dc83130bac17a8b5d128228a424980b501d31a8c224801f0ff211041ee80e88023165402a80111512235c0c489bd05fe06de0ec8b2b02a206da0ecc0b1028606da0c4c47b031a0464595815905d60c1c134827f005e050c35d415982b20842008c01100aa0a646468153875a0cb4047856f064500fe46e89c3128e2cc40a8873a802301540088a8f007e29bc64681f0807f054c02a871105460db401f83cf07a6098c32e851d0582062438681e90a1d004602a847b031a076410882eb04d20c4c151836d002210fc2fe421188f631141688705086e108c00841d988f6034c0a0815905d60c1c13f802f011a073c34b86d482b311ec65a844905ba09fa0a9c05508f615b410882ff02a605640ec8a8f03e32a342ff8a0a83b311ec08c81db016209640f88087086e098c1d1415994de231c05881430e7624ba0a9c21100aa11ec2b6827b151e2a3427a836d007e0ebc1e9826302a607dc13a415388f60464111815302b212840a0804103b2147c287427b80aa076c27a836d0a8a01cc06a81f504c6143a108c05508f604644ce81db0162056414282eb18260a8c1b6844b0a1d))))) (q (q (q (ReplayFast.packedGroup 6 0x7e00c84b500222d9c36184e516b10066019821d00322d3c5f98baf00c22f3200cc21d0066007c016807d176a28f45d080190cb602d200cc03300fa08740168a3d174206a400c8aa111ce1bac1aa835b0b26184c5d9407d803e00cc10e802d043a01f452c8421149101f610e807d021e050c040884d025502060878143109a25ca03ec21d038201f40408094825710844b04081843a319c22b8bd101021a6a04ac8a717a501f65f68c67179500b65aa8b35005a2d040958c1880c3080c093813912d900ce00f8033043a02d4030807d167229045e1865b174901f600f8061006602d410e807d012a30640e08151084201144b2415194ce2f840d48190812b08740a88095078e10846068bdc812b2f5404a851682a308743a98be080c300cc00f80b5043a01840c08189195e05441b983e70a962ef20c4c1890316068c2768a428347152c32d8a9f08ae16045d4418b947e196c5d14189977a2f1c17a84570dce2f242c08aaa8303000459f8caf07da2a02030c21d0066007c05a80610302306465781c10312062c3a980450a9624a20c5c3c5008a1b1c495418983121d4c2a58ab483132f6c4538a608303007c0198061016a06040c48753043a152c10385d305ea177c5584189843a01143a98962830308740c0821d0ea6183c5f241818ea62f6a030c21d016a00043938caf030201842a58421150506065ae854b151d025609c897480fb01f45b140618d8e2a1a019c0610066007c04a8c190382087465781811482229c5d2418182a20dcc0b281810b42291a0c0c3730b420dcc39688f082cb28fc39688e882a3115c0cd8aa8812b0184019821d012a29045d281a908ae2f04083c87b0635025600f8019043a0184019810706e6025422b8bbb02520d541a2410795462aac077c403154d025631680658d522f1a030c0610066007c10e8caf00ca087460c81c1012a319c04fc45703362f7a04ac45703363022032cc1903821a0c0b2809506e6019204ac095013e035e1e086bd0591027e50888a7156902565568c67013d019603280bd04d600da030c019012a007c01980d7043a03bc10e8163020e10845ee82f508ae055c2c9821d08420b241518bdf075e0db418d85370de20182083ca6717c224340d484570dd6020460440ef958e108455740d797fe296c10e860717a902a606b83dd0145025610e801f0066006407781430152070418d80950842213422b89848153055c0b1859301520102077c01902ae058c2c98041021e0704054c0a901de0f043638421181a2ac2077cc67155a292c03188f48153027c05480b997ca1aa455a40a98326068c28a821e813f241c5608a6100c701e41b98062812b21344b189670d5224a2042c84d12f101f610e8421168900ce0008c1902ca02b425f824b09fa1594230401f806601f4016821d003e115c04280938c9a2eca042c457010a19345e8408588ae19344b88657161d01f6019807d02be007c22b8085011719345e0408588ae19344be8c09008a2c62041c081178901f600f807d0066057c22b821d0c9a2ea44ae8bc915f6124c522407d8066057c22b821d003e01f402182e3007e193404783bf052e117c3a78421156501f622b864d17ce1d4c590404582720212016c02d16a1007e10e807d0066007c5a8864d06f5007e019816300fa11b4326801900860cb4171808f003e15ac0c582c10a3a0a5c233835508a2143c0e0822b005e02f40418ab1008a2f72041c15f0106298c4848ac306521baa041c04504bd00ce18a8165006631b2040c355025101f62368019002201f400f407f86ce0a5a03ec2c105c60a5c1aa836700fa115c24b890b14ca2f7c0d486ea80fb21c4021401f803e0c4c24782e50c8d007e00f8352808b0dcc0324033806601140854061814a0a3404f404d87c210e4189880a802300446108060802301f403086e10932057c5aa8a270022234c03f8ad501162a1404083c7127e02a4617848b009902063708693169901fe03084990312004203ec0610dc212640af8b3500fa2c9c24c801100c2135c312407d80c21264217801080c3126400880610b8a126403e406189320044222806080fb01841c2801080df0bf4192406180c22ce4008802d03f22caa030c06f005a018403e8b3f0c2a26d203ec01103e207e41e0829480c301f40308b3680fb004401681f900f90186018806080fb01840188b2880df018403781ff00de0184008802d09a213943128b3080df018403786c3166d01be0308011005a1344361809280c316540af8b4f16aa00b4030806f15aa0f04513881f10360b2427782ef05f20d641ad835700e711642e3406f8022057c5138b2700de01cc59a406f87821894265854f16a50186008815f0ac22d32016c21d00231654008401981a6076c2a281cb0f9d00460af80110dc22d545a08019164e0184037802d15aa19a454284cf070e05fc1ea807f095900b6370815f137205440168b4d11061a841d7817f150901be0af80110dc22d0400c8b2716aa01bc56a820500fa2d341e38533038e0f5203ec09b002101be370815f11a6057c3708a2701062a1414481c500f212b4305806280c31b845938b551682187c59a402d8dc2018200cc0110dc2057c469806f137200b45aa8b4100fa2b5410283d5095a0d9426485ad075e0f1c00c8b4c80fb0044370815f11a601bc4dc802d1682) (ReplayFast.packedGroup 6 0x115c536833114ce1b9c2c08a1080a7014c26e81c1114d014e2ca800500a626c4503808313fa0bd43f1829f05920b4c156829706aa06da029c595000a06a40298083016a115c0c981950382043c0a180a105ee1dac12940a197fe1e8c60240838352064c0ca81c103ee043443e8111026e03f2029c1a90192065422b813703ee21f405a80530a8e0d540948c04800f0bdc08b4005800a001c5a0859516aa020c59a89b90c6e06ac59a8203032a11a42b684ac812f10ac0874083800e0014072812a800f00143708007168a16545a58097000a001c0638190800f07a4003405b814e0282003c0050b2a001c0638b5d01ca01662108b36800f00445b38b59137e23644a2815908422cea002c007000a01644b0808300b6115c4308bd080b72e844f184e9179d0166002800713c6016c2ca80cb01ca2f2c631896111e61cec19281430416082402c40cb81ca2f4c5e58aff078e032a041c595000a001c5e689e317a6020c5d0814d179623cc1e0869b058e0d541698297055a25841d08180829b2e844f1896109d2115c5e7869f17a1020e00280070b2a2f344f18bd300b6020c5e540cb91062f3a041c3c10c2a0b245e782eb08ea057411680cb0269016e002800708f6115c2b68bd0800f00142ca800713ea016c4eb806f8406321c4c8405b800a001c22b86c513e5001e003805b000a1654037817d08ae020c0858a3d1766218421d82830299020e0be8bb517f221845fb8667176a15e42948c1d17ee21845fc406f800e016c002859508ae071c0eb845703960484041865b190e02d40fb87c90f462fd4037897083af1e8c52b41cb8f4623fa0e3c7a317f1020e5f586ad0f6501ee1c7835905e2166a003c00500b6165403d808302fa071c529845711760f04164834905e20bec34d82c7071e0fc41af85b70b660e642d782b305b600ec040800710a6078a0e3c595000a016c03d808314b105f65f68bad0217080c084c751024d020e0418109021618540a683c1019211a425f8653058d05363038bb08217181c5d741098352115c5fc845b0325020e5f68607175901ee03d805b000a165452c845714a2020c52983c10b421a6c16482c7071e0bac1f8822d06be156c2c2852f0a6a17b411385508107294c30a8a5480f701ec02d80050d8a115c5f58bf107820394041407b80b600142ca897312022fb40d4819503ee1f242378bf705fa0fdc39d405b80b6001403d82030dea109c31b89710d3e25ba03dc00505861ab400285950ada017e047832d075a15bc2d8405b800a16544b9805f176a04e43a28bf708e6016a02fc47b00b7115c2b68bf8800b165402f814d00be00c402d85950dc200145ea8be111ee25940f082eb0dea07dc10383250211001603d817d09ca258c09c803b109a1cf400a814314960db46408005021505f65ed896b03c20bac16485d30dea0ea41d786db016901ee03d88fa80b7017c02d8595029b00c44f286e113ce13944f6405b80be1b8402d8031029a2e8c2728ba4829b00c4154407b89ca23d202dc05f0b2a2eac02d8bdb0dc2192c5f0405b80b601ec47d814305d61cec4b54085897e05f202fc14d0b2a00c421086e100be0ae439e81e106da0bac1a28355052e0b4c162808482db04e4064414d8b2a0534018816d038e072c15484e513b1072e4f080e5140d05b624c830102d9071e370806b13ed053637085950062078417582a900c2071c37e82bb0299071e4748a3f12b2070e0d4859f0e75056602d815900f5060601d800882db1b8439e81e106661b8a0b1c011145903ce292846b0301020e4f9888317e900e62ca81c30072006404180f3067e05ac5d340f38072020c00c833f04722e8a04ac47902bd00e600c84cf0bba0064041803902be05ac22b816317c500e60e1808302be006403880f3155a258c47a8a4b00f2115c4268bd9028600e434b83308107165400c8479012a071c0b6801900e2072c17a833f154e23b452181a90dd6115c04141cb822e00620b6c4210032115c08b82f502c6302a04ac1c7003203cc04a833f08ae2eec0b1c365005902560e380f3010a080c6438094810b0214530814303521bfc0c940f38032133c0b1846d01e60f2c1e8865d0ad6111c1bc816d069d071e0af81c388f200620dbc1a9195106ae0af8b50834707740af419180222d1a0c5c01116b1062626d8b34830317ac22a400180022cd20abc46b098e08342a9839b016505463c687910b4504ae0088b50819306a464d88a68033165400c407d80222d7a033c01116cd01865d2806b176d017e5ff806b17c100ce0648b44805b058c0ab859300ce010200cc33f043a006200fc07900bd006600c801f005a2ce45d2828f0d862eda016c01f003200b40358b4505760dc2016c01f003212d401686c317f500b600f8011005a2ffc5ea82030dea25d200fc21d003e00640168033016a01f42ab864300c101f603e8753016900ce00c802d006604ac52584e5149d04ae0198019005a04ac51f84e5148d04ae0198019005a007c04a82bb09ca02de22b8a6c812b2984492808184061bd2019c033003200b400f807d80fa0aec272814c80fb0aec2b14033803200b400f803300c2139422b82bb17cd018622b82bb17b100ce00c802d003e181c18483170aba011c0d48163006607840ab859305d6010416480b7075e325c05140338c3625e2016c6c30031)) (q (ReplayFast.packedGroup 6 0x941b2884510c21e8c0de8a0708422772012c017002a009c00280250056066c01d81090406281c3548581134900ee0858a028057066c36289db13ba1aa42c089a0804b197c0134017802a009c00b864d0cbe042c4fe4017802a009c362864d13b100560138005002a0fbc01380150052001400b841d06620d941b68845021213d410188611805005e013801500520014264841d00a610ec1d78365108a0cc41b6802b054213d42d682ad01d607dc14b803b05a6005c053809d017a221c2f8802480a716e44ac402b977a039427a8c02802b009c01480050056014c04182f701120b141648109003a173c1d783eb03ee080c1c8832b081a0f242e185c10b5e054416d813900760ea400a80bd00b5020e051810903ee0bdc16485cf06860f041d782c505a6028404181a9030d020e0418a6b142213142b680b103b6146c254850a81470bdc16483af058a0b4c65586b503ee19d2041c37318d21d6c14e4053800a00ac01380530212080c32f897f02da299a029c0a10212080c32f819b085a300a015c005004e00a4015805305ee020c4758a4112b606a4273408385ee173c1b686fd0dce13142ca84091555014e015805311d62edc1d6895b05d6070c5204053804e066c029407f875a0b8c021832d060a0f3c023805d858201fa029c029004e13640158053000a19342c0831b154607041b9816480a713cc079402b8d8a009e013802b08ae3084504861d0216277a015c027000a001c013805308ae3084602861d02162eea013c05300520014013853d08ae2804490802b13be020401ac595141100ae347805d13461aa40728a04804f115c01a800500a600a414c808305ee0b1416482d3075e007408485cf055a0e440fb8203081a0a5c05180a50372091c3b680bd076e009c01580ed02460cbc385408382422ff44828977014202043458c01180a0b4c064403588ae00a400280530b2a02ec237868f01060bdc00e82c9055a0ebc05f82d3052e00d42f4805d01c5020e5fe805d157e039404186e681772f045dd80f51791020e17f82f71801014e002802905320126279805e805301240148053016a17dc4d686c101061a7c5824083824214a4274821680a700a4002808300a602ec4f280df13ce13242ee80ca81bf183c0cd89e880a7020c02980cf86ca04a2029c0050106012401480bb019e15641298053098a17e2067c757019e2f5c2a38bdc819f140c29440bb8c9a020e0148611019e020c05d40cf8106012401480050b2a15641298bd517b61b1c2bb852715590326235838a8107020c02480290b6a115c4b4804517cd020e0148371085a0012029c2ff029e15cc2f1874501be1294015825502f10126029802900922bc464680b480a700a42fb80498052001402489d500a6020c4f280c913ce0394065c1bd13d10326307867913d1020e646805380521842024c029000a012402980cb1746033c0418ba701921d5c5d540cf8a8e2e92065c0cf01ca020c5eb80c90195033e06780c90cc6151c5f040cf8532033c33c8c62819f2f541458679018316043738aac80a7012401486b100a602ee01480050176115c06040cb819e2f92060cbd917c603240ee8be68177001422b8bd9019208645f3405380520dc4002802900a602ec29582d90aae1b1c55680c9156902ee0028bd701920a2c5f240538c1e14e2024c64d00521ac4646847d08f6001414c832d075a03941918441088e0dac19a40298052012402980b51356115c4d786c11362080c37a891680a70124014800500a61d4c4ec845713be02ec4ed80c1131a196c4f040c18eae08644ee40bb93b217442a583c30c1e0db44d089dd098a076c118851113c2156c05d40538c9a00a402487530be501260148005009202d402980c10ea6032a075c8611205032e2e480cb0c5203aa060c0050052012405a80530ea602d406080cb0192151c5e140cb977a196c51f40c1819603043ab8547177d030602784d90ae613d4307888301820e44195885d077a0ed42d28a410b6606a41ae8c2312b5032e26c80f280a7001402480b50052014c3a98457177603245e484d3188608645e24053800a012405a80290ea6115c5dd85471781012602483df0196014c024810703ba115c5908081126d041e22b8b1d0c6e16d459040cb80920f7c02980290c61014e3a9804900520f7c02940838c1613d2029c457148a16d432d8bc880930014014804900a6020c57b84210d822c6a041c0050106028406581a914361d5c0858a1e819702840ca82030d3e1b0458f40a185fe053c29486e7094a08bc0154083942e06a4041869f15f1020e24c819303821b0418d4053809208a40298631032a080c0ba847308ae11542668b2080a718c42748457126d012602980490ea6020c0d4869f1485020e1ea86c10d3e2f1a029c75300a5012602480830142290432d86c11785028617f84990dce1b0408381a90b022832041c04900a714b41ea845702b62f22014c08300a600140148987040a30744cc8197038213744cb84ed191a264a014c0e5010600a405a847b08ae15b450e4029800a014c0648205032e07041ea81a7034a020c0878143014200a452e40c985ee1bda050c00507aa069c0d2847b005215b4319402985fe128c25280290abe05ea041c0530cb6020c05a4053800a1654029899b0142115c0cd8a6c814329ac17f84f506da) (q (ReplayFast.packedGroup 6 0x11405180a5160d03662ca849903360304559862d17cd01ce04180c902422d145a0805500e61654242804d075e1b1c54140738192020c0908b4100aa2d1416c8b43144a2d0440a881916961a6c37e835906ae0d6c17982ed00e5035e22781a100ea1b5406c821a81771bf417580bb0b0d02c62ca8237109a115c0a180b109962fd45fc80d717d502c607981150161020e2b08082817302ac01180df01d9020e06480e301d6165404184d1024202e405581d5004607bc0d9876f043607441d180868173134405c80fb0b2a1344312819b12de2adc47e8be914aa2fdc426811507061bf40a1887881f718942ee8bee817302e40cd84d101f6041c3128abc820f1654268862511862b2c49681150d3604e41aa840b01f903ee07f80e6817313442ee863b022a134431280b901e71bd439c810481d7066c01d40e78bf6313a071c0c9024203ac071859501ce02ac01180ed846a1882073c4d101cd03ae26880df01c6039e2418625041e0dec2ca84571592302c3168c0081c7134406a40df8156008c069823502cd036e1fe84f109ee148c11e40d58bba00ea067c2d90075032606480cb88760cc41b280ff03da1a5415f85550549032623c803b0192032c09c845718522f8a064c4cf0c4a00ec22b8981121e04e408a80c8819708dc4b3400f8e2a0e1c0bf80db001e034c43440c9824e193c08240c189f217e205fc36d0a7d02f65eb85a91795025612b832680c70704031404d88e602542428c6d0b220fec1d5804c81770b4c2f040b9890625ea058c5dd11f9007e05e801e812b0c546368485012a175a057c3c10a9d029e10183c104861bf2052c0d30079028e0fa86b30442039a046c1c50e5901063708479156d00de046804101b200be01b802f067209fa050c1490d9501b6069806c812f2ac41b98bce80c31b8403040338dc200ca04ac44702e102162358690810713140ce400d8882003203fc33f0009017e00c8b2a807300e4002401980320012013c05f004e26f437080951371009e02f80831372057c16c807f004e017c0088679137d01fe02f807f1376004402d89be80ff017c4c489c106b61a6c4e1402780be01fc0418027137101fe02f8085010601fc4dc408580be020c4dc815f010a016c4dd408580be27044da89c3078202144db820304e9021602f80831372120c0af40838b2a017c4e182990022135427289ba80bf020c02c805f169e01f406384830065020e02f800501062c9c0088b2d018e192c59440838b2a020c3628085010602840088067012e2d1a050c0111676132c20c40858336020e2ca80830c96020c02f8b5316aa0f042a78a268107020c0428b430906062a042c03100be016c0954083810a020c03380978022189c59d4083810a048404b86af0105025e186805f0255021604b805b010a2d7204bc47500b6020e02f8b4d08ba103c543405f80be01fe0cd815e80bf057c16c807f02be0164002805f16562ce402d861716ad017e03f805f000a020c04b8b2316622cbc594809d8406198204bc097167e2d744a3816911b9025e07a80858c4e2cda03fc07f0107016c0af407f80fe057c002847508aa0214594808305d609b412584fb0286306c0734083897e020c14f408582be11d422a800501ea2cc425f82f7003a020e15686730d66050c27d80ac80ff01645ab800500b22cac0af847500be103c02c8b63104e20ac03cc2f7003a173c164840d07220ecc2f780be80bf01e40af85dd09a2017a03cc15f00b2120c5a2405f80be016c5a1405f96962d241e0854f1449016e25f808e80b311e40af86e10255015e26b841880a72a243708a848077057c095402b80222a2a014c6e101a9005626b85dc800b087400a8029005600144db803b1686014c59982f705920b141d782d30346057c21d85870836015a029c15f00a3133c625403b802a00a44db800500562d0c5a2802701ea2d2a015c015007600140af85dd05c600aa014c015005200140af803b136a108416c89c28093080408d402b88d2021404b40298052001400a809480530054014802b00a2235c4a1800505ee0054024815e80a3001417b801502be1bf44a388dd00931cec2ee8143012d00ae002802905ee0b0c00a815f053200ac46b89430e76050c057824b015a0b9c18e402b800a00a400a82f700560b1416980c902bd00ae002801502be0b0c2268547016900a600a802900562d7402c803b800a0054072815e8057001400a815f08e615b4002829900bd00a60028015004f0b640af402583362eea00bc19b14bd005600a8017004a11a422b856d13d500960138025002a005c4f48005037a1842013c015002e279c012800505860a6462d802708ae00ec4f54027802e005422b865f13d5009600a801713ca009401480050532009c03f805e804f13cc4f24025802a005c0028457004a27aa00bc005002a005c01383ef03360bdc015865f00922f7452686c5174a15b414c8581039a2abc309874500f20d5407d805080930bdc01dc6fd0b0202e2015c8f705920f0432f88fa804f005c0678017002a001414c8595033619345ea8c630181009614c846d065a0eb419183350ade13ac3b84017804a00140038016804b005c00280150532308402f8538802f00541b88595000a005c17b801508ae1bf45f34017802a00a4002829908ae01245ec4015802e00540138029000a) (ReplayFast.packedGroup 6 0x3ee04d80df172e183c07bc42d0151026e2ca8b9f01362a6c06f8b9701ee2e2401884e5015103de354803f0151037e3708443171205ac054409b95da16540288b730136037459784e912a1026e04d80df16fd026e5cf805116e6080c597805116e61bd44a84051870a03dc04d8051172d026e04d82d9173d026e04d80a901f6192c5c440fb813602a407d80f501b903ee1c28b7f14722cbc643853b007903de01e8b2e813711f45cb856116fe026c052c42d1711026e063818d014a2cba014c09b005103b622b805e81532ca425e8b2901522dbc07b8b29097a03b4054c0fb015103b63ed8b6e815325340908139024e04940fb810716f2132c2ee810f01da0b9c17481571726081c0da874d03661d940548376821f2de42658a3703ee048447085dd01da02145c98207036a1d340d081b3038231e41bb801f1529021604284c102ad041e4a680810cbe2e4a07dc4bd0dc22e0c2e48b9301f60d94410836d0bf60a8207dc94d01022de207bc679007903ce18f8b8681db0e045c740eb82be2c9a06ec0dd0b2a274a06ec0f301d603b44e580dd139a27240cd8403139d03ce18080eb806a03b4075409f813e00d2076c09f0c9a00d2075c9cb01ba27344c5835b01ba27342ca869b13a5038e2b68034801b135c1b2833108760afc278800d054900d60758a01004e00144e8803501c627cc4598891028603b4125816b140903b6175811681d700144e88027006a038c4f98595141218b437e85a11166268c14d811500ed038e01a859514121b842728a00806b27ec01a8a011842016c0144035806a14941a080e301d6277c23d803105c60eb4047833700ad03ae00c89d1004e011c10186f51241038e292805a81bb262c06e89cb004e115c32689d081bb037430e89c51842274c013891b01021bd40d88457138e07dc4d489d103ca0f3408e40dd81ba18744e240dd9842274c06e89c70e2a080c1b289d10c0a262a06cc0d9030a1c3a049c457012503663518c610e1d030e08c800481670044596401382be004c23c8b38802716540af80130336288c33f8b3c8027057c59f82c306da0dcc5408013018602cc14d86fc818715b428d86a70a6d02ce0138a811446063459e81bb0bfe0d6c0d680b50a0e1caa009ca23167e009c0c680b3167a17fc1608013016902ce15f85370186159c05940c98922101c2bf40c5831a011a033c30100ce00c460282b90dc2144c60440678572115c0338521004d02c62ca8bb480ff2a4c0588a9100fe267c0628a95018e2a6449384e914fd0316370864b152d01fe3708a9703c20c3c03f40b18dc22a5c186807f8c962a5202bc2cf18ca0b3201ec07f007a1b1424d403d807a0294362859508ae015c5c884e5173d0296186803c80af1b840358b8c807b1654058803d1706193402b403d88de02c401e856d097900f6237861d0ada16e419683ad011e0bac2b784c30646115c05280bd12a228e401f8a9b09260a8c1348aed06da050401e807503d600da058c28b0161030e26285d50c26146c0f340b18162115c3628b9a816311bc22b80bd016215b45c440bd8ada2e7a058c2f508ae1bf4237861d014b15b45cb4097971208345c5405788ae2e22023c0470162025c052859500ae0e244f6823709ca27a406389e48163015c36180a5012e165402b8299046e02f42d484e517c9029602b86e112ca015c37088f7012e015c370811506061d6431589e6808f029404b805708ae030c0628115008e03243ac830301622812064c389046e247a023c0c5022a030c22b85950eb21cf40f0830906da109418780471802168460540c5818603141c482371161031622b85950e7a07841848425018a011e15c84df01660a5c259847f0bce011a062c1e1061e241427289128187115c06181150b52031426880f2818b115c2bd86891241030e2d483890d1222ca052c057012e029422b86e10186045407b8c291211030e3ac86e112f6301c058c4cb01e502962d486e108ae0294181868914010296370868912f9025e02b8097004e00442d48b468143009c37085a916bd025e02b80970d86009a04bc057012e120c0088b5909ca1114033409780ae1b8403e8057010716a40134073897e031406182ad02220a7c35f810280af015c039808280af015c03980270b2a025c236823713d215b402d409780e6009c02b859513da279404b89e707820b2422b8c5b033627aa04bc4350992009c11b85dd13d1015e2b0805681070e24013405780e6009c0418057071227bc48e80b1004d015e02b8096813f115c0134097804e135c45685dd022a1d644f8408380e6020c01380970712009c2ca823708ae281c3448a08812f009c1c484d1004e025c48a81390bba30a44cb4097812e177431289f8812f009c04b83c10dfa1a6c312834908260bb41ac8357013e04e465d884d0dea03cc0a3814503f60454089877f0b4d027e2ee891e812f009c2ee89ff0eb20454457408389ae10640138457002a032c013892101422132039c0c9010601cc04b8bcd013e23cc08a82e318da1d645e7409f8b2a2f4c5e588f3022a1bf41758237020619445e74097812e0e5421680a4812f027c0528457012e08dc5eb859501fe08dc5f28be312ce16840f6804506da0b040098b04812f165411b8be517ae025c2d040a5846e2f7204fc09f08ae036422b859508d2066c2ee83f517ce)))) (q (q (ReplayFast.packedGroup 6 0xe143628bd0802b11d42b6801480a732c40b08261050e02b201cc475005d005600a8385059600a200ac03d070a066400a80290b2a00e40298457013e295c5fc888110fe0f041a482c9068e0a2403d40538052115c2ca805b17d500e61c28199192e32c2014c385004e2d0401d8cb108ea07dc2b6819903290056362800703fa2d3a007c131007d00360038a40800b001406e4007801a11e4003842f001e0314038400f800e10bc00780150c3a2c8a007c00709ae00340078c210c3a17740148457178a030c5dd401580720704007861d000e005402a84570232003c30e8007002a228402a404192b22ee412788e88073001c00a84d7089e1bcc610800d01aa06fa007c00d001e1b8430e8007018a0622007c00f085e001a007c34101960232003c03900b20034007800701360034020838900e9010630e86e109b5001e007803900b2003430e80cb00a60e2400384430ac5003e01c861d001a0164007807f0135003e007804080e31b84052400f984211e4014800e8073016400686e1007201c402082ca80ff011c3584053801a027a020c18d008200e461080530c3a1b8459a80410842014c3708b5480a701040298111021a070407c819280a700340c686e10332014c00686e10c5e04e407e40538c3a1b8403f404188861b840298041164e010405e86e1001a029205ec0410336026a020c041038a02f402986e1028a319c0668597090e289a066c5950dc22fe40cd8bf6817b014c370861d166a01fe22b800d1765014e029818d019a032c0208053001a063430e80130a5a0a22029c04100a6003430e80bd038a319c2ca88a701c9014e23c800d00a2187422b8054808301042218a8708ae003455f40418586063430e8041019a0034324404180821874029807f017b11e402a407f8b2a115c00686071599014e505859502162842020c6e10c3a2a84029807f0b2a2aec2a0814b0081014e1a0818d01fe014c37080bc81cb29b422b8a30819b18743708013166900be0b0802f0dbd02f622b800d157102de2b688fe812b11dc0ca405785920a243f1829f05460ecc1dd85be807f11ec02b803f004d0176171805c811f09e4138846503e6118202bc0b700ae15f423d8595075a0cb417182eb060e098c326808f0ac20334261813f012a197420084b3055a0a7c165409585c6010c160851d052e1c3407880950a1d02de01b864d075a0bac17181a908ae00f42ca808f019a12e409b858b01fa045408084a3121d015e018805680eb115c01a40578c9a16540a9403f867600ea01bc0b701ca0a6423d816308ae02f42ca803f05c603ac507808f025203342618057027e00dc61d816308ae02dc05e80e5007e283c1d682eb08f6165413482a3039e0db403a40eb8c9a02da017c269005d039605b816308ae03943268a5681cb00c405bc16308ae02dc06cc6c514bd03560e4851f082d02de05b81630d8a18ca05bc0b701aa100c05ec61d02c6115c05e40d582c6115c05b80d509ca1b1452b40d58c3a02f63628a64816f058c2ca86c5016d00f605e800509c2006437080e5007a00ea05ec6c500a202f430e80ec817b02f406a8299014902f606c809b004e2b3c65881f7017a02a41e1893b185e288206cc09b017a02a406a829901d6009c1b1816103a6012406c83c10d8e29fa06ac0d50257165402440d5817a02a409584e5017a02a4095838501a904ae237856d0141030e17a82c902760a8a05ec0bd0186110c02f8c8d064104a616f84c1048a32b2066c22508f608ec09940c388f6030a05ec0bd0682006205ec0bd08f6115c2b68050817b009c09880b2809304a45988b99025602a40a48b8b019a03744a98141153a02f40248b7501362bbc37a80d303ee07b428d837705220a4c21e41498602026a0a3c59500cd051631f8046823717640234049817a2dd42e982eb03c22e2c0a0804902362a741398b80819b04a45cc814105ee211c42585d30592173c00e895311ca0ec41dc836f07521cec157843304a203320a0c37306920ebc6348043147602a41ad80510d52066c5ce4129801a04a4028412b8256110c5cc412b885a04aa05ec46f017904ae0188b8a817b02f4598412988ae2cc2093c019164d02f622b80bc8247009c242803a823b058435e4119801a23ba08bc02703ee080c6588b388227009c18c818a821f115c3628c04820f15b45ec4013966e004c599405394fe00e402940fb803229fa06dc48316750356370806b16f5032e006809a8143026c593408d80be1b84593408581422d3a016c15705ce0212006c08d07be1e8c006802d0196037c5bc40cb81b60b4c39b843a811b036c16983df06620db43d184c906ca00b4065888b01aa0b1c0548aa3147e023447440d5875e0d42065c0cb0406042426486e101a900b61b2802c81b70cc41b282970876003426482bf01b60a9206fc0471745003610e81ed0a360032065c365019600b601680048197032c06f83df0151037e06585c90dc22e2c26481bd0bba2e72052c0a500a1031e0238b76814b115c0754097990e01440fb82031716025c655835510e1026e22b8051965e026c5cd805116e6029400a81dd16fe042c5cf40a581362e6c5cb85dd01362e6c06f80a9018e029206fc09b173601445b980bb099a2e7a04dc95101f62e2404d80a900a22dcc59784e90d86037204dc0fb1712026c06f86b7172d) (q (ReplayFast.packedGroup 6 0x945f3801d17b2016c01f401d8b72115c1e080f508060b2404f811d0b99004e003800900021b145ef400d804a007c22b80130b2a016c000801f00420054237803d0b2a004c05a802d005e0ab400e8977157e241400681150302038a00ec0010b2a002400e8035007232c450781af192d00be347846f007a03fc25f82410192023c0c1811e805b11bc207803c8027000401e801f0c72000401f801f016a1a3c237803d006e115c0d480ff032a07dc0098133026a0ddc09e826502de034c4624029800e000401e8021002a007c2ca8025005200fc01b81a908ae227444c8c09180e2ff417a80568053001c01080150002007c012803d0b2a11bc01481a908ae227444c8c0900b62ff4144849700f2003404f4029800e17d400f40258d8a0002010c0070002007c1868021004a01ac22b86c517f9009600086c5000e007c00483710043192c000830d0012007c180845d08de1154010845709f10086000803d003e0c342d58001061a195400fc0090002009c0078019002a044c3258032803713940334019800e000401e80270012057c23a82d9001a15b400c8b45081e2a2200cc01b003228c45478c9116d1006e0008027001e28a45438c9116b5006600483c1003228945418c9116910066000802702be32c40fb80090d8e0252009c03d022a224409780fc801b000423a802f00130e14000400380da05dc0e084ff017d0006003800100062ce2000c00d0012001c00a80030026009c000859502460ebc02686c715010026001801900110036006801980060042006c00301b5002e00380188013020c59d4003800e008400f8019000a1654001800d0012291c5d58bbd11e206a40c9864b038a115c44881c1002a2aac5e4814303360f6c1ec8bc68013007c0018457004a005400488e911de100c0cd88ec8013001c01280150042006c00c80050006013c08a8891020a050c12681c100520f0437e869b0b421784201862d05e60bb413e836f07e2105400580090a6a14bc0ef81730ae210c2014c0070042007c0068019000a28fc06f865b0c7a02d41ed8aa2804b000c22b801f09ca00a2010c01f0006008400a802509ca115c014c301177500960108023828e0052010c007003200142ca8457004223c45e489e1033609245e340218006007c22b802113b2027c201819b13b90086003801f0006006400280f5004a010200fc029000500360068031000600342ca806709ca007c0688344801b1654001848301c2003400a80210046007c6348aa28047000c31680ee8043000c241800d002a165401080651779003600a842d0007001c4758003001a115c0168bc08007001c00184570115000e003800d00062e940d48bb700c2005422b8193178207040cd851b098a2efc3b9850c8007001c02189db154a165405c84d103aa035c1bf8003015606cc01181ef010e15a2021c007154a16545e1885d009e115c22e8bc10c9a005403c8bb6805b001c00c8005022a09bc0f640218b2a0384555401f8b2a28fc1ad8bbb0996177447480e10602146c551801500c6105a002c45700a2007c0228595009200840168005008601bc0544043807a0b0c1e084e5002a1b1c54886fd05d6010a016c5950092008401480a909ca03d400a40298062015200fc059015200a400f80210b2a00b202cc0290062007a010c007005200f40108b70808b00f4095804500b22b84040893080b300f43a9865b146501160958029007a2dac57180451291010e00380e88053158422b80510996010c00a802908aa146c0738059016a017401181d5089e055202ec03d1522249c022812a80b300a42b0845700a2132c0548043002a165402480f5000a07bc2ee84031531015621680148087115c02884cb00d202a40148445005b13940244029805202a4236845709be0142014c09b00520c0400a40298136001c26585dd172a0bd42fd829e803f005400f80f70051007e00f8029800e00861f28b7a803f007c0108108803f00542ca801f00910086101812a803f100c05d8b7c802b001c00c801500422db402a805900521a6400f4029800e008400c802d002a2db426c8055170a28d402c8097018e132c2ee8139000a03cc092401f800e00b400c801500422db426c805500862e1451a80290092016402282c3016a025c06384cb034207043a681b318f20ddc46f801f1525010e0038021003202a401680550052012400a8b6d00b2010c1d6804515ca0f3c038800500ba123a038c007004200640548043002a2db402a8029009201640228ae5079e0eb401681390e8a2e1c02e8310805b001c00c8021014100a6003802100aa006404d80070032008402c801516da015437a81f7005900860108029019e2d52014c0070042005459a8029169e011c053803a805300840148b4c80430164010811b0b2a240404080468043001c00a8baf009e02c442980710782239c1a482c9068e045420982eb020617840a183970042002443a89d680e300540148bac80b3001c00a89570032252c023893f0b2a25cc1018c87124501560038126805300a402a8059072a00ea02cc0550b2a0314023801500b2080c2bc859508ae2fe4037c3ad008601740cf405988ae1bd4326897080ab009c2ca8047071201bc4fa4029802a024c59a401588de005401e8029006e01540d48457032a07dc09a8143112202da02ac02908ae) (ReplayFast.packedGroup 4 0x24186802500290026009800f002a005c2728001002e115c06c80090cb6003200bc023001f000401e8595002600240068091001e005c2e885d30a8e183c175829b08ae006408a889100ee050c1258aca803322d448880531225005e00780010b2a043a007c00f001200341028013078a000401e809109de174423185d3032a0e3c1f880f90a6202642ba8102801f003c004800d0026115c0258016801f002400680010cb600da004c0090002003c0138011168e0c6400c8014801f0034009800900021654007801d0786006c00a82530c1e263c4f689e9015e19e401a401b8036004a00ec01d002a002401088f5004b10b40094021800200f4007800900421264124803f13c9008600e8015002610b422b800901810076000803d0b2a0034009800901fe0c342ab8a4b0a9e0ae40f68bd8801f003400980010b2a0024007855708de0074525854f020d0076000846f0b2a004c00680890012174c175801d03a632c40b0813f0a3212da00ec00d0026174c175800108de165400780090aae00740f08014803b004c0068001006e153c30785cd08a9004e003800d0012000401e8029168a29344b285950026156423788f7185e07dc09a81431121004e0038009005200045a2803f08ae1a7c5ef400d8002007c2ca80090042005400684570026))) (q (ReplayFast.packedGroup 3 0x5402f82d9001202a40268473090203ea004c0070002002c00180b300be0b6405d8b30800700040038011008e000c03e8a2b010a0b645b181170c0a0032001c00f002a00ec00580030ada131428d81ed055a0a841b6850d0a6e0704253868480070004023800f00760b640018a2f1462027402d8a288007001c0008047001e005401d82d9004e004c00b804d000618145b480bb16b5000e004800100760b6400a8047004e16f405a80a30005005e00080c5008e2a3c10180948027000402380c5038a0a241b9872d0259003e00080470022009c180845d0b5200ac0b184af051100360398b6080130484000c01f0002) (q (ReplayFast.packedGroup 1 0x26140cd898280130024000800700060014084818f0c6900260008007000a08fc0014007800a011c000400580160014001c007004e002c00180b30b52) (ReplayFast.packedGroup 0 0x380010006042c0008005000616540048457046e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20902 : (runProg 6 (evenMask 217) (s20902,get4 s20902 0) p20902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1.H4 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [63] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 40] [63] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [63] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 60] [15] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 60] [63] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [15] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [63] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h66 h74 h98 h116 h118 h123
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u68 := (R u98 (R u66 (R u65 Z65 65) 66) 98)
  have u70 := (R u98 (R u66 (R u65 Z68 65) 66) 98)
  have u82 := (R u98 (R u66 (R u65 Z71 65) 66) 98)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u115 := (R u123 (R u116 (R u113 Z2603 113) 116) 123)
  have u52 := (R u116 Z2628 116)
  have u54 := (R u118 Z2734 118)
  have u59 := (R u123 Z2999 123)
  have u129 := (R (R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17) u33 33)
  have u193 := (R u129 Z3317 129)
  have u194 := (R u193 Z3318 193)
  have u195 := (R u129 Z3319 129)
  have u196 := (R u195 Z3320 195)
  have u197 := (R u129 Z3321 129)
  have u198 := (R u197 Z3322 197)
  have u199 := (R u129 Z3323 129)
  have u200 := (R u199 Z3324 199)
  have u132 := (R Z3351 u194 194)
  have u134 := (R Z3372 u194 194)
  have u135 := (R Z3384 u196 196)
  have u138 := (R Z3412 u194 194)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u183 := (R Z3820 u196 196)
  have u189 := (R Z3869 u198 198)
  have good : Claims4 f s20902 := ⟨⟨⟨⟨⟨⟨Z159,Z6306,Z159,Z159⟩,⟨Z1483,Z7155,Z1483,Z1483⟩,⟨(R u112 Z2385 112),Z7812,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z4742⟩,⟨⟨Z601,Z6591,Z601,Z601⟩,⟨(R u96 Z1652 96),(R Z7308 u82 82),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u118 Z2764 118),Z5007⟩,⟨⟨Z941,(R Z6855 u68 68),Z941,Z941⟩,⟨Z2002,Z7436,Z2002,Z2002⟩,(R u123 Z3037 123),Z5430⟩,⟨⟨(R u96 Z1235 96),(R Z7031 u70 70),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2228,Z7587,Z2228,Z2228⟩,Z3333,(R (R Z5964 u68 68) u74 74)⟩⟩,⟨⟨⟨Z310,(R Z6368 u82 82),Z310,Z310⟩,⟨(R u32 Z1520 32),(R (R Z7202 u74 74) u82 82),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u112 Z2430 112),Z4765⟩,⟨⟨(R Z668 u69 69),Z6652,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),Z7334,(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,Z2807,Z5100⟩,⟨⟨Z1042,(R Z6898 u70 70),Z1042,Z1042⟩,⟨Z2027,Z7487,Z2027,Z2027⟩,(R u116 Z3092 116),Z5580⟩,⟨⟨(R (R Z1306 u73 73) u81 81),Z7056,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R u112 Z2273 112),Z7634,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3616,(R Z6054 u70 70)⟩⟩,⟨⟨⟨Z377,Z6422,Z377,Z377⟩,⟨(R u96 Z1558 96),(R Z7231 u74 74),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u112 Z2478 112),Z4821⟩,⟨⟨Z737,(R Z6772 u68 68),Z737,Z737⟩,⟨(R u116 (R u98 Z1858 98) 116),Z7376,(R u116 (R u98 Z1858 98) 116),(R u116 (R u98 Z1858 98) 116)⟩,(R u118 (R u116 Z2878 116) 118),Z5184⟩,⟨⟨(R (R Z1142 u70 70) u82 82),(R (R Z6951 u70 70) u82 82),(R (R Z1142 u70 70) u82 82),(R (R Z1142 u70 70) u82 82)⟩,⟨Z2083,(R Z7513 u82 82),Z2083,Z2083⟩,Z3147,Z5720⟩,⟨⟨Z1360,(R Z7092 u82 82),Z1360,Z1360⟩,⟨Z2312,Z7670,Z2312,Z2312⟩,Z3733,Z6122⟩⟩,⟨⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),Z6482,(R (R (R Z534 u3 3) u9 9) u139 139),(R (R (R Z534 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1604 96),(R Z7271 u74 74),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u116 (R (R Z2675 u114 114) u115 115) 116),Z4896⟩,⟨⟨Z774,(R Z6810 u68 68),Z774,Z774⟩,⟨(R u98 Z1955 98),Z7411,(R u98 Z1955 98),(R u98 Z1955 98)⟩,Z2962,Z5264⟩,⟨⟨Z1190,(R Z6983 u70 70),Z1190,Z1190⟩,⟨(R u98 Z2164 98),(R Z7549 u82 82),(R u98 Z2164 98),(R u98 Z2164 98)⟩,(R Z3234 u59 59),Z5827⟩,⟨⟨(R u32 Z1426 32),Z7117,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2344,Z7717,Z2344,Z2344⟩,Z3862,(R Z6206 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u132 132),Z6322,(R (R (R Z164 u2 2) u3 3) u132 132),(R (R (R Z164 u2 2) u3 3) u132 132)⟩,⟨Z1500,Z7171,Z1500,Z1500⟩,⟨(R u112 Z2389 112),Z7831,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z4751⟩,⟨⟨Z618,Z6602,Z618,Z618⟩,⟨(R u96 Z1656 96),(R Z7313 u82 82),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u118 Z2775 118),Z5062⟩,⟨⟨Z967,(R Z6865 u68 68),Z967,Z967⟩,⟨Z2010,Z7443,Z2010,Z2010⟩,(R u123 (R Z3046 u115 115) 123),Z5484⟩,⟨⟨(R u96 Z1245 96),(R (R Z7039 u74 74) u82 82),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u123 Z2232 123),Z7602,(R u123 Z2232 123),(R u123 Z2232 123)⟩,Z3397,(R Z5986 u68 68)⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),(R Z6374 u82 82),(R (R (R Z323 u3 3) u5 5) u135 135),(R (R (R Z323 u3 3) u5 5) u135 135)⟩,⟨(R u32 Z1530 32),(R (R Z7207 u74 74) u82 82),(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u112 Z2434 112),Z4775⟩,⟨⟨Z676,Z6708,Z676,Z676⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z7340,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,Z2828,Z5122⟩,⟨⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R Z6921 u70 70),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R u48 Z2035 48),(R Z7493 u82 82),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3109,Z5603⟩,⟨⟨Z1315,Z7069,Z1315,Z1315⟩,⟨(R u112 Z2281 112),Z7640,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3620,(R Z6070 u70 70)⟩⟩,⟨⟨⟨Z472,Z6446,Z472,Z472⟩,⟨(R u32 Z1575 32),(R Z7239 u74 74),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u112 Z2482 112),Z4840⟩,⟨⟨Z742,(R Z6785 u68 68),Z742,Z742⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),Z7392,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,(R u113 Z2927 113),Z5192⟩,⟨⟨Z1160,(R Z6960 u70 70),Z1160,Z1160⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R Z7519 u82 82),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,Z3158,Z5730⟩,⟨⟨(R u123 Z1390 123),Z7098,(R u123 Z1390 123),(R u123 Z1390 123)⟩,⟨Z2318,Z7686,Z2318,Z2318⟩,Z3760,Z6140⟩⟩,⟨⟨⟨Z548,Z6504,Z548,Z548⟩,⟨(R u96 Z1608 96),(R Z7287 u74 74),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u118 (R u113 Z2708 113) 118),Z4904⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6821 u68 68),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u118 (R u98 Z1967 98) 118),Z7416,(R u118 (R u98 Z1967 98) 118),(R u118 (R u98 Z1967 98) 118)⟩,Z2975,Z5277⟩,⟨⟨Z1196,(R Z6989 u70 70),Z1196,Z1196⟩,⟨(R u98 Z2179 98),(R Z7565 u82 82),(R u98 Z2179 98),(R u98 Z2179 98)⟩,(R u123 Z3255 123),Z5852⟩,⟨⟨(R u96 Z1444 96),Z7124,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2349 48),Z7772,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3875,Z6246⟩⟩⟩,⟨⟨⟨⟨Z263,Z6340,Z263,Z263⟩,⟨Z1511,(R Z7187 u74 74),Z1511,Z1511⟩,(R u48 Z2405 48),Z4755⟩,⟨⟨Z634,Z6618,Z634,Z634⟩,⟨(R u98 (R u66 Z1751 66) 98),Z7320,(R u98 (R u66 Z1751 66) 98),(R u98 (R u66 Z1751 66) 98)⟩,(R u118 (R Z2782 u114 114) 118),Z5069⟩,⟨⟨Z989,(R Z6880 u68 68),Z989,Z989⟩,⟨Z2017,Z7460,Z2017,Z2017⟩,(R u123 (R Z3051 u115 115) 123),Z5502⟩,⟨⟨(R (R (R Z1275 u9 9) u17 17) u153 153),(R Z7044 u74 74),(R (R (R Z1275 u9 9) u17 17) u153 153),(R (R (R Z1275 u9 9) u17 17) u153 153)⟩,⟨(R u48 Z2247 48),Z7609,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3456,(R Z6003 u68 68)⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),(R Z6388 u82 82),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u32 Z1534 32),(R (R Z7214 u74 74) u82 82),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u48 Z2457 48),Z4799⟩,⟨⟨Z681,(R Z6744 u68 68),Z681,Z681⟩,⟨Z1827,Z7349,Z1827,Z1827⟩,(R Z2835 u115 115),Z5144⟩,⟨⟨(R (R Z1091 u69 69) u81 81),(R Z6933 u70 70),(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨(R u48 Z2050 48),(R Z7500 u82 82),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R (R (R Z3127 u53 53) u57 57) u189 189),Z5649⟩,⟨⟨Z1337,Z7081,Z1337,Z1337⟩,⟨Z2300,Z7656,Z2300,Z2300⟩,Z3684,(R Z6090 u70 70)⟩⟩,⟨⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z6458,(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨(R u32 Z1580 32),(R Z7257 u74 74),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u112 Z2487 112),Z4857⟩,⟨⟨Z749,(R (R Z6795 u68 68) u82 82),Z749,Z749⟩,⟨(R (R Z1923 u69 69) u97 97),(R Z7399 u82 82),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,(R u123 (R u113 Z2934 113) 123),Z5217⟩,⟨⟨Z1167,(R Z6968 u70 70),Z1167,Z1167⟩,⟨(R (R Z2134 u73 73) u97 97),(R Z7535 u82 82),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,(R Z3184 u54 54),Z5744⟩,⟨⟨Z1398,Z7104,Z1398,Z1398⟩,⟨Z2332,Z7702,Z2332,Z2332⟩,Z3764,(R Z6170 u74 74)⟩⟩,⟨⟨⟨(R Z561 u73 73),Z6524,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u96 Z1644 96),Z7295,(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u113 Z2718 113),Z4916⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6828 u68 68),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1981,Z7423,Z1981,Z1981⟩,(R Z2993 u114 114),Z5304⟩,⟨⟨Z1200,(R Z7006 u70 70),Z1200,Z1200⟩,⟨Z2200,Z7571,Z2200,Z2200⟩,(R u48 (R u32 Z3280 32) 48),Z5870⟩,⟨⟨(R u96 Z1456 96),Z7141,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2359 48),Z7779,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3881,Z6278⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),(R Z6359 u82 82),(R (R (R Z270 u2 2) u5 5) u134 134),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨Z1515,(R Z7194 u74 74),Z1515,Z1515⟩,(R u48 Z2410 48),Z4760⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z6641,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨Z1765,Z7328,Z1765,Z1765⟩,Z2787,Z5089⟩,⟨⟨Z997,(R (R Z6887 u70 70) u82 82),Z997,Z997⟩,⟨Z2022,Z7471,Z2022,Z2022⟩,(R Z3078 u52 52),Z5559⟩,⟨⟨(R (R Z1301 u73 73) u81 81),(R Z7050 u74 74),(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u48 Z2254 48),Z7617,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3467,(R Z6040 u70 70)⟩⟩,⟨⟨⟨Z353,Z6402,Z353,Z353⟩,⟨(R u96 Z1548 96),(R Z7224 u74 74),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u112 Z2474 112),Z4807⟩,⟨⟨(R Z721 u70 70),(R (R Z6753 u68 68) u74 74),(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u116 (R u98 Z1847 98) 116),Z7367,(R u116 (R u98 Z1847 98) 116),(R u116 (R u98 Z1847 98) 116)⟩,Z2840,Z5157⟩,⟨⟨Z1101,(R Z6945 u70 70),Z1101,Z1101⟩,⟨(R u112 Z2065 112),(R Z7505 u82 82),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3139,Z5671⟩,⟨⟨(R Z1356 u74 74),(R Z7086 u82 82),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2306,Z7663,Z2306,Z2306⟩,Z3713,Z6106⟩⟩,⟨⟨⟨Z519,Z6464,Z519,Z519⟩,⟨(R u96 Z1600 96),(R Z7264 u74 74),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R (R (R u50 (R Z2548 u34 34) 50) u52 52) u54 54),Z4873⟩,⟨⟨Z767,(R (R Z6802 u68 68) u82 82),Z767,Z767⟩,⟨(R Z1948 u54 54),(R Z7404 u82 82),(R Z1948 u54 54),(R Z1948 u54 54)⟩,Z2946,Z5250⟩,⟨⟨Z1185,(R Z6974 u70 70),Z1185,Z1185⟩,⟨Z2143,(R Z7542 u82 82),Z2143,Z2143⟩,Z3207,Z5810⟩,⟨⟨(R u123 Z1404 123),Z7110,(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨Z2340,Z7709,Z2340,Z2340⟩,Z3830,(R Z6185 u74 74)⟩⟩,⟨⟨⟨Z567,Z6576,Z567,Z567⟩,⟨(R u96 Z1648 96),Z7303,(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u113 Z2725 113),Z4932⟩,⟨⟨(R u50 Z898 50),(R Z6836 u68 68),(R u50 Z898 50),(R u50 Z898 50)⟩,⟨Z1991,Z7430,Z1991,Z1991⟩,(R Z2998 u114 114),Z5341⟩,⟨⟨(R u32 Z1216 32),(R Z7015 u70 70),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u123 Z2218 123),Z7580,(R u123 Z2218 123),(R u123 Z2218 123)⟩,(R u112 (R u96 Z3306 96) 112),Z5895⟩,⟨⟨Z1471,Z7148,Z1471,Z1471⟩,⟨(R u112 Z2375 112),Z7795,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z4733,Z6292⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z161,Z6314,Z161,Z161⟩,⟨Z1484,Z7157,Z1484,Z1484⟩,⟨(R u112 Z2386 112),Z7814,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z4743⟩,⟨⟨(R Z614 u74 74),Z6592,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1653 96),(R Z7309 u82 82),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u118 Z2768 118),Z5053⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R Z6859 u68 68),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z2004,Z7437,Z2004,Z2004⟩,(R u123 Z3038 123),Z5453⟩,⟨⟨(R u96 Z1238 96),(R Z7033 u70 70),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u123 Z2229 123),Z7597,(R u123 Z2229 123),(R u123 Z2229 123)⟩,Z3335,(R Z5966 u68 68)⟩⟩,⟨⟨⟨Z320,(R Z6370 u82 82),Z320,Z320⟩,⟨(R u32 Z1521 32),(R (R Z7203 u74 74) u82 82),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u112 Z2431 112),Z4767⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z6692,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),Z7335,(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,(R (R (R Z2810 u51 51) u53 53) u183 183),Z5101⟩,⟨⟨Z1044,(R (R Z6908 u70 70) u74 74),Z1044,Z1044⟩,⟨Z2028,(R Z7489 u82 82),Z2028,Z2028⟩,(R u116 Z3093 116),Z5586⟩,⟨⟨Z1307,Z7065,Z1307,Z1307⟩,⟨(R u112 Z2275 112),Z7635,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3617,(R Z6058 u70 70)⟩⟩,⟨⟨⟨(R Z403 u70 70),Z6434,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨(R u96 Z1559 96),(R Z7234 u74 74),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u112 Z2479 112),Z4827⟩,⟨⟨Z739,(R Z6775 u68 68),Z739,Z739⟩,⟨Z1871,Z7379,Z1871,Z1871⟩,(R u118 (R u116 Z2879 116) 118),Z5185⟩,⟨⟨Z1148,(R (R Z6952 u70 70) u82 82),Z1148,Z1148⟩,⟨Z2084,(R Z7514 u82 82),Z2084,Z2084⟩,Z3151,Z5723⟩,⟨⟨Z1372,(R Z7094 u82 82),Z1372,Z1372⟩,⟨Z2313,Z7672,Z2313,Z2313⟩,Z3738,Z6126⟩⟩,⟨⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z6484,(R (R (R Z536 u3 3) u9 9) u139 139),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1605 96),(R Z7274 u74 74),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u116 (R (R Z2676 u114 114) u115 115) 116),Z4897⟩,⟨⟨Z775,(R Z6811 u68 68),Z775,Z775⟩,⟨(R u118 (R u98 Z1956 98) 118),Z7412,(R u118 (R u98 Z1956 98) 118),(R u118 (R u98 Z1956 98) 118)⟩,(R u50 Z2964 50),Z5265⟩,⟨⟨Z1191,(R Z6984 u70 70),Z1191,Z1191⟩,⟨(R u98 Z2167 98),(R Z7551 u82 82),(R u98 Z2167 98),(R u98 Z2167 98)⟩,(R Z3236 u59 59),Z5829⟩,⟨⟨(R u32 Z1430 32),Z7119,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2345,Z7727,Z2345,Z2345⟩,Z3863,(R Z6224 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u132 132),Z6324,(R (R (R Z165 u2 2) u3 3) u132 132),(R (R (R Z165 u2 2) u3 3) u132 132)⟩,⟨Z1506,(R (R Z7174 u74 74) u82 82),Z1506,Z1506⟩,⟨(R u112 Z2390 112),Z7850,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z4752⟩,⟨⟨Z621,Z6604,Z621,Z621⟩,⟨(R u96 Z1657 96),(R Z7316 u82 82),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u118 Z2776 118),Z5064⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R Z6866 u68 68),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z2014,Z7454,Z2014,Z2014⟩,(R u123 (R Z3047 u115 115) 123),Z5486⟩,⟨⟨(R u96 Z1247 96),(R Z7040 u74 74),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u123 Z2235 123),Z7604,(R u123 Z2235 123),(R u123 Z2235 123)⟩,Z3433,(R Z5998 u68 68)⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),(R Z6375 u82 82),(R (R (R Z326 u3 3) u5 5) u135 135),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨(R u32 Z1531 32),(R (R Z7208 u74 74) u82 82),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u112 Z2435 112),Z4776⟩,⟨⟨Z677,(R (R Z6724 u68 68) u70 70),Z677,Z677⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z7342,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,Z2829,Z5137⟩,⟨⟨Z1070,(R Z6924 u70 70),Z1070,Z1070⟩,⟨(R u48 Z2041 48),(R Z7494 u82 82),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3115,Z5610⟩,⟨⟨Z1316,Z7070,Z1316,Z1316⟩,⟨(R u112 Z2286 112),Z7642,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3656,(R Z6072 u70 70)⟩⟩,⟨⟨⟨Z478,Z6447,Z478,Z478⟩,⟨(R u32 Z1576 32),(R Z7240 u74 74),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u112 Z2483 112),Z4852⟩,⟨⟨Z746,(R Z6789 u68 68),Z746,Z746⟩,⟨Z1899,Z7394,Z1899,Z1899⟩,(R u113 Z2928 113),Z5211⟩,⟨⟨Z1161,(R Z6962 u70 70),Z1161,Z1161⟩,⟨Z2110,(R Z7521 u82 82),Z2110,Z2110⟩,Z3165,Z5731⟩,⟨⟨Z1394,Z7099,Z1394,Z1394⟩,⟨Z2326,Z7697,Z2326,Z2326⟩,Z3761,Z6142⟩⟩,⟨⟨⟨Z557,Z6506,Z557,Z557⟩,⟨(R u32 Z1629 32),(R Z7289 u74 74),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u118 (R u113 Z2712 113) 118),Z4906⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6822 u68 68),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1977,Z7419,Z1977,Z1977⟩,Z2978,Z5280⟩,⟨⟨Z1197,(R Z6991 u70 70),Z1197,Z1197⟩,⟨(R Z2185 u74 74),Z7567,(R Z2185 u74 74),(R Z2185 u74 74)⟩,Z3261,Z5859⟩,⟨⟨(R u96 Z1445 96),Z7125,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2350 48),Z7773,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3877,Z6250⟩⟩⟩,⟨⟨⟨⟨Z267,Z6346,Z267,Z267⟩,⟨Z1512,(R (R Z7188 u74 74) u82 82),Z1512,Z1512⟩,(R u48 Z2406 48),Z4756⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),Z6626,(R (R (R Z639 u5 5) u9 9) u141 141),(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨(R u98 (R u66 Z1753 66) 98),Z7323,(R u98 (R u66 Z1753 66) 98),(R u98 (R u66 Z1753 66) 98)⟩,(R u118 (R Z2783 u114 114) 118),Z5070⟩,⟨⟨Z991,(R Z6882 u68 68),Z991,Z991⟩,⟨Z2018,Z7465,Z2018,Z2018⟩,(R (R Z3073 u52 52) u59 59),Z5537⟩,⟨⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R Z7045 u74 74),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u48 Z2248 48),Z7611,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3460,(R Z6030 u70 70)⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),(R Z6392 u82 82),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u32 Z1535 32),(R Z7215 u74 74),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u48 Z2471 48),Z4801⟩,⟨⟨Z695,(R Z6745 u68 68),Z695,Z695⟩,⟨(R (R Z1839 u34 34) u52 52),Z7350,(R (R Z1839 u34 34) u52 52),(R (R Z1839 u34 34) u52 52)⟩,(R Z2836 u115 115),Z5145⟩,⟨⟨(R (R Z1093 u69 69) u81 81),(R Z6934 u70 70),(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨(R u112 Z2058 112),(R Z7501 u82 82),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R (R (R Z3130 u53 53) u57 57) u189 189),Z5652⟩,⟨⟨Z1340,(R Z7082 u82 82),Z1340,Z1340⟩,⟨Z2303,Z7657,Z2303,Z2303⟩,Z3708,(R Z6092 u70 70)⟩⟩,⟨⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z6459,(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨(R u32 Z1581 32),(R Z7258 u74 74),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u113 Z2515 113),Z4858⟩,⟨⟨Z761,(R (R Z6797 u68 68) u82 82),Z761,Z761⟩,⟨Z1924,(R Z7400 u82 82),Z1924,Z1924⟩,(R u113 Z2936 113),Z5227⟩,⟨⟨Z1175,(R Z6970 u70 70),Z1175,Z1175⟩,⟨(R (R Z2135 u73 73) u97 97),(R Z7536 u82 82),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,(R u118 Z3189 118),Z5745⟩,⟨⟨(R u123 Z1401 123),Z7106,(R u123 Z1401 123),(R u123 Z1401 123)⟩,⟨Z2336,Z7704,Z2336,Z2336⟩,Z3780,(R Z6174 u74 74)⟩⟩,⟨⟨⟨(R (R Z562 u67 67) u73 73),Z6570,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1645 96),Z7296,(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u113 Z2719 113),Z4924⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6830 u68 68),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1988,Z7425,Z1988,Z1988⟩,(R Z2994 u114 114),Z5305⟩,⟨⟨(R u32 Z1209 32),(R Z7008 u70 70),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2204,Z7575,Z2204,Z2204⟩,(R u48 (R u32 Z3283 32) 48),Z5871⟩,⟨⟨(R u96 Z1457 96),Z7142,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2362 48),Z7781,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3884,Z6280⟩⟩⟩,⟨⟨⟨⟨Z300,(R Z6365 u82 82),Z300,Z300⟩,⟨Z1516,(R Z7198 u74 74),Z1516,Z1516⟩,(R u48 Z2411 48),Z4761⟩,⟨⟨Z660,Z6642,Z660,Z660⟩,⟨Z1770,Z7329,Z1770,Z1770⟩,Z2795,Z5091⟩,⟨⟨(R u116 Z1022 116),(R Z6888 u70 70),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z2024,Z7473,Z2024,Z2024⟩,(R u123 (R u116 Z3080 116) 123),Z5560⟩,⟨⟨(R Z1302 u81 81),(R Z7052 u74 74),(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R u48 Z2259 48),Z7627,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3531,(R Z6042 u70 70)⟩⟩,⟨⟨⟨Z354,Z6404,Z354,Z354⟩,⟨(R u96 Z1549 96),(R Z7226 u74 74),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u112 Z2475 112),Z4810⟩,⟨⟨(R (R Z723 u70 70) u74 74),(R (R Z6755 u68 68) u74 74),(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,⟨(R u116 Z1850 116),Z7369,(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R Z2865 u52 52),Z5160⟩,⟨⟨(R Z1119 u54 54),(R (R Z6946 u70 70) u82 82),(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨(R u112 Z2067 112),(R Z7508 u82 82),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3141,Z5692⟩,⟨⟨(R (R Z1357 u74 74) u82 82),(R Z7087 u82 82),(R (R Z1357 u74 74) u82 82),(R (R Z1357 u74 74) u82 82)⟩,⟨Z2309,Z7664,Z2309,Z2309⟩,Z3716,Z6110⟩⟩,⟨⟨⟨Z522,Z6466,Z522,Z522⟩,⟨(R u96 Z1601 96),(R Z7265 u74 74),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u116 Z2671 116),Z4875⟩,⟨⟨Z768,(R (R Z6803 u68 68) u82 82),Z768,Z768⟩,⟨(R (R Z1950 u34 34) u54 54),(R Z7407 u82 82),(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,(R u50 Z2957 50),Z5259⟩,⟨⟨Z1186,(R Z6975 u70 70),Z1186,Z1186⟩,⟨Z2146,(R Z7543 u82 82),Z2146,Z2146⟩,Z3211,Z5823⟩,⟨⟨(R u123 Z1406 123),Z7111,(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨Z2341,Z7711,Z2341,Z2341⟩,Z3859,(R Z6190 u74 74)⟩⟩,⟨⟨⟨Z568,Z6586,Z568,Z568⟩,⟨(R u96 Z1649 96),Z7304,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u113 Z2726 113),Z4957⟩,⟨⟨(R u50 Z901 50),(R Z6838 u68 68),(R u50 Z901 50),(R u50 Z901 50)⟩,⟨Z1992,Z7431,Z1992,Z1992⟩,(R u123 Z3026 123),Z5422⟩,⟨⟨(R u32 Z1221 32),(R Z7018 u70 70),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u123 Z2223 123),Z7581,(R u123 Z2223 123),(R u123 Z2223 123)⟩,(R u112 (R u96 Z3309 96) 112),(R (R Z5956 u68 68) u70 70)⟩,⟨⟨Z1475,Z7149,Z1475,Z1475⟩,⟨(R u112 Z2376 112),Z7799,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z4736,(R Z6294 u82 82)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u132 132),Z6318,(R (R (R Z162 u2 2) u3 3) u132 132),(R (R (R Z162 u2 2) u3 3) u132 132)⟩,⟨Z1485,Z7167,Z1485,Z1485⟩,⟨(R u112 Z2387 112),Z7816,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z4744⟩,⟨⟨(R Z616 u68 68),Z6598,(R Z616 u68 68),(R Z616 u68 68)⟩,⟨(R u96 Z1654 96),(R Z7311 u82 82),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u118 Z2769 118),Z5056⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R Z6860 u68 68),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z2006,Z7440,Z2006,Z2006⟩,(R u123 Z3041 123),Z5459⟩,⟨⟨(R u96 Z1241 96),(R Z7035 u70 70),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2230,Z7598,Z2230,Z2230⟩,Z3337,(R Z5978 u68 68)⟩⟩,⟨⟨⟨(R (R (R Z321 u3 3) u5 5) u135 135),(R Z6372 u82 82),(R (R (R Z321 u3 3) u5 5) u135 135),(R (R (R Z321 u3 3) u5 5) u135 135)⟩,⟨(R u32 Z1522 32),(R (R Z7204 u74 74) u82 82),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u112 Z2432 112),Z4769⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z6700,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨Z1796,Z7336,Z1796,Z1796⟩,(R (R (R Z2813 u51 51) u53 53) u183 183),Z5106⟩,⟨⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R Z6909 u70 70) u74 74),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z2029,(R Z7490 u82 82),Z2029,Z2029⟩,Z3105,Z5597⟩,⟨⟨Z1309,Z7067,Z1309,Z1309⟩,⟨(R u112 Z2279 112),Z7636,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3618,(R Z6066 u70 70)⟩⟩,⟨⟨⟨(R (R Z405 u68 68) u70 70),Z6436,(R (R Z405 u68 68) u70 70),(R (R Z405 u68 68) u70 70)⟩,⟨(R u96 Z1560 96),(R Z7235 u74 74),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u112 Z2480 112),Z4831⟩,⟨⟨Z740,(R Z6776 u68 68),Z740,Z740⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),Z7380,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,(R u123 (R u113 Z2921 113) 123),Z5186⟩,⟨⟨Z1149,(R (R Z6955 u70 70) u82 82),Z1149,Z1149⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R Z7515 u82 82),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,Z3153,Z5726⟩,⟨⟨Z1374,Z7095,Z1374,Z1374⟩,⟨Z2314,Z7682,Z2314,Z2314⟩,Z3758,Z6134⟩⟩,⟨⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z6498,(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1606 96),(R Z7275 u74 74),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u116 (R (R Z2677 u114 114) u115 115) 116),Z4900⟩,⟨⟨Z777,(R Z6817 u68 68),Z777,Z777⟩,⟨(R u118 Z1958 118),Z7414,(R u118 Z1958 118),(R u118 Z1958 118)⟩,Z2965,Z5266⟩,⟨⟨Z1193,(R Z6985 u70 70),Z1193,Z1193⟩,⟨(R u98 Z2170 98),(R Z7561 u82 82),(R u98 Z2170 98),(R u98 Z2170 98)⟩,(R u123 Z3248 123),Z5830⟩,⟨⟨(R u32 Z1432 32),Z7120,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2346,Z7729,Z2346,Z2346⟩,Z3864,Z6234⟩⟩⟩,⟨⟨⟨⟨Z261,Z6334,Z261,Z261⟩,⟨Z1509,(R Z7176 u74 74),Z1509,Z1509⟩,(R u48 Z2402 48),Z4753⟩,⟨⟨Z622,Z6614,Z622,Z622⟩,⟨(R u96 Z1658 96),(R Z7317 u82 82),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u118 Z2780 118),Z5065⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R Z6868 u68 68),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z2015,Z7457,Z2015,Z2015⟩,(R u123 (R Z3049 u115 115) 123),Z5487⟩,⟨⟨Z1254,(R Z7041 u74 74),Z1254,Z1254⟩,⟨Z2237,Z7605,Z2237,Z2237⟩,Z3437,(R Z6001 u68 68)⟩⟩,⟨⟨⟨Z346,(R Z6385 u82 82),Z346,Z346⟩,⟨(R u32 Z1532 32),(R (R Z7211 u74 74) u82 82),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u112 Z2436 112),Z4779⟩,⟨⟨Z678,(R Z6739 u68 68),Z678,Z678⟩,⟨Z1818,Z7345,Z1818,Z1818⟩,Z2833,Z5139⟩,⟨⟨Z1083,(R Z6928 u70 70),Z1083,Z1083⟩,⟨(R u48 Z2045 48),(R Z7497 u82 82),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3121,Z5627⟩,⟨⟨Z1317,Z7071,Z1317,Z1317⟩,⟨(R u112 Z2287 112),Z7652,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3672,(R Z6074 u70 70)⟩⟩,⟨⟨⟨(R (R (R Z480 u2 2) u9 9) u138 138),Z6448,(R (R (R Z480 u2 2) u9 9) u138 138),(R (R (R Z480 u2 2) u9 9) u138 138)⟩,⟨(R u32 Z1577 32),(R Z7241 u74 74),(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R u112 Z2484 112),Z4853⟩,⟨⟨Z747,(R Z6790 u68 68),Z747,Z747⟩,⟨(R (R Z1920 u69 69) u97 97),Z7396,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,(R u123 (R u113 Z2930 113) 123),Z5213⟩,⟨⟨Z1162,(R Z6963 u70 70),Z1162,Z1162⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z7531 u82 82),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,(R Z3179 u54 54),Z5733⟩,⟨⟨(R u123 Z1395 123),Z7100,(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨Z2328,Z7698,Z2328,Z2328⟩,Z3762,Z6154⟩⟩,⟨⟨⟨(R (R Z559 u67 67) u73 73),Z6520,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u32 Z1642 32),(R Z7291 u74 74),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u118 (R u113 Z2713 113) 118),Z4910⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6825 u68 68),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1978,Z7420,Z1978,Z1978⟩,Z2979,Z5287⟩,⟨⟨Z1198,(R Z7002 u70 70),Z1198,Z1198⟩,⟨Z2189,Z7569,Z2189,Z2189⟩,Z3264,Z5864⟩,⟨⟨(R u96 Z1450 96),Z7127,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2351 48),Z7775,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3878,Z6262⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u134 134),(R Z6357 u82 82),(R (R (R Z268 u2 2) u5 5) u134 134),(R (R (R Z268 u2 2) u5 5) u134 134)⟩,⟨Z1513,(R Z7189 u74 74),Z1513,Z1513⟩,(R u48 Z2407 48),Z4757⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u141 141),Z6638,(R (R (R Z640 u5 5) u9 9) u141 141),(R (R (R Z640 u5 5) u9 9) u141 141)⟩,⟨(R u98 (R u66 Z1756 66) 98),Z7324,(R u98 (R u66 Z1756 66) 98),(R u98 (R u66 Z1756 66) 98)⟩,(R u118 (R Z2785 u114 114) 118),Z5071⟩,⟨⟨Z992,(R (R Z6884 u70 70) u74 74),Z992,Z992⟩,⟨Z2019,Z7467,Z2019,Z2019⟩,(R Z3075 u59 59),Z5540⟩,⟨⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R Z7046 u74 74),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u48 Z2249 48),Z7614,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3462,(R (R Z6034 u70 70) u74 74)⟩⟩,⟨⟨⟨(R Z350 u69 69),(R Z6398 u82 82),(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u96 Z1546 96),(R Z7218 u74 74),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u112 Z2472 112),Z4804⟩,⟨⟨Z697,(R Z6747 u68 68),Z697,Z697⟩,⟨(R u98 Z1845 98),Z7352,(R u98 Z1845 98),(R u98 Z1845 98)⟩,(R Z2838 u115 115),Z5146⟩,⟨⟨(R (R Z1094 u69 69) u81 81),(R Z6935 u70 70),(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨(R u112 Z2061 112),(R Z7503 u82 82),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R (R (R Z3131 u53 53) u57 57) u189 189),Z5658⟩,⟨⟨(R (R Z1354 u74 74) u82 82),(R Z7083 u82 82),(R (R Z1354 u74 74) u82 82),(R (R Z1354 u74 74) u82 82)⟩,⟨Z2304,Z7659,Z2304,Z2304⟩,Z3710,(R Z6098 u70 70)⟩⟩,⟨⟨⟨Z512,Z6460,Z512,Z512⟩,⟨(R u32 Z1582 32),(R Z7261 u74 74),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115),Z4868⟩,⟨⟨Z763,(R (R Z6798 u68 68) u82 82),Z763,Z763⟩,⟨Z1928,(R Z7402 u82 82),Z1928,Z1928⟩,(R u113 Z2937 113),Z5230⟩,⟨⟨Z1177,(R Z6971 u70 70),Z1177,Z1177⟩,⟨Z2136,(R Z7538 u82 82),Z2136,Z2136⟩,(R u118 Z3201 118),Z5746⟩,⟨⟨(R u123 Z1402 123),Z7107,(R u123 Z1402 123),(R u123 Z1402 123)⟩,⟨Z2338,Z7705,Z2338,Z2338⟩,Z3827,(R Z6182 u74 74)⟩⟩,⟨⟨⟨(R (R Z564 u67 67) u73 73),Z6572,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1646 96),Z7298,(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u113 Z2720 113),Z4926⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6831 u68 68),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1989,Z7426,Z1989,Z1989⟩,(R Z2996 u114 114),Z5306⟩,⟨⟨(R u32 Z1212 32),(R Z7009 u70 70),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R Z2212 u59 59),Z7577,(R Z2212 u59 59),(R Z2212 u59 59)⟩,(R u48 (R u32 Z3284 32) 48),Z5872⟩,⟨⟨(R u96 Z1458 96),Z7144,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2363 48),Z7791,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3885,Z6282⟩⟩⟩,⟨⟨⟨⟨Z308,(R Z6366 u82 82),Z308,Z308⟩,⟨Z1517,(R Z7199 u74 74),Z1517,Z1517⟩,(R u112 Z2428 112),Z4762⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z6643,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R (R (R Z1787 u3 3) u33 33) u163 163),Z7331,(R (R (R Z1787 u3 3) u33 33) u163 163),(R (R (R Z1787 u3 3) u33 33) u163 163)⟩,Z2796,Z5094⟩,⟨⟨(R u116 Z1024 116),(R Z6892 u70 70),(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z2025,Z7483,Z2025,Z2025⟩,(R u123 (R u116 Z3086 116) 123),Z5561⟩,⟨⟨(R (R Z1304 u73 73) u81 81),(R Z7054 u82 82),(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R u48 Z2261 48),Z7629,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3614,(R Z6050 u70 70)⟩⟩,⟨⟨⟨Z356,Z6414,Z356,Z356⟩,⟨(R u96 Z1556 96),(R Z7229 u74 74),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u112 Z2476 112),Z4812⟩,⟨⟨Z724,(R (R Z6757 u68 68) u74 74),Z724,Z724⟩,⟨(R u116 Z1852 116),Z7373,(R u116 Z1852 116),(R u116 Z1852 116)⟩,(R (R Z2866 u52 52) u54 54),Z5173⟩,⟨⟨(R u118 Z1125 118),(R (R Z6948 u70 70) u82 82),(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨(R u112 Z2071 112),(R Z7509 u82 82),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3145,Z5706⟩,⟨⟨(R (R Z1358 u74 74) u82 82),(R Z7088 u82 82),(R (R Z1358 u74 74) u82 82),(R (R Z1358 u74 74) u82 82)⟩,⟨Z2310,Z7666,Z2310,Z2310⟩,Z3719,(R Z6114 u82 82)⟩⟩,⟨⟨⟨Z531,Z6467,Z531,Z531⟩,⟨(R u96 Z1602 96),(R Z7268 u74 74),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u116 Z2672 116),Z4878⟩,⟨⟨Z771,(R (R Z6805 u68 68) u82 82),Z771,Z771⟩,⟨(R u98 Z1951 98),(R Z7408 u82 82),(R u98 Z1951 98),(R u98 Z1951 98)⟩,Z2958,Z5262⟩,⟨⟨Z1187,(R Z6979 u70 70),Z1187,Z1187⟩,⟨(R Z2157 u34 34),(R Z7545 u82 82),(R Z2157 u34 34),(R Z2157 u34 34)⟩,Z3225,Z5824⟩,⟨⟨Z1407,Z7114,Z1407,Z1407⟩,⟨Z2342,Z7714,Z2342,Z2342⟩,Z3860,(R Z6198 u74 74)⟩⟩,⟨⟨⟨Z569,Z6588,Z569,Z569⟩,⟨(R u96 Z1650 96),Z7306,(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u118 Z2762 118),Z4961⟩,⟨⟨(R (R (R Z904 u2 2) u17 17) u146 146),(R Z6852 u68 68),(R (R (R Z904 u2 2) u17 17) u146 146),(R (R (R Z904 u2 2) u17 17) u146 146)⟩,⟨Z1993,Z7433,Z1993,Z1993⟩,(R u123 Z3032 123),Z5423⟩,⟨⟨(R u96 Z1229 96),(R Z7019 u70 70),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2224,Z7584,Z2224,Z2224⟩,(R u112 (R u96 Z3310 96) 112),(R Z5958 u68 68)⟩,⟨⟨Z1476,Z7151,Z1476,Z1476⟩,⟨(R u112 Z2377 112),Z7800,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z4738,Z6298⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u132 132),Z6320,(R (R (R Z163 u2 2) u3 3) u132 132),(R (R (R Z163 u2 2) u3 3) u132 132)⟩,⟨Z1486,Z7169,Z1486,Z1486⟩,⟨(R u112 Z2388 112),Z7827,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z4746⟩,⟨⟨(R (R Z617 u68 68) u74 74),Z6600,(R (R Z617 u68 68) u74 74),(R (R Z617 u68 68) u74 74)⟩,⟨(R u96 Z1655 96),(R Z7312 u82 82),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u118 Z2774 118),Z5058⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R Z6862 u68 68),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z2007,Z7441,Z2007,Z2007⟩,(R u123 Z3044 123),Z5473⟩,⟨⟨(R u96 Z1244 96),(R Z7038 u74 74),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u123 Z2231 123),Z7601,(R u123 Z2231 123),(R u123 Z2231 123)⟩,Z3339,(R Z5981 u68 68)⟩⟩,⟨⟨⟨(R (R (R Z322 u3 3) u5 5) u135 135),(R Z6373 u82 82),(R (R (R Z322 u3 3) u5 5) u135 135),(R (R (R Z322 u3 3) u5 5) u135 135)⟩,⟨(R u32 Z1523 32),(R (R Z7206 u74 74) u82 82),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u112 Z2433 112),Z4773⟩,⟨⟨Z671,Z6706,Z671,Z671⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z7339,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,Z2815,Z5107⟩,⟨⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R Z6919 u70 70),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R u48 Z2032 48),(R Z7492 u82 82),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3108,Z5601⟩,⟨⟨Z1312,(R Z7068 u82 82),Z1312,Z1312⟩,⟨(R u112 Z2280 112),Z7639,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3619,(R Z6068 u70 70)⟩⟩,⟨⟨⟨Z471,Z6445,Z471,Z471⟩,⟨(R u96 Z1561 96),(R Z7237 u74 74),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u112 Z2481 112),Z4833⟩,⟨⟨Z741,(R (R Z6779 u68 68) u82 82),Z741,Z741⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),Z7382,(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,(R u113 Z2924 113),Z5189⟩,⟨⟨Z1159,(R (R Z6958 u70 70) u82 82),Z1159,Z1159⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R Z7518 u82 82),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,Z3156,Z5727⟩,⟨⟨Z1389,Z7096,Z1389,Z1389⟩,⟨Z2315,Z7684,Z2315,Z2315⟩,Z3759,Z6138⟩⟩,⟨⟨⟨Z545,Z6502,Z545,Z545⟩,⟨(R u96 Z1607 96),(R Z7277 u74 74),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u116 (R (R Z2678 u114 114) u115 115) 116),Z4903⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6820 u68 68),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u118 (R u98 Z1962 98) 118),Z7415,(R u118 (R u98 Z1962 98) 118),(R u118 (R u98 Z1962 98) 118)⟩,(R u50 Z2966 50),Z5267⟩,⟨⟨Z1195,(R Z6988 u70 70),Z1195,Z1195⟩,⟨(R u98 Z2176 98),(R Z7563 u82 82),(R u98 Z2176 98),(R u98 Z2176 98)⟩,(R u123 Z3254 123),Z5831⟩,⟨⟨(R u96 Z1440 96),Z7121,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2347,Z7731,Z2347,Z2347⟩,Z3874,(R Z6238 u82 82)⟩⟩⟩,⟨⟨⟨⟨Z262,Z6338,Z262,Z262⟩,⟨Z1510,(R Z7185 u74 74),Z1510,Z1510⟩,(R u48 Z2404 48),Z4754⟩,⟨⟨Z628,Z6616,Z628,Z628⟩,⟨(R u98 Z1749 98),(R Z7319 u82 82),(R u98 Z1749 98),(R u98 Z1749 98)⟩,(R u118 (R Z2781 u114 114) 118),Z5068⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R Z6878 u68 68),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z2016,Z7458,Z2016,Z2016⟩,(R u123 (R Z3050 u115 115) 123),Z5501⟩,⟨⟨Z1255,(R Z7042 u74 74),Z1255,Z1255⟩,⟨(R u48 Z2243 48),Z7608,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3452,(R Z6002 u68 68)⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R Z6387 u82 82),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u32 Z1533 32),(R (R Z7212 u74 74) u82 82),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u112 Z2437 112),Z4790⟩,⟨⟨Z680,(R Z6741 u68 68),Z680,Z680⟩,⟨Z1825,Z7346,Z1825,Z1825⟩,(R Z2834 u115 115),Z5143⟩,⟨⟨(R (R Z1089 u69 69) u81 81),(R (R Z6932 u70 70) u82 82),(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨(R u48 Z2047 48),(R Z7498 u82 82),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R (R (R Z3126 u53 53) u57 57) u189 189),Z5631⟩,⟨⟨Z1327,Z7079,Z1327,Z1327⟩,⟨Z2295,Z7653,Z2295,Z2295⟩,Z3675,(R Z6076 u70 70)⟩⟩,⟨⟨⟨(R (R (R Z481 u2 2) u9 9) u138 138),Z6450,(R (R (R Z481 u2 2) u9 9) u138 138),(R (R (R Z481 u2 2) u9 9) u138 138)⟩,⟨(R u32 Z1578 32),(R Z7247 u74 74),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u112 Z2485 112),Z4854⟩,⟨⟨Z748,(R Z6792 u68 68),Z748,Z748⟩,⟨(R (R Z1922 u69 69) u97 97),(R Z7398 u82 82),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,(R u123 (R u113 Z2933 113) 123),Z5214⟩,⟨⟨Z1164,(R Z6964 u70 70),Z1164,Z1164⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z7532 u82 82),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,(R Z3180 u54 54),Z5743⟩,⟨⟨(R u123 Z1396 123),Z7103,(R u123 Z1396 123),(R u123 Z1396 123)⟩,⟨Z2330,Z7701,Z2330,Z2330⟩,Z3763,Z6156⟩⟩,⟨⟨⟨(R (R Z560 u67 67) u73 73),Z6522,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u96 Z1643 96),(R Z7293 u82 82),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u118 (R u113 Z2714 113) 118),Z4912⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6826 u68 68),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1980,Z7422,Z1980,Z1980⟩,Z2991,Z5303⟩,⟨⟨Z1199,(R Z7005 u70 70),Z1199,Z1199⟩,⟨Z2191,Z7570,Z2191,Z2191⟩,(R u48 (R u32 Z3274 32) 48),Z5868⟩,⟨⟨(R u96 Z1451 96),Z7138,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2352 48),Z7778,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3880,Z6266⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z269 u2 2) u5 5) u134 134),(R Z6358 u82 82),(R (R (R Z269 u2 2) u5 5) u134 134),(R (R (R Z269 u2 2) u5 5) u134 134)⟩,⟨Z1514,(R Z7190 u74 74),Z1514,Z1514⟩,(R u48 Z2409 48),Z4759⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z6640,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z7325,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,(R u118 (R Z2786 u114 114) 118),Z5072⟩,⟨⟨Z995,(R Z6886 u70 70),Z995,Z995⟩,⟨Z2021,Z7470,Z2021,Z2021⟩,(R (R Z3077 u52 52) u59 59),Z5541⟩,⟨⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R Z7049 u74 74),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u48 Z2253 48),Z7615,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3465,(R Z6038 u70 70)⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),(R Z6400 u82 82),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1547 96),(R Z7219 u74 74),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u112 Z2473 112),Z4805⟩,⟨⟨Z707,(R (R (R Z6750 u68 68) u74 74) u82 82),Z707,Z707⟩,⟨(R u98 Z1846 98),Z7366,(R u98 Z1846 98),(R u98 Z1846 98)⟩,(R Z2839 u115 115),Z5147⟩,⟨⟨Z1095,(R Z6943 u70 70),Z1095,Z1095⟩,⟨(R u112 Z2064 112),(R Z7504 u82 82),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3132,Z5662⟩,⟨⟨(R Z1355 u82 82),(R Z7084 u82 82),(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨Z2305,Z7660,Z2305,Z2305⟩,Z3712,(R Z6102 u74 74)⟩⟩,⟨⟨⟨Z518,Z6462,Z518,Z518⟩,⟨(R u96 Z1599 96),(R Z7262 u74 74),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u50 (R u49 Z2531 49) 50),Z4870⟩,⟨⟨Z765,(R (R Z6799 u68 68) u82 82),Z765,Z765⟩,⟨Z1933,(R Z7403 u82 82),Z1933,Z1933⟩,(R u113 Z2939 113),Z5239⟩,⟨⟨Z1180,(R Z6973 u70 70),Z1180,Z1180⟩,⟨Z2140,(R Z7539 u82 82),Z2140,Z2140⟩,(R u118 Z3202 118),Z5788⟩,⟨⟨Z1403,Z7109,Z1403,Z1403⟩,⟨Z2339,Z7708,Z2339,Z2339⟩,Z3829,(R Z6184 u74 74)⟩⟩,⟨⟨⟨Z565,Z6574,Z565,Z565⟩,⟨(R u96 Z1647 96),Z7299,(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u113 Z2724 113),Z4929⟩,⟨⟨(R u50 Z896 50),(R Z6832 u68 68),(R u50 Z896 50),(R u50 Z896 50)⟩,⟨Z1990,Z7427,Z1990,Z1990⟩,(R Z2997 u114 114),Z5309⟩,⟨⟨(R u32 Z1215 32),(R Z7013 u70 70),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2214 u59 59),Z7579,(R Z2214 u59 59),(R Z2214 u59 59)⟩,(R u112 (R u96 Z3300 96) 112),(R Z5879 u70 70)⟩,⟨⟨Z1466,Z7145,Z1466,Z1466⟩,⟨(R u48 Z2364 48),Z7793,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3886,Z6290⟩⟩⟩,⟨⟨⟨⟨Z309,(R Z6367 u82 82),Z309,Z309⟩,⟨Z1518,(R Z7201 u74 74),Z1518,Z1518⟩,(R u112 Z2429 112),Z4763⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z6650,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),Z7332,(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,Z2797,Z5097⟩,⟨⟨(R (R Z1036 u68 68) u82 82),(R Z6897 u70 70),(R (R Z1036 u68 68) u82 82),(R (R Z1036 u68 68) u82 82)⟩,⟨Z2026,Z7485,Z2026,Z2026⟩,(R u123 (R u116 Z3087 116) 123),Z5579⟩,⟨⟨(R (R Z1305 u73 73) u81 81),Z7055,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R u112 Z2269 112),Z7631,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3615,(R Z6053 u70 70)⟩⟩,⟨⟨⟨Z359,Z6418,Z359,Z359⟩,⟨(R u96 Z1557 96),(R Z7230 u74 74),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u112 Z2477 112),Z4817⟩,⟨⟨Z735,(R (R Z6761 u68 68) u74 74),Z735,Z735⟩,⟨(R u116 (R u98 Z1856 98) 116),Z7374,(R u116 (R u98 Z1856 98) 116),(R u116 (R u98 Z1856 98) 116)⟩,(R u118 (R u116 Z2867 116) 118),Z5183⟩,⟨⟨(R u118 Z1130 118),(R (R Z6950 u70 70) u82 82),(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨(R u112 Z2076 112),(R Z7511 u82 82),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3146,Z5707⟩,⟨⟨(R (R Z1359 u74 74) u82 82),(R Z7091 u82 82),(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨Z2311,Z7669,Z2311,Z2311⟩,Z3721,Z6118⟩⟩,⟨⟨⟨(R (R (R Z533 u3 3) u9 9) u139 139),Z6478,(R (R (R Z533 u3 3) u9 9) u139 139),(R (R (R Z533 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1603 96),(R Z7269 u74 74),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u116 Z2673 116),Z4884⟩,⟨⟨Z773,(R Z6809 u68 68),Z773,Z773⟩,⟨(R u118 Z1953 118),(R Z7410 u82 82),(R u118 Z1953 118),(R u118 Z1953 118)⟩,Z2959,Z5263⟩,⟨⟨Z1188,(R Z6981 u70 70),Z1188,Z1188⟩,⟨(R Z2162 u34 34),(R Z7548 u82 82),(R Z2162 u34 34),(R Z2162 u34 34)⟩,Z3226,Z5826⟩,⟨⟨(R u32 Z1419 32),Z7115,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2343,Z7715,Z2343,Z2343⟩,Z3861,(R Z6202 u74 74)⟩⟩,⟨⟨⟨Z588,Z6589,Z588,Z588⟩,⟨(R u96 Z1651 96),(R Z7307 u82 82),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u118 Z2763 118),Z5001⟩,⟨⟨Z936,(R Z6853 u68 68),Z936,Z936⟩,⟨Z1996,Z7435,Z1996,Z1996⟩,(R u123 Z3035 123),Z5427⟩,⟨⟨(R u96 Z1232 96),(R Z7021 u70 70),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u123 Z2225 123),Z7585,(R u123 Z2225 123),(R u123 Z2225 123)⟩,Z3331,(R Z5959 u68 68)⟩,⟨⟨Z1477,Z7154,Z1477,Z1477⟩,⟨(R u112 Z2378 112),Z7802,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z4740,Z6302⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20902 ok20902)
