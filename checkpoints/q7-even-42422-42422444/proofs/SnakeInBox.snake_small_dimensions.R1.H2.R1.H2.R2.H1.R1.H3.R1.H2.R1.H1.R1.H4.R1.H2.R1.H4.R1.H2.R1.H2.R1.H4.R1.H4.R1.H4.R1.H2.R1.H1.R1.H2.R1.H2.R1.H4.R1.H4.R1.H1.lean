import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1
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
private def s39157 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 3342661) (lf 9224471006431507546150) (lf 1204357)) (node (lf 12684992653) (lf 9297969753449839362088) (lf 12684992653) (lf 12684992653)) (node (lf 5302231115) (lf 747687708901818404) (lf 5302231115) (lf 5302231115)) (node (lf 15906676901) (lf 1107963581577723918) (lf 15906676901) (lf 15906676901))) (node (node (lf 1171471) (lf 3342715) (lf 9076861044835752968266) (lf 1171471)) (node (lf 64324987297813) (lf 9150503894947532996662) (lf 64324987297813) (lf 64324987297813)) (node (lf 7583965261) (lf 945864784204152902) (lf 7583965261) (lf 7583965261)) (node (lf 16309182643) (lf 9076897040647423164430) (lf 16309182643) (lf 16309182643))) (node (node (lf 118209782210711) (lf 7379535378184181071888) (lf 118209782210711) (lf 118209782210711)) (node (lf 16711622809) (lf 141301337702433) (lf 16711622809) (lf 16711622809)) (node (lf 135804250415255) (lf 7231862342004387381256) (lf 135804250415255) (lf 135804250415255)) (node (lf 139105067229403) (lf 1108015258624950292) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 1319071) (lf 7379409283991684235292) (lf 1319071) (lf 1319071)) (node (lf 1564849) (lf 1157532865903755278) (lf 1564849) (lf 1564849)) (node (lf 8389369885) (lf 7305586270103599759372) (lf 8389369885) (lf 8389369885)) (node (lf 3277077) (lf 7305712384087305895972) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1188989885655154697) (lf 3195219) (lf 8707773027779420438578) (lf 1188989885655154697)) (node (lf 1564847) (lf 7896125292435443646508) (lf 1564847) (lf 1564847)) (node (lf 59929625468997) (lf 801732003941990438) (lf 59929625468997) (lf 59929625468997)) (node (lf 136355549839528) (lf 7305649321597894688782) (lf 136355549839528) (lf 136355549839528))) (node (node (lf 1187857) (lf 1116999921246863400) (lf 1187857) (lf 1187857)) (node (lf 31339772796951) (lf 9298077849736501100602) (lf 31339772796951) (lf 31339772796951)) (node (lf 185823505580115) (lf 1157560357721391178) (lf 185823505580115) (lf 185823505580115)) (node (lf 136905641074869) (lf 882795691481792532) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 828750302635278472) (lf 7379400274593406222360) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 16845856947) (lf 891801246032773128) (lf 16845856947) (lf 16845856947)) (node (lf 5973401625) (lf 7748434226463977652232) (lf 5973401625) (lf 5973401625)) (node (lf 114852675792886373586534460) (lf 7231871356900223533078) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 125906229502117) (lf 7379517370382741323804) (lf 125906229502117) (lf 125906229502117)) (node (lf 1663171) (lf 1157562552718147598) (lf 1663171) (lf 1663171)) (node (lf 8523604055) (lf 7453232280287582666764) (lf 8523604055) (lf 8523604055)) (node (lf 3522845) (lf 9076689887159191650340) (lf 3522845) (lf 3522845)))) (node (node (node (lf 900812294652502148) (lf 3440993) (lf 9002902928456405270596) (lf 900812294652502148)) (node (lf 11879702701) (lf 7600878309163263246382) (lf 11879702701) (lf 11879702701)) (node (lf 130305886822541) (lf 1157562554328760358) (lf 130305886822541) (lf 130305886822541)) (node (lf 130307497500845) (lf 7231925395697705566222) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7674638256168252833928) (lf 1080980471888609364) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 105015642841255) (lf 9371909871923351961676) (lf 105015642841255) (lf 105015642841255)) (node (lf 64327135158293) (lf 1157560360539963508) (lf 64327135158293) (lf 64327135158293)) (node (lf 8523800663) (lf 1125991174495322132) (lf 8523800663) (lf 8523800663))) (node (node (lf 119857371906194) (lf 7379472332187444281368) (lf 119857371906194) (lf 119857371906194)) (node (lf 12685058205) (lf 1157507577001721868) (lf 12685058205) (lf 12685058205)) (node (lf 1794139) (lf 9002920909869565952008) (lf 1794139) (lf 1794139)) (node (lf 17114783967) (lf 7305793441184017317910) (lf 17114783967) (lf 17114783967))) (node (node (lf 22542605918217) (lf 9372062967922403770396) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412670170696942895236) (lf 141300800765972) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 778333) (lf 7748515293456293724172) (lf 778333) (lf 778333)) (node (lf 3326247) (lf 7453286337776762372134) (lf 3326247) (lf 3326247)))) (node (node (node (lf 42334217805837) (lf 3309941) (lf 9076707920249398837318) (lf 42334217805837)) (node (lf 102816619602099) (lf 7896161325630509187124) (lf 102816619602099) (lf 102816619602099)) (node (lf 14027448519) (lf 1157562555134066738) (lf 14027448519) (lf 14027448519)) (node (lf 1657395039200706608) (lf 7748524301755060109326) (lf 1657395039200706608) (lf 1657395039200706608))) (node (node (lf 30238650343447) (lf 6715326490739862650896) (lf 30238650343447) (lf 30238650343447)) (node (lf 3825655861) (lf 9372062998708729348180) (lf 3825655861) (lf 3825655861)) (node (lf 1098999269854716100) (lf 8707502788712033533960) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 13872528070710125068344) (lf 909835981346619412) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 52228882882575) (lf 7822320290746845429784) (lf 52228882882575) (lf 52228882882575)) (node (lf 12819292335) (lf 1157554856002420748) (lf 12819292335) (lf 12819292335)) (node (lf 14967070931) (lf 9002650696090946486284) (lf 14967070931) (lf 14967070931)) (node (lf 3416479) (lf 9224281846451064619030) (lf 3416479) (lf 3416479))) (node (node (lf 12483674284) (lf 9150404802561591132190) (lf 12483674284) (lf 12483674284)) (node (lf 12101460473106039095304) (lf 1157522970835828758) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1777873) (lf 8707809035685718540300) (lf 1777873) (lf 1777873)) (node (lf 3424565) (lf 9002902911963730853926) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 9463472261) (lf 3457353) (lf 7748515314347014651954) (lf 9463472261)) (node (lf 130303739076749) (lf 7822320299542938452008) (lf 130303739076749) (lf 130303739076749)) (node (lf 981897982156300482) (lf 1157532867380150308) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 974919) (lf 6567716508253387145230) (lf 974919) (lf 974919))) (node (node (lf 25840603766799) (lf 3473789) (lf 9003074072938827055186) (lf 25840603766799)) (node (lf 101716973740197) (lf 7896161326730020814902) (lf 101716973740197) (lf 101716973740197)) (node (lf 7583965201) (lf 1098987171535028294) (lf 7583965201) (lf 7583965201)) (node (lf 68727597867061) (lf 747680004065902612) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 963870386419851410) (lf 9150485859658302554128) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1414197357364871227) (lf 725156514947497992) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 135804116164759) (lf 9076536749378697986056) (lf 135804116164759) (lf 135804116164759)) (node (lf 1144052860663513306) (lf 1126035154961088532) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 1351717) (lf 6641602571436743295004) (lf 1351717) (lf 1351717)) (node (lf 1548465) (lf 909815644944941070) (lf 1548465) (lf 1548465)) (node (lf 14832853149) (lf 9002686724887965515788) (lf 14832853149) (lf 14832853149)) (node (lf 3211543) (lf 9076599815166644076580) (lf 3211543) (lf 3211543)))) (node (node (node (lf 92918464454789) (lf 3342675) (lf 8707809056576439468082) (lf 92918464454789)) (node (lf 11745419407) (lf 9371864818334892130348) (lf 11745419407) (lf 11745419407)) (node (lf 114912724082885) (lf 891803996489564198) (lf 114912724082885) (lf 114912724082885)) (node (lf 1117024664285675688) (lf 9002749776382260445198) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 44531361882121) (lf 963877534721294388) (lf 44531361882121) (lf 44531361882121)) (node (lf 30239992635415) (lf 9372026955618059157562) (lf 30239992635415) (lf 30239992635415)) (node (lf 118211795902611) (lf 1157554860700041298) (lf 118211795902611) (lf 118211795902611)) (node (lf 9298276040563618513076) (lf 1062939679260966932) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 972878685320454280) (lf 6198817661073102192664) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 8389107771) (lf 1157540562082611208) (lf 8389107771) (lf 8389107771)) (node (lf 5973286937) (lf 8707745983091911983112) (lf 5973286937) (lf 5973286937)) (node (lf 9445872513900345131228) (lf 8707610882799672016918) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1026919682631049348) (lf 7527172387765978988572) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1459212463857270853) (lf 141298250317844) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 8523603999) (lf 9076545758776975998988) (lf 8523603999) (lf 8523603999)) (node (lf 3473695) (lf 9002920925262728740900) (lf 3473695) (lf 3473695)))) (node (node (node (lf 614415) (lf 3309933) (lf 9002920942854914785348) (lf 614415)) (node (lf 11879686313) (lf 7822239241346715402292) (lf 11879686313) (lf 11879686313)) (node (lf 8707800064226900869260) (lf 1157533967831318578) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1080994217999302828) (lf 8707664921597154050062) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1466515) (lf 5829855753602429288464) (lf 1466515) (lf 1466515)) (node (lf 135801968418967) (lf 9150666036628746534988) (lf 135801968418967) (lf 135801968418967)) (node (lf 102762974726248130400632852) (lf 6567671468958578475016) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140204310421719) (lf 945853783786012692) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1286173) (lf 6715425574329711493144) (lf 1286173) (lf 1286173)) (node (lf 16980091037) (lf 1157516373094875148) (lf 16980091037) (lf 16980091037)) (node (lf 67626341195859) (lf 9224317867551502254088) (lf 67626341195859) (lf 67626341195859)) (node (lf 2105473) (lf 9002893895968383074326) (lf 2105473) (lf 2105473))) (node (node (lf 92919941079177) (lf 7895963155152276619294) (lf 92919941079177) (lf 92919941079177)) (node (lf 5839069255) (lf 141303082745876) (lf 5839069255) (lf 5839069255)) (node (lf 1056861) (lf 9224254819355742208012) (lf 1056861) (lf 1056861)) (node (lf 3522857) (lf 9076599816266155704358) (lf 3522857) (lf 3522857)))) (node (node (node (lf 112710479126669) (lf 3408249) (lf 9076743949046417866822) (lf 112710479126669)) (node (lf 837769598330101906) (lf 9150548929844295155764) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 113813078204559) (lf 945863684692525124) (lf 113813078204559) (lf 113813078204559)) (node (lf 1974481) (lf 9224263827654508593166) (lf 1974481) (lf 1974481))) (node (node (lf 1252030385236410391) (lf 7379454313390888255504) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 3825541145) (lf 9298276023513268551766) (lf 3825541145) (lf 3825541145)) (node (lf 65426915254295) (lf 738665108095533064) (lf 65426915254295) (lf 65426915254295)) (node (lf 16712130745) (lf 1107994367903711252) (lf 16712130745) (lf 16712130745))) (node (node (lf 86441664369572614550765582) (lf 7822338305145354944536) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 17114325167) (lf 1125988426924900364) (lf 17114325167) (lf 17114325167)) (node (lf 14698569931) (lf 882782497342128140) (lf 14698569931) (lf 14698569931)) (node (lf 3547567) (lf 9003074039953478221846) (lf 3547567) (lf 3547567))) (node (node (lf 1417261) (lf 9298077834343338311710) (lf 1417261) (lf 1417261)) (node (lf 13490512069) (lf 1157533965952270358) (lf 13490512069) (lf 13490512069)) (node (lf 1712289) (lf 9003074034455920082956) (lf 1712289) (lf 1712289)) (node (lf 3350935) (lf 8707773021182350671910) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 13221601413) (lf 3244363) (lf 9224254840246463135794) (lf 13221601413)) (node (lf 11879702695) (lf 9372026945722454507560) (lf 11879702695) (lf 11879702695)) (node (lf 1679437) (lf 1157536165915082788) (lf 1679437) (lf 1679437)) (node (lf 16175112393) (lf 7748308128972945932302) (lf 16175112393) (lf 16175112393))) (node (node (lf 5301985295) (lf 3506559) (lf 9224480037820018114642) (lf 5301985295)) (node (lf 846777897163571364) (lf 9371909859828724056118) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14027432137) (lf 1126008769299300422) (lf 14027432137) (lf 14027432137)) (node (lf 1675407239156768820) (lf 909809593067159572) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 48929945346069) (lf 7896125277042280857616) (lf 48929945346069) (lf 48929945346069)) (node (lf 16845873339) (lf 141296371138568) (lf 16845873339) (lf 16845873339)) (node (lf 8191327264458147414166) (lf 7305658325498614562824) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1135045111048782010) (lf 7305649325995941199894) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 160531650773029) (lf 9371720694350722990108) (lf 160531650773029) (lf 160531650773029)) (node (lf 1515681) (lf 1062927584633036814) (lf 1515681) (lf 1515681)) (node (lf 16980353229) (lf 7305649320498383061004) (lf 16980353229) (lf 16980353229)) (node (lf 3424537) (lf 7748515306650433257508) (lf 3424537) (lf 3424537)))) (node (node (node (lf 110512261111941) (lf 3391835) (lf 9076861031641613434930) (lf 110512261111941)) (node (lf 3288719377) (lf 9298140892434703007788) (lf 3288719377) (lf 3288719377)) (node (lf 130305886871749) (lf 909818392851595302) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129722466349) (lf 7231871352502177021966) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 82209907429036952849055752) (lf 1135014320561684532) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 93694038668630720082395158) (lf 9372026963314640552008) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8929206034056162730178) (lf 1157560358258262098) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 9298276040562678857908) (lf 801731996492808212) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 12550643859) (lf 7600770210677578252312) (lf 12550643859) (lf 12550643859)) (node (lf 4094009373) (lf 1107974028146950152) (lf 4094009373) (lf 4094009373)) (node (lf 16711885015) (lf 7453376393276635529224) (lf 16711885015) (lf 16711885015)) (node (lf 9445872510601273245884) (lf 7231925400095752077334) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 100617059377319) (lf 7896125283639350624284) (lf 100617059377319) (lf 100617059377319)) (node (lf 117111747322053) (lf 141299189956628) (lf 117111747322053) (lf 117111747322053)) (node (lf 17114587355) (lf 7453286323483111211020) (lf 17114587355) (lf 17114587355)) (node (lf 3195173) (lf 9002956954059747770404) (lf 3195173) (lf 3195173)))) (node (node (node (lf 3020038157) (lf 3441009) (lf 9076743947946906239044) (lf 3020038157)) (node (lf 16174686377) (lf 9297978767246163886132) (lf 16174686377) (lf 16174686377)) (node (lf 1695823) (lf 1157540564901183538) (lf 1695823) (lf 1695823)) (node (lf 16174932143) (lf 7305793436785970806798) (lf 16174932143) (lf 16174932143))) (node (node (lf 46731190542357) (lf 7895891089861657165840) (lf 46731190542357) (lf 46731190542357)) (node (lf 135801968320663) (lf 9372062994310682837068) (lf 135801968320663) (lf 135801968320663)) (node (lf 134704470319301) (lf 639585915219591176) (lf 134704470319301) (lf 134704470319301)) (node (lf 1144050661371822294) (lf 1125997771565187092) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 10478164998020239958028) (lf 7896017195049270280216) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 4228341791) (lf 891801246301208588) (lf 4228341791) (lf 4228341791)) (node (lf 121510733439179) (lf 5534662810227242549260) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056881) (lf 8707754997987748134934) (lf 1056881) (lf 1056881))) (node (node (lf 11342766217) (lf 6715425577628246376478) (lf 11342766217) (lf 11342766217)) (node (lf 113263121064130) (lf 141303753916436) (lf 113263121064130) (lf 113263121064130)) (node (lf 1827033) (lf 9002902897670079692812) (lf 1827033) (lf 1827033)) (node (lf 3457325) (lf 7748515307749944885286) (lf 3457325) (lf 3457325)))) (node (node (node (lf 112711552835717) (lf 3506553) (lf 9224434995226674561094) (lf 112711552835717)) (node (lf 1089973376620322962) (lf 9372062981116543303732) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 14966972615) (lf 1098986072023400516) (lf 14966972615) (lf 14966972615)) (node (lf 16846332147) (lf 9076707889463073259534) (lf 16846332147) (lf 16846332147))) (node (node (lf 87421443301523) (lf 6715398548333900709904) (lf 87421443301523) (lf 87421443301523)) (node (lf 12416639145) (lf 9372026973210245202010) (lf 12416639145) (lf 12416639145)) (node (lf 47834326425623) (lf 909801896485748744) (lf 47834326425623) (lf 47834326425623)) (node (lf 2056315) (lf 1098989367538040852) (lf 2056315) (lf 2056315))) (node (node (lf 14966579343) (lf 7896134288639582126104) (lf 14966579343) (lf 14966579343)) (node (lf 516153) (lf 725162012908371982) (lf 516153) (lf 516153)) (node (lf 1810525) (lf 1062926485121302540) (lf 1810525) (lf 1810525)) (node (lf 3358987) (lf 7305658340891777351716) (lf 3358987) (lf 3358987))) (node (node (lf 11068532865974057410572) (lf 8043744273325080887326) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 119310502125705) (lf 1062938032812687382) (lf 119310502125705) (lf 119310502125705)) (node (lf 1990851) (lf 747675606019375118) (lf 1990851) (lf 1990851)) (node (lf 3473729) (lf 8707809049979369701414) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 22541666230281) (lf 3490125) (lf 9002902918560800620594) (lf 22541666230281)) (node (lf 12819226791) (lf 8855247897879028072492) (lf 12819226791) (lf 12819226791)) (node (lf 42336231399437) (lf 1157554857613033508) (lf 42336231399437) (lf 42336231399437)) (node (lf 15369576617) (lf 9224047654872394416142) (lf 15369576617) (lf 15369576617))) (node (node (lf 95668115996815) (lf 954870333587488792) (lf 95668115996815) (lf 95668115996815)) (node (lf 1098981675319574692) (lf 9372026953419035902006) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1728595) (lf 1157554860163170378) (lf 1728595) (lf 1728595)) (node (lf 136905641320629) (lf 1107967979624251412) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 84628054252200188107194376) (lf 8043744265628499492880) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 16845889723) (lf 747686057956655112) (lf 16845889723) (lf 16845889723)) (node (lf 9076798001593970114710) (lf 9224119709167897591816) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727732084829) (lf 9002749780780306956310) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 95119098552453) (lf 7822230220953321111580) (lf 95119098552453) (lf 95119098552453)) (node (lf 2105505) (lf 1098966829294845966) (lf 2105505) (lf 2105505)) (node (lf 6376087639) (lf 9076536751577721241612) (lf 6376087639) (lf 6376087639)) (node (lf 3391773) (lf 7453376408669798318116) (lf 3391773) (lf 3391773)))) (node (node (node (lf 110512261243017) (lf 3211615) (lf 9224480020227832070194) (lf 110512261243017)) (node (lf 7583703085) (lf 7379508373079091216430) (lf 7583703085) (lf 7583703085)) (node (lf 130305886871693) (lf 1157554857747251238) (lf 130305886871693) (lf 130305886871693)) (node (lf 1639371844329504812) (lf 8707610878401625505806) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 6493974569610265067656) (lf 1144021519950659638) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 135802102669491) (lf 9150539935839179931724) (lf 135802102669491) (lf 135802102669491)) (node (lf 8929206034056095482002) (lf 1157559260491448428) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 69827109511223) (lf 945847186716147732) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 14698143891) (lf 7379454317788934766616) (lf 14698143891) (lf 14698143891)) (node (lf 12685107373) (lf 725157614727577612) (lf 12685107373) (lf 12685107373)) (node (lf 14564368537) (lf 9076689871766028861448) (lf 14564368537) (lf 14564368537)) (node (lf 14093889002893577273406) (lf 8707664925995200561174) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 12215238823) (lf 9371900838335818137628) (lf 12215238823) (lf 12215238823)) (node (lf 117111747289221) (lf 141300532297748) (lf 117111747289221) (lf 117111747289221)) (node (lf 14967038111) (lf 9076599801972504543244) (lf 14967038111) (lf 14967038111)) (node (lf 3326245) (lf 9224471005331995918372) (lf 3326245) (lf 3326245)))) (node (node (node (lf 5167751181) (lf 3539313) (lf 9076897070334237114436) (lf 5167751181)) (node (lf 1378133375436881971) (lf 8855355988668131672116) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 12322848423588720590862) (lf 1157559256599134258) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 16107815086) (lf 9002893891570336563214) (lf 16107815086) (lf 16107815086))) (node (node (lf 1243039678521868309) (lf 7379400270195359711248) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 9076626847213796245654) (lf 9298122900026426048596) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 990910679573217476) (lf 7231763262812585050120) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1144050111280234678) (lf 1062957271447273492) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 14832607389) (lf 7822239225953552613400) (lf 14832607389) (lf 14832607389)) (node (lf 12819325111) (lf 909804099200434188) (lf 12819325111) (lf 12819325111)) (node (lf 14832853195) (lf 7305550241306580729868) (lf 14832853195) (lf 14832853195)) (node (lf 2105585) (lf 7748542320551616135190) (lf 2105585) (lf 2105585))) (node (node (lf 11879653513) (lf 7379517371482252951582) (lf 11879653513) (lf 11879653513)) (node (lf 44535120453701) (lf 1157515274254319638) (lf 44535120453701) (lf 44535120453701)) (node (lf 1810649) (lf 8707773006888699510796) (lf 1810649) (lf 1810649)) (node (lf 3277107) (lf 9224254833649393369126) (lf 3277107) (lf 3277107)))) (node (node (node (lf 918828891648401540) (lf 3195259) (lf 8707809069770579001418) (lf 918828891648401540)) (node (lf 29140480991253) (lf 9371846809433940754486) (lf 29140480991253) (lf 29140480991253)) (node (lf 8191291231262545068174) (lf 1157562556342026308) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16577880275) (lf 9076743918260092289038) (lf 16577880275) (lf 16577880275))) (node (node (lf 118209782161559) (lf 7379517363785671557136) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416622745) (lf 9372081028500401651824) (lf 12416622745) (lf 12416622745)) (node (lf 119311441748167) (lf 7305586267904576503816) (lf 119311441748167) (lf 119311441748167)) (node (lf 69827243499579) (lf 1098993765584617492) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 270367) (lf 9372026936926361485336) (lf 270367) (lf 270367)) (node (lf 466993) (lf 747686058359308302) (lf 466993) (lf 466993)) (node (lf 8389369941) (lf 6051207673089068548108) (lf 8389369941) (lf 8389369941)) (node (lf 3457297) (lf 9002758795676143108132) (lf 3457297) (lf 3457297))) (node (node (lf 15906250925) (lf 7527082322370501181480) (lf 15906250925) (lf 15906250925)) (node (lf 13490495625) (lf 1107974029086474262) (lf 13490495625) (lf 13490495625)) (node (lf 1876165) (lf 909805195020632078) (lf 1876165) (lf 1876165)) (node (lf 3195205) (lf 9003074048749571244070) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 1597573) (lf 3162439) (lf 9224480013630762303526) (lf 1597573)) (node (lf 15906349229) (lf 7379517376979811090472) (lf 15906349229) (lf 15906349229)) (node (lf 6107537483) (lf 1157516374705487908) (lf 6107537483) (lf 6107537483)) (node (lf 16443547845) (lf 1125977980355641358) (lf 16443547845) (lf 16443547845))) (node (node (lf 2080514063) (lf 3375485) (lf 9076897073632771997770) (lf 2080514063)) (node (lf 93091568025198314593337380) (lf 9298077847537477845046) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5436448785) (lf 1157540566243360838) (lf 5436448785) (lf 5436448785)) (node (lf 9224480056519836713138) (lf 9224470993237368012814) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 819742003801809042) (lf 7527172381168909221904) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 9150418326558640242840) (lf 141303082745889) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 122609976631495) (lf 7305649318299359805448) (lf 122609976631495) (lf 122609976631495)) (node (lf 139105067229371) (lf 1126029657402867732) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 1319069) (lf 7895918118056491204636) (lf 1319069) (lf 1319069)) (node (lf 1564833) (lf 891801246435426318) (lf 1564833) (lf 1564833)) (node (lf 14832853205) (lf 7453160222693544607756) (lf 14832853205) (lf 14832853205)) (node (lf 3293461) (lf 7453286336677250744356) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1188989886728896521) (lf 3227987) (lf 9002920932959310135346) (lf 1188989886728896521)) (node (lf 1433743) (lf 8043699245025388494892) (lf 1433743) (lf 1433743)) (node (lf 59928551661581) (lf 1157522971909570598) (lf 59928551661581) (lf 59928551661581)) (node (lf 131956697792680) (lf 7453223274187839537166) (lf 131956697792680) (lf 131956697792680))) (node (node (lf 9346855575561) (lf 878301994975412276) (lf 9346855575561) (lf 9346855575561)) (node (lf 34638307680295) (lf 9371864826031473524794) (lf 34638307680295) (lf 34638307680295)) (node (lf 185823505596499) (lf 1126010968322555978) (lf 185823505596499) (lf 185823505596499)) (node (lf 139104664461525) (lf 891802890870751252) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 972865490711134344) (lf 7895909108658213191704) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 2056379) (lf 1157533965012746248) (lf 2056379) (lf 2056379)) (node (lf 8120901717) (lf 9002812823478508863496) (lf 8120901717) (lf 8120901717)) (node (lf 139105067245805) (lf 7305658333195195957270) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1026919682631073957) (lf 7527091322972686172188) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1728707) (lf 88520752545812) (lf 1728707) (lf 1728707)) (node (lf 6376054815) (lf 7748380185467472363532) (lf 6376054815) (lf 6376054815)) (node (lf 3359007) (lf 9224263839749136498724) (lf 3359007) (lf 3359007)))) (node (node (node (lf 900812294652559497) (lf 3490145) (lf 9076689904751377694788) (lf 900812294652559497)) (node (lf 11879702697) (lf 9372026949020989390894) (lf 11879702697) (lf 11879702697)) (node (lf 130306960629901) (lf 882803394304573490) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104127393965) (lf 7305712371992677990414) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1237139) (lf 1117009268907638868) (lf 1237139) (lf 1237139)) (node (lf 105015642841239) (lf 8855419052257054507084) (lf 105015642841239) (lf 105015642841239)) (node (lf 64327403610181) (lf 1157562559563251828) (lf 64327403610181) (lf 64327403610181)) (node (lf 69826975031351) (lf 882803388063301652) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 119859250970780) (lf 7527046284777389129752) (lf 119859250970780) (lf 119859250970780)) (node (lf 16980091061) (lf 738678858970333196) (lf 16980091061) (lf 16980091061)) (node (lf 51133398278219) (lf 9076707886164538376200) (lf 51133398278219) (lf 51133398278219)) (node (lf 17114783935) (lf 7453367393773962166294) (lf 17114783935) (lf 17114783935))) (node (node (lf 26940786647049) (lf 9372080982320913285148) (lf 26940786647049) (lf 26940786647049)) (node (lf 8412670172895966150788) (lf 115459526115348) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 778329) (lf 8707745985290935238668) (lf 778329) (lf 778329)) (node (lf 3424553) (lf 7748434242956652068902) (lf 3424553) (lf 3424553)))) (node (node (node (lf 86321394720901) (lf 3342709) (lf 9224281872839343685702) (lf 86321394720901)) (node (lf 100617462112403) (lf 8855392017465150701620) (lf 100617462112403) (lf 100617462112403)) (node (lf 14027448463) (lf 891820489163980868) (lf 14027448463) (lf 14027448463)) (node (lf 1657395039200477232) (lf 8707754993589701623822) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 47830836387863) (lf 7379409277394614468624) (lf 47830836387863) (lf 47830836387863)) (node (lf 8120639543) (lf 9372081013107238862932) (lf 8120639543) (lf 8120639543)) (node (lf 1761367) (lf 9002650693891923230728) (lf 1761367) (lf 1761367)) (node (lf 16712130805) (lf 945864778902454292) (lf 16712130805) (lf 16712130805))) (node (node (lf 10551960966121102950414) (lf 7896107267041817853976) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 12819292319) (lf 1098966829160628236) (lf 12819292319) (lf 12819292319)) (node (lf 14967070923) (lf 9076437672385918910476) (lf 14967070923) (lf 14967070923)) (node (lf 3449251) (lf 8707809041183276679190) (lf 3449251) (lf 3449251))) (node (node (lf 1425580) (lf 7600959365160463040542) (lf 1425580) (lf 1425580)) (node (lf 12101460473106039078920) (lf 882794047717539862) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 2105561) (lf 9002956940865608237068) (lf 2105561) (lf 2105561)) (node (lf 3359031) (lf 9076689888258703278118) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 11074084997) (lf 3490121) (lf 8707746006181656166450) (lf 11074084997)) (node (lf 130304812884109) (lf 9371864816135868874792) (lf 130304812884109) (lf 130304812884109)) (node (lf 113263389532354) (lf 891802896977936420) (lf 113263389532354) (lf 113263389532354)) (node (lf 974887) (lf 7231799294908138962958) (lf 974887) (lf 974887))) (node (node (lf 43432789811215) (lf 3506557) (lf 9076861049233799479378) (lf 43432789811215)) (node (lf 134702322573477) (lf 9371900852629469298742) (lf 134702322573477) (lf 134702322573477)) (node (lf 14027448525) (lf 1157559257941311558) (lf 14027448525) (lf 14027448525)) (node (lf 66528305913909) (lf 801723200399654932) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1253401) (lf 9298059812248247402512) (lf 1253401) (lf 1253401)) (node (lf 12685107379) (lf 1157502079175065608) (lf 12685107379) (lf 12685107379)) (node (lf 135804653068487) (lf 9224110701968642834440) (lf 135804653068487) (lf 135804653068487)) (node (lf 1144052860663513274) (lf 6125057705276382412822) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 29140078370853) (lf 7527046286976412385308) (lf 29140078370853) (lf 29140078370853)) (node (lf 1548449) (lf 909805198712061966) (lf 1548449) (lf 1548449)) (node (lf 14832804045) (lf 6125057699778824273932) (lf 14832804045) (lf 14832804045)) (node (lf 3293463) (lf 9224173767756588924964) (lf 3293463) (lf 3293463)))) (node (node (node (lf 110510650499205) (lf 3391829) (lf 9002956961756329164850) (lf 110510650499205)) (node (lf 12819226767) (lf 8043735273822407524396) (lf 12819226767) (lf 12819226767)) (node (lf 130306155323595) (lf 1157533967026012198) (lf 130306155323595) (lf 130306155323595)) (node (lf 1941613) (lf 9076536752677232869390) (lf 1941613) (lf 1941613))) (node (node (lf 82208726765350394861289480) (lf 981891933230809140) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 65424633258023) (lf 9372080998813587701818) (lf 65424633258023) (lf 65424633258023)) (node (lf 133604958691475) (lf 1098993768604794962) (lf 133604958691475) (lf 133604958691475)) (node (lf 9298276040563618382004) (lf 1098968476816801812) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 10671595667) (lf 6420178589958019465240) (lf 10671595667) (lf 10671595667)) (node (lf 4094074925) (lf 1157554855733985288) (lf 4094074925) (lf 4094074925)) (node (lf 8120901657) (lf 9002893888271801679880) (lf 8120901657) (lf 8120901657)) (node (lf 9445872513900345131196) (lf 9002758787979561713686) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1368103) (lf 7896107269240841109532) (lf 1368103) (lf 1368103)) (node (lf 178125984563269) (lf 91270269943828) (lf 178125984563269) (lf 178125984563269)) (node (lf 105785658223678075989245982) (lf 9224119711366920847372) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3490079) (lf 9076707901557701165092) (lf 3490079) (lf 3490079)))) (node (node (node (lf 146240012664844) (lf 3342701) (lf 9076707919149887209540) (lf 146240012664844)) (node (lf 11879686289) (lf 7896026217641687826484) (lf 11879686289) (lf 11879686289)) (node (lf 8707854109071898132620) (lf 909824992068845618) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1135039063399170220) (lf 9002812826777043746830) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 1728659) (lf 6715299469142098378768) (lf 1728659) (lf 1728659)) (node (lf 105015642742935) (lf 9298239989218691383372) (lf 105015642742935) (lf 105015642742935)) (node (lf 102762974726248130400518164) (lf 7453115184498247565320) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 140204310421687) (lf 1062947375842476052) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 10478020867438799912972) (lf 7379508360984463310872) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 1564735) (lf 801729253753634828) (lf 1564735) (lf 1564735)) (node (lf 67626072694859) (lf 9003074032256896827400) (lf 67626072694859) (lf 67626072694859)) (node (lf 1056895) (lf 9224254824853300346902) (lf 1056895) (lf 1056895))) (node (node (lf 11342766245) (lf 6715398556030482104350) (lf 11342766245) (lf 11342766245)) (node (lf 1468220762757857351) (lf 134151224066068) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 729169) (lf 7453376395475658784780) (lf 729169) (lf 729169)) (node (lf 3375405) (lf 9224173768856100552742) (lf 3375405) (lf 3375405)))) (node (node (node (lf 112711552868493) (lf 3424633) (lf 9224317901636362715206) (lf 112711552868493)) (node (lf 1089973376620331187) (lf 9298122882434240004148) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 14966972619) (lf 1157540566109143108) (lf 14966972619) (lf 14966972619)) (node (lf 1974449) (lf 7748542316153569624078) (lf 1974449) (lf 1974449))) (node (node (lf 1252047977422454807) (lf 7822176171160722800656) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 8120639529) (lf 9372062999808240975958) (lf 8120639529) (lf 8120639529)) (node (lf 52232641470535) (lf 747672307484491784) (lf 52232641470535) (lf 52232641470535)) (node (lf 16712114393) (lf 1126008766681628692) (lf 16712114393) (lf 16712114393))) (node (node (lf 10671546511) (lf 8855355973274968883224) (lf 10671546511) (lf 10671546511)) (node (lf 17114325151) (lf 1157562552583929868) (lf 17114325151) (lf 17114325151)) (node (lf 16846119123) (lf 891789696731086860) (lf 16846119123) (lf 16846119123)) (node (lf 3383707) (lf 9076861016248450646038) (lf 3383707) (lf 3383707))) (node (node (lf 59927477723173) (lf 9371864810638310735902) (lf 59927477723173) (lf 59927477723173)) (node (lf 110514274869385) (lf 909815645481811990) (lf 110514274869385) (lf 110514274869385)) (node (lf 9445732885817342951584) (lf 9076861010750892507148) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3375425) (lf 9002920926362240368678) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 13221798021) (lf 3260747) (lf 7453376416366379712562) (lf 13221798021)) (node (lf 11879702671) (lf 9372080988917983051816) (lf 11879702671) (lf 11879702671)) (node (lf 44535388921925) (lf 945846092506480676) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175112361) (lf 8707538820807587446798) (lf 16175112361) (lf 16175112361))) (node (node (lf 113810124972175) (lf 954870333050617872) (lf 113810124972175) (lf 113810124972175)) (node (lf 9002857885867424759972) (lf 8855419040162426601526) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14027432081) (lf 1157562556476244038) (lf 14027432081) (lf 14027432081)) (node (lf 1675405039931916340) (lf 945838390622994452) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 31337759301641) (lf 9298077826646756917264) (lf 31337759301641) (lf 31337759301641)) (node (lf 16845873339) (lf 725162012505718792) (lf 16845873339) (lf 16845873339)) (node (lf 9076798002144061571222) (lf 7453232278088559411208) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1144052310303523002) (lf 7453223278585886048278) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 160532187643941) (lf 7379481341585722294300) (lf 160532187643941) (lf 160532187643941)) (node (lf 2105529) (lf 1062938032275816462) (lf 2105529) (lf 2105529)) (node (lf 14832738461) (lf 7453223273088327909388) (lf 14832738461) (lf 14832738461)) (node (lf 3490073) (lf 8707745998485074772004) (lf 3490073) (lf 3490073)))) (node (node (node (lf 92919001391241) (lf 3440987) (lf 9224434984231558283314) (lf 92919001391241)) (node (lf 7583703087) (lf 9372026947921477763116) (lf 7583703087) (lf 7583703087)) (node (lf 112713566560397) (lf 1157536166049300518) (lf 112713566560397) (lf 112713566560397)) (node (lf 68726792233005) (lf 7305658328797149446158) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 79724190736521) (lf 1144021519816441908) (lf 79724190736521) (lf 79724190736521)) (node (lf 93696104703966975552176150) (lf 9372081006510169096264) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 8043744303020015894674) (lf 1126015366369067090) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023543) (lf 882796790993436692) (lf 2023543) (lf 2023543))) (node (node (lf 14698127507) (lf 7895918115857467949080) (lf 14698127507) (lf 14698127507)) (node (lf 8389107757) (lf 1157560353292206088) (lf 8389107757) (lf 8389107757)) (node (lf 14564384921) (lf 7748524298456525225992) (lf 14564384921) (lf 14564384921)) (node (lf 2089087) (lf 7305712376390724501526) (lf 2089087) (lf 2089087))) (node (node (lf 100067236446375) (lf 8043699236229295472668) (lf 100067236446375) (lf 100067236446375)) (node (lf 112713432342661) (lf 107762944606228) (lf 112713432342661) (lf 112713432342661)) (node (lf 14967070879) (lf 7748434228663000907788) (lf 14967070879) (lf 14967070879)) (node (lf 3227941) (lf 9003074047650059616292) (lf 3227941) (lf 3227941)))) (node (node (node (lf 5167521805) (lf 3457393) (lf 9224317900536851087428) (lf 5167521805)) (node (lf 8855234388183685070992) (lf 9371765743541136310324) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 44535523139655) (lf 1062947379399721010) (lf 44535523139655) (lf 44535523139655)) (node (lf 17114456239) (lf 7453367389375915655182) (lf 17114456239) (lf 17114456239))) (node (node (lf 46732801155093) (lf 8043465042451602014224) (lf 46732801155093) (lf 46732801155093)) (node (lf 7010591510958326464662) (lf 9372081008709192351820) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134704738771141) (lf 6051171642093026263048) (lf 134704738771141) (lf 134704738771141)) (node (lf 1144050661371822262) (lf 891820483057057812) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 85837127663781805736230924) (lf 9297969744653746339864) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4228309023) (lf 1157533965281181708) (lf 4228309023) (lf 4228309023)) (node (lf 138003542139091) (lf 6051171644292049518604) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105599) (lf 9002902903167637831702) (lf 2105599) (lf 2105599))) (node (node (lf 11879653541) (lf 7379508364282998194206) (lf 11879653541) (lf 11879653541)) (node (lf 117661167575234) (lf 137449758998548) (lf 117661167575234) (lf 117661167575234)) (node (lf 1827025) (lf 9076689873965052117004) (lf 1827025) (lf 1827025)) (node (lf 3506477) (lf 8707745999584586399782) (lf 3506477) (lf 3506477)))) (node (node (node (lf 112711552966797) (lf 3539321) (lf 9076897071433748742214) (lf 112711552966797)) (node (lf 1482805) (lf 9372080995515052818484) (lf 1482805) (lf 1482805)) (node (lf 122609439662223) (lf 1157559257807093828) (lf 122609439662223) (lf 122609439662223)) (node (lf 16443662547) (lf 9224281842053018107918) (lf 16443662547) (lf 16443662547))) (node (node (lf 100615582834835) (lf 7379481334988652527632) (lf 100615582834835) (lf 100615582834835)) (node (lf 12416639129) (lf 9298276025712291807322) (lf 12416639129) (lf 12416639129)) (node (lf 65426781003799) (lf 1107960283042840584) (lf 65426781003799) (lf 65426781003799)) (node (lf 69827377979483) (lf 1107996566926999572) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 105014031999119) (lf 8043744270026546003992) (lf 105014031999119) (lf 105014031999119)) (node (lf 516145) (lf 1157507577135939598) (lf 516145) (lf 516145)) (node (lf 6241869901) (lf 1098955282677137420) (lf 6241869901) (lf 6241869901)) (node (lf 3375377) (lf 7453232293481722200100) (lf 3375377) (lf 3375377))) (node (node (lf 90673421238059478307602444) (lf 9372026940224896368670) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13490512009) (lf 1157554856673509398) (lf 13490512009) (lf 13490512009)) (node (lf 16242213058) (lf 801718802353127438) (lf 16242213058) (lf 16242213058)) (node (lf 3522881) (lf 9002956955159259398182) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 40133852274697) (lf 3359055) (lf 9076689894855773044786) (lf 40133852274697)) (node (lf 11745419407) (lf 9371765739143089799212) (lf 11745419407) (lf 11745419407)) (node (lf 59929625469003) (lf 1157559255659610148) (lf 59929625469003) (lf 59929625469003)) (node (lf 16174882985) (lf 6125057700878335901710) (lf 16174882985) (lf 16174882985))) (node (node (lf 113260302041231) (lf 954870333855924252) (lf 113260302041231) (lf 113260302041231)) (node (lf 1098981675520925860) (lf 9372062982216054931510) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 50033618231379) (lf 1098989370558283850) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104664576213) (lf 1125982378402168852) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 101715094462601) (lf 9372026932528314974224) (lf 101715094462601) (lf 101715094462601)) (node (lf 16845889723) (lf 801729253485199368) (lf 16845889723) (lf 16845889723)) (node (lf 1777753) (lf 7231925392399170682888) (lf 1777753) (lf 1777753)) (node (lf 68727329366109) (lf 9076536757075279380502) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 125905692598437) (lf 7896017197248293535772) (lf 125905692598437) (lf 125905692598437)) (node (lf 9445588753034933305504) (lf 1157559254183215118) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376087631) (lf 6567788564747913576460) (lf 6376087631) (lf 6376087631)) (node (lf 3440925) (lf 7748524313849688014884) (lf 3440925) (lf 3440925)))) (node (node (node (lf 756688309946753156) (lf 3318163) (lf 7453376426261984362564) (lf 756688309946753156)) (node (lf 3288670225) (lf 8043591159733843034158) (lf 3288670225) (lf 3288670225)) (node (lf 114912724033677) (lf 1157559255793827878) (lf 114912724033677) (lf 114912724033677)) (node (lf 13429788193594314162220) (lf 9002758783581515202574) (lf 13429788193594314162220) (lf 13429788193594314162220))) (node (node (lf 7674566190327676371080) (lf 954875284275494988) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 101717107859607) (lf 9298113888429124780108) (lf 101717107859607) (lf 101717107859607)) (node (lf 1744981) (lf 1108015261510713452) (lf 1744981) (lf 1744981)) (node (lf 8121147479) (lf 1062940778772611092) (lf 8121147479) (lf 8121147479))) (node (node (lf 14698373279) (lf 7822176175558769311768) (lf 14698373279) (lf 14698373279)) (node (lf 12685107357) (lf 88520081440780) (lf 12685107357) (lf 12685107357)) (node (lf 16711885001) (lf 9224263824355973709832) (lf 16711885001) (lf 16711885001)) (node (lf 14093889002893308837950) (lf 9002812831175090257942) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 1384489) (lf 8043744272225569259548) (lf 1384489) (lf 1384489)) (node (lf 8412670172896167502018) (lf 111055640731668) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 17114587343) (lf 9224173754562449391628) (lf 17114587343) (lf 17114587343)) (node (lf 3162407) (lf 9224480012531250675748) (lf 3162407) (lf 3162407)))) (node (node (node (lf 24740957921293) (lf 3178869) (lf 7748542346939895201862) (lf 24740957921293)) (node (lf 168228903354419) (lf 9298077846437966217268) (lf 168228903354419) (lf 168228903354419)) (node (lf 114912858300615) (lf 1107983375673507890) (lf 114912858300615) (lf 114912858300615)) (node (lf 17047339182) (lf 9076680867865308987406) (lf 17047339182) (lf 17047339182))) (node (node (lf 1243039680132481045) (lf 8043483056850111528976) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 9076653869361651826838) (lf 8855419056655101018196) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1098999269854716114) (lf 7305550239107557474312) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 2039929) (lf 1098986069003108372) (lf 2039929) (lf 2039929))) (node (node (lf 990895282853224588) (lf 7896026202248525037592) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12819325103) (lf 1157536164304470028) (lf 12819325103) (lf 12819325103)) (node (lf 16846135515) (lf 7453124193896525578252) (lf 16846135515) (lf 16846135515)) (node (lf 3187075) (lf 8707773012386257649686) (lf 3187075) (lf 3187075))) (node (node (lf 12416524425) (lf 7527091324072197799966) (lf 12416524425) (lf 12416524425)) (node (lf 48933166964805) (lf 747686058896179222) (lf 48933166964805) (lf 48933166964805)) (node (lf 1810641) (lf 9002920912068589207564) (lf 1810641) (lf 1810641)) (node (lf 3309875) (lf 7453376409769309945894) (lf 3309875) (lf 3309875)))) (node (node (node (lf 918828892453732493) (lf 3219847) (lf 9002956974950468698186) (lf 918828892453732493)) (node (lf 64324987412517) (lf 7822338321638029361206) (lf 64324987412517) (lf 64324987412517)) (node (lf 7583965263) (lf 909835987185123398) (lf 7583965263) (lf 7583965263)) (node (lf 16577880243) (lf 9224317870850037137422) (lf 16577880243) (lf 16577880243))) (node (node (lf 100615985488019) (lf 7600878292670588829712) (lf 100615985488019) (lf 100615985488019)) (node (lf 16711622837) (lf 9372081032898448162936) (lf 16711622837) (lf 16711622837)) (node (lf 135804250415315) (lf 7453160220494521352200) (lf 135804250415315) (lf 135804250415315)) (node (lf 1702429936701104186) (lf 1108000964973576212) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 270365) (lf 9298275989428408090648) (lf 270365) (lf 270365)) (node (lf 96718788214909369626001440) (lf 1157516373229092878) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6241820701) (lf 6124994649384040972300) (lf 6241820701) (lf 6241820701)) (node (lf 3490065) (lf 9076545771971115532324) (lf 3490065) (lf 3490065))) (node (node (lf 12684992677) (lf 7822230227550390878248) (lf 12684992677) (lf 12684992677)) (node (lf 14564270217) (lf 1157560354231730198) (lf 14564270217) (lf 14564270217)) (node (lf 1876133) (lf 945833992576466958) (lf 1876133) (lf 1876133)) (node (lf 3227973) (lf 9076861025044543668262) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 1597587) (lf 3211591) (lf 7305793456577180106802) (lf 1597587)) (node (lf 15906218125) (lf 7896026211044618059816) (lf 15906218125) (lf 15906218125)) (node (lf 1486237360290627659) (lf 801730904430362660) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16443547813) (lf 6051207674188580175886) (lf 16443547813) (lf 16443547813))) (node (node (lf 3154255887) (lf 3391869) (lf 9224471026222716846154) (lf 3154255887)) (node (lf 93091568025198314593337364) (lf 9371864823832450269238) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7583965257) (lf 1062958374515998790) (lf 7583965257) (lf 7583965257)) (node (lf 2007157) (lf 9224480000436622770190) (lf 2007157) (lf 2007157))) (node (node (lf 963857191877664914) (lf 7822320286348798918672) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1531963) (lf 141303753916449) (lf 1531963) (lf 1531963)) (node (lf 135804116164807) (lf 7453223270889304653832) (lf 135804116164807) (lf 135804116164807)) (node (lf 139105067032763) (lf 1108019656671526932) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1319065) (lf 8043492070646436053020) (lf 1319065) (lf 1319065)) (node (lf 2105535) (lf 1157533965415399438) (lf 2105535) (lf 2105535)) (node (lf 14832853197) (lf 7748308127873434304524) (lf 14832853197) (lf 14832853197)) (node (lf 3326229) (lf 7748434241857140441124) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1188989886728962057) (lf 3277139) (lf 9076707909254282559538) (lf 1188989886728962057)) (node (lf 105015105872015) (lf 9150503889449974857772) (lf 105015105872015) (lf 105015105872015)) (node (lf 100344827939109294114947084) (lf 882796797234806822) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136354744303784) (lf 7748371179367729233934) (lf 136354744303784) (lf 136354744303784))) (node (node (lf 26939175854093) (lf 900827139937992756) (lf 26939175854093) (lf 26939175854093)) (node (lf 34638307680279) (lf 8855419042361449857082) (lf 34638307680279) (lf 34638307680279)) (node (lf 120410953392339) (lf 1157562556744679498) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104664330421) (lf 909817289648668692) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 972878685320454294) (lf 9297861658262689251352) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 4094124077) (lf 1157536164036034568) (lf 4094124077) (lf 4094124077)) (node (lf 5973385241) (lf 7453367386077380771848) (lf 5973385241) (lf 5973385241)) (node (lf 139105067245789) (lf 7453232285785140805654) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1026915284316102788) (lf 7896026204447548293148) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1613893) (lf 141297310679060) (lf 1613893) (lf 1613893)) (node (lf 8523604047) (lf 8707610877302113878028) (lf 8523604047) (lf 8523604047)) (node (lf 3408159) (lf 7748542328248197529636) (lf 3408159) (lf 3408159)))) (node (node (node (lf 122893) (lf 3514795) (lf 9224263857341322543172) (lf 122893)) (node (lf 11879702673) (lf 9372080992216517935150) (lf 11879702673) (lf 11879702673)) (node (lf 8707854109071898132676) (lf 1157532868319674418) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1135039063399366860) (lf 7453286324582622838798) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 12013723795) (lf 1144046259834699888) (lf 12013723795) (lf 12013723795)) (node (lf 100617327796375) (lf 9298140910026889052236) (lf 100617327796375) (lf 100617327796375)) (node (lf 64327672045589) (lf 1157562559697469558) (lf 64327672045589) (lf 64327672045589)) (node (lf 136905775538391) (lf 891810587452260372) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 119859250954386) (lf 9371720692151699734552) (lf 119859250954386) (lf 119859250954386)) (node (lf 12684992669) (lf 1157515273583230988) (lf 12684992669) (lf 12684992669)) (node (lf 67626206978131) (lf 9224281838754483224584) (lf 67626206978131) (lf 67626206978131)) (node (lf 140204310257855) (lf 7748515298953851863062) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10920724719606218145800) (lf 6715371534432717832222) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1630279) (lf 141301337702420) (lf 1630279) (lf 1630279)) (node (lf 778321) (lf 9002893890470824935436) (lf 778321) (lf 778321)) (node (lf 3457321) (lf 8707664934791293583398) (lf 3457321) (lf 3457321)))) (node (node (node (lf 95117487743109) (lf 3252619) (lf 8707809067571555745862) (lf 95117487743109)) (node (lf 102816619585683) (lf 9150539922645040398388) (lf 102816619585683) (lf 102816619585683)) (node (lf 122609439695047) (lf 909834887673495620) (lf 122609439695047) (lf 122609439695047)) (node (lf 13577380161132188794928) (lf 9002902898769591320590) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 47832447000599) (lf 7600770206279531741200) (lf 47832447000599) (lf 47832447000599)) (node (lf 3825639449) (lf 9150666042126304673878) (lf 3825639449) (lf 3825639449)) (node (lf 48934106587207) (lf 9076437670186895654920) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905775554745) (lf 1062958370958917652) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10551960982613844549654) (lf 9298059816646293913624) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 17114325175) (lf 1157559254048997388) (lf 17114325175) (lf 17114325175)) (node (lf 16846151899) (lf 747674506507747340) (lf 16846151899) (lf 16846151899)) (node (lf 3482023) (lf 9002956946363166375958) (lf 3482023) (lf 3482023))) (node (node (lf 1523884) (lf 8043681222930297585694) (lf 1523884) (lf 1523884)) (node (lf 114912455614661) (lf 1157532866440626198) (lf 114912455614661) (lf 114912455614661)) (node (lf 1777825) (lf 9076743917160580661260) (lf 1777825) (lf 1777825)) (node (lf 3359035) (lf 9224263840848648126502) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 13221568645) (lf 3539273) (lf 9002893911361545863218) (lf 13221568645)) (node (lf 8707709976289488437388) (lf 9298086847040151207976) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 119860459299010) (lf 1157533966891794468) (lf 119860459299010) (lf 119860459299010)) (node (lf 581671) (lf 7305586271203111387150) (lf 581671) (lf 581671))) (node (node (lf 3154370575) (lf 3359103) (lf 9076897078030818508882) (lf 3154370575)) (node (lf 134702591025317) (lf 8043744286519220420662) (lf 134702591025317) (lf 134702591025317)) (node (lf 14027448521) (lf 1107994370789785670) (lf 14027448521) (lf 14027448521)) (node (lf 68727329169461) (lf 882787994900283412) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 13745439023113) (lf 9371846788543219826704) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685107379) (lf 725157614459142152) (lf 12685107379) (lf 12685107379)) (node (lf 135804116066455) (lf 6567788562548890320904) (lf 135804116066455) (lf 135804116066455)) (node (lf 9372081034555501002938) (lf 6567779563046216957974) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 1315079681447624741) (lf 7895981168451274506268) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 2105533) (lf 1157536164438687758) (lf 2105533) (lf 2105533)) (node (lf 16980353237) (lf 6567779557548658819084) (lf 16980353237) (lf 16980353237)) (node (lf 3326231) (lf 7305793448880598712356) (lf 3326231) (lf 3326231)))) (node (node (node (lf 92919001325701) (lf 3424597) (lf 9076743938051301589042) (lf 92919001325701)) (node (lf 1450033) (lf 9371900847131911159852) (lf 1450033) (lf 1450033)) (node (lf 114912724082829) (lf 909818389160312865) (lf 114912724082829) (lf 114912724082829)) (node (lf 68727060930637) (lf 9224110705267177717774) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 82209907429036952849072140) (lf 1080971125033140276) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 65424633258007) (lf 9371864833728054919240) (lf 65424633258007) (lf 65424633258007)) (node (lf 120410953375891) (lf 1157559258746617938) (lf 120410953375891) (lf 120410953375891)) (node (lf 9150688575524852891828) (lf 1107975676205760532) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 12550660253) (lf 6641539518842936737816) (lf 12550660253) (lf 12550660253)) (node (lf 4094074909) (lf 1098966828892192776) (lf 4094074909) (lf 4094074909)) (node (lf 14564384981) (lf 9076680864566774104072) (lf 14564384981) (lf 14564384981)) (node (lf 9445872513900345000124) (lf 9076545764274534137878) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 3691323431) (lf 9150485866255372320796) (lf 3691323431) (lf 3691323431)) (node (lf 178126521434181) (lf 141298384551956) (lf 178126521434181) (lf 178126521434181)) (node (lf 14967070935) (lf 7231925394598193938444) (lf 14967070935) (lf 14967070935)) (node (lf 3522847) (lf 9224281854147646013476) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1155085) (lf 3285391) (lf 8707809066472044118084) (lf 1155085)) (node (lf 16174686381) (lf 8043600170231632674868) (lf 16174686381) (lf 16174686381)) (node (lf 8707854107422429315212) (lf 1157536166854606898) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1135037413527748780) (lf 9076599803072016171022) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 14161436819) (lf 7379382255796850196496) (lf 14161436819) (lf 14161436819)) (node (lf 135802505322663) (lf 9372026965513663807564) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311307530437) (lf 8707493781512778776584) (lf 119311307530437) (lf 119311307530437)) (node (lf 135805995245751) (lf 1098976173398310932) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10478164982626875768844) (lf 7527082313574408159256) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 4228341815) (lf 882794047046451212) (lf 4228341815) (lf 4228341815)) (node (lf 12765696389844770185298) (lf 9076861008551869251592) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 1056893) (lf 7453376400973216923670) (lf 1056893) (lf 1056893))) (node (node (lf 11879653543) (lf 7379481342685233922078) (lf 11879653543) (lf 11879653543)) (node (lf 118211393167559) (lf 141303619682324) (lf 118211393167559) (lf 118211393167559)) (node (lf 106390194915959185433296928) (lf 7748524300655548481548) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3391789) (lf 7305793449980110340134) (lf 3391789) (lf 3391789)))) (node (node (node (lf 95118293049477) (lf 3449251) (lf 9003074066341757288518) (lf 95118293049477)) (node (lf 1089971177462849682) (lf 9298140896832749518900) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 122609439694991) (lf 1062957275004371012) (lf 122609439694991) (lf 122609439694991)) (node (lf 16175177905) (lf 8707773007988211138574) (lf 16175177905) (lf 16175177905))) (node (node (lf 1252047979033067543) (lf 9297915697060171284496) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 8120639513) (lf 9372081014206750490710) (lf 8120639513) (lf 8120639513)) (node (lf 52232641470487) (lf 882780298318872584) (lf 52232641470487) (lf 52232641470487)) (node (lf 16712114361) (lf 945866977925742612) (lf 16712114361) (lf 16712114361))) (node (node (lf 12819095703) (lf 9298077831044803428376) (lf 12819095703) (lf 12819095703)) (node (lf 9371806279240076607646) (lf 88520215658510) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 16846119115) (lf 909804095509004300) (lf 16846119115) (lf 16846119115)) (node (lf 3178761) (lf 6567788577942053109796) (lf 3178761) (lf 3178761))) (node (node (lf 59926403915789) (lf 7896134291938117009438) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027399367) (lf 1157536164975558678) (lf 14027399367) (lf 14027399367)) (node (lf 1990885) (lf 675618010907705358) (lf 1990885) (lf 1990885)) (node (lf 3408193) (lf 9076707902657212792870) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 882795696314450053) (lf 3391821) (lf 7748524321546269409330) (lf 882795696314450053)) (node (lf 1450159) (lf 7527082324569524437036) (lf 1450159) (lf 1450159)) (node (lf 59928820162635) (lf 1157540563961659428) (lf 59928820162635) (lf 59928820162635)) (node (lf 16711983305) (lf 9002686725987477143566) (lf 16711983305) (lf 16711983305))) (node (node (lf 113811198713999) (lf 878294296514854936) (lf 113811198713999) (lf 113811198713999)) (node (lf 1098981675520925874) (lf 9150566945342316298294) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 16174948553) (lf 945866983227408458) (lf 16174948553) (lf 16174948553)) (node (lf 1675407238955171892) (lf 1062931982679457812) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 84628054252200188107210772) (lf 9371864802941729341456) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12819325107) (lf 1157507576733286408) (lf 12819325107) (lf 12819325107)) (node (lf 9076770979996205891734) (lf 8707610875103090622472) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2072701) (lf 7748371183765775745046) (lf 2072701) (lf 2072701))) (node (node (lf 160532187676709) (lf 7379508363183486566428) (lf 160532187676709) (lf 160532187676709)) (node (lf 1450145) (lf 1062927586042937358) (lf 1450145) (lf 1450145)) (node (lf 16980353181) (lf 7748371178268217606156) (lf 16980353181) (lf 16980353181)) (node (lf 3522841) (lf 9002893903664964468772) (lf 3522841) (lf 3522841)))) (node (node (node (lf 110511187435657) (lf 3473755) (lf 9076897060438632464434) (lf 110511187435657)) (node (lf 3288703017) (lf 9372062976718496792620) (lf 3288703017) (lf 3288703017)) (node (lf 130306960629963) (lf 945847192018108454) (lf 130306960629963) (lf 130306960629963)) (node (lf 1639378441600868428) (lf 7453232281387094294542) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 97316510998665) (lf 963877534855512118) (lf 97316510998665) (lf 97316510998665)) (node (lf 101717107957927) (lf 7896161338824648720460) (lf 101717107957927) (lf 101717107957927)) (node (lf 8929188018558074372242) (lf 1157562557281550418) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8523817079) (lf 891803990382395412) (lf 8523817079) (lf 8523817079))) (node (node (lf 14698373277) (lf 8043492068447412797464) (lf 14698373277) (lf 14698373277)) (node (lf 8389107741) (lf 1125988426656464904) (lf 8389107741) (lf 8389107741)) (node (lf 14564368585) (lf 8707754990291166740488) (lf 14564368585) (lf 14564368585)) (node (lf 69827243728959) (lf 7453286328980669349910) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 11678318759) (lf 9298077833243826683932) (lf 11678318759) (lf 11678318759)) (node (lf 117111478853765) (lf 141300398063636) (lf 117111478853765) (lf 117111478853765)) (node (lf 14967038159) (lf 8707664920497642422284) (lf 14967038159) (lf 14967038159)) (node (lf 3260709) (lf 9076861023945032040484) (lf 3260709) (lf 3260709)))) (node (node (node (lf 3020136461) (lf 3482023) (lf 9003074065242245660740) (lf 3020136461)) (node (lf 1466419) (lf 7822320306140008218676) (lf 1466419) (lf 1466419)) (node (lf 52232104534087) (lf 1157554858552557618) (lf 52232104534087) (lf 52232104534087)) (node (lf 17047617742) (lf 7748515294555805351950) (lf 17047617742) (lf 17047617742))) (node (node (lf 46732801187861) (lf 9371630615761105649680) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653869361651925158) (lf 9372026966613175435342) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134705007206597) (lf 6124958618387998687240) (lf 134705007206597) (lf 134705007206597)) (node (lf 1117028513516011702) (lf 909834881834975252) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 12684861581) (lf 7379517368183718068248) (lf 12684861581) (lf 12684861581)) (node (lf 8523341879) (lf 909804095509110796) (lf 8523341879) (lf 8523341879)) (node (lf 14832853203) (lf 6124958620587021942796) (lf 14832853203) (lf 14832853203)) (node (lf 2105597) (lf 9076689879462610255894) (lf 2105597) (lf 2105597))) (node (node (lf 12416524453) (lf 7822230222052832739358) (lf 12416524453) (lf 12416524453)) (node (lf 117661570228418) (lf 141304022384660) (lf 117661570228418) (lf 117661570228418)) (node (lf 2105567) (lf 9224263826554996965388) (lf 2105567) (lf 2105567)) (node (lf 3162419) (lf 9002893904764476096550) (lf 3162419) (lf 3162419)))) (node (node (node (lf 774704907479523460) (lf 3162491) (lf 9224471024023693590598) (lf 774704907479523460)) (node (lf 31339638579221) (lf 8043618185729653817398) (lf 31339638579221) (lf 31339638579221)) (node (lf 13893165199) (lf 1157560357318737988) (lf 13893165199) (lf 13893165199)) (node (lf 16443662515) (lf 8707809036785230168078) (lf 16443662515) (lf 16443662515))) (node (node (lf 118207768879251) (lf 7379508356586416799760) (lf 118207768879251) (lf 118207768879251)) (node (lf 16711622839) (lf 9372081016405773746266) (lf 16711622839) (lf 16711622839)) (node (lf 65427317907479) (lf 1125974681820758024) (lf 65427317907479) (lf 65427317907479)) (node (lf 69827377979451) (lf 1126010965704917012) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 122606218043535) (lf 9371909843336049639448) (lf 122606218043535) (lf 122606218043535)) (node (lf 499769) (lf 738678859104550926) (lf 499769) (lf 499769)) (node (lf 8389369947) (lf 1107962482066096140) (lf 8389369947) (lf 8389369947)) (node (lf 3408145) (lf 7748380198661611896868) (lf 3408145) (lf 3408145))) (node (node (lf 11879686309) (lf 9372080983420424912926) (lf 11879686309) (lf 11879686309)) (node (lf 14027399365) (lf 1098966829831716886) (lf 14027399365) (lf 14027399365)) (node (lf 1941733) (lf 882783596853755918) (lf 1941733) (lf 1941733)) (node (lf 3547567) (lf 9076743931454231822374) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 40134926082057) (lf 3539279) (lf 9224263847445717893170) (lf 40134926082057)) (node (lf 1433767) (lf 8043618180232095678508) (lf 1433767) (lf 1433767)) (node (lf 59928551710733) (lf 1157560355171254308) (lf 59928551710733) (lf 59928551710733)) (node (lf 16711753897) (lf 6567779558648170446862) (lf 16711753897) (lf 16711753897))) (node (node (lf 113261375783055) (lf 878300893987373086) (lf 113261375783055) (lf 113261375783055)) (node (lf 1499191) (lf 9372080996614564446262) (lf 1499191) (lf 1499191)) (node (lf 1522266157846528083) (lf 1107996569813041226) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 139104664576181) (lf 747687700647411732) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 119307280507017) (lf 9372080975723843518480) (lf 119307280507017) (lf 119307280507017)) (node (lf 1532083) (lf 882794046778015752) (lf 1532083) (lf 1532083)) (node (lf 5973401673) (lf 7305712368694143107080) (lf 5973401673) (lf 5973401673)) (node (lf 68727329366077) (lf 9224110709665224228886) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 99517145063557) (lf 8855247889082935050268) (lf 99517145063557) (lf 99517145063557)) (node (lf 1614019) (lf 1107974028549603342) (lf 1614019) (lf 1614019)) (node (lf 8523604059) (lf 7231871351402665394188) (lf 8523604059) (lf 8523604059)) (node (lf 3473693) (lf 8707755005684329529380) (lf 3473693) (lf 3473693)))) (node (node (node (lf 900803498022609028) (lf 3375457) (lf 7748524331441874059332) (lf 900803498022609028)) (node (lf 7583703081) (lf 9297969756748374245422) (lf 7583703081) (lf 7583703081)) (node (lf 130306155323533) (lf 1107976778603741222) (lf 130306155323533) (lf 130306155323533)) (node (lf 1639378441399271468) (lf 9076545759876487626766) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 7674638256168252850316) (lf 1144026468625399884) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 135802102669479) (lf 9371900864724097204300) (lf 135802102669479) (lf 135802102669479)) (node (lf 64327135158341) (lf 1157560360003092588) (lf 64327135158341) (lf 64327135158341)) (node (lf 8121147447) (lf 1098969576328445972) (lf 8121147447) (lf 8121147447))) (node (node (lf 14698373267) (lf 7895963151853741735960) (lf 14698373267) (lf 14698373267)) (node (lf 16980091067) (lf 141296639574028) (lf 16980091067) (lf 16980091067)) (node (lf 14564270233) (lf 7748542312855034740744) (lf 14564270233) (lf 14564270233)) (node (lf 17114816759) (lf 9076599807470062682134) (lf 17114816759) (lf 17114816759))) (node (node (lf 26940786663461) (lf 9371909845535072895004) (lf 26940786663461) (lf 26940786663461)) (node (lf 7822338331541218279556) (lf 111061479538708) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 14966972575) (lf 7305793435686459179020) (lf 14966972575) (lf 14966972575)) (node (lf 3211559) (lf 7231925408891845099558) (lf 3211559) (lf 3211559)))) (node (node (node (lf 42333143965709) (lf 3228021) (lf 8707773038774536716358) (lf 42333143965709)) (node (lf 168229171789875) (lf 9371864822732938641460) (lf 168229171789875) (lf 168229171789875)) (node (lf 14027448523) (lf 1157560356110778418) (lf 14027448523) (lf 14027448523)) (node (lf 1974385) (lf 9224254820455253835790) (lf 1974385) (lf 1974385))) (node (node (lf 1243039680132513813) (lf 9371648630159615164432) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 9076653868811560468630) (lf 9298140914424935563348) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1098997070630109380) (lf 7453124191697502322696) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 113643749955258445950812216) (lf 1107993268392067092) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1302559) (lf 9371765728147973521432) (lf 1302559) (lf 1302559)) (node (lf 12819325087) (lf 945844441829752844) (lf 12819325087) (lf 12819325087)) (node (lf 122610245066955) (lf 7748272099076415275020) (lf 122610245066955) (lf 122610245066955)) (node (lf 3318163) (lf 9002920917566147346454) (lf 3318163) (lf 3318163))) (node (node (lf 6789194545579406164104) (lf 7600878300367170224158) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 40136939708425) (lf 1157516373765963798) (lf 40136939708425) (lf 40136939708425)) (node (lf 2105565) (lf 9076707888363561631756) (lf 2105565) (lf 2105565)) (node (lf 3326259) (lf 7748524314949199642662) (lf 3326259) (lf 3326259)))) (node (node (node (lf 918828892453707908) (lf 3244411) (lf 9076743951245441122378) (lf 918828892453707908)) (node (lf 64324987412501) (lf 7896125297933001785398) (lf 64324987412501) (lf 64324987412501)) (node (lf 5436465169) (lf 909835985037639750) (lf 5436465169) (lf 5436465169)) (node (lf 16846315731) (lf 9003074035555431710734) (lf 16846315731) (lf 16846315731))) (node (node (lf 118208171532435) (lf 7896026197850478526480) (lf 118208171532435) (lf 118208171532435)) (node (lf 12416524441) (lf 141296371245064) (lf 12416524441) (lf 12416524441)) (node (lf 135804250415303) (lf 6125057697579801018376) (lf 135804250415303) (lf 135804250415303)) (node (lf 1702428837122097210) (lf 1126015363751493652) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 270361) (lf 9372062965723380514840) (lf 270361) (lf 270361)) (node (lf 1564861) (lf 801729253887852558) (lf 1564861) (lf 1564861)) (node (lf 8389369933) (lf 6567716507153875517452) (lf 8389369933) (lf 8389369933)) (node (lf 3522833) (lf 9224119724561060380708) (lf 3522833) (lf 3522833))) (node (node (lf 11611185293) (lf 8043591156435308150824) (lf 11611185293) (lf 11611185293)) (node (lf 7969930299079227113608) (lf 1125988427595989014) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16443613413) (lf 1062927584632930318) (lf 16443613413) (lf 16443613413)) (node (lf 3260741) (lf 9224434977634488516646) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 13020315780) (lf 3424585) (lf 7453367409167124955186) (lf 13020315780)) (node (lf 130304007577741) (lf 9371765736944066543656) (lf 130304007577741) (lf 130304007577741)) (node (lf 120410416455883) (lf 882795697723179044) (lf 120410416455883) (lf 120410416455883)) (node (lf 15369543845) (lf 6124994650483552600078) (lf 15369543845) (lf 15369543845))) (node (node (lf 5301739535) (lf 3416479) (lf 9224480033421971603530) (lf 5301739535)) (node (lf 93091568025198314593222676) (lf 7896134305132256542774) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5436416017) (lf 1157554859894734918) (lf 5436416017) (lf 5436416017)) (node (lf 68727597867093) (lf 738672804676943892) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 963870386017198226) (lf 7896107262643771342864) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 67624193450035) (lf 141304022384673) (lf 67624193450035) (lf 67624193450035)) (node (lf 118211661586583) (lf 9002749773083725561864) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204578660539) (lf 1126034055449444372) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1319057) (lf 7379454319987958022172) (lf 1319057) (lf 1319057)) (node (lf 1548473) (lf 909805195020738574) (lf 1548473) (lf 1548473)) (node (lf 16980353243) (lf 8707538819708075819020) (lf 16980353243) (lf 16980353243)) (node (lf 3162391) (lf 8707664933691781955620) (lf 3162391) (lf 3162391)))) (node (node (node (lf 84122371432581) (lf 3293523) (lf 9224281861844227407922) (lf 84122371432581)) (node (lf 12819226791) (lf 9298077842039919706156) (lf 12819226791) (lf 12819226791)) (node (lf 100344827939109294114897932) (lf 1157532867514368038) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 136355549610152) (lf 8707601871202370748430) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 26939175854089) (lf 954870335466537012) (lf 26939175854089) (lf 26939175854089)) (node (lf 65425170161715) (lf 9298239979323086733370) (lf 65425170161715) (lf 65425170161715)) (node (lf 133605092925651) (lf 1062964971585765458) (lf 133605092925651) (lf 133605092925651)) (node (lf 9298276040563618513108) (lf 945846087204503572) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 7969822190145161576584) (lf 9371648634557661675544) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4094124061) (lf 945844441561317384) (lf 4094124061) (lf 4094124061)) (node (lf 8120901705) (lf 7748515291257270468616) (lf 8120901705) (lf 8120901705)) (node (lf 139105067180253) (lf 7748380190965030502422) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1026919682362613892) (lf 9371765730346996776988) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 46734412161093) (lf 90170758299668) (lf 46734412161093) (lf 46734412161093)) (node (lf 6375989279) (lf 9002758782482003574796) (lf 6375989279) (lf 6375989279)) (node (lf 3440927) (lf 8707773020082839044132) (lf 3440927) (lf 3440927)))) (node (node (node (lf 614413) (lf 3244397) (lf 7748542345840383574084) (lf 614413)) (node (lf 16174686383) (lf 7527091336166825705524) (lf 16174686383) (lf 16174686383)) (node (lf 8117504253868195217548) (lf 891810593559330866) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1135039063399366828) (lf 7748434229762512535566) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 14161207443) (lf 1144052856904466556) (lf 14161207443) (lf 14161207443)) (node (lf 135801968418983) (lf 9371927886321861476428) (lf 135801968418983) (lf 135801968418983)) (node (lf 64327135043605) (lf 6124949611188743929864) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905775308983) (lf 909824986230177812) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 119859250970770) (lf 7895990173451506008088) (lf 119859250970770) (lf 119859250970770)) (node (lf 16980091053) (lf 747686058225090572) (lf 16980091053) (lf 16980091053)) (node (lf 52232909905995) (lf 9002956938666584981512) (lf 52232909905995) (lf 52232909905995)) (node (lf 9445881521099733975230) (lf 8707745990788493377558) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10920724719606218129416) (lf 7379454321087469649950) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 5302198343) (lf 129753177489428) (lf 5302198343) (lf 5302198343)) (node (lf 761937) (lf 9076680866765797359628) (lf 761937) (lf 761937)) (node (lf 3506473) (lf 9002812839971183280166) (lf 3506473) (lf 3506473)))) (node (node (node (lf 95118293082253) (lf 3375481) (lf 9002956972751445442630) (lf 95118293082253)) (node (lf 133602945163411) (lf 9298113875234985246772) (lf 133602945163411) (lf 133602945163411)) (node (lf 13893198023) (lf 1157536168062566468) (lf 13893198023) (lf 13893198023)) (node (lf 1974509) (lf 9076689875064563744782) (lf 1974509) (lf 1974509))) (node (node (lf 47832447049751) (lf 7895918111459421437968) (lf 47832447049751) (lf 47832447049751)) (node (lf 8120639541) (lf 9372026971011221946454) (lf 8120639541) (lf 8120639541)) (node (lf 48934106587159) (lf 9224011622776840503304) (lf 48934106587159) (lf 48934106587159)) (node (lf 16712130777) (lf 1098987168514752532) (lf 16712130777) (lf 16712130777))) (node (node (lf 10551960982613844549646) (lf 9371846792941266337816) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 12819226783) (lf 1107974028415385612) (lf 12819226783) (lf 12819226783)) (node (lf 138003407855819) (lf 801717702841499660) (lf 138003407855819) (lf 138003407855819)) (node (lf 3514795) (lf 9224317875248083648534) (lf 3514795) (lf 3514795))) (node (node (lf 1523886) (lf 7822338308443889827870) (lf 1523886) (lf 1523886)) (node (lf 119310502125765) (lf 891801246972297238) (lf 119310502125765) (lf 119310502125765)) (node (lf 2105553) (lf 9224317869750525509644) (lf 2105553) (lf 2105553)) (node (lf 3506491) (lf 7748542329347709157414) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 11074117765) (lf 3162443) (lf 9076680887656518287410) (lf 11074117765)) (node (lf 1433647) (lf 9298113868637915480104) (lf 1433647) (lf 1433647)) (node (lf 119860593516738) (lf 909817295487451172) (lf 119860593516738) (lf 119860593516738)) (node (lf 16712081637) (lf 7453160223793056235534) (lf 16712081637) (lf 16712081637))) (node (node (lf 5301854223) (lf 3383707) (lf 9224471030620763357266) (lf 5301854223)) (node (lf 134702859460773) (lf 9298122883533751631926) (lf 134702859460773) (lf 134702859460773)) (node (lf 14027448465) (lf 1157560357452955718) (lf 14027448465) (lf 14027448465)) (node (lf 1675407239156768852) (lf 891795194289242132) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 31337759301653) (lf 7822338300747308433424) (lf 31337759301653) (lf 31337759301653)) (node (lf 1548475) (lf 88519813005320) (lf 1548475) (lf 1548475)) (node (lf 9076798002144061571270) (lf 7231871349203642138632) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1144052860663316666) (lf 7231862349700968775702) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 1315079681447624741) (lf 8855211860285916020764) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1515697) (lf 945844441963970574) (lf 1515697) (lf 1515697)) (node (lf 14832803997) (lf 7231862344203410636812) (lf 14832803997) (lf 14832803997)) (node (lf 3408153) (lf 7453367401470543560740) (lf 3408153) (lf 3408153)))) (node (node (node (lf 110511187370117) (lf 3359067) (lf 9003074055346641010738) (lf 110511187370117)) (node (lf 3288719405) (lf 9371909854331165917228) (lf 3288719405) (lf 3288719405)) (node (lf 121509793849541) (lf 909818394999078950) (lf 121509793849541) (lf 121509793849541)) (node (lf 68727060930605) (lf 6567788565847425204238) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 82209907429036952849072136) (lf 1116999922052169780) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 65424633159703) (lf 8043744296414825070664) (lf 65424633159703) (lf 65424633159703)) (node (lf 133605092909203) (lf 1108000967859552338) (lf 133605092909203) (lf 133605092909203)) (node (lf 9298262528114529304756) (lf 1125990074983677972) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 14698143901) (lf 7379409281792660979736) (lf 14698143901) (lf 14698143901)) (node (lf 8389107765) (lf 1157559253780561928) (lf 8389107765) (lf 8389107765)) (node (lf 14564384969) (lf 9224254817156718952456) (lf 14564384969) (lf 14564384969)) (node (lf 9445872513899808129212) (lf 9224119716864478986262) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1324087980348211239) (lf 7822338307344378200092) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 178126521466949) (lf 97867339808788) (lf 178126521466949) (lf 178126521466949)) (node (lf 14967070927) (lf 7305712370893166362636) (lf 14967070927) (lf 14967070927)) (node (lf 3178789) (lf 8707809048879858073636) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1946296333) (lf 3408241) (lf 9002956971651933814852) (lf 1946296333)) (node (lf 11879653521) (lf 8855256909476329340980) (lf 11879653521) (lf 11879653521)) (node (lf 8707854109071898083468) (lf 945853789087875122) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17114734767) (lf 9224173755661961019406) (lf 17114734767) (lf 17114734767))) (node (node (lf 29139004497941) (lf 7822104113566684741648) (lf 29139004497941) (lf 29139004497941)) (node (lf 135802505322647) (lf 9298276018015710412876) (lf 135802505322647) (lf 135802505322647)) (node (lf 121510330785989) (lf 9224002615577585745928) (lf 121510330785989) (lf 121510330785989)) (node (lf 140204310192311) (lf 1107983372787269652) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10478164998020239958036) (lf 7822230218754297856024) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 4228341807) (lf 1157532865769537548) (lf 4228341807) (lf 4228341807)) (node (lf 12765696389844770185290) (lf 639588114242846732) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 1056889) (lf 7748524306153106620438) (lf 1056889) (lf 1056889))) (node (node (lf 12416524455) (lf 7895990176750040891422) (lf 12416524455) (lf 12416524455)) (node (lf 963883583378350274) (lf 135250735710228) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1827037) (lf 8707754992490189996044) (lf 1827037) (lf 1827037)) (node (lf 3440941) (lf 7453367402570055188518) (lf 3440941) (lf 3440941)))) (node (node (node (lf 112710479093893) (lf 3473785) (lf 9076861042636729712710) (lf 112710479093893)) (node (lf 1089973376486105234) (lf 9372026952319524274228) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 13893197967) (lf 1157554859760517188) (lf 13893197967) (lf 13893197967)) (node (lf 16577896691) (lf 9002920913168100835342) (lf 16577896691) (lf 16577896691))) (node (node (lf 1252047979033116695) (lf 9371720687753653223440) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12416639157) (lf 9298239996915272777818) (lf 12416639157) (lf 12416639157)) (node (lf 65426781003847) (lf 891787497707831304) (lf 65426781003847) (lf 65426781003847)) (node (lf 9445854497302812229816) (lf 1062960569982205972) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12819095695) (lf 9371864807339775852568) (lf 12819095695) (lf 12819095695)) (node (lf 516157) (lf 141296773791758) (lf 516157) (lf 516157)) (node (lf 9224371956933029675210) (lf 945832893064839180) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3211529) (lf 7231871364596804927524) (lf 3211529) (lf 3211529))) (node (node (lf 59927477723149) (lf 8043735266125826129950) (lf 59927477723149) (lf 59927477723149)) (node (lf 14564270279) (lf 945844442500841494) (lf 14564270279) (lf 14564270279)) (node (lf 1876163) (lf 738668406630416398) (lf 1876163) (lf 1876163)) (node (lf 3440961) (lf 9224281855247157641254) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1122313) (lf 3457357) (lf 8707755013380910923826) (lf 1122313)) (node (lf 11879702695) (lf 7822230229749414133804) (lf 11879702695) (lf 11879702695)) (node (lf 59928551710789) (lf 1062939682818326564) (lf 59928551710789) (lf 59928551710789)) (node (lf 16711983273) (lf 9076473702282449567758) (lf 16711983273) (lf 16711983273))) (node (node (lf 113811198828687) (lf 878300893584719896) (lf 113811198828687) (lf 113811198828687)) (node (lf 1098979476296319140) (lf 9298140897932261146678) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14027399313) (lf 1062960573539254346) (lf 14027399313) (lf 14027399313)) (node (lf 139104933028083) (lf 1098960780235292692) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 84628054252200188107210760) (lf 8043735258429244735504) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1564859) (lf 738678858701897736) (lf 1564859) (lf 1564859)) (node (lf 9076798002144061472918) (lf 9076545756577952743432) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727732084845) (lf 8707601875600417259542) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 99517413531813) (lf 7527082315773431414812) (lf 99517413531813) (lf 99517413531813)) (node (lf 2105521) (lf 1157554856136638478) (lf 2105521) (lf 2105521)) (node (lf 1826911) (lf 8707601870102859120652) (lf 1826911) (lf 1826911)) (node (lf 3375389) (lf 9076680879959936892964) (lf 3375389) (lf 3375389)))) (node (node (node (lf 110512261177481) (lf 3539291) (lf 9224471013028577312818) (lf 110512261177481)) (node (lf 3288702993) (lf 9372080991117006307372) (lf 3288702993) (lf 3288702993)) (node (lf 121509793849485) (lf 1157540564095877158) (lf 121509793849485) (lf 121509793849485)) (node (lf 1639378441600868396) (lf 7748380186566983991310) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 114908697043081) (lf 981891933365026870) (lf 114908697043081) (lf 114908697043081)) (node (lf 101717107957911) (lf 8043735291414593568844) (lf 101717107957911) (lf 101717107957911)) (node (lf 8929206032956583854226) (lf 1099008062255956076) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 69827109511255) (lf 909818389160312852) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 12550660243) (lf 6715371531134182948888) (lf 12550660243) (lf 12550660243)) (node (lf 12685107381) (lf 1157562552315494408) (lf 12685107381) (lf 12685107381)) (node (lf 16711885013) (lf 9002902895471056437256) (lf 16711885013) (lf 16711885013)) (node (lf 14093889002893577470046) (lf 7748434234160559046678) (lf 14093889002893577470046) (lf 14093889002893577470046))) (node (node (lf 12215189671) (lf 9371864809538799108124) (lf 12215189671) (lf 12215189671)) (node (lf 125908377247941) (lf 108862456250388) (lf 125908377247941) (lf 125908377247941)) (node (lf 17114587351) (lf 9002812825677532119052) (lf 17114587351) (lf 17114587351)) (node (lf 3309861) (lf 9076897052742051069988) (lf 3309861) (lf 3309861)))) (node (node (node (lf 5167620109) (lf 3506545) (lf 9076861041537218084932) (lf 5167620109)) (node (lf 32439284441139) (lf 7822338320538517733428) (lf 32439284441139) (lf 32439284441139)) (node (lf 12322848423588720623630) (lf 1098976176418750514) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 17047617710) (lf 8707745986390446866446) (lf 17047617710) (lf 17047617710))) (node (node (lf 1243022086335823893) (lf 5829873768000938803216) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 9076653869361651925142) (lf 9372081009808703979598) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9003002018649834406084) (lf 6567680476157833232392) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1144050661371592886) (lf 945863679390810132) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 14832345229) (lf 7527091320773662916632) (lf 14832345229) (lf 14832345229)) (node (lf 8523341855) (lf 909815644810723340) (lf 8523341855) (lf 8523341855)) (node (lf 138003542139083) (lf 6567680478356856487948) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105593) (lf 9224263832052555104278) (lf 2105593) (lf 2105593))) (node (node (lf 11342749833) (lf 7896017198347805163550) (lf 11342749833) (lf 11342749833)) (node (lf 1646665) (lf 738678859641421846) (lf 1646665) (lf 1646665)) (node (lf 1826977) (lf 7748542315054057996300) (lf 1826977) (lf 1826977)) (node (lf 3195187) (lf 9076680881059448520742) (lf 3195187) (lf 3195187)))) (node (node (node (lf 918820095555379332) (lf 3187075) (lf 9224480031222948347974) (lf 918820095555379332)) (node (lf 33538661834773) (lf 9297996782744185028662) (lf 33538661834773) (lf 33538661834773)) (node (lf 14966972559) (lf 1126007669787672644) (lf 14966972559) (lf 14966972559)) (node (lf 16846348531) (lf 9002956941965119864846) (lf 16846348531) (lf 16846348531))) (node (node (lf 118208171548823) (lf 7822230214356251344912) (lf 118208171548823) (lf 118208171548823)) (node (lf 12416622761) (lf 9372063014101892137072) (lf 12416622761) (lf 12416622761)) (node (lf 65426780905495) (lf 7231799291609604079624) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727731871803) (lf 1062964968028782612) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 8191210140627843072142) (lf 9150666008041444212760) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 499761) (lf 1157515273717448718) (lf 499761) (lf 499761)) (node (lf 6241869853) (lf 1125976880844013580) (lf 6241869853) (lf 6241869853)) (node (lf 3440913) (lf 8707610890496253411364) (lf 3440913) (lf 3440913))) (node (node (lf 11879686285) (lf 7379508369780556333096) (lf 11879686285) (lf 11879686285)) (node (lf 14564270277) (lf 1157559254720086038) (lf 14564270277) (lf 14564270277)) (node (lf 2007269) (lf 891790796242714638) (lf 2007269) (lf 2007269)) (node (lf 3178821) (lf 9224317884044176670758) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1188972293469110281) (lf 3162451) (lf 7748542335944778924082) (lf 1188972293469110281)) (node (lf 12819226767) (lf 9297996777246626889772) (lf 12819226767) (lf 12819226767)) (node (lf 59928820162629) (lf 1157562554194542628) (lf 59928820162629) (lf 59928820162629)) (node (lf 136355549839560) (lf 7231862345302922264590) (lf 136355549839560) (lf 136355549839560))) (node (node (lf 113261375897743) (lf 878301994170105896) (lf 113261375897743) (lf 113261375897743)) (node (lf 31339772796967) (lf 8043699252721969889338) (lf 31339772796967) (lf 31339772796967)) (node (lf 185823237144659) (lf 1107996567665557578) (lf 185823237144659) (lf 185823237144659)) (node (lf 134706483601589) (lf 801730896981164052) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 119309428007049) (lf 6346382606463792283672) (lf 119309428007049) (lf 119309428007049)) (node (lf 16845856947) (lf 1157532865501102088) (lf 16845856947) (lf 16845856947)) (node (lf 8120901719) (lf 7453286321284087955464) (lf 8120901719) (lf 8120901719)) (node (lf 114852675792889672658288700) (lf 6567788570245471715350) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 99517413499013) (lf 9297969746852769595420) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630403) (lf 1125988427059118094) (lf 1630403) (lf 1630403)) (node (lf 6376087583) (lf 7305658327697637818380) (lf 6376087583) (lf 6376087583)) (node (lf 3490077) (lf 9002902910864219226148) (lf 3490077) (lf 3490077)))) (node (node (node (lf 900812294115631236) (lf 3408225) (lf 8707755023276515573828) (lf 900812294115631236)) (node (lf 7583703057) (lf 9371756733043346669614) (lf 7583703057) (lf 7583703057)) (node (lf 121509793800333) (lf 1157560355305472038) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127590573) (lf 9224119712466432475150) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7674638256168252850312) (lf 963886881576763476) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 135802102669463) (lf 9298122895628379537484) (lf 135802102669463) (lf 135802102669463)) (node (lf 46734814781461) (lf 1157562559026380908) (lf 46734814781461) (lf 46734814781461)) (node (lf 66528440148023) (lf 1107976775717404692) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 102265185861778) (lf 6641602569237720039448) (lf 102265185861778) (lf 102265185861778)) (node (lf 12685058221) (lf 725162012774154252) (lf 12685058221) (lf 12685058221)) (node (lf 16711884953) (lf 8707773004689676255240) (lf 16711884953) (lf 16711884953)) (node (lf 17114816735) (lf 9224173760060007530518) (lf 17114816735) (lf 17114816735))) (node (node (lf 31338833174565) (lf 9372026939125384740892) (lf 31338833174565) (lf 31338833174565)) (node (lf 8412634141899923931268) (lf 111059332055060) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 17114587295) (lf 7453367388276404027404) (lf 17114587295) (lf 17114587295)) (node (lf 3309863) (lf 7305712385186817523750) (lf 3309863) (lf 3309863)))) (node (node (node (lf 42334217707533) (lf 3277173) (lf 9002920943954426413126) (lf 42334217707533)) (node (lf 168229171806259) (lf 7822347327737772490804) (lf 168229171806259) (lf 168229171806259)) (node (lf 114912858300559) (lf 1125997774183022642) (lf 114912858300559) (lf 114912858300559)) (node (lf 1657395039200706640) (lf 7453376396575170412558) (lf 1657395039200706640) (lf 1657395039200706640))) (node (node (lf 1237015) (lf 6346391609265000529936) (lf 1237015) (lf 1237015)) (node (lf 1515577) (lf 9372026969911710318676) (lf 1515577) (lf 1515577)) (node (lf 1098999269653364932) (lf 7748272096877392019464) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 13872528070710259286072) (lf 1126007667169984532) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 34636696838159) (lf 7527172385566955733016) (lf 34636696838159) (lf 34636696838159)) (node (lf 17114325179) (lf 1157540562351046668) (lf 17114325179) (lf 17114325179)) (node (lf 138003676356819) (lf 8707502790911056789516) (lf 138003676356819) (lf 138003676356819)) (node (lf 3350935) (lf 9076707893861119770646) (lf 3350935) (lf 3350935))) (node (node (lf 12550791341) (lf 7896026205547059920926) (lf 12550791341) (lf 12550791341)) (node (lf 44535120453641) (lf 801729254424723478) (lf 44535120453641) (lf 44535120453641)) (node (lf 1810593) (lf 9224281840953506480140) (lf 1810593) (lf 1810593)) (node (lf 3391797) (lf 8707755006783841157158) (lf 3391797) (lf 3391797)))) (node (node (node (lf 7527046286980976582788) (lf 3309947) (lf 9003074068540780544074) (lf 7527046286980976582788)) (node (lf 64325255864357) (lf 8043699250522946633782) (lf 64325255864357) (lf 64325255864357)) (node (lf 5436448841) (lf 1157536168196784198) (lf 5436448841) (lf 5436448841)) (node (lf 16846315699) (lf 9076861011850404134926) (lf 16846315699) (lf 16846315699))) (node (node (lf 118209782145171) (lf 9371765723749927010320) (lf 118209782145171) (lf 118209782145171)) (node (lf 16711622825) (lf 141300532297761) (lf 16711622825) (lf 16711622825)) (node (lf 119311441649815) (lf 6567779555349635563528) (lf 119311441649815) (lf 119311441649815)) (node (lf 1702429936633724986) (lf 1099008059235991572) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 270353) (lf 9372080980121890029592) (lf 270353) (lf 270353)) (node (lf 1564857) (lf 882794047180668942) (lf 1564857) (lf 1564857)) (node (lf 6241755165) (lf 7231799293808627335180) (lf 6241755165) (lf 6241755165)) (node (lf 3178773) (lf 7231925407792333471780) (lf 3178773) (lf 3178773))) (node (node (lf 15906218149) (lf 9150395800859894513704) (lf 15906218149) (lf 15906218149)) (node (lf 1663051) (lf 1157562553255018518) (lf 1663051) (lf 1663051)) (node (lf 15906676933) (lf 1098956382188765198) (lf 15906676933) (lf 15906676933)) (node (lf 3293509) (lf 9076897053841562697766) (lf 3293509) (lf 3293509)))))))
set_option maxRecDepth 524288 in
private def p39157 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13403989a723022a2c8c1918522f5460e33080170ea61d5c54d85e307320e4c295918ea2f71d543a98a9d066a16040bf875715361d248bd51818eaa1d4c54e83350b0205fc3ab8a9b0e921a1c291917b8dc2464443445798ea61d6454c8755153a18bc50d918b0cc2005c3ab8a9b0e92178c2ee839907260e341d283b115161a1c29185790dc221a43b0882b099604a44ae80d122f544263a9875915321d5454e862d06f22d8402e915b134d19861bc87530eb22a643aa8a9d0bce1774330862f0c5a286c542918b23064604227804d00d601cc47f89a702fe08fc2c0833522121dd48c8c7610f3205428c5c7530eae2a6c2f1839907260bb48c5918f825225728c1c7530eae2a6c54585230eaa2a743438759153219843168a850c5e286c1bc8749072e0e34370886b0ec61ddc8c19171165e23fc2fb823f0d6244248c6c20d2313065c31051838ea61d5c54d8a8b0a461d5454e86870e921b8443587630eee1d6454c86610c5a2a143178a1b06f2179c2ee918322120fe42275109809a01ac47f817f221119861bc87530eae2a6c3ac8a990eaa2a743a48b2b23061984428876310d6462c8c48a8b0d0e148c37051898ea61d5c54d83791656462c1f987591532460c33088510ec61f0c64391890a56257401c8a070c1a07128c5c2eb05da281c01c895ca3130de459583f90ea61d6454c91830cc221443b1886b0eae2a6c3a485e30bba461e37091858d0a1382330c7530eb22a643a48660a30708f411f8a07006e23fa8c0c3790ea61d6454c8755153a0ec4542862d07f22caa8bfc23f2213122405843798bea1d4c3ab8a9b0eb21d542f185dd0c8a44241bc85230a4e2a2c53c83b109b145f611f84890cc945e6197872086f344243ac87550c8a191c3a985dd07320e348bc837922f7269c039815a86f318ac3a9875715361d6454c8755153a1d242f183990726160419a872122ee22141bc82eb05da1d84503895d109e04a43328039090a29e28bcc7530eae2a6c3aa8a9d0bc61774342868709b62a2a8bbc3350b021b84390917590d245ce4438884a2e3179c1cc839700d60302884d10922d945be8b583aea2db1d5c3ac8620a2d720043dc8194a2d31edc8acc83b0ffd44263ac87550c8e1d4c3ab8a9b153a22e41c991670be61a048848a530d121d643aa8647040a45628b3c6730be545963b48794a2c700c400351618b020cd40a8515f8192001a8aed0e710d1456e2ee8399071a056a8acc7530bba0e641c6915522b2056c4d351598ea6178c1cc8393071a03240618295024a2f3452980cf12b945563a988b90bba0e641c9838d179a056c4d3800722aa306c14d8a5304f231648abc31d04d145563a985e307320e4c857800b151604a4068895ca2a719fc19080c904e142963028675214945463ac87530ca9453e3dd876d90ee1db28a6c50707a9452e0658006a2930a040ca51478a9612828a2c7590eaa19128a1c249032e07728a0c37b0dbe44643f7512f892244ba89fc7530cad44f6246800721fe0e741fe513b8262001a89cc5fb034944b60c1912ca26f0e8c288512d8b1244b289ac18306760d641cd51338bf6069a898c6710be544be1d883fca25b16bc2f5512b8a6a136a88ec39d091a16bc893911d0bd6101c29a83c2969f2d345a7839aa2530ec42c58446a24f160c2c283c297532ea45d3839aa24b1fb41bd511d891a44742f55123873a0f02890c2ad12b5447e33786d2a23b0f9c23c511b8cee1b42859c1b105a51e268598788a2331d8c43551178b9a1e64443883e90871d9c42185cc9033174423c47d38afa18cc0f984270fa6211440c5115911e2232889c87b0f1144462fc83c0a21f092419f8197168b2d145a1839aa21b061487c85e307351f860a982870f3621b43f0510b8cee17ca884c197067e0a4a883c5f50be5441619f82490735440e3008607088904860c28120a2032eac5d6839a925306040c28928a1ff0e7c00350fd8bf217ca87dc5ff0be543e60c28126a1ef204441150e9866a43a287ac3a1081d43ce2fd85f2a1e319fc2f947e5911e1f92877c31f03cd43b639e86d8879f0e7c1e750eb8e7a1952874c74d0b020dec0a987ed21cf221c3cc47f18ea2198c1bd885310aa1fc2872c74d0ea218da871c887109d4386411887d90ca21f286fc39d07d20f3a86ec1fd00e9436e30285f2a1b319ec2f9481b911e206a1eac39f07a9435e2508827904e1a543ae8860a1ab179c2ee8007001a002422750d3872e0e3400980110419294633c8a508f8319fc18f870a8ebf1d7c3e050d18746433e33e85f2a19b0034003481190ca2042865c7f710ee1f523dcc75f0f7143261d0801108660f0a863d0a3103d42fe3ac8755217d1dfe43b877ea18b1a2434390c384ba42dc25050c19076209a412c84d104942fe0ff8646a17b0fa430f50bb8862191285cc4a304be42de413883b0fb542d666084bd18e942ce43d87d6a16300440034a518eae1d4c1c983850da21b4c28482d2949f034c5e64a478eb21d545238a4f0c5a2942857c5e30bba004c27050ad85522fea855c7d50f5f21dc3d750a98eae1d541c9838d05221aa2853c27b04b91f6642687d8a14b1d5c3aa828b0d51428e43b87f6a1431d5c3a985050da1427e0628006a13b21ec402509b8da20b2428850998a0e12e284bc60b1941425643d87bca1271d643a9821d0cad) (ReplayFast.packedGroup 6 0x58c00b8037122a05fc11f848901621dd43b087cd050629740cb8a290c5e0ccc0f942838ea6058c01c896f006e24543ab8ad10eaa2b4c344828282c71fc40078753117a1d5c568875515a6178c2ee8393071a058c34286890d0e297455e85c189b60c1e14a8287819a001a0b1c7f1001e01340c487570ea62b443aa8ad30bc60e641c98287122a058c4db807d0b020cd40cb8a5d05ce0c1c0679190860f05ec3f041638bce0e5c1cc80bf01021fc4026818915221d4c3aa8ad30eb22b343a485e30726019c51482390c5e0ccc5818b2b03e61f2c3e8876b0eca1e8c444812917921c844b7810d0b822fcc0b1816b13d50a1e3f8800f01420a1c0cb8078850f1d4c2f18399072629748c882838eae1d4c56882e70eaa2b4c1978759159a08fc0bf87f1001e062445e874907260e142958287019e26dc8ca87610fbe22141418255060e0dec3f7876310d61b74359913b000e2a8c061825705ae0de2183c7530eaa2b4c3a4917113d604b40978aa3158e0c1c2ba871ea2e31d4c45e835122e146563ab875315a20b9c3aa8ad3065e1d64566823f02fe22f43a487ed06f644ec0038aa302560d444f542878eae1d4c568852b05ce1d54569832f0eb22b34244823f02fe1fc402681890e9217541cc8385050e1f7c3b087750f1e1fb4056811506f6020406f815f02ee27aa8c9c5e707320e5c01b80c08fe31d4c2fd87570eb217741cc838d02b626dc3f88620a32304a44b74a1b90de1b823f8c7530fe22974548875515a61d6456685e707320e5c0cb819d03ae28a40608a1b1229463e2fd87590eae072c310518ba31e30e23f8c7570ea62b44173875515a60cbc13985fb0eb22b342f38399072e0e4c1c2918b214a1aa4337862103ae072c06082d5122a0de40bf823f09121af462e8c3f05461fc28c5c7530eaa2b4c3ab8ad10d12462a8c7c2d505560de28c5cb650bf61d643ab87530bce0e641cb862103ae0304597891501462e6c1118656834306843105181875645ee8b48190a2e344ec55151558bfa451284fc7570ea62b443aa8ad307260e34342868915370a6c52e4a998f32221c3c74a918bea4512545c76510a529e6295917694a70e5c1c68007033e00241064a1b829207a4317805b00fe2d824d3c7590eae188401c861e92bb1d643ab8c1b03ae189a47fc7590eae187a45cc7570ea61b4a427c6e107c61ac6437885510111aae35885ed0d5518a633d86d28af300240034427900e21b442843a78016001a1bcc7590eae1d543a987490bc6177454e8a991536109c53c84850a4e0e9c2bc8629143608e4317866510a21d8c403837915160f8a1bcc379009a1d4c45c895d084e29e42f38399072e005c00d80c111fd0de63a987591532109c53c84850eae2a6c3aa8a9d0c52286c31787490472199442787610f9a15e41bc8cb90d12294c1998393071a07cc0c4829a8c531d4c2bc87571536109c3aa8a9d07260e344d3868914a60a6c3ac87570342065c3144a8b874a1382542c7690f91269e3a98757153622e44ae82ed0af21d6454c842714f2149c24283790eaa2a743a485e70bba32e4370862d10de2a143b2880915160f8c4d383a5089d2a2e3a988b912ba109c53c8017003645c447f48b98ea615e41bc8a8b074e22e42f185dd07320e4c27084db024a434c0638006951715e41d387530eb22a643ab8a9b06f21d5454e85e30bba0e641c9838d143618bc65c868914a6138414d81290bf20034503c1d7034915e63ac8757084e15e24d3c04d0ea61d6454c87571536109c53c8527090a1d2417686e110d61d8c503817d0eee269c03388ff047e02c2503c04d0ea61d6454c87571536109c53c85270eaa2a743a4917722f618b447f806b150920562f183990726427c09243a78ea61d5c54d84270eaa2a7445c8a8b0d0e0e9c8888001002219848aa43a78eaa1d4c54e875715362a2c34387591532109c53c83790bce17741c9838d074e2a14227804d0cc232e43178a1b00d601cc47f89a723020bac173918b140d19863ac87570af317dc30f43a78c5a0e9c637442786f21d4c3ab8a9b0eb22a643aa8a9d117215e4542862d084e2a2c3438cb90afa31bc2fb86a70ce632a425f8bc88afb1d5c3aa8393071a180c35886a7078619d40098290884f2a441d287530eb22a642bc8a8509021d5454e862d0afa1d5c54d874907260e34330804d084e205440b87610eca213c444866506ee08e411e87211436281c34286892317294c884c197053519863a98579150a198400b85e707320e5c060910911fd2a4633080170bc6179c1fe87530eb22a643aa8a9d0af22a1431683790bba0e641c98bc9025213644ae810d17e6031c28381068af31d643ab85e30bba15e454883b10c4217dc2704a918ea61d6454c8579140e198400b8755153a178c1cc8393152218bc50d917111fe00648c74a918eaa1d4c54e875715362a2c343841106f232e42fb8a90a30b030c00345798af20de48c28cb9082218648c58a9187ae0de43a987570eaa178c2ea86b10d4e09cc33786730cea32f46548c5504b61f543ad87f7075631bc1f48c870a1e13bc548518b86f215e430c918519721d4c45c85e30bba0ec48b384d8a30b1d4c3ab8a9b0eaa2a742f185dd0d0a1a1c5459183876213822bcc661002e0de43a9875915321d5454e85e70bc61774317918b143645c447f8579089e)) (q (ReplayFast.packedGroup 6 0x231407e80070726003c1488a6f065e2f44004875715ee46544bc82ed0a5605f43a485e707320e5c0b580bf1236095c08a8bb116de2c443c882a7014e1d8c3f7837a84af1d643a9875715ee231407e800717a21afc573838d0726003c1488a6f002246544bc875515f2178c2ee80cf01a626fc56f806d00de04b409784d9094e018c3258aa915e21c3415986f704ae40ca5f4c5e30baa0e641c281770a2e06dc0dc809707a218641418bf7165e04345e640fd8ea61d5c3ac8af70bc617545f486bf15ce03f4065851297d31d4c3ac919512f2178c2ea80c301962fec289919e97a331743ac875307260e340078291183a2f4413c8a6e8eeb1d643a988c517d246143ba4b158ec221a4370477597d21d4c3ac919512f223141c9838d162a001c8d1877511724666064829491731d643ab87550ea6178c2ea8393070a1814852919905a61a9c1bc80e515ce12a445c85128eeb1d643ab87550ea629bc3ba860523321aa23bac7550ea61d6457c875715ee1a243ba51a38ea61d644628be9000e1d5457c875715ee4674537868923461dd60648774a347465458a87530eb225e44628be9000e46743ab8755233246862fb86a8a3331d643a985e30baa0e4c1c2866f0ce60b6c2899198a33f0394573519d87260e340648290a17f0e4c1c6829a97d31d4c3ac919512f21d5457c875715ee178c2ee839707260e3400780090022077431085f716e7138414d8a0b95be282c5374b15962a2fa43ac87530caa119c5f6804916e52f962fc861e962b2fa48ca8b15001202cc1f9803c962b2fa43ac8753118a1d5c58a800f03fa001c0f285fb0c3e42fc1f48be508d204f487a4be597da2fcc2f385dd17ca111420b8062a337033414a4be997ba18345f44b15962a2f743ac8753072e0e4c0ee8bd90382284289fc759227d466657380e506f1465e2fd861ea32b45c4061917923231d643a9918b918a001a8bcc5e307320e4c0048128a2e30e641c985e30249445e88b8150a27321c44228792a2672cbc1ee8c72a1c71d643a982290cad42b619a8152a13f1a248bc4c5985ce1b825cbc1bb0c4d1dd662c8c3b07260e145fb82d30ee92c0e3ac87550ef317f432347658eca1de257ec88f0f452b4608c8a9902a52b363ab87550ea619bc36886d30d52138c14e8273158f127c560d0b704b527ae3ab875313d52af65f98c5507260e1416b8cbd055a0de24b7c5e30baa144c4b78766955b1d5c3a98393070a0b4c16a866f13d71434368496f8eb21d5c3a989ea85671d643aa8753056625bc57c4aa3a2d20eb254dcc55197a0e4c1c2918a9523030448d4a5d8c0a069a527cc75082e3282514c97d0d7e25d24f5c9b70c5a2bdc35f8ae6936f1d5c3aa875315f61afc576496f8c6228da159c7590ea60aca45ec7590eae189a3b3cc5d215a30fa159c62d0c6628ca0b1c7590eae179c2f183fd0c3d018e4db85f70eb21d5c31080630ea622f400380c913d626dc2fb868502c61d4c3aa838d072e018c45e875715a21d242f185d507320e4c1488a5d0d520a0c3378673077e0fa41fc850f03ba04a456081ab12de147c0be86e110ce21c43b587670fc61e4c514837901ca1afc08a8c1d04f20aca514c393070a030c16b49eb82c61d4c03188bd0eae2b441c9838d05ce0b8c52e8379000e098c14849b793d626dc0b187530eaa2b4c03188bd0eae2b442f185dd07260e3414d881509b629744b78abd14171a2452749eb936e1d4c03188bd050d26de3a9875515a6058c3ab8ad107260e341498a5d122b1a24444cc1b18b209e45e647ff87f20efa3f8c3af0f9b45a40c947cb8bee45b23bac2a906f106863a98063117a06840034665843606d20d0c75315221d64566875515a60e341cb8163041a28a43178c1907262f2406481a118a9018e0b18a910ea61d545698759159a1d5c2ee8399072e0e340318665041a28a43178b611656056c4db805b122a00a401586268ccb018c0b18a910eae1d4c568875515a61d6456687490bc60e641c9804d0012427c5958afd025218bc4b78a290a560bb403286e1122a21cc11f848901621da43be406382c62a443ab875315a21d545698759159a1d242f1839907260e3400b87cb025225bc29582ed0cca24540328063145226dc3178bc922ee033c3428a9a8ccb1d5c3a98ad107320e4c00b85e30f9604a44b782ed0a560044026877514162a443aa8ad30eb22b3411f848900362ab430c8665145201b44db87cd14ba0a0c3f0c689019e2f323e6c38d02c61d4c45e839305220a6c3aec6750be519963a4862f03e61994637885107561d8c3ff886b0eba1b843db868903251f2e00b8393072e058c3a9877514160774548875515a61d6456685e707320e3410680c1145224543178b6100b6028c4db8b970436078409680988eeb005c3a985e70bc60e641cb83930eea030448a801923211dd63ab875315a20bac0dd801702c61d545698759159a1d242f1839907260e34094896f0c4214ac00c85f7122a0a6c032806314ba28a44db86890c5e45da0d0c29104f229720b1c7f1001e058c89c877502c61d5c3ac81a08eeb058c3f8800f2265058e3f8804d03121d4c3ab875515a61d64566874902c62ab424281f31452066c30f42838eae1d542f185dd0d521aac33984d883e708e4317833303e6199487187cc82c71fc402681890ea61d545698759159a) (q (ReplayFast.packedGroup 6 0x29c052876110561d543a9875915f2160407d88c50eae2bdc2f385dd090e113c1d283b115be1a1c29184cb01a225e415390d4890f029c00580a50ec2178c2ee84870e1a464406584d88e1b029c1fc81688b47030c5f6448780c6002c44287550ea61d6457c83350b021d5c57b874915be1a1c2918721090e20ac3cc858102f642b421184ca890f1d643a988c501a225e415380068783181c1e042a787320e4c2f180c3024905a605381d71179029e3ac8753014a1d8407b8adf0f3205a405387530eb20e641c985e3025225e40678a6f0bce0e5c07d80c112362ac445e80f3032e016c51941698ea61d643aa8af9066a160407ec17b029d03e63a987590bce0e5c1cc80fb0182246c2f1839302522c4400d897881ef1d4c3ac85e7072e0e6407d80c11236221441587990eaa2be419a858102f61d5c57b87490bba1a1c29187210c5603c485684cb00ba0e9422781a081e31d643a985e307320e4c06880f081e71d4c3ac85e7072e0e6407d80c11236178c1c98b0b003603c60948978814f1d4c3ac85e7072e0e6407d80c1123602943b087990eaa2be419a858102f6029c1d8806300ba0542053c5fb231e1d4c3ac85e7072e0e6407d80c1123602943b088850eaa2be42c0875715ee1d242f185dd07fa1884053805b00ba28cc0d08197089e29bc315909e814f178c2ee839907262d0409484d909c2031c28390a5155a041a052c7550ea61d6457c833502f603ec3ab8af70e92179c2f185dd07320e5c3c78869014a29bc05389790a560bb408b8115002e03440608adf1236006400d8a11156203c40c481971466016c8c38237074a0ec403184830fa503c63a48393071a03da053c5e307320e4c09280fb0ea61d5c3ac85e707320e5c053891b018200cc01a8626814f1d4c3ab875915ee029c57380f305d603c450840f38ea61d640528a6f014e2b9c3a987590e9221a43ab8af70a3e178c1cc8393071a04a4079800b01ef0a6c34286e081e70e4c3a987570eb22bdc28f88c50e920e34003881501e60a5434286dc81e30e641c985e302521d4c3ab875915ee147c41f875515f216040bd88c50e9200e40168ab1090e17342d189f301e2001a053c7530eb21fb43aa8af9066a05ec3ab8af70e9203dc07a80f913e60de4171835306f61d4c3ac87570bc60e641c98129014e03f448d80330c4d03f63ac8753118a08ec508802d000d029e3ac8753006a00e448d823b142102963f687a50f1e1d543a9875915f20cd40bd80fb0eae2bdc3a485e707320e5c17380fd12f20a9c2e1851f0a4e2b9c558917101ee03e44f9837906a60dec0b48081017a246c05387590ea6178c1c98373047602945088169007227cc07b90f8814f1d4c3ac875715ee0a9c2938ab10a3e2b9c2e1878f01fa25e417387ed0f4a1d5457c833502f603ec3a48b4101ee03e44f9837906a60dec0b4823b014e284401c8b0a854f1d4c3ac875715ee0b9c3aa8af90d1221a4143c7490dc103ce3a987570eb22bdc07a80f315ce1afc1bc40fd85ce05ec29580cf022903ee3aa87530eb22be43ab8af7009a46544bc817d0a560bb43f18a6f050e0a9c14380fd0ea61d6407d89f3232a25e40be88c522761c340038aa9110604cc1a8876b15e21e8c2cf81648e1b1d543a9875915f21d5c57b87e314de1a2419780fd118a1d2489d8007155204cc57885750dee1c7a143c7550ea61d643ab87e301fa03ec4f9919512f223141c9838501be038c0708ae706f20a1c16b86cd000e032c12b870d0c061aa2143c7590ea646544bc80fb13e6038c57380df01fa1dd446285e30baa18a414385128c531d5c3a982c70c511f8e3ba918f233a1d4c3ac80fd23151f2e14384d88f8b21543e244a782fa2b42158c7570ea6447a117c7570eaa134433986a682c721b43c840fd8ea61d648ca897907260e34007801101fa17dc14182910ea61d5c3ac8af7232a25e4007801101fa1a14176852b0e921f2c370886b0ec61fbc433876b0fc617dc14180fb13e61dd40d5825502c60de40708353056103f63aa87530eb22be43ab8af70bc617741c9838d16e503ee3a98759118a03ec06480070022003c8ca89790eaa2be43ab8af70bc617741c9838d16e603f407d86750d0a1d4c3ab875915ee46544bc82ed0a561d2400087cb0dc221a443587610ec61e643f7816304e21d4c3ac919512f205f4026875515f204b48b089be82c71dd43a987570eb22bdc8ca897905da05f43aa8af90e9209840d88aa914860ca41a7837b046208bc48d8065146503f607d86750eae1d548d040fb8eb21d4c3aa8af9118a1d5c57b8393071a0e1407e816305ae03ec003800f00220a445378689111217dc14141638ea61d648ca89790eaa2be4462875715ee179c2f18393071a129c00390b1001e00241488a6f0d121c3433c90a107fa2ac40b185f7141744cc645470d8eae1d542f185dd04ae136435544a78ea61d64359875715ee46544bc82ed0a5605f4026875515f21d2409580cb137e095c2c083350d0a05448ae86dc81fb1d4c3ac919512f21d5c07e86d30cde19e412bc7550ea61d6457c875715ee178c2ee8393071a0a5426d8a0a81fb0de43ba87530eae1d6457b919512f21d5457c88c507260e3407e8007001e00240088bd105221afc5378ae70d12095c5f442a7937e160406790ad1532045212bc0df0eaa1d4c3ac8af9071a) (ReplayFast.packedGroup 6 0xbb453c41a18cde17ca07dc2a7073e1d643ab85e70bc617742ea80fb214a07fc2918aad06f20ac454d869f000e030c06586410a26068422791890e191d6e3ab875314511c361cf87570eaa1aac36ec3b107a51a7e0cf80130505190606180cb12dd148e8c780fa89eb03945fd40fb871a0a9c1cf87570eaa178c2ea839301f617cc339866f0cea0a44355828307620ee41e9800709a3030c28944cb8bce1774581844f090f180c2f942a7872e0e3430285fd04190a1e1cf85f2850b0e7c234840e84af0e7c0638673213108c63b487ac81f70e5c1c69155041903de05388dd00c223ba053c05d00be2642052c38d01f617741cc87530eb202940ad89be814b03ec3a987590bce0e641cb8393071a0e1405280df01ee0304886891b12f2029c031805d1616043459e40f98c960acc5b040a9a28a0832053c7530eae1d6457b8397070a0e341c980a501be03dc88689790bce0e6407d80c11236029c3aa8af9015203e4343868915be29bc8948ab1117a006c585805b221228ca07cc5e701f6029c2ee844b0c561d4c3ab875915ee0e5c1c2838d0726029406f80f7221a25e4176852b0eaa2be43a491768153179c07d80a70bba111c22585ff0c561d4c3ab875915ee0e5c1c2838d0726029406f80f7221a25e4176852b0732030448d875515f20cd42c0817b0e92178c2ea8685045e1c844428761107e21a436e86b30a262b9c27984f516be2ca405485cc81ef029c05280df0eaa1d4c3ac8af9066a160407d88c50eae2bdc3a485e70bc617742ea801701ee2b7c11889790a560bb4142868501f20684894844b088e18ac2688721110a1d8443486dd0d66144c57384f309ee0f4c64140f9850a05ec3aa87530eb22be42c08335002e095c0a8823112f21d5c57b852b05da03e40678a6f014a037c07d88c50bce0e641cb838d00ba018448d8a33017a0a1c106800b032e001c33288b8850f10448aa82858eaa1d4c3ac8af90b020cd400b80f715be08c44bc875715ee14ac17680f90bc6177414242578eaa1d4c3ac8af90b020cd400b80f715be08c44bc875715ee14ac17680f90bc6177412b8685050b13841c980cf14de0e3400684db052a03348c842578f321d8443487530eb208c44bc875715ee14ac176828681f305ec07c4231814a037c8b840f78ea61d5c3ac8af70eaa2be405280df066a16042f18399072608c2053c0a501be1d543a9875915f20cd42c0875715ee178c1cc8393014e005c07b8adf046308c409289788463148c0bd82ed01a203e608c8a99029d03de05387590ea603e45788569014a178c2ee80f709b21d643a988c5219903de2b480df0eb21d4c46285e30bba0e641c98385019204e409284d909b627cc1188978814f1d643a980f915e215a405280df118a178c2ee839707260e341c2910d12f203dc56f80a7019204e412b84d913e608c630180e101c60de457382d70d9a17ca053c7590ea603dc0538ade81ef1d4c3ab875915ee0e5c1c2838d0726029406f910d12f20bb4295875515f21d243438b1501ed029e3a98759118a001c25d87530eb20e5c1c2838d0726029406f910d12f2179c1cc80fb0182246c07c8af10ad205a4558801b16162ca402e84a10342207c053875b163e1fdc1d741698bc617741da84d881f3029406f87550ea61d6457c8335029223143ab8af70e92178c2ea8399072e0e4c1c683850a8203e42e185c50b36167c2cc8ad513e62b9c0bb80810126025c234891b1486144428b8231019619e43598145000e12dc0b48255054e44344bc82ed0dbe1b4c43482610ec229bc3ef8689019e0a12153c0a501be05ec3a987570eb22bdc3a485e30bba0e641c98017001a02bc09284e10eee25e4342876305da21ac36e41698eb21d4c07c859915ce029406f85e30baa166c56a83850732167c4f9817708d2144404b85170cf223142a080cb096e17740f1840d054e19040ff84312152138207cc54102921d543a9875915f203e455481450dee03240b440f9863a03e2153c0fb0eb21d4c46285e70bba103422780a7000d03e615380a501be03ec3ac87530bc60e641c98125167a03e44bc42a7814a037c3ac8753118a178c1cc8393071a04944bc80cf01a229bc56f8291052a181434f85f282d30ffc3aa87530eb22be419a85810eae2bdc3a48393071a153c417876b11061c7c3428689052a29ba07cc7530eae1d6457b82ed0a561d5457c83350b0205ec07d87490bce0e641cb814f0f321d843c7883f0232173400b80a9152103ce8ba86dc81e3129426c40a78eb21d4c00683b307722ac456f80f101f102963aa87530eb22be42c080a50ec20e4c05387490eae2bdc44280f30c56427c537838d066a1c84342829a81e705a4052876101f61d643a988c50bce177422782a7090e435407b80f315be0ec4558448781f6030c5a042a7854e1d4c3ac80fb071a0e5c053820d1466179c0b488c50732016c0f6891b17b2030406190d4854f1d4c3ac80a7014a1d84442875515f20cd42c0875715ee1d2484f872114de1a1485f4169814e03ec3ac8753072e0e340318169041a28cc159806116c105a605380a50ec222143aa87530eb22be42c0875715ee1d241c9838d0c56455484f829b14dd029e0538601228a1d643a9875515f21d5c57b8335014a1d8444285810e92029c31587210d0e2b7c34281690bc617748c140a782d2)))) (q (q (ReplayFast.packedGroup 6 0x284c4bf82eb02fa14ac0b4851715c615f451b8067138603442538119065a1e4c5398845217e1f1c0c481c68afb1d4c3aa8ad3004e02943ac81e90c62192c65c8c6f02c22f2228bc0270bc6177427041698eaa1d4c3ab8afb0a56013401385e30bba01ac0348a3713860cc40b484a781a215ec2534481802e009c3aa87530eae2bec05283990bce178c2ee83970b96171c2448481123a2b4c05e8037006a01ac034804d142625fc51b89c305d60cc425380d102d113d605287550ea608f411f8a13006e24720b0c0270eaa1d4c2f185dd074a131c0b440338ea61d540b0897f0eae2bec5598527014a121401387590e920e4c1c6862703ae00cc14d891d14e608fc17386630c3e214c2fc88550566286a0b0c16101be1d543a9875715f62acc29380a5090a005c3ac874902fa0bb408b87930f2a21143fa8871101a1b841f183a50c4e075c159c0270eaa1d4c3ab8afb0bc617741c9838d05361384131ca730d162b8a0b0c7530eaa45c44bf8ab3002e1d643ab862703ae05843aa87530eae2bec1768027014a1d242f185dd07260e3414d8a7304c60acc5e683a501a605a20b0c7530eaa45c44bf85d5070a0e640bb89f51566005c013895d17b205845bb42638eaa1d4c2ea8385073205dc4fa8281174a2dbc0b0c16104c5131665c8c1905022f22131c1790eaa1d4c3ab8afb0a4e029424280270e92178c2ee85d505da038c57685170d661b7c435886f10e221b442a8845108220243c985cd07c6046426283a502d31384571402f9646028c5a9402d90ae21143bd4029847e122405640278bee1a143aa87530eae2bec3ac8749073217741c6802700521984016815b138600bc4bf82ed0a561b84435886d0eee21440b491930c4105a60bd8017014a1d543a98749072e0e3448e803b047e12248be81d702d202c2017c0270bee269a016c0270bee1d543a9802d134e25fa016c04d004e005c34287550ea61d5c57d80a50e9205f4176852b0dc221ac4368777005a45fc48e402d8eae009c33085f70eb200dc3104029804e005c2fb86850eaa1d4c3ab8afb118e02943ac8749073217741c68001001a0024141815b138605ec0178ab30c4e1214293802d005225fc48e82ed047e1b84435886d0eee2144058917d00b618ac5298a36805f1d543a9838d0bba0e64004815b138605ec00580170d0a1d5c57d80a50e920e5c017802b12fe2474176852b047e1224370886b10da1ddc42880b122fa05a602d862b041a28da013c5f70eaa1d5c1cc85e70bc617741cb8393071a04a4330816909ea0a0c1fe802722da098c000800f0522077433a82c50d4e041c28384d889eb1d543a981690cc2231c26582638eaa1d4c463918482d319843aa8753118e179c2f1826302d20ff4265c3b3076a15f20b4c2630cc21d543a9875715f61a141cc83930bc604a44bf82ed0e9214ac370886b10da1fbc420817d0bee02941cb838d004e0fa48b6800f05060a440ee86750c521a9c0b484cb0e1a2a7413081b115562914119834f06f60c9c19289c300da28da265c0a50eaa1d4c3a483cd094a2b5c57a847b0b3617342bb8573138601bc56942638cc21d543a9875715f61a141cc83930bc604a44bf82ed0e9214ac370886b10da21442fb88c70bba098c1f4916d09960f3456b84f50cea1a9c26c84a9000d13d6052847b0bee0a0c3aa87530e920e4c1c68291032e28dc11c86628997098c33083e90ea61d541cc83930bc604a44bf85f7118e1d5c2ee84cb0cea1f2c35342638cc21d543a9875707320e4c2f1812912fe17dc46385e70baa0ff4117851109ea19d435486bf0e1a2a7413180068d7f1d5c3a986d089eb178c2ea85110eae1d4c265c2850cde1b42142c7550ea60e4c1c2828487730bac1768a13007225fa159c4850a4e213a142c2d705090a9e84981dc850b1c3454e40fb8cde03de2fb85f281e7215c33140a78436027a013c0fb073e1d643aa87530bce17741cc8397071a056c05380c301e6018c32580f901ee02f4060816b000e1d4c07b800d004e0a9c283810481e703cc27a40f98eb21d5407c806281e71d5c3aa8393071a0acc00383b900260a4435540a78bba03ec1c6839902b60a14053839f01e60de41c9838509ea0acc16b866f09950ace30187570eaa19d406486a70772001a053c3990726178c092838d0bba056c3ac87550ea6179c1cb80630c960acc5e48bf316c2029c153860307d60304595810d11a90fae1cf800d07d60efa153c2b319522f243a985e30bba136463784bf13720184516428581f61d643aa85d507320e14065822f09ea018c32582b316c231bc20c8c990ad20504142817681e703ec14e82b101e619cc065822f09ea018c15982a709eb179c2ee8b03089d08be301822e854f1d643aa864b157a053e18e827081e70a7415883990726178c092838d0bba056c07d8685014a1d5c3a985d50a2603cc38684f50c5e053c4e082a7137913d63ab8753146a28bc153c6bf09e9053e14e82b10bc61754289868501f60e342ee839902b60e4c09280f30e1a05f41cf87590eae1d543a98749054e053c57580d101ca2b845f984d90dba192a386c7550ea626dc27a8aec854f1d2415340f3814a1d5c3aa87530e922514493897d12fe25d43ad83330b020b8c317851f01e61c82320c66f159a12ec353414f8b020cd4390814f1116148e422879e854f) (ReplayFast.packedGroup 6 0x17e00685f90ffd01762ff83be806b17fc1e1403384f60a047624027871a0e4c2ee85e307321d4c3aa88c7004e01fc019803512fe1384057805d15c6056c4e180d514e60a6c14a800b102900d601a805d806601fc01387550ea6231c1428bcd000e002c159403580fe009c3aa87530732178c2ee838d09c202bc02f403380fe009c3aa87530eae2bec1cc85e70bc617741cb838d015e030448e817f0066037c01a897f05da14ac02e886d0f220454270805f82b6017a01ac5e307320e4c09440338ea61d542f38397073202bc060891d02fe01fc3ab8afb0e92178c1c9812712fe0bb4295805d10da21ac3c886e100662acc00d8b1f02c20462019c7530eaa0e641c985e3024e25fc02e886d0f22179c1cb80af018224743ab8afb0a560bb40bf87590066284c31080190bf600d408c40338ea61d542f38399015e01fc1c985e3024e25fc1fe80330eae2bec3a4852b05da0174436886b0dbe1acc37088c70c3202a407c800722b60c1c4e140a98bce0e5c1cc80c10bba0e4c1c6838503ba086c0dc809d05ae11a418e84470152078207cc0270eaa1d4c3ab8afb033a42bc131405d8ea61d542f38397073202bc060891d00fe02940bf803301021d243bb8851005201748be40af81f200cc04087550ea6231c05283b9002e02cc003891d060e05fc11f8489015e270c3b9913b025604cc4478aab13ea2bd43d183510b3e059a1dcc02707260e343a987550bc601fc2ee84e115c61d5c57d83b90d1629cc14a80f9118e457a1dcc7530eaa0e641c985e3025225fc01380f9118e2cbc5e6810d230a2fda07cc07f0012003c07c43b58cee1c2a183c07f004e1d543a988c70bc617741c9838d09c22b8c14280d501a229cc4bf881505290a163aa8753004e178c03f85dd09c22b8c3ab8afb07260e345e68bb50d1612f4539919b178901fe03f80270eaa1d4c3ab8afb0732179c2f185dd072e0e4c1c6800d0022004c0ad80c1053604a44e1891d14e625fc0678bcd16221a2c00d8ae3076a2aca03fc7550ea6231c003807f004e1d543a9875715f60e642f18393071a0c1c5e683f9025225fc1428ae30d164664539407f860e0fe403f4285804e178c2ee84db0956033425480c70d7e0a12183c5f911fd071e10d81e680bf2b8c06889c2806700cc02f80b18eb21d5c1f48be480bf009c0588b9b00be0aca0cbd17b075902c602f803301620fcc1f480f9804e1d543a983990bc617741c9838d053604a415984e114e625fc5e680d315c502c605880a50eaa1d4c55984850eae2bec2938033078a0f84405884510e2017c01387590e920e4c1c6861f0bf20a6c1598c5914e502c63aa875315660e642f38397002e02fc48e80a30161017602687550ea6179c2ee862b22b6113c4e1805d15a5017e01987550ea61d5c3ac83990bce0e5c02f891d017e0fcc8cb405f8066017c1f9805f001602840eb803e80bf00cc01387550ea61d5c57d88c70bc617741c9838d00be013400780b1156603e45e683e909c22ed457184bd0d162f141838a7282d319e485040f98eaa1d4c02680b100fe2aca058c7530eaa0e641c985e3025225fc013875715f6029400d80b1165e0584588405f8ea61d541cc83930bc604a44bf8189004e17741c6815b02d2270c06880cf15c629cc270860700be016c51b819722d9017e1d287550ea61d5c57d80a507260e1458580b100322acc50983b1221e03e2019c0270eaa1d4c46383990bce178c2ee839707260e3401980bf123a017c0e3812902b625fc4e1816901a2033c57185c114e5071e02f87530eaa179c1cb8399006602fc48e85e30bba0e4c1c6812902b625fc4e181c7002600d40b4cb3d1622028c5b740f3886601da02fc7550ea603cc4e1804d0bce0e5c1cc8033017e24743ab8afb014a178c1c9812912fe05a40e383a501622acc1dc80191426017c5dc860d21262eb21dcc0330ea61d542f38397073202fc48e80f31386071c2f180a50eae2bec0268393025225fc1d280b1156617e40b487591622017c31040b18a56122411f817f003602c41f1877d0fea20320e3c7530eaa0e641c985e3025225fc01385e70bba0ff42708ab315c6006c0688b1082d3009c3aa87530bce178c008800f07fa0acc5058ab281e71d543a988c701e6001c008806f00da15f451b40f38eaa1d4c0798ab30bce0e5c1cc8033017e247400080270eaa1d4c46383990bc617742ea8393025225fc8c280cb0266006c26d851115ea2ca4571849b15d903ce01985e30bce0ff4008807f0ea61d541cb8399017e247446385d507260e140948b1112fe00648c28a1302ee2e94003913f13ea038406490b3153901fe01387550ea6231c1cc85e30bba0e4c1c6812912fe001c06580c922560a5457180d314e5017e01387550ea60e4c1c689c301a2033c5718a7307620a6c0cb807e806b009c3aa8753073217741c9838d02b60a6c4e180cf14e500ce3aa87530eae2bec01983b9006613d41fc84810ea61d5401a891d02fe005c07988450ef602c40b488590fea1f24429885510de1d5c57d874900be284c01c81d712fe14ac15986e082d302943a4866280bf06ec02687590eae1d543a985e70bba0e5c1c681c7031218842fa844f041a2b4c02f8a3681e700cc1fc848109ea02943a480f2806b00cc1fc84f5002e009c3aa87530eae2bec1cc85e7072e02f401b8035009a)) (q (ReplayFast.packedGroup 6 0xb5a189c3130635211613e825a9083181c3e3483f892602fa18dc31b073520f639f865490771a4c41cc76b0fa920c61b18176905f105c1d5482d89de13cc788482b882e205e25f83ae902b138c22883d4901b06ec0da480ba1821eda404c47507a1201e1a3872e900b09e43f947ff898209f456347f7897e1f0a3fac27b0fe7096c3f7d0ab03291fb63fd87710c791fae1ce8671090d1fa613981e903511f8e1cf87bc8fbf12f424f47dd8e2a197431a47d38c0e0f0a3e8c60700260f0a3a6c39f0e991f2e33f83210f93032413747c7802606a23e1c49f0f83431c1d747bd8ce2436a3c4c25b0f1203b23d6c39f23091d36007918481f305ec07c41f38e9a07ca3d5c17b21d11a7e302869e8f470bdc882474b85e242ca370c74f0dc11b7e3a786de82a305ec0a8414b82f6052a0a6c17b0299054e0bd81528e731d2c39c47378e961cda055c17f015502b60bf80ac8cbf1d4432f411582fa045208bc17d022d1c7e3a6871e8f431fd43d0479f908a1eaa3ccc7e90fb91e363f4878c8f0b1fa43c2478b90761e2a3c1c83b0f051e5642a88168f2721543e8479190da20b23c0c86d100d1df644388308097223c025477b911e20ba3bac84d10bd1dce42687808ee3219442345ab90f616aa3b7c87b0edd1dae43b885a8b9b21042e64769907e17323b3c83d0b9916ae41c85aa80971dc40254179873a42c20b2c17902c9059e0bc816682b701b40ad4127830e049a079c01101e50f0600983c080bb0e7402e44cb873a132a01ac39d006900a60bf80288ec71d448be4761873a449a3adc535225d1d1e17b91428e77003c86e4731873a4442060c187018102ee0c380ba8173061c05c40bf830e02fa1dfc39d077d02f60c380bc88170e842054177830205da1dec39d07790f0e1ce83c2896b0e8c25a44b3874612ca258c3a309610eee1ce83ba87a70e7c1e943d1873e0f4225bc3a3096d12e61d184b8825306140944123830a048a092c185024910261d08408881b0e84206472f8eaa1cc2377c7570ddd1cb63a987468e571d5439747298eaa1cb2390c7550e551c363aa872880bf0e7402f437b838a0dec3f786dd90da1f0a35fc7eb06f51a8e1bd87f50fe51a6e23a83d4893702cc03c440f818605ac0a343b58e2e131c1408a66876710cc10643998742103c09d809e853f08140f241ef843606e208cc1030d9a041207fc3230eaa1d4c1da402f8eb21d5c3a985e70baa0e5c1c990930caa195c111847907421a6c08c86bf0e1a030c0178b7b01fe17b430f862103de07948b181dd03fa01145a441ef8eae424c3a987590cae088c2f386550baa11e434d811907421afc01780ff0bda187c1eb8c37184630ac07d8c3b0e42310438680c308a21d542f1830503be191c61c871703de21ec40283cb09c61b5c14e825f0fba1fa443188810dfa150424d840d0d2a4354351827307fa0ecc0d441ef8eb21d543238c390e2e1d5c310861f0742179c2f187d710f2429c12e86fd180609cc2a081d7035210341d983fc805f424c34d87530eb2195c11185e70caa175423c81190d7e1c341d08397071a07bc0f2802f0bf617d42fc820d0dba00c60049184805f179c3a987590caa175432b822308f207bc0f290930d3604643068b850d7e1c341d087570c3e18841eb81bb053e21ec3b7803103ae07f4591802f004500c61cb839303ba00c48c2429f83761d4c3ac86550cae424c11185e70baa11e434d81190c1a0e8407d8c8b03de07940f486bf18922e143d8818f181a07f40228b5283df424c3a987590cae088c2f386550baa11e434d8119041e183464186bf18920e8407d8c8b0e42324c57f870d01861acc3ab87550e92178c18281df073217b430f86210c8e06ec6438717004e1d6c3eb87dd10f61fa43de884b110206bc37e829f054615042a4840d0e76104486a888d0c7a18d41fe888f047210cc3f58b5303de0dea3adc25d04fa2ee21ccc3a10eae1d4c2f986d30da217ec2fa829d09c61a8c85c8541081904661cc838514a219e40658569063a09c416481188e431d543a9856d0cee1c22386c7570ea6178c2ea8393070a0b4c28886d681ff03ec61d8a51186e308c3ab87530bc617741c9838d070a17cc36986d10bf617d42fc82d301fe300c1498c390dba309c26b80070d4609ec25e800914ae108c5a446f9860a42e20c7c27b031d1b763ac87570bce178c1cb839303ba0ff431346a3872e0e4c35190d503b91afe3ab87530bc6175434d867b21361b4a34dd0930d3630fc3068c8e8d471d643ab85e70bc6189c31085f50bf243541fe469b8c16182461546638eaa1d4c3e0457d8afa3102330c9df011623f2314c3990bce0e5c05f800901791706032820c877317742ea80cb0add0de61dc83770eaa0de41dc86f5152d167e3ac8755014a2bbc37a8aa48b3745e48ad457d98c20aa45ff451789b21a9a254c4a917ba1d9c1568c2289eb1bfc87084a28957030c0b5810889531d9c15582af17c1129e0b5809e890330dc1558c5087c730e465e82ab18a90ee63aa837914ea1bcc53b43778df21bdc01343078eaa018c55086f3153d0ace50e86f514610a165b5841d197d098e5628ac30c5e288a0b0c69b0d4617ca0adc34500fd049e12580bc82330e8c0a384b90b7205da07cc1670f46223c3b98797015a0ddc0a840af892216142f540a98ea2198a03fc18302b5) (q (ReplayFast.packedGroup 6 0x179c2ee806f089518a6017839f02fe1d72195c5d5070a05dc18e85dd0cc617542b7885082ff1d643ab87550ea617742ea8393070a17b4558865502fe0cac385873519421b4c314847502d227ac2b7817721260b4c428c0c9028d18a6558817f0eb21d4c32a85e70baa18a423c4735a1262ac40bf860b18650cae19185f9156205fc3ac87530caa0cac5c684750c53438c56f432b82fe2ac463385e70bba2b8c2228ca519321d643a986570eaa0e5c1c9838d01020cac013842316b6424c0ef8c330c5201e403d831d0012003c6268bc1164a07746088291026a09e40e089fd0de62802314c7590ea6195c0ef85ef0c521cd2195c753156205fc2f68757212630cc19588510da2425a428c5ef0bda2d4c003432b956205fc2f385dd15c61114195804516b5147e28384b8898b0a74369432b956205fc8498c33072e0e4c1c68009001e2f0418e8b2503ba30441488c4d038209e44fc417f8eb21d4c32b822302fe1314191832a898b05fc3ac87530cae088c2f687550e160cae0248ba082ff05fc55885e70bba0cac881800f03fa21440f2432ba12600bc0bf87530eb219542f68757072e0e4c1c2851f000200248bc81dd065627ac42c82d5098a041a42cc51f000217b418e8abf04dd0cae1cb9093072605fc28f800903ba1d643a9802f0caa1d5c19584c5879a189a195c51f000217e419586f121262ac42f687570ea6178c2ee85d507260e341c286d105b617dc270829b096a09b42b784a9098a2cac2a58a47182a32b413d8c50898b0e341c9829b15c61d643aa8a7f152e2a4c526862d0989147e19586f1212617b43ab875307260e14428851f10b21b4451382db06f212a41358abf8bee42fa513c5ef230921662f78007212617b45a9485182fe1d643a986570bde077c39ac07d159a001a195c5e715621774571832a8d472b8c57a8cbe8a3f2ac42f783b9000d0d2e3178a16865717e422242e78eaa018c56286f5060d05fe3a985ed0eaa05fc191870a84c71d643aa826282ff05fc2fc8b5e82ff17ec5b0817f0473011c5b5417f8d0a2ac457185e70bba112c03187590ea6195422885f902fe1c5c3798c6f080a00bc849880f1872428c30583af197a12f4581417f95622b8c2f385dd0896018c1c68397041a1d643a986570caa1d5c3aa87490baa0e4c5658a27159e08e411180bd03ca244c18e817f09120a4c0548a5b10b22144173832b0d4644641a587350dbe147c55f4b618bee011c5b24b5f872e0e4c1c6838516be10745a7841716bf2b8c637841916c12d4e3ab87530bc617541c983850196030c064851305a61b4a5a4c2c50205126e004849a9683108c5ad4b3d8d121a1c3f84a258eae1d54567862f1449173688c85cc96572b8c2a0854b1952032c25c4b23897a0eb258ac7d904b502960f2840d060a150437e4027814a18b40134b118ad21032585c43308152a86318862f15412c0e0b48ca895ff07f400781a495f719f41434af988220fac57a4af78cee144a576c00b15d92bd6652841718f12bc60bd833100c2445a576c1c903492b8e5718aeb816200ba573c28103252b8e55887590eaa179c2ee85f50c8e1914570c205088d28f651f8c73147a31ac2608bb495bf31fc3068c3295af17742ea84a50add2b563cc90a695a717f42f94ad186460a7a566c001005e0e7c89d4ac3a1460eb2558cab1005d2af68b583aa9567127c13d8ac095631d643a984670ca92aae0dd81e903212aa625e849c954b08140f14a9f819a12e23b1c02b018100b63b1802d00512a7625d87d09523152c2514a798646079a51fca3d195a12fc5e64a3d897a131c5e24a3b947e28ec3798a3c94ef0c740f34a7587260e3414882829443143436b49e9839206d2488c43908150d5627887f680b70134510805b1222464c1e9802e86970d2c1ab835513d22a0c04b810102ed29ce00983be807300e417e812894df14d429683ce94bb2dfc5c085ea94a719f42b580cb096d294604f809b048a0302522c10b0081290e0e589b7036e069c177836105ad28de1eb83d2946b45cc8924a33853a06da517c56b01962352516c3a3229528a619f824107352576389870b0b0e2572511cb5f16ba0e6a50ec4170fed286e25e86949427177c2f48183030e111403b4a118a1e0412505c41d082e36b24fac4bd1d7927ce20e84171b391b8688c86e093bf138c1ea49c383aa0a3452e49c18926049a4dfc4c712fd26f624f89b987ae138c1e949b7839606d24d3c0cd04e121de1fc88768aa7141c8a683d3091a154a4c8d159075d25fe20b83ae8aa70f4c46a83ef0aa525f6865825c92f3432c1d7497588c222124b7c7130e120cf4397495d86861cba4a2c6510c4d249e17a86ee923b11841f683d09237033413742dd836a186c32c42d985ba0dfc16c48ff8bf20fa41df48ef83b61bba2afc6090c163f722a9c5530abe17aa46ec011077d235633e84b8918f073c0da42bb839e0aec0db41cd842e07340da48c58282060c0ab85ea917b1bbc31348b98982127a447c67101ed223630c81b6910f0ab442d488587ca0f4243dc3e907a121e60e0819090ef0034398479f8f3e1f9a438c3e907a521b62fc80110e620efc296858b0bd521ae29886ee90cb0c1409f485f873a43f242dc27b04b5215e403870a90ab02cc01f4853855a096a427c1bb036d213638a863c908f05ac04c431b85e2) (ReplayFast.packedGroup 6 0x8c182825d063a3182209c0230f0603745ea43b187260e34064812b0196116465a8c610762190414a805a8763318465a80df0bc617541c9838505ae144c66282ad09e6269202dc5e30bba136c66186870d122662014c0df0bc60e4c092858103e6008c159817f15c61d643ab85e70bba0e5c1c680290896016c343871f1116148c07e815101a2035420e896b129a18bc8c6894280b700a457185e70bba112c159817f0bc6104c02d83b100260a0c5af84e114ae1f844b443b195c6179c2ee844b004600bc1cf82b302fe001c5168459050a0ec42f185dd1986136c3448a5680b7104c0148ae30bce1774225817f0eb21d5c240918900b51206011802f073e05fc3ac875716d6116423d800680b705fc3ac875708f60acc0f9841d01be1754011802f073e05fc2f18393071a001c51681a50192116465a829518c219042898cc509e6016a23dc19d0c4111663aa8753027204dc387441380522b8c2f385dd089616040f98023005e0e7c1cb8393071a0834049871f1116148c07e815105ce09cc14880c9000e198c15981f3083a008c60f81ed032a250c3db810d22b22cdc1d7800d18f10b9e017817f05ce0ec6058828285cf0acc0f9841d0046330c60d87cb03da222450a40938eb20e4c1c686850d120a6c0498a190c662962049c62d0c5e2852014c5810292018c011804d02a21e5c3ce852310361d94445871f0d0a1a1c34480df0baa0e140bb81f3005e0f1457187590bce17741c9838d00520b9c222801100ea024c1e883b106960a54064817886970d2c53142e781021d642f185dd07260e3403e807b0022003c04984e10536297c53185a508f61162014c0df0baa0e140bb81f300461d642f185dd07260e3401482e707c6004400784e10536295c3168a6287c743fc01742e781be17541c281770eaa1d4c2f185dd07260e340008139026e032406580770e1e0a5426d80b317aa253c0868b368053013404087590bc617741c9838d00d60f8c06480cb05ce0a5426d802914c50f8e2f385dd15c60de60bc844485cf178c2ee8393071a0324065829509b623da158c7650f39018e01785e70bba2b8c0f98063054f02c422241f395c6008c65f802f02fe07cc57d8ca884c71d543a9856b06421c3a0f9c1f3005e2b8c1318c190932008c65f817f0eb21d5c2f185dd07260e348a882870cc619c462a8cb9052609ec30f80b1079a31bc26b84bd14c107ce0178ae3004632fc0bf81f30ce20a1a0f9cae304c630640f98cbd004632fc3ab875307260e3465c866318aa0a4c13d86c10d7629c2131cae3004632fc017817f04c619fc143426395c6008c65f802f04c61f8c65c426395c607cc65e826309e62fcc8c7802f15c607cc65e82b30eae179c2ee8393070a0b541f18a9b0d6e1d34061844b15022d7c00990fe84c72b8c62a81f3231e0f8c3ff8bc883e7008c57180ff197d018e0138062804700bc0bf87590eae187c31083f3072e0e4c15381f3231e098c01182b105ce1c5c3058c3a85cf179c2ee8ae3005e02c422282b3082e018c3ab875510b10ac601780b10c16309a011c263231e07cc2f385dd15c600bc058844502fe1d643ab861f07e6188437882b30eaa178c2ea802318ea31cc0b487170ade135c635854b158a2bbc5798add0c621a2c518874714d9008e159802f016205fc3ac87570c3e18840dd83d70bce1774571844503e6098c20b80230bce1774571802f016211140bf87590eae187c1f986f105661d542ea8b33165e05a438b856f1652152c5624023882e20bc3fc876f004a008c1588717009244fc1118b9a85631d643ab875515962b3c176852b091208fc36f80a9151621ba131c1f3005e05fc1cf9167005e463c8528aad0562179c2ee8ae30162111437882b30eaa17542b782630a9624dc658806309021bcc5414263805e463c8528aad0562179c2ee8ae301621114159826305ce0de420b8a4f184e0aac62242638bce1774571802f016211140bf87590eae187c1f9862105660e5c89f822303be02fc131828316be067403c41f38de200bc1598ae30eae17742ea89c50ade32a42a589eb231e07cc8528c55155a190465e83e315362a541bc86b70df107ce0c482b315c632a42a585dd0de217542b7802f016231bc2f384450eb21d542f18cb909ae12f455b8add15b610642098b5f03e607f451549eb8eae1d640bf8621072e187c01783f307260a9a4e2cae3005e05a465e90930c1630e2320c17f0eae1d54320493795c632a420b8c6a902b205424e48598d6a2b3a39ac9c5140a038c49b45a38552096a195d15907590ace84982b2860f05fc33b828685670acc56f847522a10ace61982b3194a03fc84b42b398660cac18388590eb21d4c159865686ef143416a42b382fe00bc62685dd0de217542b780df18661d643ab820f13d60a74159825f0fae425439a42b3805e0c141bb85a3028a0acc87f49eba12e1d5c3a98a2090b331343788c3302fe1d643ab87530bba17541c9838517da0b4c154832b0ade0de4182825f0fae425432b820f0e6b06bc2cfc1bb0c410cae0178169212d0c1e017839f02fe0c1c34085f2860f198c652802f073e2b8c64c87590eaa17742ea838d0ade0cac062831d028a001c03782b306ee0c1c01386f3154e2a8450f806d00fd0ace0378ae319321d542cf82e7004e18c415990d300da2d04633406f95c6))))) (q (q (q (ReplayFast.packedGroup 6 0x9e02d802901be07cc011802f02fe1d643ab87550bc60e4c0138af921f22cdc5ea810d016325dc316897a804f07cc02d802702d21b0c27484f30d661684159841b083a105401480df00461d5c3a4839707260e341c282e7144624dc58088430cc6224405882d713c20d5c39c416989c6008c01782a709ce0c1c0b482e719890c1e65a830719610a9e01184e3054e07cc02d80270b420acc20d84150e92210c4488736854f2c1c1838b0480b700bc57185e70bba0a9c02d43078eae1d4c88d42e7805e05fc57d42638bc6175433e8af6816311640bc405b80b602c401482b303e6008c57187590eae179c2ee8aeb088a2b2451281fd047102c60178ae30bce177415380b081ff0e7c85840b1805207cc011802f02fe1d643ab875515922b3c317805b183e188430f80b103760f5c8c08c7880b700a406f802f073e05fc3ab8393070a198c2f9867705ae2a0484984a8805300bc058802900b618a401781690cf61d4c3ab86d109c60c1c0118cc318f21a8c65a8063897a1f0a02dc0630052008c33184128053016c03180df00462b8c2f385e30bba17541c9838504c600a407f8445065e19bc338851305ae331435182e6865f05fc3ab87550bc6177428b40ff805e05fc3ab87550bc617541c9838d0026132c14883d30d5219bc28940298052098c07f802315c61d542f385e30bba0e4c1c68cc3196a2bac22284d718f21a8c25e8abb0d120a5452b4029805e02c41c2839301be0b5c131802900c607cc57185e70bba111419786b5149d0cbe2ee85e309ae037c2ea851305ce32c485a89e7156a039c53d42e78d6e1ae453e426380c6008c017816904c619f4209406f93060384491406d89c61ffa02dc063004600bc1cf805b02d2104c0bf90ce80b700bc1cf817f065e442c197802f073e001c173804d00de00a403181f30046178c2ee8393071a0ee465a806d0192050c5ea8c61060a1904661829509b6016c260827d0e3a431438d815113aa16743cb8357222a1ce2197c02f073e001c06f8393070a0cbc06482d6865f018c0118413005e037c2ea85e30a26424c1cf82e700c605fc3aa8393071a198c2f984a90ce20c8c14a81e503d207f419786b7151e2454525432f98ba33043fa8c1c85cf00a406f802f073e0acc0bf8ae30bce178c2ee85d507260e1422582e70cc617cc338867d0cee144c16b90930952049426d83c316be255c4ed80e314f90b9e01182390565098e0bf8287005d04be065856b028101be037802f073e1d543a9812f22761c3a097c02f073e04cc003406f87c604c4037812d83d20792037c02301be00a41f180c917aa456c0378067004631841598049174207f404c8c1f043615f4402406f87c604c40f2406d80c6008c1f187550bc617741c9838d019603245ea8cb518c201b43208cc3052a136c13e84c114cd01b665a80df0eaa178c2ea8393070a144c66282d709e61ae45474029805e0e7c3aa8753005201b4095812d025e1c3c00380230eaa17741c6806f0b36098c351896d00fe2f540868009166d098e2ee838d002201fa036c02f016201b2049c0b3007901b6036802901be008c57187550bce178c2ee8393088a024c1f180cb08b204945ea84d90d4625b40688aba8127179c2ee8ae3088a00a406f81f300461d542f1839301261a8c63c812517aa25b4068810d075e2cdc3fd800900161dc45b58c1f03da18f20cfc32303c9024e2f1839301be04942f385dd15c61114014817f0eb21d5c3aa809312da067c131847b14b5098e0bf87550bc6177413980cf05062f34270868b1575067e0bf8755072e0e4c1c68385033e2ea411787cb0506296c5d8827b179908be0bf87570eaa178c2ee8393071a0a6c148867104c6145a0cfc7550bc617741c9838d019e034452d8abb0522098c26c40938bc60e4c06f812503e60acc0bf8755071a105c5af8bb5001e00246048b1f021a198c53a8c45052a09e44a9406d8052037c0f98023005e0e7c1598ae30eaa179c2f185dd07262bac22289b50d46105c5af8459000e04945da8009124a043458f402980c607cc0118ae30eb200a41978333066a0ec404983e300da0de40cf90d3131618b44c7419f80460acc0bf82e7045e1a8c0a2898b132e067c18e8a7485cf05fc3ab87550bc617741c9838d0ce21aa435384d904c60a44007869f16be262a014c0df070a018c011802f056605fc3ab87550bc617741c9838d00520ec41f18379012601b417386710d521a9c05884d902d2098c16b8291001e06745af81b70952268a173c685005e08bc05880230bc617743518c79136616742ba871f11061dec2a6849917aa136425f89ae845f008c017817f0eae1d542ee85d50ade05a41178673198a1a8c35386b715ae26c2036c3e306f207cc01187590eaa1d4c2ee838d0b3604b4097807f0e1e05e4004806d17aa1a8c59b810d12d618bc4a140938eaa1d4c04982e7025a04bc38742e78126008c1d883e306f22b8c1c9838d090212ec3438a53147e31cc869801100262d9414d82e689030acc2408393071a169414d86890f9622221bccae30bce17741bc844a8b4b07cc159875907260e34240829b133a18b44cb4481801e004c8578b5f135d024e0118063005e024c0b484138d6a3312049c02319861a2434381f30baa0ec41f185dd0ade104c3ed8481028a01bc2ee838d00fe003c03680928903) (ReplayFast.packedGroup 6 0x2ce235ac001030a06040088b3f02061ad4164860b16cd28c6006801100260e440c38181072a06144668939125e0774041862f167128ae00880130356000c00085e5145617e431281b7146228f4163875d124d28f659d8383072a0e441c58b45030a0a445a58279129528c659d80010722061c1c5810d019e006435a829111e928ae59d83910716061449c810d019e1ad414889f6944f00041c8818103060e2c1ca8383030a289c0098011168a077459d8b09168e07044c38939021a033c59f89f7027e040c514c2610521289e00085e5072206040c1838b0bbe0e541c18185169e309458e800f180e07745d981c1130e24e408680d117c628240a080f10209014e0c3818300a6015c46c4a258872192c382840c94430bdc17781b6861b098c18682d6943f04fc2c4807e94330fcc1e846998c42188c29d82fb0d321bbc33d829491cf239c07088d08913010401d852f092e0a0a11fc24f04860272054c23f091202a244fc5f10bde1a9c356834305ee098a28cc2ef05ee227a28ac5190ba2145250ac3a3073e14bc2874a05873e0e8424684788b7f16fc0bb49fd8a6a14b41e949f9893e431c1d649eb88d2102a4f3c46f08150b2e16581b893c313c424f49db898e0eb406d89c58f0a20024dac497017d26ce0db836105de008a4d8c607034d26be0fe81e493470f441ea899f8a5e144a4cec5870e55265e24780c0873707f41cd498f83fe1804324498b85ea098a4c1c5fb221525ee30281a08737078c0f2839b10d9250e2c8894292ef12f431a497183fa07fc227496d8b621c1c396496b86d20d7c0f3496986c20d640f349578e1e1c4c338872e929b004c3038882928712a43958937867a07923e9c7d3081524ce2d682830a5e14b41e047d38026181c3e9840d14e614d42d78583091a0a0a492c0c31e3d248e2058915a1ea0f441ea87578b5a1d5a46ec1ff0c021932436c00f03fa2bfc40b886d0351231638b86949123083c0f1488383ca078c0d281a910360cdc441486d866e21b2444c3230289220e1ad886d8486098a42cc59300fd210e3fc83ac903706a417b81a4902f07f40078aff05ee06a23f1c00b03921f8a406c58b05051f8e0d2833f034d11362868106889311342ed8448876710c41d947e1821a009239bc21b0e6e071a3e6c1e70672078a3d6c21104a206d23d1c21d03c51d660e881b48eaf14bc0574755888e19223a9c20306230c440f2474d840a0a7c09a807a8e9310bc1f382828e73079c39bc1b503c60d6417886c08df3079c36081e282030d8c08086c38b7205da360c2490672098a35cc4c707591ade3c288288cc7061c0c286628d6b2d1c3518b3e8cc7002c33146a3830206145a4469f8302060c345c31d027d198e0e4803a8c83061c0c0862e8c6b18a41d7462f84360262316c1870306178c03a807b002210446218817175d17ae20883ae8bc707a40c381810306179c5be8049008a312c5a581fd01e6310c2f581df027e050c00080cb0a822ebc62784bf0bc618a686384a08bd730140c381830092312c0228b4b01e6310c1d085eb0002032c0618077175e313c5ef8411097e178c3e1880109e61ee462d914901f6315a2f5cc05030e060c0248c4b008a2d2c0798c43074206040a085410ad2313c003800916362ebc25f84a1103e1ebc43c8191101a30822f3c223030e060404c45e3830e060c6218b4b075e104403b45dd830e06040c2897111a2022c49945d58d0212d22e0c60d185d16963238649068616862c887288b3f08740dc459d8a5a166e2da82828afb1cf43684575849617022a9c0c1048a078a2a6c6c7124d148606385090cf212d228bc0cf0a420452274c5b706ca1b3c39644cb8862102a254c3470c861caa240c53f060204a223dc53f02491166395888f0e5d106e28683d4882b2a6408a441387ee18921f1c5ef0c410ee62b3840c8763110446e439b83c60d6c0f243978cce19621c9c5850b1612da1c6c07d00ee092c05f43858bea110c1bcc6670c910d5e21b840a865f073c15e81b68047008c51443138046154a183c02310d90b9e01188c48567008c18940af804602ba153c02322390a66011912c852f008c3d14285804644d2141c0230bd5098e011839a84730a641c3829683f307e40f1422f8046078c0da81b903f20bc41cd41f38c6e18d40f480a5882202920ccca6712a603444cf417f875e05a68ac886081634304430405b832a00be40584a080531e6412e40278f9a0eb2011cab10052008c02d802717fe1eb4017405b856600a4011823900b600a4011817f0022003c63c8bd5183e02c40b483ab10021ee45738193198609cc141416982fe1d643ab83d70c3d02c60bf87590eae167a02dc02900460acc57186a300220a12014c02901620b9c02d40b195c6179c2ee844b0022111202dc02900b600442f185dd09b2003c0f982b302fe1d643aa822f0f960a0c51e80b1082e2ed46398c4504fa298c3168a6681631d5c3aa8abb1572245452b405b805205fc57187590eae0e5c1c6819f041a0664310402987c6009c017839f02fe17cc33b80c317f6424c3058bdc804f00a402d87570eaa00bc06f80b1004e2ba40bf816880b702c401381f300b600a406f802f02fe1d643ab862d15ca05a613182868163016c01480df03e6008c017817f0bc60e4c57c90f9166e02c40868bd481631d643ab87550161)) (q (ReplayFast.packedGroup 6 0xeb43fc876f004a020c0e08b6d0c82440206ac18103060004069814101aa15ac00783910716177c0c280f90d0a0a6c394894b0d1a259207cc071030a060c490814d0f3a1d943cd87910f2e2bf406a8499030224bc26485c30b9603e40b38373015903e60c08185010624ba06ac00103060604038813f0282061449086b5176617942eb85df178613644b0857b097a0534291888b01f203542b7418b83be101c03d40f98de21c144b283350e3d03560c28181125e020c0c08071030e2db4055c46f013501c606980090d6a17942eb8187030217a42ef8185015624bc0418071144e18bc52e4071830a0604055892f0306248435a80d30106003c0008391071601c45ba8141027e067407c80d512c103e65eb8181030605040c2892f07220e0c078896301ce2554320869f05a501c60c080ab0306034c004800f000201c409f80f9075a20043c280db04f21a7c58d40f9830a060c49083910716035606a894b063a0a42038c185030202ac49781831242034c041800f00020e441c58141027e062c2bd80d512960a44130895506a601c4198823702a21e5c3ce8afd0eca059c2e280ac80e306140c080ab125e252c06983910716003c148826112aa0d4c00081831242020c1c18941032a01c43d8895f0ede120c01280f9037616a44b386c712d9062e1d687f910021dbc3c2802501b608ec196818b128201c44af857f0906054415880ac833b06140c18921072206041c58105020603c44b080d51452252a055c001030a060405586b501a6002458e810d17c6040c00c800f033a17942eb8391030e0e2c2f485df144e1a8c621829104f2274c4fb80830362026452e40ab81a6000400780090156033c3dd80190eee2c640c3818110860e440c0818307161a2a3bbc0ab0002034c0078009019e1eec00c83910302060c1c587770d17020c4e9868b05211dde0c38181161a026c306847516411b1e1c8838b0cf609b414d828b8bee1b8c31240ab8002034c00780090f7608ec00c82e9033a0e440c08183070626043df828b12722c4c48080e302220b6c4d586b30d8e020c4d680ab0dbe44643bb49398f7e1a8c1648b190c162cc2145c39103060e2c1458b1a9203060c0c08981030e020c421c62f16191efe0c181811302061408189a101c22c4a3ddc19d072206040c18395030a280c4c0898703ba1eec0d881031342038404181ef16e11eee0c18181130206741c88187071602644c98089161a04345b886a316fa0a2e1488279132906761c881870302060c1ca8185162e043400c8bd7020606744c0898703ba06c404c828b132506760c28181162e04345eb810300320e440c38395019e06744fb89d303ba06c404c8a39051702245ba419d830a0604081839103060e2c1488261027d034e0c3818101a6238c0c18981051606744ec88431272271c0d889cd0132021459c40d3800206040c188651676210c35a8b4d030e060c06988d91202067406880cf11f223d41308b4b147a0cac3ed40d39676210c35a8b4d07220e2c1ca83830f7e24e45048b47051628c4515829d161206bc00587bb168a428c3d783ad01a6064a51ec0cf04b124e60c38185037600640218b089087061c0c08183030a2334490892f14120a2a401cac310050676145829d109e00040c28181053a040c59f893905161ad45a68a3d039206745848b3b021a00944a5876f01aa210a51ec18503020a2c35a8b4d0722061c1c5839507062d1459d8a03119a24bc504c0830c822ce2501c0d1019e009a49cc181030a271c070893885170a2c59d47bf830e060451f428b830e06143df804316122d1c35a8b4d0bca0e442ef8383002a291c5018a090bf60a2c16d86250dc628f2145ca09149e1efc0c3818500862c245a386b5002a291c5018b4d00020e440c08383020a03c44b084c7097e03545b18b5d1296148414540f18bca177c0784a4f83020004526c183028128263df8187030a010c5848b470d6a00545238a03000217940c085df01a2033c0868b3f020a293400c8a090c1a13642838b50949b17941c881870bbe0e0c48288f509b21384284828b85160b52501c187030a280c4aa801911f1291e35a8b4d000217940c085df030a0a740818b3f05520abc0868b4b16ce19ec136828b147b13845b184c712c11efe5a3800300020e440c0838b030a2cec3df829d02062cfc15482af16962d9c33d826d033a03ec14d47bf8376061c0c08185147a233449787bf147f083c044809916711efe35a8b4d07220e2c1ca8383147e2c240058b45035e1efc3dd91590f5e0eb406a8192947f00948a781ae947b06ec35a8b4d000217941c881810716177c1ca8383030a03440678027168a002c0ce8b0914aa043426c8b3f020a141c3068b509457005c35a8b4d0722061c0c18395030a23644908019130e28ac1078a31053a06c40ee8b47033a06bc59d89950f7e034c1954a31830a060c49081811302000408189a101c22cfa515c183030226040c38a2b11b11ad60008391030e06040c18395030a004c006801116762c2435a88d9130224840868019167e261c08181dd036228ae04c8a3d13251ad6006801116120e0c1ca83910716004c5a286b5037607045158b468d6b00340088b091676004c0008391030e06041c58395030a28c408680cf167e040c35a829111ea274c4fb81dd0362026451c8a3d8112) (q (ReplayFast.packedGroup 6 0x9ec0cc8bb2814f102c20880d50a82029c08c867b030e060c07985c30e76120c0f481e5060a0f5427184a310521e641ba8c71214e301a1bac4a3103e428c1ba448387aa138c24141198a82035420584110cf6061c0c18677014e03cc2e18911023217022e1cc5712ee310a08cc181030a030c08c45c1893217942ef8187030603cc26b838b0e52175c288873b0b82170c6388c7717c631b45d984f10e2e130456c45c392ee2fd41aa8bca8b8332246488c63190a302c25e85a984f6132638b90d68907128c40f87af21460dd46388bb32292301a1bac3af0fee12f45e5437397060dcc5bc40a78cf6029c1b7841b02ca0dd45b18b3f09920f54271848289930e441c5839507060a741548b4707a221ec0db83d7169a06ec0e584bd09922d121bac5e50bae17a42ef804517322dc41ba829d05522de41e8887b036e0f5c52e81bb039612f45ba84c984f6009a1bac0451732277c2d440a78cf612642f285d703020dd40538165082a15ec28884c9008a2e645b884f100de16a63ff8b6c80df061c0c08183030a01ba264c41516722d8c2648b3e8af706040c280c30a4b0b4408144c9808a12642f285d7030e06040c280df09e214442ee848311ce038404389ec89071ffc59d441596a201145c1437586ea2d4402280ab17050dd60c381810c1a2d1c022809b16f10dce5cc8b7116da06c627882a90ffd024627882a9217102360c38181011a024404288e482cb2d2c0228b7c80df01bc02788e682bf17a42ef885f0be617d4227412f8bca177c26d83ba81ab04bc06a836f02c9035609780d5008a06c206ac0d502be04ba1b8c1870302026a0b2c12f02ca15a409780d502be01140d88187030218bc3068c3480a7061c0c180531206013c4d440ab830e0604055436f830e0604234809a856323f402789a4836315a45c7419d8cc22a1a06ac12f0ad2060c0c380d5001201d40f48077082206c439d81851826062c627819d032a1edc8ac83ab07ae00f20cec2791785062e064869e81ab0674097818703061cec06a81b10316179c5c7856d05610b7638b84c705021a52158ccb30716177c39583a108ce0ac41b78c35043a0b741e8436f964e329c6098391030e0e540d581c103ba0dbc38b80fb19550dbe506808711d90ac62eb83830e5a32bc32d821d04c3182c61a42378cb608743058b788453119c20541b1825e061c0c180f30ad231a20c5c18b0bca04bc0c3818301e617a41fe80d50e7601340ce8c13194e2c9c1ee80250ada01dc03a8cb3082207a41d591810ff606ec3b886390c7a197438b86230bee32aa0cec569025d062e09781658ad232020b1cc8107ba07048c04153830e06040c1800102a5057e1c8838b072a0e0c2b48a2282a701dc203809a829b09e40a5c7ef04b904be2f385e50bbe04bc1cf814d008e012459c8b8f01961a7c5be815316f2182c0a58b9c82a7061c0c1873b16ea08740dc81e3053a07a44028b6c829b04bc2f38187030632545c4804516ae1cec0658c0f0d3e312c0a68c2f043a06e40f1829d03d220145de414d81960e7c2f285df0c1632740a5c6790a0a03ec42f84e1096904be2f385d70302060c2f48479029632545c48c7b074601145ab812f0196328c09f869f18961704182818703061cec60783830a82087432d873312da1bfc07d888115aa326a0a5c1870302060c1c18541008e012459c8b8f170604bc39d83a301962e7c5ba813f0d3e0c145be860d16f2087432d873312da1bfc07d888115aa2e62089c60d168d03e613c825c81e31b8c3544089986a1834640407195fa1e5a012c5e5030e060c2ef81850d6a009446c88cd00e20344067890511ea138435086a50d0a242448582ed0a560cd42c081510dc21e6a038c187030200944718185119a060c46c86b500020e0c03880d301e202244828ba30af6149408180f9029605942d4813f022624320a5c7a50f4e439c0b1815306ea0452089c6cf12d903e61b78371082a054a069c1811499022601280d307220e2c1c18395001e2ea40048b0f0112070488081bb036a03e41148b6c81f300040c1818101a6061c01288e311b204fc0048b0f07160e44007839507062ea404481c3030a233408985df0092057c5de87ab06460354395890a8113061c0c088e3030a233407088f907220e5447481dd03620264479808d16d901c60c3818111c606144668105120e038c5d1402581a6002400786b500020e441c58395070601c45878bb31752009400c808901f2171c2bb857b004e065c1968237029a020c05682b102950536587801907220e540c089c7029a279207cc00101a6003c0048071004a02240c0818301f20502044cb0f00320e440c08183072a06144c0898703ba02240d88103134203845d14089830606044c08187013202244c940f981a600240388b0f004a00641c8800f072a1ad4000818101f2271c0a6c1dd030e06040a6818b0c5e2db20c5c1870302060c0248087177a278c0c5813e829b061c0c08099139a02145b640f997660e2c1c8839507062ea40c38181030617a42ef808316da053404d8099027e1e743c980f9230207a4198823700f6101c222862b03e103e60c381830822077c03d408981122db206ac18708721d32012c185030624841c580d30722003c1ca838300e22ea40048b0f0d6a00942bd80d4804b06140c0892f17660e441c583950706) (ReplayFast.packedGroup 6 0xef62ed85e1091a0efc1de860309b523ce062826c842f085c0dc48ed85a206e2475c67b059209b2474c5870e511c0e19e87030e5102f624780bf0af202f2473c38b0bbe2396883872e91c70bb436f48e18a1a0f4a413c27b104e127a46cc5f50cce187a46ac73d0e252336329870e911706040c1814291031cb442cc6670cad210e23790f4900719ec88347d1887210323dfc0e301c223f23ddc5f70dc6187a3d5c21d03691e9e2fb86e30c411e7e176852b22811e7610781e68f2f1f9418444598716177c22c45cd8e9e0bb429585cd0dbd1e4e32987128f2313bc45c477783a206dc020862505e611ea3a6c9fd05051bfe120820c8dc3183470d46cf87a20f541eb84e313f11b1e3638eab097e3e52363c4bd09823a8235ac5ad0a211abe29c81288d4b01cc42c46a38496030226ac4d309aa0a0a350c43108191a7e11181e68d170f4c24683d48cc319bc56945dd90060f2a2e3c40d091643d2225c5850895171625f83ad0ffa209411b421f863a0792109c21f0426098a2e1c6a705f61aba2cec0c904de0bbc13844d7800204c403e4483840a0a7c1ce8441002244ec03e43c1900220a425f823708060eba1bbc27906e7065412e81e9060a07921b8c48b0cfa0e4c33e88d50b3a12da1a8c4cd0e6108de25f84a082cb14141ea412f873a0f02089c7730f69035625090e10df9029e26585af081901be1a883090f3e059a012c5df0bae035424c80250ade01bc048c22314f1021e1f485f90c450216000807680df035424c85df0bae00942b781870302060c2f4819f064604fc000805300ee081422280250bbe175c06a84990ade067c029818703061cec0c585e303d21504037804916da2dd402d84c10fd62e62037cbbd181e016c26087eb1935014e029804500922d5a029cb89008e2ce2012c0d5093217940c381830bbe15041d08087080e0094029808500de011405384db09b2180c30485f30cde2e72042c0f309b101be25d8451074212642f285df00de2cfc278849d104242741e583d70c122d9c07d84d70bf204ba037c60d0c122d1c2bd8b6680a7021c203805300de17e41e1406f810e101c02987d107060e540c3818301e60e441c5806f168a009406a8181030a15040008b3b014e04fc0c5830502ca09e412e87db2182128c27184f1020a2cfa037c08700a6061c0c180f3004a03542a08085000211bc0374085810e101c02987d1030e060c079837080a7029c0488025078a021c20380d50bca061c0c081830bd21504042807b00ee00240f4800107fa014c0898c07176604fc0c58305029a310a089c1e907ba2c5c58784bf00b6062c2f14091810e101c048846f0109029e23780868123061c0c1800f00ed02162eb8087004a0f1406a84990bca0e441c1854103160594042813d0186079c2888653043a0b4c0898045014e0dcc33786d8810b062c0b283c5093217942eb81870302060c0c2813f060a01bc59c82370a222cfc27880912172239c5a385c7010a08744e742378302061411b406f8306060409f8305031605940c2806f046f08dc14e8102846f060c0c0813f060a062c0b281850b8901be02283c5093217942eb851116e213c403790b8804b021c01282370c82119c20a437187420e2c1ca8007006a04f410681e48563060c0c2893f01a2262211bc087080e060c0c38077001e000407980d5030215042338c6318162edc25f813f03160c1462382792185016e13c805a804b021c2338024833b2cec0228b6c804b021c20380d5004a11bc20a4025985212642f28391030e060c2f485df072a061402680f300ee318c007800903ba302c5db84d916420ff40e084bf004a23ac00d893a82a70e440c08383030a040c1bb810482330c1412e40a7808a0ac2029c0530049021e1d080a702320dc42e185e50bae035424c85130a82067404385f7081610442f9867502a618241ea848282a7175c06a84990bca144c2a0808702a60f5411b82ad0c12311a11bc60917cd054e2ef85d701aa061c0c180f30bca06042f48541046e177409f815314ba2dc45b6862d89e61fda2eec18703020c143178b7d16e2172e27990b88b8717dc1c883830eba0b5a1b8c181030a170c14e83708b87030c0814371814e067408c80d5018606040c181850a820dc4162810509c604fc2518305103e42e4851862c86e317dc1d0839107061d7416a4087893206040c1818506e22e740c58c5b0b86021a2e2d0b909c60412043c18b0bca175c1c8818703020e0c0c2851305ae2fe411b85c70b8a021c47380e51191171e0c38181030a020c07388e68b8b06040c2893101ca27b211bc187030208dc47d808313b908de0c38181010e023c470419d830e060404d80d5093217942eb8391030e06041c18541046e01145b3818b1696171428982d7167e13cc156819c8b8b06040c181850b87030c09f83050206041414e85c189c642e211bc5d707062e742b6872d046d0ac60c58b7d173a12642f285d70722061c0c183830a262dc416b84f3055a0ac208cc0a70232102c1d0815f01aa12642b6818b0d05120e3058c2886eb18343048c3c8233102c2088911030e060c079873b0231029e2058411074203ec053885f0be617ec2fa811981aa150408c8c7117960a4e25f86348233177c1c5872f01aa12642f284d70722060c0c2854112ee31b4603856d031631dc2e182930e2e)))) (q (q (ReplayFast.packedGroup 6 0x12e2fa804a8afb160c14142b9900225b2135c905134e262c2be413587e60f4a025c26b026a17b44c3804b097625042d18e65057239da2d1c4bb098e37dc2f68dfb0573141406584b484b3444c076404b809609647328b991cfa105c4bf87fb10220ae42d18e7685731ff441285ed094215042a586e11d05096615c876704b224bc73a8e631c9214144e6827b0a0a17b4853841b04b60c14709829d03ce26248a649cd8fb645644b6ca37075924be4bf88010f321fec4088417125e2df47238e430b4714144b6425984b238e215cc9210bda1d9c15c85a31cc6392413d89cd1c2623841eb83f3004e070467049cd88361f6c4d6d15921820ebc20184a08b4725fc3fe882510021e6420b84a10a82152c2d1892f84f61fc43e4c1ad04b5168e2f686e11c9d106e13d85a28573106c4d382b88ecf17b426fc31d0f91012e49085ed1712397c7378e351cda012c7358505125e391413d84df07a5012e7378767009639123b3c27b09be238470782a904b61fd43ed87d522b21dac4d683ae89bf0f5c1f9802703823372025c04b1cdd137626f85d909b9012e3528df91c1e2e1c5c5804b10021ff43dc877522920b740f4819f1ce5012e1d683af08fe10844e3881f0942127c2cc84e700961d9a4e3c2810f5e1dac8a489ad8c66286a4c3ce231c4238a47138987098e37ba4c3c9611c4a14144b7c41716ea25fc3fd881112db17b406584b50972160c2a08561080a11441e78a6f07da0a0a4b0c41712ee17b42a0854b1c5a1b8639e83230e2509ae2fa8613026a1b843068e391c6a215c12cc9210bda25fc40087fd0f321dd448d8e3f0e7a269c1358e2f04f61a5434987150db61c2c3698305053a096248dc2dd1be1239e3ba87b484d71cf42f785ed063e09ac473870a857312f471a8b791c7225fc40087fd0f3220941358e2f04f6096c24f829d09c62412135d0ef063e088415c826a8c27183471d45c19c8a105c72445579c1e105c709441b9c6a38fc71c854b02cb105c4bb41358b82246c20d896d130e059413d89610bda25bc39e89a7135618c409a8e610aae119c50c872f081643ac66f84110c26183c0e089ff167a28024b7c41b02ca261c48d896e82cb39940b28e7692df02f44b6896104f625bc26389ad138e05946fb49c796da248c73049ad88ce37da4b7c5a908ce102c50c8411075e1fc43fe81c10eea33844628ce68b5339a42d48e6292db391c0b28e4292c338cc0b28e36921717d471c45c18c1a106c48d85ed1c3638ec71b86310b82215e2638df08c631cf44b745c19c5e09ec05e8e3f1c7216a638b869510c2217443191590ee221f43dc83af03e618c40ca441b9236242c2d4873d026a155c2a08921127e26b44d389ab10ae2584182831912da12f47328b9908ce106c1318e150dd20aa42e0857c92db04d42ab8857060a15044b645a99216246c4d680bd12c216a425e8e651732243205ec921053e1f4409e80bc8b5316a42a0840d21ea104423383af1cca39a473187fd04f61c5c3ba8a1a8b53128440f90a3075e104420584671cca39a42d48e62935b2df44868e42927f2de449f41358fa204d2485c91b0c1a242a4b6c96d218609ec5cc49ab853e244455282050ca228924b6c9a70bda04d42a085570942215c414830506321e6412f8263053a1ba436941358bda25b420640bd88720a7c3e88205026a02f24c4c6530db1242e49085ed1c3638ec71784bd04f6262413d84bd0bde242c703803119aa0f741d688010ffa1e644128775214e128437b869490af17b40f2829f10ad26a60f48804934f080418849a188720a7c10284d6932b10dc14149899c7e1cf44c489050da6138c36d849f132702c4349498984f62de414e89690fea096c0f487db06224304131849f057e13c470349879c42059471249819bf6131c73b40bd8bde102c05e807a92df159c1dc87d112db10dc4b7496788ce24424b2c40b21ea10442a0863492c71fb41d749619c4238a44afc46712ab102c87a84110a8225da4a0c4bd097e37fa0b2c46702c924ee2a0893a927f2434719493188ce1b3a48dc9211262246a49dc411081924e606e9149126705240f4807c926324cc30689309267062c486493197060c7449085ed03ce0794135822104020ae248dc6a50bda381c70d8b79123638dc497c0cd120209b418a830b05730ae4131492183ee08540f1491b96f224347198e3b0bda242c71f85f50e7a0c7c38581e50e26161c403490d88ce248a485c4bd09e2127c2fa8823103e38e43b8887d0f5e428c3b58717075a0ebc34781f307ae18c436d865d172e06423cfc17d0f3d0c361ac830c90db15fc57845cd82fa17323a4c39d1265145e1ad886c87cb0f943a443bd89160ef2053c431014d0b961728516921308640da45538d46154a39cc7390371104e2fc84128127002404948e38a56238a483c681153d0d461fb83508a3f031c28f47378e6e07ba482c67721d915f633b857c91d7087432d4851863a21423a5c3610e951a9606288ea8b7f0d14352436b86d616fa2a6c5310a990ec62ff83b08bab03342ea447b860211ea254c591095100e629e803892071a044d349018d02246a0adc58f02b523f61d085f291f70bf409248f9875e1044206897f1c4523d61a3858d0e5523ce3338620858b0b1447a8a2111e523d616280c511e609c419b829a8bb7064c13d82791bfd) (q (ReplayFast.packedGroup 6 0x24c41638e6f121637fc35e8e4b04f222342cbc97f082e20042cb87f08d7b37fc2f682c51c2a1af4446c5f51cf91af62f684170fee13cc4c48e808c97194432542c79262242c1d284dd058e1ad44c386bd10021ff43dc8799104a1dd40c98693037606dc14e849f04b61aec704888d1c991af635a85f5075e0eb42e0855707ae13fc44682bb07a61bbc2718a65084a37f473f86bd0ffd261e35a85f5130e20043fe87b90f3220943ba8193032a127c34a81bb03d2138c0db83d3053a184412d834b1c91261e4e389868d6b09ec1408df2858f17d42f682c514021ad42ab8e131bda0ebc3f889ff0ffa06ec40f8775036e0b1c3494a018bea17b45008281138e20043fe8785104a036c24f810d09c613cc4c4813519c9271e14083af075a0f5c1e984e3093e207c3bf89c701b60024501c1d1148928066fc8dfd12fe1ff4412849f09e6262470049e584f61e52163c5ed058a0b1c70b86bb093d271e3bf828101b6271c0868ce092cf18a41d645978f32165a35ac5ed04f60a046f982c51bd90ba6025890b05d217d473a86b51cd625fc40087b91cee259c6fd49df8e2e096c4eec8390d291ad673085f51cea182473c8e77074a37ec26e828112ce1edc3da91590eea1ad416e89dd1cf5259e8a481e90f451ad673083af075a10441eb83c907ba10345308cdf0d6a00240e88533008123b639e86d2909f1edc3ed87958b2e064a313c7fd104a2782212c27b093e209c40f87af2146065431983ae86f74564860896685d3012c48583a509ba0ba42f685f506f637e46fb8dfd0c1225fc70088010ffa1ee441289e11bda0b141688df3036e06ec2ed437b8bea0dec7378e651cfa182420b8e810fee087427888ed1c290dee2fa85ed05021094162837b1cbe398c721841713fe1fc43ea8597837628cc12d437b850218244b687b90f322b9c0dd81b7053a0b441bd4425850217d42f684251cbe398c7068417105627fc3fb88010faa277c3c2898901b6390c072825a884b0a044b687b9229207a4212879513bd10964b6878501ba052406d86090fee127c208857f103e01ec851876b075a1a4c1e3847f0b9a297c2cb848f08f10ba6025890b0bda17d421282c505d237dc3048e01043a23b2174c2e91cca392c304896d04f23a043dc82d1109e064a174c1ab05020ba431390a313fe0eb41e48e628c4f1f5440f84a10a82103420883af0fe21ff40dd8775036e1a4c14e82d10d760dee12d8e4c85d30a043fb849f0822207c206877f0f5e428c3b589c70a82037406d8ae722920eb450d8693172a2e44724801d05d208d419890c50ffe0d341bd4425884a37dc6f684f1093e207c85183af075a10441eb83dd0816189c6684425874a13742128e651c2a13c43fb849f0822207c20590a3075a0f5c1ee8ce30c4f00240e881b50082194423d8626884b17d42f68281084a138c4ef89e50f2a38344c48e4313fe1f5412d829d01ca1b5423d894e93ff428c4e383ae93ef207c41487af13db1e641bb49e59cc613c470949df93be38342798e6693bf18242788e168f2b138c2f6896d09e21e644e684df1c11109614085f507fe1fdc24f8a610822207c28a840d0efe428c3b589c70d661ad406e80db075a1a4c7318e130a3615fc08783d90dbe10943ca886e92c30b1c136490b92c2242c7118e251c520e942f68def09ba277c1628e1d04fa17d415d84ff111a389c71586ef082e299435d87f693bf38a47028def0bea389c20b87f709c613cc4ef8e2a92c3242c7118e251c4238a43048e2b0bea2584713490b96ea2434485488d91c20b4444649e383a201024efce051bde17b41e9813507de185466981230daa0434163894f04fa3872485c90b1c4127762f682d10e7a06dc4ecc6170da5242e4858e2493a724ec1d7490b8c1238ac48587fd104a087424f88ed09e238124e6c5ed04fa298412d83c9053a29544c5c6150da9262616380c904d925b6414880112cf127c1e483ac92170eb41ee8cd30f8308743ac474d87ba0eb2370c31f053d13fe1f784ff07a5159e36d869286af160c2c5840c8097012c1ab87c11d02131c700435780961b841ab896d0ace242c4b3860b0bda2de44c4874d1c0d262671d8e350bda17d471c897f10021e6444384df1c5d259e7408e3d0bea259a3a6d14d018e141c28f846108e212d42c1874c92cf39c42f68e7f082e25fc3fd88011022259c70b914d0a3e11442a0840492cf1e6426f841b1c99242e48589670c16138c71d83d307ae0eb43fe877513120a046f849898d761a4a4b3c90b09c63a0471e8e710bda17d409a8e7f19ca105c0e087f104f6137c726490b92ce182c48549879bf225fc6fe490b9c6a38dc24f881f214625fc48549679ce239e424f881f214625fc2fa8e7e8acf38cc3058e6686af25b4025856706ae1f0630587c090af2e642638b6c8f83215c71d4357930e2e747408e670f8212f42338e7906ae140c27c82828acf25b4025893f0ace138c30587c1930e2e74733846706ae43d41e783ef0c220a0c2d886548acf24fc3e0860b130e2e747408e6708ce259c1ab90f51cfe15742b3828313123a123e0c60b1cce39e423390f50816150420887c10939262638684f914de1c5c56c496d809625b24c3c45d085a102a4b6c60d0ecd24be18f8900912307a444847678c1238f2370c04b1c36168e3058e2a86e3159c1dc837121e9) (ReplayFast.packedGroup 6 0x1e64061837717be3c7c42b8f3c832f18243068ab107922a8425e80c31d16065c7444ab188221f0c25e8aad81863a5a553c41109e21f0c25e87f70c121834550cebd1e0a2f2c42b4a9f857a06e23c9ca7906461e4a54dc0c31d292a5e08580da8e6f190439b4a958f722a4e3cc8372951f030c7864a87898e29b2540c5f90bea3e4a212c4bd0849259e25e896694ff00f401d83d70376460253ec9330c7129ee000840d081629cc247813307190b4616881b6946707445194113850213040894a7584fa036a539c001081a04cc03b4a71809a007472a4a6d8e2e299a530c80b15cd044e06d811315cd297e0f48a3693b741ec77689db1a7929761ee86b894b73a947898d050c4e3e3a52cc4bf0759189e1ee84bf0c4e0eb2527c0b30002293a4edcf59050204344ed85f9208d276e1ee89da94ab0c7c0f246b789820a044f086b701b5293e04988fb91f600fa526c5f720cd271614084c701b627141d74a29945200ea525c60d1fa1291e3068ff0947f130420685410942207c3bf87af127300041408938947b12f425f8ee6945712fc5154a39a2ba238a51bc22303c528c625f8964945711bc4b24a298242049429e803e940314b426c49d78b9e1764288444388860a0a160ca1903a206d40db854d058127563db89bda2b243044a8c9bd075900764a8801c93a3141c1e949c7885a0a0c22d840a931317b418a827106c2079a4a7c30b129d25464c489510bda08e414d82ef029d2656232842c907f01d441f807c9313032411c498780020fcc02049818306061c03a44e18a5a13824b7c54b099125860f2833f0535254619f833703c9253e19f81e48dfb1c5c37e4949832a251631e89338ee21eca496c7990f91249e0f4821e920342dc24f48bd86c2008a446c60d1cc918c63068e6680971834710401d809618c400e4857865e214e47c821d124206e40f3870586b2098a216c42d13291ad60e881b68c63215c35e45db928226022e0c5ed0b8117561f883d28b371c142cd45c189f227f425a459b867a1ca2258d0f50b8e166a1c9c25b01ca036a174c5cf0ba21382163c80107590ad652589d101c62522142c28513ae03844a8429985e60492142c0e701ca24b2114c94f01c62752105c123129d06ce1b38176803b17d4025820b058e0e942f681b305d2007440087b90f32165c1148285056a06ec0da81b7079a06540f4829907261a2c222858b0b0a12c21c9c597124e0d8428382d7071e0b041e88a1907da170405f83930b26155e0008074853307a41e681b50b2e0ba42f6855707aa04d4345829900f616a612280be85330a64258858f09c1155e0f48597036e249c0da83610a0e0b5c1c782c107a2286430883ed0b8202fc03d858f0b2a299c52b8a6311ee18cc01643cd8d6a37fc13c8e4a85830f344a242b58326176c35a8e4a850b0e9417485ed019a09b415a82850b520e4c30c844509160f42142c3a50b2e0a142ea89070b061382142c0cd0bde001c00485ed04da24041ac82b5050a177c2f482c084530e942f68557045210b421b84e10b820f5420384b08b83141c2818283173a2e645b8888716f9165e27c83ef07a5155e1d285ed019a08a42168393058217544fe84e085830e9428184f909c20a0c01284b6803b0ba41d783ad08220f5c1e983d10a0e0b0423385c10aae165c156801d1cfa25fc73745979cfe25fc738401d8d6a26242f78a27138e2804499869501b6001c4b0801d00123382160c3ad07ae0f44233859705810a1648e81cd017e098c14286fa858317b4066826d05820ad431889008df70ce403d4597971225fc5c942e98bda14141e983d50c2a18643688653036906ce7148b751bde389c0d98e2b039a0ba470e827d121a388c4bf896f1002141c3cc88531c090ba65ba85ed019a240413682b505820c2c13141b38bda1bea0cbc3ad10021e6410e81e303ce07a4182819704be06ec14e81b28417012c163888d0bda082c45e8e651bfe39bc30485f51d0239f41748e4b04f2165a45ec5f50416012c45e82c692c3096c3f987db0c6626422d4c3930b52111245ec88d117a1ad44c389611452165c72f86091ce128a672186091c99289e0c98a25962a1ed2499c0011402262406e89330fe5271e430886322b21e644e34a0d8b0e1c32504c14900f928063b987830ffa1f6c4e3c3af04b617024c3c1cd065e167c1668986931337f46f985971bf1261e35a88f904c62e245c9859716f923e610e87cc917b17b40668901058a09b417488f9117918c618586310422098a45ec2b5039a0c322d4c5e10cd2124445e420b8096082c5cc86bc8417012c16385f50b51081e105820704c516a62d4888c8c630c2c0f181f704c516a62d488f90d7916a64c386b5065e17b410e8631036a06e42d481bb03a20b3401386f907ba2c324c3c5ed05d223e4066826d05820ad4480830b039a098a4b0ce630c1239fa47ccb9d0c122e0a446c5ed1c42182471585f51c4e1bee174888d1c3907ce10e81f303ce197418286570e661bea446ce290bda37bc13e888d1c4625fc40087fd0f321dd412d86950d260a7438b86db11da38b2446cdef1c5209f42f686311c5a1c5c34a886122b215a447c42e9819a2582163c04b05d20b1c4858e771bf6223473585f5050239d420b87f103761eaa446cb8f12191e56090810d129d1ce63dc87990f291af610e8738858f))) (q (ReplayFast.packedGroup 6 0x2a40cb8a8b018e17dc6c44af99fe21cdc73a41978196065c57bc60d015217e463486bd1fa12bd62fc8dc095b317dc8444a858bee3be20cbca8515b22bd406580a915ee1edc0cb4af78f06456456780578502015a0cbc0c91d92065c2fa902895eb032c56c8a850152116413d878322b2011402b8aeb8c1a2ba202bc4c701ba015c1d74ae99bf61cdc75c4ad995b2016c0548ae5819603246d94ad9950a02a402d8836877310441dc483784f606240658d6f152a17d44318de1106e0b746f34acd9cee1cdc7f94a8581522a1456c80cd0bee2b3256cc0a9158b17dc065902a950b17dc2fa8a85031202a402d80cb1956422477c81ed106e201435e82a915892a2e2fb8de2950b02a402d85f70196378a4aac5fb1efd057e2fb900c815303242fc80a90932057c621860d0d7a3ef241bc5ed033e0c8c53c856d0dfe0d1c3884835850240ba054c4990151177625e89e08153057c05444e581863ce21bdc0c31e750b1606480c31e3e1cdc704427f9be61cdc75841159b361cdc6ab40a98c1a17741bd85fb0bea17dc05484bf12da1e143dc827f15ee011408a82812292015406e427f8bba0dec2fd85f50bee02a425f896d0f7228c43068045022a065c0618b06832f07b48a4411581862baa054c60d0bda065c4aa80a91d763b2c1628e9481532b6c42487b7097a18341ff84230f860ebc27284eb07921fe43b7804512ee2c240f6863d0c7206540c8871b0e2e08f413f854f106e20d454291651516071408a80a900410dee304860d00b62bd40c485f50bee2c4c57c8ae512da0dec140878510c2037406d89658d2a1a4c35bc581066a238c43490e702a1177630684f10bba17d42fb86b70822108c2058af715f60dec3db804500b22c3c8a48ae88d6f1f0c3fb84bd15b11776278860d00b6000457a81890bea17dc57c896513c2114440f85dd07ae0f745898ae50d6e27fc0858ccd13c63692589cad51ac92c3e2378dfc961b1dfc3ea4b0988de37ba583c46f1c092c161a281e496071dac2b343998d3e088c237839896033a7439b8dee95f712fc25e8efe95f312fc25e8d7282bf18340af85fb0bf22be460386bd1edd2be60af860d00b617dc57b8af5084617e426e89cc95ef17d42fd8f77182e1af24e6c5fb0bf21b1c1bd87db0f86138c27880c304aa17ec11c86091e323c6c4e68e8695eb17ec5a186bd1b15066e10e81e3033606d2579c25b060a0a740f281b703d206ec0c74af1a1560972577c4c113c12bae70a87371e552ba62fa8cb70d7a3fe2572c5f716c61af46d34ae39d7a1cdc6ff4ad98bee2f2c56c4adb897a0dea0afc5f90bea057a195c32b08b1274e25f885713ee20044e9823682bf2b6c30680c302be10342a0813d15ca062402d8ae303ce07941c586fe95cb27dc11b415f8c1a016c2f6800502be2b7c571c9f715c613044f086bd1e412b8e2fb86bd1fa92b7e25f885712d92b6e06185f715b62ecc5e58bc715be2e8a56dc60d15b61af47594adf89e2109256dc60d15b62b7625e837b08b12b6e2fb8ad98d7a3af256bc4bf12d92b5610e88f903c606d4124820c80b717e402d4acf81923b22566c0c920552b2e2fa900a876b14d429c809280b7032c1da805b18d2214c5254991882226421dac5fb076a016c6098853148f18347ba445984f621ca1dac5f700b61e4c1da80bd922211bc05e43b589ba0ed46538853148d0ed6064818904720ed4429860d15890ed60028cab19662f0c22c83b495930a045364ac581923fcc7e18eb91fee215c561c86305b92aee2b690f4956b09e40c94ab18bda067c19181e90e22291638a894893db06ec52248738f6e1f6c1b947938ada43d42f6856d0f25215e3dc89ec909f1ffc1558f968e0f11bc34f822321ea1c1c32d405b8186016a087c5f70bea415202dc5f90bf6043c02d8be310a612763068f20821f127402d810e8f4309e4427410f8c121834026885714e6130414086b713c20444087881f0efe1ebc3b580dd032a1a5434985810dbe21cc3d08a9386620542539c8c710a628fe2fb8fd4918f17dc6384857980e214c7b743778fb61edc1bb485390a6087446344c5903e20a43d78a92893b1824306805b0bf23acc5d988571db907ce2fb85f91db5065e74b80c51d9904ce059807480b717ec099805b0c1a182455d4133832e102c20685af026629cc24781870a8212fc02d84f1093a208c3b8887d0c12183406485590ada04f414185f50bee13147db8fb51f7607cc7bd44c58bee1b9c2628a3e95431c5c50d44c58bda215c0f38f6d0ca613143ff4a3f90ae3de2099c05b1572016c0cb840b08a21034278854109461834410909d22262ac41e5405b832e10345508a73030e12fc2fb860d0c1228fc0648541000204cc03e81e900b640d442b8fc695430324304860d156a17dc0cb8aad097a17d41bd87b7109221fc5504ab5819213c42fb8197081a150430686090946208c40f877110fa1ebc2fa8aa1881a0004550813300fa07a40ca827b1d962ad475881f38e2e07ca55fc0c31d152ad62b68ed0832f03242fb8411032e2ad43fb84ef09e2183455dc0c3156d2ad62fb8197156a2ae60618e86956f3c2c5eb88571e352ad62fb819708220ea630684f11d5612f424f882510421ff488983a915630f5c1ee80011d3a33a40e881b713c60a74553c10b01d9065e553860d0c12065c25f896d0f72) (q (ReplayFast.packedGroup 6 0x40a202dc19900b603240d881970bf22b2c25e8a3f0bba104420c881f0c1a09fc3bf87af1272012408a427f83621834024827e80b70664064805b03621c6e2fa9020833303240cc460f898212820ccc19903622a3c0cc81b10c1e032c7c2460f80b606640d88f8309e23a7c2fc8a1d1efd06662fc819883d7030c79a4199836206640f582c58192030c79841eb858a07aa275c0cb15ed0b160d8860d00920b120f5c1eb00b62cac4e684bd050227fc40f860915b625b4250849f10c21e1427582dd0d2a1a4c06d871b0ef6153a0f5c0c9036217dc1bd41998c56066406481b11886183459e8fbc833303244638af3082e28fc31586850362016c0008acf0502131c4e2823912fe042c40080470f0a1ee457280dd229224e40a481e903d601d424984450ae2162c2c8815103321e6c1a591190c1e18244718a64947f13c403148c78c562d4c4638a3e96a72d4c5794acf81962b3a5a9c0c903622b140248417036213c43fb860d04fd2d260648ec6968b032c5a04b438192401a5a0c0c9203d2bce31580c915e52c5e64a8b3d1fcd2bce30681b100b6312c59e8fc09067032c0618f148aef0c640f341b18aee06c44198a818bf62a02539c0c31e1d292e0618f12906717e43158577036218342fd8c07167a3dba3c8c0cb01863d122bbc577149606c42fa85f901863d1a2bbc577149617e406181b101963d122bbc5f90aed1dee58b88328e3b030c74445778e3a0ddc4fb87830aed1c7638e81b10c1a2d1238eca7315e61e0c860857794e609ec52581b11682130442b8791093e128406d80dd10c613ac2bb86950d261c7438b88e310ce21a43bd90e70a9e011c0a84b4181863a3251fc60d147d231e4638b3c949717e40d88b431682032c5254b4396822d0c0d887370092032c72a4b4196a62d040d88b49021d2d4e5a98b41036218342fa85f91fa52d4e5a1818900921cdc5b6821d11f22cf40f38b5183720d641174b4f9c76180c718410f8bf2043a5a1cb4f16862d425a7c05b03622d045a74b5180b62d0452d4b4f9daa17fc7774b4194e62d045a4860d0c5606240d885f901963f446348b3c969327dc5774b418c1a06c45a08b458bf23aca5a0cb410c56062439b804916da2cf25a0cb4114e62d0e0d8805b10ae20a457785f90196411a579c27b0f6e1f6c57990a6968317e40d8805b1da92cf64298ad494e718ac0c481b10c1a17dc2fc8fd514e62b5259ccb390c02181483f4b399f4e17f47d44a398bea28e259bc5fb0bee3c62599c0c30bf63c4a598c0cb1f492c7e2fd8b1e965f17ec75243558bea0d52595c0cb01863d62594c17b02fa035a592c8e32272045a4f1c5f513c52b760658adc9637032c58d4b0981963bb2485c0cb1d4d0d560658b08836317d40d88355121617ec54dc0cb1f5d28e62fd8b289217242c0d88a9b06aa2c04263827908b2215c3c1915910c6037406d83af0d2a1a4c2c08335083205443048a38962f44644714b0181962b624f1c5f71ff10cae263832a92172a6c1aa805b14b62c5c263827d10ae1164400878314ba0eb406d83d7021617d402d80011a7e278c3068fe8836317d45928a9b06aa2cac58085fb0362030c78b41b18d0a095411c84bf093206c47bb80490e6e242a595cb2515360d542fd8b19165317dc7d94b2595360d5402d8a5b16022c5e2fa85fb1f4d2c0613e84bf10ae27dc16383771002218c3c88237093e0f643c183af0d2616642b985cd01b52a6e1aa8a9b16012c3e0658b0e95b317d456c4b018bea032c77b4add8bea41e254dc35515c62b7458085f515352c0625e89e10092430422c860d0bf62c02575c5f50bee3da2571c5f50bee3bfa56ec05b13b52ade77885fd1ddd296e2fa85f720fd276e2fa8eee939b030c74846b78c1a3dca1aac5fb06a90ea60fe84d7135d0d561d486b7074a016c06580c306aa105c4ed868509ba2734519c0471b29273634289cc93b7032c589805b0196030c1aa841715c61fdc2fb84f11e310d566c98fa51d4a3c4c21183548d6f0ea41d2862b00b6112412a80cb0d6e1a1413d84dd0472276c20b8a57097a131c0248aea93b70e9434284dd04f618ac02d844913b6131c52b842315ba375a4edc05b15ba3bb235bc6b713b6032c0238adf1515276e06180cb00b62c5a35bc6b7008e17dc6b946b780b62c521d4c9db009a0e9402d80cb01862adc1d484c704fa28cc4bf88010ffa1e143ba80db01ba1a5434986090d6d28ce7d28a5b1e2613c40d887ff14663dca1d4c68500b63a9455c8ea7082e0ea255bc0c30196276c02d8b1315c62c7c20b87f70c1a18242788ab6963f17dc7d44ae38bee3aaa4edcae308b209ec06180cb0f06456456d89db009225fc2638aea93b71a1402d80011dda276c26383ad01b618341eb810b13c63f9a163c4bf10ae0b1a58dc5f720f52b8e306805b0196030c58b80490bee2b8c5668b1990ae0f0258bc5f71eba3bc483d89f7097e278258ac5f71de1016e065805a948f0c1434f40a9819240a202dc5fb00b602a460986bd148d2c4e2fb85fb1f612c260618f62832f17d42fb902e80b7032c054819700b62bde06180c91e6d016e5848459162645643c1805b00ae2bda589c19701522c3e0618e92961302a40cb8b07818617dc7b2405b832e02a402d8b071612031c0668d7c961336cc0628d84960f032c58380a900b620dc57a4b0780b6) (ReplayFast.packedGroup 6 0x66c19580a900b6032c7cd419b819602a419585fb12160cac05485fb033617d454d419b81520cac2fd8a7103360aa43bd8b13158b131c42290cb12fd29c619580a90bf603247c2478b8196032472346b18bea3e72256c4ad07a5110e36f86b107c1066e3c5819b0152110c4f2c04913be38da0cdc19b065602a43c9cc130d791e2e221832b015217ec3bdcc13121a3e92221c32b0152016c2fd8f9a887b10f4221432b81920cac05480cb00b61dec3c589df1c8d1e2e02d877b00922c6c5a2477b819640521dcc7b90f322792195c3b90f160cac34280a9074a1e4c15487f503d2078c53880cb03122c6c56e80470ef529c60248b1b15b91e4e1dc878b06561e4c065832b015217d457c4793819601240228931100202a458d8b0920f2375c263829f040a0ebc210c41109ad0ee619580a90196016c2fa906486571e2c1dc89311002108415487f503d207b40f1832b04462c6c3c9477b84461dea195c78b077202a4024832b10a72c6c5844837821a036a3c9c68503122bdc00e84c712fe356a3bdca711ab910863c580a90f260cac0658ae8865711643c1893110c6200413d805b0656131c1d780dd01b61a5423f842308420cd43bd479381521e2c1dc8049019606243158b1b162d0ee641b80a900b624c44318b7b1262218c400805b07721cdc0658e608773016c7ee8ac5098e0b744bf83af1fca0ee43c948378152016c4988863008a0124429883716f70aa43fa81e90196067c77182dd20d5214e065905a906f016c06588371fba32044294b778bea17dc73e4b6588220eaa58dc90d08ce2c0601290f4959b10445044ac580b63ad439b8df6951717d45b24a8588ce0f52239c50b08e60f523c5c0a90f162b12526c533149d1e2e0548acd16022a2c20b805b019629345428279055202a4000825b06ee1f543c591590f5e0eac55a83d7037607041e984e301da042c02085f71a8d2a2e56680a9158a032c054805b00020aa45268b77100a07a40f68b1b151626044864b77819602a45424acd96ee02a42fb80cb00922b325bbc0a9163602a42fb805b0196419c655890c96cf10441b940a98bea02a238dc41f06ed09fe20f87a0815317ec06480a916ce2b54367871b04fe2ddc5bd84751c912dee42b84751c4d2dde7548ecb12622b8a054c27f00b63e740548b738192405a5b7c14901b902a602d827f1dca2c640544b6b85062ce62858ab188e20f5238dc049015317ec05443738ada1032054cab104fe1c6c05483731672388c25e8994956f12f456a893184f62a52054c93104fe12f425f89231bfa17f4054471b81922dac13f8373167212f45588ad50f323e9c7c180451b263a9414f827d02310dce0648b6f16d62ac413f8ad50f721e641b988570e350dce5a4837304f62ada5b7cb6b04fe12f452d4b6b956224c45b3c4bf097a09fc5714b658bee41b2558c0c904fe016c5588b618bea4172558c27f16c2016c2fa8ab096c317d413f805b1dc92b3e0228d9095633e744e9901693d7284c22c484d897e265240ac81508091e4e02d8e5f0e6e3f6a13fc79313d609fc56780c900b62ac420b882b0ff61ff43b88825046e15042a5884d203a2d7e4ef8e4e9563016c80989df1c8927ae2fd8b5f159e107c25f8ad50f721e14367879304fe011402480c916ae36c47c188610c560e944f5847108c23f0430590250bee06c4811828305020b7449c8585204e10445584b5f8f2609fc02d804916b703248094b5780022d2c2f189808f271e4c5328ace8f2709fc56780c90f252cf61a3870a8f272cf402d8793203a2d4c2fd8f8096a712fc509886105b92cf602d8b2f8bee4062054cbcb015237fa56dc0b300ed2b3e13f8adb159e2c56064804913be37ca160c2c102692b6e13f8adb0bee2b9425e8af30d9d2bde00e8d4e95e7119c5a44ae5979624347784adb84fe2b3e02d879b81923b1213fc27f082e1e6c25f882b07261fec3fe827904fa1dc441282370a82152c20b884d0bf617dc7dc484d8bda0c8c0cf871103d221324cac4750d9d1e6e2fd827f082e265456784bd0f86138c023869b0f352b3e024878113bf1a7c1118475026e027a4cac27f00b6265425e897f1d46456422c499580b6257e2fb8ee68f371a14024897f003a456422c8d528f0317dc6ff477b82a20434088879b0f020f821c9c7f7075e20043c2879907250b1e87a8995081909fe2fd827f0ef6257c13e805b058e3e6420f87db04b60a74154859f1ee51e563ca8d0292bf257c4e9827d097a016c60586bd0f263dc47d182a913bd09fe2fd827e924711a41b78922943b119c486840b0bbe17a40c181870e76113a13fc27f143a2b3c58f4ad5905220044a84acf84fe2874163441f897e26f2163c279097e016c1bb82c713ee1e0c8ac83d7093e037406d83af09c6139c27680e5083e0f4c565c80510db31f44364a1d93a62874532c4671461287602d88c68ef72874597805b0ef5287625e805b084a138c22c915914260eb41eb83d31dc1284e8ac90c112770ebc49d84a093d700044e2cb3d14262b5248ac5f720bd231e2fb8f9e8ef73a8c2eacba7121909fe58a85f700b63b9c5e5890c83630fbc0ccc4fd07a5045627e85d4815327ac234891480b717ec02d8199036203242fa8f8680b7066402d80c90bea06c4272405b80b6066408a80cd036217d4054411580b606640d885f50196)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37c359825511d524b6407881301be1acc12a877b1d8223ae35e8b330b3d204e40786b30e3a204c4e6890d08ce0e0c2eb872d11d5204e3bd8bd30d79203e4078813101e01244ef8e0090272c6c77946eb87de1bac30f480f815200142f9866f0cee01bc407881315ca12f413d842509c60f4c1eb83ad004e24b4400481380de105c3bd8f07097a09ec4d687f10fb61f22407c0a9000a17cc3378677101e1dec58d8eb71de20ae625e82b8901f3c1c25e82b91d811dee2a5877a857301bc13d84250e72138c15c477b882e1dec2288405101e204c8518825075626e4251477b87a20f541eb84e30ef529161398a44974330f41cd8da8973b03247e44b9b8186032479e4b998ada13cc20684110fed2e5e0618e9894f70324767442d885a29ea5cac0c31e352e4e5bc839b1aa901be58d806e971b1b8c3694b89808a35ea308c0c31c0d01be037861117121eac5c64b9198961af25c6c0a900022b744ef86639b42011471a41c98cc607225c4c7ab17092d1625f8b44970b02a40008add13be2b160248a35808e35524e2c0451b4120560648fca8fc703247e046118c222ae430887e3102a0d3c23a8ac48c231844037862b00020e944e28e9c943b3dec3378f78902b01bc31c461180de1f8c25f8639082e20ac3fd87fd1022209440a854b0c211fe60648f6c8c2302a400287f709e60124308873716ea1af231ccc0f0d7a3dca2eac0c31e3908ce337827480df1754119806e869f12fc367427781860d3a119c62b074a2872037c06f0fc6175413b8233139909de13b80c310561fec4088417097e1ff441288150a96012405480050c1618e438fc9df1c3118e688583230d3e385a1a7c0c91e7d09de25f86cf018602a400084751c1e011456e8d8284eb1b8c356412388ea39c2037c5d50fc6048c03782338c1608cc20b85d50fc602a4002800113be2b742f982750a9609dc33780491c0109de024804712ee358213ac0491c0508ce054800522162f3c1cd89df1aea011470040e981923b42037c123082e02a400284bf105601243fc87fb10021ff4889909510221dc43cc8825102a152c2a185470d9e182c0378b5f10e643c423a8e4c80df12fc054800105521e741c9825f04e609dc13a81a7035201bc0dd81e901d206bc31e863921ca05f41a7871f046628d25afc0c916bd2e0e33b867b204d2e060649024919f001407d41238152000409189df15ba1d7e6b680451bf1048e064860b097e1b3c06f849901520e943af868509ba1e748128c4b15da06c41cd89df08c2347c2a981231b62391408680a3119d1e76154819b0f3221123afc60b015200143af9023034240923afc0a900020aa40cd875f0f32097c12d830504e6069c0dd879d035d20e630590248bab20e42ea88391d4a277c0248dee96f719bc37186d090732c6c41c4b4584fa0e4a41cc7e3097e20e4367847514962b1602480c31c0920e606487e3097e1b3c23a88391f06012470e48398fc612fc3678475000a0aa43058b45107201245628e2b01f638a241cc0051f563eb441c80fb1f5120e613e8717108a20e450d4b45815200148858b45009238aa5a2d10b0be63eac33884f30ffe3ea259bc6510c451f8e58d87e301962c24595c04913be37ea576c1d715d30fcc23d89868fc72c6c3f180cb159b2cac02489df15991f8e06587e316362ba43d589e484b3043412c4ae995d22d143c5c9df00921e2a574c0a90552182c4ef8a210092011464a839b1bad28860028e6b1cf22b1407d8e7693d31b8c0d488f58d5a23d435447258d5a1aa439284d883c3098c109831703c11f8e0658ae91f4a01244ef8e2488f711ec31241c98fc627a40e48aed036e069c12083611442098a542c00515092cce1c1839105ad2c5e3058fc0895f12bc2f94b1388ea28623d5c1cb0f552c1e33c85f2936726dc0e581a71366069257cc4c7118b09f44624ae99826243256ec39b03fa2602566c0c31c2127964f28fe6957f012471b4a4d949a024a55bc423075d2a162f984af150927ae0548873800a442a308cf7d22163dea194c4bd13d502a6061805b01520ca474780c300b602a419480c910e618424ffc419075d21ce061805b01520ca479985fb1e2209e402d80a90652231c43989d322b220ac7a648c78186032c7a746118bea3d42272c5fb118d0d2e13e8f9e865302a4194834b06ab032455f434b81920ca4054834b0bea13921a5c329015213ac25f849906aa06241d285f7047213741bd828113fe207c0cd841f093e1ee443084e32292286c1e981e90c220d2a547c50d0d351f9e3dc819a88b310646bc4355865202a42fd832a83d703240f5432b81922a3a194c0c3065602a41948b0f0bee2adc74b432b81520ca42fd8e8686530ca438d80a906aa030c3f384c7065202a422c885722b2218c4bf83af05ba2cac208832b081a15b47b347e78152032c583452388ce243487a856917dd0ca60548329018617d42fd8f1686532b340cd879915ba211413e825d069a107c4308a1b097e1e1406e858106521c5c5748309008e1f9c291815095ef17b428686d495d32b3425f86cf0152119c5994add8152030c59b4acd815217ec4194a9b93be384a538c001053e0814182825d0fb61e0c8ac80dd159a0eba3bdc4a3218e0eaa256c1e7060a097a188c1fb06210cae1d783ad08220f5c256840c833712fc56a40a98bf6) (ReplayFast.packedGroup 6 0x3eac4d08d9890a7037c4754817840a10e432447a380c2095406188ea8eab0ab42798ac68d93001489844d181863c2a147c0c31d3507860f08061051d116618782628843182c6f5428f921a119c2eb85e509a20f520f0c06100de02a43aa860b03c2327438f908083c310843aa87a30c160aa43d5825500c2037c16c845901be12fc030806f01520e940008cbb0d9203d40868049008e39fc6f581fd102e2bfc0d4812103a625640f0828f09b91e8e3aa806104aa1164305806f1e011d5621087ab00c2095403780a90eaa12fc22c8ffb055a13cc24f882101ea444c68a879d821a03b23aac7ab04aa01bc3aa475f883236923aac4591d7510863d580610842095403784592102182c7f446c980de02a407a8d4c884301843d58b8500de108222cc0a9074a0014000871f03fe11644a144218c1610840618f6a8d3b030c792463981863cb222cc5f30bbe17a40d48981088e1a7432640f595da04d40eb80f5130d108633380a9074a000438f81ff084110b60008a428843177c2f489810ea9067613c873880c32c6c22c80df033a02a4030863908422cc413c842d1fce0aa412d87d50f5e2ad40dd81c115d234f2216c0610842325435e44218c7201840ce84210ebe09e40238049033a02a400286610be610b4364475f800a19847d8827d098e29c451946c99aba176c53842758cde09d2210c061084118e6030806f015218e483c8c950e3d18e6030842104aa02a400286611285108603789df009239d213fc1ff0f4501860ce845908421b2413f875f00c20014330863880c312fc13c819b07261e143dc841101ba065403088528c7318e43ce8fa88ebf01bc7f48fa705521b3613c825b0f32066a13fc6c9084206740d5827f0c711b26210819d097e095403780a9074a001459c86cd0cc217cc26e82390092011c0d88667123a10b43af8a63005a23dc0c382830d92354c1c2c2050709082e06f8017021a082a3afc27904fa38a2366c06f0092277c58c8e268d932a541e04421884202a400280010be610b438f8add00a5153659689b2884301bc054854d00de02a40008049008e10822a6cc970736277c6ec80451cd910864ef842088cb2c3406d419d88ca06745e1890c89af161c3224465833a2c240ce8b2a887b02a400089b288432b746af419d815200142f9866f074a137422c819d163610f405480050be619bc06f825500de277c44184d7084233c42a68ef1026a2bb415484bd0d9a08e4752827b149110b623a869b0cce1b2432a419d836202a400285f30cde005c3af8923085a02bc0ce80250fa102be4a883d107aa43d4205850b015d10b6491806f178e2bec6fe86cf008a11942168d708ebf10f405480050be619bc03789df1106135c2108bbd1de212f456a8799053e0e6c18290a71d4910862a580491bfe25dc1028421053d135e3af80470092353a239c4bd15a910f60d880a9000a17cc337867700de3c0c5e98f07097a1b3c4a88ef517a6011c0248d771c06081414f8473087a135a4a8c45b08ca0a0c21a8559081924b674e8bab0e3d220e4418eee8a9b33c475b83f3026a074431281b70dc61532441c0491bf91e2e25e89508a47131c83d445981861e2c22c85231eb111663c5806f1ec6001422c86611eca2c3c263827b152a29c440089ff1b091e2e05480050be619bc33b845901861e2c58d871b10272734556854b097a09ec26284a08f171c6c74d4459818601bc05484591ec63c545f7871f800207fc441445993d602a400285f30cde2c6c38f881303361e6449684591e263d7413e825d060a1e2a22cc4bf0a9608dc40f90a313723c6413e83af14e211624dcc2550152250e00081ff03ca06a440d830f052924b6037892d1eb5204e4e68aad097a1b3c024847510251c7e7b080490e3d24b603780491535203e5fe800113663c723c5c1ff03c91dee0008f1717e226ca30dc1bb1569132653e819086f70a0426442b9897e24ea037c0a900de2a1415c406f819601ba15ccb1b00df186c037878b168109d637182750d52163426c4267944a2ad2037c2b906f6037c03782790c3602a400280010ef6325413389df1fce0aa4402825b03d207b43ea81e303ca375c3d78221042a44ec1878ab50c1620fc13181bb20fa0fcc37486248ef70ae430d837b01be02a4024826713be2794154860b1441186e1bd861b101e02a400285f30ef61f8c496867b0c162e02496c06f057212fc1bd880f0c361dec3f189df125a0114054819b0f721e141d28db1000a17cc0c4862b0c162e0488581a117061374811823905021c5c49c894314cd1dee4ef82b90152001420b80490ef61fdc5af84f321e2442c726461b86f6037c05482678b3e0a1c133861a925b0324722480f857212fc0378279101e0e4c2088423082e066c429c27900021e143dc879901ba065412d814903d20aa403e8da086f72b3415c806f0152001425f885303d6105c41587f70ffa1dec3ba827721e2442c2f98b9b0ce21aec1bd82810d25214e15c819b00de215c15c480f80de09fc15ccb1b05722c545a4465781923ac230dc59f043a23ac36686cb036a195c30d83d28573032c15c885316560ae6407860b0571204e0618dec8573203c359825500de204c15c80df09e610944758ebc8573204c38e82b91559204e05480050be619c4496881316363ada409c0a9000a17cc338880f1026)) (q (ReplayFast.packedGroup 6 0x1eb422c43e186aa08bc064860d03d60f844d0442783d6284c4d6901287c3062425f81eb0152001424c83a501f6406426e82390502152427383e116a61c5c809854b21ad0f8680b82810cce298c21383d707c2187c373820a884f0eb401387fd03761dd42b388f287c312141f084270cbd152625f81eb0fee127c208881f0efe1ebc851893900ae36ba1e3c3c7000215321e3cf7b1ff630f438f4355819208bc1aa84f1097e27844148609103e428c1d683d70fee189c06f80a90002152442b83c707b2153621687771a110f660548f7b187a279438f84231ff50f1e25f862709e21fdc4f08829103e428c1d683d710ae037c054800500021acc1e383d9034216ac0e4854c8b571ddc68343d9800a03ec3168f78878f12fc4f0881f21460eb41ec88290f321dac3bf882109e209f42bf86950d26097406d86f70dea1c642e680e1078e16aa316c4110152250c1d48ff90846369a2a4c60d06ab08bc06483550a921ce442981eb0f2a18b47f1473984f22a5425f81eb1052288411b849f0a9613cc830454986aa08bc186c1eb0152182c1868fa1191a0e6c6e980451cce011c1cc906086ab08bc06483550a920d54054800503421acc24c84bf03d602a400083a509ba1a5c13e8b450afe0a743ca81b703961ce23cac41101523dc449183a90846367a39cc0df04720cbc0e887948d2f3f8434b8f9e8a9312fc0f582790726204c39c87a1105220045108783046e127c1d680dd01b6152c2a484e708fe0394565481384f212fc0f58a951052288411b854b1fb50d5618682a90d6607ac05480050afe06841aa457f897e09f43ff8b45108a13b43ed87d50f0645643b580dd01b60eb4349857f08fe17321aac0a900023e7c56e8dd1008a39941cc804720bd0c3615484bf03d6000413c88050726096c0f484110fb61e643c18a130782037402c8a091b950af675f842d1d5908be117835510262ae453287ab0e3908be18680c901be08bc306892c845f0d54409822f0b3e087415e82cd036a1be44db8ba6845f0d54409822f061a02a400280010342299475e8e9d1d7628fc56e84231ac90d56117830d01923b2c1aa88f98c1229ea1aac0c9061a0d5400280fb1d9a28fc20884170c1a2d2432b840d043a04f40f34813861a02a400288f91026068453e48f9861a032406f88f914ca24b64758a7086370c5c18d48f9861a02a400285f30cde299447c83b90b3e087415e82cd03c6079c0da8bcb0d8123e64ff8ebc845f0c34054822f150a183447c892c950b08bc0548a65125a02a400285f30b3e08742eec6cb10b108be11785dd14f6182418645dd86aa0c3406480a9000a198476684bd0bba28fc40f84110f5e428c1d683d70cce188c5558648845f0c34002822f1026198453ec609172d08be1868a7d045e23e6304821d11f2079c5e78b50877317741dc8828845f0014330859f043a23e44ff82cd179608ba53ec30d000a29944ff8ebd0cc229c63048ebe94cb18341864a499dd2290e305842d1d690c360f58a250f360c3475181eb0152000456e8d6b008a011c6fb83991dc128960618e8e9027204c1948aac861b07ac5248eb501be07ac512859f043a078c0f381b5176e092418646298c5225fa186c1cf061928960f580a9000a068477384bd077228945214a4983d602a4002860b1dd2068477381eb097a106c3ed8a13135a3b82521c8290942152c770443d992210f2519c6db0da5289625e83b914432004414893a942f12fc54a896c93ff177413d84c493cb2e847bd49cd8cde1b8c35349a18c16406a34bcc891365172e15685ca8d1f441c33386230c3e192432281bb0db607a438a869703221a3c7cf495197b61c7c78549239fbe30a438f8f708d9f19ec47e434f8c16183477441eb893203241a780610d9e07ac53289df10a6248c812860b0fc5248e0248e4d0c1638ba47bcfc71eda24e46cd41eb8d9e07ac030834f1736182c0238b570d7a2492367c34f00c229ec1aa80df11d6182c32b434f91ee018449189a1015200142f9867b0d9e19844a1819b0f721e141a784bf12a2119c3f18f8305022b9c06d81bb0382042c4c38d1e83d70d3c030846703d526860308923015200142f9867b134126e610189a9861e07924d0cb1b1721254605480050be619ec33084672045248e054800511ee17cc33d866100c21b3c4a184bf2216248c2a58237103e1dfc3d78049008e25444bb841113be387449c8d5692a3277c7254923921a02045af490d8092393a367c0a9000a17cc33d86611d9a12f43678b1515e523de054800521b21e8e030806f0f460184037804913be3922441c24f017d1e8e629890d204107860008c531f8a26cc7c3406184fe182c03081e113be23dc0248e788d9b199c311427f8f4609fc0f089df16361b3471b879380923f9a366c59f043a0a744d481e284ff02a403781e10d9a1e4c054806f03c21b3413f888285630ac450b48f7995e243483e48838002329c4d98fae8f47248c47b46cd986a3fc438f8f7483c301840f087a312a2268415486cd0c16277c44149a192a21c6c3d181e100c2182c5ca495984f2066c3dc87990f931f2455a49518f46248e305806113be2c6c70080491de51e8e0f087a311ee1c6c60089df121a386c0248f728bd717ac326490189e612f4480888691ef1e8c4ef8b1b1d6e01246f8488380de3ed47158049008a) (q (ReplayFast.packedGroup 6 0x163439446298bf2442a258c52d0961184625e89f88bd706ec51345dda2460efc296880c8b9b239c34845ab8e821b4a2cfc433077d159e2fb875c8a9b37dc0228d6a803b013400e42cd83620b322a4c5ed0d3103c62fb80f089db17dc4e644e78c021c7a268c5f511e512b6004885486370bdc0ee42c78636158c163447b8c16374a18dc2c70ab2271a0f7c0451c6507ae555849a838f07bc33281c703d60c6a22cc46b21e910f610a8262885b19c42fe8286884f1c8c384421b87ae2d920f5c21b0c822a7c0f543d98a6a1aaa1e3c6091ef50f062fd89b287270e7c44742cd923a2daa112c1d70016069a0f5c6650436089437c41e1a2b217aa0e5c0451bbd07261d081a0833b2b746aa417d83fe07943248647086a1c0a088c3a1000d03c633780f080af044402b81eb02f9015e0e481e104aa044402b80a9000a00043068609172e18e425f896d033a072c5ca41e183d604440e481e1059a095405483c107260f621e0c0c308590e4e0f581110392182c1c941e183d604445128279097e015c05481c90726182c1ec819d1052218c24f86c90d761a4c0f0417d82fa015c4f58609173505f6064817c83c3030c7a941cb839607821dcd10b0c710e4e0618f5486ab11bc721430d9052200415c41cb9366072c15d838b034e1ef414a428f8e2a0a3a15ec829100212f449d428f83d219320f0c00521e210b2088c30d02220af425f89e1103e1ebc3bf828f09e2015c05480050c12183431387f7082221cc5c080470d9243c46dc81e1127240d2186c111057a13c402b8b670fed0af61478111039223e2147c1c9022213c412a80df00ae02a4304860d051e12fc3138ad70fee2784208881f21460eb41eb82bd06e60c3420b83c6861b3eac2168fec857b1ee43c2800104f2067455a80db13da345a147c1110c1a18240e4825501be015c0548005057a3afc44783b91e09044602b81eb02221e6c1e08b5b097e07241aa84f3093e207c851882b16e60c34147876b0f5e037c05480050be61fdc1d6867f08220f5c216868e861b07ac08881c900ae02a4002830c86ab032480d430d8c1643c480d428f81923efa088c11103920d5425f805703d602a400083a5061a0e4c364828f09e60ab43ff8696851f02a4000828e8727126406f851504aa3f8c16c86c909e60ab426e8a88861b07241868354822307241aa81eb04f204443ed825b0f420ab41548fe2822312fc13c8393078207ac3c191592182036c06e83ad093e1284088847f09da0394402840310d90d560f581c906aa109c751435580ae02a41aa43c18782072402b80a9000a43c40f5879b00ae2e6480d442783d63ba412a80df0152290a1e0c3c1084e015c2b6840d082207ac05480050be6442c5a287f70ce213cc839442784aa015c06f81eb01523a8c002910b14910f061e080570152001488583558d920d521e0c057097e09e45b3839286ab07ac77489011dcd0cbe0ed8302851f32344d98fa084ef442c117c60b20c107264f58057845e015c0f580e9015209dc30681c90186203a13bc1eb045e015c074828f097e09dc306896d033a07260618f2e81d3030c7ab4057845e072406480571f1608bc0e480c918be07ac80e80a9000226cc306881480af072411780c903d640740748627097e13c400286090c1a25b44f087c320721e143dc881f082203ec8518057206d072619780df045e02a4000860d06aa12fc31389e1103e428c1d683d715be0f040e487771a1507260e48b3513650f067be8d1903ae11ec0204355865e183411780a900023b041aa8eaf17a626ca1aac22f065e183476086091e1202a400283b903423c1a197c1eb045e02a4002832f1f4610f47f285f3045e07ac775860b055241dc2bf866f20e90cbe0f5822f1dd609e44e98a950782418a117c1eb01920d54117817d0c1218345cd8925065e167c10e80c312d206d45ef86f882fb030c799417b82f605f406c43e18c123cb2166c0c31e2108be1f082cd08b2030c1aa822f097e03240548001084e0ea45258beb1366183434e44278c1a109a22cc22f04f2285c16643e1859a0f84117835514622b5c3068799018611bc22c859f043a0a74256445981520004268861115ba2e22213c0c3000a17cc213859f043a1dec2ee88ea884f254479443e193a608ba166c355045e07ac16683e1084d0b360f584bf0152152c1d4823713ee0b32213c0c31e990f860f580a91462274c23783e1008a030c70643e18002030c7888add1b010f660618f22859b0b340618f1117ce1c7a166c0c31ea10896166822503710ea62a5862886ab1164213822f019213c41f0835501be02a400287f70c4e18242f981e10cde23ac1ec41e189ce104405480010752250c0f0842316ae26cc6cd44e799fe1f043fc44598c1a109e1f08355045e03240f58f8103d6311c25f80a9000a000438f839b202e36bc21187f7075e13cc3fd87fd20361dc43ba85f30cde406438b86950fd218f21f0c35501be08bc25f80c901520f8421384f10c4e27843fb881f08221dfc3d790a3075a0f5c02b845911d618245ce4057875a0f5c0c480010d0a0a0449c805701b6332450188f688b30014000845903421ddc6914459800a03ec7e3442787c20d5406f822f019207ac7df88eb03d6001405481a120320a0462384bf065e109c3db886115ce452434981bb03d21b6c484862103ca) (ReplayFast.packedGroup 6 0x1440278b2109e226322abc0e70112175c0c08183004a050406585e50a26144431781870f7e061c0c0818311ae015446f40e78112175c0c08183004a050406585e50a2614443178187030a155c46888cb01ce23222abc183030a0144027891e81a302242eb8181030600940a080cb0bca144c28880c901a22cea289c181030600940a080cb0002006c04485e50bae177c43888eb0a26233c26d43b38646328c0248047030e06040c1832316d22e7c47c8074872b032c3178bc3021a2c9a1b7c4e310e103961b780e50c5d0dbe3178181030a1cd2072c36f01ce0394494436f8c5e06040c2893d01c22722158c62f03020614484862f0302061440942618cf6217a0b1c50510e1034e2f285df0cf219bc26d40d196c618bc044839103020e2c1c1818516960b4c14a827d0569006e0c0818304c2006a041c6670c8d006e41680890bae020c06985e506de144400d862f0722060c2ef8383030a015c4068865178613640b182d710aa32bc15689a512b6034454441638106006c02b80d3000223dc5ae85df0bca13645e1880d07420e540b1839103060e2c07d8903052a32ac15884c700aa26621b7c82d0106034c00d806110190b9e2fe875c8527002c3be42658e06191a041c025010502ae2a582928037099400d8b4d008a02aa00dc1810306006c2a081410192310c000888b060a061c03a873b03d2301c478814a84cb006c2a08083872a17942eb81870302060c2f485df088e203c2ab82e6803700940418b4d072a006c4078981000217942eb81810bd20b9a00dc0ab003631a4069804918c9020e00d8c690bbe17a41ca804d01a6111a00dc5df0bd20e5400d804d088e126404485e50bae061c0c0808306de318c288809b0c5e13c40c38183080e26ec02789188107006c0228b7e80370e542f285d7030217a45a6801b0106203c4c0800105cd020e2f485df072a006c2228b4d09320ecc09e829e80372d3401284990036060c0c08985030a24d42f285df1766136406889ee803706140c38025093217940c185df1766136400d88d311b6034448b401b8036020c5bf401b804a222c18283a1093218bc04485e50bae061c0c085e9030a0dbc631851109e224644b989f101c22a3485c8c4304ca15e458e83fd00362aba484c9cf01c2251a33ec3a30cf923e60ef809890cb034c64047a18db61e821cac865072a009447c490384fa09e4655897b182523e60c08183081a0504065805719290e5643283910302060c1c58395070600940238141010a032c02b8a2290cb21946328181030600940238141010a2d32432c025081902ae0558b7e901b2194621462f8112061c0c088f917d6240c59f8025008a43d45b8862f08d22032481c08911f22fac0c3818301e62f8c47b8001105923de0c3818311ed24061ce90fa91f302242f3804916e123de03b81631301034e065856901a523ce1eb812e84c30324130485383d2052a406c85317b5049e0ff81268a4b0aa413d8a2688cf0c7c481418b863e1a7a044c18b018602242338c4703020614304860d18b614946104467901a119c580880c90cb015c627480d8112312c2f3804916f915ee00683f91019022e0c3818101150226012808884cf09e413340898112031c069405d886201720a9cb6d04f22dd2044c153078a030c479857b02a60f14432808891e717942eb8181030a2842478cbb304f2301a0a9c86502a523ae1f4873090cb06040c280c30206041414e84e30302060c4758181030620a43cc886504bd23ae25185410281054e640815318d201844164261804a05020a9c18702a60e440c0838b072a0e0c0618179144618bc0228b8e82a7054c1308cae82a709540a9806118d222f61f488e090db312c5de827d1935215627884f7195d214e3068be690270394073892a8cfb19f4883408b948223c404589ca810b061c0c180848ff3000c2f943b38bae06040c185df028204fc191856e84ff0e2c1ca83b282c710442f485df074a25c4409882d018607a41d087f904fe2154429805702c6032c59341638196015c61a8c4f00c2058a42ac00122bd09fe000915f00ae214c13f80cb17dd09fe0d585e300ae0e942f28391071617a40c280cb17860a44593827f1902043413c83fd07ba252a429c05710a51fe602b80010ff2214e0658c12907b45242639169075d20b601280d2902b2de40228b4690270e94407c5e90bbe2b84222480d830e061401e47fb8152001a3fcc187030a29fa136c67b04d91fde2c584da8fd317e431247c18efe20da3dec5370ddd049629c81248efb17ec503429b86c20d6c1bf837d05360a4433a82708ed3122c22384490b22191a2a7c7690efa153a3d6c60b0389049e30081a480cf019c09347a18bea18922cac5950e5d1e6e0da82d28f2b04dc34f477b862e079a2c7c58f09b508962fd82248e0b0bbc3824465898209f4232884485970bbc52a88bd21dd089e11382ca8eef277c00347398c16421a15ac28505691c7e2c185b1050510f6110843c8e3320b42788fa08e13004c4d846f59fd23f3c2118da0819b1a0406684b689630d5c2584109819a142416481088d93088c04f46bb960a04fa355c6991fa23f542608eb28d331a644fa8eb88d33131c25f8ff28d2f0be408146918496019c106468f83f60792332c67b04e1197e33984b68c8311c441e462d8bea199c3248645068e)))) (q (q (ReplayFast.packedGroup 6 0x1e5e3cb86be86970d2c13c827b1dcd0d2e1a58ea28fbb13b43ee87ba91e7277412e48f184f607b43f7c7ef214d119e416856101150b2e23382cb125d1c0618e8a770e020792472c39f21b1237e00490fe91b709ec4ee90a680bb10c42ff805d0a6a0f0a46bd15921821e2a46ac67909710a3e40c828f005f00bc8a4412580860be409241838c020a7c0c18aa491a70c8c1c848d1883225da258c4b1032a0f243db90c11551232e064867b063a09c2464c43f0116104c29b86c69187088c0f180510139093612687a68dd70fa42fc861f0dd61b9c043470f83ca1c3c2c8880687070fa41c147798e461de244fc3a3160d056e1d1815b000d1b0e1b386c29113222474b8f49097e3d92444c8891d26131c7a2488b9e323c3413e8e869113130425e8e8c910b159438945af8b5e196a28fc3a3000a0e7c28f486d84f20a0479d486b9c3e070466c48658276068a42acec91d9a12f476144cb8a5e14c446c445f8ba61784288424f8bf643420dac4290115025605f8095049e06d2213c671084d116e22d8884814f029c141845f099520d621181ed12c520b625c84b71037140c267c4cf01152066260828121ad0dee260837a823303740a481190289205624684970135204e22f840a870717e41e9838307a1203e2de880d812e06ca238c05b000d11862388460812b123c04a47fb801643fa3e9d113154d1f1e1ac8363027d1efe56e85ef0ff506960e981a480470a24011479b8bc22062161c67f05851df6000875d8a0a12e425ac4b507aa1a2c2d7858313fa022a172c6ab03821222166c337059903f6067832d05ca2a6407e46ef83ea25ac04443818a761bba0c6c243071e0e040c643eb8bf20e2e006813510ee0fac50c852d0b1616d41c5808a8d531b8c33782330b1a1aa20c3c3590352069c17881868eaf10cc4f3475184b62c3441b431f8882017a161c31f04e309bc16182708e932a9440b8651122116a600986070f8e069413981bb106e1f8425d88f289f719e425b84b50aa213ec0454095812a16a239dc7d1122216bc21c801100ba17fc1de80350a6a1d8404542c385de079c0f289690045031606282c3062a09a2097c041024a04ba093c1ff024e07940f181a91036090c3174735903600640f14731882e2af2390c7b703251af621181ed129115ae0a086bd0289056e529856b033e0c8c0ad81448c7f18fc385471f8ada2222381c5ed0ad21c0c25c47058e0a3d7c28390608e0b14142848f4c8e0717b42b48307096d02162f680850971033648383070199014e0628052811b09a404681e48e030324137859d00451bee33f91530596137a2c0c24513690cd62c0833502a11be63908347126d0da61b4872c810f17e485e808705fe21ac43846d78a5e022a19ec33d01111b361d183a10b6215ba082c0050b7a16d408246cb8bde188c30f82430d1b0bfc044468986320222343c687114e1a2446146878d1a1a1c45746c787ee1cc2360c5f907751af61ae817680a3124c02846bb8012126c1a280768ccb0cec37d453f8a7e0c04377465591ca1c04474462f866e0d6c04445e98cce19522f3c4cb0bfe1a84068805c8bcb2aec53c856d064623322f1c5f50d99177e29d848d0115177628583d48baf3f243048fbe8b6f16dc32a45c1855a0aa468b457d8b72143a2bdc5b50b6e196a2abcf231e5a13bc793451f8b72040c28a423d8ea208f435f45178c1a41a2289c3ef01151186230808a89cf11041e144d58c1a3d52258caa3032912263638f911f62131c75344799de209e4811443d887a09e441a443d9d9609ec77f44159da209ec78343e587e623821e0c339028904ee1c4838f052904260b5810480a7042428480530276241a1d9d14d0a3e141c27f85af0d161554045439b91b228141cb4395861e1aea1c8c67711a90e2e24583f5077d0e0e2da83bf09160c4a1bac5ed0a3e141c04243718ca6276200cc01908790c4e00c85dc860f006425842cb80320b2a16bc0190e3d0b3600c8704858f006416342b580320b32159c01907810ac600c86bc815f006405742a78032139a14bc01907350a4600c837084d7006413542078032081a141c01909a909fe00c889e84c7006424442138032084a10ec0190ead063600c86f8830f0064360418580321d220c1c0190a2d060600c894c82a700643e940f380320f92011c0190045039e00c831281cb006418340d380320aca068c019054d023600c82968117006414140898032098a042c01907aa16bc34584b50b8215f2029c2c90cc9014603586a2804b05c4528401b873a180c0d040198302060c01281410032021420685e700a500662898181030600940a080c90002050c182801b073a02242eb8391030e0e2c2f485df0706179c00c807501e611040f483b308f20c8c2f181fd03be1cac1488051053a0b5c3cd825f10be03ec0dd87d50d961ebc045818d147602345ba408b8302060c01281410192054c024886c80a306040c18025028203241c8838b052202242eb80cb0bca144c288862f030a0ad40a9808d0562022a00cc5e70036144c02984150032078c13f89b70c1a205200cc513004a014c87a8181030605040648415028602241c8838303be194c10e82d306ea006c2fc8181030600940a0857b0112175c06585e50a261444000839d0c5e217c07d86d701a6448c30e80e501a2039c1ca85570032) (ReplayFast.packedGroup 6 0x1b61a4859480b717e4076815f00da030c024805a80db01b4064813081532c6c7e6405b8152016c7a08b1b1e85071e26090c2837309e45788ab4836f09e4014418f94c2183a076c9df0152016c06180c91e8201b4076415f819202a4098806d0186382a098c0a90262032c80441318152057c342849902620624076805b0152401406182c5087a13741ba82390502063c24f84e309e60f4c807861509c617b436886d506d608a429e8298831f04c421e8281015203b472082c500b64014000881f0efe1ebc06d883715ce0124022810b1a3606ec5a18dad00820fc4163413181522552076c0a900b6277c802406d819601b2038c2a900e101b605480ed0bf601b414e82a91ede06e402d8f8d036e18641e885ed055a0dc47cb40ed826201b4154829d0bee02a402d80ed0d6a3f347ea813504f6138c26286ab093d03b6098806d055a0aa414e80a900b603b40c782b11f99063e054818f0562343a0c7c27b04aa17dc2fd80a9031e3f5c0d8823909ba3acc355820a831f2a5441480df04aa06dc0dc8217038e06ec30c81cf0432064c1e980890f6a138c36187d9094609742a0830503ca0d140a140ed853a17dc054805b0bda41047ea80ed20b104c603682ad05520a74054805b0bda40f47e8905101db06dc0dc86170c321b4c32983d080db037c12a85f70bea02a4000844300da4134827827b10b61f543d780ed1a4e1fd40c981e903da070457a8fd103c607940e38211026220fa076c5f70152413c42d87d50f5e1f5c84a911300b640f416081351fa2138c076810b130e06ec0c78891035d01b622185f50152016c172845708aa01b222bc5f70152016c8208edb026a09e413384e304b606ec3eb87d3130d1156054805b04f6216c3ea876b087a13043ff88050d2a138c0f48717026a067c822443d8152016c00280011da62c6c3bb8ed5009237d2172c0a90886037c12a85f70bea0014000843d05ca09ec42d87db0faa1e0c3d7876b08ae33b43fa819303d207b40e081e303ca35a422a8eb288af09ec2608805106e1a540f48717033e34ba172c0df04aa17dc2fd80a9000a000476d8d2b04f2099c402875103d207b417281e303ca371422ac1c7042244ec41f443d84aa043c21e8d291db213043a8406da07e3b64036813488a715041c8435d86ba0262221c5f70bf602a47c884431a023e54750848904fa1d42221c0a90bee17ec7ca805b1f1a04d427187ff1d410eae2a8808a84df105c4bf83ab09760f5c3ee426d83ce269c109418784de061c13643fd8c4a12541fe412f801a04ba200c5870ca90f7e1ce862884eb17dc13a43758d0a24221a9c1fb0ddd0cb600787be85c3121422140258ba60092135c0df0e3108f6490826a805f1304017423b8bde11c2119c0c922ad08c62fb86a8824f1804093414f8192053a084c0c3021108b62ff90ba838700442cf419d86161a3a07ac5fb01e905ee2fb823281cf031c07341678cf21df20aec0cb0e05054606383748273161c2cd40ef8ce21c92075c6e30cde17dc3538343046500de24b8037110502b60058110811f00041c14071855a3f5a028c6d90da6275c22f85b90a62022a010c82109e2444c010815d01de03ac0868051015a0ac4038804702720aa40478eb682732d24047c13921e901c63068d6480a313c4410911300420574077829d01be11442de8051101a06e2028c821213a183427883cb07ae1824889802102ba03ac086805b00ae00040289123077e023c25d841100e102b602b882109e2444c010815d01de03ac15880511616043402d80ad009218343ca8df0815b001475b82a9055e3b1c86c8ef280a3043405640218562008402b8051015b1834759405180422084278911300ae126408680ed00a2183405686aa818318247eb40ad80ae00140648fbd055a028607d8fd680a32084889810d01da207c3bf805b106e183400280c91f7a09f41568fd503423f5a010c821213a13c440f877f0ede016c0008021079618241eb860d22460efc25d841100e2023c08680d9106e02840228050814309cc002800101423fb43f18da1221609f413c83b11fd63dcc33789e881430014000859f0be636a433d866f1b3609f46d3405184e6005c027801f03761c240288b9d04f23dea028c00521b2068402883cd1c350146111809900a2078a047c0011d6e167c1184071904620440028047009210142a1854b0a8e01c475f910b1d8101c640f877f1042444c08680d9106e03b4075832d06a6059c0388150804313c441091130ede016c228808f008e1004024845308aa18341ef810d01da03ac1a981670f4a1ea457e90e70eca02841eb87e1004208ec05640a1821a207c3bf800122460efc25d80d9106e05ec170832d066a05442e486bf0142026c0ce80c91c3609e471740a1845a043440f877f10461dc4410876f002e02842498051003e03042d48235038608f41d8863b1eed0f7e3648df0811f183422884f1011e3adc58582319aca01141cc8df0811f2084889876f021a03b407585a7011e08c422b83df08fa0082118c353103a08c40b345b78e9e1e7a2dac5b50b6d149e13d85cd031d110e293844289fb13f4045490990aa13042639008920f076c13149038916196247cc2a905562c92019c34b203200cc7c045579cda395c20c8d5e89ef155c27b8fe309e23fd227bc4f309ee3f7247bc4d51e59)) (q (ReplayFast.packedGroup 6 0x182c726431986321c2a3d4c60b1ebd0c6618c823c8f4b0e748664577803215dc044470b8e7a19dc1c8870b0b0e1cba3cfc60b20951e6e00883828f2f182c83e47958cee2402221d10b08850bb62f182ed11b11e3e3058e708f1712fc25e8ef08e3f0b1c1b984370ada26ac55d89a7064629e4329895680e70dcc38f8073033d034600880d103851d5e3ab87528efb015c5394773818643323b2c4bf04f245ba163c37314f2067c16385e488df11bc46189e68ec72c6c7cd4761963638822d8c0b30b611d7607d8f488eb336e407d8db682bf10cc409815e8ea700442198b0b081a17e406883be8e9f011472147438c1641a2192c3250f2d1d06340885e8e6f0cf4041472b89e62a42392c667010d1c8633b910685830e7c39041d183a21d6416083f3143217dc59b47218cfe441a38cc6730b911c2620882988e072484044416992fe05a434a44d3890a134c52746ef873a068208ec3f902391b7625f83a88daf081414c46cb84f2096a037c06f0b991b0e118872a8d7f07b44a28190859319ec164850d11c2262c47246bb874619e4883439b8cee17d488387f90ea619dc2fa82870e7a199c2f488590446088410a879b0d960e6c89e44ad83b600ea0f5c1eb095910f634f8223060a214c0f14357882e0d5c25d843d22de1c5413980f08a5714ac47c46b58bc623bc46c46b1898e1fc210dc5e304360a6223ec3a308f91aa628382568d4f1f0440f46a58cde17222fec5fd0c791a3e1cf85668d1b07a414c4655897a09ec4de8720823b0034020811d0665192613d86188c87181431ec39f034118ee41b87730efe1ff440f878a8c5306c413a44478b22111a30bc6e30c2e2dea25ac67910bd095e33980c7096a095a30fc013070518660e082a9144d185e36a836513860b4a2eec605052d173633c875c8b9317dc14345bd91f600f22d8c5390a6a00f2252c4a51401169e28380c70965167e37383fb0c3d166e15582a91ebd0406080859586d61b422acc5ad0dad05c60b8809a8aa31834794454785a23f3a0fcc48d03f114a62d885e8896f19e425b830711a90826104829889f70d1c4ce840c88bb19e427d855d096d073e22e81ce845b17fc11686a10a5219222a1c6490c8a14a61a388e889b7173c2e884da8a27102c068840c8a17102c206845d07551416009812689fb16142c584b285d312e4259867305d113be1548750899f14b426744ed801e0442257c05b095d130e2c9856a892f3d747ad87171ec1124e28584fc890b000402d9122836b10bc0da447d8ce62b4a122d185094e026c122876288e307fc420446d898209f486b445786d601421e9c68b0a260f4a22ac55921e9110e3058e5a886b182c73c442b8bf60a5a210c60b20590eae2ae83aa880710d4215808a87cf07040c9439b873600641edc6e903b613421cdc8590e821d0c502839b01120bfc2f1437987d22022053c0b30d750176218805d0d420f0c3b080a709b50d5e0bd8a4509d90cd620b863c8667448c3fb83be85db092434642d19fb2152c7e841f986ae14d404541f183e2183423d41f19b5218246cf41b78c1236a20a8c4bd13261f7a08bc11706b606da096c1f90111045e2fa83e7025a33340a88da506f209ec0e08a270552045a0a8c1ab03e20c141bc83e704f605446ec81e503d206540ae87b91bc20af4199412d83e20c141f382d11b4a1ad414e8d71025a2012168c3e705a207c41828379055204b43fa42d186f20bb46c38685058207446e782d107b50bb66d28117822e0cca0f8c2ed0faa1ebc02d85ef07ce001c0f88d70866717e46e142ed86f2429c1f3425984fa20da0a8c04904b1045e1998de902a2378425e8d8707ce17b419a8403199a04d46b88dcf0502045c2778deb05da1f6c43086930db61b5414e82c910b606da176c4bd22b243041d782ed0c1d100e1998de902a2378425e8d8707ce07043068dcf07a60f5c013827304f636d43528420866b361c3068dcf0a1a108208bc4bd050206644fc87df037e070440f877f0ed6037406d8a1b0a52045c3c790e706690546306815086671a1408742ed88221504201840d1bb105466c381511b9d07c62fa810f0bf2370c2638279032a07a455a8235031200540f28017060a429c47987db0faa0ccc3c191590ed607c453a83ad0d261f3c176852922321b743d686de887b25fc20b87ec8813032c148408580b6141404243e78bf617d46cb43db8c1237aa12ccda50e6e357a0dbc5f51b69065e26183db0759043e0db8a5b021e01245bb410f821e1cdc4f1410f836e296c02d85ef021e10242bc8196821f1834545810f15c5065e02383e6821f28e40e0810f04b22b641ad81970fce2ad212cca390382016c042815109c62bac1ad8197156a0aa412c87b0836f043c0db815d15b20c3457143f1801204420dbc1b7032e0fc410f44098bee17d46a541b787e228e40f28305036e2b8a1f8c7b9147207a40ca835b032e09e457143e78bea0de62fb8de886b7016c2f689890e010cf61ad833c86e30e7c89b434984020792172c06b13810b1e1a386430dfd0b162978510853317d41bc42298c0a459a10cc5fb0d61085e2e3840d086a022a0afc05b2192070c58583570a6a11b404540f382be016c00083d10bba03cc0458761081108461f384f907a5073e235808a83332b9c40588b882bf0f9c0cc41318a66024a076c30511e1) (q (ReplayFast.packedGroup 6 0x182c0428e2a80df01bc157c681029d073610881cc80df1c6415786bb00dd0abe03782af068f453427f80c70a0e17d41cf866708c213f414c862d0c8a0d1c20085a6855f0abc07280490c16385a157c0e509c2039403780490552182c2678e811c560fcc13d85eb0bc501be157848b09f219e40b183b31e6201bc79c44f989160394270c0490f59122e1cf848b02b719e40ad448b855e012407285a301ca182c70b8e811cfe141c4e8827b026a21c41eb8ce51cb620bc8b483e6855f0abc1eac679073e056a157c48b01ca0e7c09a83eb09c20f5415482af0af23e2481a9039206236e438b8a0b035a1afa270c48b01ca0e7c09a83d50af2182c0248e4d1d0238ac73f8d6303da1fd2245c0e50c160124267444b810e23ac438866908950f3e27e83ce866b1c5c19a43cf888a124424583ce899f39347408ce50c9238aa261c31d10a2067450f41cd92ea0732032c06509c1056e04285f281cb03943d580e5008e01246aa800f145903d607a87fa81cb056c0724375874a0dd2254c4a909f512c628983be845b10c411641878cf6061a12bc01104ad05f62f6817c895f1df4419405d8bfe0172225c4cd10350f561d184ae84530e8c1144345868a1a42036c18900d90ba6811866f20490a3e260828e85c712f4258425788762322113c2e30a55073606581cc81cb089c072808f02c61bac0438673123a0732072c3e913a2023c1ff86670cd221c427c8503099e039404586c10896130a113c2e90a0e0f5427f8257044e0ac4230854f009238fc7188e1b1c7609ec0238d55070a37c42338e388a9f3db47e58fbd1f8e011c6cd83851d623f141408467898e05a638b816885d30ac41d180491c621c6417486790be6007451a42e9844e0ac47178e1b0e3238ec13d8e3f1c0e38f415688870fea289c3ed87d503d206ec8ac876b0436246c71c42bb8746032c00382bb0a06158417442bb8116019400a414f829e1c041b08a76844f1a041ad8286839b119c2aa882c812b141c09a85070d16453404a82bb0a0e21c42cb80c70746073423082270aaa13f404481590a9e0054003454f8cca05121ddc975019617e41f4887110f6140c40d84610776155426140658196173c0ab85550ad500ae1cf877708ea20241118659013a078c24a802b00ca1a8a23fc00108fd056e065815a8a3b12ec54b401f821a007a122c8150489129624f808f1dc5127e77180611dad11fe2d88a4e88a70014447406d812201b21bac85506ea12fc8154059855209e4402825b00b225e2221c7b907cd09160b5824487cb36f46bf83e51b8d109e335820c84ef09e4774426d84f61fba126c1d9049908f60e0818e837b269c344826c80db09dc03680cb00b600140de806d00ae09dc02d80050002110c1c1860d0c1608f21fac60d1dc509de38f806d04ee032c02d80050092442c3cb42778e3e01b402d80050002015c02487c10706183413b438d8c1a2682151c049008a36fa0dfc3b1088206fa036c60d00d906f6305842680db01b40de860b047a0fa42fc839d14f2442c89880870ca20f4211ec3df1ccd06fe1fa838c837b012403680450bf20e7438f860b221605e46ee406d837a06fc036823d033e07a4151860d1ca10a8e1cf888f1cb21fd414e82a90556382c72d88e12216185457b423d80da08f430682a285db0f5c14542a385da067c0ad8ad103d237ec7308e7504f20e7c20b888f0545109e8858e7885db056c160c0471ab908f6036860d0932095411e82c105da0e4625f8279135a1edc3ed87c885db0e7c0cf8ad1111e07a46fe83cd0bb6105c8b742c1833e2b440f48e63082e1d946fb423d847a095424c8b19073e353c0cf8419111e07a41e682a38bb645ba11ec0471ab106f60df806d0e3e394c378815b1cd62e2c5c381bd1bf106fe38f806d084e06fc024819f03d23b54402829d05520aac7a1904b0cee190446f8287089a120457b41bf80921c7c213806d047a09e4191819f15a2056c0f481950f6e1e0c594860b037e41f4160867705d906fe13c819f03d206543db90c106461bc40de823708a6327a0dec279097e0c943db87db156a06540df81bd054508f638f823d02b63bb2160c60d20b508f638f842700da0c8c53c819f058209ec139825508f2182c7798391044208f411884a502f50b060f4806d0e3e06543f987b7053a0aac3788bbf17763bcc192867705821e2a192d15921820ebc1d6849f08fe1282151c25b04ba0a8c1924427809201b4213871f008a1bc46df8b5916aa056c6eb8857097e20a44008237093e0ebc1d6847f8b3215cc28e847f0a9d1906306903a884f1c7c02280491ad90fb650f814685db1724190406d80da1bec176860d07d90fbe1ce877287db067c19180491c921eb40f4867710be0c842e4835720090c8633b873d167a1c2a176c60d0e3e0e6c176421d8bea1c8c5bd84270f76087432242ed8df6199c2fa832314f2067c4dc822105da268432083ed07de022c2ad8727028a16fc322406d8c1a01b2160c73d171901b638f806d1c8a397c33f87cb06420e7c160888f12ba1cf43c7406d8fa617dc2fa871f00da0c8c3058045204a36c4388c9a70e1501b62fb85f50bda1c7c0d587cb22a60c84177895d06ca1cfc39e82db045e13fc48e808b0ab61c4403681448fa71c7c37d9013073e442c41c47cf80b621ca3e0d10b0f3d1efe13c86188f5b) (ReplayFast.packedGroup 6 0x32c2b484b689ff07dc0f144fd94ee1bfc10f44fb8cea053a270c70f0ce21c4a267c01108820ec41028aa50b0201e2207c17902d6103c1ca8a1e80e701cc16344b99c3601146c544ab881643d42b181b4860f0c1c25c444b8742200a21cc50911a910d626088c480bb000402e85e687cb0c7414f43cf879e0a7a096c01902590f56201850a879f244421c8aa50fa2081409c864a849f00440884167849e059c0238049011e05e41bc8d62849f182c127438b808e36a21a3c0471b55093e0b382b107d20e0c40481d180222b120b3c1670176182c0e88391009200ac70041d182ce182c024802b1cb5059e0b382b101761c6c024802b1be1059e158802b009238c205dc06f017601240b340bb849e07441ff8255017601bc015804919be070421a88bd003638442928e7685a30a0c360424f83a200ac1ff8255017601bc1cf804919be39543058e7901f639dc13d861907ce38443db88e122b20f5c35c8dfa83a301bc01582b1157d072e33383470531045e037824f01ea407c08b805b00ae0e2c8034117849e03d41cf83ce81eb0fac07a824f022e030c0e58057026a0fcc02380491b5a293472041cb849e045c02d81d100de40243d1813507e6182c81681cb050d045e12781d1008e0b441cf85791b5a36340368dbb0a96359c25f860b0c6a0ea42088db5022e0a3c3ac42d1873e15e403780471b6507461f582d1049e0f5402b81d11f790f56015824f073e15e41e9c049008e355a168c24f00de07447e1424f81ea01661f580bb00de0e7c02c8f8f00c215e46c98045049d016605d82d100b20f4c30583d512b204d4271850d1d220aa4352878b15663bc21eac9591de50f4e05d82d100b20f4c8258ed5026a0fcc271850d1e860aa413387ff03760a2c82443d38c160b4202cc06f073e411c7d280610af2375c776860b20fa04d41f9850d1eb20aa402c8267098e06ec145907a85a30b4405d82b11f9e3dcc38d8eb685a302ec03781d11fcd045613c875481770fac07a811501760b441cf806f00c215e41e98047009200ac6a943d38722011c024802b1a9d04561cf806f017601842bc811482cf00ac7124115805601bc16040bb81ea059c16883d3022a0f5435983c50176011c6e48d6907ca04d42a582790552138c56084a2822b0f541cf80310af204547508f0f026a0aa427187ff119e3e5208ac39f0af200c41ea8115009204d41f984e3149e39746fa89f715210f5608a806f073e04d41f9850d0092011c72a844b1b810f4e168860b16260e4e0248e5a82cf0b441e980f500da06ac037839f02ce04d41c9910b09c63e544278ea087a70b44036839f00b615e4540862b089203d4540839f00b615e40378d8f083a17dc7ca8ea1091208e426e827d14ad0b4603782d100c207441cf857907a6001c00580471b161c6c6b243d3873e01bc030857904210b460e883d305a20f52225ca4f0af10b46759839f22163f640378fd105a23dbc00581271fa618f47ea86ab04fa25ba168c39f221601bc1688fd10c7a3f544fb860e87ab07441e983d51d6601bc7e8839f04f204d4271844b05a2128c41480470f32367412d803100e23c82225d1311faa27dc45c4447808e362a1eac0f51edd0f4e015805b073e07442bc8ac48583012416043cf8af20da66d880450056391215dc83b04b9093e0158e228423011c6d141cd8b0a162456d41cb8d8a23620b3cfd100da3e420b1c10909560bcc4b482d482b727cc3af406f805601ba0acc0471f9d039e0ac81448177363c0238f8e810b0e5c1b485e880f7133c13c84e080530c14014406f963601bc042807b07aa39c203dc08500de01ec3d580e6810b01ec05d801302c6021205dc16702b601ec07a85fb00de0f141278287052e0f3c33c86730892072c15d8705039a37748408d43210613fc345914d0146108c38b80bb042211820e6c06f07aa3d7a0b3c07b0bf6059c340828682cf037c0b3815b00f61eac2fd806f049e0f5416c8287052e19cc1e784490576421c8128ddd210642041548717084607321e7c5fb052e0eee33381ff131e24741a3c4470c8d0aee3058166849f059c03d85fb00de0a1c33c879e8423244c506858d0b4d059e037807b0f5617ec14b89c482b7093c03d40e78c1638d203dc07b04220fa44e883ba817f15a4066409591ce0b7203dc2af00de2c6c03d80cb012a1734812409580f601bc58d82b1162d01ee03d8095163601bc71a80cb0c1617347384095812a07442cb891d057501ee58d806f02ce01ec78980c70b9a3eac04a84fa80f7056c2838ab101961aa4345806f02ce0ac40738b1b073e001c225834707a60f3c2aa80151242055c05f814500f60c140f4826d08f2052a0adc167056201bc58d8f25073e182c0ad8f5e81cf2c6c07384fc82cf2c6c0378a2d02ce153c7d582b109f5153e03782b102ce032c58d85611fda153c46f80451bb9158658d860b055a3f3c75b8279008a36840048d130ea2131c38c8fea8a9f2c6c6a1861904f61c64841452b84f61c5c35e438187021882289c2791d6d140e71a806d1c4513f6789806d1e4913ee3058f7289f3182c7d544e184fa3de2267ce9d04f63af2225c507026903963059038810b0214225406f87aa0394024806f0c1610ac245c0471ac510060ff81830ed2263a1d9c67921e5073637c8a82810b19cc0e6406f80de0394036804921a2))))) (q (q (q (ReplayFast.packedGroup 6 0xd9e8859056862b442c6e34289883a176a0cec48f0047008c0afc5fb052e1c0437f4023833a1bac0af850900fe087c53b81f506ce06cc0448023056e08ca03fc5cf0b6601fc362419d8dd617ec0ce860d0c1606ac111802b0d3e078c18a81f501120a2400190d907f91c0618e869e8dff06740af821f14ee07d41b38089004608cc15b88310ac6192a375c35b052d1b1618e80c902890c4e22f82c506251b06305860d20851ae6059822b84561ae235fc0c90af11af686c8de48d7305bc04c42898bf60a240ea81a68d6f152c8a390f708091a9e0238d6a8d4713043538aee8d23011c0f843fd83e2011c83042e587fa1882149c4c70d2904960eb8293044a0fe402f887705ca0492339c057118d12068c28cf888eb152c30744698902236401c84d081e711a40798110804b01bc23a88090d360914012899e848b05ac1cf880908ea0912324c509081d18fe03783a3160e406a318c3a30765179e037889f1ea9154e6e6804720b5122e024848a881f00642074173842602240b9809e8a1307ec4d4448fa026011c6d7436d86da051c09f87450a11027e04f8099091e154a207c1e7081e078a2efc5a32079174639486468b772c6c80345a5930641422d1cb1b208d165e3058b1b20950c860228dd283531cf433b895d064206a229fc1f10a770114733411d823a04ba104c441041114a600c865a8a17182c306850a8a1b199c2d241d383ea074c43240438c4a14fc021450b8092399a281c3970b762162117c60d045d13e60238dce89af182c306906e899b00ac02544c3808e373225cc0471ba104be0eb83f9025d124e18b816d028d11863058630823b181c0eb811c88bb06ac30583c71f41116e0228dd0887f006439a81e7081f07d418b80888807181c14b43df8c16183483b40d3870e034a073c06f01cd0b1e061840e82b70e940ad415f8192130a079c45b01e503460af80d082cf06240b341cd8012073212cc06f0f4503d61588f7480c30ffc07a405980de0182025c0590562386c12c8e2500de012a12cc2b100b2386c02582c700b238a41588e1b04b21c7c28183df1c3e100c71381650972168a201c05907be387c02b82b11c36096438f860b073638aa1efc2590562016470d860b07be38aa12cc2b100b2386c306825900b20b1c710425980b20ac470d860d00b237bc71484c11c5a0ac470d8e210ec20e7c711854b228e207c3bf90a30c1638ac12c8e1f137e234471384031aa5096602c885f07d622f433d8cd31c0a096470e42c7873e0ac402c8e1b0c1603ec71542878cea180c14340598d6e01640248fa5058e1d8a02cc2b100b20b1c7b8804916363dca02cc2c7087e01640248f990742182c286443f80b2012458d839f0d0a182c7d58b1f034110ee4d3832315a21c2a02cc2c70876016438f85968877016438f8049073e0c8c0cf84f90cee1cf4885863f064101660248058880709948834059858e01643058403073e2c6c7c18fab06b64362201cf8111963e821a5c5f921b1016602c860b058e0d2c7cc8fa91f5a3e3c7d582b511ae21840228d93070a3e9c21a8ea486972c6c12a82c70d6e3e7c7d18f8d097a2b3c1e78f9d0df21c5c26e82390696299a02cc60b058e100c7cc8fab00b200d42f34059917a095402c86f90bce004447588ff087e10ec24990df08c214e411c864888072c6c1638753159d0b1e02482b10c1a0b1c1e386151ee5085e10b845c86930c3c1a442c78c1a0ac42018049058e3dca25cc54111a5100e35b82b10d4613343068f6f1eea015c20183f1056212e2201c40305621adc3068f751ef213347b78f7d0d4633f41ee84b916460f3c3fe8f770eea10d474e44cd8d460ac43068753097112ae2e8846b0955100e34882b10c1a232c7b6421788d6199c2fa84d10bc614ec2ef840309ae085a22ed0f50a5202121dbc3a30cf217cc1db845d0bc210a428543b7899a0edc2854487874619cc24343ab89620d4421481b50756116235bc06f0d6e1af415886b90a0e3e8235cc06f0d711af635b806f0b2d1ae63058f708d6f1a4433c86a30d530e8c0ae85f28d470ac402486b68d230ac41e3468b872e2164235896b0e59099633385ed053e08141c28264878f18341e34689808e3602335c9d515cd199633a88fc8cbf0e842b3464b94ee214440790f48c9334147d68f131f4e3a947d4810d0e2e09f44a9464188d606d201ac011088218b401a46358d8e06d210ec667043910de6ee910b1bbd0b1e21b89ab058d10de1638373086e2aec2b689a714f20c8c39788cc8c2b17dc0e445eb8c060722116c667045903de1d080f68bd324740e545e7808a364a183c673060e197a2ced06b00ae411224fc49f00ae3b4a2c7c4331621139e2ce906687ef34dc21a8d34817b02f43a443b1802217fc2734065945e019452941bf80220ec422081bf07ee163c01a45db883240fa2e6c43106e516c672380571c81169e2ff90d081a3016c585843301a210322cec0572081166673080571ca1165e0248f988b1b012481d4589809237da2c0cb1b022d15ce1d1867301ed039e82380bb2011034e2ad80d301cd15862a0828e8aab030c7a440778b0a01da2a7c0b3001228a222ac0b3001200ea04ac09522910e061c08622889f1154227840a88731c5c41a40c7818e10e2292c4c114e9143607d8fa08a1316242b744df863a137c2ce89608a0f) (ReplayFast.packedGroup 6 0x430c0238305053e367a1aace3d06a701146d4433b9b46011471b43159b3a011471841ef83de367a188ceb5051e3f82172c60920050b361cb84270cb10b06025806f06f23e42114c1e90e12405a10ac667099616d428741cd839a01942b741fb867604ca0fad1072115073e08681c102250606001845c8047227c02d83b68007000c0ff81e503c6008c30281cb015b085439b400380062c6c00183a10046181489880ad0006073c01140ad8046000c0c081fb02a610bc214801313860d4c05641cf8c0a0694284840f00160a3437681d503960b9431284a907b105c621482830c6902b6294846b039e0a0c363400382e20e7c05680030046181430581a11de502b60568171073e000c3058047004618140d08d7482e3000c0118605069e19bc3fc81a4817301246f940038c16008c3028297000605c405c81d79bba00ac0228e70817302e400141cb8c0a0a340ea81a282e3008c30282970c16000c0118605073e00ac0d0848a8173190c0114003800602b62ee802280cb02cc23b81708007008c001860d015a019401181cb1b96008c022822f033a397a032c0650006008a032c0ad0046072c30680650172011c6ea8dcf0dba373205cc2290045019605680b8800719c430285f30006270c03283110aed0676302866f0ff228dc0eb819c839707fc30286670532072c20085d309221eec04241d7851a1b9447a41a593861922056c39d0046181430680ad0c160684830419d946e07ec21f40ad8c1a011c1ce80230c0a068423d406583ea0692011c023163610ac0118065015a06740eb8eef13b60eea0ebc5fb0776011c6b840ad80460194056819d058235b402281d6858317ec305804700ca008c1cf8d731ad235d40b28049221600ac2a58e0283af00ac6fc419d8c3e008a056c02300de01946b780471dd9008e2fd82970bf6067424c80650046183476282c1059a075c24f80ac83af0b340eb819c859b01943068d6b05820194022846f1bed075e24c811d83ae08941fc811d05f61fa2160c0650c1a1a9c770419d80ca0fd4032889f069d01960ce8065052b0a5c02d84ec833b019458d806502fa1834032819d1ba20e640228e64833b0a5401180650582183418a82cd04fa17ec47e8499033a0e643418509081e075437486210cd2113c32881e7060a09743cc8045057a394214ac02300ca0b0430684c1062a0b3413e849909ba0e840d581f11b7a373c4c182bd0df237543cc8717108a299c0d68509052a0bdc50742cd9b5e0b34802431585821264032818102a610bc40380230bca0a8a166c04506aa28c2160c0650742008c305860d0582419c8348dcd202a05f44c1827d20ca41ac38b82a3207a131c211817f82fe0a4a160c60d0c1601940d585fb0c620b341cc853a854717ec1d085f304321a0a144c3990bf6004c1d5417d8bf60e842f9866702f908660c081fb02a6103c25581d50dd2104c0da419d86e62aec2b6832314f2194c27040a38aba1162032c42b00ca18340518ddb20be00ac0228e6e81470194306860b0146067410c8289054609f4260811907a6108c1d2802b008a155a151c02306d10a262fd8023073e10dc6ee8db104fa142420788d703aa1ba443084d11542376210cc0650c161834051819d0c3e00ac1518e52833b008c6e5901320c2067481d81190822108c82e81ff05310676011901304fa13041ce80131306418c093905d0e2e01144798a471cbd028e10c80650c1a375c82d802b008a39aa032c42b00ca028c023802b00923582051c19d00cb011c011806501460a2425f82c104fa0c541b383d383fe123a1b3c02b0092357a18ac41702310b0601583d280cb028c14484bf00ae08641d284dd0c1a008c0d582c1008e36bc0f8827d130617ec1cd800300c90b0625f82c1062a106408c43159baa0ea42a58dcf12ee07fc38442c19b5e40742a588d085130864144802b05810a2630684c2814710ac0518289008e3712144c61f033b183425c40a3814607fc0cf80a303fe180423885e9017318340238dbc81471434260860b0432008c0ce84f909ba1124144839f00c217ec0e98983062a34b401580b91cb6028c1b3841d121d0a263068dbd0d820a2445d898289f3187c1ce860722160ff60d58690833b067413e850d0982183410c83fd09ba112427c85a5008e370a2d2c02300c209f4260896f1b9234bc01585fb03a6107472e80b90146243a27cd04512de40fa1fec61f0c1a13e413e84c10c1a25bc0238dd4833b008c1fe860d0c3e0672286c60d0c1608642d285b30c0207fc23885e9207911c60ff86010a1a11c22d9c60b0c1a16942d9904d0c3e41922d2c5cf207a0e7c2d245cf873a181c885861f20d116ce011860d0b6611246e0903d20a61074030802b0bf6074c38b8d271caa02e405186f9122516ce30f860d0aa5123e0f2830511e6097438a87db1322237208cc27d00ae131c1d78977100215043c287990231100e2a590c287fb011c6d643b38016049a15dd00500c2346a10cc023031201bc305860d057616cc13e83b307fa100c2478297043226bc4df830512f90ff61fe83b380de0e8c1d9822e8b6701bc1d1907309ca2c1a247c06f0c621b021fec5fb0356011c166c06f07462c1c0f842bb8bf618fa0d4c5ed052d04ee38b827d098e23ca032d10b035219dc39e88a7060a04ec15d82cd146500c61d1803100c9)) (q (ReplayFast.packedGroup 6 0xd941ac836302ae051c2d7856e866f01b410983a30be20e7c0048457066e0d8427f808880ef0d740ab807686bb0e8c2f883a106b90d861d180050be20e840aa813f02820ce403e858506bb15bc36685ad0db10cde1d185f1073e115c0368213000a0e8418b836c84270d2400c41fb8012084c10081fb03c90c660aa83c102650b8e17982f108a90a3e0598337051618bc1ae808885170be417b8454843b0d841b18098843317c40a741d18abe3fd20dfc637126606520bec4f3097103960928e31043a05f471a81d1051e38cc3048e3d043238fc07281be843b086471f81bf051638cc304821d1c790a2e10c8e3f085a06fa10cc1d11c5e06fc0928e3102fa38d410c839f051e13e4025866102cd08662478e3702fa38d42a581d11c5e04947188e331be208dc40f87af008e3554276804b04f2171455a860905c60f5c0dd8e3d05160ad20e8c4fb02fa38d40238d55037e09940a741bf824a38c40be8e35091e38dc71c81bf1c5e074415a81650a961bec71f41d1837e13ec71741bf843207440df848f1c6e0494718829700960c647198adf1be10c660df81d1052e012c0be8e35073e0f6210cc48f1c6e05f471a81251c6238e415a81650a9638fc12a828f1c66182471e843b037d07460df81250bee17ec1db41bf82fa2b1471a4125824a1a140e881bf009604940be8e35050e006c0b38e2e83a3187c0928685037f38cc18c8766824b0ad40be8125037d05f60e88e3102fa13ec22541d1891e38dc10c8013009637c40e88e390bfe2c6c218847a83a3074471784ab04c238f20e8c48f1c6e08646f8801300960e940e88e3f07420e5c15a8b4f0956068471e421983a2123c2558e3d09860ad42fc87570d9e08b46aa8e2f1c7212c4208821911e20a8c025421983a238fc38b85f90d9e38bc18281e503d20864025827b1291130e25585eb1c79074626181d10cee217c0be8e3083a319fc42f848f1c6e38c402b82c2824b0fbc1f58e331c0e074471786091c7a049418c41d18bf20e7486c81d089b319d442f447b89b20ad218cc3a5169e1bbc15a41bf9c6a0e742478e370d0a17e46f881d1098206fc71c831904e609f41408e2f009603240098186837f123c0df8ac48633123c71b896f063104962478e3709e2037c2fc839d024a21dc1fc804b097609ec4f08827103e1dac88586931c7e1b6c38b88d91c710c668858e3e83a338f423d84e103a20e0a147cac51c5e0a3c0b3842b00950a3e15a828f1c7e123c71b84bd073e1c8471c8417008e1f0c6aa84e3134e0c6226cc4d91c6513e65628df109db123c71b84bf0752060c71c428f891e38dc2a58165008e38e46aa828f0306012a147c48f1c6e011c6aa8685074a06241db8df10a9625dc208828e85c7123c71b854b12ee10440b28e390d1a0b8a270cb1b1c69112e261848f1c6e0ad42258e390cf612f402b83a50742436487983b70096355441a8717058638fa0bec93f02fa136630485f7039238f20bece2f056a05f426c804a82fb38bc15a848f1c6e17ec5c9817d1c72108c08c8df089b3123c1948e36898738f4255cb1b08f512a66a880471c1d0ad615a84ab070a12a40238d6089530ac471d804b00da3a0c15a85f9070a00442548e6500de0fa447f88eb1cee0ccc20884bb14de114435b43859cde0ac41c244b9855a1e22255c01300060acc71d43859c762c6c44642b58952399458d8e6f1cb20ac471d806f08e23a0c73b860b1d020ad42558d61070a37fc36e8e7c895712a47328b1b008e39ba254c2b10c25123e0378e330ece123c318804a891f12d471881890cf20e8c2838e35158a17cc2fb801c88f718247194471800601b4025446b9b36011471744599f9a00ac718444f897e148a06bc5f501ad112629a84d8887f0d44125884685fb18247ed41a785f20bf40d343db85de1a5a1a8c4a7132e211a10bc117203904b60f281e704060062056c12d07b602b40f387cd06bd04b634580ad03b6085a056c2210bea04b410180ad03c906d60068351036a017a192c4bf06490d7e42c835f025a076c21f404f86be013a21fc4d10dd2013a21bc541005d10c635084310ac107b67ef81ed1b3d10a6001871e884f09ec21e441580f6052a1cdc4dd019f145435584f7117d019e11c82b10012115401d804b00ce01b435588a71132226c03d80cf1d61087639e821c86df21dc1fc88d90a6e1ad21a5c00300da024402540ff809600ac7ce40e58f9e0e6a06bc0830b420a62027c5031101007e305801f0036013c58d9086809f0fa4213801f00360e7c0b385672071007e1f583e9084e007c67a80e5117a3a6c1a58ed1082a186200fc01f07d62c6c6a283eb011e011c07f8cce803f039445e801f07d2202458d8e830092421200fc3e9084e070400f836f0331007e03783eb07d2109c77e908f1a923d9c14081c1021a2b9c3d887b70ede1e0c00f883701ae12ec02788eb0022379a072cb1b0e720fa4213816701ca0fa404383d10ca229da213c0031012012a1a5c39f0695107679584c11d11104e235856321e9103e0018f8d00da4112200c6091f910fd62bc8d3087a73c8c58d83d31e490f660d0816687a73c8c024802b1c0d0eee1dd87571af50eee1cc80451c0d0ede00e8e308757011c6d341e1853e081418288db214e1c540f087da872f10d442b886286e73f641ce836981f640021b3c279097e) (q (ReplayFast.packedGroup 6 0xa642f188d90cce07a40dd86db0c8a1c54293409d9fd6131c14083af013a097418283ad074a3fa437a860907923fb42128fe700fa1c447f7409d898e1f543d7876b032606541498693037618cc36d84d11fd100ee04e803b0ae63f9a04ec6091fda19bc0a7403b878a027405b8fc1007610f205bcf7300cf10ac03340b584c23fb2059c04501c9029e42b8f72813b3f6c07280451b4210ac7b980518c123fb44658050813712fc75b407d81360a047b985fb00f9026e03c8fcf098e032c38b862b00de3f6c149886122b229741d78d1300121bd203ec06f1fb6182444f8fec80f301e425a8fec80f301bc17e40778c123fb203ac5152241019e6d0804501ca00dc7ed86091fda18c451b869f11963f9c0ff830506463f047f4819d1fde3fac75b8717098209f447940379b42011401580e48013002401b800680cb01c433b8fd8806f17bc14b8036807f1b4c36c85310af6144201bc02d056200dc072804b04320e741cf83a1007e01940248fce80cb01247ed80519f822b7c75b403f805a0e8c158803701ca0e843c9403d8092039201dc5131f8100de01d838f006e00b41d182b1073a17c41cf85ef00ea28dc34f828f00ca027410288f5073500ee1a4892100321dec0444037806e269c4908576806f00dc01e8037023600fc17882f505de002401d80b7008208641d18005073a17c42f78ad1033e0c8c1a281450ab611243568066807f046c1d18005073e002408381030afa147c2ec8906807b17c415f86e911d900de4d3802d0be200dc490857705e60c0417c88ed00a100de4d380370aee002405a818d007500de01b837f007e0e3c016821907460ac4002839d073e002453c8ad1033e0c8c09f8345028e055c01d803d0aca11243a582ff058a09fc48280ce807f17c41b581770646221201bc02d007e0a2c0328037013a01440ed845480a30e8c158839d073e17bc08f80ef073500de01f811b006d00fe0fd84ff037900de10c8455007e06340de82bf00a100b6016803700eb088c059884680a3115404985f10e7a1874369403f81660ac400284550126014450a8107007e087416a405182ea041404d4037806e01441cf850a80a30e7c1d0822e807f001408d82f1020d00de0168037007e00140b68317027d00fe238802d006e055c167800506ba124a01bc02d006e00fc03a80510f9a022203ac03f04320e742f783a1001201e4044833f06820d0c03e8075047202dc03b80ea80f300dc016821902361ba417b83e30cce078c0f4847107460e741cf83a1002e01e43068217202a3b1480990050dba405a03cc273009601e40d687f280a30afc08d805080f30bdc28c88a1044e225203bc58b01061112028c6e9065d00fe03b824d016a00dc00481d900a200fa03bc0b5071200dc238839d0bde0e8400480770492094403c80750b2616843238903088901de0048037016a00fc0fb8051873a0e84129807900ea12542c9866d088900de238839d0bde0e840048037071202d41208243048e00fc03c80750b2612443d385d1088900de01b8349011100de01685f100121ba415f86d50a0211c4369864f023616ac16f86b304320e7c2f7801700a20d7403b85870b0600da028c02d02360024256802d02360b7c10c80050be20e7c2f78009002e02dc0458157028a077c03e858b0b2200de2e18239060600dc3068033114a22bc17088ac805b17c4004802d00a2027423886e9014e038c17782f305e2038401d80b701a61b4407e81010c9e0f8a07ec6cd0bb20e8c1ce86cd05ae15c40ab82311112226c45388bf01fa2262080c005154a078c1a2814081a700b4004821900a2027407182f305e2010401d80b70dd20bbc23883870a5e183406940e3873e1ba41d185f10daa16ac4eb8371023e241a053c60d014d03862f88100814f002401680510dd202742388387043217c405382ef05e60bc401d8041016e0fec06985950012086404e80a705e60bc401d80b700820bbc374838707460e741cf80d304ea00cc454889d01c6225a069c39f074613a44eb855907460e741cf8a0104ea1ca401988b1115622cc34386f320e9029e37483a30be20e7c22b838f06fe0e8c2f8839f0daa16ac4eb85110a6614b4131827f05ee00cc451889d01c2225a04ec3a30be20e7c03282e30daa16ac28882c50261019617f830108a90146305839f09aa0e8c158821905b20e7c28a802d0c1a406c7d082a9116a029c1458277114500b610c83a305620e7c02882d9005a0194305809d0a2e08641d1839f0742183480d907720c20aa42a581cd116d019610c83a300a20ac416c839f0a2a019445a860b014f0e7c1d1809d0a2e0e7c1d084f11cce0124830409d873e1352032c3a1013a0aac032409d873e0e32032c59b0552012470b402d88e202cc1158471016600b40fd809c805b11c40598009005a178424685bc805b11c4036802d040e0194002839d07420e2405380d308890196238806d005a0224124854e805b02cc04083a3073a0e84004804d093604cc2c981550a9e1ae4044823f04a20194231808b088a0ed431587790912224c01688c080a308641d182b10be20e7c1098337009602cc04c816f05a6014439e82b104320b4c059800500120c6219bc21304320ac4002800900da0cdc059809902de0b4c18cc07706321c0a19bc06d042608641d182b1000a0e8419b82d30f8e) (ReplayFast.packedGroup 6 0x133478840e980020e0c07982b107a601b406580e11e9a3a3c7a78f5101d2152c1bd8f5300360632070c05b000a03840a8910b08e205dc15883e082ef03840a8847102df0ac41e9415181c203cc06482a70562012c0bb801b02a205bc0c180490f5106363058f548307383c70481671c1905be0b7817781c203cc01a8175895201140248d8282df0ac400d860d07c10386000812702de03840158f1081c305bc15883d302ea00041c180e101e600140008f4d1e9e3a3c074854b02ee12040e0860b031e3d543308f5282ef0c7c344417580b6182c2f3416f89060ac40b7860d1af505be15880f30c1a011c792415187c20f4a079c2b101e6054430583d282a30ac430480f3963623dc079815105620eea079c151000600040b7804b01e61834788416f82a210a4064805b0c1a2c6c7998e8f1eae072444f822d1ea63d3c1cb8f5082db015c2758059118e0586158860d01963c9a0a8c0c900b600140a882b102c2015c0aa83d300b23d3c3058b071ea905860a88b1b1e81055679b806f1e650546304860d02a20ac402d8f27113e3cb20a8c057056212720a3c399009504fe0228da2826b1b8401a40a9811e3f42050c3a101520282099cf6f1f7a00f434f8a37060a07a40a582791d6504c6048803c823f2c6c018411b8152232c7eb40a98c1202a2084c62d0eb623642f182ff0f79041e1cc81ee81d70f940828fcd1f7e060c7b880bd006203ac7f2854b06ce3ad2082c5ff088208247b881071fba1cec0828030820f121c33e8034820b041407583110a963f92082c4410bfe0ec41ce8161040a1932081c0791b3d03be07a806f1ee100962fa834b004a0ac407783a11356442c38381018c120d52012c34b004903f67e180571f7903be568803101222b12012c0ef073e1c8456886fb01fa03bc08b82b1004a2b1401840fd963603be15880eb95a202440f740e181d603843ca86fb05621fac07787251f7d03be07780eb0562169c3f5803b0b9a00c4070879504f6059c7f18fdd042a0dbc75a846909821d540248f2302120392077c0eb01c21e5428282b11ee21fac39240eb8f2a1fac036850501c2182c3928fa081c70b047cd40e18c1a0ac407087eb0075038615887950b4e02d437d82b10f2a1004070827b05621a143ca85cd01c6182407586a31d7d03ae1b78d1681c700c4304863902f20e2a070c6fb0a0a0ac42d38795078a3db402580f50fd608541b7803b00f63a742348cfd0d46042478540d981c203647df40e181561bec7f240d981a60cb47b88765015607a40cf8fe481a7011c6cf40cf85623ac205bceb504f23efa05ac6091fe902ce52f80e4814f0f142af82611fe900660f181e5061e006204ec69f0079026e8858fe280fb05242df8a9d01b100ee01d8031007a00ec01883ab01363de403e8fc70d3e28dc18281e90829026e0fe8a3680fb00ec01883ab00fa3f841cf915f0df640040378ff3063a00ec0188011053e3f547fc86dd1d7901e6023803080ef0124018403b80760e6403c807701c901e658d8fe11fe610ac03c807d8c12232c7ff40799f8e3de41cc80791faa2b7c75e407981661d4c6d34077808a369a031c399016501460228050807701bc7f085070075014623780e4807718247ff4037874a182401b8b1b0c121a147ee8fe5045a217c0f68fdf0d021c5c7df827b12921044588403785823dc2018c0311fce00dc03c8fce806f02dc018803b1fcd00c601b803110be3f3a01bc0511f8200c47e780370d3a018c0bc8da080c701340288fc1006e3c940188fcf07de198c51b8223087d014605b80511fb600c47e78609016901460188fcf1d6e17e41f4887109c6014426c8feb0982066445c81bb103e2c0c31240519d6e0e7414085671fd500c60338f730136014403e8feb1d6e0a0403b80310c76344a018c07d1fd6019c7b9803100a23adc140839f074a0fcc09a84e30332018c0a886bf03761e8437a405180ce3dcc0288fda80fb13ec018c0671ee600c475b84bf00ce02747b94077897e019c7b9809d00ee1a3c7f540779e4a019c7b984730f7245240f4821f01863f040378fe71d6e130403b817900fa3f3a03bcda1008a09140724037814e01dc01b8fda814f3f3c03b80cf1fb501de2788eb7014e3fb415687ff00ee3faa053c66f0cee3fac7f7827d15de1a8c40f88291a261dac21a8fe90766029a03bc66f00ed00de3cd8036819f00dc0378fe703523dcc2f68eb7019e3fac14080d31f8219fc7f780e110c22a841328fe881c301bc20f8fe681a712fc6188c2d03c20ddc42b8fe915860c92067c06f1fce3adc25f803703523dcc33a809d9f8201f64de8376807701bc018cfdb00763fac75b84c7050202747e080cf075a0f5c01891490f6a1ee43ba8ad70d263f9c36d88d91fd20b741658fee80633fac75b84c7013a3f0406783af08220a040f480310f6a1dd4149863305323fa2018c1e91fd63adc263809d1f82033c1d683d70e9a344c1d78411032e0a041d281930376034c34988610792430445c821b1fce3fa437a807d03d600c47f740d3846a0bac0e287c510de182436f40cf898e0a0440087fd0f721dd40c981950d2606ec0f486db09a23fa416e8a551fdd02767f584c70502027440087fd0f0a1ee43cc87750c12036c06e8193032a097412d8693066208d41a685b6813b3fac26383ad07ae0ebc208809d0bea)))) (q (q (ReplayFast.packedGroup 6 0x16402b849900d6099440b829f0cde151c18280712171010602080930c1a006402c80570932127c58d8ed5009200ac6fa40938c1a000c00c806b0552010404980af00b21b2c3ea876b04f21f6c03680570932182c40281e90166103c82180cb2076012451b85988197016400c80570932016c0e484e7086a130434a903f0e2a020a059c0411636430402c80570192045c6978d2515220124271869b19b102be00c82790c3201aa049c05900ae13347c64041800600041c1860d008202cc68183f9028e024a020c01900b201ac057860d00020e0c154849900b601b4365827904ce20143ed87d50c3206ec0f487830ed6182c0208d391a76032c698805d03920fda065c049146e336a059c00300020e0c00c805900d602bc30682a900b6001408684651f3e223c7d180b3034209aa059c01900d60aa400180590f3a444c4108a91028e3e62057c0010706000c3068ea3015e12ec43b80c900d600041c18019000633bc30c8273006605ec1a740af80b200041c1860d015e02cc3ed90c10942451c2a08ee10eae210c2a640b3819201ac306860b1dd20064154800300b6001412d81a10065015602a8a92812701ac24284bb0c1a00041c180190552000c0498ee11f321b2c13c87db0faa13bc3c187af1a62186c020409380b201ac24284bb0c1a00041c180190552024c1a58eeb228e20a43cc825f00920c1434f8df6815f000c751806d1dd502a600c80c9000a09e4019888f1f45024e242805b00020efc1c180930c1a0d2c02d8001077e104424284bb0706000c054801900d60aa402c86cb0fb6430402391471ba902a602c804b1f46088c34f8a370d6e0c3c22882cc81270d2c25d80030c1a02a400c806b0552016436582790fb6012427787832182036c8a3810b1a76024c73440a9882212ec02c806b01be012c7d1847f0d6e1144461401980b2015c24c80c9015e183400c90050b7600ac02485b0803302bc30680a900b201ac064805b000a00041c18f81071a3b140d090190032073c68e40198152032400083831f02001402d81a100b2126402f83f908220ccc2cf86e70cba199c3f490170376076c26481e9003102be05482b100b2126403580c900b6001400080fd1eda0e0c7df84f10c123f240d0803b0cae066457782810376207c010877f00823432054c2b100b2126403580c900b60014000800301fa0e0c7df86091f92068401d811d1a1a00845778656811f000c0d581dd06360e1c36180f080b3032c02c406780b600140d08fe280b30ac4064805900ce3f0c0018f8480cf0ac403380a900b3019c15880c900b23ae47e180e71fb901660c480b300ce032402c90151d92034404782590bfa08e426e902b06ea0a040d880b3019201ac057820b022e04f202cc06b055201b4059806700b600140a8808f04f20e9402c825b0fe6289c2ce87db0faa07a40dd91590ed6086c83282dd0342419a0a8c0670949039e02c808e816702cc03382b101ce02a60a880a900b204967cd80031fb902a6158812501523f720a8c2b11d72000c48540e780ce00040a880e71dae0e0c7714151856202cc03380590e863f72059c2b1019210847e140678c1a019c15880b280cf019c07a82b11d723fdc3048ff5011e03241588fc304f2016c002843d034217cc0728a950076011443182dd1b4609947f840678562000c03380b4825319bc03580df0192000430b40678562000c75c80671fa2001400081271fe2260c094815122b20ac40018001024e3fc402d8005052e06846d18699156d054606482b11f86016c002886103422be401d413d8192348402c8d2680cf019c09bc0010349019e02d8005000204dc00082b30192016c15182970422019a09bd10b056602d2094c00105663fda092c0e7024a039c001860d01c50496001806f00b60014583845c81cf032c047c0c9011e4024068c0c905623f0c06480010c1a0e0c80a408f8562039c0478fd081671f3c05a408f8562023c02d80050166157c01d81a11fe902ce15880b3006203441cc8da3008a0492059c2b1013b0274182826d009202ca079c08f00d6037c02d80010cde1b8c2d583130da9039e30680e6808300041fc88770a3a0102074c41302e1039e064818901d2039c03582a904f2182c30c82670376023c69990690aa6017c43b801b09b6095a073c0e7207903a603582a904f20ffc30c87f304ce07a40dd81e503c604f487a85df00b6023c3288d3307f2188a070d01f04f23bb2061c0030999026635781290a7a1212035c0c3000201ac04c800302da0acc7904099813201ac07980e101d23d0c02c8f4c81d3038404c80e900b219ca074c06b095e038404c80f30192016c7a08791022e059c1588cf71d1a0f4c0e0806d1e96152c0c7863d0aa90386158806b093a015c0b0409980d60324798805702aa0ac40bb406b81d20584074806b01e60ac43068f2480d703a4070806b05621542035c0e90192016c0028001056201ac0018f1f0e3a069401d841d04fa25bc30483b902a101ae06580e901c2032402d800102de28dc34f8223012207a419c8305026e1b2404c83bd08ee092c106806b078612ec1418183065617544458402830703240c1886d032a1edc0a590c1228e3cfa0c1c2b1030505be0b780e88307183474441778c1a3c7a0b7c2b10c1a00f20a8c00300020acc79740e981d2000c0b740e981d2) (q (ReplayFast.packedGroup 6 0x16c1d08045198e36a41ee80fb12ce00ea02ecd9f08463f7a007c0010082003c02e800a801f0e64007405b80020e841d38040801f0104007805b00f2019401d4079874225ea032c0e5008a04646b2405b852a0102007c04108560402005c00100323f34088804104aa003c0058d0f1d66016c01d827d0d463c8404c8315000217ec0b58351072a0fb40b981df03aa0f6c0d1405b874203ec0604041893209540a380410002051c02d8073000a0e647598315017a3f4c05083970075016e1cc80e5008a016c158875700ca006c0db406580021d5c0c482b1007601cc002822d1b4a0e5c6b2405b80020e6458d81890562367c0398079086600440028eb51fbe12c41cb8603007501663ab8da280af0ac40e840419636010402b8eb480830ca401d83a50c2a010202bc4bf14422c6c42b8fbe808318247fa8fc91fae2b7c75f400580b63f6402c8031008236ac002805680bb0e8402e405980b202c468c80b3018e019407240c7816211ba032c0651d8102ce14a8f7c816300041f840af80de18a2054c0910339026e001886a810717d404140998bf6074a049c06f0b4501f62cb86c0805b000c01640798b1e1cea004c001001101d6000826880d7020402540678562058a02bc3ff1fca182402b900280cb01dc0328fcb16363f9430488cb200501960328ff716363f9402d8adf1fb1019658d8fe500ca15a406382e480cb2c6c00080451b563cbc7f2824f1fb2189c7fb850705c9018e00090fe80bf00043d2405b80b600c4010834680bb004c003405b804201660318daa80af3f9401880471b56015c2158f7c80af000401888cb1f9601240728009044628dc7608d19154a07a413c83dd0e623ff2020c04700c600c2010c00102f10016002800100de3fdc0bc8fd9109a3b0200cc02b000b00f408f4001800a0004032838300820ac400c8059093201ac06f805d0076008427b805700b609f43ff86a30b81016e01080570562010453840218f9e008202bc06b00820ac4002800100ca0e0c6888eb5021a008437880590032126406f80c900b60b6427b8fe30a2a0ab40be895b0152069c090400580420014447805900d6006403288770976017c4f088290f3213c402b83f900421bc402082b10932032402d8001066601ec11c851b0a6e14e42968755158e0974534828505420a9436f812b10ce266c3f283270611017e02b806510ee12ec010800107060104158801900b201ac02d80051ee2017401d827b0eaa026a02ec4530041015e010806500b212643f5811c80430004032838300820ac402c849900ae01d4010805d1ee20474688405d8562010403a803b00ce015c032801900b2126403580c900b6000427880790062017403e805f07f221dc08e842f06663ddc03d82390e1a14b438b8a6a80fb016424c806500820ac403c803100ba008403a803b00ce00640358ceb1a2a2bbc058843480f301ac02c84f100420ac402080750076019c00c80491522039440f876b00f201f467584351a2901f603a805700ca01041588059093201ac06f83f910ee047423f844680f301d402b806500820ac402c849900f2047418f844680f3008402b8041056200040938cfc8043019c02c806b00420ac4020800100ca0e0c75a82b1008201d401d8067000201941c1801900b21264035810d098214943c1877f10c2207c21a91471fbe01740184075800201941c180410562006402c849900d6037c0648079002e024c4e18099015e3ad4086807d05b213dc03a8fe280fb01ac08680c900b2126406f80650002270c1c182b100b604a407984e30626275c22f81850b720a74169879d06b21e1c0a1876d0efe01f42d440af80b201ac03c802100cd024e0338057000201941c18041056201640358f7100430084057407980ae00040328041056201ac06f8137009633f402f83f909a6362c074807880cf015c03280410562016424c806b01be3df40338d19044a04bc146811c80cf0164035806705620004032838300823f94278805b0042278445c84bb00760f0c04980e90061024e02d82b10082015c7be8047052e36aa033c2b100823b0202bc0410562016402b806b00ce024c05980cb20060dcc5778ec08197182403340b385620104049806700ca006402c806b000a008468c8877097602cc1b49003022a3b02059c82912620062049c06700820ac4049803b003209ec26280af80d60164278806500820ac402d8001015d024e035805900ce13c403280410562016c0008093015f278454884a3097600c42a083c30d8e190487a409380820194158805b0002024c018839901d212c2049c8290f320164035800500b601040d082b1003201242a580e50d3e0c1407c85cb1d7d019e000806507060104158805909323f94033805d020a040a033c2b1000201941c180410192016400c806b00b63f7c75a80b706ee0e5c860803b00ce0ab439587550fe600c425d90c903d901c63ab8da880cb010402c8057056201947e68b1b1f9e012422c406580b2019402b82b1008210ac049406580d60164278805705620104759801900b600142f980711fb2019489887ff007501c6158804100b2015c7b78eb30032032437880711fa604cc1cb8031014200ea038c2b100820164035805709e201c4049cd9d01260e6418a409380820ac402c805702b101c6333800500b617cc02082b10032) (ReplayFast.packedGroup 6 0x24434f8223146e0c3c304835f1b5209341064005801600c401e8029004a008c009868500320f14007800b006200d47b680910d3e088c0028007060a152c78584f10b9613d485c8f7b143a1ccc14e803e806b009401180130032002c018803501221a7c1118a37000a0c140f4803b0082053474440418a9613c454884f51042208c4148733213a20443cc865b01f2114423184770796101467583d707ba10441688eb28077152c78f84f1152213d440f8733019e428c42c8fc50c1220ac7e4801b1f7900d601480130032003c0058091000f05ac34f8223146e01e418b809f154a211c2538921068a15d423b808900e608ec003899d0ade17c42c185c28053004c3028019078a002c01880470092039414b8a3703fe02a40f8402589f6004a011c01309f6003c7e1800b0062011c0248da301ca3ae401180f504f210f2011c5dd0027004c00780251fa2006401a8022804b004c007802501ea00ec00580311d721a6414080291b4600d47e186fb000a05a47f88205053e0c2c06b40358026003c01280f5008200ea014c013001e009407a803b0502002c0188419107a0ebc0f48927100207940148fc2804b004c007800b006210ac1084023814e3f0a009c00b0062011c027803b0032002c01880350046362c0288d9d073a009430380131b4a18246d480572216001202bc4c10a961c5c4b7846d04e602846cd40518982002c0188ac5135a212451b809103d207fc00283351b49008e01a804f001600c4010802303fa28dc01e4023801600c40258f6f146e024401180ab000900d6027803b00a23acc0108d64804b141401280351b150146005803100a210440118299082e3aea028c00b006225dc2a581310009013e027805101220392028c00b00ed013e0058031007600142a5804901ca28dc21381e9005e00643048189019e3afc33d84de80330064005803101a6003c7ee800b006200847e68eb501b2105c0758fde801f002c018800f007900de33e86bb009e2162007c00f093200dc077806f055e3efc05b843c806f28dc007806f001600c40fe80d28047002c01884170046362c0ff815a804707f41028f76801f002c018800f008e008a007c5730076003c157800b006200dc0258f6d078e1aec7bb8091000a01ec2338e9c806f15cc01d800f055e18240058031006e1aec0208fc5007a002c0188417146e07a441e8eb08083002c04e8030806f002c018809d1f91003e157800f0c12002c0188fbd1fae15cc318803b013a3dba011c06f0bf60a5c31881f0801f1d0425a8487007618241d18fc9001e004c003400f801600c404e83c680170ac402080a300161824007802300e206d4028400f856201040058609001e141c7eb400f808215a40058609056201042048005001e033420680b3015a104401d8ffb1f923afc38b84c704fa05fa005c2b100821024002806f001e3f7c75a800b1f9a00dc02b8541019a02cc7df813b007500de020830503ca15a458885bf00b5002e020840900de002c1588487004600ec7f18757051200da02bc2b10082015c2b9803a80af0ac4020806f1d6a003c7ef8409000a1bf4263887f10ea45643b583af05ba01742158f708083002c15880571f86197c00582b100b23f440208da300ae3f0c37580f51d72003c7f886fb000a00ec355809505ba1c5c0f4886110ba456443e80a5075d016600582b1008200846d1405780160ac402080590016015c06085fb01e9030602b800b05623ae412a800f1fe2062413c871f000a17dc06040c589ba08e437c8a6c80af002c1588eb9001e3fc412a80411b460e8414b80f504f22c6c02b88fd0cee068400280c18df200ec35584dd047229b2000c00107e902d600083ec8167000418340ad800212da050c001030d0266000856a811b000414d40858002113203cc0010729001e000800680e700040a0405b80020512020c04d00160ac41cc833a801f002c158800f00b6002c158800f008202d202dcb1b1fb9010600582b1001e01041cc80e5079e04fa020c3a10cc1003e23e85f500020a4403788fd0cf202b433380a307aa042404284cb0966101c2a1400b8562002c18e805a80170004007814700820e94005849907422c6c1cc8fbf0c123f2407d803b097a11ac1e780731f8a1be475884dd04722b24002405b80b607940f4800f028e010400583a116363efc3048fc901f600ec15e87b922923ac202dc00100b601041388675007612f433d82c3000a07940f3824103d2003c0a38079011a065413980c500ea0adc58d8089025a08047ef843903e1023600082710cea00ec02087b9057901e600082710cea00ec0f281e9001e051c325843716363ad202dc00104e219d401d867b03ca07a4007814700b6192c2a0802f14e1016e000804104e219d401d84bd0cf60b0c00281e503ce090400781470c12088402d8089056e3afc119808d146219442a4405b8402080c6d484391ff50106020811b1636016a032c6030cc9016e010810700420e841cc80e50c1217e486c83528083002c24c8fbd00820e6407280450bf2366c8648b0b0386136c0fc40418c06002c1d08b1b0342175a007c15f0856002c1cc846a80172c6c02085fb052e002c00781068017104420680410bf6002c0ff864d131e078c0f2866d067a072c09c400b808217ec14b841102a6002c00c840d0a820174304839901ca))) (q (ReplayFast.packedGroup 6 0x20a43d7879900822ad2014c037004e001c02380290a9608dc23a904100423742014c037004e001400c806d20ea01242138e68800f001400c806d006e009c00383df0cde00a442f840e80530064002806d004e00dc58c8eea800f17dc00280270032001c1a78279087a142a003c005004e00dc00c8007034200a47698003006e011c6b58921005a33bc01887b910f201240f48a371bed00c6371803710522004425914704de12ec772817b06361342014c027006e0064003854b10ae20a411b803103d200a2003c005004e00dc00c8603073a182c0d0834f04f2017c00381c10c3206e40248f55060a0b1c2304019806e009c0028003030200e400c8f8d073a06840008027000a000c01b8181007200647c6839d22163e8c092803b1f32152c751804b04aa3e7c01984c1148e430a01dc0050006051a01cc001000a000c01b80271d46012c092803914563e6201cc001006e009c092800500063a8c02580471b220d2c51b8fa3040a1b747ce4027800a000c2668005000600ec01c80bb0722001401d8039000602ec0138167073e00ac07d803c804f001401d8027000600e405d825500c2265401f827b008500fe024803e8087001401d8039009200e40b38255079a1e0431e40278072059c0368003017623841eb8027151e010c1d687fd009220948a38e02808700e40b3800301762a3c352803d80922502013c03902ce23841eb8003004e02ea01cc04f04aa00e458d81170c16010c7798d4304f200f2021c043009e095401c8b1b022e23841eb805119e2070435286551de101460278039004f09e425f841f004e1f6c0204043809e01b412a80391636045c1cf804300a2014c13c805719f605d40e083e703721ed407d83050eea3d7414f84971435015e13c860b055218642bf80fb1a81014e021825519e23a4430c827b01f611e2028c25500722c6c08b804f00860e94426869b101233c474884e307ae18643088273015e11e2027c25500722c6c08b860b000634140258ea51f561a6c547819b09c63c4c3c682a90f3901060d686ca807b1f9c1f34039963600041d2860b000609547d2907d022e3bb40708d3d038218645138f59053a1a94470808509ba08e4227803913f500ee00080050c16000c12a8037007602ec0718093163641f408b80e1117a34f430c8f588077001401d803d163601f400182551daa045c6928f8f04f2070430c8a271e860a7435280852092042c089403d87d22024002803d008a2c6c238801f0006012c1f5860b04aa0104021801b009e014430c827b08f101466788ccb1a82133c1cb8d3e809f05d47488f5d099e0e5c7ad40438c163bcc7af87bf1a85010645e879b1bb900f61f480050c1600f445e8b1b02460f4201ec0050006012c01e827907d62c6c001804b1c1e186466e403d963637e201dc00504aa0184061816700760de445e801b007a01241e6803f9bda1864668403d818601b400f854b02ce006c1bc83e904aa018413c8049056a13044b7818f037607042f18ce080770014061803b04aa01840b3806d1a5e3b7c13c861900923d2c5478e5c8077095403080c302ce0e7c2a5803b007a00fc13d827903e6068476d403f84aa018430c80490056336201eccf71d1a07040c7875c80771a9454780491bea0ad404d818e806f1834002403581860012018c66f146e394407b858c8053152c018827302f603c425d871501aa0c1434f8028806301240a58a471ca100a60248e50804b152c012901911a225dc0b28daf08221b5c80b402586ae1b8c80b88d909a20f5c0dd8047230236bc20886d68047062c238401d88221b5c26b40198bf617e47c640139c921b5c6ab400b8e2e18da000c0050c1a0004005801d0032004a00ec06f055e390a00cc00b000a183430585ed0d0218fa009c01300160014306806f10be053c80240138026006435d800500161834037814f202d0066111869f000a01bc01b84d68027004c1d185f3146e07a4002806d00161834037814f203a2cbc04a8ec48027002c002860d000601bc1578f8080170014306860b000601bc1d182550016012c7d0869f0cf21aec2f9830510be03fc2b984e51f1a00cc751825d098e1f6c47991590e2e25fc7d184091f31002e002806d00021834001806f0016004c2fc85f50bee10f473482b51ca2398c00e852b1ab1004e00080050c1a182c037889f0026109c733400b84f609e40058013800a1834305806f113e15cc839400b800a1834037895e80030124000800b000a1834305806f002602fc80d40138a0e0002005c001000a0204306860b00de002c42f87530cf20c82005c0010ae60014001806b0c1a182c037800b0cf241cc360827b162201142088dd3016234e41a781c10d61002e3548001801600140408471000601ac306806f074608bc7a690630cf2014c29085f3202612ec5b08915008a1c5c13d8dcb0d2a000422188628017002c002808108e2000c035860d00de0e8c11790630cf217cc2fc88cb16c2245481d901308361f543b582dd1dc1002e00582af0025002e06f8005000601ac040860d0c1601bc154815d113e15cc83980a304f615a458880450c32289c04c85c71ba634e40dd815700d2002c0454013800a1834305815d0c7d003e002860d045e232c809400b87f6010a003c0fb1a710016158800b006200640098029000a011c02480e50012) (q (ReplayFast.packedGroup 6 0xaec0e0818f1d85003600780050356001c0008003001a2c6c018400d801a00ac002800b004201b40d5801f0036001c2a580051636000c08b80491be60ad411e8cd6801b001458d8003022e008400586b3117a217c00c82e91a3e3b1c0e78f348017000c00580250032004c1cc9025006e00340318011008e36e2009c003003200947268049003a4092005c0050c16002400180050356001c80740038012001400780030056182c465839300f9000e00783eb001e004c002860b000600ac02582871636008c465821f03d200546798f051e1221e439280870f663c0432e877100150056002860b0006012c00a82b50092420a00ac2810982452401787b70a821e0c5b786c4802700040078005073e008c001835b00560a1c86c821f009607a43058efb211a424439280870502422c32e8717037d002600a8013003a005c01b800d005a009c1648009000a182c015848a805b009c1648009000a182c0eb40279196002400281ab004e0df41c3894f05b608ca013c00114ee0c7405a807f0366025c4d14017800a005c01b860b001a009c1ad88e500923392013c037001a0d6c58d8037001a0e7c002860b21b2350a00bc03700560032009c015000a06ac0038001000a000c01b800d00562c6c2c0804b1a3e004c6904015800a000c01b800d099a00140d580070c16009c0168037002e004c00281c1004e00b401b800d073e2c6c7639025097e03ec3359022802700140d580070c1600341d28003002600540314013801a00cc026800500da0e7c0158349006a18ac10280132072198406b4013805602ac0248411002500d648686dd00923922019c02b0171009e00e8005004600b401b800d073e232c013860b006a07040158e011ce23a142b3854b031e0ad2013c005000601ac0e088cb003a095401680170356182c18e821f14ee13ec0f4820f048206443d887b5212a1dd40d7829d00ea09cc19f8747011a022417d8049004e420c55084d1210100b601b800d163600040028037001a06ac01680070063407c01580491c8d00b6465800109f6001401081c1005a1edc3058efb15ce4232016c001000a1e5c0009159000a13ec01b800d073e182c77d908d137e131c0fa908b075e17b413284190d7900a601b85c90019008601b80350019007658d800f806e003600e800f0036003400280190719003e00c8005003a003400180332032003c80983991c8601143ab8dae801f003c0188005001a3b14260806d203a152c4b78819005e405c38a81e90105003e0068031000a0074001804b028e3e647c08ea30d3e0d2c1828fa30a96003c00d8033038e3e7a007c0050006051c7cc8031001a3e041a58fa30a96012c34f83051f420aac2e590b91e22138c033400d800a000c006870100950036002801d001a09841a7400d80520084006803104aa0074007854b04c200a4002860b0062007426b84d906f600b2014c0050046007413083de804300741ce82e7003a04d42ff800d04aa0e7400790d907fa0012006c00500460074032822d003a00a40108065081600141cc80030356232c1ad821f14ee13f425882410ca20e1c00681dd070100b6130907280530074219839907fe00c418e84fb043e07a42df805b0a8200bc22d8384804b182c002401d80020074012801911964052012c001003a1d0c002401d807200b400280190c1600ec007802500520d3c83b80ab0dba0072012c02d003200ec0078019000a000c4658f811d8a01b425f901d0752009411480aa8077001400c802d074210a401d803d07be232c80e403d807202f40028003028e182c00c802d007a0e341a7906f09f6087c83981e9012900f60008039017a001421483a10032000c465901701f6406401980c4807712fc51e80fb069d00e601c8005003236bc0d588cb03e100e600c8039008e003a01cc00500320e643a7860b0356232c29f40318002006480a8001000a232c3a1402d8032401400288cb0d8100a600186fb00da3e22013d0250046421a00cc2b1000f00040028019006e009c014834f000e3b841d080fb1dce3b8c1cc854d0eae0ca47694029807200c486087830052006413c8007000a01b401b8027005a0f7c83183a101f60c3483a840f0982183c3ab822d01ba15046ea9071029203b402d402d803209e421e802c8073215c00c403186ee0062016c0290032001c01b8027000a182c42b83771052218c3c1802d0a7e00e401d85ed0bde2454186885f006100ee01d80451cbe072415a403b9b9607246e840398052006413c80050c161304307852501ba1a4c34a854511c61bdc434826d21ce0152016c01904f200a41bb878310ae218c4008829000e009c002860b009a00ec01684c10a4a259406e402d924200dc01c810f045e417c82e86e303422a9410284d111b200b411082990eb609fa01dc921003200a442b88011052001c002806d004e00dc3158397007208bc48a905f0342006c016903b011e0bb452c403987420ae43ab8031806e1b0407d90408053000400c8279000e001403680270c16000c12a803720d241ac82d83a101f6419c11c80291cc201146e683cf0ea6419437c84dd150e40f2014c001004e00dc002860b20d2001c82d83a101f6419c2138018800f000400c8037004e001c7718279009210f47304007800e00dc01380291dce00642138588805300640028029103e) (ReplayFast.packedGroup 1 0x1000a06ac00680030012002c0039008801700140d580070016003c3378028801f000c004800d00424034002806d20220074803854b006e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39157 : (runProg 6 (evenMask 217) (s39157,get4 s39157 0) p39157).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [15, 63] 0 1 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 36] [15] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [63] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 53] [63] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 36] [63] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  intro h5 h9 h50 h51 h57 h67 h74 h77 h85 h116 h119
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u3 := (R u5 (R u1 Z8 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u69 := (R u5 Z194 5)
  have u13 := (R u77 Z618 77)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u117 := (R u119 (R u113 (R u85 Z2720 85) 113) 119)
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s39157 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z3641,Z7631,(R u65 Z21 65)⟩,⟨(R u85 Z1129 85),Z5350,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u5 Z1875 5),Z6350,(R u5 Z1875 5),(R u5 Z1875 5)⟩,⟨(R u113 Z2555 113),(R Z7051 u74 74),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z300,Z3872,Z7810,Z300⟩,⟨Z1327,Z5677,Z1327,Z1327⟩,⟨(R u48 Z2044 48),Z6574,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 Z2939 113),Z7170,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z557,Z4849,Z557,Z557⟩,⟨(R u96 Z1458 96),Z5926,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2225,Z6796,Z2225,Z2225⟩,⟨Z3137,(R Z7285 u74 74),Z3137,Z3137⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5063,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1645 96),Z6132,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2364 48),Z6923,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3417,Z7513,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3699,Z7707,(R (R Z163 u2 2) u3 3)⟩,⟨(R u119 (R u85 Z1189 85) 119),Z5475,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨Z1941,Z6406,Z1941,Z1941⟩,⟨(R u116 (R Z2676 u115 115) 116),Z7086,(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩⟩,⟨⟨Z353,Z4304,Z353,Z353⟩,⟨Z1363,Z5723,Z1363,Z1363⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6624,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2988,(R Z7205 u74 74),Z2988,Z2988⟩⟩,⟨⟨(R Z612 u74 74),Z4911,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u77 Z1511 77),Z5994,(R u77 Z1511 77),(R u77 Z1511 77)⟩,⟨(R u48 Z2249 48),Z6832,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3184,Z7322,Z3184,Z3184⟩⟩,⟨⟨Z927,Z5128,Z927,Z927⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6168,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2407 48),Z6963,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3458,Z7537,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3760,Z7738,(R Z191 u67 67)⟩,⟨(R u96 Z1229 96),Z5524,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1969,Z6448,Z1969,Z1969⟩,⟨Z2779,Z7118,Z2779,Z2779⟩⟩,⟨⟨Z405,Z4660,Z405,Z405⟩,⟨Z1397,Z5806,Z1397,Z1397⟩,⟨Z2146,Z6704,Z2146,Z2146⟩,⟨(R u51 Z3016 51),(R Z7226 u74 74),(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨(R u77 (R Z666 u69 69) 77),Z4956,(R u77 (R Z666 u69 69) 77),(R u77 (R Z666 u69 69) 77)⟩,⟨(R u96 Z1557 96),Z6040,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2295,Z6860,Z2295,Z2295⟩,⟨(R u119 Z3254 119),Z7353,(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨Z992,Z5191,Z992,Z992⟩,⟨Z1762,(R Z6204 u74 74),Z1762,Z1762⟩,⟨(R u48 Z2456 48),Z6994,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3506,Z7580,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z267,Z3848,Z7774,Z267⟩,⟨Z1281,Z5632,Z1281,Z1281⟩,⟨(R u119 Z2009 119),Z6532,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R (R Z2862 u52 52) u55 55),Z7138,(R (R Z2862 u52 52) u55 55),(R (R Z2862 u52 52) u55 55)⟩⟩,⟨⟨Z518,Z4772,Z518,Z518⟩,⟨(R u32 Z1414 32),Z5851,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2188 u74 74),Z6743,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨(R Z3078 u52 52),(R Z7257 u74 74),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z742,Z5014,Z742,Z742⟩,⟨(R u96 Z1603 96),Z6084,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u77 Z2334 77),Z6898,(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨Z3331,Z7376,Z3331,Z3331⟩⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5255,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R Z1843 u52 52),Z6252,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u112 Z2481 112),Z7017,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3566,Z7602,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3656,Z7690,(R u65 Z62 65)⟩,⟨Z1140,Z5375,Z1140,Z1140⟩,⟨(R Z1919 u69 69),Z6364,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u51 (R u49 Z2589 49) 51),Z7057,(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩⟩,⟨⟨Z308,Z3877,Z7824,Z308⟩,⟨Z1335,Z5687,Z1335,Z1335⟩,⟨(R u48 Z2050 48),Z6590,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2959,(R Z7175 u74 74),Z2959,Z2959⟩⟩,⟨⟨(R Z564 u67 67),Z4865,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R (R Z1490 u13 13) u21 21),Z5954,(R (R Z1490 u13 13) u21 21),(R (R Z1490 u13 13) u21 21)⟩,⟨Z2231,Z6804,Z2231,Z2231⟩,⟨(R Z3152 u117 117),(R Z7292 u74 74),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z883,Z5089,Z883,Z883⟩,⟨(R u96 Z1649 96),Z6138,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2378 112),Z6929,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3424,Z7520,Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z179,Z3706,Z7713,Z179⟩,⟨(R u119 Z1193 119),Z5480,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z1951,Z6414,Z1951,Z1951⟩,⟨(R u116 Z2680 116),Z7092,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨Z366,Z4448,Z366,Z366⟩,⟨Z1374,Z5749,Z1374,Z1374⟩,⟨Z2113,Z6636,Z2113,Z2113⟩,⟨Z2994,(R Z7210 u74 74),Z2994,Z2994⟩⟩,⟨⟨(R Z617 u74 74),Z4921,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1523 32),Z6004,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2260 48),Z6843,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3205,Z7327,Z3205,Z3205⟩⟩,⟨⟨(R Z934 u81 81),Z5148,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z6180 u74 74),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2411 48),Z6969,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3464,Z7543,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z207 1) 5),Z3816,Z7745,(R u5 (R u1 Z207 1) 5)⟩,⟨(R u96 Z1238 96),Z5591,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1973,Z6500,Z1973,Z1973⟩,⟨(R Z2783 u117 117),Z7123,(R Z2783 u117 117),(R Z2783 u117 117)⟩⟩,⟨⟨(R u77 (R u65 Z449 65) 77),Z4734,(R u77 (R u65 Z449 65) 77),(R u77 (R u65 Z449 65) 77)⟩,⟨Z1402,Z5811,Z1402,Z1402⟩,⟨Z2159,Z6720,Z2159,Z2159⟩,⟨Z3037,(R Z7241 u74 74),Z3037,Z3037⟩⟩,⟨⟨Z671,Z4979,Z671,Z671⟩,⟨(R u96 Z1561 96),Z6052,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2307,Z6868,Z2307,Z2307⟩,⟨Z3264,Z7359,Z3264,Z3264⟩⟩,⟨⟨Z1018,Z5202,Z1018,Z1018⟩,⟨(R u51 Z1773 51),(R Z6216 u74 74),(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u48 Z2463 48),Z7000,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3515,Z7586,Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z288,Z3859,Z7780,Z288⟩,⟨(R Z1301 u81 81),Z5640,(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨Z2016,Z6542,Z2016,Z2016⟩,⟨(R u119 (R u116 Z2872 116) 119),Z7144,(R u119 (R u116 Z2872 116) 119),(R u119 (R u116 Z2872 116) 119)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4789,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1430 32),Z5860,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2199,(R Z6750 u74 74),Z2199,Z2199⟩,⟨(R u116 Z3087 116),(R Z7263 u74 74),(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨Z749,Z5022,Z749,Z749⟩,⟨(R u96 Z1607 96),Z6098,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u77 Z2339 77),(R Z6907 u74 74),(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨Z3339,Z7389,Z3339,Z3339⟩⟩,⟨⟨Z1095,Z5283,Z1095,Z1095⟩,⟨(R u116 Z1847 116),Z6260,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u112 Z2485 112),Z7028,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3613,Z7607,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3665,Z7696,(R u65 Z68 65)⟩,⟨(R u85 Z1175 85),Z5414,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1924,Z6372,Z1924,Z1924⟩,⟨(R u116 Z2666 116),Z7061,(R u116 Z2666 116),(R u116 Z2666 116)⟩⟩,⟨⟨(R u5 Z316 5),Z3885,Z7832,(R u5 Z316 5)⟩,⟨(R Z1354 u74 74),Z5697,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u112 Z2067 112),Z6598,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7180 u74 74),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z569,Z4870,Z569,Z569⟩,⟨(R u85 Z1501 85),(R Z5964 u74 74),(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2237,Z6809,Z2237,Z2237⟩,⟨(R Z3156 u117 117),Z7311,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5101,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1653 96),Z6149,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2388 112),Z6950,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3434,Z7524,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z183,Z3735,Z7725,Z183⟩,⟨(R u32 Z1209 32),Z5501,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1956,Z6419,Z1956,Z1956⟩,⟨Z2750,Z7097,Z2750,Z2750⟩⟩,⟨⟨Z379,Z4464,Z379,Z379⟩,⟨Z1381,Z5785,Z1381,Z1381⟩,⟨Z2130,Z6648,Z2130,Z2130⟩,⟨Z2998,(R Z7216 u74 74),Z2998,Z2998⟩⟩,⟨⟨(R u77 Z650 77),Z4929,(R u77 Z650 77),(R u77 Z650 77)⟩,⟨(R u32 Z1533 32),Z6022,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2274 112),Z6848,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3210,Z7343,Z3210,Z3210⟩⟩,⟨⟨Z967,Z5159,Z967,Z967⟩,⟨Z1749,(R Z6192 u74 74),Z1749,Z1749⟩,⟨(R u112 Z2430 112),Z6984,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3489,Z7549,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u5 Z250 5),Z3828,Z7752,(R u5 Z250 5)⟩,⟨(R u96 Z1245 96),Z5596,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z1977,Z6508,Z1977,Z1977⟩,⟨(R u119 Z2823 119),Z7128,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z472,Z4745,Z472,Z472⟩,⟨Z1406,Z5815,Z1406,Z1406⟩,⟨Z2170,(R Z6731 u74 74),Z2170,Z2170⟩,⟨(R Z3046 u115 115),(R Z7247 u74 74),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R Z695 u13 13),Z4985,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R u32 Z1575 32),Z6066,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2326,Z6885,Z2326,Z2326⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7365,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u116 Z1025 116),Z5235,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z6228 u74 74),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2473 112),Z7006,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3531,Z7590,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z292,Z3863,Z7790,Z292⟩,⟨(R Z1306 u81 81),Z5651,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨(R u119 Z2020 119),Z6558,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R u113 Z2924 113),Z7150,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z539,Z4814,Z539,Z539⟩,⟨(R u96 Z1444 96),Z5865,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2204,(R Z6756 u74 74),Z2204,Z2204⟩,⟨Z3105,(R Z7269 u74 74),Z3105,Z3105⟩⟩,⟨⟨(R u77 Z765 77),Z5030,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨(R u32 Z1628 32),Z6106,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2348,(R Z6912 u74 74),Z2348,Z2348⟩,⟨Z3361,Z7492,Z3361,Z3361⟩⟩,⟨⟨(R Z1119 u21 21),Z5298,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1853,Z6274,Z1853,Z1853⟩,⟨(R u113 Z2518 113),(R Z7040 u74 74),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3617,Z7613,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3677,Z7702,Z158⟩,⟨(R u85 Z1185 85),Z5439,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z1931,Z6384,Z1931,Z1931⟩,⟨(R u116 Z2670 116),Z7067,(R u116 Z2670 116),(R u116 Z2670 116)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z4096,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R Z1358 u74 74),Z5704,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2083,Z6612,Z2083,Z2083⟩,⟨Z2976,(R Z7186 u74 74),Z2976,Z2976⟩⟩,⟨⟨Z591,Z4889,Z591,Z591⟩,⟨(R u85 Z1507 85),Z5978,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2241,Z6817,Z2241,Z2241⟩,⟨Z3164,Z7317,Z3164,Z3164⟩⟩,⟨⟨Z921,Z5120,Z921,Z921⟩,⟨(R u96 Z1657 96),Z6158,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2402 48),Z6957,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3452,Z7531,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z187,Z3752,Z7732,Z187⟩,⟨(R u32 Z1216 32),Z5511,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1960,Z6432,Z1960,Z1960⟩,⟨(R (R Z2757 u50 50) u53 53),Z7102,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z400,Z4512,Z400,Z400⟩,⟨Z1390,Z5799,Z1390,Z1390⟩,⟨Z2135,Z6680,Z2135,Z2135⟩,⟨Z3006,(R Z7220 u74 74),Z3006,Z3006⟩⟩,⟨⟨(R u77 Z657 77),Z4942,(R u77 Z657 77),(R u77 Z657 77)⟩,⟨(R u96 Z1547 96),Z6030,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2281 112),Z6854,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3235 u55 55),Z7348,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5177,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1756,(R Z6200 u74 74),Z1756,Z1756⟩,⟨(R u112 Z2434 112),Z6990,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3496,Z7565,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u5 Z257 5),Z3832,Z7766,(R u5 Z257 5)⟩,⟨(R (R Z1275 u9 9) u17 17),Z5621,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R Z2002 u55 55),Z6524,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u119 (R (R Z2836 u115 115) u117 117) 119),Z7134,(R u119 (R (R Z2836 u115 115) u117 117) 119),(R u119 (R (R Z2836 u115 115) u117 117) 119)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4758,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨Z1410,Z5841,Z1410,Z1410⟩,⟨(R Z2184 u74 74),Z6738,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R Z3051 u115 115),(R Z7252 u74 74),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R u77 Z707 77),Z4995,(R u77 Z707 77),(R u77 Z707 77)⟩,⟨(R u96 Z1599 96),Z6071,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u77 Z2330 77),Z6892,(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7370,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u116 Z1034 116),Z5248,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1819,Z6240,Z1819,Z1819⟩,⟨(R u112 Z2477 112),Z7011,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3559,Z7596,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3867,Z7798,(R Z296 u69 69)⟩,⟨Z1315,Z5671,Z1315,Z1315⟩,⟨Z2025,Z6568,Z2025,Z2025⟩,⟨(R u113 Z2933 113),Z7156,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z548,Z4839,Z548,Z548⟩,⟨(R u96 Z1451 96),Z5871,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2217,Z6770,Z2217,Z2217⟩,⟨Z3121,(R Z7275 u74 74),Z3121,Z3121⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5053,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1636 32),Z6118,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2360 48),Z6918,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3395,Z7498,Z3395,Z3395⟩⟩,⟨⟨(R u85 Z1125 85),Z5343,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u116 Z1860 116),Z6286,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 (R u113 Z2551 113) 116),(R Z7045 u74 74),(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩,⟨Z3633,Z7624,Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3642,Z7632,(R u65 Z23 65)⟩,⟨(R u85 Z1130 85),Z5353,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u5 Z1880 5),Z6352,(R u5 Z1880 5),(R u5 Z1880 5)⟩,⟨(R u113 Z2556 113),(R Z7052 u74 74),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u5 Z302 5),Z3873,Z7815,(R u5 Z302 5)⟩,⟨Z1329,Z5678,Z1329,Z1329⟩,⟨(R u48 Z2045 48),Z6576,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2942,Z7171,Z2942,Z2942⟩⟩,⟨⟨(R Z559 u67 67),Z4859,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨Z1463,Z5934,Z1463,Z1463⟩,⟨Z2226,Z6797,Z2226,Z2226⟩,⟨Z3138,(R Z7286 u74 74),Z3138,Z3138⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5067,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1646 96),Z6134,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2375 112),Z6924,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3418,Z7514,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3701,Z7709,(R (R Z164 u2 2) u3 3)⟩,⟨(R u119 (R u85 Z1190 85) 119),Z5476,(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨Z1943,Z6408,Z1943,Z1943⟩,⟨(R u116 (R Z2677 u115 115) 116),Z7087,(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩⟩,⟨⟨Z354,Z4424,Z354,Z354⟩,⟨Z1371,Z5724,Z1371,Z1371⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6626,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2989,(R Z7206 u74 74),Z2989,Z2989⟩⟩,⟨⟨(R Z613 u74 74),Z4915,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u85 (R u77 Z1512 77) 85),Z5996,(R u85 (R u77 Z1512 77) 85),(R u85 (R u77 Z1512 77) 85)⟩,⟨(R u48 Z2254 48),Z6836,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3189,Z7323,Z3189,Z3189⟩⟩,⟨⟨(R Z931 u81 81),Z5129,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6170 u74 74),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2408 48),Z6964,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3460,Z7538,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3762,Z7739,(R Z192 u67 67)⟩,⟨(R u96 Z1232 96),Z5583,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1970,Z6494,Z1970,Z1970⟩,⟨Z2780,Z7119,Z2780,Z2780⟩⟩,⟨⟨(R u77 (R u65 Z443 65) 77),Z4664,(R u77 (R u65 Z443 65) 77),(R u77 (R u65 Z443 65) 77)⟩,⟨Z1398,Z5807,Z1398,Z1398⟩,⟨Z2150,Z6708,Z2150,Z2150⟩,⟨Z3018,(R Z7238 u74 74),Z3018,Z3018⟩⟩,⟨⟨(R u77 (R Z668 u69 69) 77),Z4957,(R u77 (R Z668 u69 69) 77),(R u77 (R Z668 u69 69) 77)⟩,⟨(R u96 Z1558 96),Z6046,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2300,Z6861,Z2300,Z2300⟩,⟨(R u119 Z3255 119),Z7354,(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨Z1001,Z5192,Z1001,Z1001⟩,⟨Z1763,(R Z6206 u74 74),Z1763,Z1763⟩,⟨(R u48 Z2457 48),Z6996,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3510,Z7581,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z284,Z3849,Z7775,Z284⟩,⟨Z1283,Z5634,Z1283,Z1283⟩,⟨(R u119 Z2013 119),Z6534,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R (R Z2865 u52 52) u55 55),Z7140,(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩⟩,⟨⟨Z519,Z4774,Z519,Z519⟩,⟨(R u32 Z1420 32),Z5852,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2189,Z6745,Z2189,Z2189⟩,⟨(R u116 Z3080 116),(R Z7258 u74 74),(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨(R Z746 u13 13),Z5015,(R Z746 u13 13),(R Z746 u13 13)⟩,⟨(R u96 Z1604 96),Z6090,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u77 Z2336 77),Z6899,(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨Z3333,Z7378,Z3333,Z3333⟩⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5269,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z1844 u52 52),Z6254,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u112 Z2482 112),Z7019,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3572,Z7603,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3658,Z7692,(R u65 Z64 65)⟩,⟨Z1141,Z5389,Z1141,Z1141⟩,⟨(R (R Z1920 u69 69) u117 117),Z6366,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u51 (R u49 Z2590 49) 51),Z7058,(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩⟩,⟨⟨Z309,Z3878,Z7825,Z309⟩,⟨Z1342,Z5692,Z1342,Z1342⟩,⟨(R u112 Z2058 112),Z6592,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2962,(R Z7177 u74 74),Z2962,Z2962⟩⟩,⟨⟨Z565,Z4866,Z565,Z565⟩,⟨(R u85 Z1497 85),Z5956,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨Z2232,Z6805,Z2232,Z2232⟩,⟨(R Z3153 u117 117),Z7307,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z894,Z5093,Z894,Z894⟩,⟨(R u96 Z1650 96),Z6139,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2385 112),Z6946,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3428,Z7521,Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z180,Z3708,Z7715,Z180⟩,⟨(R u119 Z1194 119),Z5489,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z1953,Z6416,Z1953,Z1953⟩,⟨Z2734,Z7093,Z2734,Z2734⟩⟩,⟨⟨Z374,Z4452,Z374,Z374⟩,⟨Z1375,Z5752,Z1375,Z1375⟩,⟨Z2119,Z6642,Z2119,Z2119⟩,⟨Z2995,(R Z7212 u74 74),Z2995,Z2995⟩⟩,⟨⟨(R u77 Z645 77),Z4923,(R u77 Z645 77),(R u77 Z645 77)⟩,⟨(R u32 Z1530 32),Z6012,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2261 48),Z6845,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3206,Z7329,Z3206,Z3206⟩⟩,⟨⟨Z936,Z5151,Z936,Z936⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z6182 u74 74),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨Z2427,Z6970,Z2427,Z2427⟩,⟨Z3465,Z7544,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R (R (R u5 Z218 5) u13 13) u21 21),Z3817,Z7746,(R (R (R u5 Z218 5) u13 13) u21 21)⟩,⟨(R u96 Z1241 96),Z5592,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1974,Z6502,Z1974,Z1974⟩,⟨(R Z2784 u117 117),Z7125,(R Z2784 u117 117),(R Z2784 u117 117)⟩⟩,⟨⟨(R u77 (R u65 Z450 65) 77),Z4739,(R u77 (R u65 Z450 65) 77),(R u77 (R u65 Z450 65) 77)⟩,⟨Z1403,Z5812,Z1403,Z1403⟩,⟨Z2162,Z6723,Z2162,Z2162⟩,⟨Z3038,(R Z7243 u74 74),Z3038,Z3038⟩⟩,⟨⟨(R Z692 u13 13),Z4981,(R Z692 u13 13),(R Z692 u13 13)⟩,⟨Z1572,Z6058,Z1572,Z1572⟩,⟨Z2312,Z6875,Z2312,Z2312⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7361,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u116 Z1019 116),Z5223,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z6222 u74 74),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u48 Z2465 48),Z7001,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3527,Z7587,Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z289,Z3860,Z7781,Z289⟩,⟨(R Z1302 u81 81),Z5641,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R u119 Z2017 119),Z6544,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R u119 (R u116 Z2873 116) 119),Z7145,(R u119 (R u116 Z2873 116) 119),(R u119 (R u116 Z2873 116) 119)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4792,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1431 32),Z5861,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2200,(R Z6751 u74 74),Z2200,Z2200⟩,⟨(R u116 Z3092 116),(R Z7264 u74 74),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨(R u77 Z761 77),Z5025,(R u77 Z761 77),(R u77 Z761 77)⟩,⟨(R u96 Z1608 96),Z6100,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u77 Z2340 77),(R Z6908 u74 74),(R u77 Z2340 77),(R u77 Z2340 77)⟩,⟨Z3341,Z7390,Z3341,Z3341⟩⟩,⟨⟨Z1113,Z5284,Z1113,Z1113⟩,⟨Z1848,Z6262,Z1848,Z1848⟩,⟨(R u112 Z2487 112),Z7029,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3614,Z7609,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3666,Z7697,(R u65 Z71 65)⟩,⟨(R u85 Z1177 85),Z5417,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z1925,Z6374,Z1925,Z1925⟩,⟨(R u116 Z2667 116),Z7063,(R u116 Z2667 116),(R u116 Z2667 116)⟩⟩,⟨⟨Z335,Z4024,Z335,Z335⟩,⟨Z1355,Z5698,Z1355,Z1355⟩,⟨(R u112 Z2071 112),Z6600,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7181 u74 74),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z573,Z4874,Z573,Z573⟩,⟨(R u77 Z1502 77),Z5966,(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨Z2238,Z6810,Z2238,Z2238⟩,⟨(R Z3157 u117 117),Z7312,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5105,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1654 96),Z6150,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2389 112),Z6951,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3437,Z7526,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z184,Z3737,Z7726,Z184⟩,⟨(R u32 Z1210 32),Z5505,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1957,Z6420,Z1957,Z1957⟩,⟨Z2754,Z7098,Z2754,Z2754⟩⟩,⟨⟨Z380,Z4468,Z380,Z380⟩,⟨Z1384,Z5788,Z1384,Z1384⟩,⟨Z2131,Z6650,Z2131,Z2131⟩,⟨Z2999,(R Z7217 u74 74),Z2999,Z2999⟩⟩,⟨⟨(R u77 Z651 77),Z4931,(R u77 Z651 77),(R u77 Z651 77)⟩,⟨(R u32 Z1534 32),Z6024,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2275 112),Z6849,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3211,Z7344,Z3211,Z3211⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5160,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1751,(R Z6194 u74 74),Z1751,Z1751⟩,⟨(R u112 Z2431 112),Z6985,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3491,Z7558,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u5 Z251 5),Z3829,Z7753,(R u5 Z251 5)⟩,⟨Z1250,Z5597,Z1250,Z1250⟩,⟨Z1978,Z6514,Z1978,Z1978⟩,⟨(R u119 Z2833 119),Z7129,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z475,Z4746,Z475,Z475⟩,⟨Z1407,Z5816,Z1407,Z1407⟩,⟨Z2176,Z6734,Z2176,Z2176⟩,⟨(R Z3047 u115 115),(R Z7248 u74 74),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z697,Z4989,Z697,Z697⟩,⟨(R u32 Z1578 32),Z6068,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2327,Z6887,Z2327,Z2327⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7367,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u116 Z1028 116),Z5237,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z6230 u74 74),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2474 112),Z7007,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3533,Z7592,Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z293,Z3864,Z7794,Z293⟩,⟨Z1307,Z5652,Z1307,Z1307⟩,⟨Z2021,Z6560,Z2021,Z2021⟩,⟨(R u113 Z2927 113),Z7151,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z541,Z4816,Z541,Z541⟩,⟨(R u96 Z1445 96),Z5866,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2205,(R Z6762 u74 74),Z2205,Z2205⟩,⟨Z3108,(R Z7270 u74 74),Z3108,Z3108⟩⟩,⟨⟨Z767,Z5042,Z767,Z767⟩,⟨(R u32 Z1629 32),Z6108,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2350 48),(R Z6914 u74 74),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3392,Z7493,Z3392,Z3392⟩⟩,⟨⟨Z1121,Z5309,Z1121,Z1121⟩,⟨(R u116 Z1854 116),Z6276,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117),(R Z7042 u74 74),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117)⟩,⟨Z3619,Z7615,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3680,Z7703,Z159⟩,⟨(R u85 Z1186 85),Z5453,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z1932,Z6392,Z1932,Z1932⟩,⟨(R u116 Z2673 116),Z7082,(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z4164,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R Z1359 u74 74),Z5706,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2084,Z6618,Z2084,Z2084⟩,⟨Z2978,(R Z7187 u74 74),Z2978,Z2978⟩⟩,⟨⟨Z599,Z4900,Z599,Z599⟩,⟨(R u77 Z1508 77),Z5986,(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨Z2242,Z6829,Z2242,Z2242⟩,⟨Z3175,Z7318,Z3175,Z3175⟩⟩,⟨⟨Z922,Z5121,Z922,Z922⟩,⟨(R u96 Z1658 96),Z6160,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2403 48),Z6960,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3454,Z7532,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3756,Z7733,(R Z188 u67 67)⟩,⟨(R u32 Z1218 32),Z5516,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1963,Z6440,Z1963,Z1963⟩,⟨(R Z2758 u53 53),Z7104,(R Z2758 u53 53),(R Z2758 u53 53)⟩⟩,⟨⟨Z401,Z4596,Z401,Z401⟩,⟨Z1394,Z5800,Z1394,Z1394⟩,⟨Z2136,Z6682,Z2136,Z2136⟩,⟨(R u51 Z3007 51),(R Z7222 u74 74),(R u51 Z3007 51),(R u51 Z3007 51)⟩⟩,⟨⟨(R u77 Z660 77),Z4945,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R u96 Z1548 96),(R Z6034 u74 74),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2285 112),Z6855,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3236 u55 55),Z7350,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z989,Z5178,Z989,Z989⟩,⟨Z1759,(R Z6201 u74 74),Z1759,Z1759⟩,⟨(R u112 Z2435 112),Z6991,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3498,Z7566,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z261,Z3842,Z7769,Z261⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5623,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2004,Z6526,Z2004,Z2004⟩,⟨(R u119 (R (R Z2839 u115 115) u117 117) 119),Z7135,(R u119 (R (R Z2839 u115 115) u117 117) 119),(R u119 (R (R Z2839 u115 115) u117 117) 119)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4763,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨Z1411,Z5843,Z1411,Z1411⟩,⟨(R Z2185 u74 74),Z6739,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3052,(R Z7254 u74 74),Z3052,Z3052⟩⟩,⟨⟨(R Z723 u74 74),Z4996,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1600 96),Z6072,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u77 Z2331 77),Z6893,(R u77 Z2331 77),(R u77 Z2331 77)⟩,⟨Z3318,Z7372,Z3318,Z3318⟩⟩,⟨⟨(R u116 Z1035 116),Z5249,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1820,Z6242,Z1820,Z1820⟩,⟨(R u112 Z2478 112),Z7013,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3560,Z7597,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3868,Z7800,(R Z297 u69 69)⟩,⟨Z1316,Z5673,Z1316,Z1316⟩,⟨(R u48 Z2038 48),Z6570,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 Z2934 113),Z7157,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z550,Z4841,Z550,Z550⟩,⟨(R u96 Z1452 96),Z5872,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2218,Z6771,Z2218,Z2218⟩,⟨(R (R Z3127 u53 53) u57 57),(R Z7276 u74 74),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5054,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1642 32),Z6120,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2361 48),Z6919,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3397,Z7499,Z3397,Z3397⟩⟩,⟨⟨(R u85 Z1126 85),Z5345,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u116 Z1864 116),Z6288,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u116 (R u113 Z2552 113) 116),(R Z7046 u74 74),(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩,⟨Z3635,Z7625,Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3644,Z7688,(R u65 Z32 65)⟩,⟨(R u85 Z1131 85),Z5357,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R (R Z1892 u33 33) u53 53),Z6358,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u113 Z2557 113),Z7054,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u5 Z303 5),Z3874,Z7816,(R u5 Z303 5)⟩,⟨Z1330,Z5679,Z1330,Z1330⟩,⟨(R u48 Z2047 48),Z6582,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2946,Z7172,Z2946,Z2946⟩⟩,⟨⟨(R Z560 u67 67),Z4861,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨Z1466,Z5946,Z1466,Z1466⟩,⟨Z2229,Z6798,Z2229,Z2229⟩,⟨Z3141,(R Z7290 u74 74),Z3141,Z3141⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5068,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1647 96),Z6136,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2376 112),Z6925,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3420,Z7515,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3703,Z7710,(R (R Z165 u2 2) u3 3)⟩,⟨Z1191,Z5478,Z1191,Z1191⟩,⟨Z1948,Z6410,Z1948,Z1948⟩,⟨(R u116 (R Z2678 u115 115) 116),Z7088,(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩⟩,⟨⟨Z356,Z4432,Z356,Z356⟩,⟨Z1372,Z5743,Z1372,Z1372⟩,⟨Z2110,Z6628,Z2110,Z2110⟩,⟨Z2991,(R Z7207 u74 74),Z2991,Z2991⟩⟩,⟨⟨(R Z614 u74 74),Z4919,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1521 32),Z6000,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2255 48),Z6840,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3190,Z7324,Z3190,Z3190⟩⟩,⟨⟨(R Z932 u81 81),Z5132,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1712,(R Z6172 u74 74),Z1712,Z1712⟩,⟨(R u48 Z2409 48),Z6966,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3462,Z7539,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z195 1) 5),Z3763,Z7740,(R u5 (R u1 Z195 1) 5)⟩,⟨(R u96 Z1235 96),Z5586,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1971,Z6496,Z1971,Z1971⟩,⟨(R Z2781 u117 117),Z7120,(R Z2781 u117 117),(R Z2781 u117 117)⟩⟩,⟨⟨(R u65 Z446 65),Z4720,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1400,Z5809,Z1400,Z1400⟩,⟨Z2155,Z6712,Z2155,Z2155⟩,⟨Z3028,(R Z7239 u74 74),Z3028,Z3028⟩⟩,⟨⟨(R u77 (R Z669 u69 69) 77),Z4965,(R u77 (R Z669 u69 69) 77),(R u77 (R Z669 u69 69) 77)⟩,⟨(R u96 Z1559 96),Z6048,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2301,Z6862,Z2301,Z2301⟩,⟨Z3256,Z7355,Z3256,Z3256⟩⟩,⟨⟨(R Z1014 u52 52),Z5196,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1765,(R Z6208 u74 74),Z1765,Z1765⟩,⟨(R u48 Z2458 48),Z6998,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3512,Z7583,Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z285,Z3854,Z7777,Z285⟩,⟨Z1292,Z5635,Z1292,Z1292⟩,⟨Z2014,Z6538,Z2014,Z2014⟩,⟨(R Z2866 u52 52),Z7142,(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z522,Z4776,Z522,Z522⟩,⟨(R u32 Z1425 32),Z5857,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2191,Z6746,Z2191,Z2191⟩,⟨Z3082,(R Z7260 u74 74),Z3082,Z3082⟩⟩,⟨⟨(R Z747 u13 13),Z5019,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R u96 Z1605 96),Z6092,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u77 Z2337 77),(R Z6904 u74 74),(R u77 Z2337 77),(R u77 Z2337 77)⟩,⟨Z3335,Z7380,Z3335,Z3335⟩⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5272,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1845,Z6256,Z1845,Z1845⟩,⟨(R u112 Z2483 112),Z7020,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3589,Z7604,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3660,Z7694,(R u65 Z65 65)⟩,⟨Z1147,Z5395,Z1147,Z1147⟩,⟨(R (R Z1922 u69 69) u117 117),Z6368,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u51 (R u49 Z2591 49) 51),Z7059,(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩⟩,⟨⟨(R u5 Z314 5),Z3880,Z7830,(R u5 Z314 5)⟩,⟨Z1348,Z5693,Z1348,Z1348⟩,⟨(R u112 Z2061 112),Z6594,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2965,(R Z7178 u74 74),Z2965,Z2965⟩⟩,⟨⟨Z567,Z4867,Z567,Z567⟩,⟨(R u77 Z1498 77),Z5958,(R u77 Z1498 77),(R u77 Z1498 77)⟩,⟨Z2235,Z6807,Z2235,Z2235⟩,⟨Z3154,Z7309,Z3154,Z3154⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5096,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R u96 Z1651 96),Z6140,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2386 112),Z6948,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3430,Z7522,Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z181,Z3710,Z7716,Z181⟩,⟨Z1201,Z5493,Z1201,Z1201⟩,⟨Z1954,Z6417,Z1954,Z1954⟩,⟨Z2748,Z7094,Z2748,Z2748⟩⟩,⟨⟨Z377,Z4456,Z377,Z377⟩,⟨Z1376,Z5760,Z1376,Z1376⟩,⟨Z2122,Z6644,Z2122,Z2122⟩,⟨Z2996,(R Z7213 u74 74),Z2996,Z2996⟩⟩,⟨⟨(R u77 Z647 77),Z4924,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u32 Z1531 32),Z6018,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2269 112),Z6846,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3207,Z7330,Z3207,Z3207⟩⟩,⟨⟨(R u51 Z945 51),Z5154,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z6184 u74 74),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2428 112),Z6982,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3467,Z7545,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z247,Z3823,Z7749,Z247⟩,⟨(R u96 Z1242 96),Z5593,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1975,Z6504,Z1975,Z1975⟩,⟨(R Z2785 u117 117),Z7126,(R Z2785 u117 117),(R Z2785 u117 117)⟩⟩,⟨⟨(R u65 Z452 65),Z4741,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1404,Z5813,Z1404,Z1404⟩,⟨Z2164,Z6726,Z2164,Z2164⟩,⟨Z3041,(R Z7245 u74 74),Z3041,Z3041⟩⟩,⟨⟨(R Z693 u13 13),Z4982,(R Z693 u13 13),(R Z693 u13 13)⟩,⟨(R u32 Z1573 32),Z6062,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R Z2318 u13 13),Z6876,(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7362,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u116 Z1022 116),Z5225,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1796,(R Z6224 u74 74),Z1796,Z1796⟩,⟨(R u48 Z2471 48),Z7002,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3528,Z7588,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z290,Z3861,Z7788,Z290⟩,⟨(R Z1304 u81 81),Z5645,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2018,Z6550,Z2018,Z2018⟩,⟨(R u116 Z2879 116),Z7147,(R u116 Z2879 116),(R u116 Z2879 116)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4797,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1432 32),Z5862,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2202,(R Z6754 u74 74),Z2202,Z2202⟩,⟨(R u116 Z3093 116),(R Z7265 u74 74),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨(R u77 Z762 77),Z5027,(R u77 Z762 77),(R u77 Z762 77)⟩,⟨Z1624,(R Z6102 u74 74),Z1624,Z1624⟩,⟨(R u77 Z2341 77),(R Z6909 u74 74),(R u77 Z2341 77),(R u77 Z2341 77)⟩,⟨Z3351,Z7490,Z3351,Z3351⟩⟩,⟨⟨Z1114,Z5286,Z1114,Z1114⟩,⟨(R u116 Z1850 116),Z6264,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u113 Z2508 113),(R Z7037 u74 74),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3615,Z7610,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3672,Z7698,(R Z87 u74 74)⟩,⟨(R u119 (R u85 Z1178 85) 119),Z5434,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨Z1927,Z6376,Z1927,Z1927⟩,⟨(R u116 Z2668 116),Z7065,(R u116 Z2668 116),(R u116 Z2668 116)⟩⟩,⟨⟨Z336,Z4060,Z336,Z336⟩,⟨(R Z1356 u74 74),Z5699,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u112 Z2073 112),Z6602,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7183 u74 74),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z588,Z4875,Z588,Z588⟩,⟨(R u85 Z1503 85),Z5968,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨Z2239,Z6813,Z2239,Z2239⟩,⟨Z3158,Z7313,Z3158,Z3158⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5117,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1655 96),Z6151,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2390 112),Z6952,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3439,Z7528,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z185,Z3738,Z7730,Z185⟩,⟨(R u32 Z1212 32),Z5507,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1958,Z6422,Z1958,Z1958⟩,⟨(R (R Z2755 u50 50) u53 53),Z7099,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z391,Z4492,Z391,Z391⟩,⟨Z1388,Z5796,Z1388,Z1388⟩,⟨Z2133,Z6652,Z2133,Z2133⟩,⟨(R u51 Z3004 51),(R Z7218 u74 74),(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨(R u77 Z654 77),Z4932,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R u32 Z1535 32),Z6026,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2279 112),Z6851,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3224,Z7345,Z3224,Z3224⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5163,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1753,(R Z6196 u74 74),Z1753,Z1753⟩,⟨(R u112 Z2432 112),Z6987,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3493,Z7559,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u5 Z255 5),Z3830,Z7760,(R u5 Z255 5)⟩,⟨Z1254,Z5610,Z1254,Z1254⟩,⟨Z1988,Z6516,Z1988,Z1988⟩,⟨(R u119 (R (R Z2834 u115 115) u117 117) 119),Z7130,(R u119 (R (R Z2834 u115 115) u117 117) 119),(R u119 (R (R Z2834 u115 115) u117 117) 119)⟩⟩,⟨⟨Z478,Z4750,Z478,Z478⟩,⟨Z1408,Z5834,Z1408,Z1408⟩,⟨Z2179,Z6735,Z2179,Z2179⟩,⟨(R Z3049 u115 115),(R Z7249 u74 74),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R u77 Z705 77),Z4992,(R u77 Z705 77),(R u77 Z705 77)⟩,⟨(R u32 Z1579 32),Z6069,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u77 Z2328 77),Z6888,(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7368,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u116 Z1030 116),Z5240,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z6232 u74 74),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 Z2475 112),Z7008,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3553,Z7594,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3865,Z7795,(R Z294 u69 69)⟩,⟨Z1310,Z5658,Z1310,Z1310⟩,⟨(R u119 Z2022 119),Z6564,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R u113 Z2928 113),Z7153,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z542,Z4828,Z542,Z542⟩,⟨(R u96 Z1446 96),Z5868,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2208,(R Z6763 u74 74),Z2208,Z2208⟩,⟨Z3109,(R Z7271 u74 74),Z3109,Z3109⟩⟩,⟨⟨Z768,Z5046,Z768,Z768⟩,⟨(R u32 Z1632 32),Z6114,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2351 48),(R Z6915 u74 74),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3393,Z7494,Z3393,Z3393⟩⟩,⟨⟨(R u85 Z1122 85),Z5312,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u116 Z1856 116),Z6282,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u116 (R u113 Z2549 113) 116),(R Z7043 u74 74),(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩,⟨Z3620,Z7616,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3688,Z7704,Z161⟩,⟨(R u119 (R u85 Z1187 85) 119),Z5459,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨Z1934,Z6396,Z1934,Z1934⟩,⟨(R u116 Z2674 116),Z7084,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z4204,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z1360,Z5707,Z1360,Z1360⟩,⟨(R (R Z2105 u9 9) u33 33),Z6622,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2979,(R Z7202 u74 74),Z2979,Z2979⟩⟩,⟨⟨Z600,Z4903,Z600,Z600⟩,⟨(R u85 (R u77 Z1509 77) 85),Z5990,(R u85 (R u77 Z1509 77) 85),(R u85 (R u77 Z1509 77) 85)⟩,⟨(R u48 Z2247 48),Z6830,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3176,Z7319,Z3176,Z3176⟩⟩,⟨⟨Z923,Z5123,Z923,Z923⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6162,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2404 48),Z6961,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3455,Z7534,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3758,Z7734,(R Z189 u67 67)⟩,⟨(R u32 Z1219 32),Z5519,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1966,Z6442,Z1966,Z1966⟩,⟨(R (R Z2759 u50 50) u53 53),Z7105,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z403,Z4620,Z403,Z403⟩,⟨Z1395,Z5801,Z1395,Z1395⟩,⟨Z2144,Z6684,Z2144,Z2144⟩,⟨(R u51 Z3008 51),(R Z7224 u74 74),(R u51 Z3008 51),(R u51 Z3008 51)⟩⟩,⟨⟨(R u77 Z663 77),Z4946,(R u77 Z663 77),(R u77 Z663 77)⟩,⟨(R u96 Z1549 96),(R Z6036 u74 74),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2286 112),Z6856,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u119 Z3248 119),Z7351,(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨Z990,Z5182,Z990,Z990⟩,⟨Z1760,(R Z6202 u74 74),Z1760,Z1760⟩,⟨(R u112 Z2436 112),Z6992,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3500,Z7578,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z262,Z3845,Z7771,Z262⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5624,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u119 Z2006 119),Z6528,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨Z2840,Z7136,Z2840,Z2840⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4767,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨Z1412,Z5845,Z1412,Z1412⟩,⟨(R Z2186 u74 74),Z6740,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3075,(R Z7255 u74 74),Z3075,Z3075⟩⟩,⟨⟨Z724,Z5001,Z724,Z724⟩,⟨(R u96 Z1601 96),Z6074,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2332,Z6894,Z2332,Z2332⟩,⟨Z3326,Z7374,Z3326,Z3326⟩⟩,⟨⟨Z1036,Z5250,Z1036,Z1036⟩,⟨Z1822,Z6244,Z1822,Z1822⟩,⟨(R u112 Z2479 112),Z7014,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3561,Z7598,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3869,Z7801,(R Z298 u69 69)⟩,⟨Z1317,Z5674,Z1317,Z1317⟩,⟨(R u48 Z2039 48),Z6571,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2936 113),Z7164,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z551,Z4843,Z551,Z551⟩,⟨(R u96 Z1456 96),Z5874,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2223,Z6793,Z2223,Z2223⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7277 u74 74),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5055,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1643 96),Z6126,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2362 48),Z6921,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3399,Z7500,Z3399,Z3399⟩⟩,⟨⟨(R u85 Z1127 85),Z5347,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1866,Z6290,Z1866,Z1866⟩,⟨(R u113 Z2553 113),(R Z7048 u74 74),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3637,Z7626,Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81),Z3654,Z7689,(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81)⟩,⟨Z1137,Z5362,Z1137,Z1137⟩,⟨Z1899,Z6362,Z1899,Z1899⟩,⟨(R u113 Z2558 113),Z7055,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u5 Z304 5),Z3875,Z7817,(R u5 Z304 5)⟩,⟨Z1333,Z5681,Z1333,Z1333⟩,⟨(R u48 Z2048 48),Z6584,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2958,(R Z7174 u74 74),Z2958,Z2958⟩⟩,⟨⟨(R Z562 u67 67),Z4862,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨Z1479,Z5950,Z1479,Z1479⟩,⟨Z2230,Z6803,Z2230,Z2230⟩,⟨Z3147,(R Z7291 u74 74),Z3147,Z3147⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5078,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1648 96),Z6137,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2377 112),Z6927,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3422,Z7517,Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z178,Z3704,Z7711,Z178⟩,⟨(R u119 Z1192 119),Z5479,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z1950,Z6412,Z1950,Z1950⟩,⟨(R u116 (R Z2679 u115 115) 116),Z7090,(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩⟩,⟨⟨Z359,Z4444,Z359,Z359⟩,⟨Z1373,Z5748,Z1373,Z1373⟩,⟨Z2112,Z6634,Z2112,Z2112⟩,⟨Z2993,(R Z7208 u74 74),Z2993,Z2993⟩⟩,⟨⟨Z616,Z4920,Z616,Z616⟩,⟨(R u32 Z1522 32),Z6002,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2259 48),Z6841,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3192,Z7325,Z3192,Z3192⟩⟩,⟨⟨(R Z933 u81 81),Z5137,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1723,(R Z6178 u74 74),Z1723,Z1723⟩,⟨(R u48 Z2410 48),Z6968,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3463,Z7541,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z201 1) 5),Z3813,Z7741,(R u5 (R u1 Z201 1) 5)⟩,⟨(R u96 Z1236 96),Z5589,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1972,Z6498,Z1972,Z1972⟩,⟨(R Z2782 u117 117),Z7121,(R Z2782 u117 117),(R Z2782 u117 117)⟩⟩,⟨⟨(R u65 Z447 65),Z4732,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1401,Z5810,Z1401,Z1401⟩,⟨Z2156,Z6718,Z2156,Z2156⟩,⟨Z3035,(R Z7240 u74 74),Z3035,Z3035⟩⟩,⟨⟨(R u77 (R Z670 u69 69) 77),Z4973,(R u77 (R Z670 u69 69) 77),(R u77 (R Z670 u69 69) 77)⟩,⟨(R u96 Z1560 96),Z6050,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2306,Z6866,Z2306,Z2306⟩,⟨Z3260,Z7357,Z3260,Z3260⟩⟩,⟨⟨(R Z1015 u52 52),Z5198,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u51 Z1771 51),(R Z6214 u74 74),(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u48 Z2462 48),Z6999,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3514,Z7585,Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z287,Z3858,Z7779,Z287⟩,⟨Z1296,Z5636,Z1296,Z1296⟩,⟨(R u119 Z2015 119),Z6540,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R u119 (R u116 Z2867 116) 119),Z7143,(R u119 (R u116 Z2867 116) 119),(R u119 (R u116 Z2867 116) 119)⟩⟩,⟨⟨Z531,Z4778,Z531,Z531⟩,⟨(R u32 Z1426 32),Z5859,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2193,Z6747,Z2193,Z2193⟩,⟨(R u116 Z3086 116),(R Z7262 u74 74),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨(R Z748 u13 13),Z5020,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R u96 Z1606 96),Z6094,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2338,(R Z6906 u74 74),Z2338,Z2338⟩,⟨Z3337,Z7382,Z3337,Z3337⟩⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5278,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1846,Z6258,Z1846,Z1846⟩,⟨(R u112 Z2484 112),Z7021,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3595,Z7605,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3661,Z7695,(R u65 Z67 65)⟩,⟨Z1148,Z5401,Z1148,Z1148⟩,⟨(R (R Z1923 u69 69) u117 117),Z6370,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u116 Z2665 116),Z7060,(R u116 Z2665 116),(R u116 Z2665 116)⟩⟩,⟨⟨(R u5 Z315 5),Z3881,Z7831,(R u5 Z315 5)⟩,⟨Z1351,Z5696,Z1351,Z1351⟩,⟨(R u112 Z2065 112),Z6596,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7179 u74 74),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z568,Z4869,Z568,Z568⟩,⟨(R u85 (R u77 Z1500 77) 85),(R Z5962 u74 74),(R u85 (R u77 Z1500 77) 85),(R u85 (R u77 Z1500 77) 85)⟩,⟨Z2236,Z6808,Z2236,Z2236⟩,⟨(R Z3155 u117 117),Z7310,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5098,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1652 96),Z6142,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2387 112),Z6949,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3433,Z7523,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z182,Z3733,Z7724,Z182⟩,⟨(R u32 Z1203 32),Z5498,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1955,Z6418,Z1955,Z1955⟩,⟨Z2749,Z7096,Z2749,Z2749⟩⟩,⟨⟨Z378,Z4460,Z378,Z378⟩,⟨Z1380,Z5774,Z1380,Z1380⟩,⟨Z2125,Z6646,Z2125,Z2125⟩,⟨Z2997,(R Z7214 u74 74),Z2997,Z2997⟩⟩,⟨⟨(R u77 Z648 77),Z4927,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R u32 Z1532 32),Z6020,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2273 112),Z6847,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3208,Z7331,Z3208,Z3208⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5158,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z6190 u74 74),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2429 112),Z6983,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3488,Z7547,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u5 Z249 5),Z3827,Z7751,(R u5 Z249 5)⟩,⟨(R u96 Z1244 96),Z5594,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1976,Z6506,Z1976,Z1976⟩,⟨(R u119 Z2822 119),Z7127,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z471,Z4744,Z471,Z471⟩,⟨Z1405,Z5814,Z1405,Z1405⟩,⟨Z2167,Z6730,Z2167,Z2167⟩,⟨Z3044,(R Z7246 u74 74),Z3044,Z3044⟩⟩,⟨⟨(R Z694 u13 13),Z4984,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R u32 Z1574 32),Z6064,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R Z2319 u13 13),(R Z6884 u74 74),(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7363,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u116 Z1024 116),Z5229,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R Z1812 u115 115),(R Z6226 u74 74),(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u112 Z2472 112),Z7004,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3530,Z7589,Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z291,Z3862,Z7789,Z291⟩,⟨(R Z1305 u81 81),Z5649,(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨(R u119 Z2019 119),Z6552,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u113 Z2921 113),Z7149,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4812,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1440 96),Z5864,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2203,(R Z6755 u74 74),Z2203,Z2203⟩,⟨Z3101,(R Z7267 u74 74),Z3101,Z3101⟩⟩,⟨⟨(R u77 Z764 77),Z5028,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨(R u32 Z1627 32),(R Z6104 u74 74),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2342,(R Z6910 u74 74),Z2342,Z2342⟩,⟨Z3352,Z7491,Z3352,Z3352⟩⟩,⟨⟨Z1115,Z5293,Z1115,Z1115⟩,⟨(R u116 Z1852 116),Z6266,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u113 Z2509 113),(R Z7039 u74 74),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3616,Z7611,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3675,Z7700,Z141⟩,⟨(R u119 Z1181 119),Z5436,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z1930,Z6382,Z1930,Z1930⟩,⟨(R u116 Z2669 116),Z7066,(R u116 Z2669 116),(R u116 Z2669 116)⟩⟩,⟨⟨Z346,Z4072,Z346,Z346⟩,⟨(R Z1357 u74 74),Z5700,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u112 Z2074 112),Z6610,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2973,(R Z7185 u74 74),Z2973,Z2973⟩⟩,⟨⟨Z590,Z4884,Z590,Z590⟩,⟨(R u85 (R u77 Z1506 77) 85),Z5974,(R u85 (R u77 Z1506 77) 85),(R u85 (R u77 Z1506 77) 85)⟩,⟨Z2240,Z6816,Z2240,Z2240⟩,⟨Z3163,Z7315,Z3163,Z3163⟩⟩,⟨⟨Z920,Z5118,Z920,Z920⟩,⟨(R u96 Z1656 96),Z6152,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2401,Z6954,Z2401,Z2401⟩,⟨Z3451,Z7529,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z186,Z3741,Z7731,Z186⟩,⟨(R u32 Z1215 32),Z5508,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1959,Z6424,Z1959,Z1959⟩,⟨(R (R Z2756 u50 50) u53 53),Z7100,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z392,Z4496,Z392,Z392⟩,⟨Z1389,Z5797,Z1389,Z1389⟩,⟨Z2134,Z6678,Z2134,Z2134⟩,⟨Z3005,(R Z7219 u74 74),Z3005,Z3005⟩⟩,⟨⟨(R u77 Z656 77),Z4940,(R u77 Z656 77),(R u77 Z656 77)⟩,⟨(R u96 Z1546 96),Z6028,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2280 112),Z6853,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3232 u55 55),Z7346,(R Z3232 u55 55),(R Z3232 u55 55)⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5164,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1755,(R Z6198 u74 74),Z1755,Z1755⟩,⟨(R u112 Z2433 112),Z6989,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3495,Z7564,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u5 Z256 5),Z3831,Z7761,(R u5 Z256 5)⟩,⟨Z1255,Z5618,Z1255,Z1255⟩,⟨(R Z2001 u55 55),Z6522,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R u119 (R (R Z2835 u115 115) u117 117) 119),Z7132,(R u119 (R (R Z2835 u115 115) u117 117) 119),(R u119 (R (R Z2835 u115 115) u117 117) 119)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4751,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨Z1409,Z5837,Z1409,Z1409⟩,⟨Z2183,Z6737,Z2183,Z2183⟩,⟨(R Z3050 u115 115),(R Z7250 u74 74),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R u77 Z706 77),Z4993,(R u77 Z706 77),(R u77 Z706 77)⟩,⟨(R u32 Z1582 32),Z6070,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2329,Z6890,Z2329,Z2329⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7369,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u116 Z1031 116),Z5241,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1818,Z6238,Z1818,Z1818⟩,⟨(R u112 Z2476 112),Z7009,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3555,Z7595,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3866,Z7796,(R Z295 u69 69)⟩,⟨Z1313,Z5661,Z1313,Z1313⟩,⟨(R u119 Z2023 119),Z6566,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R u113 Z2930 113),Z7155,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z545,Z4831,Z545,Z545⟩,⟨(R u96 Z1450 96),Z5870,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2209,Z6769,Z2209,Z2209⟩,⟨Z3115,(R Z7273 u74 74),Z3115,Z3115⟩⟩,⟨⟨Z775,Z5051,Z775,Z775⟩,⟨(R u32 Z1633 32),Z6116,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2352 48),(R Z6916 u74 74),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3394,Z7496,Z3394,Z3394⟩⟩,⟨⟨(R u85 Z1124 85),Z5342,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u116 Z1858 116),Z6284,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u116 (R u113 Z2550 113) 116),(R Z7044 u74 74),(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩,⟨Z3632,Z7617,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3697,Z7705,(R (R Z162 u2 2) u3 3)⟩,⟨(R u85 Z1188 85),Z5462,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z1936,Z6400,Z1936,Z1936⟩,⟨(R u116 (R Z2675 u115 115) 116),Z7085,(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z4268,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨Z1362,Z5720,Z1362,Z1362⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6623,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2982,(R Z7204 u74 74),Z2982,Z2982⟩⟩,⟨⟨Z611,Z4906,Z611,Z611⟩,⟨(R u85 Z1510 85),Z5992,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨(R u48 Z2248 48),Z6831,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3181,Z7321,Z3181,Z3181⟩⟩,⟨⟨Z926,Z5125,Z926,Z926⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6166,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2405 48),Z6962,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3456,Z7536,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3759,Z7736,(R Z190 u67 67)⟩,⟨(R u32 Z1221 32),Z5520,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1968,Z6444,Z1968,Z1968⟩,⟨Z2778,Z7106,Z2778,Z2778⟩⟩,⟨⟨Z404,Z4652,Z404,Z404⟩,⟨Z1396,Z5805,Z1396,Z1396⟩,⟨Z2145,Z6688,Z2145,Z2145⟩,⟨Z3009,(R Z7225 u74 74),Z3009,Z3009⟩⟩,⟨⟨(R u77 (R Z665 u69 69) 77),Z4953,(R u77 (R Z665 u69 69) 77),(R u77 (R Z665 u69 69) 77)⟩,⟨(R u96 Z1556 96),Z6038,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2287 112),Z6858,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u119 Z3251 119),Z7352,(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨Z991,Z5189,Z991,Z991⟩,⟨Z1761,(R Z6203 u74 74),Z1761,Z1761⟩,⟨(R u112 Z2437 112),Z6993,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3505,Z7579,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z263,Z3847,Z7773,Z263⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5625,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2007,Z6530,Z2007,Z2007⟩,⟨(R (R Z2861 u52 52) u55 55),Z7137,(R (R Z2861 u52 52) u55 55),(R (R Z2861 u52 52) u55 55)⟩⟩,⟨⟨Z512,Z4769,Z512,Z512⟩,⟨Z1413,Z5849,Z1413,Z1413⟩,⟨(R Z2187 u74 74),Z6741,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R Z3077 u52 52),(R Z7256 u74 74),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z741,Z5012,Z741,Z741⟩,⟨(R u96 Z1602 96),Z6076,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2333,Z6896,Z2333,Z2333⟩,⟨Z3328,Z7375,Z3328,Z3328⟩⟩,⟨⟨(R u85 Z1070 85),Z5252,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1825,Z6250,Z1825,Z1825⟩,⟨(R u112 Z2480 112),Z7015,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3564,Z7600,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z299,Z3871,Z7809,Z299⟩,⟨Z1322,Z5675,Z1322,Z1322⟩,⟨(R u48 Z2041 48),Z6572,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u113 Z2937 113),Z7165,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z554,Z4848,Z554,Z554⟩,⟨(R u96 Z1457 96),Z5918,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2224,Z6795,Z2224,Z2224⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7284 u74 74),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5056,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1644 96),Z6130,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2363 48),Z6922,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3412,Z7512,Z3412,Z3412⟩⟩,⟨⟨(R u85 Z1128 85),Z5349,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z1871,Z6292,Z1871,Z1871⟩,⟨(R u113 Z2554 113),(R Z7050 u74 74),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3639,Z7630,Z3639,Z3639⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39157 ok39157)
