import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s42863 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 3408153) (lf 1107996566926999572) (lf 2113540)) (node (lf 12416524453) (lf 9371765728147973521432) (lf 12416524453) (lf 12416524453)) (node (lf 118210990497927) (lf 8855401038958056620110) (lf 118210990497927) (lf 118210990497927)) (node (lf 1810593) (lf 8781280757807751200776) (lf 1810593) (lf 1810593))) (node (node (lf 9887797112474236461060) (lf 3424585) (lf 9076870025646728658970) (lf 9887797112474236461060)) (node (lf 96218744414351) (lf 9371873816738053865500) (lf 96218744414351) (lf 96218744414351)) (node (lf 61028197556239) (lf 765700456734605324) (lf 61028197556239) (lf 61028197556239)) (node (lf 140203907735787) (lf 945830695786921992) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 46731190509573) (lf 3342715) (lf 9076743931454231822374) (lf 46731190509573)) (node (lf 12416639143) (lf 9372026940224896368670) (lf 12416639143) (lf 12416639143)) (node (lf 134705007206611) (lf 1157533966220705818) (lf 134705007206611) (lf 134705007206611)) (node (lf 136905775538391) (lf 7453376395475658784780) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 10551960966121102983182) (lf 8043555114444149587984) (lf 9224471026222716846154) (lf 10551960966121102983182)) (node (lf 12685107357) (lf 8855401021365870575662) (lf 12685107357) (lf 12685107357)) (node (lf 138003676356763) (lf 93469293772842) (lf 138003676356763) (lf 138003676356763)) (node (lf 9445872513900345000124) (lf 891790798793261070) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1368199) (lf 3473695) (lf 6272631660065350516762) (lf 1368199)) (node (lf 129205167055019) (lf 7600770212876601507868) (lf 129205167055019) (lf 129205167055019)) (node (lf 13490512009) (lf 9371927891819419615318) (lf 13490512009) (lf 13490512009)) (node (lf 2023655) (lf 909801896485748744) (lf 2023655) (lf 2023655))) (node (node (lf 918828892453732493) (lf 3293523) (lf 7748398213060121411620) (lf 918828892453732493)) (node (lf 3288719377) (lf 8855211861385427648542) (lf 3288719377) (lf 3288719377)) (node (lf 131406606491847) (lf 141296773791758) (lf 131406606491847) (lf 131406606491847)) (node (lf 9372026984762365821102) (lf 6272532573176966791180) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1253401) (lf 6346364587667236257808) (lf 9076689890457726533674) (lf 1253401)) (node (lf 8120639529) (lf 8043564137036567134252) (lf 8120639529) (lf 8120639529)) (node (lf 135804116164807) (lf 1157516374705487908) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528440393817) (lf 1071933684510982156) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 270353) (lf 9150404794865009737744) (lf 9076897093423981297774) (lf 270353)) (node (lf 8523341855) (lf 9371864822732938641460) (lf 8523341855) (lf 8523341855)) (node (lf 8389369941) (lf 1157555959406379078) (lf 8389369941) (lf 8389369941)) (node (lf 9445881521099733975230) (lf 9076870019049658892302) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 110510650499207) (lf 3244331) (lf 9076545766473557393434) (lf 110510650499207)) (node (lf 59927477723149) (lf 9297933718055750565916) (lf 59927477723149) (lf 59927477723149)) (node (lf 129207314784459) (lf 725156514947497992) (lf 129207314784459) (lf 129207314784459)) (node (lf 136355549855944) (lf 6272631650169745866760) (lf 136355549855944) (lf 136355549855944))) (node (node (lf 113811198697611) (lf 3244397) (lf 9002920925262728740900) (lf 113811198697611)) (node (lf 16174686377) (lf 8855247890182446678046) (lf 16174686377) (lf 16174686377)) (node (lf 7583965257) (lf 141296774512654) (lf 7583965257) (lf 7583965257)) (node (lf 2023667) (lf 1098955282677137420) (lf 2023667) (lf 2023667))) (node (node (lf 1270064576834289691) (lf 7895909104260166680592) (lf 9003083058147849257002) (lf 1270064576834289691)) (node (lf 67624193450011) (lf 8043708252224643252268) (lf 67624193450011) (lf 67624193450011)) (node (lf 14564384981) (lf 1157559255659610148) (lf 14564384981) (lf 14564384981)) (node (lf 69827243499579) (lf 1098956382188765198) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 12081004709) (lf 7896134284241535614992) (lf 12081004709) (lf 12081004709)) (node (lf 96718788214909369626001440) (lf 9372062982216054931510) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8523604059) (lf 1071972170840522834) (lf 8523604059) (lf 8523604059)) (node (lf 3227907) (lf 891802890870751252) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11476787339) (lf 3522875) (lf 9224263834251578359834) (lf 11476787339)) (node (lf 26941189349391) (lf 7600896313666168111132) (lf 26941189349391) (lf 26941189349391)) (node (lf 59928551710733) (lf 141296371859464) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727060930605) (lf 765686710691774472) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 82208726765350394861289480) (lf 3252619) (lf 9224480012531250675748) (lf 82208726765350394861289480)) (node (lf 16443187381) (lf 7600977379558972555294) (lf 16443187381) (lf 16443187381)) (node (lf 185823505580115) (lf 141300532297748) (lf 185823505580115) (lf 185823505580115)) (node (lf 139104933028053) (lf 8781388846397831544844) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 33537051025421) (lf 9297870661063897497616) (lf 1126008766681940038) (lf 33537051025421)) (node (lf 16845856939) (lf 7600896323561772761134) (lf 16845856939) (lf 16845856939)) (node (lf 52232909840411) (lf 1157540564095877158) (lf 52232909840411) (lf 52232909840411)) (node (lf 9372081034554964132026) (lf 9002749776382260445198) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1384489) (lf 7526974227183351070744) (lf 1384489) (lf 1384489)) (node (lf 14295867593) (lf 9150566947541339553850) (lf 14295867593) (lf 14295867593)) (node (lf 14966972575) (lf 1157559260625666158) (lf 14966972575) (lf 14966972575)) (node (lf 3178765) (lf 93465736462356) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1409359877) (lf 3522841) (lf 1098993765584617492) (lf 1409359877)) (node (lf 32438747504683) (lf 9298077831044803428376) (lf 32438747504683) (lf 32438747504683)) (node (lf 1035945575462789254) (lf 8855419053356566134862) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 2105553) (lf 639585915219591176) (lf 2105553) (lf 2105553))) (node (node (lf 112709673787531) (lf 3195211) (lf 9224480007033692536858) (lf 112709673787531)) (node (lf 131403384971407) (lf 9150566931048665137180) (lf 131403384971407) (lf 131403384971407)) (node (lf 100949364644900102929432590) (lf 909815644810723340) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203907735727) (lf 9224317867551502254088) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 12282224793) (lf 3473789) (lf 1107976775717978150) (lf 12282224793)) (node (lf 16577454263) (lf 8855220874082240544808) (lf 16577454263) (lf 16577454263)) (node (lf 1098999269854716114) (lf 1157540563290570778) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 136905775308983) (lf 9002902897670079692812) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 10671579279) (lf 6862972500923845558288) (lf 1108000964973789266) (lf 10671579279)) (node (lf 16980091061) (lf 8855419035764380090414) (lf 16980091061) (lf 16980091061)) (node (lf 138003407790235) (lf 1157559256062263338) (lf 138003407790235) (lf 138003407790235)) (node (lf 69827243729007) (lf 7748542316153569624078) (lf 69827243729007) (lf 69827243729007)))) (node (node (node (lf 13745036271621) (lf 3162407) (lf 738675008532152346) (lf 13745036271621)) (node (lf 1053937981860438154) (lf 8855148809891132719132) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1646729) (lf 9372081016405773746266) (lf 1646729) (lf 1646729)) (node (lf 16040911047) (lf 1098953083653881864) (lf 16040911047) (lf 16040911047))) (node (node (lf 43433863553039) (lf 3391835) (lf 9076563786369625047076) (lf 43433863553039)) (node (lf 7583703085) (lf 6862972508620426952734) (lf 7583703085) (lf 7583703085)) (node (lf 8781650092566125297862) (lf 1157515273717448718) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13577380161132323012656) (lf 8781289767206029213708) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 10330573028833030774792) (lf 8043465042451602014224) (lf 8781559999676346351658) (lf 10330573028833030774792)) (node (lf 12416639129) (lf 9371765739143089799212) (lf 12416639129) (lf 12416639129)) (node (lf 14967038151) (lf 891802896977936420) (lf 14967038151) (lf 14967038151)) (node (lf 13872528070710259286072) (lf 9003083041655174840332) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 1319057) (lf 7822257235954015617040) (lf 1319057) (lf 1319057)) (node (lf 17114325179) (lf 8043618185729653817398) (lf 17114325179) (lf 17114325179)) (node (lf 8389369885) (lf 1157562556476244038) (lf 8389369885) (lf 8389369885)) (node (lf 1056895) (lf 738675003700232212) (lf 1056895) (lf 1056895)))) (node (node (node (lf 110512261177481) (lf 3375405) (lf 7748398207562563272730) (lf 110512261177481)) (node (lf 103915460059301) (lf 7527055294175667142684) (lf 103915460059301) (lf 103915460059301)) (node (lf 129206509461643) (lf 88519813005320) (lf 129206509461643) (lf 129206509461643)) (node (lf 136355549610152) (lf 738665112927502344) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 6420178585566483398790) (lf 3244399) (lf 8781596025174830497828) (lf 6420178585566483398790)) (node (lf 16308986037) (lf 9371765731446508404766) (lf 16308986037) (lf 16308986037)) (node (lf 14027448521) (lf 1157559254183215118) (lf 14027448521) (lf 14027448521)) (node (lf 2007157) (lf 6272586616372495335436) (lf 2007157) (lf 2007157))) (node (node (lf 120407194820747) (lf 6198817656675055681552) (lf 7748542346939895201862) (lf 120407194820747)) (node (lf 94905178124558541550600218) (lf 8855419034664868462636) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14564368585) (lf 1157560355171254308) (lf 14564368585) (lf 14564368585)) (node (lf 1702429936633724986) (lf 6125012664882062114830) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 1324087980348211239) (lf 9298086833846011674640) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1564833) (lf 8855355991966666555450) (lf 1564833) (lf 1564833)) (node (lf 6376054815) (lf 1108000967859552338) (lf 6376054815) (lf 6376054815)) (node (lf 3293443) (lf 1071946878649925652) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13624500363) (lf 3440961) (lf 9002920919765170602010) (lf 13624500363)) (node (lf 61026049810471) (lf 8855274910680699322396) (lf 61026049810471) (lf 61026049810471)) (node (lf 14832738507) (lf 1107974028146950152) (lf 14832738507) (lf 14832738507)) (node (lf 68726792233005) (lf 9224137723566407106568) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 82209907429036952849055752) (lf 3375481) (lf 9002776811174164250662) (lf 82209907429036952849055752)) (node (lf 134702591025317) (lf 8043708244528061857822) (lf 134702591025317) (lf 134702591025317)) (node (lf 119861130461395) (lf 130852689133588) (lf 119861130461395) (lf 119861130461395)) (node (lf 1135043461982863572) (lf 7748380185467472363532) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 85837127663781805736280076) (lf 6641584550441164013584) (lf 945866979670638666) (lf 85837127663781805736280076)) (node (lf 4094124085) (lf 9297996778346138517550) (lf 4094124085) (lf 4094124085)) (node (lf 67626072694811) (lf 1157555957258895398) (lf 67626072694811) (lf 67626072694811)) (node (lf 68727732084845) (lf 7453232281387094294542) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 31338833174537) (lf 6420178589958019465240) (lf 31338833174537) (lf 31338833174537)) (node (lf 1736904) (lf 9372026955618059157562) (lf 1736904) (lf 1736904)) (node (lf 778321) (lf 1157560360539963508) (lf 778321) (lf 778321)) (node (lf 3326221) (lf 1125993373518610452) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 2483200005) (lf 3293467) (lf 134148204101652) (lf 2483200005)) (node (lf 163831125213227) (lf 6198817663272125448220) (lf 163831125213227) (lf 163831125213227)) (node (lf 48933166964745) (lf 9150666037728258162766) (lf 48933166964745) (lf 48933166964745)) (node (lf 1990887) (lf 7748272096877392019464) (lf 1990887) (lf 1990887))) (node (node (lf 95118293082253) (lf 3342667) (lf 7748380198661611896868) (lf 95118293082253)) (node (lf 131404458745999) (lf 9372080982320913285148) (lf 131404458745999) (lf 131404458745999)) (node (lf 131405666967751) (lf 141296640294924) (lf 131405666967751) (lf 131405666967751)) (node (lf 131407411798191) (lf 1125974681821478920) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 12282224775) (lf 3383707) (lf 9076897053841562697766) (lf 12282224775)) (node (lf 12819292327) (lf 9371864816135868874792) (lf 12819292327) (lf 12819292327)) (node (lf 65426781003847) (lf 1157555956453589018) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204310192311) (lf 9002920912068589207564) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 122608365592731) (lf 7822203192758487072784) (lf 9224444009022999085138) (lf 122608365592731)) (node (lf 4228341807) (lf 9150666020136072118318) (lf 4228341807) (lf 4228341807)) (node (lf 9224371956933029609626) (lf 1157562554597195818) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 115457138711704186634616894) (lf 8781596013080202592270) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 40133852274697) (lf 3309863) (lf 9224110711864247484442) (lf 40133852274697)) (node (lf 26941055131685) (lf 6862945485923151052828) (lf 26941055131685) (lf 26941055131685)) (node (lf 1486237360290627659) (lf 88520216551438) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 15503777959) (lf 6125012661583527231496) (lf 15503777959) (lf 15503777959))) (node (node (lf 1216014783430656015) (lf 3408225) (lf 891802893421166628) (lf 1216014783430656015)) (node (lf 11879702701) (lf 8043564129339985739806) (lf 11879702701) (lf 11879702701)) (node (lf 8781650092566125265038) (lf 1157518572252381198) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16174948529) (lf 738667307118788620) (lf 16174948529) (lf 16174948529))) (node (node (lf 1269787) (lf 6198808649475800924176) (lf 945849387484594218) (lf 1269787)) (node (lf 16711622837) (lf 9297996777246626889772) (lf 16711622837) (lf 16711622837)) (node (lf 8120901719) (lf 1157536165915082788) (lf 8120901719) (lf 8120901719)) (node (lf 16712130745) (lf 9224470992137856385036) (lf 16712130745) (lf 16712130745))) (node (node (lf 3557105701) (lf 9371783738148436525072) (lf 3557105701) (lf 3557105701)) (node (lf 12819226783) (lf 7896134305132256542774) (lf 12819226783) (lf 12819226783)) (node (lf 14832853149) (lf 1071967772794011722) (lf 14832853149) (lf 14832853149)) (node (lf 2105599) (lf 945840589646282772) (lf 2105599) (lf 2105599)))) (node (node (node (lf 900812294115631238) (lf 3522863) (lf 9076563780872066908186) (lf 900812294115631238)) (node (lf 6936768500368374268044) (lf 8855220867485170778140) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1053955576194228362) (lf 747686057956655112) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 16846250187) (lf 9224110701968642834440) (lf 16846250187) (lf 16846250187))) (node (node (lf 7600842271574581174406) (lf 3342703) (lf 1071946878650515492) (lf 7600842271574581174406)) (node (lf 16241836212) (lf 7822257243650597011486) (lf 16241836212) (lf 16241836212)) (node (lf 16174948557) (lf 1157562552718147598) (lf 16174948557) (lf 16174948557)) (node (lf 8121131093) (lf 9002704739286475030540) (lf 8121131093) (lf 8121131093))) (node (node (lf 981871590655615114) (lf 6715326490739862650896) (lf 9224281872839343685702) (lf 981871590655615114)) (node (lf 103916399583387) (lf 9372080991117006307372) (lf 103916399583387) (lf 103916399583387)) (node (lf 14564270233) (lf 1157562554194542628) (lf 14564270233) (lf 14564270233)) (node (lf 139105067163867) (lf 9002704740385986658318) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 100617059377319) (lf 8855419019271705673744) (lf 100617059377319) (lf 100617059377319)) (node (lf 2105533) (lf 8855364999165921312826) (lf 2105533) (lf 2105533)) (node (lf 14967070935) (lf 134151224066156) (lf 14967070935) (lf 14967070935)) (node (lf 3416479) (lf 765703198936973332) (lf 3416479) (lf 3416479)))) (node (node (node (lf 24740152582149) (lf 3547567) (lf 9002956948562189631514) (lf 24740152582149)) (node (lf 61027123585039) (lf 7527172387765978988572) (lf 61027123585039) (lf 61027123585039)) (node (lf 990906280989769868) (lf 88520081440780) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 69826572574767) (lf 8781541966586139164680) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7674566190327676371080) (lf 3473785) (lf 8781541983078813581350) (lf 7674566190327676371080)) (node (lf 65424767508519) (lf 9371873817837565493278) (lf 65424767508519) (lf 65424767508519)) (node (lf 1744981) (lf 137449758998548) (lf 1744981) (lf 1744981)) (node (lf 2023543) (lf 7305676342096147333132) (lf 2023543) (lf 2023543))) (node (node (lf 990879889489084556) (lf 9150341744470226436112) (lf 1071967769371443274) (lf 990879889489084556)) (node (lf 4094074925) (lf 7822347324439237607470) (lf 4094074925) (lf 4094074925)) (node (lf 121510733439179) (lf 1125991177113255974) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727329366109) (lf 9002758783581515202574) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 101716168335525) (lf 8855148807692109463576) (lf 101716168335525) (lf 101716168335525)) (node (lf 1468220762757857351) (lf 8855365009061525962828) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 106390194915959185433296928) (lf 5239505895649074839560) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3375377) (lf 1071965570347876372) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 13355786375) (lf 3473693) (lf 1126030756914511892) (lf 13355786375)) (node (lf 129204361732267) (lf 6715326497336932417564) (lf 129204361732267) (lf 129204361732267)) (node (lf 1646791) (lf 9372081009808703979598) (lf 1646791) (lf 1646791)) (node (lf 892965) (lf 738665108095533064) (lf 892965) (lf 892965))) (node (node (lf 918820095555379338) (lf 3457359) (lf 9076545771971115532324) (lf 918820095555379338)) (node (lf 8781505959783715651726) (lf 6420241643651337650206) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 113813078204559) (lf 1107974028415385612) (lf 113813078204559) (lf 113813078204559)) (node (lf 140203773255855) (lf 9224479997138087886856) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 117658348617862) (lf 3539327) (lf 7748524317148222898218) (lf 117658348617862)) (node (lf 8120639543) (lf 6862972516317008347180) (lf 8120639543) (lf 8120639543)) (node (lf 16577667287) (lf 1157560354500165658) (lf 16577667287) (lf 16577667287)) (node (lf 9150697582724241866934) (lf 8781596011980690964492) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1318945) (lf 9150368766067990708240) (lf 1108016358136594540) (lf 1318945)) (node (lf 4228309023) (lf 9372062977818008420398) (lf 4228309023) (lf 4228309023)) (node (lf 6241869901) (lf 1157540566243360838) (lf 6241869901) (lf 6241869901)) (node (lf 140204310388959) (lf 1098956382189486094) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 9740205143287027277828) (lf 3457321) (lf 7748380193164053757978) (lf 9740205143287027277828)) (node (lf 59926403964941) (lf 6862963500321660567580) (lf 59926403964941) (lf 59926403964941)) (node (lf 181425459019851) (lf 93469293944874) (lf 181425459019851) (lf 181425459019851)) (node (lf 16712081609) (lf 693629116653715464) (lf 16712081609) (lf 16712081609))) (node (node (lf 96216999387271) (lf 3514795) (lf 9224263839749136498724) (lf 96216999387271)) (node (lf 11879686313) (lf 9371729702649489375262) (lf 11879686313) (lf 11879686313)) (node (lf 7583965263) (lf 1157536164438687758) (lf 7583965263) (lf 7583965263)) (node (lf 16443662547) (lf 909804095509004300) (lf 16443662547) (lf 16443662547))) (node (node (lf 50031738740763) (lf 6862891436130552741904) (lf 1071950177185398826) (lf 50031738740763)) (node (lf 67624059232299) (lf 8043699245025388494892) (lf 67624059232299) (lf 67624059232299)) (node (lf 5973385241) (lf 1071946878649925665) (lf 5973385241) (lf 5973385241)) (node (lf 2056315) (lf 891790796242714638) (lf 2056315) (lf 2056315))) (node (node (lf 99517413531813) (lf 7896125277042280857616) (lf 99517413531813) (lf 99517413531813)) (node (lf 516153) (lf 9371900852629469298742) (lf 516153) (lf 516153)) (node (lf 16980353229) (lf 1157560357721391178) (lf 16980353229) (lf 16980353229)) (node (lf 3162371) (lf 1107970178647539732) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10403029131) (lf 3522871) (lf 891797395863027738) (lf 10403029131)) (node (lf 846771849111306380) (lf 6863008536317934354460) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 59928820162635) (lf 1157533965012746248) (lf 59928820162635) (lf 59928820162635)) (node (lf 8389533805) (lf 9224119709167897591816) (lf 8389533805) (lf 8389533805))) (node (node (lf 26939175854093) (lf 3482023) (lf 9076870031144286797860) (lf 26939175854093)) (node (lf 64324987297813) (lf 9150422816960100646942) (lf 64324987297813) (lf 64324987297813)) (node (lf 16174948497) (lf 141298384551956) (lf 16174948497) (lf 16174948497)) (node (lf 68727329169461) (lf 7305649320498383061004) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1286173) (lf 7895918111459421437968) (lf 9224317901636362715206) (lf 1286173)) (node (lf 16845889723) (lf 7896026214343152943150) (lf 16845889723) (lf 16845889723)) (node (lf 67626206978075) (lf 1157533967026012198) (lf 67626206978075) (lf 67626206978075)) (node (lf 138004481663163) (lf 7453223274187839537166) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 1035927981531660455) (lf 9372080975723843518480) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1450145) (lf 8043744288718243676218) (lf 1450145) (lf 1450145)) (node (lf 14967038159) (lf 137449758998636) (lf 14967038159) (lf 14967038159)) (node (lf 3547567) (lf 1125991174495322132) (lf 3547567) (lf 3547567)))) (node (node (node (lf 42334217707533) (lf 3260743) (lf 1098962979259252762) (lf 42334217707533)) (node (lf 131403519221931) (lf 9298077833243826683932) (lf 131403519221931) (lf 131403519221931)) (node (lf 44535523106831) (lf 738678858970333196) (lf 44535523106831) (lf 44535523106831)) (node (lf 1648386740367253550) (lf 909801898767892488) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 15944596496389) (lf 3219847) (lf 9002920926362240368678) (lf 15944596496389)) (node (lf 11437512784544570728486) (lf 9150566932148176764958) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 102762974726248130400632852) (lf 1157516374034399258) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 69826975031351) (lf 8781415867995595816972) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1302559) (lf 7379472327789397770256) (lf 9003083075740035301450) (lf 1302559)) (node (lf 8389107757) (lf 9150512897748741242926) (lf 8389107757) (lf 8389107757)) (node (lf 138003676356819) (lf 909820594022334506) (lf 138003676356819) (lf 138003676356819)) (node (lf 114852675792886373586534460) (lf 9002776797980024717326) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12416524455) (lf 7527046284777389129752) (lf 12416524455) (lf 12416524455)) (node (lf 179226167328839) (lf 9372026965513663807564) (lf 179226167328839) (lf 179226167328839)) (node (lf 2105567) (lf 6272523563778688778248) (lf 2105567) (lf 2105567)) (node (lf 3490065) (lf 945866977925742612) (lf 3490065) (lf 3490065)))))) (node (node (node (node (node (lf 1138823) (lf 3424537) (lf 1126010965704917012) (lf 1138823)) (node (lf 11342749833) (lf 7527109335172172431384) (lf 11342749833) (lf 11342749833)) (node (lf 1035945575865450695) (lf 9150548944137946316878) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1777873) (lf 9002641686692668473352) (lf 1777873) (lf 1777873))) (node (node (lf 9887797121270329483268) (lf 3457353) (lf 9224443978236673507354) (lf 9887797121270329483268)) (node (lf 131403384971431) (lf 8043735265026314502172) (lf 131403384971431) (lf 131403384971431)) (node (lf 61029271330887) (lf 1157518572118163468) (lf 61029271330887) (lf 61029271330887)) (node (lf 132507192090799) (lf 8781596009781667708936) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10182836931263069331460) (lf 3375485) (lf 9224317884044176670758) (lf 10182836931263069331460)) (node (lf 135802102669479) (lf 9298275992726942973982) (lf 135802102669479) (lf 135802102669479)) (node (lf 16443416787) (lf 909815645750247450) (lf 16443416787) (lf 16443416787)) (node (lf 140204444672231) (lf 7748524300655548481548) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 10551960982613844549658) (lf 9297933711458680799248) (lf 9224480033421971603530) (lf 10551960982613844549658)) (node (lf 16980091067) (lf 9150548926545760272430) (lf 16980091067) (lf 16980091067)) (node (lf 138003407855819) (lf 141298653560874) (lf 138003407855819) (lf 138003407855819)) (node (lf 1153060609606779068) (lf 8781541969884674048014) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 1630343) (lf 3490079) (lf 7305649328194964455450) (lf 1630343)) (node (lf 129205167022219) (lf 7822131141761518780444) (lf 129205167022219) (lf 129205167022219)) (node (lf 1712329) (lf 9372026971011221946454) (lf 1712329) (lf 1712329)) (node (lf 1892551) (lf 945830694041583624) (lf 1892551) (lf 1892551))) (node (node (lf 1171471) (lf 3342675) (lf 765702103854563364) (lf 1171471)) (node (lf 7583703087) (lf 9297933719155262193694) (lf 7583703087) (lf 7583703087)) (node (lf 122609439662223) (lf 725164211931660302) (lf 122609439662223) (lf 122609439662223)) (node (lf 9372026984762097385646) (lf 7305550241306580729868) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 31337759285257) (lf 6420151563962208682000) (lf 9224263843047671382058) (lf 31337759285257)) (node (lf 8120639513) (lf 8855220876281263800364) (lf 8120639513) (lf 8120639513)) (node (lf 14430134471) (lf 765702107411333156) (lf 14430134471) (lf 14430134471)) (node (lf 66528440393785) (lf 1098955282677858316) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1319071) (lf 9371765723749927010320) (lf 9224480056511715786868) (lf 1319071)) (node (lf 12819325111) (lf 9298122882434240004148) (lf 12819325111) (lf 12819325111)) (node (lf 6241820701) (lf 1157559257941311558) (lf 6241820701) (lf 6241820701)) (node (lf 9445881521099197104318) (lf 9224443971639603740686) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 110512261111943) (lf 3260715) (lf 9224119719063502241818) (lf 110512261111943)) (node (lf 90673421238059478307602444) (lf 9371720694350722990108) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 120410282221707) (lf 1157502079175065608) (lf 120410282221707) (lf 120410282221707)) (node (lf 136355549855912) (lf 7305649318299359805448) (lf 136355549855912) (lf 136355549855912))) (node (node (lf 113810124955783) (lf 3309933) (lf 9076707901557701165092) (lf 113810124955783)) (node (lf 16174686353) (lf 8043600158137004769310) (lf 16174686353) (lf 16174686353)) (node (lf 5436416017) (lf 1071945231530573838) (lf 5436416017) (lf 5436416017)) (node (lf 16846315731) (lf 1107962482066096140) (lf 16846315731) (lf 16846315731))) (node (node (lf 120407060603019) (lf 8043483056850111528976) (lf 9076870034442821681194) (lf 120407060603019)) (node (lf 67623924883483) (lf 8855364991469339918380) (lf 67623924883483) (lf 67623924883483)) (node (lf 14564384969) (lf 1107975676205760545) (lf 14564384969) (lf 14564384969)) (node (lf 1702429936701104218) (lf 1107963581577723918) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 1368103) (lf 8043708236831480463376) (lf 1368103) (lf 1368103)) (node (lf 1564861) (lf 9372080996614564446262) (lf 1564861) (lf 1564861)) (node (lf 6376087583) (lf 1157555960211685458) (lf 6376087583) (lf 6376087583)) (node (lf 3252619) (lf 909817289648668692) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13624270987) (lf 3350935) (lf 7748542322750639390746) (lf 13624270987)) (node (lf 26941189316623) (lf 7822257242551085383708) (lf 26941189316623) (lf 26941189316623)) (node (lf 12249052440094493458444) (lf 1071945231127920648) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 62129722466349) (lf 8781415865796572561416) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 82209907356971112272592904) (lf 3277175) (lf 7305676356389798494246) (lf 82209907356971112272592904)) (node (lf 12685058213) (lf 8855355976573503766558) (lf 12685058213) (lf 12685058213)) (node (lf 185823505596499) (lf 111061479538708) (lf 185823505596499) (lf 185823505596499)) (node (lf 139104933028021) (lf 9002749775282748817420) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 33537050976269) (lf 9371657637358869921808) (lf 9003083073541012045894) (lf 33537050976269)) (node (lf 16845856923) (lf 7896044228741662457902) (lf 16845856923) (lf 16845856923)) (node (lf 67626341195803) (lf 91270270517286) (lf 67626341195803) (lf 67626341195803)) (node (lf 9298289549712696230074) (lf 9076536752677232869390) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 31338833174565) (lf 8043483061248158040088) (lf 31338833174565) (lf 31338833174565)) (node (lf 14228750536) (lf 9298140900131284402234) (lf 14228750536) (lf 14228750536)) (node (lf 17114587295) (lf 1108016361022341230) (lf 17114587295) (lf 17114587295)) (node (lf 3195149) (lf 1071950177184858132) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 2483101701) (lf 3162395) (lf 1108000964973576212) (lf 2483101701)) (node (lf 1342104577880981547) (lf 9371864807339775852568) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1035945575865442438) (lf 9150566958536455831630) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1712289) (lf 6051171642093026263048) (lf 1712289) (lf 1712289))) (node (node (lf 95118293049483) (lf 3244363) (lf 6272640672762163413028) (lf 95118293049483)) (node (lf 105015105872015) (lf 9298140883638609985564) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912858300615) (lf 1157536164304470028) (lf 114912858300615) (lf 114912858300615)) (node (lf 132507191861423) (lf 1071931485487726600) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 14429708441) (lf 3506557) (lf 1125991174495895590) (lf 14429708441)) (node (lf 1499303) (lf 9371729708147047514152) (lf 1499303) (lf 1499303)) (node (lf 1761367) (lf 88521021685786) (lf 1761367) (lf 1761367)) (node (lf 140204310421719) (lf 9076689873965052117004) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 12819095707) (lf 7379481334988652527632) (lf 1126015363751706706) (lf 12819095707)) (node (lf 12684992669) (lf 9150566940944269787182) (lf 12684992669) (lf 12684992669)) (node (lf 9224371956933029675210) (lf 1107978977626996778) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 69827243728959) (lf 909805197302775822) (lf 69827243728959) (lf 69827243728959)))) (node (node (node (lf 40133315338245) (lf 3211559) (lf 8781388854094412939290) (lf 40133315338245)) (node (lf 1053944578930204810) (lf 9150296715071022415900) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 14027399305) (lf 9372063014101892137072) (lf 14027399305) (lf 14027399305)) (node (lf 16040911015) (lf 1107960283042840584) (lf 16040911015) (lf 16040911015))) (node (node (lf 43433863667727) (lf 3539291) (lf 9224137738959569895460) (lf 43433863667727)) (node (lf 3288670225) (lf 7379481342685233922078) (lf 3288670225) (lf 3288670225)) (node (lf 8191291231262545068174) (lf 747686058359308302) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13577380161132188794928) (lf 9002650696090946486284) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 84628054252200188107194376) (lf 9297843639466133225488) (lf 9002920928561263624234) (lf 84628054252200188107194376)) (node (lf 16711622839) (lf 7527109346167288709164) (lf 16711622839) (lf 16711622839)) (node (lf 16577716439) (lf 891802894830452772) (lf 16577716439) (lf 16577716439)) (node (lf 13872528070710125068344) (lf 9076870017950147264524) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 1351717) (lf 7896044212248988041232) (lf 1351717) (lf 1351717)) (node (lf 12819292335) (lf 9371846809433940754486) (lf 12819292335) (lf 12819292335)) (node (lf 14832853205) (lf 945866983227408458) (lf 14832853205) (lf 14832853205)) (node (lf 1056893) (lf 765696601867108372) (lf 1056893) (lf 1056893)))) (node (node (node (lf 110512261243017) (lf 3391789) (lf 765696606296424474) (lf 110512261243017)) (node (lf 95119232770189) (lf 7600842270470639566876) (lf 95119232770189) (lf 95119232770189)) (node (lf 129207314768011) (lf 141296371138568) (lf 129207314768011) (lf 129207314768011)) (node (lf 16846282987) (lf 8781388844198808289288) (lf 16846282987) (lf 16846282987))) (node (node (lf 7600770206283894702214) (lf 3260783) (lf 9002956954059747770404) (lf 7600770206283894702214)) (node (lf 16308986039) (lf 7379535385880762466334) (lf 16308986039) (lf 16308986039)) (node (lf 16174948559) (lf 1107974028549603342) (lf 16174948559) (lf 16174948559)) (node (lf 8389599349) (lf 7305604284502109274124) (lf 8389599349) (lf 8389599349))) (node (node (lf 120409073901723) (lf 6346391609265000529936) (lf 909835983628353606) (lf 120409073901723)) (node (lf 12685107371) (lf 9298140892434703007788) (lf 12685107371) (lf 12685107371)) (node (lf 16711885013) (lf 1125990074983677985) (lf 16711885013) (lf 16711885013)) (node (lf 140204713140467) (lf 7305604285601620901902) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 161631296618535) (lf 9371873810140984098832) (lf 161631296618535) (lf 161631296618535)) (node (lf 2105535) (lf 9298077849736501100602) (lf 2105535) (lf 2105535)) (node (lf 8523604047) (lf 1157560358258262098) (lf 8523604047) (lf 8523604047)) (node (lf 3318163) (lf 1098968476816801812) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7453250302387237781643) (lf 3473729) (lf 9076707896060143026202) (lf 7453250302387237781643)) (node (lf 61026049810447) (lf 9150422815860589019164) (lf 61026049810447) (lf 61026049810447)) (node (lf 13758980237) (lf 1125988426656464904) (lf 13758980237) (lf 13758980237)) (node (lf 13429788193594314162220) (lf 7453376393276635529224) (lf 13429788193594314162220) (lf 13429788193594314162220))) (node (node (lf 79724190736521) (lf 3408249) (lf 9224137740059081523238) (lf 79724190736521)) (node (lf 134702859460773) (lf 8855364983772758523934) (lf 134702859460773) (lf 134702859460773)) (node (lf 133055269994707) (lf 141303216979988) (lf 133055269994707) (lf 133055269994707)) (node (lf 1135043461982863540) (lf 747674511205515276) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 85837127663781805736230924) (lf 6862945479326081286160) (lf 8781596046065551425610) (lf 85837127663781805736230924)) (node (lf 4094124077) (lf 9371783754641110941742) (lf 4094124077) (lf 4094124077)) (node (lf 67626072629275) (lf 1157559255793827878) (lf 67626072629275) (lf 67626072629275)) (node (lf 68727732084829) (lf 7748380186566983991310) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 10920724719606218145800) (lf 6862900447727854010392) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1736908) (lf 9372026963314640552008) (lf 1736908) (lf 1736908)) (node (lf 761945) (lf 1157562559563251828) (lf 761945) (lf 761945)) (node (lf 3211535) (lf 909835981346619412) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 9597689991) (lf 3375389) (lf 135247849947156) (lf 9597689991)) (node (lf 163831125229611) (lf 6346391615862070296604) (lf 163831125229611) (lf 163831125229611)) (node (lf 1477229061658451976) (lf 9298239990318203011150) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 1990891) (lf 639585921125171208) (lf 1990891) (lf 1990891))) (node (node (lf 112711552868493) (lf 3391821) (lf 747687705345048612) (lf 112711552868493)) (node (lf 7010555477762724118670) (lf 6862945487022662680606) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912858267791) (lf 1071945231396356108) (lf 114912858267791) (lf 114912858267791)) (node (lf 140203773452495) (lf 9003083039456151584776) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14429905055) (lf 3441023) (lf 9224471006431507546150) (lf 14429905055)) (node (lf 135802505322663) (lf 9371873823335123632168) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311441748167) (lf 1098966830100152346) (lf 119311441748167) (lf 119311441748167)) (node (lf 9372063017957968363734) (lf 9076707888363561631756) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 12819095695) (lf 7895990169053459496976) (lf 9076897078030818508882) (lf 12819095695)) (node (lf 4228341791) (lf 9298239972726016966702) (lf 4228341791) (lf 4228341791)) (node (lf 9224362949183415074970) (lf 909835987185123398) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 115457138711704186097745982) (lf 9002956941965119864846) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 40134926016521) (lf 3326247) (lf 6272640667264605274138) (lf 40134926016521)) (node (lf 33538124898341) (lf 8043537106642709839900) (lf 33538124898341) (lf 33538124898341)) (node (lf 1486237360290627659) (lf 10805583892) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16175128777) (lf 7305604282303086018568) (lf 16175128777) (lf 16175128777))) (node (node (lf 1216014783430770703) (lf 3440993) (lf 8781541981979301953572) (lf 1216014783430770703)) (node (lf 11879702697) (lf 8855220868584682405918) (lf 11879702697) (lf 11879702697)) (node (lf 8781650092016033906830) (lf 891801246435426318) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1153054011731607728) (lf 747674506507747340) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 32437673631771) (lf 6346382602065745772560) (lf 8781596028473365381162) (lf 32437673631771)) (node (lf 12416524441) (lf 9371783753541599313964) (lf 12416524441) (lf 12416524441)) (node (lf 5973401625) (lf 945846092506480676) (lf 5973401625) (lf 5973401625)) (node (lf 16712114393) (lf 693632409685622798) (lf 16712114393) (lf 16712114393))) (node (node (lf 2751766533) (lf 7527172381168909221904) (lf 2751766533) (lf 2751766533)) (node (lf 17114325167) (lf 9150512902146787754038) (lf 17114325167) (lf 17114325167)) (node (lf 14832804045) (lf 1157555959674814538) (lf 14832804045) (lf 14832804045)) (node (lf 2105597) (lf 84669643309076) (lf 2105597) (lf 2105597)))) (node (node (node (lf 900812294652502150) (lf 3391797) (lf 9224137733462011756570) (lf 900812294652502150)) (node (lf 846773498580123812) (lf 9371729701549977747484) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1053962173263995018) (lf 1157516372826439688) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 16846250155) (lf 7748380183268449107976) (lf 16846250155) (lf 16846250155))) (node (node (lf 7600842271574514024582) (lf 3408241) (lf 1107975676206350372) (lf 7600842271574514024582)) (node (lf 16241868980) (lf 7896044219945569435678) (lf 16241868980) (lf 16241868980)) (node (lf 14027432081) (lf 88521021014036) (lf 14027432081) (lf 14027432081)) (node (lf 8121131061) (lf 9076491715581447454732) (lf 8121131061) (lf 8121131061))) (node (node (lf 981886983952629915) (lf 6862900443329807499280) (lf 945864780647383110) (lf 981886983952629915)) (node (lf 138001394393243) (lf 7600869301964008489006) (lf 138001394393243) (lf 138001394393243)) (node (lf 16711884953) (lf 765703206922960934) (lf 16711884953) (lf 16711884953)) (node (lf 140204578791611) (lf 6125057700878335901710) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 96218610196615) (lf 9298140877041540218896) (lf 96218610196615) (lf 96218610196615)) (node (lf 1515697) (lf 9298086856935755857978) (lf 1515697) (lf 1515697)) (node (lf 14967070927) (lf 141303619682412) (lf 14967070927) (lf 14967070927)) (node (lf 3449251) (lf 945847186716147732) (lf 3449251) (lf 3449251)))) (node (node (node (lf 42332338626565) (lf 3162439) (lf 9076743924857162055706) (lf 42332338626565)) (node (lf 91277957943850287122137102) (lf 8043681221830785957916) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1695823) (lf 141296639574028) (lf 1695823) (lf 1695823)) (node (lf 62129856700463) (lf 9002902895471056437256) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 7674638256168252850316) (lf 3506553) (lf 9002902911963730853926) (lf 7674638256168252850316)) (node (lf 65425170161703) (lf 8043735266125826129950) (lf 65425170161703) (lf 65425170161703)) (node (lf 48933972369429) (lf 738678859909857306) (lf 48933972369429) (lf 48933972369429)) (node (lf 69827109511255) (lf 7453250294686092181516) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 990895282853224602) (lf 9297915697060171284496) (lf 1098989367538319434) (lf 990895282853224602)) (node (lf 4094074909) (lf 7896134300734210031662) (lf 4094074909) (lf 4094074909)) (node (lf 138003542139091) (lf 1157562554328760358) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727329366077) (lf 7305676343195658960910) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 92919941079177) (lf 9297870665461944008728) (lf 92919941079177) (lf 92919941079177)) (node (lf 1468220762757857351) (lf 9298086866831360507980) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1827037) (lf 630578715964833800) (lf 1827037) (lf 1827037)) (node (lf 3408145) (lf 1098987168514752532) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1171591) (lf 3490077) (lf 1126034055449444372) (lf 1171591)) (node (lf 102815948431499) (lf 6862900449926877265948) (lf 102815948431499) (lf 102815948431499)) (node (lf 13490512009) (lf 9372026969911710318676) (lf 13490512009) (lf 13490512009)) (node (lf 958501) (lf 747672307484491784) (lf 958501) (lf 958501))) (node (node (lf 918828891648401546) (lf 3195219) (lf 9224119724561060380708) (lf 918828891648401546)) (node (lf 8781505959783715618958) (lf 6862963501421172195358) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 131406606491851) (lf 1125988426924900364) (lf 131406606491851) (lf 131406606491851)) (node (lf 9372026984762366017742) (lf 639588114242846732) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 117659959279768) (lf 5756068777307456864272) (lf 891806191956049962) (lf 117659959279768)) (node (lf 3825639449) (lf 7527055302971760164908) (lf 3825639449) (lf 3825639449)) (node (lf 122609976631495) (lf 1125988427864424474) (lf 122609976631495) (lf 122609976631495)) (node (lf 9372063017957162926262) (lf 9002956940865608237068) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 270367) (lf 9297942718657935556624) (lf 1108019656671527020) (lf 270367)) (node (lf 8523341879) (lf 9372080992216517935150) (lf 8523341879) (lf 8523341879)) (node (lf 8389369947) (lf 108862456561734) (lf 8389369947) (lf 8389369947)) (node (lf 140203773386943) (lf 1107963581578444814) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 9740205152083120300036) (lf 3506473) (lf 747682207786909722) (lf 9740205152083120300036)) (node (lf 26941055082509) (lf 7379472334386467536924) (lf 26941055082509) (lf 26941055082509)) (node (lf 120410416455883) (lf 17247862817) (lf 120410416455883) (lf 120410416455883)) (node (lf 16712081577) (lf 9002704737087451774984) (lf 16712081577) (lf 16712081577))) (node (node (lf 113809185431687) (lf 3539297) (lf 7748542328248197529636) (lf 113809185431687)) (node (lf 11879686289) (lf 6862999530218191224862) (lf 11879686289) (lf 11879686289)) (node (lf 5436465169) (lf 945844441963970574) (lf 5436465169) (lf 5436465169)) (node (lf 2007283) (lf 945832893064839180) (lf 2007283) (lf 2007283))) (node (node (lf 1270046982769180699) (lf 7379400270195359711248) (lf 1098971775352274986) (lf 1270046982769180699)) (node (lf 67624059232283) (lf 8855355984270085161004) (lf 67624059232283) (lf 67624059232283)) (node (lf 8120901705) (lf 1071946882073083940) (lf 8120901705) (lf 8120901705)) (node (lf 69827377979483) (lf 909805195020632078) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 98967590600869) (lf 8043699229632225706000) (lf 98967590600869) (lf 98967590600869)) (node (lf 516145) (lf 9371909859828724056118) (lf 516145) (lf 516145)) (node (lf 14832738461) (lf 1126010968322555978) (lf 14832738461) (lf 14832738461)) (node (lf 3187075) (lf 1125984577425457172) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11476770955) (lf 3359035) (lf 8781541976481743814682) (lf 11476770955)) (node (lf 846773498580074636) (lf 9371765730346996776988) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 44535388921869) (lf 909815644542287880) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584194637) (lf 7305676339897124077576) (lf 7584194637) (lf 7584194637))) (node (node (lf 26939175854089) (lf 3506545) (lf 9224443983734231646244) (lf 26939175854089)) (node (lf 11363716799950966136868) (lf 9297996769550045495326) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1728595) (lf 93469293232148) (lf 1728595) (lf 1728595)) (node (lf 136905641320629) (lf 7453223273088327909388) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 15944730714125) (lf 8043492064049366286352) (lf 1071965570348187718) (lf 15944730714125)) (node (lf 105015911211163) (lf 9150404811357684154414) (lf 105015911211163) (lf 105015911211163)) (node (lf 52232909905995) (lf 909818394999078950) (lf 52232909905995) (lf 52232909905995)) (node (lf 9372081034555501134042) (lf 7748371179367729233934) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 1035923583082487942) (lf 5829873772398985314328) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 2105521) (lf 9298122885732774887482) (lf 2105521) (lf 2105521)) (node (lf 17114587351) (lf 137447611514988) (lf 17114587351) (lf 17114587351)) (node (lf 3383707) (lf 891806189405683732) (lf 3383707) (lf 3383707)))) (node (node (node (lf 42333143932933) (lf 3293511) (lf 1107970178648211482) (lf 42333143932933)) (node (lf 97318524477583) (lf 9371864809538799108124) (lf 97318524477583) (lf 97318524477583)) (node (lf 52232104534087) (lf 1157515273583230988) (lf 52232104534087) (lf 52232104534087)) (node (lf 1648379043718479918) (lf 9002920909869565952008) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 29139004497941) (lf 3244411) (lf 945847188461338662) (lf 29139004497941)) (node (lf 12416639143) (lf 9298140884738121613342) (lf 12416639143) (lf 12416639143)) (node (lf 12544308438262711230484) (lf 765700457674129434) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 1684415537923153974) (lf 9002776796880513089548) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 34636696870927) (lf 7527046280379342618640) (lf 9076870052035007725642) (lf 34636696870927)) (node (lf 8389107741) (lf 9298086850338686091310) (lf 8389107741) (lf 8389107741)) (node (lf 122610245066907) (lf 1157536166317735978) (lf 122610245066907) (lf 122610245066907)) (node (lf 139105067245757) (lf 9076563774274997141518) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 11342766217) (lf 7895981166252251250712) (lf 11342766217) (lf 11342766217)) (node (lf 118211393167559) (lf 9372062994310682837068) (lf 118211393167559) (lf 118211393167559)) (node (lf 1826977) (lf 7453115184498247565320) (lf 1826977) (lf 1826977)) (node (lf 3522833) (lf 111057922768916) (lf 3522833) (lf 3522833)))))) (node (node (node (node (node (lf 1130630) (lf 3473689) (lf 115455969345556) (lf 1130630)) (node (lf 6789194545579406164104) (lf 8043618169236979400728) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 963883583378350214) (lf 9298122896727891165262) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 2105561) (lf 9076428662987640897544) (lf 2105561) (lf 2105561))) (node (node (lf 9887797121271134789636) (lf 3539273) (lf 9076897047244492931098) (lf 9887797121271134789636)) (node (lf 105015105904783) (lf 8043744272225569259548) (lf 105015105904783) (lf 105015105904783)) (node (lf 61028197523471) (lf 891801246301208588) (lf 61028197523471) (lf 61028197523471)) (node (lf 140203907735783) (lf 9002956938666584981512) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10182981046451145187332) (lf 3391869) (lf 1071947978162143270) (lf 10182981046451145187332)) (node (lf 12819292327) (lf 9372080983420424912926) (lf 12819292327) (lf 12819292327)) (node (lf 16443449557) (lf 1157536165243994138) (lf 16443449557) (lf 16443449557)) (node (lf 140204444672215) (lf 891789699281633292) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 86441664369572614550798350) (lf 9371720687753653223440) (lf 1071972167417954386) (lf 86441664369572614550798350)) (node (lf 12685058221) (lf 9298122879135705120814) (lf 12685058221) (lf 12685058221)) (node (lf 120410684874907) (lf 1071950180607967274) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153060609204125884) (lf 9002902898769591320590) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 13356032135) (lf 3178789) (lf 7453223280784909303834) (lf 13356032135)) (node (lf 837765199746654346) (lf 7895918118056491204636) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1777865) (lf 9298239996915272777818) (lf 1777865) (lf 1777865)) (node (lf 1892519) (lf 74774038609928) (lf 1892519) (lf 1892519))) (node (node (lf 25840603766799) (lf 3391829) (lf 8781415881189735350308) (lf 25840603766799)) (node (lf 3288703017) (lf 9371720695450234617886) (lf 3288703017) (lf 3288703017)) (node (lf 131405532684431) (lf 1157509776159227918) (lf 131405532684431) (lf 131405532684431)) (node (lf 9372022478413690945710) (lf 7748272099076415275020) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 48929945329673) (lf 6862873421732043227152) (lf 7748542331546732412970) (lf 48929945329673)) (node (lf 12416639157) (lf 9297942734051098345516) (lf 12416639157) (lf 12416639157)) (node (lf 16577650899) (lf 1157518573728776228) (lf 16577650899) (lf 16577650899)) (node (lf 13872528070710259515448) (lf 1107962482066817036) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1319069) (lf 7527109330774125920272) (lf 1319069) (lf 1319069)) (node (lf 12819325103) (lf 9372026952319524274228) (lf 12819325103) (lf 12819325103)) (node (lf 8389369933) (lf 1157560357452955718) (lf 8389369933) (lf 8389369933)) (node (lf 9445881518900173848766) (lf 9224470993237368012814) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 92919001391241) (lf 3309867) (lf 7305676349792728727578) (lf 92919001391241)) (node (lf 97318390292645) (lf 6715398554930970476572) (lf 97318390292645) (lf 97318390292645)) (node (lf 129207314800843) (lf 725157614459142152) (lf 129207314800843) (lf 129207314800843)) (node (lf 131956832010408) (lf 7453223270889304653832) (lf 131956832010408) (lf 131956832010408))) (node (node (lf 113811198697607) (lf 3342701) (lf 9224281854147646013476) (lf 113811198697607)) (node (lf 12550856885) (lf 9150404802561591132190) (lf 12550856885) (lf 12550856885)) (node (lf 7583965201) (lf 1157555955648282638) (lf 7583965201) (lf 7583965201)) (node (lf 2056435) (lf 1125976880844013580) (lf 2056435) (lf 2056435))) (node (node (lf 120409073885339) (lf 9297861653864642740240) (lf 9076897056040585953322) (lf 120409073885339)) (node (lf 11585104751533025091626) (lf 9298086849239174463532) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 16711885015) (lf 1107975679092113444) (lf 16711885015) (lf 16711885015)) (node (lf 1702429936701104186) (lf 1125977980355641358) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 30239724216359) (lf 8855364976076177129488) (lf 30239724216359) (lf 30239724216359)) (node (lf 1564857) (lf 8043681238323460374586) (lf 1564857) (lf 1564857)) (node (lf 6376054863) (lf 1098993768604794962) (lf 6376054863) (lf 6376054863)) (node (lf 3260675) (lf 945846087204503572) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11476885643) (lf 3375425) (lf 909811794372542490) (lf 11476885643)) (node (lf 34637770743847) (lf 7896044218846057807900) (lf 34637770743847) (lf 34637770743847)) (node (lf 12249124504285802504204) (lf 1157555955245629448) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 8389500973) (lf 9002776794681489833992) (lf 8389500973) (lf 8389500973))) (node (node (lf 82209907429036952849072140) (lf 3309943) (lf 7748398214159633039398) (lf 82209907429036952849072140)) (node (lf 16443220149) (lf 9371864810638310735902) (lf 16443220149) (lf 16443220149)) (node (lf 120410953392339) (lf 115459526115348) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905641074869) (lf 9076536751577721241612) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 85835946946058649289785356) (lf 6346436645261274316816) (lf 9076870049835984470086) (lf 85835946946058649289785356)) (node (lf 138001260044443) (lf 8043618181331607306286) (lf 138001260044443) (lf 138001260044443)) (node (lf 67626072694859) (lf 141298385125414) (lf 67626072694859) (lf 67626072694859)) (node (lf 9372076526007534436538) (lf 9224110705267177717774) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 22542605918217) (lf 9371648634557661675544) (lf 22542605918217) (lf 22542605918217)) (node (lf 14228750536) (lf 9371927876426256826426) (lf 14228750536) (lf 14228750536)) (node (lf 778333) (lf 1157560360137310318) (lf 778333) (lf 778333)) (node (lf 3244301) (lf 1098971775351734292) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1409392645) (lf 3244315) (lf 1126015363751493652) (lf 1409392645)) (node (lf 1342104577880981547) (lf 9372026936926361485336) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1646665) (lf 9298140911126400680014) (lf 1646665) (lf 1646665)) (node (lf 9445732885817342951584) (lf 6272532570977943535624) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 112710479093899) (lf 3260747) (lf 7305658340891777351716) (lf 112710479093899)) (node (lf 131404458746023) (lf 9371927859933582409756) (lf 131404458746023) (lf 131404458746023)) (node (lf 131405666967755) (lf 945844441829752844) (lf 131405666967755) (lf 131405666967755)) (node (lf 140203773485263) (lf 1098953083654602760) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 14429659271) (lf 3539325) (lf 9003083055948826001446) (lf 14429659271)) (node (lf 16577388711) (lf 9371765736944066543656) (lf 16577388711) (lf 16577388711)) (node (lf 48934106587207) (lf 141297579819034) (lf 48934106587207) (lf 48934106587207)) (node (lf 140204310323415) (lf 7748542315054057996300) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 14966579355) (lf 7527055287578597376016) (lf 9003083080138081812562) (lf 14966579355)) (node (lf 16980091053) (lf 9298140893534214635566) (lf 16980091053) (lf 16980091053)) (node (lf 8191345281055680184474) (lf 1157560355573907498) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 69826975227999) (lf 9002920913168100835342) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 40134925950981) (lf 3227943) (lf 9002749782979330211866) (lf 40134925950981)) (node (lf 1053944579064422538) (lf 9297870667660967264284) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1663051) (lf 9372081028500401651824) (lf 1663051) (lf 1663051)) (node (lf 16577781959) (lf 1125974681820758024) (lf 16577781959) (lf 16577781959))) (node (node (lf 1215997190170869775) (lf 3318163) (lf 7453376408669798318116) (lf 1215997190170869775)) (node (lf 7583703081) (lf 7600842271570151194654) (lf 7583703081) (lf 7583703081)) (node (lf 8781587041621250719886) (lf 1157516373229092878) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16175194321) (lf 9076437672385918910476) (lf 16175194321) (lf 16175194321))) (node (node (lf 14563877001) (lf 9371630615761105649680) (lf 9076707904856236048426) (lf 14563877001)) (node (lf 12416622761) (lf 7600896322462261133356) (lf 12416622761) (lf 12416622761)) (node (lf 16577650887) (lf 1157533966891794468) (lf 16577650887) (lf 16577650887)) (node (lf 16712130805) (lf 9224443970540092112908) (lf 16712130805) (lf 16712130805))) (node (node (lf 24741763391493) (lf 8043618164838932889616) (lf 24741763391493) (lf 24741763391493)) (node (lf 12819292319) (lf 9371864823832450269238) (lf 12819292319) (lf 12819292319)) (node (lf 14832853197) (lf 1157540566511796298) (lf 14832853197) (lf 14832853197)) (node (lf 1056889) (lf 891797393312530452) (lf 1056889) (lf 1056889)))) (node (node (node (lf 756688309946753158) (lf 3457325) (lf 8781415875692177211418) (lf 756688309946753158)) (node (lf 97318390243469) (lf 7895990175650529263644) (lf 97318390243469) (lf 97318390243469)) (node (lf 1053962173398221003) (lf 725164211529007112) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 16040943819) (lf 9002749773083725561864) (lf 16040943819) (lf 16040943819))) (node (node (lf 7600842263877932630150) (lf 3285391) (lf 9076743930354720194596) (lf 7600842263877932630150)) (node (lf 12483739828) (lf 7527109338470707314718) (lf 12483739828) (lf 12483739828)) (node (lf 14027448465) (lf 1157560353694859278) (lf 14027448465) (lf 14027448465)) (node (lf 68727597867093) (lf 7453178237092054122508) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 120409073868939) (lf 6420178585559972954128) (lf 8781560015069509140550) (lf 120409073868939)) (node (lf 12685107355) (lf 9371927868729675431980) (lf 12685107355) (lf 12685107355)) (node (lf 14564368537) (lf 1125990077601628196) (lf 14564368537) (lf 14564368537)) (node (lf 140204713140459) (lf 693632415188598798) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 161631833489447) (lf 9298113855443775946768) (lf 161631833489447) (lf 161631833489447)) (node (lf 1548465) (lf 7896134307331279798330) (lf 1548465) (lf 1548465)) (node (lf 6375989279) (lf 1157562557281550418) (lf 6375989279) (lf 6375989279)) (node (lf 3326211) (lf 1107975676205760532) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1155085) (lf 3506497) (lf 945840591391571994) (lf 1155085)) (node (lf 34637770711055) (lf 9297996768450533867548) (lf 34637770711055) (lf 34637770711055)) (node (lf 14027432077) (lf 725157614727577612) (lf 14027432077) (lf 14027432077)) (node (lf 1957999) (lf 7748524298456525225992) (lf 1957999) (lf 1957999))) (node (node (lf 97316511015053) (lf 3424633) (lf 7748524314949199642662) (lf 97316511015053)) (node (lf 1098981675520925860) (lf 9150512888952648220702) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 133055538430163) (lf 141303619682324) (lf 133055538430163) (lf 133055538430163)) (node (lf 1117027414004367540) (lf 9002758782482003574796) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 121506572230797) (lf 7822176171160722800656) (lf 9002956974950468698186) (lf 121506572230797)) (node (lf 4094124061) (lf 9298077843139431333934) (lf 4094124061) (lf 4094124061)) (node (lf 104576584825608357357961242) (lf 1107976778603741222) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727732084797) (lf 747675610717143054) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 10920724719606218129416) (lf 7600770210677578252312) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 1630279) (lf 9372081006510169096264) (lf 1630279) (lf 1630279)) (node (lf 1056857) (lf 1126035157578367094) (lf 1056857) (lf 1056857)) (node (lf 3244303) (lf 945864778902454292) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1122439) (lf 3391773) (lf 137447141638164) (lf 1122439)) (node (lf 102816082665643) (lf 6420178592157042720796) (lf 102816082665643) (lf 102816082665643)) (node (lf 14027399367) (lf 9372026966613175435342) (lf 14027399367) (lf 14027399367)) (node (lf 16242262246) (lf 8781289765007005958152) (lf 16242262246) (lf 16242262246))) (node (node (lf 112711552966797) (lf 3457357) (lf 8781397866791225835556) (lf 112711552966797)) (node (lf 8781505959783715651750) (lf 8043537107742221467678) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122609439695047) (lf 1157555955514064908) (lf 122609439695047) (lf 122609439695047)) (node (lf 140203773452463) (lf 9076870015751124008968) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14429905031) (lf 3473791) (lf 9224480013630762303526) (lf 14429905031)) (node (lf 16577388711) (lf 9372026945722454507560) (lf 16577388711) (lf 16577388711)) (node (lf 14564384979) (lf 1157559254988521498) (lf 14564384979) (lf 14564384979)) (node (lf 9372063017957968363702) (lf 9224281840953506480140) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 14966579343) (lf 8043564121643404345360) (lf 9224471030620763357266) (lf 14966579343)) (node (lf 8523341883) (lf 9372026949020989390894) (lf 8523341883) (lf 8523341883)) (node (lf 9224371956382669815962) (lf 1157536168196784198) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 140204578889967) (lf 9224317870850037137422) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 40134926082057) (lf 3408169) (lf 7305658335394219212826) (lf 40134926082057)) (node (lf 24741897609229) (lf 9371702679952213475356) (lf 24741897609229) (lf 24741897609229)) (node (lf 181424653697099) (lf 88521021857818) (lf 181424653697099) (lf 181424653697099)) (node (lf 16711999689) (lf 7453178234893030866952) (lf 16711999689) (lf 16711999689))) (node (node (lf 96216999387275) (lf 3473761) (lf 9002902910864219226148) (lf 96216999387275)) (node (lf 11879702673) (lf 9150368773764572102686) (lf 11879702673) (lf 11879702673)) (node (lf 5436465229) (lf 1157533965415399438) (lf 5436465229) (lf 5436465229)) (node (lf 16577896691) (lf 765688905285664780) (lf 16577896691) (lf 16577896691))) (node (node (lf 50029859676187) (lf 6420169578360718196752) (lf 9002956957358282653738) (lf 50029859676187)) (node (lf 16711622825) (lf 7527172396562072010796) (lf 16711622825) (lf 16711622825)) (node (lf 5973385289) (lf 1157540563961659428) (lf 5973385289) (lf 5973385289)) (node (lf 16712114361) (lf 738668406630416398) (lf 16712114361) (lf 16712114361))) (node (node (lf 3020201989) (lf 9298059812248247402512) (lf 3020201989) (lf 3020201989)) (node (lf 17114325151) (lf 9298086854736732602422) (lf 17114325151) (lf 17114325151)) (node (lf 16980353237) (lf 1157559258209747018) (lf 16980353237) (lf 16980353237)) (node (lf 2105593) (lf 1071941381091704852) (lf 2105593) (lf 2105593)))) (node (node (node (lf 900812294652559497) (lf 3424565) (lf 7453376403172240179226) (lf 900812294652559497)) (node (lf 792728653582860428) (lf 6862999529118679597084) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1053962173398212746) (lf 765700456466169864) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 15772246187) (lf 747672312182259720) (lf 15772246187) (lf 15772246187))) (node (node (lf 1187857) (lf 3441009) (lf 1125990074984267812) (lf 1187857)) (node (lf 16241868982) (lf 8043618172535514284062) (lf 16241868982) (lf 16241868982)) (node (lf 16174948553) (lf 90170758299668) (lf 16174948553) (lf 16174948553)) (node (lf 66528305913909) (lf 6125057699778824273932) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 981886983818403978) (lf 7526983229984559317008) (lf 8781596043866528170054) (lf 981886983818403978)) (node (lf 12819325099) (lf 9297969756748374245422) (lf 12819325099) (lf 12819325099)) (node (lf 1794139) (lf 1157518573862993958) (lf 1794139) (lf 1794139)) (node (lf 140204578660539) (lf 6272631653468280750094) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 100616656707719) (lf 9371927853336512643088) (lf 100616656707719) (lf 100616656707719)) (node (lf 1515681) (lf 9371873833230728282170) (lf 1515681) (lf 1515681)) (node (lf 17114587355) (lf 135250735710316) (lf 17114587355) (lf 17114587355)) (node (lf 3482023) (lf 91266713174036) (lf 3482023) (lf 3482023)))) (node (node (node (lf 24740957921293) (lf 3211591) (lf 9224317877447106904090) (lf 24740957921293)) (node (lf 97318524510375) (lf 7600977378459460927516) (lf 97318524510375) (lf 97318524510375)) (node (lf 44535523139655) (lf 725164211797442572) (lf 44535523139655) (lf 44535523139655)) (node (lf 69826438094895) (lf 9076689871766028861448) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 7674638256168252850312) (lf 3539321) (lf 9224263840848648126502) (lf 7674638256168252850312)) (node (lf 1396149973103861798) (lf 8043744273325080887326) (lf 1396149973103861798) (lf 1396149973103861798)) (node (lf 51132995624981) (lf 1157515274522755098) (lf 51132995624981) (lf 51132995624981)) (node (lf 69827109511223) (lf 7748398199865981878284) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 8117414157133615939724) (lf 6420241635954756255760) (lf 1107996566927278154) (lf 8117414157133615939724)) (node (lf 8389107765) (lf 8043708253324154880046) (lf 8389107765) (lf 8389107765)) (node (lf 138003542139083) (lf 891806195512819754) (lf 138003542139083) (lf 138003542139083)) (node (lf 114852675792889672658288700) (lf 7748398200965493506062) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 11342766245) (lf 6862945483724127797272) (lf 11342766245) (lf 11342766245)) (node (lf 179225630408775) (lf 8855419052257054507084) (lf 179225630408775) (lf 179225630408775)) (node (lf 1827033) (lf 6051162634893771505672) (lf 1827033) (lf 1827033)) (node (lf 3440913) (lf 1107994367903711252) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 11208351879) (lf 3359007) (lf 1126035154961088532) (lf 11208351879)) (node (lf 129205167038635) (lf 7379409283991684235292) (lf 129205167038635) (lf 129205167038635)) (node (lf 14027399367) (lf 9372081013107238862932) (lf 14027399367) (lf 14027399367)) (node (lf 195720855257124) (lf 765686706262409224) (lf 195720855257124) (lf 195720855257124))) (node (node (lf 7527046286980976582794) (lf 3227987) (lf 7305676355290286866468) (lf 7527046286980976582794)) (node (lf 8781505959233624260750) (lf 7527046288075924013086) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 122609439694991) (lf 1157562552583929868) (lf 122609439694991) (lf 122609439694991)) (node (lf 9372026984762366017710) (lf 5682236762817187397644) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 117659959230598) (lf 5829855753602429288464) (lf 8781541985277836836906) (lf 117659959230598)) (node (lf 8120639541) (lf 7600842279266732589100) (lf 8120639541) (lf 8120639541)) (node (lf 135804653068499) (lf 1157562553523453978) (lf 135804653068499) (lf 135804653068499)) (node (lf 9372058511608756486326) (lf 9076743917160580661260) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 270365) (lf 9371729694952907980816) (lf 1126034055449444460) (lf 270365)) (node (lf 4228243487) (lf 9371765743541136310324) (lf 4228243487) (lf 4228243487)) (node (lf 6241869853) (lf 141300532609094) (lf 6241869853) (lf 6241869853)) (node (lf 9445881521099734106334) (lf 1125977980356362254) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 9740205152083657170948) (lf 3162411) (lf 8781397861293667696666) (lf 9740205152083657170948)) (node (lf 33538124849165) (lf 7527046286976412385308) (lf 33538124849165) (lf 33538124849165)) (node (lf 129206509478091) (lf 141303216980001) (lf 129206509478091) (lf 129206509478091)) (node (lf 16174882985) (lf 9076491713382424199176) (lf 16174882985) (lf 16174882985))) (node (node (lf 96217938911371) (lf 3424613) (lf 909817291930681380) (lf 96217938911371)) (node (lf 16174686381) (lf 7600869293167915466782) (lf 16174686381) (lf 16174686381)) (node (lf 7583965261) (lf 1157540562485264398) (lf 7583965261) (lf 7583965261)) (node (lf 16846348531) (lf 76973061865484) (lf 16846348531) (lf 16846348531))) (node (node (lf 1270064574955225115) (lf 7526974222785304559632) (lf 1107978974741233706) (lf 1270064574955225115)) (node (lf 34638576050203) (lf 9371864818334892130348) (lf 34638576050203) (lf 34638576050203)) (node (lf 5973286937) (lf 1071946879925600292) (lf 5973286937) (lf 5973286937)) (node (lf 69827377979451) (lf 78072573493262) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 11544101029) (lf 9298077826646756917264) (lf 11544101029) (lf 11544101029)) (node (lf 499761) (lf 9371927874227233570870) (lf 499761) (lf 499761)) (node (lf 6376087639) (lf 1157562556744679498) (lf 6376087639) (lf 6376087639)) (node (lf 3195139) (lf 747687700647411732) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13624254603) (lf 3391803) (lf 9002902905366661087258) (lf 13624254603)) (node (lf 1433647) (lf 7379535384781250838556) (lf 1433647) (lf 1433647)) (node (lf 59929625469003) (lf 945844441561317384) (lf 59929625469003) (lf 59929625469003)) (node (lf 7584194605) (lf 7453250292487068925960) (lf 7584194605) (lf 7584194605))) (node (node (lf 26939175837705) (lf 3539313) (lf 9076897052742051069988) (lf 26939175837705)) (node (lf 93091568025198314593222676) (lf 9371783745845017919518) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1522266157846528083) (lf 141298653020180) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 139104664576213) (lf 7748371178268217606156) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 33537051025429) (lf 8855148803294062952464) (lf 1098987168515063878) (lf 33537051025429)) (node (lf 138001528610971) (lf 9371765740242601426990) (lf 138001528610971) (lf 138001528610971)) (node (lf 67626341195859) (lf 1157536166049300518) (lf 67626341195859) (lf 67626341195859)) (node (lf 9372081034555501134010) (lf 738668411462385678) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 1035927981128999046) (lf 6198808653873847435288) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 2105505) (lf 9371909862027747311674) (lf 2105505) (lf 2105505)) (node (lf 14967038111) (lf 141304022384748) (lf 14967038111) (lf 14967038111)) (node (lf 3178761) (lf 909820588183601172) (lf 3178761) (lf 3178761)))) (node (node (node (lf 42334217805837) (lf 3342663) (lf 1125984577426128922) (lf 42334217805837)) (node (lf 131403519221927) (lf 8043708243428550230044) (lf 131403519221927) (lf 131403519221927)) (node (lf 61028197556295) (lf 747686058225090572) (lf 61028197556295) (lf 61028197556295)) (node (lf 13503584177088541343790) (lf 9076707886164538376200) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 46731190542357) (lf 3277179) (lf 8781596026274342125606) (lf 46731190542357)) (node (lf 1515703) (lf 9371927861033094037534) (lf 1515703) (lf 1515703)) (node (lf 14564368595) (lf 1157518573057687578) (lf 14564368595) (lf 14564368595)) (node (lf 1684412239320891446) (lf 9076563773175485513740) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 52228882915343) (lf 7600833256674315042832) (lf 9224444004624952574026) (lf 52228882915343)) (node (lf 12685107381) (lf 9371873826633658515502) (lf 12685107381) (lf 12685107381)) (node (lf 138003676356811) (lf 945849391041364010) (lf 138003676356811) (lf 138003676356811)) (node (lf 1153060609606975708) (lf 7453376396575170412558) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 97318121808009) (lf 7527055291976643887128) (lf 97318121808009) (lf 97318121808009)) (node (lf 127007486189767) (lf 9372081008709192351820) (lf 127007486189767) (lf 127007486189767)) (node (lf 1810641) (lf 7748263089678137262088) (lf 1810641) (lf 1810641)) (node (lf 3178773) (lf 1071967769371164692) (lf 3178773) (lf 3178773)))))) (node (node (node (node (node (lf 872488965) (lf 3490073) (lf 1071972167417741332) (lf 872488965)) (node (lf 1400875) (lf 8043699234030272217112) (lf 1400875) (lf 1400875)) (node (lf 1035941177416278150) (lf 9371909873022863589454) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1777825) (lf 9224002615577585745928) (lf 1777825) (lf 1777825))) (node (node (lf 95117487743115) (lf 3162443) (lf 9224470999834437779482) (lf 95117487743115)) (node (lf 131404458746027) (lf 8855419025868775440412) (lf 131404458746027) (lf 131404458746027)) (node (lf 100949364644900102929465358) (lf 1157533965281181708) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140203907735759) (lf 9076743914961557405704) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10182981059645553156100) (lf 3416479) (lf 1098969576329019430) (lf 10182981059645553156100)) (node (lf 1564855) (lf 7600842277067709333544) (lf 1564855) (lf 1564855)) (node (lf 16443482325) (lf 945844442769276954) (lf 16443482325) (lf 16443482325)) (node (lf 140204444672183) (lf 8781541968785162420236) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 10551960982613844549646) (lf 6715398548333900709904) (lf 1098993765584830546) (lf 10551960982613844549646)) (node (lf 12685058205) (lf 9371909855430677545006) (lf 12685058205) (lf 12685058205)) (node (lf 138003407855771) (lf 1157555957527330858) (lf 138003407855771) (lf 138003407855771)) (node (lf 2089087) (lf 9224263827654508593166) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1122313) (lf 3309861) (lf 7748371185964799000602) (lf 1122313)) (node (lf 1053944579064430763) (lf 8043492070646436053020) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 14564270217) (lf 9372026973210245202010) (lf 14564270217) (lf 14564270217)) (node (lf 16577847527) (lf 1071931485487005704) (lf 16577847527) (lf 16577847527))) (node (node (lf 43432789811215) (lf 3359067) (lf 9002776810074652622884) (lf 43432789811215)) (node (lf 3288702993) (lf 6715398556030482104350) (lf 3288702993) (lf 3288702993)) (node (lf 131406606491791) (lf 738678859104550926) (lf 131406606491791) (lf 131406606491791)) (node (lf 1974385) (lf 639588120148426764) (lf 1974385) (lf 1974385))) (node (node (lf 10330573028833030774804) (lf 7600743184681767469072) (lf 909820590465564714) (lf 10330573028833030774804)) (node (lf 12416639145) (lf 9371729710346070769708) (lf 12416639145) (lf 12416639145)) (node (lf 135804653068487) (lf 891802890870751265) (lf 135804653068487) (lf 135804653068487)) (node (lf 113643749955258445950812216) (lf 1125976880844734476) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1319065) (lf 7600896307069098344464) (lf 1319065) (lf 1319065)) (node (lf 12819325087) (lf 9372080995515052818484) (lf 12819325087) (lf 12819325087)) (node (lf 6241755165) (lf 1126008769299300422) (lf 6241755165) (lf 6241755165)) (node (lf 2105473) (lf 9224480000436622770190) (lf 2105473) (lf 2105473)))) (node (node (node (lf 110511187435657) (lf 3326251) (lf 7453250302382673575962) (lf 110511187435657)) (node (lf 97318390292621) (lf 6862972507520915324956) (lf 97318390292621) (lf 97318390292621)) (node (lf 120410416439435) (lf 1157503178686709768) (lf 120410416439435) (lf 120410416439435)) (node (lf 136354878521512) (lf 7748371176069194350600) (lf 136354878521512) (lf 136354878521512))) (node (node (lf 113811198828687) (lf 3211631) (lf 945846088949710884) (lf 113811198828687)) (node (lf 16308953269) (lf 9297978755151535980574) (lf 16308953269) (lf 16308953269)) (node (lf 14027448525) (lf 1098966829294845966) (lf 14027448525) (lf 14027448525)) (node (lf 1990867) (lf 6051225687487578062860) (lf 1990867) (lf 1990867))) (node (node (lf 102815008776331) (lf 9371648630159615164432) (lf 9224471008630530801706) (lf 102815008776331)) (node (lf 11585104751533025091610) (lf 9371873825534146887724) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14564384921) (lf 1107975676944629796) (lf 14564384921) (lf 14564384921)) (node (lf 1702428837122097210) (lf 6051225688587089690638) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 1324087980348211239) (lf 9150512881256066826256) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1564849) (lf 8043699252721969889338) (lf 1564849) (lf 1564849)) (node (lf 8523604055) (lf 1157559258746617938) (lf 8523604055) (lf 8523604055)) (node (lf 3285391) (lf 90167201529876) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13624369291) (lf 3408193) (lf 8781559990880253329434) (lf 13624369291)) (node (lf 25841409253391) (lf 8043618171436002656284) (lf 25841409253391) (lf 25841409253391)) (node (lf 14027432139) (lf 1157559253780561928) (lf 14027432139) (lf 14027432139)) (node (lf 7315497005) (lf 9076563770976462258184) (lf 7315497005) (lf 7315497005))) (node (node (lf 82209907429036952849072136) (lf 3342711) (lf 765703203366191142) (lf 82209907429036952849072136)) (node (lf 16443154597) (lf 7896134291938117009438) (lf 16443154597) (lf 16443154597)) (node (lf 1089990970954121427) (lf 141301337702420) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 139104664330421) (lf 9224110704167666089996) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 85837127663781805736280084) (lf 6420223621556246741008) (lf 9224471024023693590598) (lf 85837127663781805736280084)) (node (lf 9224227824150619963546) (lf 8855274920576303972398) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 50033349713947) (lf 1071947981584711718) (lf 50033349713947) (lf 50033349713947)) (node (lf 2072701) (lf 7305658328797149446158) (lf 2072701) (lf 2072701))) (node (node (lf 26940786663433) (lf 6198817661073102192664) (lf 26940786663433) (lf 26940786663433)) (node (lf 1671368) (lf 9298239979323086733370) (lf 1671368) (lf 1671368)) (node (lf 778329) (lf 1157562559160598638) (lf 778329) (lf 778329)) (node (lf 3293453) (lf 1107978974740693012) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 2483134469) (lf 3277083) (lf 130849266565140) (lf 2483134469)) (node (lf 163830319906859) (lf 9372080980121890029592) (lf 163830319906859) (lf 163830319906859)) (node (lf 44535120453641) (lf 9371927887421373104206) (lf 44535120453641) (lf 44535120453641)) (node (lf 1925351) (lf 7305550239107557474312) (lf 1925351) (lf 1925351))) (node (node (lf 112711552835723) (lf 3293515) (lf 7453232293481722200100) (lf 112711552835723)) (node (lf 131403384938639) (lf 9372026939125384740892) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912858300559) (lf 1157540562351046668) (lf 114912858300559) (lf 114912858300559)) (node (lf 140203773485231) (lf 1107960283043561480) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14429905049) (lf 3359103) (lf 9224443984833743274022) (lf 14429905049)) (node (lf 2023607) (lf 8043618178033072422952) (lf 2023607) (lf 2023607)) (node (lf 65427317907539) (lf 1071945232335880218) (lf 65427317907539) (lf 65427317907539)) (node (lf 140204310323383) (lf 909804097791148044) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 122606218076303) (lf 7600842263873569800208) (lf 9076870056433054236754) (lf 122606218076303)) (node (lf 4228341815) (lf 9371927869829187059758) (lf 4228341815) (lf 4228341815)) (node (lf 9224371956933029675162) (lf 1125993376136511530) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 115457138711704186634747966) (lf 945833994321805326) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 22541666230281) (lf 3260711) (lf 9076536759274302636058) (lf 22541666230281)) (node (lf 1417261) (lf 9371657643955939688476) (lf 1417261) (lf 1417261)) (node (lf 50033081294923) (lf 9372081032898448162936) (lf 50033081294923) (lf 50033081294923)) (node (lf 16577781927) (lf 6051225685288554807304) (lf 16577781927) (lf 16577781927))) (node (node (lf 1216014782356914191) (lf 3375457) (lf 7748524313849688014884) (lf 1216014782356914191)) (node (lf 7583703057) (lf 7895990176750040891422) (lf 7583703057) (lf 7583703057)) (node (lf 8781650092566125297806) (lf 765700456868823054) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175194289) (lf 693631310173995020) (lf 16175194289) (lf 16175194289))) (node (node (lf 972878685320454280) (lf 5829873768000938803216) (lf 9224281857446180896810) (lf 972878685320454280)) (node (lf 12416622745) (lf 8043618180232095678508) (lf 12416622745) (lf 12416622745)) (node (lf 9076798002144061571270) (lf 909817295487451172) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130777) (lf 9076897039547911536652) (lf 16712130777) (lf 16712130777))) (node (node (lf 3020234789) (lf 9297996761853464100880) (lf 3020234789) (lf 3020234789)) (node (lf 17114325175) (lf 7822347328837284118582) (lf 17114325175) (lf 17114325175)) (node (lf 16980353243) (lf 141300801044554) (lf 16980353243) (lf 16980353243)) (node (lf 1056881) (lf 909811792090447892) (lf 1056881) (lf 1056881)))) (node (node (node (lf 900803498022609030) (lf 3506477) (lf 9002776804577094483994) (lf 900803498022609030)) (node (lf 103915460010125) (lf 8043564128240474112028) (lf 103915460010125) (lf 103915460010125)) (node (lf 981897982156300426) (lf 738678858701897736) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 16040943787) (lf 9076536749378697986056) (lf 16040943787) (lf 16040943787))) (node (node (lf 7600842271574581174410) (lf 3309935) (lf 9224317882944665042980) (lf 7600842271574581174410)) (node (lf 133053390700724) (lf 7600896314765679738910) (lf 133053390700724) (lf 133053390700724)) (node (lf 14027432137) (lf 1125988427059118094) (lf 14027432137) (lf 14027432137)) (node (lf 68727597867061) (lf 693631315676971020) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 837756402579759242) (lf 6641539514444890226704) (lf 9002920943954426413126) (lf 837756402579759242)) (node (lf 16845873339) (lf 9372026947921477763116) (lf 16845873339) (lf 16845873339)) (node (lf 16711885001) (lf 1125990075454144548) (lf 16711885001) (lf 16711885001)) (node (lf 140204713140443) (lf 8781343811501069385742) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 161631833538599) (lf 8043744265628499492880) (lf 161631833538599) (lf 161631833538599)) (node (lf 1548449) (lf 8043708259921224646714) (lf 1548449) (lf 1548449)) (node (lf 8523603999) (lf 141303216980076) (lf 8523603999) (lf 8523603999)) (node (lf 3350935) (lf 1125990074983677972) (lf 3350935) (lf 3350935)))) (node (node (node (lf 15944059559941) (lf 3522881) (lf 8781596019677272358938) (lf 15944059559941)) (node (lf 61026049777679) (lf 9371783744745506291740) (lf 61026049777679) (lf 61026049777679)) (node (lf 14832738445) (lf 1157503178955145228) (lf 14832738445) (lf 14832738445)) (node (lf 69826572574799) (lf 891787500258377736) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 114908697059465) (lf 3449251) (lf 891803992932794406) (lf 114908697059465)) (node (lf 1499191) (lf 9298086841542593069086) (lf 1499191) (lf 1499191)) (node (lf 133055538446547) (lf 135250735710228) (lf 133055538446547) (lf 133055538446547)) (node (lf 1135043461982617780) (lf 9224119711366920847372) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 846764701413228684) (lf 8043537100045640073232) (lf 9224317903835385970762) (lf 846764701413228684)) (node (lf 8389107771) (lf 9371864819434403758126) (lf 8389107771) (lf 8389107771)) (node (lf 104576584825608357357895706) (lf 1157560355305472038) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727732019293) (lf 8781397854696597929998) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 97318121824421) (lf 8043492068447412797464) (lf 97318121824421) (lf 97318121824421)) (node (lf 47834058006599) (lf 8043708269816829296716) (lf 47834058006599) (lf 47834058006599)) (node (lf 729121) (lf 1157562559697469558) (lf 729121) (lf 729121)) (node (lf 3293455) (lf 108858899480596) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 11208302727) (lf 3440925) (lf 1099009158747635732) (lf 11208302727)) (node (lf 96218878664843) (lf 6641539521041959993372) (lf 96218878664843) (lf 96218878664843)) (node (lf 14564270279) (lf 9372062995410194464846) (lf 14564270279) (lf 14564270279)) (node (lf 958573) (lf 9002650693891923230728) (lf 958573) (lf 958573))) (node (node (lf 774704907479523466) (lf 3490125) (lf 9002758795676143108132) (lf 774704907479523466)) (node (lf 8781442908838841073806) (lf 9150341752166807830558) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 131405532717255) (lf 1157559254048997388) (lf 131405532717255) (lf 131405532717255)) (node (lf 131407143362735) (lf 9076897037348888281096) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 100066162573446) (lf 3506559) (lf 7453376411968333201450) (lf 100066162573446)) (node (lf 3825655833) (lf 9372080988917983051816) (lf 3825655833) (lf 3825655833)) (node (lf 14564384967) (lf 1107974029354909722) (lf 14564384967) (lf 14564384967)) (node (lf 9372063017957968232630) (lf 945832894810177548) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 8191210140627843104910) (lf 8855220860888101011472) (lf 1099009158747635820) (lf 8191210140627843104910)) (node (lf 4228309039) (lf 9298276001523035996206) (lf 4228309039) (lf 4228309039)) (node (lf 6241869909) (lf 945864784204152902) (lf 6241869909) (lf 6241869909)) (node (lf 140204578824383) (lf 1071934784022609934) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 9740061028098951421956) (lf 3424553) (lf 7453232287984164061210) (lf 9740061028098951421956)) (node (lf 59926403964965) (lf 6420241642551826022428) (lf 59926403964965) (lf 59926403964965)) (node (lf 181425459003467) (lf 91270270689318) (lf 181425459003467) (lf 181425459003467)) (node (lf 15503794345) (lf 7748326140072920563720) (lf 15503794345) (lf 15503794345))) (node (node (lf 113809185431691) (lf 3490145) (lf 9076689887159191650340) (lf 113809185431691)) (node (lf 16174686383) (lf 9297942726354516951070) (lf 16174686383) (lf 16174686383)) (node (lf 5436465225) (lf 909815644944941070) (lf 5436465225) (lf 5436465225)) (node (lf 16846332147) (lf 891789696731086860) (lf 16846332147) (lf 16846332147))) (node (node (lf 50031738724379) (lf 6641530507245635469328) (lf 9224317886243199926314) (lf 50031738724379)) (node (lf 1531963) (lf 7600977387255553949740) (lf 1531963) (lf 1531963)) (node (lf 8120901717) (lf 141298250907684) (lf 8120901717) (lf 8120901717)) (node (lf 9445854497302812229816) (lf 765690004797292558) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10773132750418941878276) (lf 7600977371862391160848) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 516157) (lf 9371873831031705026614) (lf 516157) (lf 516157)) (node (lf 14832803997) (lf 1107996569813041226) (lf 14832803997) (lf 14832803997)) (node (lf 2105585) (lf 1098962979258581012) (lf 2105585) (lf 2105585)))) (node (node (node (lf 9597722763) (lf 3359031) (lf 7748524308352129875994) (lf 9597722763)) (node (lf 846773498580123788) (lf 8043591149838238384156) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1679437) (lf 891801246032773128) (lf 1679437) (lf 1679437)) (node (lf 1126030764498567338) (lf 9002758780282980319240) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 9346855575561) (lf 3457393) (lf 9003083054849314373668) (lf 9346855575561)) (node (lf 1482805) (lf 8855274911780210950174) (lf 1482805) (lf 1482805)) (node (lf 14027399313) (lf 91270269943828) (lf 14027399313) (lf 14027399313)) (node (lf 8389566549) (lf 6272631652368769122316) (lf 8389566549) (lf 8389566549))) (node (node (lf 981886983952621706) (lf 7600770206279531741200) (lf 9002956972751445442630) (lf 981886983952621706)) (node (lf 12819325083) (lf 7600878309163263246382) (lf 12819325083) (lf 12819325083)) (node (lf 51133398278219) (lf 891803996489564198) (lf 51133398278219) (lf 51133398278219)) (node (lf 138005018534075) (lf 7305649321597894688782) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 819750800968704134) (lf 9372026932528314974224) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 2105529) (lf 8043735281518988918842) (lf 2105529) (lf 2105529)) (node (lf 14967070879) (lf 141303753916524) (lf 14967070879) (lf 14967070879)) (node (lf 3514795) (lf 1098969576328445972) (lf 3514795) (lf 3514795)))) (node (node (node (lf 42333143965709) (lf 3227975) (lf 1071941381092376602) (lf 42333143965709)) (node (lf 97318524510351) (lf 8043699236229295472668) (lf 97318524510351) (lf 97318524510351)) (node (lf 61028331806791) (lf 1157509776025010188) (lf 61028331806791) (lf 61028331806791)) (node (lf 1648386740367253582) (lf 7748542312855034740744) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 7674638256168252833928) (lf 3187075) (lf 909818391442309158) (lf 7674638256168252833928)) (node (lf 1396180759832100919) (lf 8855419026968287068190) (lf 1396180759832100919) (lf 1396180759832100919)) (node (lf 64327135158293) (lf 747686059164614682) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528440148023) (lf 765688909715030028) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 990895282853224588) (lf 6862963493724590800912) (lf 1126010965705195594) (lf 990895282853224588)) (node (lf 4094009373) (lf 8855364992568851546158) (lf 4094009373) (lf 4094009373)) (node (lf 122610245066955) (lf 1157533967294447658) (lf 122610245066955) (lf 122610245066955)) (node (lf 114852675792889672121417788) (lf 765690009226657806) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 11879653543) (lf 8043537104443686584344) (lf 11879653543) (lf 11879653543)) (node (lf 179226167279687) (lf 9298140910026889052236) (lf 179226167279687) (lf 179226167279687)) (node (lf 1827025) (lf 6124949611188743929864) (lf 1827025) (lf 1827025)) (node (lf 3457297) (lf 1126008766681628692) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 13355835527) (lf 3408159) (lf 6125057707475405668378) (lf 13355835527)) (node (lf 102816082649227) (lf 7526983236581629083676) (lf 102816082649227) (lf 102816082649227)) (node (lf 14564270279) (lf 9298140915524447191126) (lf 14564270279) (lf 14564270279)) (node (lf 1958119) (lf 891787497707831304) (lf 1958119) (lf 1958119))) (node (node (lf 918828892453707914) (lf 3277139) (lf 7453250307880231714852) (lf 918828892453707914)) (node (lf 3288719405) (lf 8043555122140730982430) (lf 3288719405) (lf 3288719405)) (node (lf 131405532717199) (lf 88520215658510) (lf 131405532717199) (lf 131405532717199)) (node (lf 8855513644349823500462) (lf 6051171644292049518604) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 117659959279750) (lf 6198790635077291409424) (lf 9002902914162754109482) (lf 117659959279750)) (node (lf 3825541145) (lf 7895990184446622285868) (lf 3825541145) (lf 3825541145)) (node (lf 14967038163) (lf 747687708901818404) (lf 14967038163) (lf 14967038163)) (node (lf 2039929) (lf 9224317869750525509644) (lf 2039929) (lf 2039929))) (node (node (lf 270361) (lf 6862999522521609830416) (lf 1126035154961088620) (lf 270361)) (node (lf 8523341871) (lf 8043618184630142189620) (lf 8523341871) (lf 8523341871)) (node (lf 6241820749) (lf 1071965573770756166) (lf 6241820749) (lf 6241820749)) (node (lf 9445881521099734106302) (lf 9003083042754686468110) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 92918464454791) (lf 3195179) (lf 9002758790178584969242) (lf 92918464454791)) (node (lf 59926403915789) (lf 8043555121041219354652) (lf 59926403915789) (lf 59926403915789)) (node (lf 113813212455051) (lf 137449759055994) (lf 113813212455051) (lf 113813212455051)) (node (lf 16711753897) (lf 6125057697579801018376) (lf 16711753897) (lf 16711753897))) (node (node (lf 113810124955787) (lf 3178861) (lf 8781559996377811468324) (lf 113810124955787)) (node (lf 11879653521) (lf 8043591150937750011934) (lf 11879653521) (lf 11879653521)) (node (lf 5436448785) (lf 88520216379406) (lf 5436448785) (lf 5436448785)) (node (lf 16577880275) (lf 1071933684510261260) (lf 16577880275) (lf 16577880275))) (node (node (lf 1270064576834273307) (lf 7600761199080276983824) (lf 1125993373519151146) (lf 1270064576834273307)) (node (lf 67624193450027) (lf 7896134299634698403884) (lf 67624193450027) (lf 67624193450027)) (node (lf 8120901657) (lf 1157555957124677668) (lf 8120901657) (lf 8120901657)) (node (lf 68727731871803) (lf 1071934784021889038) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 12080971941) (lf 9371864802941729341456) (lf 12080971941) (lf 12080971941)) (node (lf 466993) (lf 9372026953419035902006) (lf 466993) (lf 466993)) (node (lf 6376087631) (lf 141301337915474) (lf 6376087631) (lf 6376087631)) (node (lf 3219847) (lf 765702099425329172) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10403045515) (lf 3506491) (lf 9076689881661633511450) (lf 10403045515)) (node (lf 26941189349415) (lf 7527109337371195686940) (lf 26941189349415) (lf 26941189349415)) (node (lf 51132458688525) (lf 88519813726216) (lf 51132458688525) (lf 51132458688525)) (node (lf 68727060930637) (lf 7748398197666958622728) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 44531361882121) (lf 3211639) (lf 9224471005331995918372) (lf 44531361882121)) (node (lf 12416622757) (lf 8043681222930297585694) (lf 12416622757) (lf 12416622757)) (node (lf 185823237144659) (lf 108862456250388) (lf 185823237144659) (lf 185823237144659)) (node (lf 139104664576181) (lf 738667311950757900) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 51129237069845) (lf 9150296708473952649232) (lf 1107994367904022598) (lf 51129237069845)) (node (lf 12550758555) (lf 7527109347266800336942) (lf 12550758555) (lf 12550758555)) (node (lf 52232909905947) (lf 945847192018108454) (lf 52232909905947) (lf 52232909905947)) (node (lf 9372081034555501002938) (lf 8781388847497343172622) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 1035927981531652230) (lf 6862891440528599253016) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 9445588753034933305504) (lf 8855419042361449857082) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 17114587343) (lf 1099009161767583854) (lf 17114587343) (lf 17114587343)) (node (lf 3211529) (lf 945849385739436052) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9887652997286160605188) (lf 3375433) (lf 9003083049351756234778) (lf 9887652997286160605188)) (node (lf 105015105904807) (lf 8855364982673246896156) (lf 105015105904807) (lf 105015105904807)) (node (lf 43435743043599) (lf 1157516373094875148) (lf 43435743043599) (lf 43435743043599)) (node (lf 1648386740299874350) (lf 9224281838754483224584) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 46732801155093) (lf 3309947) (lf 9002956955159259398182) (lf 46732801155093)) (node (lf 16577405111) (lf 9298239963929923944478) (lf 16577405111) (lf 16577405111)) (node (lf 14832804051) (lf 891801247240732698) (lf 14832804051) (lf 14832804051)) (node (lf 1684415537855774774) (lf 9224137725765430362124) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 52231030431771) (lf 7895981161854204739600) (lf 9076897073632771997770) (lf 52231030431771)) (node (lf 12685107373) (lf 9371900848231422787630) (lf 12685107373) (lf 12685107373)) (node (lf 122610245001371) (lf 1157540564364312618) (lf 122610245001371) (lf 122610245001371)) (node (lf 1153060609606975676) (lf 7748524301755060109326) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 11879653541) (lf 7600842268271616311320) (lf 11879653541) (lf 11879653541)) (node (lf 113812943986823) (lf 8043744299713359953998) (lf 113812943986823) (lf 113812943986823)) (node (lf 2105565) (lf 630578721870413832) (lf 2105565) (lf 2105565)) (node (lf 3277077) (lf 1098989367538040852) (lf 3277077) (lf 3277077)))))))
set_option maxRecDepth 524288 in
private def p42863 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x90c232884f1172225a969c865121f244448752d1a19e159c86252cf913a2036470880ca59b0d6418292cb8d8a0b5263ccc7b18f20f7a42ac2b9070a06e412848179a9a35441ef42dd82d60b7440b88ef10a94b2635e8614a58f1adc962c6530c294b0e66b8cd907bd4b062dc8784a57f185c87352bd9aa635541ef52bb8c4a185294fc64b253d4ae686f861721a94ade7f086171fc94ad622b8436a56700247e152b18c2e42f266eccdb19ba0f7a957c435241a0842956c30507bd4aae325862b0da14aa621b92a783922272952c811254722b447f52a1a35e222294fc6290c294a7632a8614a53702cc416929991c21fb294bc25d25194a5632692938d824a3a948c65508a94a3e31386148f7f0fd443a87bf111210d2946c6532519216e488885aa51b0d84116528b8c961852944c61f0f2a1c72943c7ed0f8620b40e55285920e2052941c7af0d524a061e088d711b221aa3e3c141101e1f1c4468438a4ff227447dc8e111f549f620c8402a4f7016c1258096a4f31b0430a48bf91ee22fa93bd20d086d49d602e846b013149ce133926ea4e320fc107526fa3da083a936d1ed24b549ae3db87b30f6230643388c12a4d309a41378cb0a4cf1edc3d987b117362e5432f8b6ea4cb0f6c1e5864d0caa0a52931c015000949862b491d6a4bb18241ee83db012603ca083c1070c961b1492e8614a48b49141fa525f915a21ea92ec61f020d1f3e41984e30f9e228a92dc2670425496600980caa4af003492ad2310002494e8f5880ca4a31f3c42347cb908a1f2600087cb0f91493e21c920d042549363e78832a49720cc1fc92498f9e21f23f5c8f90fd5491e3db87b50c82190c20681e107ea072c922c87b115a20c2921c61f0c814906270923f89e20faa8dcd1b907e948f643a87bf2477222421c52398c3e185291bc64b246b1edc3d8861f0d35475e28891bf87f2138c445c87511f2226a0e4c8e11115041e3d987b10392041c362875a9b8f14245dc47fd80461eee20c8408820f072408386d18d8a1852083c5ff0bf2475c2c681c90f661ec4308875d066e0d843688dc31afe46a441e87bb0ffa041c6e34ce788d60faa083cd090f6a1ecc2ff83dd07a21ba4375921109e20b5c69a817319ce00448ed810702b6323a368c1c90f661ec4308875d06c215543da86d10dd2484427886d706c246fc917cd250c32360a8edc3db07a201742358253013d46fe19b91a910821f0c44e84e08daf34fc30c8dce8da346fc19b85550da236248d488410f86227491784e28da30cdc2aa861703860f2c1ed82950f6a1ecc6c191db04d221043e1889d09c21b4436b8b969017056c006813f020e202c919c8f70ff948c60ad813ea45f18846f485110c46368a916c8ad114148ae21d83eaa453233444f522788321902912c269041d488e30b8dd6a44309bc0e7521f9bca11f46d251d783921ecc3d886c30eba160c1b091d6a43b056c0068106a437188c254482591ee20923f0c8f70fc1486621b91f78002222c8f5c8e10f81477e02080f4a3af0cdc2aa81c307b60f441e5829523ae361c6d991df1b9e47ac90c8252a3d717fc1ee83d123d6084442287cb111e10dc2308b25192a099c662805702e6027a8f5c5ff07ba0f4411c8237192a34fc0de81e102e6027c02b8cc504ce47ac8fb51df9b66115c21b888f0f9621146e791df243348448ff52178c4237928ebc615066e15548eb52158df22e62909c6f7182d47d630b8da2a3e7185c6da51d7a3ea484431191d6a3df015c8f951d7a38e475c8d491ef108a11f490752118f6a1ecc17386eaa3eb47d48ebd1d71b05483e8fc8438a3eb47bc8d488450f96223c13483d107b6094c0e183cb052a10dc21c847d164a188c6ce4b258f6e1ecc8fa8b24a41b21148fcc8ad111d47ce00f8004a3770b1438a41c98f661ec430986510ca646ec3af91f30bfe17e42c685550c26183c3db87b523f2360c6e78269241a10e444487bf1056072416a520d88e6120423e8cc11b3a007c905c523081547e62ff85f90b1a184c8fc91d7a3ae482630b8d88a40f11f4902c43924070fe4900d1cf1111475e3da87b323ad47e68f985ff0bf216340e183cb07b60a5430987b50f6647e430b91d71bc147fe30b8de0a3f31554307826923ee1efc41587b70f6a47e28fec22f041d47ee0f081caa3f347440e541c985de47440e451f7907e2224107843723eb1edc3d986630cd22e4a8f9c5ff0bf2163430991ef9b5e1ed43d986171b6a475e28186e8964b2c9432f8b22a377194c19b860f0f6a1edc8eb91bb237e47448f751f18c2e37a28dfd1bf1bc147be13491a923db20fc8f5c7bf1056072a8e3d1c71b4546ee8dd8d88a3d3006c00251d78c261ed43d986eb05ce475a8f3c011047e11848f2c15b0109478e02b91e1802600128efd1a90422477611b8d3ea3b7360c8d48dcea3b3015c00251d78386475630787b70f6a0f6c1eb86410c8610a410251d3908a084a8e8c1e10c85473e47c8874a39b238442051cba366084a8e4c1cf0f8620b28e3c6171b3947163da87b316a62de43678b7aa38708e42308b38a383303c3388c08a37f185c6e751bd8cc619a461251bb8c2e360a6e3cdc70c2e36fa8dcc40d0c8146de13491b5a35246ce0e791b1907e46be47c882aa35b11f41fc51ab8f6e1ec4141869ca35309a410951a784d2073a8d2c62f0e29) (q (ReplayFast.packedGroup 6 0x220c0dc8051010e03cc030825691070f6c1e8825b00b6094a3e1c159045e198403a80a11921050e395841311e2236444140958f6e1ed43d987b10f4e2f0c5df8bc1012a2eac260853b112a2ca415486610d5623543e988810826050c03687b10f86280404a8bab0c120f741ed8027006203dc4d141438f621edc5df8095175613043da8bc10f662f0c44a8b290cc21e9c15486ab11a61f4442581431ba61b3c5ce837907ae0f441218a5b83560bb244ac7b102861ed45e080950f662f0c1eb83d1112a1b3c5ce82ed0f6e1ed40dc8648912b1ec43da8bc10f86280419181430f6e2efc04a8bab0a7613043d98bc30f4e374c395865f11e22eb43ea888308261ec43e18a01012a2eac013803119da268a3e1c7b10f6e2efc3d98bc30286296c6e9865f175a22549998005011e1f0a52dc895012a0f6c1e88dc70d8e119416a83e7011e086c12b489582861ec43db8bbf0f6a2f043d98bc30c0a0f741eb83d1165219846e986cf173a0bb409785a1840606f20a1c7b10f6e2efc3da8bc1012a2eac29d84c10f662f0c3d386050bfe0f741eb83d10d92168459482a90cc20de435588d311aa1f443e9890511da1de439585a90b360c8c52d8bbd140205cc097814324c516863da87b30f6e025432086110dd6189432486c90f620f6c1eb83d1261606e4013825304b6016c2d084651401168603687b10f6e2efc3da8bc1012a2eac29d84c10f4e0c8c39588ed0fa616840cf87f514b602444d182af01d1168603687b10f6e2efc3da8bc1012a2eac29d87b317861e9c99685a10cbe268c0498bac88cb4ccc00243bd8ce6373a04ac7b10f6e2efc04a8bad097a1ecc5e1865f0b4a1ed45e087a707ae0f44564806d08ca224c44a87d10faa234c48486ab077a0aa4156877916522c3436486cf173a06e41764ac98f6202545d68c67004e18241ee83db01ee4d044d14095812a2b246e983e10f621ed43d986050bf21ba435a86b91bae36fc20c8d9d0a5e14445dd4ac98f621ed45e087b317861b341f08bb88b431ecc3d88bc306f616a43db8bbf098a0abc0d087b517821e9c1ee872b11d623b43e887d3102a1fd4459816901ca17c4098817d01464c1c56440958f621edc5df87b3178619845948db518ce009c3da8bc10f4e18142ff83dd07ae0f441f08bb90d9a14dc2d0872b11d61f4445284fb025e280407e8094a6831ec43db8bbf0f662f0c32f8c9100ee4cc452d533f80ce0012633cdb52682319a6dac7b10f6a2f0430283dd07ae0c8c9a18db4a67b023c0024c678f621ed45e08bb90a6e1ecc5e186cd0f6e2efc99f865f175a198459487a707b60f4439588ed0fa61fd42148ced18ce268c15786ef0dd24cf43088b5d04b54cf603680931346068499e534386420c8c586804b14014d063d887b7177e1ecc5e183e1175a197c99fc42918c14cf626280e8a67715ac6d65339855e1314355533786ea1de204aca5b012a05da6e3c7b10f6a2f043d98bc30c0a17fc36486cd1b8d4cb61bd85a90e561de4475932b920e24126dac12f140133b630483dd07b6024c07b4c978c6e18525dbc7d910112d760dc8642908304dc39f8d1c8d47360c64882351a6d1a86351860f0d411f0e3d883d10bfe0f740bb8a5b0c1217e464b8ced02b634543e18b5d000a368c02f8067199212ac6da847f176d1f0e67687b107a217fc1ee817714b64cb49958c971b120034304860507b64ccc50080fd1772000428487c10d8e1f0c16a8841066e08441178075037a268c01f80f6a65b1ec41e885ff07ba05dc52d8c9719da056c68a8605265a4ccc50080fd177214241af93358d8e0b52999c60507ba0f5c00a812ea65b4cbc99653318bfe0f741e88176a65b345464b87b10bfe0f441ee817514b6056c6764b5d8f6217fc1ee83d102ee296c5ae8004a657362464b87b107b60f449968d4096bb325c3d8860907ba0f6c1e88b5d00ca017c31880f3265607744d181f300ea0944594532f80ca0012996c251046a2ca25aecd6b0f620f6c1e5806500be3624664829304ce2d72995ccc90f6218241ee83db18ce03d406b89a2a63b1b0c98e53298d8a0d8c16a53279b06373c1348d64a64b36a423e8de6a4231aec908532380be055a990c4e3263f000444f88cd0f894c161b1814ea5d71edc3da87b10c4e4bac34d48f7a60a34323eec8f70fb94c763d987b10eb6161c083531b881a0f9a924c83324920fda98cc419080d4c5e1ed83cb0042006c149531580be0012989c56509c14c466ce847f19814c3e3d885df0c194c362d8814302e9051e1d38147032d4c2e15c81b904094c263d685310b7a17c238dc5f90f621c6a983c3cb0bf2065a982c05901354c0e0d28172a603131c1f352ff8d820b5296dc5f125b622ca97ec5f10f22243c45752fb8c3e193c93c49e98152029c4f452f98d6e185297bc2b104ad4bd643a83f6a5e71524284526d84ce49b2915c4c924554b8e2fc85fb07bd48ae2e992f125c648ac2a4860ca5e316ac2d683eaa5df10ec25549ed93da02944ff52ed90ce0f02975c6130e254ba6423924907e94b9e13381caa5c71324971860ca5cb18940ef52d3a5a60f02971c41709554b861ff80048e3712ac258864d0d391c5e38b86110e354b7e02c8096a5bb1f6445d52db8e524b663e988eca5af06942dd809502e94b5648388a4916f1f5c45b85f0912f0de4427c5a50cd2) (ReplayFast.packedGroup 6 0x38416e483991b220e26dfc7b50f66140c35c86e89b6b0164002480391de200a500ca8f0b5203ec0b58a01024d33b643483c094170f7402b8a0a8faf038400287b70f620f741ed83cb00b6015c02c8ced05264c1c5ca8b01014a275c044808704861f646c187d71ac933b63d987b10f6e30b42ff85f907a20f2c02d805700b20174656810706ce16446688be90e7e309a664c421009d319e3db87b50c46489a3ebc7b70f620f6c1e580a304ce0a4c5ca40e181c2006c020c7b50f6e18241ee83db01ea010401f864881c3005407045a58f6e1ec4304871b0d4103863d887b713ae0bd4506802301c22fac018801b0b4a1f563db87b5248516966238c590f6e1ec430485f9096231942428c1481c3006c3db80e10046182431b80030bf20f6c1eb83cb0fae1694255871b08d6074c149809b049608122d2c0e10f621edc4eb87b518560bd4506853f033e01b43d98c2d0f4e30545fd8b950d4202a41508cc5196a0394241847d0fee32e43ea846b116a090c2d285f097f71edc3d883db0796074c149829b0fa7193c34d40e18f621edc4eb800305ea28340cf806d162a00bc1558015106a2fec3e987f501d2038425d80a3182a4b843eb4bfb805e1ec43da87b718560c8c29f819f100604a25fcc61f0c852f0e0cf812b01d2214e40188ef0fe9206e2b58c268faf1ec43db860907b60f7407a89d70bf212ec25f8c15048611ac25542f5a66601b43db87b10f6a1ecc2ff85f907ba001402d805700b201744299307151e2c045e18bf905ea02540878c230b921f5c09a8133184e2fa42c682c50d8e1baa3edc26b1ad11f5e3d987b10f6e30b41bd85a9033a1e9c1e883cb02d2204c40d87db0fae207448581830eea0e4c39c836717d10bd63d987b10f6e30b41bd85a9033a1e9c2ff85f907320bd40b4881310361f6c3eb881d1216060c3ba85c30e72164461342f587321ec43da87b718560c643d98c2d06f616a43d385ff0bf204d461385910e72041c3ba82f51206215e488885697f31ecc3d887b7185a0dec2d483dd260e2c043da8c2b0f4e17fc2fc8d15199204d40bd8c270b221ce408387751ad6240c18587db012a215c18c82f497871ec43db83dd260e2c043d98c2d0f6a30ac30285ff0bf21b2436686cf18362e9428486c71786047c277830b058a16445f48107026633e25e1c7b10f6e0f749838b010c1217e42728523184e12ac09a8c15194a341423f8d0090a717fc1ee83d110a52f064798bbf9172201a5decd591aee09a46d04bbb80c62eaa5dcc7b70f6218ac147869c975b16a42f84bab803a00120b5c37b02d52e86367933680871904021864296df2b944574b3d900623bc4594b118faa1fda572c9111039237e47c88de9417016498349bf840606fa441c0870009212e6ce8dbf0a22375a3ecc7b70f661ec43ec884b185921362f8872b25b222ca425c66316a121265cd867318311f663db87b10fb120d63db87b50c911f6632f8669169d090e3db87b117f21ecc5fe86590485179618a87168487090c1bcc42907cd0dd63db87b50c4a07ec321424386ea0b6c12182dd8bfe0f741e88005110601640b982dc86eb00540108c61048634dc3d883db07ae0dd216dc2430f6e1ec45fc87b317fa0f441ed825b167a0b6c4df87c3266229ea1bac2051aca079458842db84861edc3d88bf90f662ff41e883db04b62cf433086a30c120f7407b80f3055301848f042718fb21fea121c243037a1ec412182710f6a1ecc5fe87b717f20f6c1e5824b161a190c30f829516de1964993424387ce09c403681ab0f621ecc5fe87b717f20aa40138049137e068415784c501d21fcc3e8884b05b62e840dc8b3d0cc20de412142db8f620aa40258a0b0f6a2fec3d98bfd0d9e0b6a154c2710f621ed45fd87b317fa18242ff83dd07b60f4415486cf174206e416e817300b2026c002801b01e90b7630483dd07b6028404f805701e90aa6138806d03561ed43d88bfb0f662ff4304860507ba0f6c1eb8375137e03d402b82a914f6027c2d4837b03722e8418e82dd01f620d216ec19d05b90aa630483db07ba03d4051827100da06ac3d887b317fa1edc5fc87a70bfe0f440488b3d055219841bc8c3b0486212442687db0faa207448481730ef204c42f2818103122b921bac2710bfe0f741e880d506ea06e4050809b10a701640b943758f6218141ee83d7174220d416dc7b50f622fec18e87b317fa0dd40d5853f17561f4442982da97571ed43d88bfb063a2e763d388eb0e552ca632791aa959318241ee83db009203da138c7b10bfe0f741e88271159205dc53d42718f621ed45fd87b317fa1b2c3db87b50c86187c3d88bfb16220c843248b0d03561ec43d98bfd07a217fc1ee817714f60dec2d4819d0c0a0f5c59489bf04e2009c0178835825e282a138c7b70f622fe426282ad0f662ff43d383db079607b441a88370fa21f4c48287f510d223543bc80e707821aa405182710536499a594c7b70f622fe415687b517f61e9c30483dd07b603dc013804703da282c41c853f0faa23c43954ac98f622b245d087b317fa1edc5fc860907ba0f6c0dc8203167a03dc3e189be961b1edc3da862503ea190a564c7b50f622fec3d98bfd0d9e2b249088dd295931ec43d98bfd0f6e19645fc4a01902a241c40048d78faa235a4d1c3d707a21b2417648958c120f741ed83d1000a))) (q (ReplayFast.packedGroup 6 0x130429d86230c3e050c16e8a0f009e0c8c075872b09620a6c4768c19173623bc33982a311aa1aa216ec7b30f62012c30485f907b60f2c232804500ba016c505805713b212a41498b0518322e6c05286731989050e1e882510f6e1ed432482030f66190430886eb0f620f742ff81771522050c5078465008a276444a87b30f6218242ff8b5100ea0bd46488c7b08e208dc0348c82828709443da87b30f622fb401386c9185e012c3d38323028509463d987b10f6a30bc1ee83d70c0a04bc507853f06461b243d3872b11e622e4403819f025229bc47688ef116623ac48388930c1217fc1ed83d11b7e2c541f08bfd08c605dc07b8a9113b20b740178077174e2c5c12882f488c7012c25e87b30f621e9c1ee85ff0bf20f440368db502e62a442d385f108c610b42c68c290ab615846844b158f661ec43d386c907ba0f5c302812f141e1ed461789d70bfe0f4460e83eb01fa2a440bb808d00092a3e3da87b10c421c4a537c7b507ae1edc1ed86490c82189490882048287130429d814294a70814321481d8d6a1fde3108614876f1edc3da86090bf212bc255861f07fe19020b2c1a1014e173407287f10fee244446c881d103206141db8164941b148c08c42f585ea090a500c41b07cd275e0cf83230a7e049c5e0872a93471ad430a484190822a345378139145d21064208add026a2f924c2c6230c29241609c8d1c914b17fc1e883dd02ea012c3d987b1114a2a443308a42914b0f74983860907b603cc02587b30f62229433089d91736306403a80a918dd229602587b1168e2c9c5528b4d0ce604d4688453184861f64298486786421aae94086aa909f106c0284841826e04cc57e48358c464c6240dc3d1102b0f6c12b47f38f621fcc5294801868608423f9c7b30f622e6c5c7884116d51f4609b8d1c8a631ec41ed83d11922095c1cbc397128e01f44c2439780ee01e452140e188320fa2025c7b70f6217fc1ee83d101c2012c0bb8a8e85eb1f64648425187b60f440dc825a821334142308c7681b70f441ed825104861f6435140d987a20f2c32a865106cd012e17a80d900961f4407087b70f6218242ff83db07ae0f441e5825b08e22d3c1cb853118f208dc641806924c6036c0848c1b07c22faa298c3970f621edc07083d107b6036412d8b4f0bfe182417a847107ba01d411c823f13ae349407b84bf80d2498a1cbc7b10f6e036402587d1120a1ecc616837b0b521ed461587a717421de44d18ba485eb036407087b70f620f6c1e8824304b62d3c3ec82db80fa3242085c0690009036606c8429021505260308004821b1f64121410b81b2080c41a40d98f6e1ec402587d101b6306c40a810b01b21ec43db83dd07ae18140978a0d01f62e9430483db01c203dc4eb8beb106a04240dc8075169d042e3d887b70c120f6c1ee80e101ee275c3d98c2d0b5206740b5807705b60f845f587b10f6e18241ed83dd01c203dc4eb860507ae04bc62580311419036e3d887b7114a1ecc61685a90f6a30ac366853709f61edc3d8860507ba0f5c07e80da82131ec43db860907b60f7407080f713ae18141eb8c430062036e0978a0c81b32c343d887b70c120f6c1ee80e101ee275c02587d1112620543d98c2d06f616a40ce85ff0bf20f841218077097e05a463f84630262041c2168c9d0b22206a025c7b30f621edc616837b033a03843da8c2b0c120f741ed880111d603645d2804b141a14fc1918129024e009c07e80f71836275c0178031162a2fac06d81ab03722d3c03a82a707c2090c25f884e81b71e9c1eb83d10219012e07087b10f6a1edc30483dd07b6012c4eb80f7008a011c324404b8f621ed43db8c2b01b6308c06c8ba502160424190804b162904263d887b701b22e9406d8c2310ce06743d987b10f6e30b41bd87a702160f04458804b0211043617686c90e55042699983dd07ae181409780d500a211943d887b50f6e30ac29887b3185a16a40ce80e10f4e18242fc8109160217241ce85f1172a12fc25d82db182a030421f841b095504263db87b10bf20f740848095071e0e5c5f48b95017a051a025c3dd07ae1814097802726661ec43da87b7185614c445887f30f6630b42d4819d0f4e012c5f584c30be24c2407385c9184e028c580930702920012085c0e10f6e1ec415582a705422c545a78b9510aa085c23240db8f621edc43387b3185a0dec0ce87b518561e9c085810f021a2c0404a831907320f043d887b701b22e943da860507ba0f5c09780db05ea275c022864885eb03843db87b105560a9c1508b15169e2e5442a82170009036e3db87b1008e012c4eb82ab16290366433881f10021ecc3d887b7185a0dec0ce80e10f6a30ac3d3860907ba0f6c18e82dd141a0bd42f385311846042c0878b01012a0e641e08187014603cc4eb80db0f6e1ec41dd80d9030e042c58040db8f621edc3da8c2b05ea14ec5f585311846179c40082dd141a0c74433881f0f6630b41bd819d01c21e9c085810f160202541cc83c1030e0aac06d8b150096310a17ac7b10f6e1ed4615831d0f6630b43678b9c85bb0c740ce853f01f6049a070c7b30f621edc61687b5185601b417a8a0d033e14fc19182dd174a28042ff83dd07a205cc0708db49b8f1ed43d8862f061a1f5e360871485bb1f5c1eb83d1161a0bb43eb8625161a1ed43db87b30d761ba41ba864107c2) (q (ReplayFast.packedGroup 6 0x1942c883dd260e0f4402d817507b603cc3d987b1042e344464a8cc51bce15ac6068a7d181e270c574873d00ea02945e78b41042a2dd210bc0690bfe01942fc859107ba018498383d100b605d41ed860901e62d6c6688d1d174a085c10d8b9d1742269c099893e974b327430485ff08e237742308b6e97432e740528a4b026a2dd25cec7b70f622bc4575867115592d6e0328b5b0ad615946848dbf1a2a2e7402287691a192e763d987410e7649ac5e9821f16f52e5639d8bf296b71edc3d987b11812303460786710e7a2dd410f8bce87fb0ff46c14b4f8c22183c3d987b10eba05343ad4b3d99fa35ec3d885ff0bf236442c889c58ad61e2460748a597ee2fd43308b3887fb187c1ed89c507a2095c308860f0f661ec41ee85ff07ae0f2c6c38b3d00c6019c658829919fa05d41fe8b5b08861d6c4528d910f123634317862d257a35dc2428b4e96b732c41ed83dd0c1203cc1e882570f6e14c43118d77090a2dbc592867116b649aa1fec0630c1217e421f84b107fa0f9a59ecd8707b60f4412b8c830c1217fc2fc8d7b08e211841f38b3d16de0ff42544b6f84861edc3d98a0b17e12cf66c3847d18ce35da505c66f166e19845f949c587b60f5c1e883cb00ba015c5a882990c4a188459e408794161edc3d98b7715d6304c05289c50112021c5f88b5b8cd22d0a5a8c60f0c1217e458b862909552cf695e8b3d1b192d3e1ee930707a20f2c9348107155a292c1b3813316c12cf66c387b10c1217e402e805700b235ec2578cb124d2041c2408b7d0f1236423f6c0b3000247ac3f64b178f6e1ec41ed83cb0d421a6c3158292962b067407e831f02551b7636e861495230aec0794a8f8cf610d48fc88ce94df17543d24a0f96b648545c14903860e0b541d3811691db131c97744cf899e16b430648d58f5e1aa23c0c6e70b6a1e0244ac7b306621b8c39b4177834a05da449c21525ed221615d82569093047c08d8015065e04ba404c6c109dd201e1bd87768ff72b9448147f98be617dc23847d58a861764264860c8fa7006c064471b8be22dbc0c344c1833a1eac5d6413b8002494c09d43ff864614fc2f88b3d024d0a8e02e844e808b01141ee86090bfe0f6c1e882a300ae017c030806302ea0ffc07b84bd8c1217fc1ed83d104ae11c429843ff885211c41f342a3800a006c0224251a492073205cc2810459011602284190171050e35f8a8e82530c840f640b9808a1edc3da86230c8101160a187b30f620f7430486050bfe0f6c1eb83d1008a03d44ec80b9025e05dc5078a91025203f41ff8c1d05460f845fe8b0d00ee001412882f50c3e169410b92f685471ec43d9860907b60f7402280f513b21edc3da8b0d054504a66398c4b01ae328205cc1430f661ec41ee85f9079602e42608b0481731ecc3d884bd00da18241ed83dd008a03d44ec87b5185e012c30285f907ae04bc507871b17da1f4c0178b170c6e02e46508ce1014a029c0948c19248e33ac2558cd916522c348ed47d3808a1ec43d9860907b60f7407a89d9097a181402587b5185e01b41eb812f141e1c6c5f687b7188e316462580a5014e04a405c8b9b1832319434b86428e3714fc26282af034200c407484130ff621c444244c19b6a065a25ec14307ba17fc1e88db502e502e605c87b30f620f5c1e88a9101fa03ec60e8ba707c20bb40dc80a087ff02e43d987b107ba17fc1eb83d102ee0bb454880fb174d0116214804482531ecc3d886090bf219b424284b1183101163d887b30252283c3da87b70c9207ec02289d90547490c128c6090bf20f6c1e5825082531ecc3d887b5185e2fb429d804b0982009c0cf83230252202443888850825050e00a814284a312c414d82508287008c3d887b30c120f6c1ee80f513b2050c3db87b50bf20f2c32487d5096209440e9829a84a31ecc3d88c1900962e6c33984bc82871edc3d987b10c1217e412889d9028611cc1ff84ab0546005430f871b0b4f097412887b70f6a0f6c1eb83cb0c86074c10282930b4e1f4c3fc924718a6035c63f47f998b2035c64347d38006092c377c46b0135169e65a92471959050e3d887b304a227643db83db079630640a18021097a0a6c98b861f0fa512f63d987b118321edc5cd86a101523312232c8b90ff109461ee860907b6477a0a1c7b30f62012c1ed83cb0cda19cc5cd8021053502e63d987b10f6a30bc02587a70d92050c9998a0f033e0c8c29f872b11da23bc3fa88d504a201b405c804113b20abc26286a901d219b4018802f17da2c5c31b82a318322fec23242a38c1217e41ff84b08173094403687b30f621ed461786c902864ccc50783230f4e14fc39588ed11de23543fa819f0096028c16e89d9017202ec5cd8c19054612e433986a885bb0abc26280e484a31ecc3d887b5185e1b240a19333141e0c8c3d3853f0e5623b447787f5033e012c1ee85ff07ae0f440bb8a9104a2276415784c505ba12f4051801d01ca039c03a8077006200bc5a88bfd17da2c5c98583e10ddd12f602587b10f66050c12889d9055e1e9c3da8c2f0d924ccc50783230a7e1cac47688ef11aa1314354866d0c1217e41ed83cb00460084258829b109111963398b9a88c7067c09442dd802a050a128c3dd0c120f6c07b801301e5050e128842904a20dd436487b30f621ed4617804b0f6e1e9c30485f907b60f2c5f686490c82) (ReplayFast.packedGroup 6 0x1ecc6b98b2d19f1021e05e80a3042e0ff43d987b107b60f2c2168a7f16a20a640438059169e053440d8b33097a0b6c1358ba516fa2dec39d8b74897b1ec459b8b46829b02f405183db07ba1824043805901e62d3c1e58217085a2d4414c8a7f07fa1ecc1e8930d029a206c25e8b33166e0b6c5d28b9504d62d825cac2090e7a2dea59bc609085a17fc23887b7166e2d0c58e867117dd2cce04380590c1210b42ff847107b602f405183cb042e2d4414c83fd09022ccc5f782db04ce2c6a40dc08700b2206a5a0c26b04ce2cc63128d68810f0f6c05e80a30796085c2168b51053229fc1fe86110c1e1ecc3d8806b1662041c3ae875b066e15545998439111e22b44228211042609ac6e7865d010d2cce240847f1ad218c46d04b3187b6028c1e58299085a17fc2fc83d106ce16445988b3316c22f3c1358bfc966710b42ff85f90b220f74051930709022ff456a80ab16c92cc621685ff0bf216441ee80a3260e1ecc3d88bf704d612045ce8b7d16f62dd4482c73d120902f605e8a7f1662017c0318b3b1aba041c5994b3b8c1217e4315863109512cce598806300ae18242ff821707a2017c05e8a7f1a0a0f740ba80bf0f6217e41e583670b2236f4420861f1b6612a43c4862d1b712cc605e8a7f042e0ff4308860f0f661ec41ee86090bfe0f6c1e883cb19720174033843f088e03cc6378175194a1d6c12b8cc119a20d9c2988239165b0d0c5f5873b166129fe30485f9085a187c90d481588c208e460e43bd885a17fc1e883dd02ea12f430484710f6e1ecc2fc83cb06ce164440a83bd14fe04244d28a5f17921f0c5e54109885a04242b58bc094ff1edc3d98c2a877b2054304842d0bfe11c43d98209077a2db439e8c2c902b10b42ff85f90b221ecc40a8109178215ac5f54815885a17fc2fc85910c1211c46178c2c877b10b408483431781036e30485f916a212ba05ec0db077a017c0318815017a041c4db40bd80c636cc02f8d050bfe0f441ee805702ea085c1fe87b10bf20f6c1e583670b2236f45058295017a2e9a505cd051b7a0d0c2ff85f90b221ecc50587891b7218bc6ae826914a32d9439d8b6894171ec402587f30ce62f5240acd05042e0ff430887b70f620f441e5862b0d42357412e810706ce36f41a18213107e1f6647c82d510560bbc0e743bd81b6085c1fe86110c1e1edc3d987b107ba18242ff83db07a20f2c58b8299198a32e402e806701e631bc0ba83bd198208e43ec88150eb6110c2988a0b1675205665287b107a20f2c668836706862c64599867516591f663db87b1072e2c9433a867116850ef61e8805d042e205206dc21707fa184430787b70f661ec430485ff085a30a45a0805700be11c430f8b95020e1d743ad83370aaa036c1218437111e22b4422821104260b6c33a867117e10b6e64a82391b9d036e2ff83d107ba05d410b83fd07b60f2c5f780db04ba0a54927863108fa321c2308d9c81b71edc5f7842d042e0ff41de80db05b6493c592866f192201f452842db8f6e19d4338926b14fe19a416d40db8c1217fc238821707ba0f6c25e87d901b603dc6b281f303790ef63db8211108a22b44478439077a19bc33a8b2297df32542308dce877b1ec402587d9077a2c9a5cac61f0bfe0f441ee805700be05d4304842d08e2085c1fe85f907b60f2c1b3859118862fbc5fe8b9518361f425cac7b30c1210b42ff847104862e545d24bef84861edc5fa8bc717de19bc5fb4c43885a17fc2fc859107a20f740ba87b70f622f0408483430ad62f3c5ef8a6717ca2cbc337807d192930be5958741167130b621685ff0bf216443048471193a34746ee91c304722cac09c8a9c98572f7c5338be30f8626b2084c1091a192fae597873d16952f0664e84611bb92d06614842d042e0ff41ed83cb16a20a646628bc100b22fac10b83fd18520f6c2168b5107960a646628bc100b232942ff85f907a22d025e0ccc1085a18242ff8bc108e231bc134823908c22c6a614c81b00ae01646148beb820e2faa614c81b00ae0164652861f085a085c1fe85ff0bf20f441e58b4186ce16446688b41068615ac5e7481b842e206a611c3d104ad307693b82109837189414a4c19801a020a60ac42d0bfe17e42c88437086a2ff43e8c7d1182719d4339804a8fa31edc3f9866f16ce29443a087d097fb34442b58de697ef34441a18de697e711f43118cb497db49a45f5c625195926de3128d5c92ab26344db80ab12a9085e3d886110c1e1ecc10b8be986c21d725e0c6090bfe11c42fc8c6f197232b4660862b0c6211842578cc5196a11f45b742178c3e085a5d6cda91bba11fc2308bef14ea04d45704ba18c1217fc23885f90b221edc3d98c6f197232946688cc10ad61184452421780d217fc03285f90b220f74030930707a2016c0ba83db0c1203cc3d883cb095e085c6828dbd197236cc5d0821f05362e9e420862f0f1236e25d0c7b70f622e845d38d5d04de265c4c7866f13392e9e3d886310c5e36546dc84850f12272a5d0c7b70f622e8405380a9156619bc55c421780d217fc03285f90b220f74030930700b60f6c30480f30796085c5a0848108fe34446f38da10ad618c414d899596b6256c055899496b7029c0548ab096831ec41ed83cb198a3294668847d0ad632d4318862d053633343c4804b0ce62e3a10bc0690bf2018430484af0bfe)))) (q (q (ReplayFast.packedGroup 6 0x227a5d8c2350421227e312889e974f2ec437a8c02974b0c2c08f4b958002084c8e687c0913f022c311860f0f6218443d9875d0eb6155430f8b95066e0d8c0838d6f1ab22e946ae85831ac21444271889f119a210c1098c1323ad2e9623e924f08724c9c44788ad108a185c1088d6b046e48446904b959ad20d8c083408b81162414658408b8c4a022a598c74924fe138a045c6230c420f6c1e5861f052a2cc4045808723d2021c30787b10c1218142fc8cd1198a32b466684b1196a09a43c484550b0a32f42978511170d2e260c4811e96bf304c3db87b117a219c45ea4847908e1d244318900966324145984b598f1219fc8e488c896a3073c5a7c2ef05a92d062858b369677184416a4b3787f22cce000887511f21ef2598c3d107960d9c30f87b107b633446628299194a18943108343195a3334934878916d5283e47c92f481b722b445084e28117022c06d8cb90c4a187c50740db8c42036a596cb670e7a2e4a592c7b30f622df45bd8b238e7a1cec92740db8c4a036a590c7890cfd1bde3da87b10ded2c6660386711801036e045861f01b6283e04386090bf20f6c1e582950c4612a458b46f7941e1bdc37a86f316b11bde3d887b5141e025437b8b86962f006c0c480d294ff19fc463c8f9118d294692581ce81b70f6c1e58cd101b6331466682990f122fb43d88bf316f926de6f48dbf1b95262660f873d1841241604391e88fe7142c1fc47d18e821cfc022408b8bfe17e41ed83d107960d9c2c8808b017a36446bd8cfd0ad6187c6c387d10c6218b414a82171b191f466c38d7b0f661ec430485f91aee12a423e83fd828e303c39e8c0c817b17fc2fc859107a20f2c1b3861f017a36f46d983db079618943108295042e36e205ec623017a187c2ff85f90b220f441e583670f6218241ed84a907fa051c3128621052a487c5b28b6b0f122ff23e1cdcf08fa36721fec3d107960d9c1ed8bf70686189431082951a32085e3c482da817b377430f83d107960d9c05e8213108a22b444786230f6e1ecc30485f909524c945e98bd10cbe10d205ec61f1a3a17fc2fc85910c461ed43d886090bf20f6c1e584a9264a189431082951bde2de45be8b750de61bd409c8b7316ae044c556408b8bfe17e42c883d107960d9c0458d911af633f42b5861f1b0e304c10b80bd179d085e30485f9243502f660987b124d61cf4607408b87a20f2c1b3861f011617fc2fc85911b7a34146d9834304d2304c6ae8b3b028d022e30f85ff0bf216441e883cb06ce182404580bd042e0ff4609921b028d0ff63db87b31b9e2ff45978bdf0cc22f8a0a3c7b30f622f3c5ea873b17a5022e30f825d0bfe17e42c883d107960d9c11780bd042e084442288ad111e051c60a92d70115051e1fe843917fa15ac0a343fd8f6e1ecc3d8842f17ca2f7c5f186750cbe373a10bcbf70686051e134862519f102f630f8de704d218946b9408b8f66090c5e5873b178d021e308860f0f6e1ecc3d883dd0c1217fc2fc83db07a20f2c10b83fd017a028c58b829901161d743ad8b4f028e021c02e8447088603cc0ba82570a621f0c0458b4f020e2c5c598408781162d3c0838087136d022e1ed80bd01460f2c10b8b170532021c1fe87b70c1217fc045805900ce322c06d8db304d61f442388daf24ce08e450547d1842e022c1ed805918450b6e3d88045171e1cfc5b5414d8f6a1ec4022808d8d962e62045c3db017a028c1e58217162e0a641fe87b70f660f7430485ff0bf20f441b3808b011a0174079817505b612c421f84470c6214c4482814d04d6262405e821707fa2c5c2fc86090146022c04682db096218c402e83db07960a6421f844707a20d9c1ee80f30bfe05d4298814d1036241413584730c220b541778a7f24410b6e2ff83d107ba01740ba80a307b6182407983cb06ce4c1c14c87b70f66294422182db04d61f443f98a0b131e292c5b08b9500ea327216dc5ff07a20f740ba8d1117ee0b6c51c8a9b026a2cba528c5ff07a20f740ba80a307b6182407983cb06ce4c1c14c87b70f6614c448287c384d6282c4cb8b7716f6263c3e18a4a932f19bc4cb80a71565282e591866f163924162ff83d107ba05d45fb8c9505b62cac51c807712ed023604583d1042e0f2c1b383db017a028c58b8299010e0ff468280db1b6636f40358daf04d6282c1a18b25011a2d7a045c0bd0146085c1ed83d101162c6406d408b96420f4410b83cb06ce0f7405e80a3260e0f6c58b829907fa1ecc2ff808b00ba05d459687f314a21f445ce8b7b16ea24145b04a518f66379c5fb8a508fa31fcc3db87d10cde2e22596c217162e02f45a083fc81170f4410b83cb06ce0f6c05e80a3162e0a6404383fd1b6601ac0458a0a9643085c2ff85f907b60f442c88b1980ba095a58bc0bd0146085c1fe86110c1e1edc3d987b107ba18242ff83db07a20f2c3158b51162e1a5c02e8067087e111c07981750eb6095c1b38531029a206c1338b1913132d9c5238b690f86262258cc0bd042e0ff431580a316a201743d9860f162e10fc34b8067088e1ec4308875b07b60f4412b83cb06ce0f7430480f30bfe05d4298814d1036099c23982d505de073c53fc831115a1fbc05880b314fe04e43a08d1c94ff1edc3d98b89171a1f0c527481b98fe08e46b2414d87ba028c983814d04ce2c6c5908a9916322c9409c8d0c829b) (q (ReplayFast.packedGroup 6 0xbc44d08b7f8c4235ba4d0c2f1011609bc43dc61f242d0bc631189a10116028c3d886090bf20bc430f84b11ad22f1c5be878917e235ca3b6c58508a90bc60a2860f263a022c4d08087045a028c30887b70f6a1ecc30485ff0bf20d7c30f86490962103417882c50dd62e1c2c884511626051430883e109d50bc62fc86090116028c25881450c1e4c7404386110f6a1ecc3d886f705e20bcc18c848508aa36a427287890dd201145cc8b7f0d9a368a179cac516ad0bc637b850b0bf2182404580a309620514307931d010e18443da87b30f6230f46d08de707ee21d443d88f9115a22244188c09039e072c22a82f305e213943748de1158a11e43b686f5008a1b345bf476d8f6e1ed43d98b91172e0ab43b64ac58f6a1ec45be86f516f1268631185f90c12022c051861f0962021c307822d0f620f741ed8bf106be4c1c4d08d69178e35cc5ce8789014a272c93180f493430f7404580a3010e183c116835f260e05145f887b50f6e192420686230bf2182430f84b1045218443d9826f187a36846f38ac50a160fdc43a88f911123024228845524ba13943748de113422c4e08a80049343098c136826f0f6e1ed43d989a10e462c4c05480ab08f225844ae876d8eda4a0a589c7b30f622c4c5da86cd175d2c4e0e286f51625302618c8db317fa10e2562c08b014605145f885f90c1212c404386110c1e17fc27784eb0b220f842284a97828a184430787b30f62160c3ad48e3919a238a47ec8cd11f9268654b81c5158a02944d04a97952e02944b841458c460512603c7b50f622df43798b78828b18940a24ae795ce02944e04ba7974e301a602cc291bc9256605480ab12b12e162fc85ff0b1e181429787b70f6a1ec412e8b8517ca2ffc6058c09181e1bcc3388de4970b227c5c28de6980331646c64be59b5230546f74bcd98ca35ba59fc7b70f6630046028661167d05163108144978f35642428d68970f17e4304808b014612c4043860f0f661ec422a831916fa2dec5ba91c50e7637aa5c0c3d10796041c1b343199886308c6d041458116028c308860f0f661ec430486050bf20f6c1e5852f170236946b78dcb170e0a4c30f84b11bca121444f850d178e1ecc0458d8d04ce2dec3da8b790f622df43db8b770f4e0f441e58def0e7a1cec5b0925b16ea0d9c0a2883f149623e441592210d960c6432c932c970f2e046d2808b0146021c30786090bfe17e41ed83cb17e237bc30f84b1053608b41af858f25222f625c2c7b30f6217fc2fc8c07180a2f6c39e858f06be2f325c0c6050bf214bc04580a30c120f6c1e58be50526187c25887db0dee0bbc5c08c2918b23194910882b11f220fc107884b18de48445c1848523e92e0e3db87b316ee19845bd4b818dee0bbc2fc86090116028c25880870c22183c3db87b50f661ec45b98b81170e2e145c1866f1ad236846e181cf08fe20c46d988ad08aa22842aa84dd09e21b3463bc6e91bc11f6e3ed826704de361a3edc7db1aa931ce13391fc98df3164425820f046e34d42888d2c98cb35642888d6098b335fc2888d7698a70fe4625d1cf107d30b61ed83d104a52f9630285f90a5e022c05180870c1e18242ff83db07962f945f8861f09620a6c114822d04960d7c2c7929108e230b416281bf0c6e0f9a623c7690089310e24084851b2930b604580a30c220f7430282d105aa0d7c983884897cb022c05183db07962f94615c61f053530562888dcc97cb18142fc852f0116028c043860f0f6e1ed430485ff07b60f5c116928d06be163c60a82ef058a187c258929117da2f94206864924c608125f6c5f90c12028c2588de71b4236cc614847f17b52f962fc85ff0b1e021c304808b014612c494886110f661ed43758be51ab236546d1826f090247125f2c5f90bfe163c302852f011612145f28bed04de2f52614cda10a22370a60ac5f90bfe021c946860f045a0d7c2c786050a5e022c37b8c150cda09bc6ac8bed1ae530562fc85ff010e4a34307822d06be163c04580a30c12187c2588de71b424a4460a8c2388fe36ca5ffcbff267634225ffc5690aca3412482c7b70f66012c612873d17bd022e045890517e31ec4308860f0f662fa2482c90517e12f762aa84e297b71ecc3d88c05180e1cec5ff4bd5a48a073a4c4c7b30f6226243e88bdd0e762f6a540cbd507f1232647088c885eb159c5ff410d8f620f7430485ff07a205d42388bef021a1e2423e8b4715020bd403e824297db1ec45f68d68982b370c9308d1097b31edc3d88de51b72372c23e856517b12f962fc85ff0b1e021c30887b50f6637bc6e68511182a4a4423983f910ea23e444d84df09e22f9260acc15264a36f260fc565183747dc21c4c179ac2498467c4c159bde373468e8dbd1823159c8eb4c0d9b4236a46d28d9d0f120114601c65900952fd63c48748821b36e46d7878902192fbe2ff85f90b221edc3d98dcf1b662ff45f788a497cb1ba45f24bf38ad610e25f8c62117e12f668e08b7493131ecc3d8898917b12fc66688ccd0c3e33143c48045009619646604b8980362e225f6cd6119f21e24288856918412f966f586171bb92f5643b8bd38f122f4647088c90cfd2f2e2398b3697931f244184b19982e2de43388c10913f1edc3d88b1916e5022e045889f0c4a1ec4308860f0f660f6c1e583d707a24af45e3c10717830d8c3ae489f8c42) (ReplayFast.packedGroup 6 0x212c17a88a112a2272c23e89c695574764564414785e2253c0a34a9780d2275e010800490f717fc2fc858b0c0a14bc6f28bed1989051e1fe810f07960f6c14d85f90c1212c42ff814700d2115443d822c828f0ff408783cb07b60a6c2fc86090962181429781471bce2f944af889e828f17fc2fc858b07fa043c1e583db0536182425886050a5e051c5ec8bed1095051e2ff85f90b16182408784a90c0a14bc4a888a1139611f40a3835f138d272e6dc85111b59271e304810f0bf212a40438b85248d26de0308281003a034a05cc06101710bc604387b50f620bc24d0c65313310bd630485f9095236f499285f90bfe1634302852f1b7a37345f282f51a3926663618614812b02543da87b1174d265e04384c0931300845d2488f8e924a8c447495f863211f465c421f810e008418581df043e00124aec485237d25462ff85f90e72162c302852f179a357423e8bda8f8b1f14000494f8c0a17e4297808707ba008418581df023e0a049979306914317fc2fc87390b161ec45ed898908fa0d7c6dc8bff0f12308243dc35f0b1d212e0878cc507fb01848f44147828e1f443d987b107f920ce2ff81070bf2164430484a91a3233346dc831904de15ac5ba472580ca0d7c16a811182ae044400246f581ae02c2087c0871652193c0878725103a1bd23f7c3db07ae0f44102825b0f8300546da47258c9e1ec404387b70d3611cc34e825d021e1aa440e91c6821f021c3278b29021e185435d86f59aca1b5630b8d6a821f021c3d887b70c9e1a74144810f0c121a6c2fc84ab00d2097423987b50c0a05141af822b0c86185492381e10d761b1c6d28da91b46366429781cb106220cc45688631142239c37a82cd05de1b5430b884a8dab1ecc4c486fd0aaa137436a86cd17451bd60dc861b1a591aa604392468c6f15a427045a7810e1ed43d887150e2614ee177850b14a1043e043864f021e1306363861487374a6c0e742f3915a1fba087c0870f6a1ec408782f18d820c3c38a410f8c121ec404387b70c9e1a6c2fc869d051212ac03485ff028a163c229845707ba4c1c12e847316521ed4302852f05e20bbc93186410c2a0b2c235822b000a08bc2d3810f1ade491c6d2410f85e6043c6ac42f3810e073c923883119c2321c45687e718310bc608f9333023505163d987b10d8a2fa2087cc171ae502f62b484e2811747746c340878c4a188c30f81450116028c043860f0c1217e4258810f017a0c645e38a970eda2e0459d82ef0f8102f6045861f021e17e430480a309620514043860f017a1db417986110c1e1ecc3d88bc0817b022c30f810f0fb617e430480a309621ecc1e583db05362dec3d88b7d07a20bc41b38b61017a1cf458e8b831bb902f630883d1021e0f2c045861f0fb60bc41b382d3017a06e461642f1828a184430787b30f621d743ad931d152e0e6a087c61f0bf2182404580a309620f2c1ed829b010e183c1ee83d1045208b41af930705e2043c18c845124ba4b5c260862110f612146d244c18f6a022c05183cb07b60a6c37a80bd0c1e17e430484b1010e0c6422a81450c221edc3d987b10c6e1304053899d1336265c379899309ca1b2c63b44c18f6a1bd43db87b30f621e9c4a68ab915662adc5558a15098a0abc2e589970a76130435488d711691bd655a80a71331043e178808b0146187c1e583db053617e430484b1028a136c3da87b316f22dec08786210d9626da087c2f117e2022c051861f07960f6c14d810e85e30f7404580a3010e183c30f83cb07b60a6c116835f260e08a42fc860909621edc3da87b30f620f441788319178e02a40558c1308a209b41318c3d1b42497496b847912c224bc4ae896312be0dec43d86f512a20b14941831d129d0bc6045861f05e218846b7826f1bc90bc61ee808b0146021c307861f07960f6c14d822d06be4c1c1148bf10bf2182425887b50f6217fc392859108a24974178882b10b21bcc5898ae690b32bc405289ca90572bb405289c68e4b021c0a2861109de2c4c178c08b0146021c307861f07960f6c14d8229017a18441eb82d124c64c2a04ac7b50f620bc4909809485e31bcc37c8bb2817b189431182f1028a022c05180870c22183c3d987b10c1217e430f84b1017a1db417985870eb50bce2fc86090116028c25883db07960a4c3ed83190c42043c6dc8def164a3632087c5f90c12022c05184b10f6a2de40a286110f661e9c1798ac5180e1c945b982c5021e1bac5c391c516a627fc27289d701fe2dc205ec08b05e2187c3ed85f90c12028c25883db07960a4c30887b30f620f4405e8a9706ce188416a82ef0f822df45bd8b610e4a1cf46f747c181161f6c5e381cf105623e441f87c11b5212146f347c190b20f441e583670f822fdc1a184851a0121666bb84851b0d1f063ed83db0796028c14987b70f622d9c5b5866f0426361a392c7b30f622df45bd8b61180e1cf46b98a511b5102f604582f10c3e1f6c0a286110c1e1ecc3d88319017a1d743ad931d07370cdc2aa8d55249e357205ec08b0c3e0c6417887db0bf2182405184b1017a18846c38b3d1b190bc631282f086431f0400042f18116028c1ed83cb1856188c1788b7f0116268417880a30f6e1ed43d987b10f4e18242fc861f09621884324887b1b4a10342428b7d16f22dec5838bd507360c8417b885910e21b2c47a87249343))) (q (ReplayFast.packedGroup 6 0x16043e984cd09512b162888bed1ebe10341fb8877239a072421a843708e615545624d118c32188c01184191a7e34ec6884d158a16008c3dd4ce199a2345430c909519c234748468d5588fa46b443b81c9194a10d268ec01f1ea6120420c8c9d920e327268cc26b041d34566688619212a34548468be988fa14446528be89a2b186468f8d210c461064688c7bb080e17649808c649a0b124c63247bb8c461eea675c00b0f91338628880232119087e10f843699b315542b384b29047208c1e04cd18c3e192c3684c29a45a30a41fb4cbd8ace236444d889d239e07241fb8911086d32e62399204994b115c5ec4bdd9eae2f74259485f9046217a650c9070869327621a888d24522ed65da83e89917099c0e74c878c96185c97c90b498ef46cc1074489891222644584c6f8c2e425a632c3e907ce15042d9860c98b319143208c43866a30f62a28736985b18648464c2989be308e2068c2189e20fa260bc33724b5305619b8b4e981b0cdc1674c0b801a1f22604c6c5253d301e133820e98032b243c94bff88ae2fee21783eb09e213725f8d22d23f2159c1ee4bef83c206f25f6c47f17d3480c21a4bdb87560f7a5ecc3e707d610342788bc187ee2ef644584de976b13c426f4bb38f9a224421a4baf80121f325d6c1890fa52e961a782d286a70d4c5d24ba785d207c40df4ba586ba0f7a5d1c337042123ae475932b0ee92e8623783ea973b00243e44b8781ae020a5c2c7870d492dfe97c8ff296f30bbc9944b738872142c239840a96e3159c203840908e6142c5a9c439254e236259ec5672552236259dc7e710892ca614781da962f11cc2034b1581ae001c19087e501052c4e362830b05a92bc6185932895db192c31492f895cf0dfc12b4ac9916e245a562c297095a097455ac33704252a467b88a6f85ce27b6362836305a527a602f91e887e30fc44afc43512231034483c45707cd23e650787bc91df106c00c804e91c3118421a48d98ace138a466c0231b69230623f83f890cf1bfc27187870aaa1d921dec20707790ab6156886682cb12ec0b243ff833e0ffa45ec7ab265922ee336895e917327a44f6476d80ce1db245ac10d180122b629c8b14900f1eac4034871821a2ef2431c08717f505ae0ce816a8e571eb439547298f5a1ca20b4c19d02d1059e0ce81668f231ea43c847938f521e4a3c7c7a90f1d038e0d080e28e4f1eb439340e9834203a2072c1a101c904ae0cf812a824f067c09347758f561dd23bcc7ab0ef11dde3d5877690c321c4430485190e22142411c8b910451f3643187cc8fd3218c3f44811915a20423f3c8ad0fcd226646c88988c3b23bc30e488191de2202454c90711512176483885c914f2444453480f919a203a3ffc8cd0ffd22ce47088c08fcb23843f247df91f21f7a30ec8bd0c3917c645d85f0916322d42f848af916617c2436c8b10be121ae45785f0878321b41e047b990d60f02000c7b900011f363e680008f7b1ef40004181833606020c1c19b030506160cd818481cf068407341878336061a476c5d311d9272e3d88a6e8f031ecc3c049c783522a42449c37f11250b760d082dc938b1ebc99c49978046482a2d2c0870b492546196930a929f1ecc96048a1982649aa07bc1a901ed03c60d480f081eb06a407a40f3835203ca0b8c1a502e105be0d2816e82eb06940ba46b38f6e1aca097c1a7025d1e163d987848f4b1ec43d247378f6a1cda0cbc1a3032d1e8e3d887a28f431ec43d0479f8f621e7a3cec7b10f391e0e3d987828eff1ecc3bf477d8f661df244fc069252121ee0868d7690d307ac1e08869106f23bc41b486f878217c496e886e90eb18648b4486590ca0f02425c3c110e221ba419c18901951fbe00f840a8e4b015c075809a8967408c256c18926450f7621b84e105eb115c91f42f181d6032a14ec4f10aaa138214bc05f162d088e21c821fa54e138a0a3c5110aca46fa0a2c4b30bee12b20a1c297078e0a72086c10d1b8e050c0a38d9d0c2e087c6d14143821a371c3da810d010e1ec40a286bf0e2a0bbc0a1850b0f6e051c3208643081a07841288d650c2e35ac10fd21123a904360a2808713420432087c8f910ea46e204ac5f90c1212c46f28cc506320252086c10d161a05141eb83d10d8e087c6df82ed05a504360a2810f010e1ec430485f907b60f2c0868da11b5236946ac87890d8e185432a83fd095232d414d831902e709bc5be410d821a19540a3410d810e1ed43db81470c86184c08785ff0bf20f6c1e583fd053604342c8806506be0b4c11281b90fdd04360a383fd028a021c3da87b70c860784320840d0c26182408785f909521ec427787250a16043417782511ade35cc6b48d5d19f232b45e389c4821b051c1fe85f907960f7408781450c261c940cb84ed07b60a6c04387b50f6e190430484a90bfe0f4416a8223043a0f840b9809f17422fbc178810d106635ba178cdbd1a3a2eb464e4147932e05160a386530289051e1788147021e30320a3c2f1129e043c17a81470caa21ec4af86050bf214bc2ff858b0c1212a404383db07960a6c44f8bcd17ca491c5ec826f0a2232f217ac147010e1ed430987b100c20bd43898b130e290bd60308609021e17e40a386550952021c3da87b70c86190417a8281003a2aac06642f5814618142fc852f0bfe051c32a858b0c12043c25486130e4a) (q (ReplayFast.packedGroup 6 0x142c8d647518d8642d4312850303be185427684eb05de1d4428586fd0e3e1ba26f2d08d212e11f4281843509d622242858de4a48b185c22b8461248a47645ec8ee2a48b2f647b04663886a198c33d52439eae476476c4db3a38e49149218631238e19b412e81db03be0bbc92384190f7620d40fb850b08e610d444488df1b65491e22b91c0a487185c6828619238e491c9215249912208e46b05243a392425a682c619238e063c68290af08fa34d412e8269212235de3128cd89a6b35dc32d86670cf6083c92888d09a0b18648e3818f249242443188419080e11cc6829243041e199c6bb4d0585e218c420c84070bb234cc69a826b1a0a3d6a924d1c7248f09a4922d243041e199c6bb8b178c46106458b5243908a47e43118ca0a3d711f48d691c50871327636184ed0a6e1d8c3b284ff0a061e142ed8c9c932f0bbc16845238a46265c20484c923d548fe12e8212a3d7102429b841f2385144e36184ed09d6144c8e151db8d86476c8f5521b8ec61d741d789caa42f1d943ad83830f09482e1c48784a3eb0cac39b449189222b12650c4191942101a4afc47f12bd471e30c91c70c2e47d436191df2166435c28184ed0aaa482c90ac4372427115c1f5520b9112473c275850b1165480e361928aa3eb18640c78cd12191257e4af83f4a3d713b41f185552569477e32586c32471476e1f584ed084a15e426751c78c32471c36186170c46185432591daa3bb140c1f451dba1ae472628180e0a38f063c864864b0c524be430b90caa38b15542858536866b0cd439b51c38ae615e43064ca188e632828e0c41907cd46ae3b18785193b0f0c3d24bd98a060faa2abc6c30d6e463229bc6c309dd0d4e31281f9060207720c7c619031e14dc64e8bd906a6155c00e91ab1bde3d5a8d5c48104d635da2abcbd906a614dc2ab8def88fa10d44448de5a39e46b22abcbd906a6063c30c8537193a185c85a86b7193a2cf46f28239204618942ab8435090227a47ab4dbd89a21aca1a9cbd9031e186429b8c9d0c4a142c288802106a6159c21b889124a21604109825d19b30c2c0ef4581866e2c4a1a9c0211a5a34a421690231bca08e42c0820f1aee2114239848123f23d5c21b8b89052e3364180827b06a516060108d2d1a521894336825d04d6076c0ef8f57064e07dc1a9858097b3063c30c8537193a115c6de8bd9003a0fac33384f109be226c44e91cf239a46b4107826b1ead2f666de8457031e186429b8c9d0c4a19b42168def108a2394333820f04220974135833703be0bbc37f867516a62f6481185811ead37be916835c9bcb3b646da90229b7b118422b818f0c3232742888ed9004236d41f5902309e2159c270889d1626473419b8667042136ce37e871f0c82368e26586b28aaf2224443888d1122237c45f922924a2137c10784f104ba077c17786fd0dfe1c7c33885570dd1321e21c855ba54e138229bc619031e189464e8da3190e368c30c85370472156c59e8db31dc236d48154db3a556063a64ec625004a106417884070a1632725dac88d245210642858bb48a6f063c31286191b4636cc29b8c87803a36f422b8c8717da3d7c32592f91b97185c7b04dbd831e36cc6d186250c32372a29bcdb31b46063c31286190a6e185c6de8dcd8f9a228c26f84f116ff1f3443e88b387ee10341f4455b9b66368c0c786250c32185c6528dbc8a6f36cc6d1818f0c4a18646e584570c2e14dc44d889d239e237c8e681c91166083c108843704ba0cdc2aa81db03be07ec1778b7f0dfa1bfc1fb871f0f0e1034320875f0d4e155e3b3866a8a6f189439c84df09c613c42ad855707d210342148b7f07ee21dc43c91cd0392238c1078211086a09741c8847308ea076c0ef863d05de1bf437f87ad0a6e1e1c3c986a1122e34e445b4b7fa166390c325800916fd372e1ae83e7113610348e783f7190d36f685990b51b73192c97c4db39b46063c31280250832101c64ec473193936b627884b29b47063c31286190a1614441788c87990e42ca6ccc617216935ee0fb81da99c305440d2816d0c192fee27b84de96a7159c5a94bdda54e10e23b0c2f3108912ce98f84de86bb48fc26f42f1804a1eea0c7ccd1040e338430c818f0ec20bc42598b3d17ba21148fc8435086e11cc23e848120463d5c02f8cd903120a5c00d835d01960ad414a4bdd967a09a41078213066e1974547847d09023d5c5ee8cd9086d2f76446922917b912ce13484570cce196c107883f108a231c9168bfb0cf50bc63b085111af60bc442291f9086a10dc24085550ace3d5c811836309650bc613485111af6083c109865d066e2a3c2408f5719b210dc17888889b2b10a41f44d7b8a2209a422b83791c86199c10791cd1f82357600483208ec309a468a87611aba35de21a8a8f112219746b0d251041d357620c862308e6347601184069a23106c1f44ac5882a101a3b0c4570cce196c107883f108a231c916867b085e1374278841907c51d7e3b086130ebd0bc68d788c7039e1be433c418f8c3234448598511194a2fb47af801b0c32344485986170a22435c6528d5d167a40ac5628bed1ebe017c69f8d3b1a3a08e477083e707d211bc23684f10a0a18347e4818f09be226c45191cf0f9a0fe4004847305e2392a6aec511167a40ac5628845245a2ed268ec42d041e084412e83370b03017c14b84ad0312) (ReplayFast.packedGroup 6 0xefc09552a98b561642948c063000949de1c58256856f0adc359526f804a077a8f6c3b1032d46d6361858709d93dae59983f49e9310343224bb585a60b4419b82ef23692d4e06980cb15230ad407b4a6f88fa10d23a8c091031e185c5ed8b5314de1d4454881c1037e08bc0f08bb51bbf09a49374bb5840e3dac94890fe9523185c54882691a6a11f4173915695230b9c87f475196a6319c41a87bb083211cc2ec83e907ce34d42a085b3098e09a43a84a6f831e02445a98a6f15212d4e33682070c4a07d45868ca103ba06f40df825d05620c941d583851a6a0a641ef825708e6068c0d4805701952a460c780910c2e2f6c5da8ddf03c207fc54882691a6a11f48f6820f045e08e40e0800505ce3c2402b8f849523063c048820715220704954851108fa2d4c93b8f48a5533d9c93bc6c524ed377e30b81bd037e08bc54882691a6a083c23e884517e20b9c82e4a919522144423e8b5305ce40fa548c2e721e529be0c78091176a4c545ed861714de11f469a825d04d232845484a6f94de3e1264ec5df09511fa63f4889097b712045d1c26b1a691d3e08b86638a8e04ba248c77526564bb21f8c8c903924734240826b0cc6083a048c18f2552024437884910c1e185c5d186c307e20cdc16a82d3193a486c173874f191d2e8e30b84910c4a4aa404886c3031e443428183e905ce4b72248c18f255202445d1861717b60fc6361842d040e4b4c1f88ddf05ce3e7c80b91d91e5208e42484e938f9608426efc5570d8607040df82d313da0ae493b820117020d6466183de87e3496c133883f108a473c8d791f9039e257c17783f105a12f6e3618615085a4b4c5ed875909da140c88681f5037e0b140ee4ba3a5520244361818f085a0cdc30b92d317462f6c6ef8e9305a60b9c00290171f3e015c79492ad847249a6006815b010a458e3f283209d27115c2308bd91e5247647cf4ddf8d86185c1338ddf05a60b541f882ef08fe073c95084349bbf185c22b866706f22f64749820e97b71b0c5ed916308ae49a416982df05aa0b9c8868f9f1bc2377c650827b255949a623f84351112473c1fa840d07d2140c589910ca2c71b0c1f583e717b213f427f8423221a37846ef860d0aae0b4c16f82d5060a07d465092b525c52e8e10392d725ea1b0c8b1842d25a64c1c5d1516385a60b9c934907e9747099c0e78831105a497c8fc91cd1746257c8b153078d862d3a97ad03d14de443296bc1f5161a32840ee81bd25ae06fa5d1c6c317453a4e7498845173a405a977c239001a2e9296ec1bf0c7e1bb296bc3ab070a0ac4192829907be4c5468752d3906a1eec20c85d907d20f9c27f84c708e2476425752c1a4360ebc3c285f30f494ad615881bca55b155c95652a9a3be0242935c64b2471499e2c3853697df08bc5f750fd8572095a5d3c4730d491246108800d0f9502460c78491012233445d390fd0c2e463492e81e104063a0c0e58dc1a35e4aa48034ba79b86370431281f5194207741d58617231a2e9c0df81bd24170e1415883de9a1318a42034c8f8eca1d742d7920a9853323c64683de97ff342468383de812312446688091031e2ed430b8bff03c2072c418882d23f24734107822f0cce070421a83f108fe49aa5ffc18f176a185c0de81bf045e083c41f91cf07e21444460926a87e30b9c8b140918c2e063c5da8bdb0a2202440fa910d07e2083c11782e703810fc641f8845239e30a2048cbb517b6144410381bd037e08bc1c2820f107e21148e788df23f248b45f883f1118211cc5ff9267086e0ac497b85550122189458681dd05de0eac19286fd07be1c7c30586b30c8502461588f6f207a0a5402f83a50762032c048815297b7367c6d090f10c4a07d465081bd037e07741588385064a2f6a954c0090f794a8e35b86e70ec54a7e30b8d12a50308e45d2c7cb041d155e36282e3174912462488cd1031e097465090fd04ce3e441038617231a155c940529b89a2494e15e86b28923063c12e8ca1092233449298511194a49ae288818f040e49ac30b8cbd1e9e41fc948c6b725030b9c0e081bf03fe49de8ec82d3069e095a935c18f0c2e29bc934c00500be3e7a933cca11ede14446509315197a40f2929d0f104ce3e0c929818ea4bb0b9c0df525393d2416c5f888450c2e1b145d19162994318946505249822e151c2974ca5994a2fb25d1c2e71745491617781cca48714441fb449184ba063c3118ca1176a12446e08dc321fa099c7c888350f76106424984a318c937162d9847089232bb4311849118ce20d43dd841909420fa41f385410b66185c6e2860ca3b7132c2034ca183ea076a5dac6230f762ed465051c7a5a61e4a5d1c1c105a608bc5d14de585ce0b42174c20105d206fa4e3c4d3138d36ce11c80829ac3080c21086448ea3357c306418f831e471c30c87511b66185c6b08d3508fa1204011801b1ead3586361826904d6358401090971bca140c9094db39b6634d423e8481215e007c7ad4db384d209ac848801d1eb53586012801f1ea534168fb8b3323d51d4630b8db31a0a18648e387511a6a11f424090b50a0634b469492432492476a6aecd6111211d468e386191a0a36cc12e826904d6491430b86c31bca357423e8c131a5242d43a8850311ca47e48ed4d5d886a22240e491cf11be1d4431281db03f6494c2818fcb1aba3932929c6c309d6))))) (q (q (q (ReplayFast.packedGroup 6 0xf5c1e883cb00864af404a881b23b235646b2810d07b60f2c1498cad0b4a11fc3ed8b82812b010c6ac8d6507960f5c1e883db021a4af46988375052632b42d2847f0fb602521bac0431a6235941ba846118fe01048ec4375808635643da87b7010e34c41e583d707a20f6c08692bd0c8210343d88375076e09743508d690dab11f43df43b79a6201041078d5d108a11f48fc8d69086e48d43258d730ad64c5467c43759ab20f2c1eb83d107b6043495e8293195a169423f87db1ab9010e3db80870f6a1904206810d0f620dd458680430d4248d4325825d051e48bc30483db01ea04341e882531a621b54351934f076e08dc6ce8cc108fe4d649bf845711ed0ede0208d31076e4dfc6da8cf48dab04341e883db04a634c436a87b70f661ec46ae8b43168e2d1432f93788dab34c41db861926210ede696847f1951010e5868d3100861f0c1db861926e50ede0218d31192a1f0a021cb0d0dae34c43db80870f6a19042068375161a010c1db8d3718c236740058f6a876f2c3408683b710ee1b542f2c6191a5911663da87b10bc90ede1e883db04a61ecc3d891cd039210d421c846108b215541db83370fa21d7c9a792d7041d0ede1098211053e228411b88968087043491740419a62021c3db87b507b60f5c1e883cb0006010c37b8023021a21ec6c192bd003a190c58683b7008232c40e9825308fe16945b78d8726ba026a37bcc670036010c43d810d0f6a1edc0438643038618242fc84ab10c632c42d293068087319c00d80428dab021c3db87b52371181620683f4897b1bac36a40958f6e1ecc1f88b7a80870254021822f1a62081c04387b70f6a18242fc83db07960a4c25585a5013a083c41f91cf235e190c32081e1081a34fc998930907e20fd46ce43f19aba197c5bb4095840e0f441ed8043161a094a021c021010e1edc3da804318ce06f4103801b07b60f2c14984bd0c1217e425585a5013a080c04a8d9d196a0c645c14095812a142c04387b50f624e143db80870f6a190400d820707b60f2c14985a5013a02542858605179a301445d86a8812b0fc40de81e101290fc604387b70f6a010e0218a52813b081c97a9350812b319c0de8203040e006c1ed83cb0526169430485f909561ed43d8809d0eb202541878716812b1edc04387b50c82103410383db07960a4c2d28d31012a0bbc0e68251105a367465a83f11b41025610383db07960a4c2d28d31012a09a437b47599aca32b45e38b3e8c0b18241ed801b01ea081c1e582930b4a12f400180870d8e185427584ef0cae0f842c3809b020e206a04ec6090c0a1edc04387b507b6190400d80f5040e0f2c14985a5097a000c2ff85f907a204543eb852f0d8e185416a86570eb20d8c276930317020f8404e881a8faf04543eb4a53810e1edc3da83db07ae294a37bc7b70f621bdc6b78da50d5211cc350921e897b006c25e4d3f839635a225ecc67040e021c3db87b507b60f2c25e85a50526074c32144bd8c1217e425580031a620f6c1e5937b053233146e78319008212f469f809a9067017c419532d8ca64cb29c2c6c10e254e0e633810ca3e71aec30a4daf97c604cc5454d319b5e47cc6d792110c3234c29c0c06502ad4dfe2b58343249d22963db87b311494df61858116a6f718242fc83db079612bc14c8a0aa6f32c8c6ee537780c208a29bacdd3046e36229b9cd3108fa34b2998c0450f6e1ecc9988b7aa6e3012c32f8044a6df1e24598536d80264c529b5c01700094da6033858508a51d863b080b2a6cf1cec56e536580d208aa9b1c207269e0d0c686823719e9311e6c89323188e36225b3c06904592d7e5af8b66a6c301742358450a6bb182422b83db07960a642fc84af010e1edc3da935d170609ac633864110f64d7e2069358a6bb182422b83db07960a642fc84af07ae0f44505825326ba35746338b0d10f64c1c95e535d961a1f6a69fc4571b0e33146ae87db192b2c34641c6191a7d2dbe30485ff07b60f4412b8471097a2e0c5b78c9504d6320a5b7c46104722dbc6c3535b8ee621ba9acc47f0f7d4d5e28583f6a6ab19a410747d7810e1ed43d887d6a6a7092c0de53518fb633129a7c3db07ae0f441e58ddd102e08dc6c84c7b80ae095a351c6a3269e349411c8c7aa69f08dc11f8c82a69b1e246f0523f8f6e1ec421a843708e61f4491f86a0909f0064427534b800e1f2a9a4c47314a135766ae8434a6474c8c6c35347810e1edc3d883db07960a54149849f0d354d1604387b70f62125c34d4847908e084a9a1cb0d05294d0613781ca961700642044b098f6e1ec45858b090cde2c1a99dd1f9086d2cb63db87b316594ce600c8004a66f012407a5333a65621b25c8d20f10892c665c887b70f6a1ec458c53318cde2e4a996c06506ca08b25b3cb610f6e1ec45b38b6aa64736443c48d8ca63b0d7c1164b678cde2d9a98bc565043d4c365e481cca60f043418c9306a617473c1fa5309890211f465a4b25821a0f6c1eb83d1079621c45928cb1257a4c1e3ed86a8964b4bd459286a91ae54bd61358269195921c643d8871164a36a2625cc4b041d282e3db87b114154b8e00387c8a5bb0b140e04b99a39a084a48ac8d712292e4660987b70f6a1ec45c8866f1731282e96b8a0b164d4b5e60987b70f622d0c3388b46a5a7005c0ed52b58d321e921dfc1a1116222bc588880301ce) (q (ReplayFast.packedGroup 6 0x2eec660403f8082021c30a803f0116373c0ba8d8318761ec43d383db07ae0f2c06c8337067e0ce416a830b052a2c6437b820d0e7a0b6c5be844109720ab458486cb1ba648441bc820481b300fc0458d83042620fc8d782a30082021c30a802106160b5499f80d88547010404386151b9e1edc3da83db07960a546b28b5f01b20a5c66091d1268102365b48b6b0e762d9201fc4730116373c0ba8d830082021c3da87b30f62185422282a32422374c01f8b0d24ca4c9c107883f118e02345c68b9716421f443698dd716d246ec5aa403f81160a8c9088dd30082021c30a8445087a05d4117803f08922c34046c0410f6a1ec49329327011a05d43da873b0d962e2a224cc910082021c30a843d08e6373c3da87b30f6218241ed80450f12375c38987151b8e142c17792651aca4c9c5288b6d1b3a01e424c80f313350a8e02080870c2a10f422480870f6e1ed430485f907b60f5c63384b10c860de45d582048117022c02080870c2a1934641808b0082021c30a864d242247fa01fc0410c120f6c02e809b054606f400280bb007e03d225ecb5d04a5027648a88d48117021c30a81750116027439d8c02813b05d404587d10cda021c3db87b50f661ec4022809d26461c5425e867117ce0b143759208897b19b4022809d2646021c3db87b507b60f2c25e8295041a11cc32080870f621ed4389866d07b60f5c1e883cb052a4af410685a707f621ea04ec66d00821edc3d983db0796027425e8295041a2e4c21e865b16d912f66e38175008a1e2458687da813b05d4022878901161f4404387b70f660974134867104d62f9c04e8dc7199a041e00e8cd8813b021c3da87b30f6235bc38a82c50979022e3368041010e1edc3da87b30f620f6c1e586150eb2041c3eb87151b8e0bbc14a808b242202741068445171a19c4612420d91424cc204ec1750ed21cf46b58269039e20b48e686650419022e33683db07961f5c6e382950f6a021c3d8871505de1c4c28581750c2a041c3ac83d104a6027450582371a4209a40e793310ed21cf43e7808a8faf05d40438615020e1e243eb87db8c3235223ebc175020e1e2490891f0820f19b402087b107b60f441e5804b008a041c330843d0882303c5a68c1304a64d0c5c747598082021c30a866d0f620f6c1e887d7188e4c8c908804b008a041c12986610eb11f5e04386151b8e185c8ea92111b111f0e22086148eb311045a646f7965a012a045c041010e185432a83d107b6094c3da87b3013a1bdc0458b5f058a1bac9ba8d408117010432a864d01151bde02080870c2a19343da87b31416370c6f086e90dd613941628b2e813b010421e8445013905d66ee81751bba0f6c1eb83d10796186490888168daf11ac1bc46a98932115204ac47301291a6e11c820e8cd3173c1d092fc8bff19bc3388d5c8b4b173c1d0886e8a631af496243f194262a7c09b8a9a877b13942c64375814e02946ae424381d6013a10bc65306ca08aa0bac6171bd504360b482dd16222062084cb0d1a6d041e9b88242813b1edc3d9809d16722d2c32f8b48813b08bc3db87b3237a2292020cc670081010e47d91cd042219a43a34041813a041c02181c3021a34c404387b70f6a1ec42ff85f907b60f2c321864102ea07842068b810b22042412e8295008211cc34d8613042e072c418882d24be47e48e683f70a164bac1ba84ef17c90dd608683751b0634341dbc34304250dd6086861706ea22d46df8d8886eb083c333923e842f1ecc6ce887b1b5234041a1856b17c6084c48288450cbe4cea020c10904ba041c02186a91b3a01046d441098bfe041c2fc809d02ea1644021810d170218243db80870f6a190420681c31a62042433684a90cae18543608217076e21c413486a8842f19b46099325042e487a084c5ff020e17e404e81750b22010c0868b810f6e34c43d987b1021211cc3508bfd1b9e379c6c38bf7077904263db80870f6a1904206809d02ea34c408480411b3a0dd468641098086041c04e81750f6e021c3da8641081a04345c0864303c21ec46f38da90d3a184c1fa887d249a2d3c0e640419a62010c083809d02ea1edc04387b50c8210341db85ff0bf216440208877021a2e043d98109068615ac1decbe30cb22412084c3f51a0101066988107013a05d402081c9086a10e48ec8108876f043443d8d9119fa0dd61fa83198ad648f204ec1070086070c0868d310f6e1ec430485f907b60f2c25582930d420c6404e8b251b0d041e08380430386043469886090bf212ac91b8319013a21ec9838cb0813b04340e183db07960a4c3db87b3013a1aa45bb8b7b1b3a19841f843199a624c2418c8cc4820f010c083817580be01040024043821a18242fc83db07ae0f441e58043095212ac0ba864b17720edc95e417582ea35cc6ee8b0d0c3235420bac3750f6e021c3da86410c8618242fc80430956043402083db07a21ce41de8b0d1556094c8ec93150c1217fc23887391a621ecc2fc83d107960d9c2c881750a6230bc0848bea877b1edc04387b50c82190c30485f9008612ac08680411a620f6c1eb83d107964af455591d9000a095c05f80c100be0ef21dbcd311aca19b402080870c96185435e80911add0dd630485f9008612ac086804107b60f5c1e883cb06ea4af48ec881a86eb043458691d90d45025612e8d5c808704340208d3107b6) (ReplayFast.packedGroup 6 0xa540644ce1a6360fd266cc1a9034a0262666c1a903460f641e480cf0196007414a4cc58a160462660c1170236008c2974cb58036032a658c1a903464962656c655103932466488d96995306a40d1801f0932032a64accbb0b0a328a648c58519fd317e62f8619189d321e1ea83cf07b20f24614858518e928360d181a71419320e39686ea98ff0074064416782ce319e0c18ae5102531960d181a5000a054400a8c4c98c3200c6764c4786f61dd261dc72d0c8d30be35d82d0984b02946534c138352069c0f0802f00aa3102602c32903b90ef6196832503b903462d585d10779033e067800301a1300e02f8189095a2ff60a78bf78b6205da36dc4210032101a12cc6430c8a153c19886db0d821cda12ac255079a09625f3c47f166d214e15784c511a9118e191853f08c6214c0734be58a8614ba5e6c0a5073a061a393c3230e4d2f1e00a811e97731b1c5dc82d517570e9c0cb851f17552ee636383ad0226065c5d5c5d709dd2e5e23583e6849f184c30781df03ba0b4416a83a505660cb41728040849b0934127804097270ebc2ed87110f491e061c48780971f018c24c84508a47102c34f86a10c96148a594c01d0c562ca25c6c64d093e1142188c0210622077a5c5c5d309612e0e0ee83ab064a00fa5c0c77f0f0a17cc2d787a50ec92dde1da85e3032d2dbe2d7878296db133407b4b5f848a2d7a5b5c22b045a0924122827f00812da60fa8331037d2d7e124862503ea08540ec83a3037e0c9402043d184960f4254fc6210a610f46114822b07a22a7a5aec5d50eaa1e825aac65507660ea45b34b4f8a9e152c1f44b4d8caa0eac1d18b6696970ecc43d4b498ebe1d9435b8784968f01a432a8a3b038206f4115837d15552d160348655167622ea5a1c5d1008a150c2a083e8967f041c2ec83e90a82011259dc3eb08a60f9c2a485d30b5613240224b2d8caa22ec44f8407081604262e88108964b17748f64a9f84964d4c5058a9f03812c662b28c86961b4ccc3ba4a9f86fa2a7a584c64f04512aae32a87d104520e9454fc2b300812a6e2dd817694a716dc0bb4a3b83820cb40de4a0b84964d4c19681c08dbf009436f4979803a18ac14781de922b06f41c281be920b14b408e48f783ea06f245dc06908a122d62b284e2914b0e1c0e048a18bbe1e8a43dc5df256921c619981168fb718c493742238aca088a05cc06105020074327862b0fb602e2431c5830a6d206e116837f045120660fd92d28213150c0844817890210e23f1c8e31195105e234841700891f6e0ed822907461f5e19387b68fab08b43db82288fa319549b247b785720dfc02047b583ea189432341f38352069c00b81f28f6733dc0ad8cd68f63068c0d3937c8f4f068c0d2835f029d07ce0f9804c8e2f06a40d187168eb30d842c747178502032237bc3cf07b2094a377c6c709d51b7e31884068da70a0c315822d0006077a351c5410d3b176402246838c4e1e543894083810600ec3ef87e28cb7160c22946338d8a0b4a306c2e7059d182636282d08bf3015c0758725013217be1c5930281e303dc07882b526ed179638491f48b4f192c30f92f8892317ac2f685ef0e7a0e5424845538a4a1afc275431d863a1b3c39345238bb60ebc38887a08a27144c03b807d12f1144e51d80791275133e2a985470e2d12e634186b288b31acc3c186330c96112697c8784887b08e46d98b3b041d0f7e36f83890c2a192c3c143db884a191a1ebc6bd251d0f4602d8229074a08aa1e5c5ad0b6613b219cc09f01320aec07a42db83f20c0c0ee403f807e482a156c03f0a45083601f8c6482eb00fc670414d807e144a087c03f2385042601f84ce820f00fc3ea4087807e48aa022c03f0c1901061ef803f808200fc32880870da100fe0208175007e184c9c18045268a48d423981070fa2042443d810f1b1a1afc6bf91bf2706042401f810f1b1a184c02080450f6e1ec4043869d268e142c22c410f8082011401f8613246a4e0c084934510f605d408387d108e61bc416d8d7f116a46fa084c10927060f441ed8041007e184c3db87b1010e011434e9347161a094c91a849f0f6a1904321820d020e4d8c35180670ddd042601f87b7010e1ed4320840d0082184c9c187b1008a1a749a38b0d04ba48d42399345041e20fc8e7810907ea34b2084c619008200fc30993830f6e1ec404380450d3a4d1c35d83d71ba5041e020803f0c264e0c3db87b1010e011434e9347021218640878b0d020d043e020803f0c264e0c3db87b1010e011434e9347161a3492083c109007e184c0228041268a179401f86130f6e1ec404380450d3a097491a84730f6a041a084c03f0c261edc3d88087008a1a7412e8041246a11cc9a293830f6a360c6ce81078426043c41f4045807e1aec022404b8aaa11cc22a40458672011402581070cb2374a083c17506720114156938307b60f2c3b48107021205321ebcb0d0c3634da0a6c3390299041e19c804502ea1da49c18d83010e0974993826b020e3302156c2ad1b9d0ce601f86c10671042630d810905290ce60ba803f07ae373c35d861706710f5e0ba803f0f120f5c35d8de887af05d43c4922286734d346f442db8d8e00fa156c7691bc10a8e6d78afa841b18241ed933681b304d4536403f8082021c94e8041010e00fc045c64d0c2900fe0458dcf1b06010401f932704d6))) (q (ReplayFast.packedGroup 6 0xdac0d481a312b602340cc81a5079e182c30083d9068a0a841578ab115ee12e4359863d0cda1a2c3448adf15d221045a484c30b961e0c3c983bf15910d16071813306d606a40d1895b06da0be40cc8ced0782200c23289eb15be0d1431f8af890cb1dd457d434581c604cc0d182f90352256c0cc836b06da33b440183c108ca27ac56f863d15ee219442d884b121a23d41e78601068a1e14364872a868b038c1b68133011a068c0d283cf07b20efc57d88070eea1b3c3308abf07e206e41298207068927ae01884c30f5b04ac3b8c15b01d10dae0d187af0f5a2bdc31d8af881c70be40d481a3033206941e78601144e250c1c980e315161e141b586e30dc2295c5418369063603fc29c8c33097a28cc31d8a87055e33b4401812b006218fc53944bd805e0aac630812a86d706940718a8b05f22a24191853f034a2a243d68601079e1e0c3c286b70d92068c51383930352250c0cc860b07b2169c39586b311ea2a1c157884b06d60da451f8a57054e1d94307865309790a9e2fd83c90e9a20746b940e38346069451383930352250c17c860b0ece0dbc0718a89064614fc3b8875f13d60a9c15082af147e293c543868924a527ae3b3875f0a7e0c8c3d585fb03320f2442588f50e521bc43d289e38c961e3e36287628ee306940d1808d0bf60f246ec878f0f4221040d181a5144e173c3d581a9128606644f18a87055e1314425886f11ea1dc439549e38346069451385cf0f5606a44a181990c160f64359866d0f26244c48b891925b2212c39582a10ee2293c45b868b097629f23c7c7ab034a06a44a1808d0346066430586f10e5223a447a890f10960a9c15082af147e293c54392530d1219b43c7884091e31b0442bc2d50e222022071c76705f2038c3af808d034a06a44a1876f18d600c40178a730c7e28ca3b7c0150ac710a40d481a7009d0d0602a802f18d5038e3b386070bf60f541e480e30f4a1e8439b864b0d6e1d8a071c1a3034e0d02046c5fb03460f240d38739011a1e8407183418e0e1c1408d40e3811a18041e787390f06068c0d280e3068204e409b873f14590d0639c85fb07921e8437887a3035206942e483410ac604d449c84c5097629a43438a6086830d042ac476b8352068c4a982af15ad17260d181a515b204d453540d98346069406c45638352068c4a984c509762b5c3438ace8ab3068c0d281a713be04d44f543418ac6156419dc19905450bde16e815b024d038e39c85fb079202343d086f10f4618041e7878303460694071833b06821dac17b8a8902662be217bc2f90de206a40cc81a50f5a0c8c29f872911d223c447a885711ae212c3b782a313c604cc2e685c9128629f454282f705421a643888a4493c719b40d481a312b6214c1508af70d122ac23b7c66d0352068c3b7813312b6214c25d8af70d0e2ba23b7c66d035206944a1885309762a1c3438a7c8ed70d0c30083cf0e721e0c0d181a5077e2a2c3b5876f1ba2360446ec64f10390efe09985a915f50be60d181a5034e27bc09989e285471eb4191853f25b5038e33681a9034606640d281a715aa26b45f18a67140a2f843d585a9064614fc39488f111e6235c4298bdf0d0e2f3c2e684bb116d023630083cf0e721e0c0d481a30332069430581a710821ea41518dd315aa26b45f18a67140a173c2d482f911ba0a9c15782ab05422fac5ef8b0f011a494c31d863d0d162f845e28bcf0a7e00c426180a711620efc588815b01c523760d28a670c020f3c39c878317c616a41bd81a315aa173c1d081a7140a06a44d687a90332375442588f511ba2f7c6ee8be10c722f14261853d10dd377630083cf0e721e0c5f181a7140a14fc365872a91bb066442588dd0352214c4d64dd583462b542e781a7140a06a44d687a903320c7c1918b0f17c218ec5ef84c50c7e23545e288db0a7a22da17cc601079e1ce43c181a3034a21041518dd30c160f6433686b317be19c417c808c90d32b940c347b981ce2c443dc42f98c020f3c39c87830546374c30583d90cda1acc5ef81a9135a0abc3c481a315aa06945338be306f6173c1d081a7140a1ea40cc83c91baa0a6c0e18869161e07445d4831710ca215c17c4869855e00bc18f88689bab19b40d489ad0c160f643598bdf055e0694533837b034e28140d18ad50332028c6eb8ba90cb20c3c6ea4dd7862e208c0c342a3834606943a0873d0545374e0d181a50e76036606c8ada9b9f17ec305806100d212ba6e3c1a9034a0f3c1ec825304b6016c04c4dc39a0631d42308d0a9b7f11ac9b08453171e021c1f34bfb8a222fea6d4c3b30d2a0a6c31787a49b4b0ac412d4da18b624c0a6cec5b10bdd36461a682d29b1b0d2c169419d833a068403f4d89865e361e2a6812e9b070a040ed4d7f84d619ea6b9c7a10b4e1e9245dc655117535be15d80f69ad7141428380449ad3193c144822c9acb1024264840a8ec31d841094d5988a6131c22a4d518b5a11c2585c41b161535262408c1a9a830d7c3e8476d8eda161469fc61309dd34de1428277008134c6169832505a934b6235844e9a4b194490b47d7888a10ec2238b3a87470e8c0e087d7037d0c6623e831923591a8e26386c307961b0c29b86a309d9348627e83e89a1b193422a4d018aca138493f874699fb16d42dc83ea90bf007c065434987260d2442f818499f3188c20c864499eb) (q (ReplayFast.packedGroup 6 0x21043d48601079e00a43c286c90f062d242ac83230a7e183c38f81a9034a24e453484c50332190439588f3116e16642cb8a5f07c2298a014c1a9034a038c09a8939025629a426282af0346049c42087a90052170c2ac808d033203643af859b1bb20be42e483230a7e21bc45b877311e61caa17cc1a9034a24e43b78c6b006200bc52e863f1461027604e879285ef0f3c300864b169104ae0d181a5024e21043d480290352038c09a89390b861564046860b07b2069c359866d02fa1e4c06c875f1226245c48c859b1bb24b6409585c90c7618e41a08a30825706a40d2893903320c8c29f872b116e1dcc25d884b14c20a843458a46824f00a40d481a501c604d449c85c3011a181c1ea81a30332182c1ec812714d21acc2e586850d0e1a040be8a4714c2033c17b80d90542029425d8cbf199e1eac3ca85a719961cdc66385c90e421c8c9ad412781c6068c0d3812b024e0be42e441278cda06a40d281351272131415787af0b8615640cc853f024e06942cd817d14d904ae0718135034a04ac52381a91272170c2ac85fb079e18041e487a506e61bc42e4853f0676166c53687850d921c9c4748ae5179904ae01480e30b8604d42ac85fb034a0f3c30083d9079204ac3d287a30de20dcc2e4853f0676166c53687850e9a1b2417b87271b5223a405188688677038c2ac81a9034a04d449c84c50b860cea1b9c1a3034e0be6527836b023504ae0d481a5026a24e426287af0b8615640cc866d0d1e1a5434c8a61014e0bdc09585c906d62994299871a825714fc09542f7834a0f3c300859b0b2e29b4531817b8dba1e12095c1a9034a24e426282af0f5e0664093c8b711b62352014c1a9034a038c09a89390ab202340d183bb074205ec1ce83991082291c52c85cb149e29a42e484c508c600bc01487c9146220c451981d1038e23d46b8868f0f2a295a071c1a3034a038c56a812717be04ac1d0839d1082172c5b2412b834a038c53381a315aa182c1ec812717be1acc0be8daf06f616a433681a7140a04ac5f0853f06460be40d489ad011a066417b88410b9e1e4c48b8919116e212c25d82a1179e1a2c5b242f78c160f6435981a9135a068c56a81990b961a1c5b28bcf0542173425d886e82ff23ac395417d879e18043c181618b4e1e12093c1a701c628140958be10a7e0c8c17c81a514ce06a44d681a315aa06641e7860107b20abc262817f1b5e1e0c3c286b702fa049c1b9837702ba05845cf8b2f1786009c0178b0f037225441298625258905f60d18ad5034a0e841538840824f05f426282af10de0f040af8bbf024d05f6157817c82ff0abc29f832306f60ee40bec17f02fa0f042328bbf05ed0ee61bd85a9098a0abc29f832310de17c40bd827105ba056c1ff412b85f2038c0d38a05034a299c0d489ad03462b54046860707aa06641e78601077e04ac18f831706362c3c5d48b9f0c76293c5ef8841098a173c1dc87850e6e18fc6d786f1178a16a429e86688773069c50281a514ce068c56a81990d921b943718bd71b5e168c29c8b0c85f3038c0d18ad5011a06941e7860b0c020f643d787a90f5630fc5ef88411b5e1d343598685089104ae07184bd077e04ac0d38a05034a299c0d489ad03462b540468199079e18041ec83c125da33b42328bbf068a4cac41b8bc507722c3c01788ad17ae0be43c28daf0c7216a440381ed17be06ac262866101d22cbc036825a8773038c25e83bf02560ee225ec1a315aa06941d083991082293c5d443bf834a038c53381a315aa0f3c300837306f62e7c44a8dae8773069c50281a514ce06a44d6819907820d1431f8bc4868b2efc232853d13d50be636486e11b5e16a43ba412b835226b415582af161e18ec5ef40e3811a06a40d18199034a0be4071813306da256c09585e70bda17ac29c85330a7a14fc5798af515be2be41a2836b10820ee41df884b05560abc54a863d15ed0efe0d1831f0c7e2a521dcc60707aa068c48c890d0f221bc439b86c90dc221921b5c6070bf60f541e487051ae61cda1a2c1a3034a0e3c1ca8ac3149e2102095c1a301c604cc0d4895b06da0be404683d5033206941e78345152a00bc155831f06d621041dc8af70f5e13141df838f1586293c57c812b178603a407d87f5157e4b6441b872b02521b2452d412b863e0aac01781a3034a0f3c1ec806d00ea056c1f8812b04b620140d5883902510efe18f82ab005e0f0425e84650ee10ee60d481a312b6066430583d90d661a1c2e58ae9019e2ac425d8b5b072230c43dc436b85f20c7c0d481a30266256c155802f06da066430583d90f520e5425e884b0782056c48c846501d217a4262879315ee19b435943458346038c09981a912b60be40468199034a0f3c300836b068a0ee418b832306362b0c57c8abf0c762bdc2628a4f10821e34378870915ea171c3c88917116e0efc44ac6e30f091e360d181a50266293c42081a912b613141b68607033222548fa83bf15f61d7c3648ded0eea242448588d7116e1e344294a4f8c0e17ec1e487071ae647d21a2c0e30266068c04681a5068a0e441c7839515622b0c42081d10b962bdc5198afb11ea1a3c5278a578bf60f243c787a0949f1e54522c6591bb123d62fd83d9079223d2519c3cf0c021e0c4f7c2a70f0923d63d287a3052a1af4401c6530ec5172e30583d90d121aca1a2c0e30266) (ReplayFast.packedGroup 6 0x69c0d289db0c0e0664435886f121e0c5c1918791143228ac37891f482ff069407180290272068c09b817f142e18041e78785145a0dbc2cd80e5035224bc0628a29098a0abc3d781a713b602342fd81990c160f641e487a50f4607ac35e876310da22c4328865326562c443bb865f0cc2287c1f8847104a601b40dc80e9005e28420bfc0290346038c09c8137034a18041e78785145a0dbc2cd80e5035224bc0628a29098a0abc3d781a713b617ec0cc83c9063605fc3d286f103d622bc43792d9071e0c7450c8a4f145507ae0d281a3034e276c299853f144a0dac515417f81c600a409c81a3034a04dc30083cf0f0a28b40628a29011a1d7c522412b81ca06940718029027206a40d18137125e031451484c5055e1ebc0d389db011a0664364812b145a166c1b78775121622dc29c85330a7e288c5128a2b0dca0dac50b884106361242095c6c901ca06940718029027206a40d18137125e031451484c50f5e069c4ed819902561b8c3738a2b14460c8c29f8597109904ae30083cf0f0603940d280e3005204e40d481a3026e24bc0628a29055e1ebc0d389db011a066430583d90792285c1b4831b025621045a483950ca2194c1e0884b08ca24643c98671142a0a6405182dd00da11c412b8a1f00f20fc2095c601079e1e0c35b81298e9a1852072c0e3005204e40d281a3026e17ec1e485bd0b8215842af85bf144a2104510817f034a038c01481370272068c2df8a210b8221041e786010d2603941b78369145a285c1ef878481cb00a40718139026e068c0d285c1108216fc5108699142a0e4433681a713b616f4512836b14560c8c0d4892f018a28a406cc4c5055e066494140c581c600a409b81390346069430583d90d6603142e085bf10821a1c51040c581c600a409c813701b203140d181a50c160f64359817d145a0dbc2cd87ab035224bc0d389db011a066445b88af121620ec440877501ca2874018841281cb1b240d181a50c160f64359817d145a06a449781a713b60f541e786390c7a28ac50886cf005e0aac0948a5b142d03660d181a7034a276c29e853f143a18e451540c58052068c0718139026e069430583d90d6605f4516836f0f5619b40d4892f034e276c04681990bd212ec2618a21143a049c345863910822854515839505420c8c8e3402981c602340d481a3033206941e7860b0c020f642ac80291436254c0f580c50b920c8c07285e9098a12ec2618ad7159e2b2c35981270d1611643368841155203641cf82a106f6471a072c0e30ab203142e4853f064607ac0d181a50052286c2ce81a912a602340cc860b07b2039442085c1116e17c448b8271176e04ac359866d0f260eec4f582f9159600bc31e8a928257038c2ac80c50b9214fc0cc81a3034a00a450d859d03d6039442085c1116e236c47983230352254c56b872b0c2e2712072c0e30ab203142e481a3034a00a450d859d0bf606641e4812b01ca1e9437882a281cb07ac0718559018a172429f81a3034a00a450d859d033204ac2f88bb704e222dc47983230352254c1a08acf0676172c0be8aa90e56036415080a90d9a27ac0728ad103da2b2a19dc1a3005219b40f580e30ab203142e4853f034a286c2ce8199025622dc46d833a868319b40f580e30ab203142e4853f034606940148a1b0b3a066409588b711b6049c19dcad70ed6235217ccbb704e21eb20bdc7950c0e17ec1e786010a5e1b0c3b1817b09d905fe3d287a30e1a1c2c0bf86510c2905fe2fd860b095214846d5412b8052068c07185bf159e049c3b585bd15a6156406285c90a7e0c8c0d48953034a286c2fd83cf0c1618041e4812b0f4a1e8c378870b0e5223cc1a28acb07f63274328816b903a1e143b1412b80521dac0d18ad701c6156406285c90a7e0c8c0d28a1b0b3a06a44a9808d0cda187c0be885301b2236c469837b08ca4cac0bf88070d921b34367865f0cc22b4455d8acd02d60fc2093c60b07b21a1c35940c583d6068c01480e3034a04ac06281270b7a1704569836b108107ae0d18029011a06941e786010f521eac61f884113de2b6a062c1a3005206940718559011a14e4299853d15a22b4c565836b108207b431c876b03462b5c1b5812b0352254c2fd83cf0c1618041ec83c9034e18fc549802f063e03a43fa8465106e236c0f588d5038619b4338866f15522b3c14a829b07f6031425486551692013463541ed834606a44a981a5143601dc1f08acc8257068c0d48953098a130c56b86391595049e07181a3034a00a450d859d0352254c2ac8199116e21b42f8890b10764a1496a8271176e049c56b863b0c722a4c56582ab063e27aa093c0e3034606940148a1b0b3a06a44a98559011a181c1ea83cf0c021a9c15781270d921e1439b80d90c42201c32f8661159a0fc40958ad102d62aec18d89eb07c22b2a0b5c1a30352254c1ea83cf02d601b4074802f05da06e4549416b879e0f6412d81b907c21912095c1a30352254c0d28a1b079e0f6407e86d902d62aec036825b035606e4549802f063e07b2093c1a3034a286c1e78601188e2b6c3c286e115a203f427d402981c615640d481a3033206941e78601026a170c49c812710821ea40958a69098a00a43c1878516921b2432882f90b921b843718a6314aa165c29c80ff10da338c96a856709f10be60d280e3026a04ac2e181a3024e)))) (q (q (ReplayFast.packedGroup 6 0x43432f816b194605f402b8ccd08e632740728d5c82fb068c1e7860b0c020f642388257153905ae240826b1ab904362fd81a903460f3c30583d915f62584551859d04ae01b408680a3090212bc577416186da06a40d183d907921984104823915f6258455b859d021a028c14c412b81b2068c0d281530052342c32587630d6e4a7a093c0d9024e192c3c7817d024f02340d18ad50b3a06a44a980e301b202740d281530052342c2fd860b0c020f2468787a501fe1944329874d1a0633ec56d837b0cbe198456692af08e21204036810c81ff1af41e7860102d5038e06c809d011a00a40d181a502a60f3c30082f716921d7c68786510ca6038c56e8671024e2aa2071c1a3034a054c014809d01b20bdc68783cf0c022d243298651011a06a41ec83c906da03fc2ce80e312c604ac14c80a3021a01b403a8257154904ae67d81a3079e0f6455c826b04d208246518cf7154a0074650825281c733ec6818d0b01c6343a093cd0f0cde33ec68181a903460f641e482990256255c666805718ea370c093412b87b20f2414a8601079e1e14309860f0d4e17ec30584a9083233e432081d10dc60b3a093c0750bfd03fe6858d0f19f6340c0d18afd01c719c43378d3481b300a40d181a502a617ec1e48d1b01b2038c3d180ff0e7e1cf457e40ffa6ce2b52071c1a3034a054c0148d1b1a1603643b48d130bf60f24071812715aa2aa439d80ff15b9049e2fd81a307921cfc39e8ab115fa03fe3d086950d1e268a071c1a3034a054c0148d1b1a1603643b48d130bf606a41e480ff0e7e1cf44ad8afd018a1e840718ae881ff068c0d281530052346c68580d90ed2344c2fd81a907922b544a9873b018a2b7456787a101c71a4c34689a281b3068c0d281530052346c30083cf0f06027404685fb07aa0f641e48afb15b61d041b68b050f461e8433680e301b20e441c7833f156e2b1c67d86990e22202444f8bff0aca340a06cc1a3035203644b040e3834e068c4f9831706462b1c5278b02818b09740d481a308e6031204ec029034606940a981a9079e182c30083d9013a1e0c68d80e30d6603fc57d8adb12c21d0458285cb0d0e07ac0628ab681ff0f6430581a30c020f3c04e8783005206940a98d1b01c61acc68585fb07921da4689812715aa1cec07f8adc824f17ec0d183c90e7e1cf457e80ff8f421a0440e40e395ae2bdc39f8afe813b068c0d281530052342c1e480e301fe1e1c04e825d0b962bac34c887b1a1e05fc35e87670cfa1d8c46788d10ca2194c8fc92511a0633ec9aa8434813b03fc07181a3013a2ab40938ab2813b03fc071808d0052068c0d28153079e18040d38161013a07ac4f88aeb15fe1a4c095878483d7068c343817d15dd058607f80e30052068c0d281530bf606a41e7860b07b20f2435987a515ae2bac35e817f0ece1d8c3288653193a12bc67d801f02c105fe0d1860b07b21acc0bf40ff81c600a40d181a502a617ec0d483cf0c1618041ec82f716921acc68786510ca62b5c5758cfb095212bc00f80ff15660586064820900ae095c55040ff9a0606a40d2825d01822a3c22b80991b85038e01481a3034a054c1e7860b0c020f641e4847301fe058417b8b490d66343c328865315ee2c0433a8d03156610bc14c80e315c5058623981a90346182c1ec81eb0d66172c0678ca302c225840548ab682c30f3c300816083d7068c0bfc3cf0c0227bc57f40c5819e0312095c3df158203ec66940ff88e600a40d181a502a617ec305860107b20f243b3875f013a1acc68787a515ee1af43b186510ca6340c217848115c6328c071c47100ae333204ec76713c5023601481a3034a054c0d4860b07b2286c513892f011a28a4359817d145a1cfc68d875f0b961a1c071408d834606945138a1b02a600a468585fb0c1618041e4808d1a1e0274516873f0cbe198468d8a1f14261d7c3d286bd0ec619443298d0308e233ec04780ff08e612046668ca281ff17ec0d481a3034a182c5108d5d193a12bc072c25d003e032204ec1a3034a054c0148d0b011a343c1e786010f061e141538a2f169219c433786510ca6340c69a8cfa811b06940d481a3125e00a40a983cf0c020234516878305ee027434a869301c728540678a21018b02a4651409d8c020f3c3c1864b0f0a06940d181a713b60f7c36e8a17144603fc669408d834606945138a1b02a600a43b3873f13c6346a014c1a90346069404680e3005204e409b892f018a28a415784c501ca04ac336817f10820e5404e417f825619b407281a501c600a409c81a9034604dc49780c5145213143d78199079e18040f5861f10a6236c45b859b0b2e28b451187830f0a1d3436e412b8bf60f24095860f02fe07b440e87a483db05fc364812b0c1e03940d280e3005204e40d481a3026e24bc0628a29098a0abc3d781a713b602340cc83cf0c0221045a483950f0628b42cd836f0eea242c48686250c4622dc4258d711b4e14cc29e831f062e09420bfc12b01ca06940718029027206a40d18137125e031451484c5055e1ebc0d389db011a181c1ea83cf0c021e140bf8a2d1082166c1b7839503da14fc3108737145504ae07281a501c600a409c81a9034604dc49780c51452131415787af034e276c04683cf0c0204ac3c28a2d0b360dbc0bf88410ebe0e546ec865f143e07b429c853d14460f8450e41ed8346) (q (ReplayFast.packedGroup 6 0x345c0be8ca30156301c4e18cf709560094048417d834606a43e9416584ba06a40d1816b04d2328c63f8cf682c7025401481a3034a054c0418cfb03520f3c305860107b20bdc5a489d50d66343c328817d13a1039e39c80e3018a020c1e783d904a601b404a81a3034a054c0148d0b19f602340d4860101ce24e4108816302ca20f41bd82f7169226c445f866b1a1e19440bec5ff1a0505960d481a512721ce41e7860102c60dec4f789ae82c706a40d289390b3a069c49285c30c0e18040b48813114e15b426d8cd301f603f44cf89a902c30b9c28440e781060f3c1ec80e304a6025407280e7035206941e7860106de0da44a2893705ce1e12073c08d0b8602341c987390052039c40f885d068d039e01481830119039604683930e72031403680290b3a0db40b4881310b60d1a071c0c500da025401481a5011a06a44bb898112660e4c2e1859d01bb0db4633816881b32b940c140c5812a00a40d181a502a6020c67d8d0b03520f3c305860107b231d412b8239018a11c46e1897a818b068c0d281530052025404183d9079e095c6858cfb18ea08e40d489771302031439c893306da167404685c3072610b42b788ab10c20d1a062c1a9079e18043c18d1b0e7e260a04ac029034606940a9808319f6023468581a9034e02540628d0301ba000c02e806301b231d46518c4d04720294053804f041e1034664883f261633fa06ec457079e18041e48453089e194432687831a36228466c8cfb1a1606a40d283cf07b231d412b807704720e5c51f873b1481036602e806318ea035c65140c588ae33ec0d481a5085a370c050822f0132015c1f38ca3014a083c41f8845239e47e402b8ca30832257c67f4095834606940a980291a16020c67d808d035202541178237047233cc63a809700ae01746518d03014a029c0de8435111246bc0fa81e102f9025601481a3034a054c0418cfb011a342c0d4860b0c02036406e8d0308e20dd40368ca300ae031462680131962025406440c599f60dd465181a90346031421b889124a2083c12e87d2818b33ec07283750b86185c071866b0b3603141c9836f0e7e06143fd8774818b33ec1ba8ca30352068c0d281a7255e084423980c5107e21140678ccd235e0a3c67b81cb173a00bc155816513bd038e2e180e281cb230c46291f924a210d4062820e81c70b743f88ae5030103760d2808303520f3c1ec80dd24ea095a06ec1a3034a054c014808319f6023406f8c7501c6037451c806f1d25038e67d80df18ea069451f806f01ca038c5d240e5834a28fc0378cfb194602945d240df8352069493a40dd811a170c1c9842d034606940a980291a16020c67d8c7501ba328c0c2881f104222a458880df01c6083c422883d117e19ac15784c525c6039a071c0630352068c12e80cf0192127c00e8d0f04d233da06fc59b0e7e15ba06ec029034606940a98c751a16035c62686190b4233ca06cc1a3034a054c01481a907ce10642068cff01b231d493a8cd91a06015c9ac8ca281b300a40d181a502a6342c30b8d1307d6334c1e483cf07aa0f642818bff06f2313400483e7083233fc2788083011a30d40cc81a700da037c06e8257096628f44fc8b39165616f428681630b3a048c1c9886e810702340d181a502a600a468581a901b2027407280e30c3233cc1f38379083249ec0b0840d189a33fc63a800701061f243e6883110fa05fc1fa40e381ca068c0d281530052036404e81a9079e180411780a118ea038c03a8a7714be074439c873f0f0629e20e8c08d01ca068c0d281530052036404e81a9045e028463a80e300ea29dc2e18a5f1a16090410383cf0c02346c1a486531692029c115822714ea1a646e740e3834606940a980291a1603940d4822f014231d412080e301b20274103808d0bf60f3c3058601134a26ec2e181eb1a360d240e88803014612ac3c28aed095d07ae0d483cf0c021ce439f87831379074604681a3034a054c01480d9013a03940d489bb0b862694685822f014231d412080e3040e17ec1e7860107b2346c1a486531692200c051895503d61e120bfc4730346029c0628ca3136e05f60e58cf682c300a40d181a502a603640d4927b18ea0394071809d040e02342fd83cf0c020f640d3817f03a205845018a0713c2170c0be836d1a360d243298b491006028c052878513fa07ae6d492f883a300348b18c1882ff00a40d181a502a6334a0bec3cf0c02069c39c873f0f0628220b0c1e10352069c0178c4d009a000c63241278e5a1902086c72d0c8503960d181a502a600a468580d90352182c300810d08e1038e0d181a502a600a435d8d13034606940a980290c2e342a06cc1a3034a054c0148d0b113e01a432a845301b24a7c68587d10caa2d9c0718cf70502328c0728457045e092c0f98c75162a3132071c3d90caa2d9c12e84730fa201a41ea83cf0792070c14d8ca919fe1aec30a80e3024e10341f484f10a062ffc3108d170a2204ae5de83f8824f1aec5ea82ef0c19038e0d481a5079e0f6493a825a81b319545b3889f034606940a980291a161a5c30a86bb253d02760d481a508ae370c050927b1b8d023606c80e3013a0232086d27b01cb1864679409d8c020f3c4f7408d811a049c1b680e301b202740d181a502a600a468585fb0352182c1e4812b1a1e1e9435e87630ca2194c6818cfb02c2) (ReplayFast.packedGroup 6 0x1dae2db83388e9b09ac5ca44598d6a1162390c2690f9220c4422874c88b31cb4376433f867e126422c8b8e82db05b419c47178e2e1c823b3c2690e9b083c5f781ca8e831cb4389473f8ca608b239dc3430e151cae2b584368e531cb40e082a78dda0a9c37547278ca21b42392c6c525891c8e65081f5037e2e0c0de47218c9e0f4238dc3a90f491c5e12585e487e3129414783f112f11c46329864b22511c3632889988e171f2c8d446e384de02ca370c237041d1b765e493408db7128c24980448db3159c451889116e62362369c4b509111b3e2c484528d9b20c40e746ab90620732330c7c90cc11a7607580988d3309ac5d24693a45a2392347c499067e2cb2346c23f16291a2627b84e08d0f11848f387e9086d1a1623f8c1a8d0711fc902467d88ae1c9233ac89114dd19c611c821085b30b64072466f82de0e041c5c38b045502be3f580ae848715242a682428cd7162422a4669908a0842330c845180d197e18181de8cb721f4451804a8c730784026460d86c208aa2ffc567085d17c61348ba48bdf0a0c0ef45ed8a220fe22ddc097013616ec98145eb8ba64aa22f4c7691a01179e22a84510ba216b42c745e5834a06a404b45cd86fa4cd22e5c4510ba6163a0fcc1f903b1172618681d885431a24324419b83360a822e3c2ed06c20c9499a45c1861e4ca22dec3ab007d16961d987148b4717bc04d459b88aa356434e430180420c0443881dc8b2b0dfc05045938b5e1df22b6c2831035158625585d30bb20e722afc567086d156618582d08a8b0c34168453f868646a220fc023083e145c20445238b5616cc229404b87f2012c27144fb86c20bda27cc25d039513162c1838f0d46115225ec555073912ee2b3921889730d7c16944918a5a118e011840888bb2e9c1fc445982121152224c24704f208a2217d31f09c1105e1348bb485431ea42d2419f833e375a0d0c0210541058e0d0816284b3184412c42ad8c460ab20bac05902e90ffe02e8dbe87e318a429143df80d22aaa1ebc415082d0efe59d845084e3131c13841658cda05921ddc007170d0ee632583d681e335bc07841278c42049a086c62102190e7e00e8d82873b1b1c2774397884a34821cac05d1a5902e605c897887270ac425c42db8c420b6a1c7c6510cb50dee030871686e71af4944436f8d7a1a0a1b5c6bb0c190da632786d286a70d7c9c0434980ca4c721a3c6231ac10aae32a82aa83d700840f5417b875205ea1a2c0611ad10d060118a0c867f018c654433b8c461b6a191c0650f4d0c7e2a285e4842f019410b431d87522d7218bc65516cd0be6010835285ef1b1c16942dd8aaa142c27742af899a03ca155c06908a50a9e1c682a38b6a1e0a150c30b05420ef416842a186160b4416a827d86fa0bb2138c4c907cd094e242826f14a109061a58d3683e716542f9859283db18ac010827d03bd07ae317831503bd0746360830f05a1061635d86ec83030ac4149417f8c1e05f623383e7099211420bdc7550baa1e8a0b4c5fb0792188430f87a482cb070c0d181a507b20f24051826f053628520b1c2af098a1aaa07fc51101cf159c99040e5a43a48cc00040e380ba114a06ec62f0c2903663b1875f0d7a21ea062d1fb037902560d481a315d2270c0528b74811f189c4d1408d893e3432041c7890dfd00a60d181a502a606a41e786010052342c0418cfb012a023411b8cf301fe182c0d280c50352023411781a302a600a4685808319f6025c02e8d0300ae000c2fd808f02ca0694046822f018a06a40d181530052020c67d809700ba340c0508457086a22243f58057194602544d382090161023e0d181a502a600a4062808d045e06a4685808319f6025c02b8ca300ba340c001848101ca343a046c0c500da0254041808d034606940a980291a1606a41e783d901c6094c047845719b20174681845d01ba250c4d680e706da0e4c0bd81691386204c2e680d881bb023c22b83cf07b200a40d181a502a6342c0628cd900ba340c1f580950bf60f540d48601079210bc06e87390aca1e0c5ff81630a061e8c3d08d130c4e1b043b486150d1a272206ec029034606940a980c5011e115c66c805d1a0610bc685845d00da025404681a91a3605ec49f80dd134d05ee0418029034606940a9808f1a16031422b8cd900ba340c02b800319f617ec3058165895e19b4072c2f70f2a024468b40dd8726170c06e408f812a00a40d181a502a606a404789a5137607ac49e80e51a35023e04183cf07b2038c12980950052068c0d281530352180404780ff8f06346c07380ff02c7058c39f873b1361058e4d7874113b103fe0738029034606940a98d1b0c020f3c3c185fb07921e8c3d086c10c4e025401481a3034a054c6858607035218040d380ff1a261da44a2892b10ae334c28480fd139903fe1ea83cf07b20f2430a864d1a0615945ff85030dd20dac27340e78052068c0d281531a3618041e78783012a342c0d489ad13a61cf43b489d51a261aec173860d149e1baa047c0e3018a023c073816302ca17ec1e4865108aa05ec07f87a482f7194404a81a90052068c0d2815307aa0f3c30083d907921e5424b86931a2e33fc0bd92f9139e1e1428887630d862ffa0b2c0e702c602540d480e3018a023c04181a3034a054c0148d0b19f602342fd860b1a0610dc4489251041e09740b28d0f0f2a))) (q (ReplayFast.packedGroup 6 0x32ac64f80090be102561ec83c90cda0a5437b822f0c0e17ec3058601014612bc51886c10e2628f44ca8029012a0cdc1b18a3905de10641f48de50a1126562fd81a3034a1804519858d13da4ca40a78003132928f6316852124f91c4e51886c10c5a17ec305866d014612bc37b81a3034a18041e487a3147a1484201840b0e3a1c4c1ce80030b22053c162863f037d28f61e485fb034606941e786010b1600a41b38151000617ec305866d014612bc518862d263128c651685fb0c1619b405184af07b20f2414a822f0346069c0118341022e0bbc4ca81190a1628c419b8a33012a28e41b18a3d2442356c6af85651ae128f6416882f239a238c1058d8b0106363a51cca2d1472073c41691cd041635e46be856719f528e66ad8d5f0ace33da519c5fb0c0216341b1858a946317ec30080290c66162a4cac2ef145a1bdc11781a9034e06e40268995041e20fc42291af23f20b1491080291ab628be2aa8816945b0f541e783d9079228b24cac5fb0c1619b405184af07b20f2414a83d5079e35e462a92bd090209bc4ca4a2d84d609bc95e49958352069c4ff898f005e2c1a04ac1a90346265404a4a2b88fa120465948139722083a10dc5fb0c02086c0328812945312141fc49818352068c65a431d8caa0c5c4c092fb0639289e1b08c6a944b17ec30586230c3e12c2511c49f0529287e3e58800943b181c2fd81a3079e182c30083c90d8a1b1c2c5802902ea0d9a50dca19198632ac134847d1ab9286623f816b1aba099c6b349058046241250bc6c105a128460099290941b0ea41b34a098d763792503c5b30a1128160f882df037d2766173818483fb07f44ec805492ef1b1c1d38976940707fc4ec45cd861a17342a245c98baa0e722dac62f0b9115ce3bf87850ae616d43eb49fd80c6034a4fcc1dd0566077a4f9c77f16de14043c149f18f4a272c2ed839c937b00844de48a987560e941e283c305da1aec16a4197832e006c08e486d802a045a1a7c34f0c652186436905510c24522436c86d22b215ac82b486d8ace1594830456f90da22a42b749ef80ba00124f5c177153616dc1f549e38a9a0fa21f2c4f107c924e626c893893c3016c125822493bf0ae493b49d9857606f24eac5b70a11274e1c38a528a03140448b49d1801a1ef24e6c269039516f6192860d0b7a4a323a4cb210f121d224e4c28d06210c5618a802103b9271635d82d2937b1564185861103b90a1e211864484f30a1c13c49bb937640c48138565204926ee968856b0ad242ea3ebc6c709d9166e291859a8d1726ec3eb92a907d50ade265868b056d26ee2d6843b0b2126de0348655045126c617381ba8aa7154c292830f03a226be5e388cb9b12046a3a4c74911fa232a4cfc99f03e5256e198871486030bec010830105fa256a4d6c6c1061a18bc38e49a99112269e4638b20871701941c5814e934b40bc3c4902a93474bc42c742fd85fa0cbc08b499f8b1e16b445d498385ee18cc0f949818c3e1a924bdc14f12ef0eb416a492b84920b8c0e041ef83de24aa4b0c6c705a1256e30882d092a716dc981494580420c2c0eb493d86be01941124939858603ca499c35506c21e82495c2450379246635d82e705a20e8c16949178d7213b2489c1f5037d0e4e0fa862511ee0e4c0ec44cd8132133405d8338921b008c28b812f022d242e35c850309d52426308860f08a613b427785b30b3715042cd48f58b5615042e8804491d723ac1f448f3864a0cac3754109821211a4083845491d70fac08484ec91d31764257441d883a476c32046f5a5321bd23d7c0c302ad1dde3118776833f0e640cf41638f5e058a156c02305590cfe031833e898b1944262428180c20a021f8c01d07e11c4632887108bdf18ac2f7456d8c9e15b22a2c6bf0a891836329860c8893016c22446cf80ce1b3a335c0670cd5107e311841e8923188c585437b8c5a124205cc0b9003a0dea3d8c0210f61236e00f929091af0cdc0bc8156915b00740a4427984f2010232fc2b9071a095a1cfc4971a110a06317801d05020dec32f839e9077135492947d58ad24c821e8c05b07a11c5e02d8716873f0e7c14088ad0fa90dbe396836e8eef018c24c801f0eed1fbe24c87ee8d1f007c347467b8cf620ea46ac1210235234e23e8c10918b11cc095483ba39e46bc1fa883b03951b3e32886ce8cd7194433545318c5e14c2461c621259122fe3c482690cfd22de8518655217922b6189828b03bd229e26888a68f571ea43d587449157191c453c2c10d652286326808e912b14449b748818d6a320a43dc6b5253921465c287488e47189439147798d6a1cb437440dd8d6a0372139c77904e6214448648718d7642d2434c6c10c424a72432c567200521862b4915090bb144405e485b90624d023a1c7890e85215e2b3843890a71f3436c484d857e03d2425c5db0f3921063c48846907b09741db483b83c23d222adc4570ab520e61da87a48cf71a9c33d483797924882410d2cf2461207e5e48c8a8d271594041869309c5204e2c680289013186c8ca455b8ace156c2af480784d6084a402c7cd264222445b947fba3ee2fca3fad31f0c6d1fc62b38c1a8fd309a492747b98a1612ca3d6c5651a911e9e13486e08f270d0c92d478f8bb61e8a06dc55501b51e36177811a8eef101c19f840a8eeb43e4326910c8ee71ea460047718b66) (q (ReplayFast.packedGroup 6 0x6640d281a7193e04f463680a108ae179421b80031122046408b8baf0a160bbc0c3ca13188904f62aa815b001a1f3419087c5112220343ff8437087248c409e845f08b611ec19b833d030e260c57282d710d6487429c810283770f641e487b105260d040d1806f0aaa06940d3836d196606ec19b814f0006046428584e5116621dc0e49214837701bc1ec83c90f620a4c1b686f3239e20ac177806f0346473c4158555034a21640a782c50375216602c897d18d920ae1a08cb30346069c08d850b09ca22ca379c555107e222410884370cce32fa0ddc7b1195646bc0e681e10f6232ac0dd9263194e0794622436d8bf60f240d1855306da1e8430583410ac21ec42aa860707aa06a40d281a714b6053c19b8a5d02364b7c93182ef14be298423f8439249e22241338859239e35b437983f5105610348ee873694c3355c0c0c18124b5297e0d486831aae321462b826701ae264a52ec3410346069430581a70a161a0c6ab925b04ce20fc42291af039e47e4177843710da115c03c83391909296e0d181a70006016408c84e507d6182c6a84a59809a325c4d94a1ba3b23212232c4651ab526ce0d481a71435144e0d481a50a2629c44d980751669295e3418ce294ab0f641e492c518561cfa068c0d107d1293e23f88c1148f48042194a4587ce11043fb4a4189ca0fa251fc5031a4928e694380b09467001c5f34a318ca21fda515c51111b128860f281ca943b07949864a19988a121463141659aae367c2fd81a9034a182c1ec83c9196612c414d826f02ca24d40538a4a926f06a40d280d702b624da50ac41906f5284e0d481a7009a013c0f0840d04a1266600a8118932f31a42928c5c92fb32dc6578815197d1a462fd81a90346182c255869101911e3631387150d0219021e0c1a3034e0f0234bc1a9034601e406b895480f306a40d1869700f21bdc03e894b015625d237bc1a90346069449a80ab125d01e60d181a500f2029c03b8a128d2f18e403b8a208c7306a40d2897d00fa24fa260c05f02a101be3d8806e83b312041358b20812b07d431281d880df025403783cf07b2187c12b80590e262874945446588fe32aa1e0c30f022d06e60f081b9132e07321c8c45718390db61b18587005105ae6ad8d531ac602446b6409580de0254117800302d6068c0d3811906da142c6ad8d531ace355c4608a2d18950db60d181a7022e0464177850b063636141298d748637301c0c0d1b1191505ae0d481a30bf6182c25483d907920a540678cab198618e465740f98d2e1852037c06f03020f3c1ec831b00260db42aa816b0722315466d8baf112203e421b4391834606940a783370aaa08bc1e783d901f230720b5c36d02d617ec300871323be16321b6c16b034606940a88cd10e250c6e037816b0352068c0d280c901961a5c348831b02a21b44389431b8bf6180418d87131332163218dc1a3034a053c2608a3284c309749a4418180de02546c98d5b1af208bc0d481a30fa6260412e847324e203a60d181a7239e46bc1fc81cf0a161e3203dc2670352068c0d391cf235e322c0e582ef03c2046c03d850b0302316a037c06f196e28ac6ad8267045e083c0378cb71456356c133883f108a46bc0e581e100f603a20c0c3f7006a00cc49140e998b62e74671407b8352069c00a804c80df0f3c1ec80f90dee02541e481810bf6182c2558a2b00de01ec2aa84371122001464f8baf002a311203dc22f00520cdc1088845193e1f240049263188901be11781a9034a069c037847f1aae099c074893500f6248a07cc45719b2095a074c26708fe068c0d281a71172029c50a807b8cc203e466f406f845e01ec5108a19255e357421a837506da0e441338261111207246ab91cf01d201bc19040e98346069c45c83f5186e06a40d18199034e103401884c318a203a402a846503720f0418d8abc943328840d381a3117208bc22b8cd900ee31f46428c0704ce20fc8e791af143128860d181a514960294510407b835206940d3898f124e24fc1338d571462115c66c8c7d00f60f9c2068f6a94630f541e783d9079210d40e4832101f24b0a515c0950bf6182c25583c903020f540d481a3034a0f3c1ec81a71af24af46ba8caf08fe28ac49389950132115c9ac8bed086a10342858889235e046c17781cd03c200d402a8c549457068c1e783d9034e22e412b81a9034a069c04c845726b210340188c55143700540274a1983961814609416b8bf6182c04a84a9199a0f641e48295045e06a40d283cf04ae026422b800502d60f641e482950bf6182c25483d503520f3c0d38d791b0a4af46ba8caf145609bc9ac801513fe263c0188c5482d705ac6cf8db11432330a0b5c5fb0c1612a4518816b143632ca518c1a5034e364c6ad8cb7090a09bc3308a4b13fe03e467140958352068c1e783d90792095c04a801f00ae217c67a409594621c4c04a822f0352069c4778a38947b20fc8d781c6947330246c28ce91986318c00486611acd1c4e2fd83cf0c020f243894a31879e0f644668256930f2d5c4c380a7154d217e0d481a3094a217a4cac3cf07b2095a04ac3cf07b228c463d80948e270d9c2c88028812b08bc04a8713132928c611780950e260f641e4866d052a06a40d180c9132b32bc6558639993e09a4107883f235e21140d481a7173a273431c8c448e27006400f8c45195e) (ReplayFast.packedGroup 6 0xb5417782f705ae136c2aa81a9034a06ec64a8ccf0686327c4058261a4ea31b20ddc5850b06099c6458831105a47340dd925b041209849718c6a84c306a41a18c4d01ae266c39e899c8413160c26d8c87076e326a03cc1a9034a354c67b8d71068601e493a8c7c80f30b5c4058cd6805f1ec40d181a7005e142c08d8119061e008c03c8d5f1ada14446ab4079834e068c017850b02320054011800302360c3c17787b1018201e406f82510412362c2888d7484a3332c2888cb28413069c0d1850b02320054011811b061e0bbc1288c691932082464542518a22322c6428c5704134b8c41841bba3fa179203cc3d907920a4c0d481a51afa32ec62e8267191620b48e681bb042649d403c41bb8346069460b814e81f3035c11a897480f30f540d481a3034a0f3c1ec83c9197630a45ff826701ae24d4099894c805f1ec406086070bf6068c0d3802f05de046c660811710da14b400180f900f231f462880071666355c00180f904124a545148d6680f303040d386070bf6068c01782ef198221b408d852d022e000c07c82090d820b5419b807918aa315c0dd83f9252a28620ddc877239a496a03cc7b10182069c30385fb034600bc1778cc110da046c296811707b20f24149800301f2082436081a9079e06ec6ba8c8504ce035c31087c30fee2634222825700f106ee06081a70c0e17ec0d1802f05de3304436811b0a5a045c00180f904121b0412881bb07ed094617781a70c0e17ec0d18cc10d820b5419b80c110da045c00180f904a221dc8e6925b1901094643e821f800e1f32104c6c118da31146598007037623e20e4c1e5036d06ee2068a44805f1ec406081a3034e00bc18783c10d8221b416a8337037632ac6579295236e330a0ddc3d907920a4c00180f90d820f3c31087f70f8619342228257037601d45168c92837706a40d1898681f3069430583390882036e3109278805f03040d481a524ea26540d386070bf6068c66083d907921ec414980c1035206940178cab18fa036c21d8447000a498c08a8c5101ae25044bf807d1371036e3d881a9034601d4221800524c6045462881c901ae25644e0402f81b6069c30385fb034633041ec83c90f620a4c0608555005e0464002852f0886112c22380f9197632bc271889b235e237c37f8787039e09a466186290d4903e603a8c8d01f2320203ac1a90346069403c895503762c6c03a8a48837702940548ae0805f0f641e487b1052603040d481a3034a008c00a8115005e32bc6408c550392035c4ac894112fe270403e843b137100be0d481bb196631b462281c9005e25fc104823513564b74653402f834e087c4fd8031005e094210fc1a5041208d403a8ca725ba29920e4c1a9034a29344c98075163d06ee0d481a3034a099c5268aaf13262c7c053807514a2321206dc7b11b92362c6b68ccb1916036c41840c18f62155430385fb0346069430083d90792069c03780c10b1a162c98293290006017c02c82ef061e0464149852f0a1606ec10f84f104c213c42aa833d0392137219eccbb086633920e4c89d03922c5c21c426187b20f241498d5f195631f426e889d0392098210fc555067a087c6af433d87b20f241498555067a10cc65d821fa426087a219c555086635f4640800d264110ce2aa8c8b106247e49168437087211cc03c84e319190cf62aa83d5079e0f641e48c9f19ba31c4645883123f2098621b843908e601e20ddcdab1af2356c65b80f98f9e322a060c7b10346069c1a080c11b26356c07c801b0232045c28584e505de04f402b8a131912316c0038b7e81f3068c3d883410182364c6ad8d7900de182c1ec83c9034e15841498cb701f2142c27281bb022e0bbc1308c8a837701bc1a080c10c1615841ec83c90f620a4c6ad8d79196e099c07c84e50a16364c2aa81a9034a069c00180150bca316c6448a5701ae248c49a80fd132103e665b81a30c16069c08c8003002a179462d8c891aa21a5a060c34100de1ec42aa83d50352068c1e7860b07b20f240d380c11aea4af407c8561052632bc23f81bb0866293c444850b239e46bc08d811907ea0bbc00a81cd18aa00cc01a8926837706a40d2845700f2028464040f987920f541e787b107b24af41a08d750346069c00d8119022e142c27282ef027a015c6408cdb001a2dfa060c3410376006c19e8a1b0376006c1a086c70f6206a40d183d9079203043e980cb01f20a52060c0c103460d0419e81a70376006c08b82ef0aaa17ec0d4860100be164466f845f019e097429ccc0b0d99117e1a08cdf034e1b1c2fd81a90c1611cc25484390c9622445d78a5918ad0cf606081a3034e06ec00d811705de0464272850b0aaa06a419e8cb9019d0cf612e81cf04c320c492f88b2827b006c0d481a30fa6098406540c18376006c3d880c123b231f2060c7b10682355c61b81bb0036028c363819907b20f2419e8295018204f44c040c1818203e634880f8867b1ec461b81a30036028c0d48199019204f602f8cd7027a33da0ddc341034601bc3d885550c160f641e481a70ac20a4c0dd833d1aae1a0c2858119000600542f28c5118fa001c342433d868215540d481a504ce0cf422d843708ae01e40508c8488b7222444891af24a2322c92d836d85de0cdc99a433d8aaa11fc21c80e9111106ee0dd806f068232cc3d88cab194630c42aa81a90346)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f34003800b185249ec69941818346069c187811b0a1600bc36082d506c201ec43c9229239e21f405080e70f7905d6073802f064606a40d2927b0bca33cc11781c881cf00bc19181a9034a001c0058c7524f633ca050c1a9034a02f43e680070016326c93d8d4c80f7068c18781a726ae046a03cc50b11f101de5e481ca80eb120442b406f8352068c0d2893f12ae04d44e1402f80f601d40d181a70f6206ec001811705de01dc02b802f1af234bc6ad8ce3196e004440f402f8352069403a806f00ee028422b81bb00ae182c2fd802f0c0e068c0ba81a70006046428587b100f60f541e783d9079201e468f8cf7258632ac0088be71aae0d0459e8d5e80f301ec03c80e71a46004466d40e780f606ec01780290346069c001811700ee015c03c80e702cf0bbc19b818081cf329c0088c9e80f306a40d2807500de01dc05084570376015c30585fb005e181c0d181750052069c001811705de046428587b100f60cdc0738341030e284c0b38079194e2874622416797ce32ba073c16719f6039c6be41678302328c59e8cba80ef06ec0d181a70006045c17787b100ee01ec1ea83cf07b20f2463e8c8118f231c40088167103e31b20b3c07703761ec463e8075005e068c0d3800318e2071c642834107920f3c1ec83d500f631e40088c890232142c0b3816a838f0f241e783d907aa01dc03d8c790022068c0d38003022e0bbc08c850b1426287462041bb8f6201dc03a806f005e00a419b81830bca321463e8c89190201e48f48c6c8307008c002416b98ea039c64640778f621dbc03b41678346069426040778346069c03b801b022e0bbc0178029066e059c12e818302d6472c628416b83060f641e48167052a09740d381a300ea01dc00d81190a1600bc014833703760f04109883f239e05ac4c0885f08e60fe46ab416b8cda017c0b587128377060c0b3825d00f6068c0d380770036045c177802f00520cdc0dd8cd51816474a0ddc23503ca28f4105418387b20f240b3825d0346069c03b801b022e0bbc03d83d5079e4af462a8d2303ca071c4188c0b19b5059e0d181a700ee006c08b82ef0232142c03d802f00520f541e783d907920b141658167257a315469181e5000e4c320b3c1a90346033c23981671a3e313c0038417166e34ec2528d2882cf00a419b80f9801e03e203bc07b005e00a419b876f00ee31146538caf000e03e611a8e9280ef1dbc03d807500de00bc1ea81a9034606640d283cf07b20f240d387b10526081403b8c39257a315469181e501ae25bc498891f1292259c4b2859d06ee04d42e1829f04da059c0c18123104501de1ec807b07aa1dbc3d8820507920a4c0dd807500de00bc01483370352069c03b8d1f189e01e413380d71a52259c49180350832262a03bc1a90346069411a8211108a1f9c07c8c5104ce25d454c8a3700ee0dd207cc2350bf606a40d1860b034e035c07c83bb129624844b280ab08ae18e401a84ab0832144a0ddc07b00ea01bc0d483d9079235e465b8d2f0f620a4c6ad826701f21dbc62d41879aea2984659407b80ea01bc017802907aa068c0d281a7037a07040fa85a1058a046c08b890d0006006c0a885e50e26334403d816519fe05a666f815b190901ee03a806f037a07d42d081a3034e07040178029058a045c00d81a5000605443898cd102d20cdc03d8c5b18a201e462a4169995632bc6228c9f198603a6004872080f701d403781a3034e07040178029058a045c00185e50236142c03d8d791466320203dc3d9079201d403781bd03ea068c0d381c1005e00a42d082c5022e006c14980030bca06940a885fb0c16046c1ea890d09560cdc0748d5b1912338c03d89d081d306a40d2847f00f231f43d980d7127d01e623f826724b603a441f4075805e00a40d181a5079e0f2403a8079000605441b386c50ca21154065ca250c290306605883080f300bc01483c9079e001403383670346069c08b82cb02320f0432886070bf6180430a862302d214bc51f87d680eb06a40d183d90792006c03187d30196127c3d88294805f06a40d183d907921ec4060802f0036018c3e98a23019500be06087b103460f3c1e4802f0aa61b1c2c2858306ce0b5421980750006005408a81ba80eb1ec4060802f09b60d042c186c70b0a0f241e7836705aa0bbc19e843300f2155403a8c95195e333c1a181870352069464f800924aa098203ac02f086601e43d880c109b60d042c186c70b0a0f241e7836705aa0bbc19e83d90526112c002805d0886111c22f8267191620b48e6820918e601d222fcc551902001c0d481a3034e1f2447c8b371062073c0e68c8b015602a462a80351239112e2198079005e1ec406084db0682160c363858507920f3c1b382d505de284c19e443380f200bc3d880c10b061b1c2c283c9079e0d9c16a82f707b20a4c2aa8cab1aa633dc6b88343086604542258c5124c606a40d3805d0886111c0268c7d10aa01d2225c343000a335c02e800924aa31f2222c7cb076d10ce0d481a316c62b4c05289aa80f31ec4060802f0346154c2c1858507920f3c1b382f70aaa069c28586ef023213c40018015037601e219ecd75192232cc6d3834314c106ee2c283c9079e160c1b382f70dde1e0427882d70bf61e841ec8293035206940dd8c5519f649d46408cdb000e03920ddc6c70b0a0f241e7858306ce) (q (ReplayFast.packedGroup 6 0x2ac6124079809a07941ec87b107aa009c0d58205005e0c8c2fd81a90346069430080c5006224c44a487c9026604d44b5807912dd031601783230bf6068c0d28601034e27744f387c9026604d44fa89f700f30d842c8865500d201e2055c1a3034e082a03dc5fb0c0232ec2c68dab191a11fc06b806e80f300bc30385fb0346069c4138831039a072c177825d045208bc0db82d703a22584660404d809a00bc19181a3034e02ac03c834100460464285807b018a31b465d8ca3193e2ebc00388a3264202f42aa8ccf06c200a2062c07900460524017407b8346069c03c8023022e0bbc08c850b07820d04026802f064601ec6838d1719a6039c5d793211146239c2aa84df0dfa00a427884f70e3e0b2c16286ed1a2501ee055802f009a069c0d1807900460464285834100f631c46728007264215542b4802906c233c203dc0ab005e0c8c02681a3034e01e4011811705de046428583410f620f541e783d90792002403d8c2918fa05ac3e48c89264220c40e780690ad209749468c9a80f7013400481a3034e008c08b811907820d0401783230bf606a40d2860101ae056c497891b12760004091812507f61f743f0893f007601fc04084b5054a115c45d858d0052250c49982c50b32251c49b8371033501e6055804d00f21ec401783230c0e17ec0d181a7190a33fc6ab807b19be056c06281830a5e33040c0811903c2079400d8d291966059416381be83071ec403c802f064633fc0ad8d570352068c0d386c702ca32cc00d80610fa6045c12e82ef0a7105963d88079005e028c0ba8164815701e4055802f0352069493d8d290c32366a0c0c7b11aae181c2fd81a3034e330409ec2ef26190316017832319fe068c0d3830f0aa61b0408d82d51b2e142c1b087d51b4d02ae01780a980b6060a026c07901521ec40d481a3034e02ac6ab8c57002a21b4177804d03c24c32055c079015206a40d181a70682008c08c850b11de00bc1918c4d18ba4c842aa8569144e00a2054c0a9018a04f40558c41001e313a09ecc85001e34a2062c02f00b60014931802318ad02ae21089b2815300bc19185fb0352068c0d28601034e49ec03d83410046045c08580050b1a086c96e802880f732140068cde80f300bc0d481a3034a069c03d82ef10da02a403c80ab189e49ec0c040ab80223122054c1a3034e01ec177811b0a160fdc43e87cd014300bc003800b001206a40d28c7124f6335203cc1a3034e01ec1778079023501ee3d8807b19ae02843d8807b1abe1b1c0c3802f001202a465587cd10fa0fd423284850caa48e46b340a9830e002401781a3034e006c0308981023211cc5a0407b830e028401783230bf6068c30081a7027a142c08d81190006006c03d8cbb073a327c00487bd235e073c0e6825d03c207949468ca70b2206fc162831680f704f40c380c5014201ec128887d07ea121410a84790b8a069c0d1850b0232000c01785fb035206641e480090f9220c40e781cd04ba098c13680ab015207a494686f7123a1e840af815d0a66258c3d4886e84a349345d79221042904f60c380a107ee21f409e8253175e08561048ce4827b04f45d78c9e84131b1c017817519d1061e050807b07da1ec401781a3034e07243638209030e046c436850b18a2094c0ba8c6284131ec40d181a704123114628820b8036331409e4209834e068c00a81190a161ec401782a9142632aa0e4c6070bf6068c0d3852f133231720c3c1a3034e061c2858119002a31243d88c51018a07246208c0b001a056c4188f6b039e02a412e86f6839300bc0d481a5038f49ec62f4187818a1ec401783230bf606a40d2860107ee21dc43e880d249a061c0018015022a31441ce8253039e1554631825d0c9e4a341168591066e312491881bba4ea31020c3c02f11f2001402d8563030331040068c48818b00bc19180c50ede3132062c0a1005e0c8c68386c70352068c0d283cf034e0314285811b02321bbc177801b19460604418925f07ea11cc23f8d031176218c1f08d1b24ea140c63a8d0b13e6344c06b8769136906063d8802f064633dc9108180818b068c0d3818705de03140018116830f00bc19187b119ee04f465180a11a0e1b1c12981819a1e05d63279238818b00bc19187b119ee04f465183f710fa493443b929910e620943ee80e70142341c1778961266a0b5c0ba8c7501ae00ec0f281c519e602c4239847f090a03146818d0f042a06ea09ec02f0346069c00d8061027a0bbc08b40a180f60fb43d8802f0646181c2fd81a90346069c26d852f19820464177801b002a028467b8c4d1946039c68b8511248621f492681cf12b23daa050c1a70346181c1f685fb00f6136c29781190036330417787b1005e0604050851104a235b40c387bd1ed646bc239847f090a073c6db8de304ba06ee18e889e830f06a40d280070016326493d8d44814306040d381a30c0e0fb42fd807b09b614bc08c800319820bbc3d8802f07ee21e443e922911c6493405086c50ca60d84946886704ba073c6b64181834e068c30383ed0bf601ec26d852f023200540018cc105de1ec40178c5118d21444921887910fa48a492680bd039e4a5c635407b805e0c8c0d181a70de20c3c360811b10da0b54285836100f621e49148181189a265c05e8c6a8303068c2a9802f00f621f41ea81a9034a0f3c1ec83c90302) (ReplayFast.packedGroup 6 0x2320b0c0931add057e2888bec82bb0c3c5e3413382320ca40974125a216185c88941238f9a21f41f941158a160416311927c81fb007c3dd40fb88fe10d2073c62d0e4d037e3608a3081a312ec17a85fe819711f45f940c98aca10da062c481086903060f0927280fb01f409f40ab8e1609a43de83370fb1029e2b29218814b15ac90c40a180c62e32040c6210e3901ee2398c1a80f31bd4190406f80224c8202ac28316110136327862923e500d6362836105a900be1b09334805300d401783230bf6068c30081a700520c3c2a983c10d82241408d886d05aa3174001801b18ae142c6268361188a163c6358569237e11cc50c847f00f500a6017805506c200a4037804d081a00bc19181a3034e000c03480d1023101be3d8802f251a0f641e4800500360a6c3d8876f005e0d84319860d12a24a3432986c5009a103430383d50b4e1cdc1508c8e80ab00d4026840d0346069c02a811b023226cc177800318d601e40378c4880f3013420689b3006a069c0d18119003631140118c5718d200bc1918c4d03520e740e4856924c2144457a80a7139d01be01a802f0646013420689b3189a01bc2fd86010aaa164432a80791062073c12e822d066e037c92b8c4080f306a40d28c0b0375015601a802f0646181c2fd81a9034a142c02a80030046006c00a811518ae14bc6268c6b266a0cdc6248079001a495459b85550ad611cc50c807b9a1a316a02ac50b006a01342068055136631a202ac055006a00bc0d481a50ede01e60e38c4080ab068c0d3811705de01bc040807b0bf60f243d0804d081a06a405080a500aa078403c40a5801a00bc327806f006a0c8c6268c6b18161ef43e68831239e228c0e780bd04ba31741a0861f08ba315a050c2ef00de00d4026840d0352069c05081cd03c2015462440a1805e193c01a8323106248b43b78c4d18d602f462e809d8d8e48e2040c1a3034e045c1778035009a1034040882f11c6020c4d98c6a8103068c0d3811705de01bc01a804d081a00bc0d481cd2442073c0f0825d00aa311403080c880f700d4026840d1366318a03cc0c1039901be3d880350ede314201ac0a1009a1ec401783230bf606a40d181a50c02069c0378cf700f200cc01a891b123a04d409987b3125224940408c7c80f301341ec87b107aa009c03d820500f200bc19180a100de347c0d483cf19ae1ecc63e809d006214f407d812301fa25a44b687c905da1b9437388270d9225c44b981b70cca22f204ec04d00f21ec4017832319ee17ec0d481a3034a18040d389e7026a04cc4fb89f501030d8493a859080f71ec40178323014201bc026840d0352069493d8c7d19ae1ecc00087e124660f9c1f4845709e20204018810480df00bc191806f013a01ec0f081e519e6013420686070c0206fc0b083e8813b01343d8802f064617ec0d4860b07b20f240d386c7068233fc0558ca302ea343c258829b090a09bc4ff8031131d01ee037802f0646181c2fd81a3034e029467f80ab1946031403d811b1982142c4348d03013a293a03dc02f0646341c177830f039a345c4188511245a01ea062c02f0646341c30385fb0346069c2aa802906c2346c2b280cb1a05029601783231a0e013420681a3034e008c1bd8119022e345c28582ef039a20c4417922d11c61bfc03d855500520d8468d87890aca343c1cf8d0280f700bc19184e31a0d01e60d481a5034e24c401889dc80df01bc1a080790346069c011813d022d01e6026802f064617ec0d481a3034a18040d38033006a246c48e8135026624a43ac892480df013401783230bf606a40d181a50c02069c03c806f006607a401a81e71236247409a8133125224941b0858f0aa624cc49685cf074201ec694927b02d101ee3d4804d03321044207807b0346154c67882090f1233ba03dc15f02ba21ba037c027009a10343d8802f0bf60f540d481a3034a182c1ec81a7018a081493d806f006202940b480ab024a056c03b807b18da09741f388b911da059425540a5809a01bc018840d01ce02ac052412598e2035c64f40a5834e06940d189db00ee00040529233193e308408240e780de0f643d883d5004e0314102802f0352069493d81a319be321406b8c0b196620c400d806109f20322037c3d90f620f5401380c5040a00bc0d481a524f60134206812500de321400087e1120e0202037c3d90f620f5401380c5040a00bc19185fb0c0202ac07383d5004e1ec41ec80c500de0812092c3d90f620f5401380c5040a00bc0d481a524f605a4092806f80de01ee36381a30aa600bc026840d0c0e0f5430583d9034e01dc3e4825d106207340dc82ef022e258400182e704522c2439b860f0d661902037c02f00520d840d481a507b21ec41ea8027040a49ec19180ab009a17ec3058165095601ec03783ef0f9a228c05e8ccf08fe36ea0b2c029005e181c2fd81a3034e032e32a8869113e330416580ca824b02ac3d8802f064617ec30080e781ce16342c780690d8a0d8452a40e797921b1c01783230bf6068c30081a7037207340e582ef04ba045c99a800306c208a432a8590818b01e406287c9106217ec300802f064606a40d18949034a24c4099896b06c204d44b7858f034e013420681cd05de290408d40c5809a00bc0d481a3034a069c01889dd13ce031493d816900ee02ac0528c6d02b6327a062cd2900ee))) (q (ReplayFast.packedGroup 6 0x1cb42fb88aa850b0a14116490d8c323af2484c65526c1241630c8f3c91eb185c86040a788c2029a411c823046a08dc75348f18c323dda477c235047e3dda476c6191f2d23ae242847f22e1237e11f82352271231630d8f9e917b1864712442b8856011245cc49f0cd522ce1e68294910f079411a8dde87bf0f7c11a82371d79220e1e6930290e7108c32047518ea243ea437c619202521b630c91088a6f043c29b486b87660e943ae471b8bb61c6a433c7630baa1d7242fc3a5007d1ea63d4857b0089013e21383e90a9a013a0dcc1a508ce11a40dc81a9113d216618781650a4a05ec040c6c701011e563ca8a0c90ab00bc14f84fa8b1701941af83490b1608aa181c31306060102424c2e105ca0102423c587236a27b41b193290dce4a8c3af83af0c9623c44f8482b8ca2160c22648239d3e08e47ae4821900e09ac4d3883e8fd315a4410863687af20041a183d68fcf2384003846101ae221c3f08db287b72d3c1ed416185120184114816101991f6600f8d088fab0d7c16647d389ae0f9a0edc0250c62076a3e7c57f07291e46362836105a51d5e31184190c82152c0704723811a1d5c1a245b988321c8a26cc77908b20fac1c484d8875b0eb402044d98b721e0a1d0c3a10f210b0e26c82c30c3e1aca3ddc0210d8e0c2c3dd82d08f97041c1f347c388ce0112079c65126c22e5c67384c901e50b06396860f024e191c102c2c104091eee1de93348f6f185c73047b38a06245a3d8c7190e2a0ea43c743bd93f2077c1de84aa849f018c12747a989de13b43b8c51b0edf13fc022476d8132367404d4761861a4ca23adc6191cc11d664f8875a8ddb1844376474b87d2049c268824c8e83004470e473d8bfa1dc2391c409080f0dec203471389a2061a385c02104c5111e02e84468e0b006c8ec46fd8b66011237bc4f101c11bd631191f289bf144426f416785a2059c16946f38aaa1a0a188ce490c2e3932145c28b06211b6e00e82628d9b11fc5d146b99cde185c73945199712045c28c812e8d53010410a86a383fe06f234bc05902ad1a4689886172269114616f803e83f7497c8fc895e816b07ec05a40c78bae1a442c781f300c6031c2d684508d23175c8f640af81ae02bc3de46078d8a181a345c1790a16047a31cc0630d5115462a889e2817302e45bb460b8ba6131c022454f848a01041d483b3045914862a78736892312446ca8a01067615042d985d904e20112128c4190c46148435f840301c20944277455b8c421d02294c4f10ab5039600680e4892b14a424a840481e7194412683e10afa114a05ac62525a6005c214837900a2134c9b580b5011203ca0ebc27b03ad181e1b085eb85a617ac16a46018b0a11ac233846900ce13f402283810bba17843b6438182ae05441c08a9a8bf7346424292e88bd70c9418b87d1169a00fa163c2c5058e486a21ec0d708c210f22f2c2f3016116f68f6811e8b570d941a2459d8b0613b22cdc39508d611cc6704599800e1f12152c39d054a1f5a2cac14b1772154a2c6c30b0fb5162e1698d31007d15d6362806526520a7c25c4563864e01021ecc65107b1158619982048a870d643b283af05a914f61e183cd053103ce15a80f28917008c20c88350f76107c2ec848b049a011423483e28a73174c25745338c324162297c61920f114b630c8ece8a3b3edc289c6171f6513e62a1804489d710941f441298e9604a21eac3d51d8e408411c902882c3134c0b044e38702165226ec7051879131626e84c5223608fc77844dda1623b6411c909c898b08dc11a8f0489831afc28e84ee89570df41d2804088f31894232c02103d30c2c35d81e90c29117e27e804481b31954335932d0b120d9406c445d8c1e3162225cc430c89111e326846b033510ce23e87e8884314444ae4417879a0f0c11582250c9e0a6a208c48504de28e2207c4c900890ffe28581ca87f70794005807687e708d40078ba487bf3f1c11c8eb087b315d422943d7908a204409f43d587aa08fc11a904a87ab3b3c11b8ec8876b185c78842518ba616ac27e8251008a021c980414b8aa614940b2814b07390a062eb85dd073902e61ea85e3076a0a0405c87a487ab178c1da83d18ca6193c3d143cf86be0b521c5c35107150f2624089a908710f063c4834304d2211a1dfc343108d0eee673936109e223121d1c30d05a90e7e21183e686f717641f384c7030d0dde27585eb09dd0dd616b81b686e31ae428182ac868300642d082031106213a19ec3e708da061a194c5410a5d0c8e832861920490c761338760855b0ab427542f587d60fa422b935e8397492c0e5402980522462156c02911d509e60148278854b00a42cd42a18052242214fc0290b7909b6014868a821300a4084426380521c8a130c02907a1094601486da849f00a4262424d805235aa120c02907fd086e0148240842b00a4126420d80522daa105c0291a6d082601483a283d300a412741e780522d7a0e4c0290d45071e01483de837700a43db41b980522d0a0d4c029167d069e0148b46834b00a45a241a380520f5a0cdc029077d00fe014803e833300a41564187805208320a6c0290299043e014810e820f00a4083418380522122043c029010d0606014930e808b00a40224041805201020b4c02902d620d4082800302d105ae20a846707cd05a647a845482cb0c3c97f408d80c6) (q (ReplayFast.packedGroup 6 0x40ea204cf4b1c66478c765429f86c20a7c1694323864640821e8c50b07390d062858dee8647063c8144315a0ee063c82642db822e2c9408e404f93e60c8c02782c183ea49720fbc62f03d70c540f581d102ca07dc49d42b78e5a1ad4317802505e20adc20e82db0a4e07dc160824d08b10ade012883503b60adc67c4303a59a1d8a160c62f060601042d287da855f1b04186891a83fb21244e2404f93e6013c1918203055d013e71a82c1068241940fe804f06461ad417387288683013c54f90471f5e002481b83b920ce0c9e5e489cc8583078483281fd055f497419141fd8c2e41a2096c62d083600640fe405380a604b44b441fd88121f6429381868253188435a872d103a0b0432383c5064e0cb426b87150f1a220409487a282331b040b281d1061e02fe4b787f70c42022439683408113135c1e8404f92721904215906b09b60054931802920d23ebc27b80bf20aa14445e084b3081a00341f389691d9a022402740bf802a106c6888a0112d2145c027854d138202240fe8119017e0aba49cd0250c8210ac8358d95092213c482a84df11461f340088fae8c8341ac1918e35005241a42a990551f5e252c2154553804616e21b9c48504de072a1a3c26907e5081632382050c810d0639882ec816f080c19d8341068e213c05b8938832f065c08d4281873a1bbc42c830f0aa60dcc14049f5940a217e04a885f11ed10ae21589f3a0d2185c832442b86e2418a1e8c71507521d4c1e88a0c8413258410482f6884f109c21549f184ce1a6a4f3c50317b20fa422b840d0da9278e0308f468dfb0d7c0b244c7898e1bf24eec6192271276e2888dac93a7079471644f98ba213e24e7cbfd02ad27260088bb28bbf177c3ce431b836a0c6a09bc6191cdd02160428137086d24be7ef801121410ef62ac83bd25952496070877d88ae13c421b92a726250a0614092a88b271df42c984ff0fad14162828ce691670e9445983668fa701743b647cb936a0f1c1b3448d9a7e4da21c1c48d12490a8e1c182a28993017427f87cb099226e43e9876c899313fc26447cb8b0a13261ce87cb0729060626481808f53123c49745098be617d428446ed89fe15c4022844d09dd1ba627f87710a6e1ea41bb8402826704cc08f445f8b66117a1c4c6110dda0e243744833803620ca4e3c39d0dde15ec22f49c38d8e17aa4e0c019080926e627e85708ed33fbc7fb87691fe50e261c48782936b0e1412b49b382b60f5a4d5cb4f1321014e00a805293530af4324476f8a821dba200c05d000a10045cb47a18f423c5c11a90c68f4308e43d08edc934f0ae4573499d820e2e5a4cdd1890f12462a0e3ccfd0f0506ee36385eb01320d2c1aa81bb038d16be2d786e893332654022499788da0f9a4cac4ff1741264e2fe86030a121c6e20a83e8892b485c38d91aa867f19445c7833f0929264631184191155263e0bb8152881f1f0c27f882b081e0f9a39fc2551b4a1cfa4c6c62325f11f0e23487c2889b17442ec844c93172e3c2d68638892b008c24c849508ce101428b8044821f1b0c022810f0a3e13ba4c3c5c7005e260e1c482c692eb0d0c4ba49818312017c256814f059a0e1c5fb497f8c2225f6926925112a90a860338585054125ee30c904a92eb15a45984973801a003c0038e1892db25b4490483d8ad20d0c05e8b31113a1e1c8e6883d0d49125e0de8915092d25c630c8f1692df0b541be82d08f4308fc11b8ef485271e8414986a48ae315dc2b8496da4521a22477cfbd001e3aca411c8231d4223bc7aa4169883205a41f44497a5ee095c15e869e82d3193424b816892d709a48d9922485d70bac020477b88321292375c6b70ef61baa4b4c3e9140e0f9a4b3c1d102ca0b7c0cac3550081034e03180a1011a127c2d6829701a606542c749658a2223024b1c34b070a089a13ac275069601024aec54b0ddd255e0e7847312ad256603482a492af097414b4763909218222b9c6c505aa1d8c3af864b17250d3e2b98389069d0e061c083e292ab496c60a8c8a929b1f5c17b89d302a9201e2428c53100d252e00489498a2213dc259494388fe051a4a0c5110cb51bce48587b30a161bca2d8c3370bd514062aa925682e305c42d88500927f00741de491b92360b42069c01b01a524ee19684aa8127024c4e3438d871a36921c8c32f025d0266193832d12c101de1338076812f025c04c822f072124de240826b249d18261a7860905f6010249ac511178124ce2428f6a9263148c2a4892f893a0112496c343104124a632a91f2924f002471f492589360112199c3331809248e23586ce924300343e2491f88c2003425d491d97ba1a22453c647114e1902455c8ab0c8115c62b8804492370ef416a49198d5e2fe2465c003023916462d687f90b2121361698209142d101e585841b080d1f661388ac48f0b16bc3c245d3919625820b0c64f02c103ce02e80f2815f001c057454f8492153a0a4c01f0291133600184cc8a871b142a145cf86ae25ea136c5d304d90e862e783a08ab71ad42ad41d7803a075a24ac02309291676361859c894b12943ec460b8b5a182a40cc625103120e631589c88bc7178c41c44498c9e112216cc00d05b1116639686b50dd20e2422c44d78e32176c38a404989ae012442648cb802a006c3778bb91195245e010830b023916e631185b8824f0f9c310874b024e) (ReplayFast.packedGroup 6 0x142c0bc8bc68c73450c79589f1233112663288086877b002c30c8dfe867f1c9c31183bc8347194431c857d131612645c7801f067e068c20247db801e1e8a3ecc2670dc1109e2138b9689f3194427c43bd877a194497c87238c3618648ae43bd8e460ef40078762877b0ef430f86348f4708d433047638c323c121dec7230f461d8c031866d0c22194431083bc8f4719b439181c30ec61cfe03483610c1a4a34158829b07861cfa3b1c61913ee446a3abc661035e01da373c6e7010d1c8e30d861901e64572043cb9708d64d8404380e28dcf01745cb8ce726c209c449846358c32456a319c6191f01139e30c8f8e877b0d84306928d071a0ef224ac61922a504261f4810909cd1136431851f0c3e18842c186110ca21252207c44d081d16be00c89ee8a4f0794675885a89f31c8c30a442b80c20a24584441d84de0f22191d02b0c52408a14fc05b26d5072e0cc8611009e1894310861f0c46072c191841d0a4e066431083230396013c30886250c3e188c20e829f08560664310804f0c4a184430f862303960c8c3d1841c8857187c31286210c461844518841c853f188c30f86210a66186c30c907720f60d84308860f006a18cc177829f2436018421590711ea2094e28882528857013c37382f51e99107680f902f204e408c8158a330a2246b443e924d006a0bbc14f922113c50ffe1378b2086471f6c31a8198862b13ec1b8898683970664311861f0c42189402783ff062a28cc0e59041207a40d481c81472085072e30f86230c42072c82890892102417c839856508fa09a421c881313e622220e5c61f0c460c8c20e81cb210641bc2b2851100de22020e5c61108fa09a40e5851120ea10ac59082ef11a2494455a82d4883b4134824814720a50c8e31190450c3e286a18ac04f033218843128315083a410218ac04f0332188419187a3009e0664310861f07fe0c8c27c897b062a013c30c81cb0a2241b227cc04f0332188c822818f0c4641621ffc1990c46187c3108625009e0ffc51c84f921021f6482f44f9809e066431286210c3e188c1ff8a390b5e13e444545af809e066431286210c3e188c1ff85af147118d627c852e8b5f013c30f86230eae1d8c4fd84f90c3641fa27cc6110a0647743d9890b084618d42d784f893f711f413486ef0a06186c84389fb08551d5e1b887569473407c8109031205e408c815842b08fa09a44fdc2ef1642234499a925115691f6637785030fb10ffe31286210646149c310861f0c460ffc19147638ec627ea191c323205d28ce818902f204e408c0a3902a9463186451848819f7622047d64a31a0fa41dc836814720b121ae39b91f506620b421dec86b0eba219c3d241eb804a0aba0ccc3bd03d60662232c51126410f9622b83e4877b0ef451c8a3d08ca28cc5184a3f803a4762519c199147e02d45194a3f809e066481190311286051c7a3902b12f30c2c4bc446588ca066251ec1990f7619048134a39833216e601285b8946f4c7c3444a338c36417471d8511001637321dec3bd033128c6297902e945b007413d8d7a87e312941f8863d165128a659b91c518350ef6362802106160ef2513c653069e13ec163802e911f223c21c4a25853e00d2460c2fd05d90f461e888c09447007c2dc4199823206620e5c26908fa27dc0d981ca9437416c7d6801113ed286600f8834942710a402949ff8922106409449fb8c36413a3d8c6c10f620b5226cc50309b102fe4b080bf266927de3de85f113e746bc0d789cc93934c7c98949c1866e2d4233ac7cd0ce924e60b2830f0f6122d6134847d0cf50a0629282808cf7231c33d41998332149c80f488b8c3640fa0ccc1990f4640ba349c0111d5d169628888b4833316940cc852e840b115c1bc4199809e06642d286930c32081483e85651c721df66ca877d06f11ff62888dcc840b1a4c02781990b4a1ff40f28205039a20c4916907d116a144482c42058d26169402781990ffa009c177907d040a103482c85112486222c45a4205985e0b8410286e507d122060a38fb48ffb186424887fd05de38e420c81e5039a20c4916907d116a142c23147fd8922106461782e1040a1b9407046938b4a1a4c29747578c364172349c3710c8116960cc88810d26169219accf9244e1d5c19a4693a062013c2b286bb23e624e40ba902b028e408c3fe8692828f11f40a346939a2a1a4a3fec6bb05de0b5419b936f0a1614443fe9022927340a435d9031009e408432b89c9204624e44e049c98aca14447d493172642115c00483791c5d270624884191c5e12947d48f470012207a49cc56505de0b5419b88151d8e1c142a98f471286408a440d0270fb70dc42d2d02d0c2e40a2203c019080d06662d281990f451f6630d90848f47186483d41998b4a013c0cc852f0f4636e496387d906f2115c30c907720b23ecc23e89c88fb3186471c9077209641640f2847d04d214440e547a389221e8c297c61b0a5d1e8e6dc92c70c323ecc71c9077209600440f2832683330664320c61920d9066602781990c811d8e2819045209a1bbe3eb86ef0aaa142c9034641a40626841ffc61b0c32416483c90772096140c23e82691b2a38e448581e507fd053638d814c8b4b40bc02787250645153602d9262885709a421545278c3240ea28bd06d0c2e41c2215c1cf08fa2f4c41643d18aaa0f4220ed033031e)))) (q (q (ReplayFast.packedGroup 6 0xe840889026821300347e240d98212248c08485890cd61b3c06c848f093a22e432884690f86109446183e9049a152c45386111a4a178c3d283c30752263a084c0d900c61944084820f03461902084c5830d860e3c22a8d59093a117c08440d98932068c1c6866b0d9e16240e484e703460e342c4866b0d9e07244b881a3071a03643ed85890cd61b3c0e48822871b083c1c6839907663a721ccc20f071a0ecc349438d841e070c520800f0732070c0d1838d0b060e743eb850b0fe62f2c41543998386083c0d1838d0c1a4114311870c871b183482441a38346078e32886e682c71984242823704d219843f687cd00ee1ef441b8233073223440f187eb1afe058c05841a38a5a1b841c68a3d1d8e15f451e838d0a5a018c0d186510f9a196c288875e8a5b0e3451e852d02223b1a296c111071a28f4296857d801a3ea2296c52d147a0e347a382670af91d7e461902e8afb1f24422869b2051068e1c68a3d0afa068c37090228afb0e342be86511eae3d7430b898d1ec115f63af838d0afa286c335847300ce16243d1457d871a28f42be90228f47099c5ca88d70fd91d7e1c68a3d0a5a068c81180d9213914b60e18a3d071a18340889020871b0e34370852c8a67186488d452d8a660e3451e852d0ca2230c031800f0f9a186432d851120f5058600d81608a670e3451e81a30a651b862c4866b00c60d8c3d793148be308d42f8438d82220e3451e81c31d3a2904349c69304ce1f2442286e11d9d0ece00782350f461f2442292251e9e169c30d8f50871b04444bd40d98b120d949968217071a03641d9875e92f728f432881c3148a18344bd4a45801e08d43ed87c9108a1b1491292391e9d25ee51e897a8223019c0884a418c1a3b223f6c2670fd904462c4932906c604420b0c49f02c2028251ec4db138128e66e58f5c9467393c345c0091f990c7624288070d160c72518cee5001a3f3250dc7d30922220a4f9cf5702d23d7a4f1ced902d23b824e0c87f074125fe34d90d2921f3b840068fc8910725cc6fa80091d61012e916925f0a22012a43fc06323d11db60038ee48a1b087c4a044c3800e02aa213c26913822e521d0c4990741104e36283d882bb142c0bc815c8743070c306820f07423d6c76e90a104ce109c6058fc487431db410786510d8a0e847aa87f724723d8c7af898b13b50e86328820f0d8a1ce444183a119a2194410786c50da21fdc86c897f10b50e86133848513b6497c17987c90bda0fe41fa80b10166143401584c3082621fc48783a10cfe25f446848839dae1fdc91c90a9214a144442d848502561f3427880071b2a3902213c20f084d1e9e76b800d1f7d1db60e1860d041e19443b687a70fa73b640068fc08edb083c32887c90eda1e9e31186d08edb21144188f57213a1b144aa457d8c461c9a213c8450d36431a1ecc831108a25521a3ce85103a3a1a107c20f0ca204c4071820f00ba1944098834681c70174235936101c6476405d876c868f11ac9b0827101c60f643e9834707bf0ce444180f4868f194423580e30afa01741ec8426867f33448cc42d980221f32107c607041d093e0bc811a841f0b641a3820f049e3aec16c824f068e083c19f865100221f24362923913b63c6219fcef506e2186c77d420f93c61b141a382d9067e1944461923900c6083c00887cd0f9225044228f2b0f4e3c92107cec31d7e2504134925107be083a4f1c3470c323bda1a3c2d913c627cc11a824f0d8a194491c83471816211491289fb8c3246121a3c347200d27ce127882293c70cfc16c800f0f9221144f18235244a1b143288063001e1f344a092390fee18648cc49e38ca21b144f149f18c323f824f1c063001e1f344a087f7064d276e422883104d227048d442d98386183416c498ba4be48b43ac48638c323e6a39fc6192335183603486510d8a1c9c1b0860d251a1cfc1c686950eb9208e30c91308fe71b0c1b9444d8c3644d21b9c4670b660dca193c61922790b6632886c5064e113416c87f324721fdc2a188231d49150e36286510b061ecc2a148239c22221c7c847f3864e113416c86c506f236542d9846710461fcc1b98ea48fe70de422b86512472003c3e48321108a1f9491291e51e7d0b667508f750b061ecc2ce8f371ef213c416c444d864e218c3f982670fb60fec32886d11bfa160c3d9859d09fe1132431c32710c61fca498c6192009218e3628757001e0de46ca85b308ce25c41b9c5830f66218c1b9876e8fe70c9c19f87f31117003c0088eb48fe71f3443e86c50ca248e430d86190fe618e61b891308bb712141378b1c86e7176c69243278d8a0cfc32883730c72002c0f287c9104e20c442281cd05de222c4788327126208d40db82d7181a0842498d2391d51222e36286510fee002c0f280770a4e1f34668885b228518e644587c90c7221147068df1046a48e49128e149117003c0088df28c731f343ab87f710b6399a1b9c33f06e618e4440c00f0c323a9a31cc65111861f244228373110218e411a92250c3233447cb46398c723ab2440cf7b0c73276c6ca43738ca218644618cd10c72003c0d981b51e420dcc93985111df918e632888c30d8a194491c87c9108a1f3431c885b914621f43acd2431846137a2a1c34f0a861d623f9d1352282160c24287f3073918e63de87eb0f9a21f431c8485106e09bc1fc82ef0166) (q (ReplayFast.packedGroup 6 0x159c03d84650f46186408c833e80f71ba43d780d90396159c362806b24d61f6c00f807b10691f6e05586348f5f036437486c524d6109e3e486191062109c8b846e980d61ba40078011001619d43c2ceb523c63872374c6e901b2072c2b3806b0cea1ebc23287cd1146224403a87850fb60ee48a086891fc51f6e2b384650f9a224403a87850c4236e44ee47d98852049a3d7c0d900d6072c33a8533003e1d023c2ccd122851d06311841916e11ba603580d90d2619d603085e28c1b003c0088eba8a53186474743cb80161d0218dcf930c2e3e3a035c3cb01b201ac0e5831b002214a499482ef19a2004479f826918ee08dc79e45298aea3cda18dc0d900d6072c1e5831b01b201ac0e580110c3215d47f0431ba6520bbc18d43cb87961b1493580d900d6072c294840f0cea183427380d900d6072c99482ef06c623b423e82690c32294428881651f3519d6294866b0a5219d40e186e913ee27fc7c146e98a5219d44fb8f97031e3e8233ac0d900d6072c306c57511e114a606c806b03964ca417786c5103e49ac2ba932905de14a22c1c6190ae7186c8cb45378c32186c89d45298c3220dc89c440fa4ce161c4238363069e15ca0dac62103690f2e06c858901b20f2c362926b0b050f2e06c806b03964ca41778836874318647f743418a522802087c619201d02fe23e867512223daa03ac47d10ad01ae0878341001602fc0358075079634141d043cb86e201d21a0c0bf00d601d406c83cb001e00447048f3b1d360de41cb91df08ae11b479f83410a6d0f2e06c807500d602fc2c48d0506e20e868ef88c482c73e3430b8f8a821f03640358588817f01d406c806b017e05340f2800b0f92186c7c288310b4e3e0c4e6810f1ee502fe035807501b202fc0a68e0e817f01ac03a80d9029a3654281840e80d7058c05f800b002201ac03a80d91c42186c3798e2882c7036403a806b017e0044005814d1c3d043e0f283a0817f01d405f878500ea01ac05f91df026203641408321239a03640b19171021e1f64894416381b2058c293810f1cb902fe03a80d9017e053631186c304a210640a6850309fa0cd437484d1238102fe03a806b23be0f2c8ef86c302620c848e687af017e188417789a1106e18323d7ce750a4e45921e5c6f100d601d436187c9021e0f6488e85271cb5043e329831480d701d403584fb0ca61b0c1b892390fee261a035c07501b204c4361837907960e5c931810f08da01aa3c2c47f14510dbe3fb831480eb01d4273807506de002c0088e0900ea0dbc008800f01b21e142968e9a8f4711f43ed89da8f0b0de422b8f3b1e6e1b146688567086e3cfc29dd1f913b514a62948d108677186474041b58e5a156c29d871480eb0dbc007801100ea0cec0da441383f620c219dc52d1d7506d606c836f00ea06d419d81fb082624ba19dc0111ff106d61b7807500160044711801109223fb20d6c4911ced01d61b7800b067606d423f856700ea475c0d6878507721e8c2d3861b1d2d1e8e008800f24c6016c76147858ca611fc2b391d700161e144618e948f0b004400787af24c506b61b7833b036a159c0d6847f23ae01d4008878507723f9a3c2c0111fc506b623f826703591d7e005857c836b06d406c836f0022003c2968eb8836b03641b780111fba06ce0da81b324e506b64098439035a22248d792e68e23483c1ec455f86f214a46ca438f8f0a1d7219dc33b06de3344362800b071e01d43d1855f0e221d7a2afc00b0fb221148fc855f08ae47041bc8e7086770dbc668833a8fb747e442b433b871e159c03a800b0022003c3d1833b0ebe178c3d7c05b1d7d0cee1338237102611cc0c7916506763a523d1ce8b0922456a3afd11d0922398a03ac075111246bc0d99340871f036400586192296124473c436f86de0e3c27347118ca61fda1c7c38f01b20dbc43a870d8f9a1bde43e889112bd0e663108c3a86df0e3c1cc80d90b121f3444888a30dee215c23e861b0c3223647cc8f970a160dba37bc5890ace1194431439981b20e3c1cc803505de20dc30c86e119a245c2370c5670d091b46242826f0cf50e6636287c907b21f3444883990d271864893439988fe215a1c7c399071e139a1ccc0d9071e1a4c1cc46cf8c321b3a349c52d092a1a4c43a46cf8c36461a349c6c50f920f643498c0922651a4e3de87eb04de120429386dd0162397c0f080d5109d115630b8f78871f0e3c22a466b8c32186c7cc452d80b6178a1c7c0d9071e0ecc31180d90a5a4b1c320452d8f9a22443e484910c46211436286d1181214b48b887d90e21190630c861b22e50e3e3e480d1071d18368ad87d92239178e3628a2487330e6424a84910c46334439286191e2e3a048c2888722610e661cc845588aa18ca2c4c6191f15115606c861907663e2a1ccc0d9073211522c1c61922e115f630c8e788733188c24887cd11221f2442286c518121c9429683991e421f6477c439991be198489c8399225114b603a852707b2397222ac0d908a9126664782d288ab1f3444887c9071e334403a915b07323c1a207c61b1f090ece37b85fe8743491401a438f8d8a33448a6883707b20bbc1c7439988c212ea1c7c035222d036606c83738d86160c32884ef09da15041b9840e8393121459b41a3884a2e5a06cc1c901b2068c4e086e1204d0e36865820f8c2e431a0e4c0d90346) (ReplayFast.packedGroup 6 0x3f3c8678d4b1a9e3b9c288800d166e23e42599321090611dc29a84f50add0e060339263077a1b2c3c483f90cc642447a981890701198e033826924c60ef436586f103120e04863878d12d6185c177866321951bc69408f5c87f3019c9318ed51dba3a7c28883f91dbe185c77146cb890a09ac5408b210a22233c76e82f324c602c406b8e468cd3044484590a3215642843c485110c2e429c3338f5514220fe633182ef0dfe2394473925f249a255c1fc46638036062435d82d11712045c17086628703144447c84b32642103427885550701199e242826f1501150e84c8fcd2152436413485431dca1b5c5cb8e4f081a002438289331ec5150e00687c9108a25fa0b8c1710a3318943dd44cb86861f2411c866882e30fb422e84c909961bc42a189dd09961bc42a185c907da117426481710cce1b1c28c87b312721b1c4ed8c0b0d963cd23d9ced51d3e1b2e4ed8a1113fd1466242892d213614647e746678de2150c2e484c9203e40c44d2826904aa0f544b58b2705de22cc99a42a58d8e25f446883fe82e3422c7df8ed7215640846058789119e239447f83ff1eaa018c0b882a50aaa495c3a18337266a0bbc37d86ff0d96142c48590a682e3408476b8fbf02b610b445b82550c2e429c3d981710882290c3338a7a87ff12141ff44cb89921b1c21a84ca93bb42947e490d120563b8486d8c0b0472211440049399f7a424c6058939108a200484d45d99ea63cd47ae8e9f04d24bba265d0991f9a42a477289dd21b1117603388ed0b0a277c3eb839d0f6613fc300844f0bb212c408384cb086a117252fcfcf2062495c7734a5d9f9a40bc92b8ee48bdb12142f64a5b890a35fa52cc5110f1225d252bc511148929564629334949f0a843dd4a4d801a2522524c70512fa3d62522c00d1b9929067e690e1205e3b944fd8a3d8ad2495a512c56908c9286e0068ee293ff0ef43e449fba1c20d0c817495985fe256228cc9db18163b9a17ec1d1061e006c0c482fd0a3127b6548883293bf16143eb839d0a82019c27f85258c021492264c46b0992339a4eecc0b13b52166868861721ad14963d4844e88df31bc84944358d8e149442c84ee82db0164237816c87cb15942789214820b038427891c108ae1f3425988910a1610d4239810486a3142c23987cd096622441f2843482ef0d440bb8150938312045f949ab8c3243ea4d0c0091f89265e30c908e931f37fc30b8e02930f134c1f149838d4e19e24bdc56b0686495a40ac56b068620524b9c56b068648c24acc2e105a124ee36380aa927308e411f908a90971864748404380861caa205c84b0bbe102a213c01f084d24be12e937e822b11cc08a49239e1e00347fd48f1801a3ef22e4c84b0b921e72476c58500ce0a9246fc26b0889235e290864291873da40358f5882a7230c004800d1c01044e16a811302a5105620a8996918b0b444b783c585da0f141b348c39d7e001c71348839d66001c70d43bd910625cc1de48b99172382c0088e089173002c0048f3491332264005800f1be1226670580071d3d221e89f8617228d218e00380091d89215e827884f8c2e412a426ce59000e3bba423c8471c0a00347154847800e0024761482b9c7e00247de481f9f96185c7e348139e821fb630b8f3c8fc720c4422876688ab11547bb46e39d4e185c75540778cc22fbc03b4609837e277c0e0451ba542488220bc4810dc509468e4862304a2105c20c851b0f0a0cd48e0840309a2128220bc33501c2105c3568608882f0cd43568416855f0bec18282af1306010225ec35f00ca0d4c4958bfc8793193c2c541d983b209ac28584bd07911ebe3098260816f006405b80048113184c04446ed89fa1bb2394c6b50e511e86360893883d718c40f5478d840e1e823c2c60313551dc6360884c8b27184c3c642b7856e27fa1a7c34f0b250cd631183348e27119c1f5427584fe09d2304c4fd0ee10abe9668608850318bc157414b82960a02246c58509191ba623483ea8d8719544ac4697856624ea035c1ab00d5146e128862306e20cd428d84190e264702250c623066a26446d183d30e6d105e08291c10942117c070438585da0e1420b458b879e162c1d583488c6b1864885436da48e1caa0ecc48103b20db441041d981061f8c0ec45738c323f5224cc1790d2d124e3e488ce80fb01f410844878d8a1262213c49315890e6644c8486867f497c8fc847d14de0cee48883f480f70e6441d810c80d701ac4f4807a82331c1408c414d88fa09a4528411986c627b402f818918060e1c982407b80d601ec0a680110016046419d82a906e2186c714433b80c2002c8f0833a823305340058011001e01ec06c806b084e1b0c51191df0f0a046419f87db0f5d109e0058011001e288c21386c519a2388c1bc91e308ae3c3477a853b1e31109e73691e31e050536035867501b205343f686c3084e18d43ed91df0c320dc42b94635884e477c68289dc884f477c36184270d2505363f691df01b2053440986e90c69204e30d8371223d1fce30d8ff28a7714ec53747ed80f633444fd87c90d8a276c41147db88fa276c92f91f9235a0b7421c425b8d5e096a374c6c301550dd6117837480f71ba403d800b0022003c36280d9039601ac08c8a23067e1e8c93587af9d7e478c713433f9c3e478c75b41199d72478c710407b8d8a03640e586e90f5e))) (q (ReplayFast.packedGroup 6 0x4760888af103ee3d7c084d0db1286436204cc55f2055014e0048fc8805b00ac05e90bf08fe27a47af402b80a600ac8508371053100ae01580bd00a6427c23e81090396159c60890a902ca0cdc3e3815d240d00ae05e8053213e11f4720802b214200b40e58fbf0012306c514856b215500b6029802b2142103c85580bd213e11f41f6814b215217243c4816d211627a40a28f55028605ca015c053017a427c7208099211611f408481cb00ea159c60887f11112481c8e7850b07ea1db4015802d08223d52084c053017a427c04c908b08fa27a47aa826f021242a42e08621215619ec2b2923a821311f4288814714a22de4855409988fa07dc8548147182242ac578902080a7014c04c8109023a1b1c3ed814d1ea6478c76a85351f7905363669092823b02d404c410980a60dc405e874e8133014c05e810903961b1c0a6847d0fb6026471f8fbd0012306c682856b2135026637789e70d8e1564010830b1b124cd44b7811d066e0bb42858099235a251443b825d1731053672285190d8e1b2a084c053017a052c029840f0b9204240a686ef0d8e11f405e83ed054a438484c826913d205140a18f6316fa059c59182f78f022dea152c40f08fa27a417b84390aaa0a941ce42f79112231c17b845b03b2426a17bcf53117e3d92152c6ef0a16147c6f7876f08ae0e7a0a6c053081e02f436386572575042602980bd0d8e103c084908f029a430c109c6570fed053620790c5054a1112084c053081e04242a285cd0c5e0c341b887b106620bb2084c0bd00a6103c86286c707da430c2e4878902223d640a2848504d620845408b7d066e142c29e82f71a62242c176405380a602f4109814d0212072c05a833b2121053605a814d039601d42b3888d101e0c7436087a302ca0cdc49b8f530e0a176a18ec47d1822159c84c87a308661b144fd414d802a1f044f4814d061e05942e083370f1a10cc18e85651ec9053629d8fbd029a3f32331c1471ec914ee29a8be91dc914d623e86628427014c1098534867709a423e937f219e1b144ed853b24be0cea29ace4708fa14d23d9c343111d084e02980bd042611f43d981cb00ea159c60887f11112481c8e791af0a160fd43b687d90d8205943d18337126e3d4a3ecd0991c9e00b44e6476d80361c143b6830f02ca047c19b81790f8d1db63b68e4e8f671ecc3ec478d9ea61e3484d47d99f7a05343ec8fcc829b14440a3814d16f23f3a3d9c47d17d21ecc36087eb03961e8c49387f08fd72fa43d987d98b82068a3d9d0991c9e1ecc0048611116a1ef23d9d0990ce2393a109c21300a51e362b28936842702f410986f183ee11f47e6814718223f3c57881ca842702f40fb847d08f205b40e585671822247486e4053817a42ec37890bb016a423c13484290f1a014c0f089cd106220b48e68213066e05944c590c28f1b1aec7e180ab001a3b6c3828a491eb21f6443e85ed21851d3e95890c08de302f472286f121821d3c8478fc30ce2252c36090c28e9f43040fb90c312963f0a378c6bb08f21b2e8478fc30ce300240554669801202fa331c00d0905196e00e931480f3001c03c41098f823b7423e8109090517e62af81ca8bb73b549188fbc8bb300347e3459b801a3f0a221c4431ca115be94c87eb10ee22244af455d84ba4b922a1c461001a2eca29acfc509870024241cf6b12222eca23bce45028e393a222c9e91eb1110e0048fce887f4d2c33843f9800e3732041c51101050f562358ce70a0e17e21ccc06724c50e063c38bd084ab0954869429982e2428a12ac61721b905c630b90a6817b02f412a81710d8218bc186872708f2231416a417184aa02f40b88299070200844f743818c4a1c9c05a83bd070229041cc902b144a436a1ccc51107323f3c5228ee6873314443c489751f5229147634381a04e433c76e8e4725c621143c688008533095405e81711f7e408485490a10c4a02d43938e41215600245124255817a019c9b5816d8c4a0be4010830b08f204440ef89f90a7a0a6417683570599044600e82f9061606243a78b88817b02f43108727034502f60b880bd01b219447de909121321b9c52b8ed4817b05c408880bd02da426c7e790db219e4384134851104aa3b9c36b8e510012373212ad2ef21a905b60b88111017a05b436b8b9719ce10342788255219224d486c425584aa09a41cc89351f9a40bc1c08e4e87333f148138e4707030024222416d82e204440b6902b2192243c51290d882db05c408880bd02da095680f909114b242620b6c171022202f4134816d1422498c1bc8143087e110c12a85d9090a176c5ba878d0ad20f520b6c269077a11148138ec7205e38bc7d484c3149a1aec81640bda1163efc81090a92142036428890ab017a226c91491cf1242490c76b840d172d044608881a302d909f6310842906f21f64453872f12d1068e31087a103a20594398872d04f905b608881710a860e0436b81a3172e339c206842309e20e641fc816d126a43221fcc935219d05b6382878900ce05b4022857f0f9e17842cd815708e621dc19b88c911f620843a286770cb23d721ccc1710a8619a4852438182e210b4088854300ce0e0484a8d3d1a7242947e490c9121e436c2888b3711f212cc99087cd0f7a1f2429a84b709ea157432d91af108a22c4309895507310e060b8842d0222150c09886690702) (q (ReplayFast.packedGroup 6 0xe12208d0af1f82007485c828123b242dc76c811120460d0c1fcc56907010f5620c80e112d2152c4c843cda5e60faa1cfd0b7031e42c21c2cd9921610e0691892a517e90dbe2af90ac865f42bc81185691f820f5418cd09d1db213144d9431597421de422c87828603008c078417780ca05dc0ab42a5921209c425840dd81323d5c15085550caa248491488fd09c21a2427890b501ba1c4c85b84b10e8622ec22b90b10cca2c52150c2ab113e115c23584731db22c54197807884433efc0048e4082673f040048e4281e305ac41a848b142a107c25040bd93da0a5a04cc02b013200c2015c0bd01e200c401589e70266194c01784fb054a0c542e38309079a0a6c4b14133844200c405e89e7085a03c4363802b086a0a8414a81cb026615ac18c850b073a0c042a6831d8b220de2180c8b91056107451941339f9e110c006854d1dcd02f6018822106e203c4363802b05420a5405e81331f8615340068eda85ef47dc0654275928a0c0413a42a5805600c401784fb064a0dc43298531055e0f341764221806200ac11086530d8e0dba14ac06506be12e46988384844302fc018822106e2207a110c031086a03c401582a1052a43148478f590442430a14ac02b00620a8421a83ed0d8613244e1837108ba134c2aa833714be29743a482951472185c137909685431b1c2ac830b266a0f3c4b78bab06020dc41764295a17a3b7c81485010d85014e0298e4a8443124c1ff41cf86e223d2099d2b31c8902f603480bd24c60ef2098c46d073d04265f382dd183502f6034926308d624244f782ab004213341e18da08173073c0da8381105900c601890c9017a42fc01580f11ebe042486c830f006a02e2084c02b0a22250c4b290db10f215d491488d9205503c61fe802a817b00c405e90c90056195403492631c96021c4348ee10a1a436205ec0310056181c86d8655219202f4222902b08e621a493090d8817342fc23f82f521b501d603491e8806300ac01880750cea00d43038f5b21760bbc18580f1212101d6018802b0c0e15d40e5803505de19d4025830f086602e460880752132146c7b140b99eb2423c12990c280970d845894031809600c405c40f18826488205cd0bb08fa433c01583ed01e205147ad80b9212209bc08490cd0d820c3c0b283cf137607cc5ba82210fed04261ff841d119e15544dd82f306a605e420b40b9a17611f486781f7219a1e244eb8065039626ec0f98319181e142c05c898881e342ec23e802b00c247843828e471dba27a485d89bb08ed00c6015865500d2012c86792631c8e2a5c8488869219a00c47ad8087090a09bc1ff8edd119e00ce06b85e48063012c867802b152e21a4866878900d2498c72386550036111438289a10266177c2478edd1f8a03c405e90270cde302c0ad88cf128e2c8412e89b71ed600cc0188a3513ca0ae42b0404b834604c4025802b0212018417b4109a4c6042414a90c321c215948f484111ec50a568f482a48263012c01581f713ae0194030805b039626ec14a831d1dca00343788fc2809700ac32a80db009502f61af838a809700ac32a804b017a438486985690dce04c430b90dd0d7616c452e40bd8a2219540349263077602f42b49261084211cc22288991b9902f672883f91dcd012e21c802b0caa0fb4025902f06be0d246a082a107160f0c6d2404b805601a493186550a22012c1dd88cf11ca23fc05e9029203e40c44d286170cce40b47a386bb003617ac09983370a2902f6015865507da14f404182ef017a0f0c2b7c3491b4a350205ec0bd088914f686a858b0c2e1aec86f41338caa11cc222813309a614ee35d858a8a6b11f42b38075111222348e7922909c213c430283e88a2b1d1432c867689a7121451c44ad8c42191223bc0071835111600d870500d2498c22281328787195403483c3079a0a6c40d41338caa01a444f85e7133e17d42eb8132888b195445d883308ce03c221cca97005510ce23e84851eb110463458d48871701943828189095a0e2c5fe43d1816a391a19dc59b1db50c7618e85110392234c7ac433188fa1fc2197c25d045e26da05ec49d01790a562108294863b3d8c37090c285ef0a9487090c31ec611f417acb19056b13c417a42a58a220a545f490c50cce423a150c9e908d62424155827117150a563318f5883bb11f460f41d79176227c2bf87c282e725f4388887d07a105b63c4856b0f6505763dd802106160a845dc89890602045c28a812e829b1214410411d802e0a0208cc849185d042672384771ca100f6285801b0616262448b8193024200f40f089bd03ae0774197861112de010205ec01b031249245c4402d803606244fe8833056a0a541ab83ab130100ae016802b01330dc442c407d85ee1f5a039c4d30c1620ca038c00901a100b601590c9214a02f485f802d219201c404c90c880e34db47af847f0f823b8403e909504ce15bc058810900e201cc6ae41098e1a3d7a03ecaf103ee0422016c02b214a02f485f8e4b005a40ac2b3811921b21b040fb8165212a0cdc03e8ee10e0a3d7c23f871080fb159c003859925c612ec407884500f904662b3851108ca1a0c0038f5f0e0a3b82016c02b1c9602f485f802d0e0a3d7c23f84c31f9100b601580bd217e047484a8e4b214a3b84003802d1ebe11fc1338078805b00ac05e90bf0232436c2b2802d1835) (ReplayFast.packedGroup 6 0x23f48bf8bf522f106ee318858d06160a2c13d811902df186c8c04167809600f20a2c619202902c601e83f1002e3f2486d8631003a236c24890bf1c9615940048804807b00741408bbb007a02c4857915922323fb432d81cb10c2037451f8f0281632eec01e80b1213a445c32d81cb03e625e4891856522423f6c88e87890c36447c51f86bb1de2056c1c08337138a0b54172830502de1e7c54640b192f22eec01e80b1003a051432d81cb10c20d0c0b38ff11fea210412e8d7682cf037418583430376059c51f8f06837728fc7854167803a15744204145807a02c430d847922cd02c64bc80b0807b0074140803d028a208c85041459776196c01e81cb028a059c4bc80b5037615ac0ec918f1d0e11f40058c1a83b315ac0ec8231a00e037451f8f1883b311f40b641bba322403423e8011166e2ecc7b5850b08ae103417c83e31b0e245a0b3d16f1ff200440aec7c9108a28fc40082351e1905165dd865b204e26ec86783431f8a0074002805724ae3b7201ec0b51776196c01e81cb027205144bc815d1cce450c005833082bb159c2888c1108fa01bc7f14145a25a44bc027875f144904e64bc8030807b25e45dd865b027202d40a281cb0146070c0ae803d0c3611e474b403d8ace002c3f887bd26420fbc3ef803c82bb159c2888c1111b211f444e880d239a23ec30d861902ba0d0c4ba83b710021d1c09f878b046608c42d4827282bb01bc80c4145809e1d7c0a29183200215a406e8a3f1e2505165128e7f2006252c23c91808273196c5dd803113760a3c40c801d23b20ef42328a40826b1864787411d8c32462a06ec235136503561a1843e818b15a41a1884081630374859407d8c4a28b2017c8d70c8900b6301872f084a22aa015c58f00c617dc24e8b52802f19b4015802d04a2005c03e802f10aa19d4177805b1eae1f4c41b830b211901f6336802b005a094400b840f20461b1c84e839f211a09a406c90ad07463d5c5dc8143028a0f6422d8481155a0bcc3e480b1102e031409a81390fa603542aa845714962d8427189530fad005e336802b005a09447e090b907823d5c00b807d211a0574811811d0ad610742ca90b6823b19b4128802b215a0efc08e415d805a0944336802b07823d5c03e908d04de005c363829b079e42b4177848124420e6c418817923f228bc1a9407d802e00b4128866d00560f047ab90b900fa408c5dc815d215a15ac1508817053e22443e987cc82bb1b1c2f581bb04e901f600b802d065e1eea00bc02d04a219b401583c11eae3f04363909d002e42340a1897d07b2059c22d88d100fa302c08ec4c91db101f6128866d00563d5c13590b9215a051424088170cfe1554591807c802f057401682510cda00ac1e08f57213a42e408e90b703b242b400b8a4f11be408a0aec02d04a219b401583c1213a42e40ae82a521190576128866d00563d5c84e841102ba42b2208c2510cda00ac0ec81f7216d0efe336825100561b1c85683bf0bd61b0c85b83370aaa0e021e0c3fd07450efe128886921590e8e01682510cda00ac363909d073e423415291e30fa602aa152c66d005a1b1c128802b05490e7e28c802c86330c6414d4399a3ee0db20c7cf63031e3d72016c66d0aa600b2085c023021504562b28c1b022a4c82197c60f0c22162a18cc35f0bd6184434742b18c622012088c01f2629038e1df825d0b19012e0129314805b0264857802d022242b402585752046159c33a8f5709020a843f8854d0fa5012e04c90af022242b4016804b211a427415890230ace3f040718e430132408c2af90ae856342b413486c526520d8c17782b11eae120441b871107361f4c2aa849885631b149b682a5826602aa025c099005a0a94025909c854b026408890ad005a42bc1528f570562408c2b38581126d0ac604c8761073d0a96088802d013200748568281073d005e09987d3002e27ba088c099005a036484686510d8a4aea016c099215e42e406e802d0222408c2af8fc100e2390a088c565013242347e08111213a01944f48f5724c60a82088c56501c6390c9b68f570902107438886c1216d038e3388baf0d76228c34490b4805b026406e908d215e42e4856802d01c6408c2b481110caa3d5c1378fc1010e21a43e98ed9216e1b7441b87cd24ae1e240f082ef11a20cdc16686790bd61a9c12c4111a15e04447e040e3805a026485680dd01c6427414dc6551a820d24158829b169a22a43ea40e3813200b47ab80dd211a42b485c8fc101c642dc360827d0ce2390a071c39904de3f047218133175e1044330402d81ba0264856908d217242bc7e0802d204615a4088865501c63b645088e430b32495c91483370d1221c42f54111a17215a484e853f0782211485b922d0c6e1a2418c84f1062a42d2016c099215a01d404c80dd215a42e47e0802d034642da016c7890132423484e82690e0a3b6401689d108e629fa06ec099215e42e406e90ad0aca04447ab80b5054304cc6a44111a15e42b405a81330222034481140dd813242e419780b501322eec7ab8e43054203742e885d71311037604c8e43177642bc7e082a501ba3b62197d0b9215e42741978f5704d60e8c00b933f20460d0c2b48841023a42da1d1cf5704d604cc3a687cd0f920cdc4228d19082242dc36083a2882323443c486790cba42c2197d09d217200742089315065e))))) (q (q (q (ReplayFast.packedGroup 6 0x22c0108099007200ec2d39091013202bc35d8fc5085a02640fd83d92142193c2c589bb0d0a00340048edd0a9a391a057d0bb010f1934086403b8042021c01c8173015e0264325808f007505ce0438039004202bc84d8943213211fc8498fbd0a862c6476a812b89e20c52086c61f23e502be0108087007202bc84c908f0a220264326802107763b5447887fc815f0264450908e810f00e404380af02190486285855a821b0434095847f05ea4382086c1210d6a11fc04c808f074607ec855883104ce4b9c0da81e10d020432090c8dd0131021e0438039015f1adc0b940878072021c05781212186427c35d898b07b1048604c861f007219348f940af80720264056c6bb02e9021e04c808f11ba228435a8627217a427c133872d1f864bbc76d8315010e108c126830f09ad021e3968099061e164a03cc361090d00e6045838d004200e4237403b8256426201cc087013200e409582b48073021c06c874e806f142c17780010fba0c8494c80d7006e0fbc01d8039038a048412780ac806f0bbc00380010fba035c03c80af038a05e446a8036810f068404c80870c4e00840ef81eb0c9a49e20f5c6c103da4ae430b90bd212607ac85141eda12e429c86f90c103d711fc2b2871083bf022c1c641a18132193c94980878132022c0d0864d010e0e3412a81eb03bd068604581a083d7185c40f8a4d1dbd077e7e58a571dc506863a782550342083c4a192b88343432c4a190de81170dc4045409d973a0f62045c08b04a20e12045c0990116193404e408b8342022a0e7c64f013906863638175013105ce935809881170084045909f21461bcc0b8408b811600c405ac1cf2179022e84786f308dd00c623f86c702e50086078808b004207ac018808b03420082045c0f104a20bec205402583da0102010c02501e200847ad8f630b723d5c04580b51c15022e078830b03da20e408c83bf1ec10086012862b01e216e414f90af011642ec23f92ab219e0a0485080210616077c12e937f039636d41e88edd21421f9c863408b853e0094078808b07190a7e2dc802501e20a7c85b82cb0542430c23f92ab21c21594185883903da046486e891d1f990a8607882a1215218ac8698021061627bc0ef8fcd081e3b92165c0f10b720a7c85b80250c5640bc16590c308fe4aac870802106160a040ef892f21510b2e14f80f1004a4aac16590a9004227bc520429f8b720094078829f082202d42098511004211e46da83bd17ce3f0c4a490c0882703c495590b9215a159401084791b6a3f0485a896d1db1104614f806713ad103e12e92ee853f009431580b500420c2c14f440b8132076a012c0f1013200940ed43f1801e1f3217dc62b0f75075618282fb03aa246402040f18a3203c21e0c6550a750a86141864f069103c607880b505410be67318e6717d23972078c0f108f21b3a0d0c6c1061a0be40f68a1705aa25bc25580410b6a0ea44d691a50c7e18ec1bd86a081171aec04540f181e21b043178479034103c61e087fd01e10f7e30c861b20210f0623c8274859701a40fc40f18b7203c20fcc62b0506193c0ba856d045a0d5416581ed03f10a06010830b0bdd084e360821281e311e43914025804a11e41404025804a03c21dfc94b1e690ede930851108e620f21d1c47f05e90e7e23f87e6825711fc09542b587720952095c511056a04aa1cdc06524c507e60fc8040821311fc084433388fe307a178c61b05e10c0e1ef85a30671022e315808a85e7183c37342f18c323a3216dd16b054a4642167c81d20f50ac630c9010855f0dc433542a588fe2fca150c011001622f214fc1df05b60ccc09785f50a8e16f214dc48500f10a3e2358585091a26544ce8394851700440058e1e831f0ee40c74281804a09441788835132623a2029c01700a509ee00b8fc884e715ac06e4233801638b2076c61b0c324672058c00f00223ae203ec189029d00f607685ba803b02c40f5803d01620fc43188427003a01f420c80fd106a26446d18303089502c605892ab007908c690d82ce827300440058e22816304e4058803d00fa0c0c3674139846200f409c807d06061c8a118c03d19a200741408139007a08c4119827304eb186c39f42738c32144430d85831aaa45ca119c651003a0a04362862500fa0abc48d4231846200f209cc03d0272005c95590b2846301f418140318062076a0f9c47d11c107a6299909c83b7005c85941d9802e43220ddc01721b505b633e843682cf186489f415d8c323c82071c6191e4d02c601890ae807b22b401e404b8c3245da01ec01d007a18c41f880b10502236c20580e3201a3f7c803900b1ff2012c0e581f302cd038e01e80b101c64284318858d06160a2c13d81190899038e01e83f111b602c40719191219245ac02581cb0ad608c2071c03d07e2236c05880170096072c0f98011003a18c4140840b01c605742b580dd02ce28fc78e41678ad60d0c3c4816d108211cc339825d0dbe309c31e81da82bb18c42c6830b051609ec08c880881c7236c0ae916e816300f41f8801d11b6059c0e580b101c61d047ee40e3803a0a043a090011ffa400c3c4856901c502c601e88db02ce072c00e8631016206ec0ec801d0ace004415841d98c3607a489541bb8022072c00e83f10c62214c0dd83430ad2007414086310b1a0c2c145825d04f604641db88430c36) (q (ReplayFast.packedGroup 6 0x185c18e845f0d8e185c2638175201d131e2b5847d240e032c2858889073a473c2c88ce0863b1b1c15684f101ca0c7430b8f0e863b1b1c15684f101ca15ac30b86c702ea3c8405f92070012142c6ff831d0739129e7ff80e51e21045e80180e51e29010e19e820905ae1b1c15684f10052123408b804306ef406c18fc0e51e61010e0218fe51d82404440a8ffe8087039477d8e031e463c441a18009175e15ac19088910085045e19e820905ae1b1c15684f1022e11648018fe9067a3b1480a823904120b7c17186c7055a13f4014803105963d1480c83a5266a0bbc63b825d086a01040ff89190d5e21ac18f870706ee1a8221ac3c7075e10d21d2c367141a0e941e38435886a095c0de445981ca116223ace1d0596389a219c1530596111470e425f8012054c1658df8822f0cf410482df05c60b5c36382ad09e206ac30b845f022e4cd412f8fe1059611dc8078433037a07fc02083ab075e10d2219ce251d7a001c219425f8ad603946ff8ef700122ebc1a18b9518363a4c448890104be11d42714117867a1b1c15684f104120b5c30b845f1b120b8c19b8367141a0b141e38977074a095c08b81bc88bf3c3c0728ffa822f0ab4278856b0a2a045c7f08477086a0b2c807443589fa13fc25383e70ff2117c2638434894f108c31e84a70089045e004880b0d0a045c75345159bfe495c712450d848a07fc4d845018d8e05d454f8a2689f7341477c44e38e56225c3a344dd99a23ca202cc05906be24ac50583cf13c20acc1d58040867b082416f82e30d8e0ab419e86a886131b1c18484cc89af082416f86a8894f0a44253879b0d41134e40086650e8d0cf64bb84fd060e26bc28f899908460cf2266c35705a9128678f800d201912667ed800d1de1124e7f5800d1e01123600a848c891f123c0068feb1e723fc45ed8fee891f3c047518f0517b63c1a246c2030b4210a448a888500a1121e70986171c2d120600480071d7511ee30b900488df11bc7f944798c2e3fea23bc1fb0fd911be30b8fee806709a43f18485006511b630b8fe080e7127c050808d00e602f222ec45d0c2e449c37b8f7688bb224443e8f7912be44aa22dc6171e41116630b8f26889b3b0430b8ebc824f1064093444b92a224644da44458012001c75a44438f8610f612684ea88731f344519313183e13cc27a847b08ea22ba21bcda31b7a22ea21ac4d10d410ace12281bd05660892120c061041608b41208228886708bc50f42b98572194430a82570cbe269c37587030eb910860df81c1018207841178ddf1f3d107e3cb838e882f1f8c92f91f923d5104e10a81bc822f006c08b438f871e1d92208d24d24a21d9a207c6431076191a14dc29b1f010fbe8ab861722a5099e1338f96849f093c88d43dd9df6185c77b43d1a30a185c8c643bf8c2e41da0fdc6f7249a49440fd92e6877745b430b9168870b451430b913c86b7185c7cd434184f21a9219fd12b0c2e449a19dd05d0647185c82c425584aa3e720c8cf510c2e3d320abc19102ad075e2fa849d03ad0c4632a856e861711f452383f485f71cc438084dd0fee0bd6350865685970cfc3f142b59dfe39a414f905285430e8c7bb429f800e034214dc6171f090a062888cbc84eb080c50942678c2e3e7a12ac6171f49093e30b911e82af01a42bf835b02ad090e137829a848309141ad80408443001c053420f8c2e459a0fdcbef180d03060e081bf045e030203cc65300f100b6310802c8113183c04441ed84a2264a0efc2f1062102c6058833a80e7180c03941db8cd628e2076c0ed257106d613a8254831f015c34e412b91161e9a082c6b512b10406009824281e3026485940ad803a424204ec4ff0dd1022e0d580f0803b007401040878d6a06d2029c64d247100e601c80531eb60dc4045405380a600e400b8f5f0c9e04340454053804200e40298f5701323d547a9808701b2063c46140878072014c7ab8099011602740438f58813b00e404580531eae00e47b28f350aca3d740578e0b11722ebc99080a71146144474f931302563d8a029c0530072022c00b8aed1ebd022e01c8a3880a700e47b283ed002e27cc01d8f588073014c0458039013a428485781d9009a0e3204ec08b00a600e4010909103da076485786290d763f14203809d1c8d014e01c802100a6005c84a908d0c5202b4203882a815b423400b909502d204148474053807207b402980ad0b4e076a056c1db015a42e40ed8101010e42b2080c101015e04ca080c6bb041e4272029c10100a6036400b81df217d014e08081ed007207ec35d8053002e06ec7e490bf0caa162c8158569044209044f142218caa162c81585b124ad014e00b822100a600642038341265e0c8a110c115037507ee08081ed03f6005c85f90a5002e1aec10780530b5e243a107c7c907b107ee0ef8101820201340f6410183da169c0b481ed011607ec862909f04ce083c0e589bb0f260d0c5ca8845102248b409f863702023f0a107c169213e099c0b486bb217a3f0c9778edb00b24ce404e8e4483f7022c0b481fb1376072c314820f080e110c110879324a2008c36c420f8f9a228c44883dc83f718a446681fb080e0ef20fdc407007642ac7738e5121aa099c21e41ed8072154c1c241eb89ee3f320efc49100a604120d0c363090d05ce5d788a30d1102be2b2877c8077159449291c08073) (ReplayFast.packedGroup 6 0x145a0d4c1fb0351084e0b4816b07a906a602181a9043d0636033821307d613ac3e1857f031a05420d4c043010a083c12a414f90fe019c029864d252a187c0d4819b02aa053c21d857f0316125c0ff829284ab010c03b825510fe3e4a12ac0430c2e21fc7c7420f890200346fe41ed85f63ec208bc569009d040616f8201037d0216014808502020cfa042c029008609d42a98101022e0214735914f1fd60024021817310c227a403b8f7c8203010c13a8117010a154c10740198032101c20d8d110c5225a428481010a8212bc20240e181c247040f68dc4841f11bc35c82b5041e458208bc0290086021408b41fb808609d208bc55307dd02160148117067e045c0fd80850e0a221c1d1845483f700a408b816380861a4208bc029022e02140fd831d00861c1413a8255001201dc0b142559cf6185c73c41fb852207ec3828254852307ec148870510250a4615a80af05210ad60048baf139222441f242918e0a121a08bc029010a010c08b83ba843f11ec804411783f6010c382831a810b00a4042833f008609d40218085022e1a4410f8fab1c3a1114068421f856a159410f8efb2276247c827421f82e61eda08bc085256e02141ee800d0f9a27a422e4107801a045a042c04304ea010c0838085009e0c8c1848291043e45cc26591808523185c8bb8e7905223fea191cf0d1e2a3c446fd8eb9052315a40b9408585220214191837701a20d3483c4377801a001c712434da0fa3ecc71c833d8aca05ca191c617043e03440539086810b145c17d84a123160214744429185220c8c30b8ed11d8201c470143239d9e37fc0388ebc820f27a4083832302c60cf430b8239043e198219ec92300ed0c8e083832303f60cf410f8f99014e3e9219ec1fb067a185c7ce433d83f6159423b861702e6384a191c04303f60c6a18ec4791ffd0c2673b916f01aa45a217dc3430ad6205492b900485233c6c30b8f1684bf07044d381be820f041c0fd86e2842718241c389ea83530b241a681c121fa06fa089c22f0d45041e1da8f0e812314243fc83ea80871b1c19e80430296041c048835f00ca12f4698897705660102083c6c706c646d42c3926714a6044a048c0430d8e0ab427f80910b0a019c300839d07ce041c22740918d8e0ab427e8029035221ac10482df0086052c19e8a5309fe084c6c48091138e108c1f384d10c9207fc0208977060e046a048c20905be1b1c15684fd09fe052c272851f022601141ab842301220102109c33d091906a61098043067a06a210fc00d000e38a20d4c6270d8e052c10482df0612010415684ff005207fc35781bd12320a1c97b89c703520bea0bfc4b1089d052e1718d9081231ac40ff86488087010c10482d70d8e0ab42788029067a0944048905d1fe60394784409180860944191804304a20cf410482d70d8e0ab4278802908de094407286171e09010e01480910a02010c048817f009e00a419e86c702963b4483c846109c605d483f417f8d8e05fc156414b8d8e087c0278175077e11f4271845708c20f9c7d9840d001a3daa048c0430d8e00a412f8373009e0244935843281230a44021884f04be0dcc021804f082e00c47a790770296006c04890808523477c12f40f7808203dc14880ce84bf010c014833d0d8e097c029831d209e3edc76883a520fd0c76021831d0a25097e0218029067a070c027825f06ee10ce82782cb20fd097e246820905be0b8c36382ad09fa00a430f825f10d6112c0de81ff008225dc18381830a3e1dbc3568872863b010c19e831d043e0efc42783a5801a24ea1bbc043067a013c10f83bf0596138c230904a863b010c10482df05c61b1c15684fd00520cf40e18053091a097c435844b037a07fc020831d109e010c02780290062064218ec6c700a6082417182ad074a0a4421a933484bf1b1c029814a843f185c76740438052010c2808043043e0cf401486c7055a13c410482d706e6129c935825f1fca0b2c80b425f867a0dcc24686c724d600a415684f104120b5c25380e504be02fc26e421f80860c74236833d0d8e0dcc10482d7055a13c410f861708bd087e19e831d0d8e49ac1bb848d08ea10cc165900f010b118411c821f087e0c8444887e501090dde1b98eb51d7e105c75c431d8d8e0ab4278820905ae039419e837324d6123422d831d1de6097c27d431d867a0dcc36384170156045e0048dfa80871b1c1568043022e05fe03486c3253a05fc4dc411784120b5c36382ad09e200a419e811706ee045c363802900860c747f2845900a6405a18ec1170d8e0ab4014804304120b5c278833d01ca3bec22c80531e51045e3638043067a045c2638fe91d8a405411c831d00a6406218ec20905c60cf43638ddf063a25aa263c6c7055a082416b84f101ca0cf477f86c700a63cb40558009091a381a08bc6c70c2e010c08b8fe108b2014c807445984120b8c19e86c70a7e20fc8d789cd234e0c760f082ef037a1f2c16a41178d8e0ab4278820905ae185c072833d1dee1b1c0298f21015600242468dfe8087082416b86c7055a13c4014833d0086045c1bb86c7055a13c425384c7063a05d480b431d855a13c407281751e51045e021820905ae1b1c15684f1067a0c7408b84591d8a405423084e302ea4062271c6d51bde103428583e70b220e7222cc6c7055a13c410482d708b10c7636382ad09e2))) (q (ReplayFast.packedGroup 6 0xfc0198cd10122040431086c501b600b44b48419061e059408985570ea61aa438e8153088a12642858e1d1aaa041a048cfdf001209f472f403f8052010c13a803f0066334402181010226155c02081ff031a06fc0de860f0c4608540a181130d8a024406080bb0f4a323c1628196818f188c8e08335031a36f201fc03f0c4200cc66886c5008604041878165142a044c2ab8337008207fc30a802d0d5206f43a98969045e1c7420682111d26142c41f8a0f092500fe0a8803319a203d408081d1061e059450a81130aae01040ff8a03037a08bc01f82bd042a12b4206833704222114408883f239e188401986c5008618540488753018e1c7428583f71d26046c0678179028238cc0038eca8237054c165848e81eb00cc362804301ea0b9c4df85a724ba04040e081e1045e046c10a835906d60bbc63b814f04d23a0a07ac1fb010b00cc2ab810119a2010c089804103fe06f410a808501e906360ff81bd057a00ba0bfc61f03fe246435785210c8905462e08032829f31dc0e682691b8105062b3814082871b1499483632582068208dc9a705a5044e1ac8307259503de325841e8033105400c40f58e420f42042c481041e388a019c0850066143417386bb141227141aa834b008223cc39a82a313b10286130861300b102160fd80a1010903a649589b7062e09140ca40d580b624ac125826114164d4c30980590b760afc020835513c20eac16a40c386be0f3c69883ac810b00cc02180850496016c1309353141624ac3098059016e1aa40ff85bb01ea0d5410589e0810b00cc0218091010a06f40e08a3b05c6030407081ff008203541d883ab12ce030a06ac355044e089430980031205031e13884a8810b00cc12282490202010402180e101220304042821907620eac06d80c2810b04040608033008603840488084818702ec08d4085848a0924020835502ca021418380bb119608b2060c551025d02ee5f2832907d10286019892b0386069c122810100820d545a6831704f2028416640b78c06108c4b440a185c60404122895100820d5418382d504b236f441d83e6810b184c122821d00820c1c16a403380660b9c35d8085016e00cc17386bb04be0b4a019c0850066017405d804319ce11ac5cb85090336152497981a913aa17f41ca80a1031e280425840a1808600cc042805d08d6339c5cb92f30bfa15244ea8705067100de01b88368067028401980c1014200cc2a9911e8183185c2a9911a8143010c06082750141030601992b68143028405d8033010a030427884f707d23bec8a0840d001a24cc43f8f788183021401980a101820b5c05d83dd01ca003406380431cca413c8a080c31ef220dc01b81c881830fb40df825f0ee2078416682ef01821aaa063c3dd0c2e398489c887f04863dda05dc085088e07ec05d40c18182262c24c87c88183302c77e40bb80664adc042816900664a54050821f0f9a093c42d83848143058c019c08501421aec1738033016f070415380bb24b90286042803300860bcc050840701d1028602e846b0086339c5cb819b03520e5497985fd0a12111c38284b0806700a40fd8085006601de0b4830080e71c8403b826680571934039808d0142034c2d680c7005500ce04280c1016e21fc06a8ec51c5a40647fb80331e89035606a872100ee3e8a06ac00d0012381a05bc085018202dc94a887f01aa38b480e8ff710c61ff206ac21f00ee3e1c3fe8fa6818b001c75b40c1818a021405b80d50ee203040df81e104be0b3417781cd10fe0a6c418842113160d6a06ac0c5037e07843b88085016e070c326860904be0b4c308887f029e0a7410f8190818b03dc05b815102fe095408980d5108e054c148885b04d2031419d4113810a02dc07b815102fe09540e1814305c61dfc021818d0a121e7414982e313d6044a149c84702a60a4442d82690f121da45cd4255816e021407b815102fe0b8c4f5821f00ee044c12a89d10f9a1c848e7829b11461d647d042559d3a1cec754417f82a203dc17180850086036c310802d035225a421181650f4218fc0de8257078e0d9c033818d0a12281c0bf415190fe0212061c06305c627ac16f818d0186066c50383e1169e229c30885cf008207fc4d481bc8187018c00282df05c6183c30981a90b9e054402080c303fe113c1ed8a0682270b7c17187cd0f92228c4228255066e0d5c108811300810a46208815283531104978818b879a0f9a07bc085252a0a440d482c90c22193416f82e3016e010c0e180f7052626d402081bd0316078414ec29d24da0d0c28e429d9e723d0c1db8f3281ab01dc06a40f785c627ac16f814f01ed035674d8f3d1c120354799418b80ce062c4e742938d5e07fc12c4291810a02dc94a81a90c22087c17189eb0592193416f80430f9a228c12a80f703230c8440687cd114601dc0c8829b0ad20d0c1db868924623cba07bc64d011a028424f89a308ce125c2eb81ff01ed09560338155053a063210fc00d0012263a0d4c053010902ee31f8b96816f00a404281a9017602dc02180e980ba339c0b5840105e611ac5cb92f30fde1daa05dc1a9010a01740218ce7088e11ac5cb850925e610342fe92f10b6e0e5493a809f08e612c405d822f01d64cfc10f900d1d1203a48c8421f8086095410f8fec84ab010c10f8e6d22aa415c004873a843f0fd443b91cd1002) (q (ReplayFast.packedGroup 6 0x1ac0158e83011f079404740ab80d6028c05880ab26da032443080cf1fd6157c7d640cf80d600cc06781cb01ba157c8a840cf804e3c042af840881930324067800f0ffa40042af8fb8819f3ae476182811d5d0326035803300221f3442d80c9046a072c50f80d12305032678980d11da502ae0558033077a1d8c063c6190c36031c35d915c818f023c0f28e6e815700cc1de80b100d602ac4868235018e032430889e90332287c43284648193144401983bd13d201ac990808f017a274a063c3bd203a287c07a40ab816200cc1de806b0f9a228c05586110d76186c063823513d2066450f91811456468a063cf111e5e169479840ab80660ef405880010fc21f3447388a310fa01ac30c80ab018e08d41f9808f033a09940e281e513d20324288924309be4c8459b86ff096e165c27985bf017a1dca064ce991cfa25ec71e40c780660ef44f48f250a224c8479380bd8aca045a058c0b126da01ac05e900d1ff207b475d40bd806625c411a81cb040a49a2058c6cf0d76183403589e90162079430c808f1e2d02c66fe8e771c463a244bd8e3680e71c14019840b008e026c06786bb018e01cc05e936d24d600cc0e589bb01623b647e090ad217225cc1a1880f0fd222341f240b1806602c407740bd8d7601cc01986c90816169c01983bd002e028c05e90b71f8234ac69390ad1c8642e45d78565183e22442179321019213d4279850f0da502f601983bd01ee14442598b3711f24c842788473081a26ec4198987017903de01983bd1dca350c6a38fcd1c9e430c870843904421872039c03300e603d64f481ca819f00cc205809b019e0364508802b803600aa067c047013600cc07a936d039603e436280f7019d03e601981cb081601cc93580f78066072c4dd80f706de00cc058846503d610ba058c03301620a0451840f58066041436280f5020e00cc07c80f4820b00cc20580f5020a42d47e090ad1c8605cc2b28cd12171041607a8033081649ac01980f9877a00cc0da851100661f34990881f01da228c5fd8565218103d6019838c81df119406890c2819f00cc08940738066102c7e290bb1dba25ec93590ce808f1b0402380c70e0a284403982070066036436081d1061e059400d811b05ca28341b38903099e0e42039ca1100660ef436080ab252a160a023c0f500e61c1403581050d82081c01981d1061e059400d811b05ca0cdc50683671152240c1d384cf030604bc285852b008e033c239827106f6093420683eb08ae03bc2628619255e452a077c03302461efc058404781de011c0c3408f81f2305498640738066102c04781d1061e0594172807302374db417e4113a19e42ec17d8edc820f42d47e090ad21720cf472140f5840e00cc07a810700d607440b2837d0789041e36082070066102c31381d1061e05941be82ed0f2a256a07ac03303a2059400d818906fa2302062c32d0c91026e1b8809b0d8e031c01980d91422081c36380c514aa0bbc2648033077a2874178409b8d8e00cc4f4809b23c6041c01981cb0d8e081c52a82ef01ea1b1c089861b0c320ab4278901106424c348e681af0362200418f4113801e004422640f58066072c08980f501ef00cc07b41138066044c50d8fca822700cc30b85d91dbd026e01986c70136041e035926b0815026e01989e90d8e081c52a82ef01361c141de8a1d00660ef40e580f501ef3f2c86f90c112f63b8a07ac033103e185c01981cb0f8a203c0768edf12e642f2063c03300a6102a062c09d00c6161427684fd0a49026e01981de809301742358b970092026a060c2f3080e01742358ce7172e05ac28392e1049a1f3c1814091834e09240d2846908ce195403482e90a9e024205dc24d0711024e23384428123195430f8341093610f41c1408580f606f203cc2e9042a104c0e081ff05d501462d08203137e3654214925300a101ce396808880a31b943244043834e09240d2865503ae09043e18201169e1094324403f8b0a180427440158852080c2d08379002a024c0284037805a10644b440358b420de400a933c806700cc36280350ca200dc1b080690e4e02ec18b82b300860e3c03c803f169622ea021c36b24ba2d342b1403f8d8a194405d872706c202441c78079129e2d544e58802806f00cc01a8037007e0b9c32886c501e607040df825f0cbe0ae4118403f8066169c01bc033006a19443628985006a00cc0f18073010a030401f804304ea4adc10f824f10fe1ff46e68f7b2286399c01b8efc810b058c039c04304ea00d401987270c46030401f808500e600d401981e3018a1c840638ff0818b211c148885b018a1ae2039c0350066078c01f821f10fe01ca063c0c70c2e1ff48d040c78ffa4662060c03301be00d201fccd1006500d6019803f06c200d417389c4806b00cc362803f0ca602ec1b0838f006a024406087a51702219a060c033007e01e4392409181221c9201ac3af0069024632983610d8a02ec1c786950f22089c16f8245012102ee1718d8c812303dc020407980f21c3c01a403f805202ec0198cd1007e02440218101018e09d40608857067e034407a8e5b00123f6a07ac2f900124ada060c10119a21b140a581430226183c0c68040812302440198cd1007e010c0168969081a106406d86210d8a0c3c0b287530e3a142c47c824e817700fc0b1409180663344021827d0086) (ReplayFast.packedGroup 6 0x1c4879847d04460c3c0234071825a044472b8071207d047e04e8127222600fc0908147144643ca04ec03f00b721fc090403f801e43a401f90ff00b60274093405b84a243cc2428fd7090600240068e57006a3bb201fc0a3001e43a40d88e57007e1a6408f822f037a01240b1403f80123f5a007c00f207e15d4889805b21e6094487f803f01c300ec093405b801e40fc07081b30d8e0ff414a401993d20482007c00f003243ca007c0e1212e003c72b800b00b604fc87f401981c2425c0078e570016016c87f803f0766049a007c05b21fe003c77680e1212e00fc7eb8011027e0064879405b801e3bb402d803f024e038484b825110aa43cc88981b91cae478c090847f0ff600447eb41b9807e049c0078eed00b62154889825121e61b1c070909700160bdc0ba910c801f3f5c0709097001e00fc09383210fca479c883413f827e0ff409040e181aa00fc0dc80e121e506e67eb81b30d8e082415682d705c613c406a8eed0186039481f40c380ca0d7c25e82b3018506ce7eb90ff07fa048409f800d00123bb42a68e56827f00fc093847f0fe20ccc81f8575222500fe01f90ff020e425c0d98e57034a069c235816308ae09147768b150242023421b8043207e041c84b865504c23bb40a18fd6807f06940dc846b02c63f5c01f8eed027e40fa0d0c1a1220d06ce88381a10363136c13a413f8362155409f82aa8363495c19b89c2813f43a41b9809d813a444c88381b31dda0174235828f207e0d0c0d88e93045e08dc04f9097114a4c0a0d9d10722263f5c036800d047206cc81f80670b0a3a4c19b894c83673f5c0068a1e82c73bb4883822f02c608e484b81a721d106c67eb8009001a395c36b8eec8343186484b4127824e43dc01489968037006c0904127a1f2185c87b4037824e00da0cec72d0c421c641d7855a832f0264846418d8c4a06320c9c6030e6e1ed2090c19303423db430c8029007103be0b5816902b102c60cb80b101de13640d040ef816203bc0ce802081df03bc09041af808223cc08c40b1835e02c409041af8d8e008450283710c4a07d495d802f03521ed426a89130726098c0de82e303aa494a0d4cc3d12ba1cda0d0c1db00661c2c7b841219eda0dc40904197832e1c2c010419d940a0c342a2885f2669065e0c881971ee2169c7b782511ece140c4f3859d1ed1065e0c881938c2e3db20c8c03300d600e20b0c03902c2054a069c0d321c5063e02f818f05762eb20c7c29716da2eb202ac06902ce015414181e7045906268cd9079144a45720c1c81d202505b61cb87c306f1059e456802082c7441c11f8eec81b300cc06c4153802e42520a8c01d2115032620c80c90c32106406481530922054431182512316118c1a88d1c82a71064064803102ce106406481530c461864494917682b30cd44c886b307a61e1439b415180220542064c0330192129401c4153806603b20a8c06b0465053e30b903a8297224c0de86970381050e0d381a5045e04fa0a0c031226d034e019909d00d6448a066d16100d642c2046c289068a034c0348161093e023414484f900261d5435082c3019904fe22b9268825f15c426041298b96114a091ce550c2e395a090c6171ee1047e87c87ad2225046e316887b022f094410941138c36041e30c9106820b186487740f9903a444a075c0110e1902de0d5809b802223ba04bc09b012e00c494a869281374bec04b803101d6026c03580b723c6186488d82a1227d02de04d813100d600cc0e185370c3204a418a824d22361034278879902422f0204dc42d09b6026c1bc8d9508521fe42d9874b016e11c204dc033025601ac36080f903ca186488d913f1fc21594199806f1eee4c34285809a81f339a473080a71bf103ae0188097019f14dc30c8638812f189c3608031006600e404b84db01d6033c1e4864f08560a24030834506fe4a3419b80f908920d5402082ff0e621c6438a850b0f0e034c26d90c513762cc207cc4db006600e431380f9093e3b6c0e589bb24ae3f0a075c097006203ac0198705007103ae360817501d503e612d869e81d700cc76b926b215602bc72082212145025e0188096819f014c84f40978d8200cc04b86c10066477c0ba90a309b205c204bc1752141015e07580570ad60d0c04b40318aa600c204dc2ef0135032601981ba808f142c04d4031806200cc0238039019e032207bc00f00223af2064c0330072186406480f7006600e44fb8f9681ef00cc01c88810dae22e2064c0330072014c35d866a8063011c01880c901ee00cc01c83a1006600e4008875681ef3df47bf8f39006600e40358f87056a02bc70740c9806600e406486c707b206cc3e440ef8066186c01c40c9806618cc01c4031808e00c401980390192033c019803900d6037630c8f9c819300cc01c80c9019f06cc3ab40c9806600e448280330072004430c8f8f0f9a22447c583e5139100c60198039016200c4063c3710c8102c601982af0071025e04b8159027e0f5c407822f111a05b204dc01b12de0b5408f8b8903260d9a047c033039501ce01981a2808f026c02380730e0a023a055c0110ff9023e05580b1011e1d8c0198a11077a031a047c0c9142200cc1de806b13ee186401585831d161aec04740c9942200cc1de80630f9a27dc30c8f211e4a19344a040b1942225c405886bb0d9d02c601983bd0be2)))) (q (q (ReplayFast.packedGroup 6 0x1540fd408d88fa306c16e8b3680ab094406f86c700a9019e10986f680ab185c15684f101aa082416b82e302c6030c02a80e52075015606a8eea8087010c02a86c30aee05b202ac06700aa2a5c32a826100360582033c043152e19540338eeb011a23b481d408d952e010c7ea83710286003c30d909280cf2a5c0d0804280b301a42f18655078203ea021c055152e010c774805188d60692021c055152e3f4c02a8a9700d2195402c80ad011a019c04890390336069c0be822f2536010c0908b151ca6014413a409180aa01640a180ac811b015402c80ad00aa2a5c87d86170122003a02cc055152e26aa02ac05500b101fe0f886250221015626d8055003901de0b4831880b301dc02c861b001e186426d80690caa178c35d8929078200142f5861f066e03ec81d8eeb220a3f543fb85690702442203bc029034e0914124865504c201a40cd84db04ea04040748041029609e45a685eb25360b344a8825880cf115c0d2405989b600e404681528037186c30c800f06e243ea002c125000300042a990f4800318d484d8001024e046c881809302421c144f4884d01a2410a000cfd901f23bbc02c84572216019c72c8001213608fc3469269024227a4821400180ce396400080592216115c07c8eef000a01dc58a801a80ef03e4777822f0472069c87540678002498a02cd10b00b20684881405980b2442c000926300ce445403b855501f23bbc7ec800d047228dc00788a1221e21fc0f940779cb203e477782ab21d610fc19b816480cf01dc07c8eef1fb20034288931f06b900068858fd900ce410c03490eb00c6048407c8eef03a2003400087e102b608e403f80d706f239620e8c0f903a1016602c90ea81f318d484d846b034a43ac1f3840d088e443c885870501f201de03b90f481f3048407c85fb0cba20fc4638a5a83e71a64090419d832203220bfc3d302fd04ce145813282d71ad40ce407d80be01f20afc371069d055e01981268253028c01c40b98d6a02e208dc11b092243d208dc0930242478c154848c81271c3409291031fb200340048eef1cb21f0404940f9824209ac2fd869b045e3bbc02481bc80b30164092910280b31954034805909b603ec07c90f50c4605ac0b4811b23e6056207dcce708d6148c09440f981f6195442687fd01f2445207dc0fb097e049a07dc2a90242124487a837908ae03ec4488fd90f9a00340088eef006a426a049c55f2085016603281252206024c093855321ea055c88a805923c20de4090845702bd0166092910302ae445402c855321ea21343fe415780b2024c093855321ea03e4327910f22163bbc0f98891073621343e640f9842203e2049d10b0c32185c84d800f034a069c1748093048a09240ab8040824b0dc40924059a216068410f824b00b2069c093421fa216186484d40598f5e01641259103208603442d08e5900123f6210cc01d2119085630b9108842704b43e642118c2e442a04fc371257e027a107c6171dd50836857803321d908160768cad233d060e30c818303ad080e01c840b011a42720f6c03303d90806019806b013107ee1b8800e83db186404c41eb8e82072a0f0c619059d077e00b902a83af0f7c40f41d58066075430d881e83ab00cc1588fca83a3115c88592ad1ddd07164d580ac83771a1c898405583de01a432a8055086e23dc31281f50c86079c5b4820c83730dc408941b3801e185c877412d825a220a0d8c03305d906861b880ca825f0e5c35f87f70c420b8c156804109fe07fc0de82bd08a209141438045025e13042ea85790af609b417a416386e2003c09fc6171fa904b6004800d1bed047e30b910482232da432140a580220292083c1270062445a073c0110016386a070c61721f5037e30d81968197185c0074021927e0082038cc2d21dd011e0088fd4801f003c8749107008e40fc0388251013e43cc09380cb1cae037c77689e9073e048206fc071132a011c81f8397026201142bd851f0739032e0839097006a003c083848d212d01c6083909704ea395c06590f300e2444c00c910d0c3e43fc88380df1dda088400387750ffa49e488840df819643cc72b8071222643fc023903f0032443422381271b6a3f5c00483330035032e038911321fe0064886816901c101c600c8cd12219011e0839097003244340078071024e05a4223809f21e63bb40b190ff0196444c02382751cad032e00790e90ad20f5c0ad8fd680e3003c87491070032443403890ff0ace2fc442288ff19a2444c1a184d280e3441c0839097001e43a40389113102a3bb47eb80cb11221f3400480351cad032e00790e9220e01c488988151dda094487982a5013b1c1409040718032477c8864057860e1332023ceed000e0064886804723be43fa023c019221a0ee43fe9110807f032c90688008033068400790e9003243cc01f8127220e288c038403f807e006487980e701dd006600c8e57006a003c00c848d1cad006601f805721fe006481f8fd700121ff4198911101be049a00cc03f001e43a4023812703c63bb40b180070d320062038cbdb0241015e01f8373024e011e3348fd6807f003c889803f0242011c87f825121e6027c093847d00ae395c2618fd680af003c874809f024e0944879936d207e032c1a1856b111a203c7eb923100ae3bb2023cfd7001e02740939113007e048408f91110d82) (q (ReplayFast.packedGroup 6 0x14640d0403f841200fc36382ac807f0b5c38283710a3213c401f8eeb1faa03944f480b0807f146406540218d5a1a8200cc03f266a258400c862500410066036805b003201641008127007e4cd41ac86c712de015403884d7091a04b405f407180320164100809a80db006402c820100d901661b8803f12c2006402a805905be026405a8019007e258402c82df0226026202cc05900b600fc363896f12c200640558127001e185c0b191051caa0024046405980aa016c32b86c7007e25bc4b083710fee0de4214839700b20bb401ac035091901661e98dbd00b1016e1b8801900b600cc04c803100aa14da02dc05b00db0684882405b80da0dcc002803f266a1b1c0388019066e016c0a688070a160dc40408215001d01b602a809e807f006401f809900aa0dc403680b5806214da036c019007e02641b88519022500fe28c801900aa00cc363837102be0e5c156800f0202082427f82e3060e010409781ff035206f4117840f057a183c32482c708460f8400280450dda185c036812721ce441401f903a8033146400c4069914e0f9a010c9f500410066128801921e200cc03480f080330dc400c803304a201a4205401984a243bc30b80188117022c09040b180aa412c018903a81570dc40d840a186e214da04dc1b9013100be01788f680ff38fc30c8e5480f700247ea407794220052036c51f0af613ba02ac05507fa02c202ac05500da1b1c03d80770022042203dc06900ef000c0198251039e102a036c6c702ea01440638003006602d2034c25106e21c8a02cc2d110d60312028c0510caa000c06c803300ee01b4034807b00b20322034c003006601a401c407b8dea160a036c06d03bd01de0018033038601da036c6f50a5d016600180330caa014400b807b00da15a402c407b84a21bd4367406d8caa1bd403d405980a2007c0018033038601b492b83370fa20c5c2f58da50c221a3c1e1405180b2195400180d9003e00cc20587230c3221a402886bb0a760dc48ad916122be3c142f5905922a60cdc1fc40698caa000c01987770815016602c806900fd01ee30c80a080d3016403d801f000600cc04c806d00d21b3c36189c30aaa0cdc92b852e80d31954001803303860d7c188838b0785016603d800300660264034865501b2007c1b886bb0a7617ac30a833700b218648c2918b20da207460592572312233c2aa83ff08a6227c6ac8f8f08d212743d48733017501661b88059000600cc4b8809880ff000c019809900fe028203dc0030066026430c809b00f6000c01980990143186c0288f22813701ec00f807f0136000c019807503b5026e00180d900da00cc04c801107da070c05183c30622186c0768869031101fe0f6800280f7136c00180330132195435d853b00b217ac19b807b00fe18647908ecf103a15a444a8f2480ff000c019809901b2038a03dc655000600cc04c806901b201ec30c820507e2250203dc01f00061aec2f58337147a195429d80330132078400f8003006602ac04c401f800600cc13d806b00aa026c30c801f0caa01ec0eb8183202a14ec02c8fb301ee289203dc01f0caa000c019827b0c32075c37a8fee803f000c019827b0c32007c7fd40658c420bfc39887b0803f0154001803304f624c4001803304f601fc0328565085a186403d8147083a3fbc79e801f13d207aa03dc00300f600cc437827a80cb0194001407b80f601fe0018033021e09ea03dc07b00fe026c2b2847d014210341fa830b10f2115c914924081431594050888d2452308427040a188fa241c218409b80aa000c019893104f501fe001803304f618647f7800300660adc0eb407b800600cc13d806580d6051202ac37100870754001c04300ca028403f800303e206fc192836900a9000e03280a100fe092402181ef0136000c020827f00f50286032804303ce010c03281ef038228ec1be819480e305ec1d4878f09dd000e038800303f2010a04dc02900c901fe038800300ca010c0de81d3044901c6038806480f723dc04a8313005d01c6131804280cb059c021402f80aa07d4312802f1076064c929405580fe2da441d87b48087019401480a100c2478402180e71055010e021812701360014032802900aa072c35d807107da05d403d8619032d01ee17b910480ab028403091e100ca00a404d80050d7601540388043024e0d7c25c83c91a620b94105893d12a20fb40cb8619220a01ec0a3910881430484021812700aa026c00283a300e1026e032805500e20fb402181270b4e19d43c8852d0aea048417381cb0dc2026c0cb405580aa0714014806580aa0194048c0e1001d0196048800f00ca053c0388043024e14d408f409180ca044c00780a10072407c1a2842b066e010c09385670c2e024476a92571f790286032800f00e2010c09380a10186001c068903b0ffa029c82083b90009030e38b820e8143019402a8043024e028406882751c61028602a82750e2e04b2032c00f027e02840368113001e003403884f707da01940cb803908564db4144818e80cb01940218127085e15542b28005042e0d9412480c28143003c107800f01aa13dc089807107da010c09380a1032e00e484983450b560cdc2f4800481ab044c06a80a11f790356107800e80e3154c03840c393d60552049c029036501c60d9802900e10156363817500a90246125909280ab) (ReplayFast.packedGroup 6 0x1c01e803f0082012a01fc0470042000c019809903ca002c01f807500c2015402982770452091c02d81ca80a704f408c4041807a011c00180330d7605d404c81e5001600fc03a801f000e010402f81fd0696014a02fc2470269014e00186bb007a011c02a81c7035d011e0308355050901060018075009e0184115822906aa097413b821b14420464424832b1062061491684f10c6e011a01ec00300661aec0ba809903ca002c01f8075003e001c03080550c1e0664029896f185e0b541708355043a010401e813500b700cc04c800b00b60bdc0ae405b81c60262029c0030d7605d4019809903ca002c09e404780321c14786403f8d76014c0014007800600cc35d81750132079403080a300aa001c01f860f008e0664029c35f09720f3c69882d705ca0bbc10581cd127a20a41178825036d011e35d8c0b1242056c986882711fe1ffc30c82ef185e0b5416b8337036e040c92b813b047608f42e1819f0f56376a01fc00300661aec0ba8099000e000c0f28c0b261a0fec41382ef04ba30bc1ba8228805f00bc1548016805f00bc00b80750026008401f80190006015401992fb013218647408e9103ba3a2a01fc06f000500be00b800305521c1401983bc804b000c37e80828037000c01990bc802f006400d8017214200cc01290e4802f007401f802f0036005a01fc019003600bc0a88039214a1dec7df8021012e42a401f8009008e427c07f89e92041011e00d864d021a0a62017c0330052003c01992be803b0064385801c804b006400e81f5122a06f450281f7005200940c682568037033c017801b0a6d00be00c81ab003a0014035802f012e068a017c019019e00840d5801d000a011c038802e808f006430c81ab003a001403585371fc244fc008804700421c1400c813122623ddc199912719ce2e5c235850500ba1b5c22384f10a0e09342068303227224d43e7826f090a44f40c08086808f06ac29b91ef056e006430c9131003206ac00e80050c3201ac0238021018244fc01d9126808f18647f08011005f1ff4193401b89161a4c00c81ab003a001424883cb00d6045406440058aa6008400d86190ae60044017861b001e1aec3fb872d000a0594187896f0111001600d8047024e154c01085c1000a0e8c05782fd0115011e2a980210c32011c0298b97088e103488289330139014e023861903563bac30d800f0d76016c0298619220a001435d800321ce006c2a9802103561f2403681a32211011e30c804680b7006406c801d0b4e19444c681971356006406c801d01e6169c328898d032e02dc35b87f700421ff4436402f8ffa4422010c05b0032008402f801d0209008601080330125008601481f700fe00840fa802f11ee24540bf825680ff00cc012809280e700a4065402583ea24540148a0503ee00bc012841280bf006410c405b8062008401981e88043006402f80030066081c02a8021007204a46938d2b040642b485c840b002e3f0403083450aca47841af8133039612ec2ff93210fe2167c25a84f30b8a1222010c021003e193c30f91f30fe50086001805f0066004430c80730e46016c8af86bb00c605d48a5915b0aca10747c080210e0a27a40f28f0503964c3460a838080e74bec034c00300aa01ca031c0510c3e24a202fc0190006070c24a820c80b700cc066401380b6004c8f1802100061232009c01900b6018c010801d024e004c9b685f880b7008402d8019003a01fa02dc0210db6016a009c0190042018c0098e530db60072009d1e30006123400c805f0026000c00e9101024e1d44872405fa6da478c001848d0032000c00e80ad0396049c8728ee9000a09cc7e940218032018c0198031007e017c72f90a1224a478c03581411dea4db401081cb0ad606ea02fc03f00c6006402f805500660aa472380691d06187c327861b23e63a12034c0190066391c09c8e891cda0bdc07a405f803201848f08e76807f018c02f803f00d201848f0806f806615f4722406980c6017c01f808100d20a04047406980aa1444030803306be0d1404c808d0aca01bc034408da3c2212a040c06300be00fc03091e1006604dc721406986be0d1400f403f806200cc01f91e3010100fe0188033038601c401f873900d6034c720909f26da03fc047403f806200cc01f8e5b1c8239a472e85110aca01bc70e403f806201c401981c3007e041c897936d144a072a01fc03100e2070c01f80af01a500fe01881c301fe4db401f405f806200cc031806923c64784030805f225a072c03880d0810701548c14069806614a4727406380c601a4019803123c201d4040c75b1c8101a6508806880db21144728bb1182a020a034cbbb00fe2eec02dc0290245016620c872d00d1015e0578126804b0c1400c801d012a0a3401240558cea0642022ccd10001008600c8021003a0b0495b403f811e40ca010cfd1006627c47df40198032186401f837100420154018913a807f186c00c40218a3206e400cc03f00721b1c15684fd09fe082416f82e306e2006402a801519a2362402b859502fe01044818307266a174c2558a0d0a3e0114138802080af00fc01c820905be0b8c1b886c7007e00642ca817f00ae010201fc05b00b200fc019806d00aa0dc40b84071806604aa036c03f0066015402d80312145016e02a80a100b300c401fc519007e01640dc909280b3))) (q (q (ReplayFast.packedGroup 5 0x72c00d8149009a002a00dc01900360f3c177832f000600cc0ec840700aa009420c82b70c3246147409189133607940e6882f11c61bec38f88a72381009600c80330d9e076200dc019000600cc0ec832f080e015430986c10d760d2412e861b232a3a148c6919314421e2441683351192260a004c017000e002402680170006001c0a48033001700e400c86ce801300640018033003e0764008800b0d76052400c803303b2067430d81db00124632005c00300aa002c00d84190c4603f4213815911560194384896f0362285a00dc00b0006015400c80030066076400f84190c46032450c8427094609341f1845710ea006401980a503b1002e00c80030066076400f8011001606741cc8f888017006401981d9014606743e6889100120db48b5400980321f344488527138206b2003c017000601540198021000e00e400486c90d76018c0ba801f0022002c00d81cb05b22244468802500323e247c882f71f29009600c87c910620c8494c87bd004a121413792210da20724059867f05de183c28581790a4e1be45e38346804b006416d401b8032000c01980390d7605d403180550036047400c86bb079e0bbc0018619230a23ac13780b916b2462200dc019000600cc27380388017000c01980390016162400180330072002c00f80110042015400d833101fe068c7d0401b800600cc01c801b039618647cb81470dfa3e6a00dc003006600e402a80dc8017000c00f801100420154019800b0dc20ccc5f381cb0a22186437e919e8017000c01080550016013c1e782ef003645f412980248037000c30c917111d609bc5ac86fd22e9002e001801f002200843e688a300161fd442e84f100d245ec2938d951cf9002e010801f00221f3443e800300aa00cc8be85ed0346020a004c017000e00840058003006600e402186410022014494a80088017005c0038021000600cc0ed803901d6010a004c019000600cc36787fd0369001e0108017000600cc0178075000e002432780990c82006400180330012193c04c800b0c1e01d400d81990b060cc4367401b80060024309835f097234c40d8838700f90026001803300120d7c1a4834504ba0fec04c4009800601d40198009007a430430b801a807b01d43208009800601d401e8033007e010c0e58003001601842b582f707f6097411683370012160a01fc019000601d401e8055006602644dd834505120cdc40f80098c3e00245d78c1b120211cc428403d8032000c02a8033039600f401f90df1f9e26ec0b990ce807f0064005800300aa186c8ca80db01fe468a01ec003006605bc8624007800601d4010805500661aec0ba8099003e) (ReplayFast.packedGroup 4 0x5e00c800d10fe002402e81e308d6339c223873d03161ca4042801d12a20122008c00d00660074039400d80721c1400c8039003a000c0a980ad00120ee484d8ed5002200340158126801b006400e800302a602b47de80090772426c00680a72125004600e8a1100ad000e0188002801300240108011144600e2008c0090042004401480ee802300a40048021238200cc00e800f0012008430b80190066007419a84d100220004668815880230064019801d02ae00ec87d40098022002400380348027478c246401187da00e4004802700250026001801d00620024415800300620074014800f0c2e000c018801d00f63952004c003006200740048029001e00443fe82148023006400e80e0801700a4048400980060064018801d013202b484c85110012049c9908565008900260018031013200743269093021a032a003c2070007001c00b80090016008c311871b09e21244001803302620ef43dc8d648017005c00380090016052405484190006067400f8033007200440858025005e12bc29c85e107d20d4c00d402f8216100c1f4832f00350096001819d003e00cc01c8011030e042c2f985dd0ba20fa40bb801b89e202f4217400b802e001c004800300aa032400180330216052401c804d00761902004c017000e000c08580330012)) (q (ReplayFast.packedGroup 3 0x1c1400380110016003400e801702ae00cc0048e55053e3baa004c01100020034019801d13d240ea003c0070002004c006400180020084005800d003a005c0ab80330012048400c80150c2e003c03c816b0a16329200ac00d003a005401981210002008400b8157003e1bda00cc00d0066007409080010042005c0ab801500cd000600c80090016003400e801702ae00cc01d80010d7a49ac01b400b8032003400e80330015005e00b8169001218b402c8116802f003403b8009252a006400680090066005c00e812d0036003c43f8121004200b44b48617081a24cc882401f801a00cc00e8e55175e3f5200dc0290019) (ReplayFast.packedGroup 0 0xc00e80050002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42863 : (runProg 6 (evenMask 217) (s42863,get4 s42863 0) p42863).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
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
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [63] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 58] [63] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 60] [63] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6687 := (m.poolC false [53, 60] [63] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h66 h74 h75 h89 h98 h116 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u89 (R u75 (R u65 Z446 65) 75) 89)
  have u11 := (R u75 Z512 75)
  have u25 := (R u89 Z1254 89)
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
  have u52 := (R u116 Z2628 116)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s42863 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z3433,(R Z7270 u74 74),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R u116 Z1030 116),Z5001,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1800,Z5824,Z1800,Z1800⟩,⟨(R u112 Z2480 112),Z6727,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨(R Z269 u5 5),Z3654,Z7484,(R Z269 u5 5)⟩,⟨Z1186,Z5171,Z1186,Z1186⟩,⟨Z1993,Z6054,Z1993,Z1993⟩,⟨Z2815,(R Z6864 u118 118),Z2815,Z2815⟩⟩,⟨⟨Z477,Z3872,Z7616,Z477⟩,⟨(R u75 Z1394 75),Z5309,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨Z2168,Z6316,Z2168,Z2168⟩,⟨Z3028,Z7001,Z3028,Z3028⟩⟩,⟨⟨(R Z746 u11 11),Z4808,Z7816,(R Z746 u11 11)⟩,⟨(R u96 Z1548 96),Z5573,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2337,(R Z6474 u118 118),Z2337,Z2337⟩,⟨Z3207,(R Z7140 u118 118),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3464,Z7399,(R u75 (R u65 Z128 65) 75)⟩,⟨Z1083,Z5065,Z1083,Z1083⟩,⟨(R u116 Z1854 116),Z5856,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 (R u113 Z2603 113) 116),(R Z6756 u74 74),(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩⟩,⟨⟨(R Z299 u66 66),Z3704,Z7505,(R Z299 u66 66)⟩,⟨(R u32 Z1209 32),Z5218,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2020,(R Z6104 u74 74),Z2020,Z2020⟩,⟨Z2837,Z6889,Z2837,Z2837⟩⟩,⟨⟨Z565,Z4736,Z7658,Z565⟩,⟨(R u32 Z1431 32),Z5426,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2229,Z6352,Z2229,Z2229⟩,⟨Z3055,(R Z7027 u118 118),Z3055,Z3055⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4846,Z7849,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1582 32),Z5624,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2360 48),Z6588,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3260,Z7168,Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z174,Z3521,Z7421,Z174⟩,⟨Z1115,Z5100,Z1115,Z1115⟩,⟨Z1905,Z5954,Z1905,Z1905⟩,⟨(R u116 (R Z2675 u114 114) 116),Z6794,(R u116 (R Z2675 u114 114) 116),(R u116 (R Z2675 u114 114) 116)⟩⟩,⟨⟨Z342,Z3813,Z7543,Z342⟩,⟨(R u96 Z1245 96),Z5243,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2047 48),(R Z6152 u118 118),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 (R u89 Z2934 89) 113),(R Z6914 u74 74),(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4762,Z7682,(R (R Z644 u5 5) u9 9)⟩,⟨Z1482,Z5483,Z1482,Z1482⟩,⟨(R u112 Z2269 112),Z6392,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3121,(R Z7050 u74 74),Z3121,Z3121⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z4877,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u32 Z1642 32),Z5706,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2404 48),Z6638,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3321,(R Z7206 u74 74),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3596,Z7460,(R u65 Z232 65)⟩,⟨Z1151,Z5140,Z1151,Z1151⟩,⟨Z1934,(R Z6012 u118 118),Z1934,Z1934⟩,⟨Z2749,(R Z6824 u118 118),Z2749,Z2749⟩⟩,⟨⟨Z374,Z3854,Z7566,Z374⟩,⟨(R u89 Z1337 89),Z5277,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6200 u74 74),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2984,Z6955,Z2984,Z2984⟩⟩,⟨⟨Z679,Z4782,(R Z7790 u118 118),Z679⟩,⟨(R u89 Z1510 89),Z5534,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨Z2310,Z6424,Z2310,Z2310⟩,⟨Z3155,Z7092,Z3155,Z3155⟩⟩,⟨⟨Z989,Z4912,Z989,Z989⟩,⟨(R u98 Z1749 98),Z5744,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u112 Z2436 112),Z6692,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3372,(R (R Z7233 u74 74) u118 118),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3439,(R Z7275 u74 74),(R u1 Z37 1)⟩,⟨Z1044,Z5027,Z1044,Z1044⟩,⟨(R Z1815 u97 97),Z5828,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u112 Z2484 112),(R Z6731 u74 74),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z277,Z3663,Z7488,Z277⟩,⟨Z1190,Z5184,Z1190,Z1190⟩,⟨Z2002,Z6070,Z2002,Z2002⟩,⟨Z2822,Z6868,Z2822,Z2822⟩⟩,⟨⟨(R u75 Z544 75),Z3877,(R Z7625 u118 118),(R u75 Z544 75)⟩,⟨(R u89 Z1399 89),Z5336,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R Z2185 u74 74),Z6324,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3035,Z7006,Z3035,Z3035⟩⟩,⟨⟨(R u75 Z761 75),Z4815,(R Z7825 u118 118),(R u75 Z761 75)⟩,⟨(R u96 Z1558 96),Z5577,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2341,Z6484,Z2341,Z2341⟩,⟨Z3222,Z7145,Z3222,Z3222⟩⟩⟩,⟨⟨⟨Z152,Z3498,(R Z7406 u118 118),Z152⟩,⟨(R Z1091 u81 81),Z5069,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u116 (R u98 Z1860 98) 116),Z5868,(R u116 (R u98 Z1860 98) 116),(R u116 (R u98 Z1860 98) 116)⟩,⟨(R u113 Z2613 113),(R Z6761 u74 74),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z310,Z3735,Z7510,Z310⟩,⟨(R u32 Z1216 32),Z5224,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2024,Z6116,Z2024,Z2024⟩,⟨(R Z2865 u52 52),Z6897,(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨(R Z590 u11 11),Z4746,Z7663,(R Z590 u11 11)⟩,⟨(R u96 Z1445 96),Z5453,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u75 Z2233 75),Z6366,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨(R Z3077 u52 52),Z7031,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4852,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1602 96),Z5658,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2364 48),Z6600,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7188 u74 74),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z186,Z3527,Z7427,Z186⟩,⟨Z1126,Z5106,Z1126,Z1126⟩,⟨Z1913,(R Z5962 u74 74),Z1913,Z1913⟩,⟨(R u116 (R Z2680 u114 114) 116),(R Z6801 u118 118),(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩⟩,⟨⟨Z347,Z3821,Z7548,Z347⟩,⟨(R u89 Z1287 89),Z5257,(R u89 Z1287 89),(R u89 Z1287 89)⟩,⟨(R u112 Z2061 112),Z6160,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2946,Z6934,Z2946,Z2946⟩⟩,⟨⟨Z659,Z4768,Z7769,Z659⟩,⟨Z1490,Z5499,Z1490,Z1490⟩,⟨(R u112 Z2279 112),Z6396,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R (R Z3131 u53 53) u57 57),Z7069,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4881,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u96 Z1646 96),Z5721,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2408 48),Z6646,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3325,(R Z7211 u74 74),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3616,Z7465,(R u65 Z239 65)⟩,⟨Z1161,Z5144,Z1161,Z1161⟩,⟨(R u98 Z1955 98),Z6022,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨Z2754,Z6828,Z2754,Z2754⟩⟩,⟨⟨Z379,Z3858,Z7575,Z379⟩,⟨Z1348,Z5287,Z1348,Z1348⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z6218 u74 74),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R Z2993 u114 114),Z6964,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z695,Z4786,(R Z7798 u118 118),Z695⟩,⟨(R u32 Z1520 32),Z5540,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2314,Z6436,Z2314,Z2314⟩,⟨Z3163,Z7099,Z3163,Z3163⟩⟩,⟨⟨Z997,Z4923,Z997,Z997⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z5749,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R u48 Z2458 48),Z6704,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3380,(R Z7237 u74 74),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3447,(R (R Z7284 u74 74) u118 118),(R u1 Z43 1)⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5057,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1827,Z5832,Z1827,Z1827⟩,⟨(R u113 Z2512 113),Z6741,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z287,Z3670,Z7494,Z287⟩,⟨Z1194,Z5192,Z1194,Z1194⟩,⟨Z2009,(R Z6084 u118 118),Z2009,Z2009⟩,⟨Z2829,(R Z6877 u118 118),Z2829,Z2829⟩⟩,⟨⟨(R u75 Z555 75),Z3881,Z7630,(R u75 Z555 75)⟩,⟨(R u75 Z1403 75),Z5389,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨Z2203,Z6336,Z2203,Z2203⟩,⟨Z3044,Z7013,Z3044,Z3044⟩⟩,⟨⟨Z766,Z4819,Z7829,Z766⟩,⟨(R u32 Z1574 32),Z5581,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2345,Z6492,Z2345,Z2345⟩,⟨Z3234,Z7154,Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z159,Z3505,Z7410,Z159⟩,⟨Z1096,Z5077,Z1096,Z1096⟩,⟨(R (R Z1892 u33 33) u53 53),Z5883,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u113 Z2617 113),Z6780,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3759,(R Z7534 u118 118),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1229 96),Z5230,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2028,Z6124,Z2028,Z2028⟩,⟨(R u116 Z2885 116),(R Z6903 u74 74),(R u116 Z2885 116),(R u116 Z2885 116)⟩⟩,⟨⟨Z618,Z4752,(R Z7668 u118 118),Z618⟩,⟨(R u96 Z1452 96),Z5462,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2248 48),Z6372,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u116 Z3087 116),Z7035,(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨(R u50 Z898 50),Z4858,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R u96 Z1606 96),Z5681,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2378 112),Z6614,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7195 u74 74),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3543,Z7432,(R Z190 u66 66)⟩,⟨Z1142,Z5111,Z1142,Z1142⟩,⟨(R Z1920 u97 97),Z5978,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R u113 Z2724 113),Z6805,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z351,Z3825,(R Z7557 u118 118),Z351⟩,⟨(R u89 (R (R Z1304 u73 73) u81 81) 89),Z5261,(R u89 (R (R Z1304 u73 73) u81 81) 89),(R u89 (R (R Z1304 u73 73) u81 81) 89)⟩,⟨(R u112 Z2070 112),Z6168,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u50 Z2960 50),Z6943,(R u50 Z2960 50),(R u50 Z2960 50)⟩⟩,⟨⟨(R Z666 u73 73),Z4772,Z7775,(R Z666 u73 73)⟩,⟨Z1500,Z5508,Z1500,Z1500⟩,⟨(R u112 Z2286 112),Z6400,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3139,Z7079,Z3139,Z3139⟩⟩,⟨⟨Z967,Z4894,Z967,Z967⟩,⟨(R u96 Z1651 96),Z5728,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2428 112),(R Z6678 u118 118),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3331,(R Z7215 u74 74),Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z259,Z3620,Z7471,Z259⟩,⟨Z1168,Z5148,Z1168,Z1168⟩,⟨(R Z1974 u118 118),(R Z6034 u74 74),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2796,Z6852,Z2796,Z2796⟩⟩,⟨⟨Z401,Z3862,Z7601,Z401⟩,⟨Z1369,Z5291,Z1369,Z1369⟩,⟨Z2136,(R Z6230 u74 74),Z2136,Z2136⟩,⟨Z2999,Z6973,Z2999,Z2999⟩⟩,⟨⟨(R Z719 u74 74),Z4796,(R Z7808 u118 118),(R Z719 u74 74)⟩,⟨(R u32 Z1530 32),Z5559,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2326,Z6446,Z2326,Z2326⟩,⟨Z3175,Z7104,Z3175,Z3175⟩⟩,⟨⟨Z1017,Z4933,Z1017,Z1017⟩,⟨(R (R Z1786 u33 33) u51 51),Z5792,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2471 48),Z6713,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3392,(R Z7261 u74 74),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3455,(R Z7289 u74 74),(R u65 Z118 65)⟩,⟨Z1072,Z5061,Z1072,Z1072⟩,⟨(R u116 (R u98 Z1847 98) 116),Z5837,(R u116 (R u98 Z1847 98) 116),(R u116 (R u98 Z1847 98) 116)⟩,⟨(R u50 (R u49 Z2529 49) 50),(R Z6750 u74 74),(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩⟩,⟨⟨(R Z295 u66 66),Z3684,Z7499,(R Z295 u66 66)⟩,⟨Z1198,Z5208,Z1198,Z1198⟩,⟨Z2016,Z6094,Z2016,Z2016⟩,⟨Z2833,Z6883,Z2833,Z2833⟩⟩,⟨⟨(R u75 (R Z560 u73 73) 75),Z3886,Z7653,(R u75 (R Z560 u73 73) 75)⟩,⟨(R u32 Z1420 32),Z5420,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u75 Z2225 75),Z6344,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3049,Z7018,Z3049,Z3049⟩⟩,⟨⟨Z777,Z4823,(R Z7844 u118 118),Z777⟩,⟨(R u32 Z1578 32),Z5585,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2350 48),Z6576,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3254,(R Z7164 u118 118),Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3512,Z7416,(R Z163 u3 3)⟩,⟨Z1105,Z5091,Z1105,Z1105⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5907,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u116 Z2671 116),(R Z6788 u118 118),(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨Z332,Z3763,Z7538,Z332⟩,⟨(R u96 Z1238 96),Z5234,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2038 48),Z6140,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 Z2927 113),(R Z6909 u74 74),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z634,Z4757,(R Z7678 u118 118),Z634⟩,⟨Z1475,Z5476,Z1475,Z1475⟩,⟨(R u48 Z2255 48),Z6385,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3105,(R Z7044 u74 74),Z3105,Z3105⟩⟩,⟨⟨Z920,Z4870,Z920,Z920⟩,⟨(R u32 Z1628 32),Z5692,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2388 112),Z6624,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3317,(R Z7200 u74 74),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3579,(R Z7456 u118 118),(R u65 Z225 65)⟩,⟨(R Z1146 u118 118),Z5127,(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨Z1927,Z5996,Z1927,Z1927⟩,⟨(R u50 Z2745 50),Z6817,(R u50 Z2745 50),(R u50 Z2745 50)⟩⟩,⟨⟨Z356,Z3830,Z7562,Z356⟩,⟨Z1327,Z5265,Z1327,Z1327⟩,⟨(R u112 Z2076 112),(R Z6184 u74 74),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2965,Z6950,Z2965,Z2965⟩⟩,⟨⟨Z671,Z4778,Z7781,Z671⟩,⟨(R u89 Z1505 89),Z5526,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2305,Z6416,Z2305,Z2305⟩,⟨Z3151,Z7087,Z3151,Z3151⟩⟩,⟨⟨(R Z984 u81 81),Z4903,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u96 Z1655 96),Z5738,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2432 112),(R Z6686 u118 118),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3339,(R Z7226 u74 74),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z263,Z3647,(R Z7480 u118 118),Z263⟩,⟨Z1178,Z5163,Z1178,Z1178⟩,⟨Z1984,Z6046,Z1984,Z1984⟩,⟨(R (R Z2809 u51 51) u53 53),(R Z6858 u118 118),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z470,Z3868,Z7609,Z470⟩,⟨(R Z1385 u11 11),Z5304,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨Z2159,Z6300,Z2159,Z2159⟩,⟨Z3018,Z6978,Z3018,Z3018⟩⟩,⟨⟨Z724,Z4803,Z7812,Z724⟩,⟨(R u32 Z1534 32),Z5563,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2333,Z6462,Z2333,Z2333⟩,⟨Z3184,Z7115,Z3184,Z3184⟩⟩,⟨⟨(R u116 Z1024 116),Z4957,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5813,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2475 112),Z6719,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3397,(R Z7265 u74 74),Z3397,Z3397⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3434,(R Z7271 u74 74),(R u65 Z24 65)⟩,⟨(R u116 Z1031 116),Z5003,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R Z1812 u97 97),Z5825,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u112 Z2481 112),Z6728,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R Z270 u5 5),Z3656,Z7485,(R Z270 u5 5)⟩,⟨Z1187,Z5173,Z1187,Z1187⟩,⟨Z1994,Z6056,Z1994,Z1994⟩,⟨Z2817,Z6865,Z2817,Z2817⟩⟩,⟨⟨(R Z480 u9 9),Z3873,Z7617,(R Z480 u9 9)⟩,⟨Z1395,Z5310,Z1395,Z1395⟩,⟨(R u98 Z2170 98),Z6318,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z3030,Z7002,Z3030,Z3030⟩⟩,⟨⟨(R Z747 u11 11),Z4811,Z7817,(R Z747 u11 11)⟩,⟨(R u96 Z1549 96),Z5574,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2338,(R Z6476 u118 118),Z2338,Z2338⟩,⟨(R Z3208 u118 118),Z7141,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3465,Z7402,(R u75 (R u65 Z129 65) 75)⟩,⟨Z1088,Z5066,Z1088,Z1088⟩,⟨(R u116 (R u98 Z1856 98) 116),Z5859,(R u116 (R u98 Z1856 98) 116),(R u116 (R u98 Z1856 98) 116)⟩,⟨(R u116 (R u113 Z2604 113) 116),(R Z6757 u74 74),(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩⟩,⟨⟨Z300,Z3706,(R Z7507 u118 118),Z300⟩,⟨(R u32 Z1210 32),Z5220,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2021,Z6110,Z2021,Z2021⟩,⟨Z2838,Z6892,Z2838,Z2838⟩⟩,⟨⟨Z579,Z4737,Z7659,Z579⟩,⟨(R u32 Z1432 32),Z5427,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u75 Z2230 75),Z6354,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3056,(R Z7028 u118 118),Z3056,Z3056⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4848,Z7852,(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1599 96),Z5641,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2361 48),Z6592,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3261,Z7169,Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z177,Z3522,Z7422,Z177⟩,⟨Z1121,Z5101,Z1121,Z1121⟩,⟨Z1906,Z5956,Z1906,Z1906⟩,⟨(R u116 (R Z2676 u114 114) 116),Z6797,(R u116 (R Z2676 u114 114) 116),(R u116 (R Z2676 u114 114) 116)⟩⟩,⟨⟨Z344,Z3816,Z7544,Z344⟩,⟨(R u96 Z1247 96),Z5253,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2048 48),Z6154,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 Z2936 113),(R Z6915 u74 74),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z653,Z4763,Z7683,Z653⟩,⟨Z1486,Z5484,Z1486,Z1486⟩,⟨(R u112 Z2273 112),Z6393,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R (R Z3126 u53 53) u57 57),(R Z7051 u74 74),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z936,Z4878,Z936,Z936⟩,⟨(R u96 Z1643 96),Z5707,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2405 48),Z6640,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3322,(R Z7207 u74 74),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3613,Z7461,(R u65 Z233 65)⟩,⟨Z1154,Z5141,Z1154,Z1154⟩,⟨(R Z1946 u34 34),Z6014,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2750,Z6825,Z2750,Z2750⟩⟩,⟨⟨Z375,Z3855,Z7569,Z375⟩,⟨(R u89 Z1338 89),Z5281,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6202 u74 74),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2985,Z6956,Z2985,Z2985⟩⟩,⟨⟨Z688,Z4783,Z7791,Z688⟩,⟨(R u89 Z1511 89),Z5536,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨Z2311,(R Z6430 u118 118),Z2311,Z2311⟩,⟨Z3156,Z7093,Z3156,Z3156⟩⟩,⟨⟨Z991,Z4916,Z991,Z991⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z5745,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u112 Z2437 112),Z6694,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3373,(R Z7234 u74 74),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3441,(R Z7276 u74 74),(R u1 Z38 1)⟩,⟨(R (R Z1063 u5 5) u17 17),Z5028,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R Z1817 u97 97),Z5829,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u112 Z2485 112),Z6734,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z281,Z3665,Z7489,Z281⟩,⟨Z1191,Z5185,Z1191,Z1191⟩,⟨Z2004,Z6072,Z2004,Z2004⟩,⟨Z2823,(R Z6874 u118 118),Z2823,Z2823⟩⟩,⟨⟨(R u75 Z545 75),Z3878,(R Z7626 u118 118),(R u75 Z545 75)⟩,⟨(R u89 (R u75 Z1400 75) 89),Z5339,(R u89 (R u75 Z1400 75) 89),(R u89 (R u75 Z1400 75) 89)⟩,⟨Z2189,(R Z6330 u118 118),Z2189,Z2189⟩,⟨Z3037,Z7007,Z3037,Z3037⟩⟩,⟨⟨(R u75 Z762 75),Z4816,(R Z7826 u118 118),(R u75 Z762 75)⟩,⟨(R u96 Z1559 96),Z5578,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2342,Z6486,Z2342,Z2342⟩,⟨Z3224,(R Z7147 u118 118),Z3224,Z3224⟩⟩⟩,⟨⟨⟨Z154,Z3500,Z7407,Z154⟩,⟨(R Z1093 u81 81),Z5070,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨(R u116 Z1863 116),Z5870,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u113 Z2614 113),(R Z6762 u74 74),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z320,Z3741,Z7511,Z320⟩,⟨(R u32 Z1218 32),Z5225,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2025,Z6118,Z2025,Z2025⟩,⟨(R Z2866 u52 52),Z6898,(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z591,Z4749,Z7664,Z591⟩,⟨(R u96 Z1446 96),Z5455,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u75 Z2234 75),Z6367,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨(R Z3078 u52 52),Z7032,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z883,Z4853,Z883,Z883⟩,⟨(R u96 Z1603 96),Z5671,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2375 112),Z6602,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7190 u74 74),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z187,Z3528,(R Z7429 u118 118),Z187⟩,⟨Z1127,Z5107,Z1127,Z1127⟩,⟨Z1917,(R Z5964 u74 74),Z1917,Z1917⟩,⟨(R u113 Z2718 113),Z6802,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z348,Z3822,Z7549,Z348⟩,⟨(R u89 Z1293 89),Z5258,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨(R u112 Z2064 112),Z6162,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u50 Z2957 50),Z6937,(R u50 Z2957 50),(R u50 Z2957 50)⟩⟩,⟨⟨Z660,Z4769,(R Z7771 u118 118),Z660⟩,⟨(R u89 Z1497 89),Z5501,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u112 Z2280 112),Z6397,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3132,Z7073,Z3132,Z3132⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4882,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1647 96),Z5723,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2409 48),Z6648,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3326,(R Z7212 u74 74),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z244,Z3617,Z7466,Z244⟩,⟨Z1164,Z5145,Z1164,Z1164⟩,⟨(R u98 Z1957 98),Z6026,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R Z2758 u53 53),Z6848,(R Z2758 u53 53),(R Z2758 u53 53)⟩⟩,⟨⟨Z380,Z3859,Z7577,Z380⟩,⟨Z1351,Z5288,Z1351,Z1351⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z6220 u74 74),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨(R Z2994 u114 114),(R Z6966 u118 118),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z697,Z4788,Z7799,Z697⟩,⟨(R u32 Z1521 32),Z5541,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2315,Z6440,Z2315,Z2315⟩,⟨Z3164,Z7100,Z3164,Z3164⟩⟩,⟨⟨(R Z1014 u52 52),Z4926,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z5785,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R u48 Z2461 48),Z6708,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3384,(R Z7257 u74 74),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3451,(R (R Z7285 u74 74) u118 118),(R u65 Z115 65)⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5058,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R (R Z1844 u34 34) u52 52),Z5833,(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨(R u113 Z2515 113),(R Z6743 u118 118),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z289,Z3672,(R Z7496 u118 118),Z289⟩,⟨Z1195,Z5197,Z1195,Z1195⟩,⟨Z2010,Z6086,Z2010,Z2010⟩,⟨Z2830,Z6878,Z2830,Z2830⟩⟩,⟨⟨(R u75 Z557 75),Z3883,Z7631,(R u75 Z557 75)⟩,⟨Z1404,Z5396,Z1404,Z1404⟩,⟨Z2217,Z6338,Z2217,Z2217⟩,⟨Z3046,Z7014,Z3046,Z3046⟩⟩,⟨⟨(R u75 Z767 75),Z4820,Z7830,(R u75 Z767 75)⟩,⟨(R u32 Z1575 32),Z5582,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2346,Z6570,Z2346,Z2346⟩,⟨Z3235,Z7155,Z3235,Z3235⟩⟩⟩,⟨⟨⟨Z160,Z3506,Z7411,Z160⟩,⟨Z1100,Z5083,Z1100,Z1100⟩,⟨(R (R Z1893 u5 5) u33 33),(R Z5887 u74 74),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u116 Z2660 116),Z6784,(R u116 Z2660 116),(R u116 Z2660 116)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3760,Z7535,(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1232 96),Z5231,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2029,Z6134,Z2029,Z2029⟩,⟨(R Z2890 u118 118),(R Z6904 u74 74),(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨Z621,Z4753,Z7669,Z621⟩,⟨(R u96 Z1456 96),Z5463,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2249 48),Z6374,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u116 Z3092 116),(R Z7038 u74 74),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨(R u50 Z899 50),Z4859,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨(R u96 Z1607 96),Z5684,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2385 112),Z6616,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7197 u74 74) u118 118),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3564,Z7433,(R Z191 u66 66)⟩,⟨(R Z1143 u118 118),Z5114,(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨(R Z1922 u97 97),Z5980,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R u113 Z2725 113),Z6811,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z352,Z3827,(R Z7559 u118 118),Z352⟩,⟨(R u89 (R (R Z1305 u73 73) u81 81) 89),Z5262,(R u89 (R (R Z1305 u73 73) u81 81) 89),(R u89 (R (R Z1305 u73 73) u81 81) 89)⟩,⟨(R u112 Z2071 112),(R Z6174 u74 74),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u50 Z2961 50),Z6944,(R u50 Z2961 50),(R u50 Z2961 50)⟩⟩,⟨⟨(R Z667 u73 73),Z4773,(R Z7777 u118 118),(R Z667 u73 73)⟩,⟨Z1502,Z5513,Z1502,Z1502⟩,⟨(R u112 Z2287 112),Z6402,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3146,Z7082,Z3146,Z3146⟩⟩,⟨⟨Z968,Z4896,Z968,Z968⟩,⟨(R u96 Z1652 96),Z5730,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2429 112),(R Z6680 u118 118),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3333,(R Z7220 u74 74),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z260,Z3642,Z7472,Z260⟩,⟨Z1173,Z5152,Z1173,Z1173⟩,⟨Z1977,(R Z6036 u74 74),Z1977,Z1977⟩,⟨Z2797,Z6853,Z2797,Z2797⟩⟩,⟨⟨Z403,Z3863,Z7602,Z403⟩,⟨Z1378,Z5293,Z1378,Z1378⟩,⟨Z2140,Z6294,Z2140,Z2140⟩,⟨Z3005,Z6974,Z3005,Z3005⟩⟩,⟨⟨(R Z720 u74 74),Z4797,(R Z7809 u118 118),(R Z720 u74 74)⟩,⟨(R u32 Z1531 32),Z5560,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2327,Z6448,Z2327,Z2327⟩,⟨Z3176,Z7109,Z3176,Z3176⟩⟩,⟨⟨Z1018,Z4935,Z1018,Z1018⟩,⟨(R (R Z1787 u3 3) u33 33),Z5794,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2472 112),(R Z6714 u74 74),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3393,(R Z7262 u74 74),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3456,(R Z7291 u74 74),(R u75 (R u65 Z125 65) 75)⟩,⟨Z1076,Z5062,Z1076,Z1076⟩,⟨(R u98 Z1848 98),Z5849,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u50 (R u49 Z2531 49) 50),(R Z6751 u74 74),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩⟩,⟨⟨(R Z296 u66 66),Z3699,Z7500,(R Z296 u66 66)⟩,⟨Z1199,Z5211,Z1199,Z1199⟩,⟨Z2017,Z6098,Z2017,Z2017⟩,⟨Z2834,(R Z6884 u74 74),Z2834,Z2834⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z4733,(R Z7655 u118 118),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u32 Z1425 32),Z5422,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2226,Z6346,Z2226,Z2226⟩,⟨Z3050,Z7019,Z3050,Z3050⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4824,(R Z7846 u118 118),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1579 32),Z5586,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2351 48),(R Z6582 u118 118),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3257,(R Z7165 u118 118),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3514,(R Z7418 u118 118),(R Z164 u3 3)⟩,⟨Z1107,Z5092,Z1107,Z1107⟩,⟨Z1899,(R Z5934 u118 118),Z1899,Z1899⟩,⟨(R u116 Z2672 116),Z6790,(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨Z333,Z3764,Z7539,Z333⟩,⟨(R u96 Z1241 96),Z5236,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2039 48),Z6142,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 (R u89 Z2928 89) 113),(R Z6910 u74 74),(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4758,(R Z7679 u118 118),(R (R Z639 u5 5) u9 9)⟩,⟨Z1476,Z5477,Z1476,Z1476⟩,⟨(R u48 Z2259 48),Z6386,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3108,(R Z7045 u74 74),Z3108,Z3108⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z4871,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u32 Z1629 32),Z5697,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2389 112),Z6626,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3318,(R Z7201 u74 74),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3589,Z7457,(R u65 Z226 65)⟩,⟨(R Z1147 u118 118),Z5137,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1928,Z5998,Z1928,Z1928⟩,⟨(R u50 Z2746 50),Z6820,(R u50 Z2746 50),(R u50 Z2746 50)⟩⟩,⟨⟨Z359,Z3831,Z7563,Z359⟩,⟨(R Z1329 u25 25),Z5266,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2083,(R Z6186 u74 74),Z2083,Z2083⟩,⟨Z2976,Z6951,Z2976,Z2976⟩⟩,⟨⟨Z676,Z4779,(R Z7787 u118 118),Z676⟩,⟨Z1506,Z5529,Z1506,Z1506⟩,⟨Z2306,Z6418,Z2306,Z2306⟩,⟨Z3152,Z7088,Z3152,Z3152⟩⟩,⟨⟨(R Z985 u81 81),Z4904,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u96 Z1656 96),Z5741,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2433 112),(R Z6687 u118 118),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3341,(R Z7229 u74 74),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z265,Z3649,(R Z7481 u118 118),Z265⟩,⟨Z1180,Z5164,Z1180,Z1180⟩,⟨Z1988,Z6048,Z1988,Z1988⟩,⟨(R (R Z2810 u51 51) u53 53),Z6860,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z471,Z3869,(R Z7613 u118 118),Z471⟩,⟨(R u89 Z1388 89),Z5305,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R Z2162 u34 34),Z6302,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R (R Z3021 u51 51) u57 57),Z6979,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z738,Z4804,Z7813,Z738⟩,⟨(R u32 Z1535 32),Z5564,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2334,Z6464,Z2334,Z2334⟩,⟨Z3191,Z7116,Z3191,Z3191⟩⟩,⟨⟨(R u116 Z1025 116),Z4960,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1796,Z5815,Z1796,Z1796⟩,⟨(R u112 Z2476 112),Z6723,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3399,(R (R Z7267 u74 74) u118 118),Z3399,Z3399⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97),Z3436,(R (R Z7273 u74 74) u118 118),(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97)⟩,⟨Z1036,Z5007,Z1036,Z1036⟩,⟨(R Z1813 u97 97),Z5826,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u112 Z2482 112),Z6729,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R Z272 u5 5),Z3660,Z7486,(R Z272 u5 5)⟩,⟨Z1188,Z5178,Z1188,Z1188⟩,⟨Z1996,Z6066,Z1996,Z1996⟩,⟨Z2818,Z6866,Z2818,Z2818⟩⟩,⟨⟨(R Z481 u9 9),Z3874,(R Z7623 u118 118),(R Z481 u9 9)⟩,⟨(R u89 Z1397 89),Z5312,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u98 Z2176 98),Z6320,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z3031,(R Z7004 u118 118),Z3031,Z3031⟩⟩,⟨⟨Z748,Z4812,(R Z7823 u118 118),Z748⟩,⟨(R u96 Z1556 96),Z5575,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2339,Z6478,Z2339,Z2339⟩,⟨(R Z3210 u118 118),Z7142,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3488,Z7403,(R u65 Z130 65)⟩,⟨(R Z1089 u81 81),Z5067,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R u116 (R u98 Z1858 98) 116),Z5864,(R u116 (R u98 Z1858 98) 116),(R u116 (R u98 Z1858 98) 116)⟩,⟨(R u116 (R u113 Z2605 113) 116),(R (R Z6759 u74 74) u118 118),(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩⟩,⟨⟨Z308,Z3708,Z7508,Z308⟩,⟨(R u32 Z1212 32),Z5221,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2022,Z6112,Z2022,Z2022⟩,⟨Z2839,Z6894,Z2839,Z2839⟩⟩,⟨⟨Z580,Z4740,Z7660,Z580⟩,⟨(R u96 Z1440 96),Z5429,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u75 Z2231 75),Z6356,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨(R Z3074 u52 52),(R Z7029 u118 118),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4850,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1600 96),Z5649,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2362 48),Z6596,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3262,Z7171,Z3262,Z3262⟩⟩⟩,⟨⟨⟨Z184,Z3524,Z7425,Z184⟩,⟨Z1122,Z5103,Z1122,Z1122⟩,⟨Z1911,Z5958,Z1911,Z1911⟩,⟨(R u116 (R Z2677 u114 114) 116),Z6798,(R u116 (R Z2677 u114 114) 116),(R u116 (R Z2677 u114 114) 116)⟩⟩,⟨⟨Z345,Z3817,Z7545,Z345⟩,⟨(R u89 Z1281 89),Z5255,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u48 Z2050 48),Z6156,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 (R u89 Z2937 89) 113),(R Z6916 u74 74),(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩⟩,⟨⟨Z654,Z4766,Z7685,Z654⟩,⟨(R Z1488 u25 25),Z5486,(R Z1488 u25 25),(R Z1488 u25 25)⟩,⟨(R u112 Z2274 112),Z6394,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R (R Z3127 u53 53) u57 57),(R Z7052 u74 74),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z941,Z4879,Z941,Z941⟩,⟨(R u96 Z1644 96),Z5712,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2406 48),Z6642,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3323,(R Z7208 u74 74),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3614,(R Z7463 u118 118),(R u65 Z237 65)⟩,⟨Z1159,Z5142,Z1159,Z1159⟩,⟨(R Z1950 u34 34),Z6016,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R u50 Z2752 50),Z6826,(R u50 Z2752 50),(R u50 Z2752 50)⟩⟩,⟨⟨Z377,Z3856,Z7571,Z377⟩,⟨(R u89 Z1340 89),Z5284,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2110,(R Z6206 u74 74),Z2110,Z2110⟩,⟨Z2988,Z6957,Z2988,Z2988⟩⟩,⟨⟨Z692,Z4784,Z7792,Z692⟩,⟨Z1512,Z5537,Z1512,Z1512⟩,⟨Z2312,(R Z6432 u118 118),Z2312,Z2312⟩,⟨Z3157,Z7094,Z3157,Z3157⟩⟩,⟨⟨Z992,Z4920,Z992,Z992⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),Z5746,(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,⟨(R u48 Z2456 48),Z6696,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3375,(R Z7235 u74 74),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3445,(R Z7277 u74 74),(R u1 Z40 1)⟩,⟨(R (R Z1064 u17 17) u53 53),Z5053,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1818,Z5830,Z1818,Z1818⟩,⟨(R u112 Z2487 112),Z6736,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z282,Z3666,Z7492,Z282⟩,⟨Z1192,Z5186,Z1192,Z1192⟩,⟨Z2006,Z6074,Z2006,Z2006⟩,⟨Z2827,(R Z6875 u118 118),Z2827,Z2827⟩⟩,⟨⟨(R u75 Z547 75),Z3879,Z7627,(R u75 Z547 75)⟩,⟨(R u89 Z1401 89),Z5362,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2191,(R Z6332 u118 118),Z2191,Z2191⟩,⟨Z3042,Z7009,Z3042,Z3042⟩⟩,⟨⟨(R u75 Z763 75),Z4817,Z7827,(R u75 Z763 75)⟩,⟨(R u96 Z1560 96),Z5579,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2343,Z6488,Z2343,Z2343⟩,⟨Z3228,Z7149,Z3228,Z3228⟩⟩⟩,⟨⟨⟨Z157,Z3501,Z7408,Z157⟩,⟨(R Z1094 u81 81),Z5071,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1871,Z5871,Z1871,Z1871⟩,⟨(R u113 Z2615 113),(R Z6763 u74 74),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z3756,Z7531,(R (R Z321 u3 3) u5 5)⟩,⟨(R u32 Z1219 32),Z5227,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2026,Z6120,Z2026,Z2026⟩,⟨(R u116 Z2872 116),Z6899,(R u116 Z2872 116),(R u116 Z2872 116)⟩⟩,⟨⟨(R u75 Z600 75),Z4750,Z7665,(R u75 Z600 75)⟩,⟨(R u96 Z1450 96),Z5456,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u75 Z2235 75),Z6368,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨(R u116 Z3080 116),Z7033,(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z895,Z4854,Z895,Z895⟩,⟨(R u96 Z1604 96),Z5679,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2376 112),Z6604,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7193 u74 74),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3531,Z7430,(R Z188 u66 66)⟩,⟨Z1133,Z5109,Z1133,Z1133⟩,⟨(R Z1918 u97 97),Z5970,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u113 Z2719 113),Z6803,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z349,Z3823,Z7550,Z349⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5259,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u112 Z2065 112),Z6164,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2958,Z6938,Z2958,Z2958⟩⟩,⟨⟨Z664,Z4770,Z7772,Z664⟩,⟨(R u89 Z1498 89),Z5502,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u112 Z2281 112),Z6398,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3133,(R Z7077 u118 118),Z3133,Z3133⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4887,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1649 96),Z5726,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2410 48),Z6652,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3327,(R Z7213 u74 74),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z247,Z3618,(R Z7469 u118 118),Z247⟩,⟨Z1165,Z5146,Z1165,Z1165⟩,⟨(R u98 Z1963 98),Z6030,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2787,Z6849,Z2787,Z2787⟩⟩,⟨⟨Z382,Z3860,Z7598,Z382⟩,⟨(R Z1359 u74 74),Z5289,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R (R Z2134 u73 73) u97 97),(R Z6224 u74 74),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨(R Z2996 u114 114),Z6968,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z706,Z4792,Z7800,Z706⟩,⟨(R u32 Z1522 32),Z5557,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2318,Z6442,Z2318,Z2318⟩,⟨Z3165,(R Z7102 u118 118),Z3165,Z3165⟩⟩,⟨⟨(R Z1015 u52 52),Z4929,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1765,Z5788,Z1765,Z1765⟩,⟨(R u48 Z2466 48),Z6710,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3385,(R Z7258 u74 74),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3452,(R (R Z7286 u74 74) u118 118),(R u75 (R u65 Z116 65) 75)⟩,⟨Z1070,Z5059,Z1070,Z1070⟩,⟨(R u98 Z1845 98),Z5834,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),Z6744,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114)⟩⟩,⟨⟨Z293,Z3675,Z7497,Z293⟩,⟨Z1196,Z5203,Z1196,Z1196⟩,⟨Z2014,Z6088,Z2014,Z2014⟩,⟨Z2831,Z6879,Z2831,Z2831⟩⟩,⟨⟨(R u75 Z558 75),Z3884,Z7632,(R u75 Z558 75)⟩,⟨(R u75 Z1406 75),Z5414,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u75 Z2219 75),Z6340,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3047,Z7015,Z3047,Z3047⟩⟩,⟨⟨(R u75 Z768 75),Z4821,Z7831,(R u75 Z768 75)⟩,⟨(R u32 Z1576 32),Z5583,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2347,Z6572,Z2347,Z2347⟩,⟨Z3248,Z7157,Z3248,Z3248⟩⟩⟩,⟨⟨⟨Z161,Z3509,Z7414,Z161⟩,⟨Z1101,Z5087,Z1101,Z1101⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5895,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u116 Z2662 116),Z6785,(R u116 Z2662 116),(R u116 Z2662 116)⟩⟩,⟨⟨Z329,Z3761,Z7536,Z329⟩,⟨(R u96 Z1235 96),Z5232,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2032 48),Z6136,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u113 Z2921 113),(R Z6905 u74 74),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z622,Z4754,Z7670,Z622⟩,⟨(R u96 Z1457 96),Z5464,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2253 48),Z6376,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u116 Z3093 116),(R Z7039 u74 74),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨(R u50 Z902 50),Z4866,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨(R u96 Z1608 96),Z5685,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2386 112),Z6620,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7198 u74 74),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3566,Z7453,(R Z193 u66 66)⟩,⟨(R Z1144 u118 118),Z5116,(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨(R Z1923 u97 97),Z5982,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u113 Z2726 113),(R Z6813 u118 118),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z353,Z3828,(R Z7560 u118 118),Z353⟩,⟨(R u89 (R (R Z1306 u73 73) u81 81) 89),Z5263,(R u89 (R (R Z1306 u73 73) u81 81) 89),(R u89 (R (R Z1306 u73 73) u81 81) 89)⟩,⟨(R u112 Z2073 112),(R Z6178 u74 74),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2962,Z6946,Z2962,Z2962⟩⟩,⟨⟨(R Z669 u73 73),Z4775,Z7778,(R Z669 u73 73)⟩,⟨(R u89 Z1503 89),Z5519,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨Z2295,Z6404,Z2295,Z2295⟩,⟨Z3147,Z7083,Z3147,Z3147⟩⟩,⟨⟨Z970,Z4897,Z970,Z970⟩,⟨(R u96 Z1653 96),Z5731,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2430 112),(R Z6682 u118 118),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3335,(R (R Z7222 u74 74) u118 118),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z261,Z3644,Z7473,Z261⟩,⟨Z1175,Z5157,Z1175,Z1175⟩,⟨Z1978,Z6042,Z1978,Z1978⟩,⟨Z2807,Z6854,Z2807,Z2807⟩⟩,⟨⟨Z404,Z3864,Z7604,Z404⟩,⟨(R (R Z1381 u11 11) u25 25),Z5298,(R (R Z1381 u11 11) u25 25),(R (R Z1381 u11 11) u25 25)⟩,⟨Z2143,Z6296,Z2143,Z2143⟩,⟨Z3006,Z6975,Z3006,Z3006⟩⟩,⟨⟨Z721,Z4799,(R Z7810 u118 118),Z721⟩,⟨(R u32 Z1532 32),Z5561,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2329,Z6458,Z2329,Z2329⟩,⟨Z3181,Z7111,Z3181,Z3181⟩⟩,⟨⟨(R u116 Z1019 116),Z4941,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5807,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2473 112),Z6717,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3394,(R Z7263 u74 74),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3460,(R Z7292 u74 74),(R u65 Z126 65)⟩,⟨Z1077,Z5063,Z1077,Z1077⟩,⟨(R u116 Z1850 116),Z5852,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R (R u50 (R Z2548 u34 34) 50) u52 52),(R Z6752 u74 74),(R (R u50 (R Z2548 u34 34) 50) u52 52),(R (R u50 (R Z2548 u34 34) 50) u52 52)⟩⟩,⟨⟨Z297,Z3701,Z7503,Z297⟩,⟨Z1200,Z5213,Z1200,Z1200⟩,⟨Z2018,Z6100,Z2018,Z2018⟩,⟨Z2835,Z6886,Z2835,Z2835⟩⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z4734,Z7656,(R u75 (R Z562 u73 73) 75)⟩,⟨(R u32 Z1426 32),Z5423,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2227,Z6348,Z2227,Z2227⟩,⟨Z3051,Z7020,Z3051,Z3051⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4825,(R Z7847 u118 118),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1580 32),Z5597,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2352 48),(R Z6584 u118 118),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3258,(R Z7166 u118 118),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3517,Z7419,(R Z165 u3 3)⟩,⟨Z1112,Z5093,Z1112,Z1112⟩,⟨Z1900,Z5938,Z1900,Z1900⟩,⟨(R u116 Z2673 116),Z6791,(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨Z340,Z3778,(R Z7541 u118 118),Z340⟩,⟨(R u96 Z1242 96),Z5239,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2044 48),Z6144,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 Z2930 113),(R (R Z6912 u74 74) u118 118),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4759,(R Z7680 u118 118),(R (R Z640 u5 5) u9 9)⟩,⟨Z1480,Z5480,Z1480,Z1480⟩,⟨(R u48 Z2260 48),Z6387,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3109,(R (R Z7048 u74 74) u118 118),Z3109,Z3109⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z4874,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u32 Z1633 32),Z5701,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2402 48),Z6628,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3319,(R Z7202 u74 74),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3591,Z7458,(R u65 Z227 65)⟩,⟨Z1148,Z5138,Z1148,Z1148⟩,⟨Z1932,Z6002,Z1932,Z1932⟩,⟨(R u50 Z2747 50),Z6821,(R u50 Z2747 50),(R u50 Z2747 50)⟩⟩,⟨⟨Z365,Z3832,Z7564,Z365⟩,⟨Z1333,Z5267,Z1333,Z1333⟩,⟨(R (R Z2104 u33 33) u57 57),(R Z6188 u74 74),(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨Z2978,Z6952,Z2978,Z2978⟩⟩,⟨⟨Z677,Z4780,(R Z7788 u118 118),Z677⟩,⟨Z1508,Z5531,Z1508,Z1508⟩,⟨Z2307,Z6420,Z2307,Z2307⟩,⟨Z3153,(R Z7090 u118 118),Z3153,Z3153⟩⟩,⟨⟨(R Z986 u81 81),Z4905,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u96 Z1657 96),Z5742,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2434 112),(R Z6688 u118 118),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3351,(R Z7230 u74 74),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z267,Z3651,(R Z7482 u118 118),Z267⟩,⟨Z1181,Z5167,Z1181,Z1181⟩,⟨Z1989,Z6050,Z1989,Z1989⟩,⟨(R Z2811 u53 53),Z6861,(R Z2811 u53 53),(R Z2811 u53 53)⟩⟩,⟨⟨Z472,Z3870,Z7614,Z472⟩,⟨(R u89 (R u75 Z1389 75) 89),Z5306,(R u89 (R u75 Z1389 75) 89),(R u89 (R u75 Z1389 75) 89)⟩,⟨(R u98 Z2164 98),Z6304,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R (R Z3023 u51 51) u57 57),Z6980,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z739,Z4805,Z7814,Z739⟩,⟨(R u96 Z1546 96),Z5565,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2335,Z6466,Z2335,Z2335⟩,⟨(R Z3205 u118 118),Z7137,(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨Z1027,Z4970,Z1027,Z1027⟩,⟨Z1797,Z5816,Z1797,Z1797⟩,⟨(R u112 Z2478 112),Z6724,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3412,(R Z7268 u74 74),Z3412,Z3412⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z3437,(R Z7274 u74 74),(R u1 Z36 1)⟩,⟨Z1042,Z5024,Z1042,Z1042⟩,⟨(R Z1814 u97 97),Z5827,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u112 Z2483 112),Z6730,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z276,Z3661,Z7487,Z276⟩,⟨Z1189,Z5183,Z1189,Z1189⟩,⟨Z2001,Z6068,Z2001,Z2001⟩,⟨Z2821,Z6867,Z2821,Z2821⟩⟩,⟨⟨(R Z484 u9 9),Z3875,(R Z7624 u118 118),(R Z484 u9 9)⟩,⟨(R u89 (R u75 Z1398 75) 89),Z5332,(R u89 (R u75 Z1398 75) 89),(R u89 (R u75 Z1398 75) 89)⟩,⟨(R u98 Z2179 98),Z6322,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z3032,Z7005,Z3032,Z3032⟩⟩,⟨⟨(R Z749 u11 11),Z4814,(R Z7824 u118 118),(R Z749 u11 11)⟩,⟨(R u96 Z1557 96),Z5576,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2340,Z6480,Z2340,Z2340⟩,⟨Z3211,Z7144,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z141,Z3495,Z7404,Z141⟩,⟨(R Z1090 u81 81),Z5068,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R u98 Z1859 98),Z5865,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u113 Z2612 113),(R Z6760 u74 74),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z309,Z3733,Z7509,Z309⟩,⟨(R u32 Z1215 32),Z5223,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2023,Z6114,Z2023,Z2023⟩,⟨Z2840,(R Z6896 u118 118),Z2840,Z2840⟩⟩,⟨⟨(R Z588 u11 11),Z4743,(R Z7662 u118 118),(R Z588 u11 11)⟩,⟨(R u96 Z1444 96),Z5430,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2232,Z6365,Z2232,Z2232⟩,⟨Z3075,(R Z7030 u118 118),Z3075,Z3075⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4851,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1601 96),Z5652,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2363 48),Z6598,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3264,Z7172,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z185,Z3525,Z7426,Z185⟩,⟨Z1124,Z5104,Z1124,Z1124⟩,⟨Z1912,Z5960,Z1912,Z1912⟩,⟨(R u116 (R Z2678 u114 114) 116),Z6799,(R u116 (R Z2678 u114 114) 116),(R u116 (R Z2678 u114 114) 116)⟩⟩,⟨⟨Z346,Z3820,(R Z7547 u118 118),Z346⟩,⟨(R u89 Z1284 89),Z5256,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨(R u112 Z2058 112),Z6158,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u113 (R u89 Z2939 89) 113),Z6932,(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩⟩,⟨⟨Z658,Z4767,Z7686,Z658⟩,⟨(R Z1489 u25 25),Z5487,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R u112 Z2275 112),Z6395,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R (R Z3130 u53 53) u57 57),Z7068,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z4880,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R u96 Z1645 96),Z5720,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2407 48),Z6644,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3324,(R (R Z7210 u74 74) u118 118),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3615,Z7464,(R u65 Z238 65)⟩,⟨Z1160,Z5143,Z1160,Z1160⟩,⟨(R u98 Z1951 98),Z6020,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u50 Z2753 50),Z6827,(R u50 Z2753 50),(R u50 Z2753 50)⟩⟩,⟨⟨Z378,Z3857,(R Z7573 u118 118),Z378⟩,⟨(R u89 Z1342 89),Z5286,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R Z2130 u97 97),(R Z6208 u74 74),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z2991,Z6958,Z2991,Z2991⟩⟩,⟨⟨Z694,Z4785,Z7795,Z694⟩,⟨Z1516,Z5538,Z1516,Z1516⟩,⟨Z2313,Z6434,Z2313,Z2313⟩,⟨Z3158,Z7098,Z3158,Z3158⟩⟩,⟨⟨Z995,Z4921,Z995,Z995⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z5748,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R u48 Z2457 48),Z6700,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3378,(R Z7236 u74 74),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3446,(R (R Z7283 u74 74) u118 118),(R u1 Z41 1)⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5056,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1825,Z5831,Z1825,Z1825⟩,⟨(R u113 Z2511 113),Z6739,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z283,Z3668,Z7493,Z283⟩,⟨Z1193,Z5189,Z1193,Z1193⟩,⟨Z2007,Z6076,Z2007,Z2007⟩,⟨Z2828,(R Z6876 u118 118),Z2828,Z2828⟩⟩,⟨⟨(R u75 Z548 75),Z3880,Z7629,(R u75 Z548 75)⟩,⟨(R u89 (R u75 Z1402 75) 89),Z5368,(R u89 (R u75 Z1402 75) 89),(R u89 (R u75 Z1402 75) 89)⟩,⟨Z2201,Z6334,Z2201,Z2201⟩,⟨Z3043,(R Z7011 u118 118),Z3043,Z3043⟩⟩,⟨⟨Z765,Z4818,Z7828,Z765⟩,⟨(R u32 Z1573 32),Z5580,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2344,Z6490,Z2344,Z2344⟩,⟨Z3233,(R Z7153 u118 118),Z3233,Z3233⟩⟩⟩,⟨⟨⟨Z158,Z3503,Z7409,Z158⟩,⟨Z1095,Z5072,Z1095,Z1095⟩,⟨Z1873,Z5872,Z1873,Z1873⟩,⟨(R u113 Z2616 113),Z6779,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z3758,Z7532,(R (R Z322 u3 3) u5 5)⟩,⟨(R u32 Z1221 32),Z5229,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2027,Z6122,Z2027,Z2027⟩,⟨(R u116 Z2873 116),(R Z6902 u74 74),(R u116 Z2873 116),(R u116 Z2873 116)⟩⟩,⟨⟨(R Z617 u74 74),Z4751,Z7666,(R Z617 u74 74)⟩,⟨(R u96 Z1451 96),Z5459,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2236,Z6370,Z2236,Z2236⟩,⟨(R u116 Z3086 116),Z7034,(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨(R u50 Z896 50),Z4857,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨(R u96 Z1605 96),Z5680,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2377 112),(R Z6612 u118 118),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7194 u74 74),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3533,Z7431,(R Z189 u66 66)⟩,⟨Z1138,Z5110,Z1138,Z1138⟩,⟨(R Z1919 u97 97),Z5974,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u113 Z2720 113),Z6804,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z350,Z3824,Z7551,Z350⟩,⟨(R u89 (R Z1302 u81 81) 89),Z5260,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨(R u112 Z2067 112),Z6166,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2959,(R Z6941 u118 118),Z2959,Z2959⟩⟩,⟨⟨(R Z665 u73 73),Z4771,Z7773,(R Z665 u73 73)⟩,⟨(R u89 Z1499 89),Z5505,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u112 Z2285 112),Z6399,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3134,Z7078,Z3134,Z3134⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4889,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1650 96),Z5727,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2411 48),(R Z6676 u118 118),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3328,(R Z7214 u74 74),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z258,Z3619,Z7470,Z258⟩,⟨Z1167,Z5147,Z1167,Z1167⟩,⟨(R u98 Z1968 98),Z6032,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2795,(R Z6851 u118 118),Z2795,Z2795⟩⟩,⟨⟨Z386,Z3861,(R Z7600 u118 118),Z386⟩,⟨Z1360,Z5290,Z1360,Z1360⟩,⟨(R (R Z2135 u73 73) u97 97),(R Z6226 u74 74),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨(R Z2998 u114 114),Z6970,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R Z718 u74 74),Z4794,Z7802,(R Z718 u74 74)⟩,⟨(R u32 Z1523 32),Z5558,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2319,Z6444,Z2319,Z2319⟩,⟨Z3166,Z7103,Z3166,Z3166⟩⟩,⟨⟨Z1016,Z4932,Z1016,Z1016⟩,⟨Z1770,Z5791,Z1770,Z1770⟩,⟨(R u48 Z2467 48),Z6712,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3388,(R (R Z7260 u74 74) u118 118),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3454,(R Z7287 u74 74),(R u65 Z117 65)⟩,⟨Z1071,Z5060,Z1071,Z1071⟩,⟨(R u98 Z1846 98),Z5836,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u50 (R u49 Z2527 49) 50),Z6745,(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩⟩,⟨⟨(R Z294 u66 66),Z3677,Z7498,(R Z294 u66 66)⟩,⟨Z1197,Z5205,Z1197,Z1197⟩,⟨Z2015,Z6092,Z2015,Z2015⟩,⟨Z2832,Z6881,Z2832,Z2832⟩⟩,⟨⟨(R u75 (R Z559 u73 73) 75),Z3885,Z7652,(R u75 (R Z559 u73 73) 75)⟩,⟨(R u32 Z1419 32),Z5417,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u75 Z2224 75),Z6342,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3048,(R Z7017 u118 118),Z3048,Z3048⟩⟩,⟨⟨Z774,Z4822,(R Z7843 u118 118),Z774⟩,⟨(R u32 Z1577 32),Z5584,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2349 48),Z6574,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3252,(R Z7163 u118 118),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3510,Z7415,(R Z162 u3 3)⟩,⟨Z1102,Z5088,Z1102,Z1102⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5903,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u116 Z2664 116),Z6786,(R u116 Z2664 116),(R u116 Z2664 116)⟩⟩,⟨⟨Z330,Z3762,Z7537,Z330⟩,⟨(R u96 Z1236 96),Z5233,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2035 48),Z6138,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u113 Z2924 113),(R Z6908 u74 74),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z628,Z4755,Z7672,Z628⟩,⟨Z1466,Z5473,Z1466,Z1466⟩,⟨(R u48 Z2254 48),(R Z6384 u118 118),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3101,(R Z7041 u74 74),Z3101,Z3101⟩⟩,⟨⟨(R Z904 u17 17),Z4868,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u32 Z1627 32),Z5686,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2387 112),Z6622,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7199 u74 74),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3572,Z7454,(R u65 Z221 65)⟩,⟨(R Z1145 u118 118),Z5122,(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨Z1924,Z5994,Z1924,Z1924⟩,⟨(R Z2731 u118 118),Z6815,(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨Z354,Z3829,Z7561,Z354⟩,⟨Z1307,Z5264,Z1307,Z1307⟩,⟨(R u112 Z2074 112),(R Z6182 u74 74),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u50 Z2963 50),Z6947,(R u50 Z2963 50),(R u50 Z2963 50)⟩⟩,⟨⟨(R Z670 u73 73),Z4776,Z7779,(R Z670 u73 73)⟩,⟨(R u89 Z1504 89),Z5524,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2300,Z6414,Z2300,Z2300⟩,⟨Z3150,Z7086,Z3150,Z3150⟩⟩,⟨⟨(R Z983 u81 81),Z4900,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u96 Z1654 96),Z5733,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2431 112),(R Z6684 u118 118),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3337,(R Z7224 u74 74),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z262,Z3645,(R Z7479 u118 118),Z262⟩,⟨Z1177,Z5160,Z1177,Z1177⟩,⟨Z1983,Z6044,Z1983,Z1983⟩,⟨(R (R Z2808 u51 51) u53 53),Z6856,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨Z405,Z3866,(R Z7607 u118 118),Z405⟩,⟨(R (R Z1383 u11 11) u25 25),Z5303,(R (R Z1383 u11 11) u25 25),(R (R Z1383 u11 11) u25 25)⟩,⟨Z2146,Z6298,Z2146,Z2146⟩,⟨Z3009,(R Z6977 u118 118),Z3009,Z3009⟩⟩,⟨⟨(R Z723 u74 74),Z4802,(R Z7811 u118 118),(R Z723 u74 74)⟩,⟨(R u32 Z1533 32),Z5562,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2332,Z6460,Z2332,Z2332⟩,⟨Z3182,(R Z7113 u118 118),Z3182,Z3182⟩⟩,⟨⟨(R u116 Z1022 116),Z4947,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5809,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2474 112),Z6718,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3395,(R Z7264 u74 74),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z3462,Z7398,(R u65 Z127 65)⟩,⟨Z1082,Z5064,Z1082,Z1082⟩,⟨(R u116 Z1852 116),Z5855,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u116 (R u113 Z2602 113) 116),(R Z6755 u74 74),(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩⟩,⟨⟨(R Z298 u66 66),Z3703,Z7504,(R Z298 u66 66)⟩,⟨(R u32 Z1203 32),Z5217,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2019,(R Z6102 u74 74),Z2019,Z2019⟩,⟨Z2836,Z6887,Z2836,Z2836⟩⟩,⟨⟨(R u75 (R Z564 u73 73) 75),Z4735,Z7657,(R u75 (R Z564 u73 73) 75)⟩,⟨(R u32 Z1430 32),Z5425,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u75 Z2228 75),Z6350,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3052,Z7021,Z3052,Z3052⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4827,(R Z7848 u118 118),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1581 32),Z5603,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2359 48),Z6586,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3259,Z7167,Z3259,Z3259⟩⟩⟩,⟨⟨⟨Z173,Z3519,Z7420,Z173⟩,⟨Z1114,Z5097,Z1114,Z1114⟩,⟨Z1901,Z5951,Z1901,Z1901⟩,⟨(R u116 Z2674 116),Z6793,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z341,Z3810,Z7542,Z341⟩,⟨(R u96 Z1244 96),Z5242,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2045 48),(R Z6150 u118 118),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u113 Z2933 113),(R Z6913 u74 74),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4760,(R Z7681 u118 118),(R (R Z643 u5 5) u9 9)⟩,⟨Z1481,Z5482,Z1481,Z1481⟩,⟨(R u48 Z2261 48),Z6388,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3115,(R Z7049 u74 74),Z3115,Z3115⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z4875,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u32 Z1636 32),Z5704,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2403 48),(R Z6636 u118 118),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3320,(R Z7203 u74 74),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3595,Z7459,(R u65 Z231 65)⟩,⟨Z1149,Z5139,Z1149,Z1149⟩,⟨Z1933,(R Z6010 u118 118),Z1933,Z1933⟩,⟨Z2748,Z6822,Z2748,Z2748⟩⟩,⟨⟨Z366,Z3852,Z7565,Z366⟩,⟨(R u89 Z1335 89),Z5272,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6198 u74 74),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2979,(R Z6954 u118 118),Z2979,Z2979⟩⟩,⟨⟨Z678,Z4781,(R Z7789 u118 118),Z678⟩,⟨(R u89 Z1509 89),Z5533,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨Z2308,Z6422,Z2308,Z2308⟩,⟨Z3154,Z7091,Z3154,Z3154⟩⟩,⟨⟨(R Z988 u81 81),Z4910,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u96 Z1658 96),Z5743,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2435 112),Z6690,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3352,(R Z7231 u74 74),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3652,Z7483,(R Z268 u5 5)⟩,⟨Z1185,Z5168,Z1185,Z1185⟩,⟨Z1990,Z6052,Z1990,Z1990⟩,⟨(R (R Z2813 u51 51) u53 53),Z6862,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z475,Z3871,Z7615,Z475⟩,⟨(R u89 Z1390 89),Z5308,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R u98 Z2167 98),Z6314,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨(R (R Z3025 u51 51) u57 57),Z6981,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z740,Z4807,Z7815,Z740⟩,⟨(R u96 Z1547 96),Z5571,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2336,Z6468,Z2336,Z2336⟩,⟨(R Z3206 u118 118),Z7138,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R u116 Z1028 116),Z4971,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1798,Z5823,Z1798,Z1798⟩,⟨(R u112 Z2479 112),(R Z6726 u118 118),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3417,(R Z7269 u74 74),Z3417,Z3417⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42863 ok42863)
