import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s24825 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 3506545) (lf 2113540) (lf 2113540)) (node (lf 270353) (lf 7379508373079091216430) (lf 270353) (lf 270353)) (node (lf 1564857) (lf 13288128532) (lf 1564857) (lf 1564857)) (lf 958501)) (node (node (lf 1155211) (lf 6715317483540607893520) (lf 1155211) (lf 1155211)) (node (lf 1351112876580175884) (lf 891801246301208588) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 1695823) (lf 7748542328248197529636) (lf 1695823) (lf 1695823)) (lf 1135043461982863572)) (node (node (lf 79724190736521) (lf 6420241640352802766872) (lf 79724190736521) (lf 79724190736521)) (node (lf 1089971177462849682) (lf 11946434610) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 120960776315090) (lf 1056893)) (node (node (lf 972878685320454280) (lf 6862900449926877265948) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1531963) (lf 90169349013516) (lf 1531963) (lf 1531963)) (lf 9224362949183415074970) (lf 3440941))) (node (node (node (lf 1409392645) (lf 3441021) (lf 1409392645) (lf 1409392645)) (node (lf 810742502202318980) (lf 8043708259921224646714) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1663171) (lf 7748371183765775745046) (lf 1663171) (lf 1663171)) (lf 16107798700)) (node (node (lf 9887797112474236461060) (lf 7527091316375616405520) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 1433647) (lf 1157555955648282638) (lf 1433647) (lf 1433647)) (node (lf 131405532684431) (lf 134152364916786) (lf 131405532684431) (lf 131405532684431)) (lf 139654621479094)) (node (node (lf 945853788618670227) (lf 6715425574329711493144) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 134702859460787) (lf 1157540566243360838) (lf 134702859460787) (lf 134702859460787)) (lf 14430134471) (lf 3326211)) (node (node (lf 102814874558603) (lf 8043618171436002656284) (lf 102814874558603) (lf 102814874558603)) (node (lf 16845856923) (lf 693632409685622798) (lf 16845856923) (lf 16845856923)) (lf 14832804045) (lf 3440961))) (node (node (node (lf 13356032135) (lf 981891931620196380) (lf 13356032135) (lf 13356032135)) (node (lf 100066833784966) (lf 9372026969911710318676) (lf 100066833784966) (lf 100066833784966)) (node (lf 1477229061658452038) (lf 7748371185964799000602) (lf 1477229061658452038) (lf 1477229061658452038)) (lf 131957436039342)) (node (node (lf 1171471) (lf 7600761203478323494936) (lf 1171471) (lf 1171471)) (node (lf 131404458745999) (lf 1157536164975558678) (lf 131404458745999) (lf 131404458745999)) (node (lf 7583965201) (lf 134153975529546) (lf 7583965201) (lf 7583965201)) (lf 1702429936633724986)) (node (node (lf 1252047977422454807) (lf 9371765728147973521432) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 101717107957911) (lf 639585915219591176) (lf 101717107957911) (lf 101717107957911)) (lf 14564384969) (lf 3522833)) (node (node (lf 85837127537679366701088780) (lf 7379481342685233922078) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 16980091067) (lf 8781388847497343172622) (lf 16980091067) (lf 16980091067)) (lf 14967070927) (lf 3342667))) (node (node (node (lf 110512261111943) (lf 1144027568137027662) (lf 110512261111943) (lf 110512261111943)) (node (lf 12416524453) (lf 738678858701897736) (lf 12416524453) (lf 12416524453)) (node (lf 120410416439435) (lf 7748380198661611896868) (lf 120410416439435) (lf 120410416439435)) (lf 1990835)) (node (node (lf 6420178585566483398790) (lf 9297870665461944008728) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16174686377) (lf 17248321572) (lf 16174686377) (lf 16174686377)) (node (lf 120410953392339) (lf 9003083075740035301450) (lf 120410953392339) (lf 120410953392339)) (lf 16980549853)) (node (node (lf 7896026202252887867526) (lf 9371846792941266337816) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8120639543) (lf 115457848393736) (lf 8120639543) (lf 8120639543)) (lf 67626072629275) (lf 3440925)) (node (node (lf 86441664369572614550798350) (lf 7600833269868454576168) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 8523341855) (lf 9224470993237368012814) (lf 8523341855) (lf 8523341855)) (lf 1827033) (lf 3375457)))) (node (node (node (node (lf 1597573) (lf 3424633) (lf 1597573) (lf 1597573)) (node (lf 1319057) (lf 9371765743541136310324) (lf 1319057) (lf 1319057)) (node (lf 1548473) (lf 16375513108) (lf 1548473) (lf 1548473)) (lf 16711753897)) (node (node (lf 13624270987) (lf 6198817656675055681552) (lf 13624270987) (lf 13624270987)) (node (lf 1450157) (lf 1125988426924900364) (lf 1450157) (lf 1450157)) (node (lf 43435743043599) (lf 9224317882944665042980) (lf 43435743043599) (lf 43435743043599)) (lf 1135043461982617780)) (node (node (lf 114908697043081) (lf 6641611576436974796824) (lf 114908697043081) (lf 114908697043081)) (node (lf 31339638579237) (lf 1157559256599134258) (lf 31339638579237) (lf 31339638579237)) (lf 134155184308437) (lf 2105597)) (node (node (lf 50031738724379) (lf 8043492070646436053020) (lf 50031738724379) (lf 50031738724379)) (node (lf 138001394393267) (lf 97865930522636) (lf 138001394393267) (lf 138001394393267)) (lf 6241869901) (lf 3195187))) (node (node (node (lf 11074084997) (lf 3383707) (lf 11074084997) (lf 11074084997)) (node (lf 98967590576260) (lf 9150566947541339553850) (lf 98967590576260) (lf 98967590576260)) (node (lf 179225630408775) (lf 9224173760060007530518) (lf 179225630408775) (lf 179225630408775)) (lf 69826572574799)) (node (node (lf 95117487743109) (lf 7896107262643771342864) (lf 95117487743109) (lf 95117487743109)) (node (lf 16040468655) (lf 90170758299668) (lf 16040468655) (lf 16040468655)) (node (lf 8781587041621250719886) (lf 9002902918560800620594) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 1693423836756377656)) (node (node (lf 46730922074117) (lf 7896017195049270280216) (lf 46730922074117) (lf 46730922074117)) (node (lf 846777897163571364) (lf 1157562556476244038) (lf 846777897163571364) (lf 846777897163571364)) (lf 122609976533143) (lf 3482023)) (node (node (lf 120407194820747) (lf 9371783744745506291740) (lf 120407194820747) (lf 120407194820747)) (node (lf 4094124077) (lf 909805195020632078) (lf 4094124077) (lf 4094124077)) (lf 14832738461) (lf 3211591))) (node (node (node (lf 22541129293829) (lf 981891931754414110) (lf 22541129293829) (lf 22541129293829)) (node (lf 10920724719606218129416) (lf 9372026973210245202010) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 13490512009) (lf 97866870046746) (lf 13490512009) (lf 13490512009)) (lf 13577380161132323012656)) (node (node (lf 43433863667727) (lf 6420178589958019465240) (lf 43433863667727) (lf 43433863667727)) (node (lf 3288702993) (lf 1157515274522755098) (lf 3288702993) (lf 3288702993)) (node (lf 14027448465) (lf 137453047332946) (lf 14027448465) (lf 14027448465)) (lf 140204578660539)) (node (node (lf 100615582834835) (lf 8043618169236979400728) (lf 100615582834835) (lf 100615582834835)) (node (lf 12416639127) (lf 945830694041583624) (lf 12416639127) (lf 12416639127)) (lf 16711885013) (lf 3227927)) (node (node (lf 103914386186381) (lf 8043618172535514284062) (lf 103914386186381) (lf 103914386186381)) (node (lf 12684992669) (lf 7305712371992677990414) (lf 12684992669) (lf 12684992669)) (lf 17114587351) (lf 3162451))) (node (node (node (lf 110511187370117) (lf 1080983770423492698) (lf 110511187370117) (lf 110511187370117)) (node (lf 6789194545579406164104) (lf 891801246032773128) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1679437) (lf 7305712384087305895972) (lf 1679437) (lf 1679437)) (lf 2007157)) (node (node (lf 7600842271574581174406) (lf 6715371531134182948888) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 32439284441139) (lf 945846092506480676) (lf 32439284441139) (lf 32439284441139)) (lf 8043744303020015894674) (lf 69827243663423)) (node (node (lf 13745439023113) (lf 8043708241229526974488) (lf 13745439023113) (lf 13745439023113)) (node (lf 8120639513) (lf 8781559980984648679432) (lf 8120639513) (lf 8120639513)) (lf 121510733373595) (lf 3359007)) (node (node (lf 122608365592731) (lf 9371765736944066543656) (lf 122608365592731) (lf 122608365592731)) (node (lf 17114325179) (lf 1098962979258581012) (lf 17114325179) (lf 17114325179)) (lf 1810649) (lf 3490145)))) (node (node (node (node (lf 1204363) (lf 3187075) (lf 1204363) (lf 1204363)) (node (lf 3557105701) (lf 8043618185729653817398) (lf 3557105701) (lf 3557105701)) (node (lf 1515697) (lf 1098989367538040852) (lf 1515697) (lf 1515697)) (lf 16644636840)) (node (node (lf 1155085) (lf 7526983229984559317008) (lf 1155085) (lf 1155085)) (node (lf 12684992653) (lf 1157509776159227918) (lf 12684992653) (lf 12684992653)) (node (lf 114912858300615) (lf 115459861659686) (lf 114912858300615) (lf 114912858300615)) (lf 17114800311)) (node (node (lf 7674638256168252850312) (lf 7527055291976643887128) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 64324987412501) (lf 14094180434) (lf 64324987412501) (lf 64324987412501)) (lf 52232641470535) (lf 3195139)) (node (node (lf 1270064576834273307) (lf 6862963500321660567580) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 12819325107) (lf 134149814779916) (lf 12819325107) (lf 12819325107)) (lf 8389369941) (lf 3326259))) (node (node (node (lf 10134560903) (lf 878288798956634136) (lf 10134560903) (lf 10134560903)) (node (lf 161631833489447) (lf 9372080998813587701818) (lf 161631833489447) (lf 161631833489447)) (node (lf 113812943986823) (lf 134150485868566) (lf 113812943986823) (lf 113812943986823)) (lf 1648379043718479918)) (node (node (lf 95118293049477) (lf 9372080975723843518480) (lf 95118293049477) (lf 95118293049477)) (node (lf 11745419407) (lf 2105364) (lf 11745419407) (lf 11745419407)) (node (lf 5436465225) (lf 9224317890641246437426) (lf 5436465225) (lf 5436465225)) (lf 2039993)) (node (node (lf 10182836931263069331460) (lf 7379517368183718068248) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1098981675319574692) (lf 1157559258209747018) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 5973401685) (lf 3178765)) (node (node (lf 8043492070650799079562) (lf 9372026939125384740892) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4094074909) (lf 1125977980355641358) (lf 4094074909) (lf 4094074909)) (lf 6376087631) (lf 3342663))) (node (node (node (lf 40133852274697) (lf 981891933230809140) (lf 40133852274697) (lf 40133852274697)) (node (lf 11342766245) (lf 9372081032898448162936) (lf 11342766245) (lf 11342766245)) (node (lf 50033081294923) (lf 130852219371546) (lf 50033081294923) (lf 50033081294923)) (lf 1974481)) (node (node (lf 1216014783430770703) (lf 7379409281792660979736) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 7583703057) (lf 1157533966220705818) (lf 7583703057) (lf 7583703057)) (node (lf 16174948553) (lf 7748542346939895201862) (lf 16174948553) (lf 16174948553)) (lf 1144052310303523002)) (node (node (lf 118209782161559) (lf 7527172385566955733016) (lf 118209782161559) (lf 118209782161559)) (node (lf 12282388631) (lf 84671522357256) (lf 12282388631) (lf 12282388631)) (lf 1794139) (lf 3424537)) (node (node (lf 8117414157133615939724) (lf 9371783745845017919518) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4228341815) (lf 108861181181966) (lf 4228341815) (lf 4228341815)) (lf 17114587295) (lf 3293523))) (node (node (node (lf 110512261177481) (lf 5756068777307456864272) (lf 110512261177481) (lf 110512261177481)) (node (lf 12550791307) (lf 1125988426656464904) (lf 12550791307) (lf 12550791307)) (node (lf 14027432139) (lf 9224173767756588924964) (lf 14027432139) (lf 14027432139)) (lf 66528305913909)) (node (node (lf 26939175854093) (lf 7600815246673852039192) (lf 26939175854093) (lf 26939175854093)) (node (lf 168229171806259) (lf 1157522971909570598) (lf 168229171806259) (lf 168229171806259)) (lf 1744981) (lf 17114816751)) (node (node (lf 101715094462601) (lf 7896161310237346398232) (lf 101715094462601) (lf 101715094462601)) (node (lf 16711622839) (lf 801717702841499660) (lf 16711622839) (lf 16711622839)) (lf 138003407855819) (lf 3211559)) (node (node (lf 8191075032088930599054) (lf 7896107275837910876200) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12819226783) (lf 891802890870751252) (lf 12819226783) (lf 12819226783)) (lf 1777873) (lf 3285391)))) (node (node (node (node (lf 1089541) (lf 3342715) (lf 1089541) (lf 1089541)) (node (lf 3557072901) (lf 9372026953419035902006) (lf 3557072901) (lf 3557072901)) (node (lf 2105521) (lf 84672461881366) (lf 2105521) (lf 2105521)) (lf 16174915757)) (node (node (lf 42333143965709) (lf 6862945479326081286160) (lf 42333143965709) (lf 42333143965709)) (node (lf 11879686285) (lf 10805690382) (lf 11879686285) (lf 11879686285)) (node (lf 131405532717255) (lf 108863597101106) (lf 131405532717255) (lf 131405532717255)) (lf 17114521783)) (node (node (lf 14161207443) (lf 8043564126041450856472) (lf 14161207443) (lf 14161207443)) (node (lf 93091568025198314593222676) (lf 17248977012) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 12617996333166656798742) (lf 3260675)) (node (node (lf 102815008792731) (lf 9371756723147742019612) (lf 102815008792731) (lf 102815008792731)) (node (lf 138001528610971) (lf 9224281840953506480140) (lf 138001528610971) (lf 138001528610971)) (lf 14832853205) (lf 3359035))) (node (node (node (lf 11208351879) (lf 900827138058944536) (lf 11208351879) (lf 11208351879)) (node (lf 100616656707719) (lf 9298140911126400680014) (lf 100616656707719) (lf 100616656707719)) (node (lf 927851487757353094) (lf 8781541974282720559126) (lf 927851487757353094) (lf 927851487757353094)) (lf 132507191861423)) (node (node (lf 7527046280383705464964) (lf 6641530511643681980440) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040452239) (lf 1157515274254319638) (lf 16040452239) (lf 16040452239)) (node (lf 7583965261) (lf 134153707094086) (lf 7583965261) (lf 7583965261)) (lf 69827377979451)) (node (node (lf 30238650343447) (lf 7896026202248525037592) (lf 30238650343447) (lf 30238650343447)) (node (lf 31339772698647) (lf 1157559260625666158) (lf 31339772698647) (lf 31339772698647)) (lf 8120901717) (lf 3375377)) (node (node (lf 8043618172539877081226) (lf 6420241643651337650206) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8389107741) (lf 84671925010446) (lf 8389107741) (lf 8389107741)) (lf 6376054815) (lf 3195211))) (node (node (node (lf 9740205152083657170948) (lf 1144021519950659638) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 12416524455) (lf 88519813005320) (lf 12416524455) (lf 12416524455)) (node (lf 181425459019851) (lf 7748524308352129875994) (lf 181425459019851) (lf 181425459019851)) (lf 16443662547)) (node (node (lf 113810124972175) (lf 7895918115857467949080) (lf 113810124972175) (lf 113810124972175)) (node (lf 16174686383) (lf 1157516374705487908) (lf 16174686383) (lf 16174686383)) (node (lf 50033618231379) (lf 9224471024023693590598) (lf 50033618231379) (lf 50033618231379)) (lf 14020102025498824769596)) (node (node (lf 118209782145159) (lf 8043681219631762702360) (lf 118209782145159) (lf 118209782145159)) (node (lf 12282290327) (lf 91268592222216) (lf 12282290327) (lf 12282290327)) (lf 67626341195803) (lf 3277083)) (node (node (lf 52228882915343) (lf 9298140884738121613342) (lf 52228882915343) (lf 52228882915343)) (node (lf 4228309023) (lf 134149948997646) (lf 4228309023) (lf 4228309023)) (lf 1056861) (lf 3424599))) (node (node (node (lf 7379454313395251101828) (lf 7895891089861657165840) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12483657866) (lf 1157507577001721868) (lf 12483657866) (lf 12483657866)) (node (lf 13758980237) (lf 130852890460196) (lf 13758980237) (lf 13758980237)) (lf 7852433461)) (node (node (lf 82208726765350394861289480) (lf 8855193843688383250456) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 133602810945683) (lf 1157559255793827878) (lf 133602810945683) (lf 133602810945683)) (lf 12544308438262509879316) (lf 17114718399)) (node (node (lf 828750302635278472) (lf 9372026936926361485336) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12416524441) (lf 945832893064839180) (lf 12416524441) (lf 12416524441)) (lf 9224371956933029675210) (lf 3326247)) (node (node (lf 1318945) (lf 8043618180232095678508) (lf 1318945) (lf 1318945)) (node (lf 1056829) (lf 11140382740) (lf 1056829) (lf 1056829)) (lf 1712289) (lf 3408241))))) (node (node (node (node (node (lf 1106053) (lf 3252619) (lf 1106053) (lf 1106053)) (node (lf 1319071) (lf 8043708253324154880046) (lf 1319071) (lf 1319071)) (node (lf 1564849) (lf 13556596756) (lf 1564849) (lf 1564849)) (lf 16712081609)) (node (node (lf 13624254603) (lf 6862891436130552741904) (lf 13624254603) (lf 13624254603)) (node (lf 11068316686594672459788) (lf 945844441829752844) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 44535523139655) (lf 8781559996377811468324) (lf 44535523139655) (lf 44535523139655)) (lf 1135043461982863540)) (node (node (lf 97316511015049) (lf 7379472332187444281368) (lf 97316511015049) (lf 97316511015049)) (node (lf 1089973376486105234) (lf 1157533967831318578) (lf 1089973376486105234) (lf 1089973376486105234)) (lf 1098999269854716114) (lf 1056889)) (node (node (lf 1269787) (lf 7379409283991684235292) (lf 1269787) (lf 1269787)) (node (lf 67623924949019) (lf 7453223273088327909388) (lf 67623924949019) (lf 67623924949019)) (lf 9224371956382669815962) (lf 3457325))) (node (node (node (lf 2483134469) (lf 3473789) (lf 2483134469) (lf 2483134469)) (node (lf 98967590600869) (lf 9298086856935755857978) (lf 98967590600869) (lf 98967590600869)) (node (lf 1728707) (lf 9224110709665224228886) (lf 1728707) (lf 1728707)) (lf 16913105068)) (node (node (lf 9887797121270329483268) (lf 9371765723749927010320) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 61026049777679) (lf 1157559254183215118) (lf 61026049777679) (lf 61026049777679)) (node (lf 131406606491791) (lf 137450899849266) (lf 131406606491791) (lf 131406606491791)) (lf 139654218825910)) (node (node (lf 29139004497941) (lf 7379508360984463310872) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702322573477) (lf 1157555959406379078) (lf 134702322573477) (lf 134702322573477)) (lf 118211661586583) (lf 3350935)) (node (node (lf 120407060603019) (lf 8855274910680699322396) (lf 120407060603019) (lf 120407060603019)) (node (lf 9224227824150620029082) (lf 738668406630416398) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 16980353237) (lf 3473729))) (node (node (node (lf 7305658333200028598407) (lf 878294296917508126) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 100067236438150) (lf 9372081013107238862932) (lf 100067236438150) (lf 100067236438150)) (node (lf 1477229061658451976) (lf 8781388854094412939290) (lf 1477229061658451976) (lf 1477229061658451976)) (lf 1144046262788145326)) (node (node (lf 25840603766799) (lf 7895909108658213191704) (lf 25840603766799) (lf 25840603766799)) (node (lf 8781505959783715618958) (lf 1157555956185153558) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027448525) (lf 137452510462026) (lf 14027448525) (lf 14027448525)) (lf 140204713140467)) (node (node (lf 1252047979033067543) (lf 7379535382582227583000) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12416639155) (lf 6051171642093026263048) (lf 12416639155) (lf 12416639155)) (lf 16711885015) (lf 3178773)) (node (node (lf 85837127663781805736280084) (lf 8043564129339985739806) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12685058221) (lf 9002749776382260445198) (lf 12685058221) (lf 12685058221)) (lf 17114587355) (lf 3391821))) (node (node (node (lf 84122371432581) (lf 981901280086278228) (lf 84122371432581) (lf 84122371432581)) (node (lf 11342749833) (lf 1157516372826439688) (lf 11342749833) (lf 11342749833)) (node (lf 927853687049044106) (lf 8781397866791225835556) (lf 927853687049044106) (lf 927853687049044106)) (lf 16846315731)) (node (node (lf 7600770206283894702214) (lf 9371657641756916432920) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16174686353) (lf 891802896977936420) (lf 16174686353) (lf 16174686353)) (node (lf 133605092925651) (lf 9224471026222716846154) (lf 133605092925651) (lf 133605092925651)) (lf 16980549821)) (node (node (lf 7896026205551489900678) (lf 7600977376260437671960) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 8120639541) (lf 130851011411976) (lf 8120639541) (lf 8120639541)) (lf 104576584825608357357961242) (lf 3473693)) (node (node (lf 86441664369572614550765582) (lf 7379508369780556333096) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12819325111) (lf 10066509844) (lf 12819325111) (lf 12819325111)) (lf 1827025) (lf 3408225)))) (node (node (node (node (lf 1138823) (lf 3449251) (lf 1138823) (lf 1138823)) (node (lf 1351717) (lf 8043618184630142189620) (lf 1351717) (lf 1351717)) (node (lf 1548465) (lf 16778215444) (lf 1548465) (lf 1548465)) (lf 16644964552)) (node (node (lf 1269899) (lf 6346391609265000529936) (lf 1269899) (lf 1269899)) (node (lf 12684992677) (lf 88520215658510) (lf 12684992677) (lf 12684992677)) (node (lf 52232104534031) (lf 97867675353126) (lf 52232104534031) (lf 52232104534031)) (lf 17114800371)) (node (node (lf 6493974569610265067656) (lf 6715398552731947221016) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 33538661834789) (lf 13288874054) (lf 33538661834789) (lf 33538661834789)) (lf 1761367) (lf 2105593)) (node (node (lf 50031738740763) (lf 9297870667660967264284) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685107355) (lf 108861046964236) (lf 12685107355) (lf 12685107355)) (lf 8389369947) (lf 3227955))) (node (node (node (lf 11074117765) (lf 878287698908119056) (lf 11074117765) (lf 11074117765)) (node (lf 1368103) (lf 9298140900131284402234) (lf 1368103) (lf 1368103)) (node (lf 179226167279687) (lf 111060741341206) (lf 179226167279687) (lf 179226167279687)) (lf 69826572574767)) (node (node (lf 112709673787525) (lf 8043681215233716191248) (lf 112709673787525) (lf 112709673787525)) (node (lf 131403519221927) (lf 141298250317844) (lf 131403519221927) (lf 131403519221927)) (node (lf 8781650092566125297806) (lf 8781560004074392862770) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 13872528070710125068344)) (node (node (lf 46732801155093) (lf 8043591147639215128600) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857885867424759972) (lf 945866983227408458) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 14430036119) (lf 3514795)) (node (node (lf 120409073901723) (lf 9150566931048665137180) (lf 120409073901723) (lf 120409073901723)) (node (lf 4094124061) (lf 945833992576466958) (lf 4094124061) (lf 4094124061)) (lf 16980353181) (lf 3227975))) (node (node (node (lf 40133315338245) (lf 981891932425502760) (lf 40133315338245) (lf 40133315338245)) (node (lf 97318121824421) (lf 9372081016405773746266) (lf 97318121824421) (lf 97318121824421)) (node (lf 14027399305) (lf 108861986488346) (lf 14027399305) (lf 14027399305)) (lf 1657395039200477232)) (node (node (lf 1215997190170869775) (lf 6641539518842936737816) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 7583703085) (lf 1157516374034399258) (lf 7583703085) (lf 7583703085)) (node (lf 14027432137) (lf 134156391448686) (lf 14027432137) (lf 14027432137)) (lf 1144052860663513306)) (node (node (lf 118207768879251) (lf 9150422813661565763608) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819292339) (lf 1125974681820758024) (lf 12819292339) (lf 12819292339)) (lf 14564368537) (lf 3277079)) (node (node (lf 121506572230797) (lf 8855274911780210950174) (lf 121506572230797) (lf 121506572230797)) (node (lf 16980091053) (lf 7453286324582622838798) (lf 16980091053) (lf 16980091053)) (lf 14967038111) (lf 3195219))) (node (node (node (lf 110512261111941) (lf 1144034165206794330) (lf 110512261111941) (lf 110512261111941)) (node (lf 12550791341) (lf 909815644542287880) (lf 12550791341) (lf 12550791341)) (node (lf 12249052440094493458444) (lf 7453286336677250744356) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 8389599349)) (node (node (lf 7600842271574514024582) (lf 6862945483724127797272) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1378133375436881971) (lf 1157559255659610148) (lf 1378133375436881971) (lf 1378133375436881971)) (lf 8929188018558074372242) (lf 14093889002893577273406)) (node (node (lf 84628054252200188107210772) (lf 9150512885654113337368) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12416639157) (lf 78074720927756) (lf 12416639157) (lf 12416639157)) (lf 138003542139035) (lf 3408159)) (node (node (lf 105014031999119) (lf 7379535391378320605224) (lf 105014031999119) (lf 105014031999119)) (node (lf 12819292335) (lf 1125984577425457172) (lf 12819292335) (lf 12819292335)) (lf 1810641) (lf 3514795)))) (node (node (node (node (lf 1597579) (lf 3219847) (lf 1597579) (lf 1597579)) (node (lf 2751766533) (lf 9371846809433940754486) (lf 2751766533) (lf 2751766533)) (node (lf 1515681) (lf 1098993765584617492) (lf 1515681) (lf 1515681)) (lf 136355549610152)) (node (node (lf 15944059559941) (lf 7600770206279531741200) (lf 15944059559941) (lf 15944059559941)) (node (lf 1548461) (lf 738678859104550926) (lf 1548461) (lf 1548461)) (node (lf 114912858300559) (lf 130853024677926) (lf 114912858300559) (lf 114912858300559)) (lf 16711868599)) (node (node (lf 7674638256168252833928) (lf 7600842268271616311320) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 64324987297813) (lf 14093918290) (lf 64324987297813) (lf 64324987297813)) (lf 52232641470487) (lf 3219847)) (node (node (lf 1270064576834289691) (lf 8043555121041219354652) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 138001528610995) (lf 137448349712396) (lf 138001528610995) (lf 138001528610995)) (lf 6241820701) (lf 3391797))) (node (node (node (lf 11208302727) (lf 878294296514854936) (lf 11208302727) (lf 11208302727)) (node (lf 161631833538599) (lf 9372026963314640552008) (lf 161631833538599) (lf 161631833538599)) (node (lf 118210990497927) (lf 137449020801046) (lf 118210990497927) (lf 118210990497927)) (lf 13503584177088541343790)) (node (node (lf 112711552966797) (lf 5829873772398985314328) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040452263) (lf 108862456250388) (lf 16040452263) (lf 16040452263)) (node (lf 7583965263) (lf 111063962566726) (lf 7583965263) (lf 7583965263)) (lf 16712114361)) (node (node (lf 10182981059645284720644) (lf 7527091320773662916632) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1098981675520925860) (lf 1126010968322555978) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 5973401673) (lf 3244301)) (node (node (lf 8043618172539944263826) (lf 9372080982320913285148) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 8389107765) (lf 6051207674188580175886) (lf 8389107765) (lf 8389107765)) (lf 8523604059) (lf 3375433))) (node (node (node (lf 40134926016521) (lf 1116999922052169780) (lf 40134926016521) (lf 40134926016521)) (node (lf 97318121824393) (lf 1157502079175065608) (lf 97318121824393) (lf 97318121824393)) (node (lf 1486237360290627659) (lf 134150754304026) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 1974449)) (node (node (lf 87420906365063) (lf 7526983234382605828120) (lf 87420906365063) (lf 87420906365063)) (node (lf 11879702701) (lf 1157536165243994138) (lf 11879702701) (lf 11879702701)) (node (lf 14027399313) (lf 9002920943954426413126) (lf 14027399313) (lf 14027399313)) (lf 2072701)) (node (node (lf 100615985488019) (lf 7600959361861928157208) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015642742935) (lf 6125057697579801018376) (lf 105015642742935) (lf 105015642742935)) (lf 67626206978123) (lf 3490073)) (node (node (lf 990895282853224588) (lf 8043708244528061857822) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 4228341807) (lf 111060204470286) (lf 4228341807) (lf 4228341807)) (lf 778329) (lf 3342675))) (node (node (node (lf 110512261243017) (lf 5829855753602429288464) (lf 110512261243017) (lf 110512261243017)) (node (lf 102266259734666) (lf 725157614727577612) (lf 102266259734666) (lf 102266259734666)) (node (lf 114912724082829) (lf 108862657576996) (lf 114912724082829) (lf 114912724082829)) (lf 8389566549)) (node (node (lf 26939175854089) (lf 7822176175558769311768) (lf 26939175854089) (lf 26939175854089)) (node (lf 102816619602099) (lf 11141390374) (lf 102816619602099) (lf 102816619602099)) (lf 64327135158293) (lf 17114816703)) (node (node (lf 119307280507017) (lf 8043744270026546003992) (lf 119307280507017) (lf 119307280507017)) (node (lf 12416622761) (lf 9395404812) (lf 12416622761) (lf 12416622761)) (lf 120410684874907) (lf 3227943)) (node (node (lf 8191210140627843104918) (lf 9298059825442386935848) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 17114325167) (lf 909817289648668692) (lf 17114325167) (lf 17114325167)) (lf 2105561) (lf 3309935)))) (node (node (node (node (lf 872488965) (lf 3375485) (lf 872488965) (lf 872488965)) (node (lf 10773132750418941878276) (lf 9372062982216054931510) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 2105505) (lf 6125057705276382412822) (lf 2105505) (lf 2105505)) (lf 16980222125)) (node (node (lf 42334217707533) (lf 8043537100045640073232) (lf 42334217707533) (lf 42334217707533)) (node (lf 12684992677) (lf 891801246435426318) (lf 12684992677) (lf 12684992677)) (node (lf 113813078204559) (lf 111062620389426) (lf 113813078204559) (lf 113813078204559)) (lf 139654621708502)) (node (node (lf 12013756563) (lf 9150368770466037219352) (lf 12013756563) (lf 12013756563)) (node (lf 101716973740197) (lf 16778535034) (lf 101716973740197) (lf 101716973740197)) (lf 14564384967) (lf 3285391)) (node (node (lf 120407194837147) (lf 7527091322972686172188) (lf 120407194837147) (lf 120407194837147)) (node (lf 12550824091) (lf 8781596011980690964492) (lf 12550824091) (lf 12550824091)) (lf 14832853197) (lf 3350935))) (node (node (node (lf 13355835527) (lf 927848735823216664) (lf 13355835527) (lf 13355835527)) (node (lf 100617059360903) (lf 9371927887421373104206) (lf 100617059360903) (lf 100617059360903)) (node (lf 963880284776317062) (lf 6125057707475405668378) (lf 963880284776317062) (lf 963880284776317062)) (lf 140203773255855)) (node (node (lf 7527046286980976582794) (lf 6715317487938654404632) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 105015105872015) (lf 1157516373765963798) (lf 105015105872015) (lf 105015105872015)) (node (lf 5436448785) (lf 137452242026566) (lf 5436448785) (lf 5436448785)) (lf 68727731871803)) (node (node (lf 47830836387863) (lf 8043600154838469885976) (lf 47830836387863) (lf 47830836387863)) (node (lf 30239992635415) (lf 1157562559160598638) (lf 30239992635415) (lf 30239992635415)) (lf 8120901705) (lf 3408145)) (node (node (lf 1286173) (lf 6862963501421172195358) (lf 1286173) (lf 1286173)) (node (lf 12685107381) (lf 6125057700878335901710) (lf 12685107381) (lf 12685107381)) (lf 8523604047) (lf 3244363))) (node (node (node (lf 92918464454791) (lf 981891933633462330) (lf 92918464454791) (lf 92918464454791)) (node (lf 11342766217) (lf 141296371138568) (lf 11342766217) (lf 11342766217)) (node (lf 120410416455883) (lf 9224263834251578359834) (lf 120410416455883) (lf 120410416455883)) (lf 16443662515)) (node (node (lf 113811198713999) (lf 8043492068447412797464) (lf 113811198713999) (lf 113811198713999)) (node (lf 11879686313) (lf 801730904430362660) (lf 11879686313) (lf 11879686313)) (node (lf 185823237144659) (lf 8781596046065551425610) (lf 185823237144659) (lf 185823237144659)) (lf 16980599029)) (node (node (lf 6715326495144419672198) (lf 8855337958876459368472) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 7010591510958326464662) (lf 97865662087176) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 67626072694859) (lf 3293467)) (node (node (lf 34636696838159) (lf 9371927861033094037534) (lf 34636696838159) (lf 34636696838159)) (node (lf 8523341879) (lf 137448483930126) (lf 8523341879) (lf 8523341879)) (lf 729169) (lf 3539287))) (node (node (node (lf 7379454317793297612932) (lf 8043465042451602014224) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12483674250) (lf 725164211797442572) (lf 12483674250) (lf 12483674250)) (node (lf 14027432077) (lf 134151425392676) (lf 14027432077) (lf 14027432077)) (lf 139104933028053)) (node (node (lf 82209907356971112272592904) (lf 9150341748868272947224) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 133603213598867) (lf 1157562554328760358) (lf 133603213598867) (lf 133603213598867)) (lf 12544308438262711230484) (lf 9445881521099197104318)) (node (node (lf 972865490711134344) (lf 9372062965723380514840) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 16711622825) (lf 1125976880844013580) (lf 16711622825) (lf 16711622825)) (lf 8191345281055680184474) (lf 3424553)) (node (node (lf 270367) (lf 9298140892434703007788) (lf 270367) (lf 270367)) (node (lf 466993) (lf 11945787412) (lf 466993) (lf 466993)) (lf 9445732885817342951584) (lf 3441009))))) (node (node (node (node (node (lf 1138821) (lf 3375481) (lf 1138821) (lf 1138821)) (node (lf 1319069) (lf 9372026949020989390894) (lf 1319069) (lf 1319069)) (node (lf 1564833) (lf 14093533204) (lf 1564833) (lf 1564833)) (lf 16712081577)) (node (node (lf 10403045515) (lf 7379400270195359711248) (lf 10403045515) (lf 10403045515)) (node (lf 11879686309) (lf 1157540562351046668) (lf 11879686309) (lf 11879686309)) (node (lf 52232104534087) (lf 9002920925262728740900) (lf 52232104534087) (lf 52232104534087)) (lf 1117027414004367540)) (node (node (lf 114908697059465) (lf 7600833261072361553944) (lf 114908697059465) (lf 114908697059465)) (node (lf 1089973376620322962) (lf 1157536166854606898) (lf 1089973376620322962) (lf 1089973376620322962)) (lf 134154915848402) (lf 1056881)) (node (node (lf 32437673631771) (lf 7526983236581629083676) (lf 32437673631771) (lf 32437673631771)) (node (lf 94905178124558541550665754) (lf 8781388846397831544844) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1810525) (lf 3506477))) (node (node (node (lf 2483200005) (lf 3506557) (lf 2483200005) (lf 2483200005)) (node (lf 94569275629700) (lf 9371873833230728282170) (lf 94569275629700) (lf 94569275629700)) (node (lf 1630279) (lf 91269531746326) (lf 1630279) (lf 1630279)) (lf 138554572898476)) (node (node (lf 9887797121271134789636) (lf 8043618164838932889616) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 11879702695) (lf 1125988427059118094) (lf 11879702695) (lf 11879702695)) (node (lf 8781650092566125297862) (lf 7453376416366379712562) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1693423836756607064)) (node (node (lf 46731190542357) (lf 7600869289869380583448) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702591025317) (lf 1157559257941311558) (lf 134702591025317) (lf 134702591025317)) (lf 14430134423) (lf 3416479)) (node (node (lf 120409073885339) (lf 9150422815860589019164) (lf 120409073885339) (lf 120409073885339)) (node (lf 1548349) (lf 801718802353127438) (lf 1548349) (lf 1548349)) (lf 14832803997) (lf 3506497))) (node (node (node (lf 1122313) (lf 878300893987373086) (lf 1122313) (lf 1122313)) (node (lf 1384489) (lf 9372026971011221946454) (lf 1384489) (lf 1384489)) (node (lf 14027399367) (lf 9224110711864247484442) (lf 14027399367) (lf 14027399367)) (lf 139654017433774)) (node (node (lf 43432789811215) (lf 6198817661073102192664) (lf 43432789811215) (lf 43432789811215)) (node (lf 3288719405) (lf 1157559254720086038) (lf 3288719405) (lf 3288719405)) (node (lf 14027448521) (lf 130855977467986) (lf 14027448521) (lf 14027448521)) (lf 139105067229371)) (node (node (lf 1252047979033116695) (lf 7600896311467144855576) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 101717107859607) (lf 78074452492296) (lf 101717107859607) (lf 101717107859607)) (lf 14564384921) (lf 3277077)) (node (node (lf 85837127663781805736280076) (lf 7379508364282998194206) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12685058205) (lf 91268994875406) (lf 12685058205) (lf 12685058205)) (lf 14967070879) (lf 3457357))) (node (node (node (lf 92918464454789) (lf 1117009268907638868) (lf 92918464454789) (lf 92918464454789)) (node (lf 11879653513) (lf 10805641224) (lf 11879653513) (lf 11879653513)) (node (lf 981896882577490058) (lf 9002758795676143108132) (lf 981896882577490058) (lf 981896882577490058)) (lf 16846315699)) (node (node (lf 7600842263877932630150) (lf 6420223625954293252120) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8855234388183685070992) (lf 1157533966891794468) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 118211795902611) (lf 9003083080138081812562) (lf 118211795902611) (lf 118211795902611)) (lf 9445872513900345000124)) (node (node (lf 7896026205551422750854) (lf 7822347312344609701912) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3825541145) (lf 134149546344456) (lf 3825541145) (lf 3825541145)) (lf 104576584825608357357895706) (lf 3490077)) (node (node (lf 87421577519247) (lf 7600869298665473605672) (lf 87421577519247) (lf 87421577519247)) (node (lf 12819325103) (lf 1098960780235292692) (lf 12819325103) (lf 12819325103)) (lf 2105567) (lf 3440993)))) (node (node (node (node (lf 1204359) (lf 3473785) (lf 1204359) (lf 1204359)) (node (lf 29140078370853) (lf 9372026952319524274228) (lf 29140078370853) (lf 29140078370853)) (node (lf 1548449) (lf 1098987168514752532) (lf 1548449) (lf 1548449)) (lf 16644964520)) (node (node (lf 13624369291) (lf 6862900443329807499280) (lf 13624369291) (lf 13624369291)) (node (lf 11611185293) (lf 141296773791758) (lf 11611185293) (lf 11611185293)) (node (lf 61028197556239) (lf 108862791794726) (lf 61028197556239) (lf 61028197556239)) (lf 16712098007)) (node (node (lf 7674566190327676371080) (lf 6862972505321892069400) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 29140480991253) (lf 13557309514) (lf 29140480991253) (lf 29140480991253)) (lf 48934106587207) (lf 2105585)) (node (node (lf 1270046982769180699) (lf 9371657643955939688476) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 16845873339) (lf 111060070252556) (lf 16845873339) (lf 16845873339)) (lf 6241869853) (lf 3277107))) (node (node (node (lf 90169349832837) (lf 878288798419763216) (lf 90169349832837) (lf 90169349832837)) (node (lf 1324087980348211239) (lf 9371927876426256826426) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 179226167328839) (lf 115458787917846) (lf 179226167328839) (lf 179226167328839)) (lf 62129856700463)) (node (node (lf 112710479126669) (lf 8043708236831480463376) (lf 112710479126669) (lf 112710479126669)) (node (lf 131403519221903) (lf 1318932) (lf 131403519221903) (lf 131403519221903)) (node (lf 8781650092566125265038) (lf 9002920932959310135346) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 2040053)) (node (node (lf 46732801187861) (lf 9150395792063801491480) (lf 46732801187861) (lf 46732801187861)) (node (lf 1098981675520925874) (lf 1157540566511796298) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 8191327264458147414166) (lf 3383707)) (node (node (lf 120409073868947) (lf 9298140883638609985564) (lf 120409073868947) (lf 120409073868947)) (node (lf 8389107771) (lf 1071934784021889038) (lf 8389107771) (lf 8389107771)) (lf 1826911) (lf 3260743))) (node (node (node (lf 40134925950981) (lf 981891932693938220) (lf 40134925950981) (lf 40134925950981)) (node (lf 101716168335525) (lf 9372063014101892137072) (lf 101716168335525) (lf 101716168335525)) (node (lf 972891882211819656) (lf 111061009776666) (lf 972891882211819656) (lf 972891882211819656)) (lf 1974511)) (node (node (lf 1216014782356914191) (lf 6715326495137909162008) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 3288670225) (lf 10805788698) (lf 3288670225) (lf 3288670225)) (node (lf 16174948557) (lf 137454926381166) (lf 16174948557) (lf 16174948557)) (lf 1144052860663513274)) (node (node (lf 118208171548823) (lf 9297996766251510611992) (lf 118208171548823) (lf 118208171548823)) (node (lf 100617327796375) (lf 6051207670890045292552) (lf 100617327796375) (lf 100617327796375)) (lf 16711885001) (lf 3293463)) (node (node (lf 846764701413228684) (lf 9150422816960100646942) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 16980091037) (lf 8781451897892126474254) (lf 16980091037) (lf 16980091037)) (lf 17114587343) (lf 3227987))) (node (node (node (lf 92919001391241) (lf 1144046259834699888) (lf 92919001391241) (lf 92919001391241)) (node (lf 11745468555) (lf 945844441561317384) (lf 11745468555) (lf 11745468555)) (node (lf 12249052440094493458444) (lf 7748434241857140441124) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 68727597867093)) (node (node (lf 1187857) (lf 7379454317788934766616) (lf 1187857) (lf 1187857)) (node (lf 168228903354419) (lf 1125990077601628196) (lf 168228903354419) (lf 168228903354419)) (lf 8929206032956583854226) (lf 115457138711704186097745982)) (node (node (lf 84628054252200188107210760) (lf 9298086838244058185752) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12416639145) (lf 738667307118788620) (lf 12416639145) (lf 12416639145)) (lf 122610245001371) (lf 3178789)) (node (node (lf 122606218043535) (lf 8043618178033072422952) (lf 122606218043535) (lf 122606218043535)) (node (lf 12819292319) (lf 747687700647411732) (lf 12819292319) (lf 12819292319)) (lf 2105565) (lf 3211631)))) (node (node (node (node (lf 1597587) (lf 3244411) (lf 1597587) (lf 1597587)) (node (lf 3557138469) (lf 9371900852629469298742) (lf 3557138469) (lf 3557138469)) (node (lf 2105529) (lf 1099009158747635732) (lf 2105529) (lf 2105529)) (lf 16980517069)) (node (node (lf 42332338626565) (lf 7895918111459421437968) (lf 42332338626565) (lf 42332338626565)) (node (lf 1417357) (lf 1157516373229092878) (lf 1417357) (lf 1417357)) (node (lf 131405666967695) (lf 134151559610406) (lf 131405666967695) (lf 131405666967695)) (lf 17114751191)) (node (node (lf 10403111059) (lf 7822203197156533583896) (lf 10403111059) (lf 10403111059)) (node (lf 93089501971846011145191444) (lf 15973228654) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 47834326425623) (lf 3227907)) (node (node (lf 87421711769747) (lf 9297933718055750565916) (lf 87421711769747) (lf 87421711769747)) (node (lf 12819325083) (lf 8781541968785162420236) (lf 12819325083) (lf 12819325083)) (lf 8389369933) (lf 3424565))) (node (node (node (lf 13355786375) (lf 878297595049787416) (lf 13355786375) (lf 13355786375)) (node (lf 100617059377319) (lf 9372081006510169096264) (lf 100617059377319) (lf 100617059377319)) (node (lf 118211393151111) (lf 7453376400973216923670) (lf 118211393151111) (lf 118211393151111)) (lf 1648386740299874350)) (node (node (lf 6346382602072256233604) (lf 6198808653873847435288) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12819226767) (lf 141303619682324) (lf 12819226767) (lf 12819226767)) (node (lf 5436465169) (lf 115462009143366) (lf 5436465169) (lf 5436465169)) (lf 2056315)) (node (node (lf 10182981059645553156100) (lf 7600878297068635340824) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 1499191) (lf 1157562556744679498) (lf 1499191) (lf 1499191)) (lf 8120901719) (lf 3211535)) (node (node (lf 8043618172539944263818) (lf 6862945487022662680606) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4094009373) (lf 82472901722126) (lf 4094009373) (lf 4094009373)) (lf 6376087583) (lf 3457353))) (node (node (node (lf 40134926082057) (lf 1135014320561684532) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879653543) (lf 725157614459142152) (lf 11879653543) (lf 11879653543)) (node (lf 181424653697099) (lf 137449289236506) (lf 181424653697099) (lf 181424653697099)) (lf 2007283)) (node (node (lf 96216999387271) (lf 7600770210677578252312) (lf 96216999387271) (lf 96216999387271)) (node (lf 11879702697) (lf 1157540563290570778) (lf 11879702697) (lf 11879702697)) (node (lf 16174948497) (lf 9224281872839343685702) (lf 16174948497) (lf 16174948497)) (lf 14020102025499227619420)) (node (node (lf 118208171532435) (lf 7822320290746845429784) (lf 118208171532435) (lf 118208171532435)) (node (lf 12819292327) (lf 90169080578056) (lf 12819292327) (lf 12819292327)) (lf 67626206978075) (lf 3195163)) (node (node (lf 1302559) (lf 8043735266125826129950) (lf 1302559) (lf 1302559)) (node (lf 4228341791) (lf 115458251046926) (lf 4228341791) (lf 4228341791)) (lf 778321) (lf 3391829))) (node (node (node (lf 6198790635083801870468) (lf 6862873421732043227152) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 12483674284) (lf 88520081440780) (lf 12483674284) (lf 12483674284)) (node (lf 14832738507) (lf 111061680865316) (lf 14832738507) (lf 14832738507)) (lf 8389566517)) (node (node (lf 44531361898505) (lf 7895963151853741735960) (lf 44531361898505) (lf 44531361898505)) (node (lf 100617462112403) (lf 1157540564095877158) (lf 100617462112403) (lf 100617462112403)) (lf 12544200349672429731860) (lf 140204578824383)) (node (node (lf 119309428007063) (lf 9150548914451132366872) (lf 119309428007063) (lf 119309428007063)) (node (lf 12416622745) (lf 891789696731086860) (lf 12416622745) (lf 12416622745)) (lf 138003407855771) (lf 3260711)) (node (node (lf 8191210140627843104910) (lf 9372026945722454507560) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 17114325151) (lf 945846087204503572) (lf 17114325151) (lf 17114325151)) (lf 1777825) (lf 3342703)))) (node (node (node (node (lf 1409359877) (lf 3391869) (lf 1409359877) (lf 1409359877)) (node (lf 99517413531813) (lf 9372080996614564446262) (lf 99517413531813) (lf 99517413531813)) (node (lf 9445588753034933305504) (lf 90170020102166) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 16913400012)) (node (node (lf 42333143932933) (lf 8043555114444149587984) (lf 42333143932933) (lf 42333143932933)) (node (lf 11611185293) (lf 1157536164438687758) (lf 11611185293) (lf 11611185293)) (node (lf 122609439694991) (lf 115460666966066) (lf 122609439694991) (lf 122609439694991)) (lf 139654621708470)) (node (node (lf 14161240211) (lf 9297942723055982067736) (lf 14161240211) (lf 14161240211)) (node (lf 134702591025331) (lf 1157536168196784198) (lf 134702591025331) (lf 134702591025331)) (lf 119311441649815) (lf 3293443)) (node (node (lf 102814874558611) (lf 9371765730346996776988) (lf 102814874558611) (lf 102814874558611)) (node (lf 16845856947) (lf 9002956940865608237068) (lf 16845856947) (lf 16845856947)) (lf 16980353243) (lf 3375425))) (node (node (node (lf 11208417415) (lf 878288799225069596) (lf 11208417415) (lf 11208417415)) (node (lf 100067236446375) (lf 9372026966613175435342) (lf 100067236446375) (lf 100067236446375)) (node (lf 963883583311200390) (lf 90170288537626) (lf 963883583311200390) (lf 963883583311200390)) (lf 139654084813006)) (node (node (lf 7527046286980775231620) (lf 6862891440528599253016) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 131404458746023) (lf 10805755926) (lf 131404458746023) (lf 131404458746023)) (node (lf 7583965257) (lf 115462277578826) (lf 7583965257) (lf 7583965257)) (lf 69827243499579)) (node (node (lf 47832447049751) (lf 9150404799263056248856) (lf 47832447049751) (lf 47832447049751)) (node (lf 34638307581975) (lf 76974940848136) (lf 34638307581975) (lf 34638307581975)) (lf 8120901657) (lf 3440913)) (node (node (lf 15944730714125) (lf 7527046288075924013086) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685107373) (lf 90169483231246) (lf 12685107373) (lf 12685107373)) (lf 6375989279) (lf 3260747))) (node (node (node (lf 110510650499207) (lf 981897981551394894) (lf 110510650499207) (lf 110510650499207)) (node (lf 11879653541) (lf 1157507576733286408) (lf 11879653541) (lf 11879653541)) (node (lf 113813212455051) (lf 91270471270436) (lf 113813212455051) (lf 113813212455051)) (lf 2056435)) (node (node (lf 96217938911367) (lf 8855148807692109463576) (lf 96217938911367) (lf 96217938911367)) (node (lf 11879686289) (lf 1157522971775352868) (lf 11879686289) (lf 11879686289)) (node (lf 185823505580115) (lf 9002956974950468698186) (lf 185823505580115) (lf 185823505580115)) (lf 139105067245757)) (node (node (lf 7895918115861830975622) (lf 9150485864056349065240) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1515577) (lf 108860778528776) (lf 1515577) (lf 1515577)) (lf 50033349713947) (lf 3375389)) (node (node (lf 52228882882575) (lf 9372026940224896368670) (lf 52228882882575) (lf 52228882882575)) (node (lf 4228243487) (lf 9002920913168100835342) (lf 4228243487) (lf 4228243487)) (lf 106390194915959185433296928) (lf 3359067))) (node (node (node (lf 9597722763) (lf 5829873768000938803216) (lf 9597722763) (lf 9597722763)) (node (lf 1417261) (lf 1157516373094875148) (lf 1417261) (lf 1417261)) (node (lf 14832738445) (lf 137449960325156) (lf 14832738445) (lf 14832738445)) (lf 139104933028021)) (node (node (lf 82209907429036952849072136) (lf 9297915701458217795608) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 837769598330101906) (lf 11945787425) (lf 837769598330101906) (lf 837769598330101906)) (lf 134705007206611) (lf 2105473)) (node (node (lf 972878685320454294) (lf 9372080980121890029592) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 16711622809) (lf 82472767504396) (lf 16711622809) (lf 16711622809)) (lf 9224371956933029675162) (lf 3457321)) (node (node (lf 270365) (lf 9372026947921477763116) (lf 270365) (lf 270365)) (node (lf 96718788214909369626001440) (lf 891810587452260372) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 1990851) (lf 3457393))))) (node (node (node (node (node (lf 1204357) (lf 3408249) (lf 1204357) (lf 1204357)) (node (lf 1319065) (lf 9372080992216517935150) (lf 1319065) (lf 1319065)) (node (lf 2105535) (lf 15972810772) (lf 2105535) (lf 2105535)) (lf 16174882985)) (node (node (lf 1171595) (lf 7600761199080276983824) (lf 1171595) (lf 1171595)) (node (lf 11879686285) (lf 1157559254048997388) (lf 11879686285) (lf 11879686285)) (node (lf 61028197556295) (lf 9224281854147646013476) (lf 61028197556295) (lf 61028197556295)) (lf 1135041812513849524)) (node (node (lf 97316510998665) (lf 7895981166252251250712) (lf 97316510998665) (lf 97316510998665)) (node (lf 1482805) (lf 1157555958064201778) (lf 1482805) (lf 1482805)) (lf 134155184283858) (lf 2105599)) (node (node (lf 50029859676187) (lf 7895918118056491204636) (lf 50029859676187) (lf 50029859676187)) (node (lf 12685107379) (lf 91268860657676) (lf 12685107379) (lf 12685107379)) (lf 6241869909) (lf 3162419))) (node (node (node (lf 9463472261) (lf 3359103) (lf 9463472261) (lf 9463472261)) (node (lf 98967322140804) (lf 8855419042361449857082) (lf 98967322140804) (lf 98967322140804)) (node (lf 47834058006599) (lf 97866601611286) (lf 47834058006599) (lf 47834058006599)) (lf 1957999)) (node (node (lf 112710479093899) (lf 7822320286348798918672) (lf 112710479093899) (lf 112710479093899)) (node (lf 11879702671) (lf 1157562552718147598) (lf 11879702671) (lf 11879702671)) (node (lf 8191291231262545068174) (lf 8781541989675883348018) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 13872528070710125068344)) (node (node (lf 29138736029701) (lf 7822230218754297856024) (lf 29138736029701) (lf 29138736029701)) (node (lf 134702859460773) (lf 1126008769299300422) (lf 134702859460773) (lf 134702859460773)) (lf 14967038151) (lf 3449251)) (node (node (lf 102815008776331) (lf 9297996768450533867548) (lf 102815008776331) (lf 102815008776331)) (node (lf 4094124085) (lf 9529622542) (lf 4094124085) (lf 4094124085)) (lf 16980353229) (lf 3547567))) (node (node (node (lf 13745036271621) (lf 927848736225869854) (lf 13745036271621) (lf 13745036271621)) (node (lf 22542605918217) (lf 9298239996915272777818) (lf 22542605918217) (lf 22542605918217)) (node (lf 14564270279) (lf 91269800181786) (lf 14564270279) (lf 14564270279)) (lf 1974385)) (node (node (lf 43433863553039) (lf 6346391613663047041048) (lf 43433863553039) (lf 43433863553039)) (node (lf 3288719377) (lf 738678859909857306) (lf 3288719377) (lf 3288719377)) (node (lf 16174948559) (lf 134154512400466) (lf 16174948559) (lf 16174948559)) (lf 139105067032763)) (node (node (lf 87421443301523) (lf 7896044216647034552344) (lf 87421443301523) (lf 87421443301523)) (node (lf 12416639143) (lf 9126969352) (lf 12416639143) (lf 12416639143)) (lf 14564368585) (lf 3211543)) (node (node (lf 85837127663781805736230924) (lf 7527109338470707314718) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 16980091061) (lf 97866064740366) (lf 16980091061) (lf 16980091061)) (lf 14967038159) (lf 3490125))) (node (node (node (lf 92919001325701) (lf 981902379597906006) (lf 92919001325701) (lf 92919001325701)) (node (lf 12416524425) (lf 17248092168) (lf 12416524425) (lf 12416524425)) (node (lf 981897982089117834) (lf 97867541135396) (lf 981897982089117834) (lf 981897982089117834)) (lf 16309182643)) (node (node (lf 7600842271574581174410) (lf 6641584554839210524696) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 1466419) (lf 1157536165915082788) (lf 1466419) (lf 1466419)) (node (lf 133605361377491) (lf 9224471046013926146158) (lf 133605361377491) (lf 133605361377491)) (lf 2089087)) (node (node (lf 1253401) (lf 7896134288639582126104) (lf 1253401) (lf 1253401)) (node (lf 8120639529) (lf 137448081276936) (lf 8120639529) (lf 8120639529)) (lf 138003542139091) (lf 3522845)) (node (node (lf 122606218076303) (lf 7379517376979811090472) (lf 122606218076303) (lf 122606218076303)) (node (lf 12819325087) (lf 10334978068) (lf 12819325087) (lf 12819325087)) (lf 1826977) (lf 3473761)))) (node (node (node (node (lf 1597575) (lf 3506553) (lf 1597575) (lf 1597575)) (node (lf 29139809902597) (lf 9372080995515052818484) (lf 29139809902597) (lf 29139809902597)) (node (lf 2105533) (lf 1071967769371164692) (lf 2105533) (lf 2105533)) (lf 16107765928)) (node (node (lf 1663115) (lf 7379409277394614468624) (lf 1663115) (lf 1663115)) (node (lf 1417381) (lf 1157507577135939598) (lf 1417381) (lf 1417381)) (node (lf 61028197523471) (lf 111061815083046) (lf 61028197523471) (lf 61028197523471)) (lf 16712097975)) (node (node (lf 7674638256168252850316) (lf 7379481339386699038744) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 64324987412517) (lf 14093533217) (lf 64324987412517) (lf 64324987412517)) (lf 48934106587159) (lf 3162371)) (node (node (lf 1270064574955225115) (lf 7379454319987958022172) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 138001394393243) (lf 115458116829196) (lf 138001394393243) (lf 138001394393243)) (lf 6241820749) (lf 3309875))) (node (node (node (lf 9597689991) (lf 1116999919636250640) (lf 9597689991) (lf 9597689991)) (node (lf 161631296618535) (lf 9372026955618059157562) (lf 161631296618535) (lf 161631296618535)) (node (lf 118211393167559) (lf 130851950936086) (lf 118211393167559) (lf 118211393167559)) (lf 1648386740367253550)) (node (node (lf 112711552868493) (lf 9372026932528314974224) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819226791) (lf 1056788) (lf 12819226791) (lf 12819226791)) (node (lf 8781650092016033906830) (lf 9002956961756329164850) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 2040025)) (node (node (lf 46732801122309) (lf 6863008534118911098904) (lf 46732801122309) (lf 46732801122309)) (node (lf 1098979476296319140) (lf 1157555959674814538) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 1777753) (lf 3178761)) (node (node (lf 6862900449933387776138) (lf 9371927859933582409756) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4094074925) (lf 1098956382188765198) (lf 4094074925) (lf 4094074925)) (lf 6376087639) (lf 3293511))) (node (node (node (lf 22541666230281) (lf 954870335466537012) (lf 22541666230281) (lf 22541666230281)) (node (lf 92919941079177) (lf 9372081028500401651824) (lf 92919941079177) (lf 92919941079177)) (node (lf 1663051) (lf 115459056353306) (lf 1663051) (lf 1663051)) (lf 16175194289)) (node (node (lf 1216014783430656015) (lf 6862900447727854010392) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 7583703081) (lf 891801247240732698) (lf 7583703081) (lf 7583703081)) (node (lf 14027432081) (lf 137455329034356) (lf 14027432081) (lf 14027432081)) (lf 1135045111048782010)) (node (node (lf 118207768879239) (lf 9371783742546483036184) (lf 118207768879239) (lf 118207768879239)) (node (lf 12282388647) (lf 82472499068936) (lf 12282388647) (lf 12282388647)) (lf 14564270233) (lf 3408153)) (node (node (lf 990895282853224602) (lf 9297996769550045495326) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1564735) (lf 9002812826777043746830) (lf 1564735) (lf 1564735)) (lf 14966972575) (lf 3277139))) (node (node (node (lf 110511187435657) (lf 1144052856904466556) (lf 110511187435657) (lf 110511187435657)) (node (lf 12550774923) (lf 1157559253780561928) (lf 12550774923) (lf 12550774923)) (node (lf 1495245659191222284) (lf 8781451909986754379812) (lf 1495245659191222284) (lf 1495245659191222284)) (lf 68727597867061)) (node (node (lf 9346855575561) (lf 7527028270378879615000) (lf 9346855575561) (lf 9346855575561)) (node (lf 168229171789875) (lf 1157562554194542628) (lf 168229171789875) (lf 168229171789875)) (lf 8929206034056095482002) (lf 14093889002892771967038)) (node (node (lf 84628054252200188107194376) (lf 9371873814539030609944) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12416639129) (lf 747674506507747340) (lf 12416639129) (lf 12416639129)) (lf 138003676356763) (lf 3309861)) (node (node (lf 7010483411371519295630) (lf 7822320299542938452008) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 17114325175) (lf 11006148628) (lf 17114325175) (lf 17114325175)) (lf 1810593) (lf 3244399)))) (node (node (node (node (lf 873778601320824964) (lf 3277179) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 3020201989) (lf 9371909859828724056118) (lf 3020201989) (lf 3020201989)) (node (lf 1450145) (lf 1126034055449444372) (lf 1450145) (lf 1450145)) (lf 16980517037)) (node (node (lf 24740957921293) (lf 8043492064049366286352) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879686309) (lf 9529729038) (lf 11879686309) (lf 11879686309)) (node (lf 122609439695047) (lf 137450094542886) (lf 122609439695047) (lf 122609439695047)) (lf 16309215415)) (node (node (lf 12013723795) (lf 7895990173451506008088) (lf 12013723795) (lf 12013723795)) (node (lf 93091568025198314593337364) (lf 16375881844) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 12617996333166656897046) (lf 3252619)) (node (node (lf 87421711769739) (lf 7379481341585722294300) (lf 87421711769739) (lf 87421711769739)) (node (lf 16845889723) (lf 7748542315054057996300) (lf 16845889723) (lf 16845889723)) (lf 8389369885) (lf 3359031))) (node (node (node (lf 10134610055) (lf 878300893584719896) (lf 10134610055) (lf 10134610055)) (node (lf 96218610196615) (lf 9372081008709192351820) (lf 96218610196615) (lf 96218610196615)) (node (lf 963883583378350274) (lf 7748524306153106620438) (lf 963883583378350274) (lf 963883583378350274)) (lf 140203907735727)) (node (node (lf 7526974222789667537028) (lf 6420169582758764707864) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16040583343) (lf 738678859641421846) (lf 16040583343) (lf 16040583343)) (node (lf 5436448841) (lf 130855172161606) (lf 5436448841) (lf 5436448841)) (lf 69827377979483)) (node (node (lf 1237015) (lf 7822239225953552613400) (lf 1237015) (lf 1237015)) (node (lf 31339772796951) (lf 1157555960211685458) (lf 31339772796951) (lf 31339772796951)) (lf 5973385289) (lf 3244303)) (node (node (lf 8043618171440365453450) (lf 7379454321087469649950) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8389107757) (lf 7305586271203111387150) (lf 8389107757) (lf 8389107757)) (lf 8523604055) (lf 3539273))) (node (node (node (lf 9740205152083120300036) (lf 1144021519816441908) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 101716168335497) (lf 1157503178686709768) (lf 101716168335497) (lf 101716168335497)) (node (lf 181425459003467) (lf 7453376403172240179226) (lf 181425459003467) (lf 181425459003467)) (lf 16846332147)) (node (node (lf 113809185431687) (lf 7822131139562495524888) (lf 113809185431687) (lf 113809185431687)) (node (lf 11879702673) (lf 1157559254988521498) (lf 11879702673) (lf 11879702673)) (node (lf 1728595) (lf 9224317901636362715206) (lf 1728595) (lf 1728595)) (lf 114852675792889672658288700)) (node (node (lf 118208171532423) (lf 7896107267041817853976) (lf 118208171532423) (lf 118208171532423)) (node (lf 12819292311) (lf 8781388844198808289288) (lf 12819292311) (lf 12819292311)) (lf 67626341195851) (lf 3244315)) (node (node (lf 17044242358287) (lf 9150566932148176764958) (lf 17044242358287) (lf 17044242358287)) (node (lf 8523341883) (lf 130851414065166) (lf 8523341883) (lf 8523341883)) (lf 761937) (lf 3424597))) (node (node (node (lf 7379382255801213173892) (lf 7379382255796850196496) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11678351498) (lf 141296639574028) (lf 11678351498) (lf 11678351498)) (node (lf 121509793849485) (lf 115459727441956) (lf 121509793849485) (lf 121509793849485)) (lf 68727329169461)) (node (node (lf 44531361882121) (lf 8043537104443686584344) (lf 44531361882121) (lf 44531361882121)) (node (lf 133602945179827) (lf 1157555957258895398) (lf 133602945179827) (lf 133602945179827)) (lf 102762974726248130400632852) (lf 17114718431)) (node (node (lf 119309428007049) (lf 9371909843336049639448) (lf 119309428007049) (lf 119309428007049)) (node (lf 16711622837) (lf 909804095509004300) (lf 16711622837) (lf 16711622837)) (lf 138003407790235) (lf 3309863)) (node (node (lf 8191210140627843072142) (lf 9372080988917983051816) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 516145) (lf 1071946878649925652) (lf 516145) (lf 516145)) (lf 2105553) (lf 3375473)))) (node (node (node (node (lf 2483101701) (lf 3416479) (lf 2483101701) (lf 2483101701)) (node (lf 99517145063557) (lf 8043681238323460374586) (lf 99517145063557) (lf 99517145063557)) (node (lf 1630403) (lf 7453223278585886048278) (lf 1630403) (lf 1630403)) (lf 16913399980)) (node (node (lf 42334217805837) (lf 8043564121643404345360) (lf 42334217805837) (lf 42334217805837)) (node (lf 12684992653) (lf 945844441963970574) (lf 12684992653) (lf 12684992653)) (node (lf 131405532717199) (lf 130853829984306) (lf 131405532717199) (lf 131405532717199)) (lf 136355683942582)) (node (node (lf 14161436819) (lf 9371729699350954491928) (lf 14161436819) (lf 14161436819)) (node (lf 103915996995749) (lf 945864784204152902) (lf 103915996995749) (lf 103915996995749)) (lf 14564384919) (lf 3318163)) (node (node (lf 120407060603027) (lf 7527109337371195686940) (lf 120407060603027) (lf 120407060603027)) (node (lf 138001260109979) (lf 9224317869750525509644) (lf 138001260109979) (lf 138001260109979)) (lf 14832853149) (lf 3408193))) (node (node (node (lf 13355901063) (lf 927848736091652124) (lf 13355901063) (lf 13355901063)) (node (lf 95668787273862) (lf 9372081009808703979598) (lf 95668787273862) (lf 95668787273862)) (node (lf 1646665) (lf 7453223280784909303834) (lf 1646665) (lf 1646665)) (lf 139654084812974)) (node (node (lf 7527046286980976582788) (lf 7379400274593406222360) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 131403384938639) (lf 1157533965952270358) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436416017) (lf 130855440597066) (lf 5436416017) (lf 5436416017)) (lf 1702428837122097210)) (node (node (lf 1252030385236410391) (lf 9297978751853001097240) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 93694038668630720082395158) (lf 7305541231908302716936) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 14564384981) (lf 3490065)) (node (node (lf 85835946946058649289785356) (lf 8043555122140730982430) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12685107357) (lf 7748371179367729233934) (lf 12685107357) (lf 12685107357)) (lf 14967070935) (lf 3293515))) (node (node (node (lf 110511187370119) (lf 1135020368882270286) (lf 110511187370119) (lf 110511187370119)) (node (lf 101716168319113) (lf 725164211529007112) (lf 101716168319113) (lf 101716168319113)) (node (lf 120410282221707) (lf 7305658340891777351716) (lf 120410282221707) (lf 120410282221707)) (lf 1990867)) (node (node (lf 113811198828687) (lf 9150296712871999160344) (lf 113811198828687) (lf 113811198828687)) (node (lf 11879653521) (lf 11007172644) (lf 11879653521) (lf 11879653521)) (node (lf 185823505596499) (lf 9224317903835385970762) (lf 185823505596499) (lf 185823505596499)) (lf 16980598973)) (node (node (lf 7896026205551489900690) (lf 9298059816646293913624) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 3825655861) (lf 111059801817096) (lf 3825655861) (lf 3825655861)) (lf 67626072694811) (lf 3391773)) (node (node (lf 86441664369572614550798358) (lf 9372080983420424912926) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8523341871) (lf 9003083042754686468110) (lf 8523341871) (lf 8523341871)) (lf 1827037) (lf 3318163))) (node (node (node (lf 10403029131) (lf 6198808649475800924176) (lf 10403029131) (lf 10403029131)) (node (lf 11068316686594672459788) (lf 10805673996) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 990906280989769868) (lf 9002902910864219226148) (lf 990906280989769868) (lf 990906280989769868)) (lf 136905641074869)) (node (node (lf 82209907429036952849055752) (lf 9371702677753190219800) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1089973376620331187) (lf 11946696754) (lf 1089973376620331187) (lf 1089973376620331187)) (lf 1098999269854716114) (lf 1056895)) (node (node (lf 7969822190145161576584) (lf 6346391615862070296604) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 9150418326558640242840) (lf 6125057699778824273932) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 9224371956933029609626) (lf 3391789)) (node (node (lf 270361) (lf 9372080991117006307372) (lf 270361) (lf 270361)) (node (lf 1564861) (lf 1125997771565187092) (lf 1564861) (lf 1564861)) (lf 1982658) (lf 3482023))))))
set_option maxRecDepth 524288 in
private def p24825 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7410080f501e60124023818303ae08b46c181ef118a22cc00c88cb1b2e36846d2c3c91b4708a45f74da1840a073c20e85a90b560b6c46988e1118e0ecc3e34d9f8a5e15342a388df11ae0d8c33885911ac91f1e2ca8785850611bc3c287eb0f8d36761fe87831b371e746ccc829104d365e00e801f0dfa1c1c384870b11c6238446f83b30cde0d8c18c87930e4a1e7c1fe83d707b6063409f87551b2b204c3a34d938dfa1c1c384870b11c6238446f83df1b230ecc1b18d8b8cde362a0f7c045008e060c1168d83026e030410181ef03e20fc41ff85df0b9e073c45b4d89921e031c4a94c89991215746434315874e0d7c17483fd1b120c526c7c91f018e25ba6c6c90b018e24d2460c909018e249245bc8b7018e23026c5c31907fa36263c9881f0f3d359638184fb0faa35063928b6f900e1a9a3e6c1930f9a1d5e401875695c30d8c3b1424d95c22b7c20e422d845a075c0c181370096011c02480c1003a006c00f80451aca35042008d6b1b1223145b6824d16dd362620981371ae535066b2822d03ae04dc0238049003a006c00f80451a8235dc4628b6d04a22dba0bcc13702f1361e30488de9b0b08a45b64d83826e35da3b0c3b10ec12bbe5768aef0839360610389b90be610726bfc65d0bfd35ce1bc8b9e9a83060c060820303de060c6a081891ae50cae10e83c306551d8617483d10ec20c526bec3c31af70b6c20e4d77840e05e26b9c405018207c41f885e10b8a173c4dc8919018e25a26b5c20303dd350620280c103e20f9c1f885e10b9e26e467bc945018e24325cfc9b71737153c0bd49b5936a0de44674b71803a2fe24f9c8fd16e227ca5ccc6f50c7d27064e08b7111912e5e04080b5051a2fba5bbcd410e8d2dc6103854f02fd26e6103817e8f2b1cd440987b8867b1eec3e6422d83ae35941168049008e007400d833d16e108b6116827f802a358a138cced0f7108b6024804703ae35941388661045a031c3ca801b04fe17fa3cac4590e361ee41c08713060a1d1c19a813e845b1984116427f88422e32116c22d066a0c141c08cf684e3359402481d7026e007400d855104e2157c2b0879516ee08ac060801b008a006413f84210a26005c2408043093226e41518d6a96f7200c39b49b99ae62e6a13fcd73172d09c62a88d650092011c0eb818301e60804060801d00362e642ae8795173e004c13882a316f61e54332839d0da2358434c86f109de2e6a138c137003a006c00f822d066a09fc6b08391073a09c41378a8903de26e25cfc01b003a1e540248047045604dc0228019173e0e746b88d6105420cd41164b9f9ae62e7a5ccc01d00362e645bbc08f16ed2e6600d8b991aee0a846b84b99973235e62108d629aef075c6bb80491ad535de00e801b09022ddc6bac08f0a271084233450f8a26143c2ee4d738846197c00b80430a4213ba6b8c39d04f535be356869e9adb1bc43514d6b81a21cdc38b8773045d10de20f84368ddf1bfc2dd86ee99ef33dc0c947838dfe1bba3b1c7010b2e0ff40e3879f0bb3207c3af433987fa1ff43ff87a284ff0ed413f877f0f061c94394879f0ec6176419c433d86760cf26b2c1bb003203b46b2471b83261d6438d87bd08b135a640f87f89acf1f3440ac8031029359614a8081016933de67b87548e97020414680b4867b04fc3a5871b0eea08c219cc339067a0ff26b1c6610bfd3586330830496f31d8c394878305051e5608f8b788ec31e4c3ca87250e4e1e7c3b083fd0bb317640e3422d845a04fc3ba8d5f8fe21d2a56ec65f15b935763ef87ae9ab700846accd39000234343ab471d80021c7c38e47238e461de26abc779085a355639187b09aa7075c0c980d10eaa354640987349a37346c1194d4f8e1a1c2c305860d087e0914214822f0f5e1f7c3bb4d4d8852352e3d487130f7211626a4c1d502c9351e6a1842c9a8b10b426f8d438f52350640987ca8f77200c3dd4ac98e121c1c564865d0d9534fe3008ae09a7b140c50a4d3b8cca17fa695c70d0e1234aa3a1c8110e8534e60de81909a6f0c1c6994d358cde19b4699c2ef1a461372698c7df0fa134be135861e9a5b1fc43e74d2b851e187a564c65d159217b42f28d298af6349e21085fe9a4b137c1788d238fa21f7c3c74d21854608ca68fc8130f112b763858707082a101c34d869d0a4a0d6a564c7090e0e198c366839d0e1a2b2430f828f15ba34543008b089a3b06f401081349593198c2b887090e0e1b341ce8ac89a371dc4389878905e134660958ab4966317cc2f68508959315445644ae785da1e24389877104612b2638687091592187c1478ae71a2a1804598476d90221db2564c3810e1a1c2456484690c3934563858709082a103c19486829593115c3dd87bd0e2e1c6c3c587590e1a1c2c3848415081e187c147829506521a0c68a8ac90c022b5a68ac1911a2a2ad45558d17861e0bba68ac1bd150e344e18882ee8e632044398478d8fe21e32688c4571a1f00043dd8d0d90061c52685c05d02213426080802f00fa0392683c07d1a053416385870906461a0a3dfc7df0f7d340e01d80169a03121c67fc459085a33cc3dc4cfd8e161c1c290869a99f709141174cf98e1a1c2c3054cf78e261dc41174cf580fa00bc00b4cf390261ea2678c69b06a214b2677c42b087e182a676c8130ee133ae243842c99d31c3438382b30c7d) (q (ReplayFast.packedGroup 6 0x25741b08d610dd6209c396879d100a0ff435383a90cd20cac48144f98a92150c4aa822d12ad0eae2d986ff098e256c31586ed070b209c39687f70c910cde0e58b7285ef13143e284f9095907a60df81a707fe080c17b85df03d2073a17bc04707a2069c1f883ed07ea012c6c481bf040604dc060801903e206540cb88b70c120726350869d0bfa197c00b84330a5906fe0d383f507e20fb41f38407079e0f4410181ef0096011c02480f30402007400d81c911da22d447f88eb11d2239437f83ab018e06fc478875d0ebe173c262872d0e4a1e643cf83fd06c20cdc47d83850a9a1af435c85fb11ee167447e41c9834e0fd41f683e7080e0ffc1e783d1040607bc09b804b008e03cc10080c1003a006c0e4867d0ec2173c17b81f08ec30fd41f883ed07ce0f3c3b0467d917e25844a189310dfe0eac0df875d0ebe1cb439287990f3e0ff41b0833712ba0e1435a86bd0d7225644af867d0b3a1b9217bc2f7116f150449542f7898a03b400e801b003217ec45b82f702360cb430486550d3922de262808d094e182421786a08ec308046c68d891b1e33dc45b86ff075606fc3af87250f3e0ff41b0860912d6031c48d41c9834e0fd41f883ed07ce101c1e88203026e012c02380f3040203b4060801d0036007c00c81c91046173c262876303e21504217852d0bf604743b0482390462582495c54d0d411f1620f8431002d1d8e30486a08ec30bdc03f8b7285ef06dc2cd80b716e507261008d8d19ee22dc460835f0ec1069e1e88203026e012c023804901e6030400e801b003e00646b581f70bca172c2e785d1034e06540cb819903920f1420e82f711fe23c406388e505b223e4314863d180d0bde1e2841d026e0b546c487630c121f1417b869a8ec70f146b0825d0651072610081c91066239c47f88f111d6005c37f80c7062a2394474823b07620d6a0e4c763040207246c487c711770ec43ea41c9840218240e482d5118233dc18a8d8d07621f161ad82390d3617f400b43b18cc20c0a0e4c41d03922dca0d3c1370182080c0fb85d10b9617142f285df0b5a0f440f78047009203d4100801d0036069c1d888b511fe23dc47a86ff0b1a08b40e088f30eba1d7c39687250fba1f8c2ee850f0a6a158c47d86b50d7a1adc33f88eb11fa0eec37247638dfe22e430489608763007c00d801d01e6011c09b81ef07a2069c1d880c11ad6080c0fb85e51afa1d5604582788b0b01fc05a43b18182080c0fb85cf0bca08041dd841d05b60b5445b83b1076a2de40df43b19202031c48241a7826e030410181f70ba2172c2e285ad07a207bc0258047009203cc07a8201003a006c00f801916da22e40d388e7116a23ec47b88f5076216120d3c04707a204dc060820303ee174400c801f0036007407a80f30092012c0f78b6d1172172c2e285e50b5a35ac10080ed034e1f14008811b0ec61d5245cc6ff0e0625ea3b1c1370faa09ea3aac7551af60e9445c83cb0ec60c544a0893d117624fc1eb8ae08ec722f44a5892f129e25341b183db0ec51d560088754917324ac45c8929125a16162c681bf0a6a16123e2c019003e006c00e80ed018204dc6b5820303ee17940d385c50f892db609b80c1040607dc2e885cb0b8a17942ef85ad04022db447388b511fe23dc47a83b1037e1bfc2c6875d0ebe08b4396872511e61f743f1850f0ac61ad435e86b711d623f41e0867b8cf61b925b6c0c1040607dc2e885cf0b8a17946b5820101da069c3e2811b0c1236244b087d510471bfc3e347d5846a0d6a3e3c93112460c544a147c5836e01fc6c28b6d05b60a6c20e41a78406069c3aa82db077a10723aac0b51b090f461018137018201141e8840103ee17840bd47479a3e1d1a389c6a90b6f1c9c40445858bba1d7c40f87e287a3080c0bc422d8b0e0f420f7c1370096011c02480f301ea0804060801d003e060c0eb822d03de100420484131ad616dc45988c506e60db41bd88cb119a237c3818315031a1d5438987470282073c26cc5850b3e169446d88d707a316bc26c431587a20c522dbc413026e01146b943f98e060c646a0879283df08b40eb8183008e012407980f5003a006c00f80451b0607bc45988c5040a1f1c1ff83f9039e16942d485ab11ae234c4708bef043a231c1db878489f3181c31f44f5840a16a405981d087f31f1c1ff81d7008e011400d801d040203d40798183045a360c0f788b3040a232c0e785850b3e16942d485ab11b60fe446b446b8f0a234a1fcc8d311c20fe438086770b6e1aec36b882110461c9c39487d70f8a13e42ae846a89b314c426c85dd09ea1e963f1881f0fa916de1e788cf031a0f8c1f48755119a238c389835f0dfe1d1c1fe81410f4a14c42db87e98e561fa42ee4dad87ca36b446743f98b1e1f1c1e781ef008a006c10080f5008e012c0eb822d1b0604dc1fc83a7119e06341f483e50eaa238c4e08713018e1d1c0a085310b6e17743f087e30e5a1c9441387c30dd611ac2b0871a9b5b0f3c1f583f3119a238c6cbc6ff06291f1e0eb8047008a007c00d80f501e601240c1822d1b0607bc4598205118a365c1e281cf0b5216ac6d088d311c2231c1db87c68f0b163c3c24dab814e005c12a8da69b5317842534da78862010a3c0c7090e16238446f8591076e19b429c84fb05061f5c40587809b430f1416d821d0499365e022801f0036) (ReplayFast.packedGroup 6 0x8142d281cf03a601fc1af81b8870b07740618137040203040da88350f3a245c09e81a7074a245429883850dfa1c24385891d123619b42c883cf8bba1e9427d4385898a0b8448c822d0e06182448d4319878a0814100883106320b542d683850be615042a683ce870b20c42d6838511aa10bc30488b705aa0f1410283cf883a0fcc3504385906216b446683cf0dfa1c1c38688e311ba16ec1ed8629070a1e0a1e7c8310b5a0b541e28205083a0f3c1f983e511c6233c2dd85630c12237c33d88d70a72136423588db0b3e1522235c6ff0b0e1af42ee846b0dd519ee1e282050b4a073c0e9807f0cf607242df81b88cf713942804563878a081416a841d07e620c42d6876289b316ec37f84cb09a2234c46e858f0c5217743c1846b9b321f8218cc831040203b406081b5063217842f485f30a8215342a388d911be235c381822d11b613a423584d9047308e40d1846103351366274883109b21a82235c4e911ae20c41e28205083a35f44638563034a068c46783d1075211aa2b1c20503a2066c0418dab017113a61e28205033e073a26cc4c509d2068c26c44e9898a0f1410281d10336020c26cc7c50df212b218cc4c510621e7446c83190c12237c38183a511ae08b446d82e1080e1e046d088c6874b0f1410285a5039e074c03f835f04731f1400b823900850d7e08e850086331e7430488b709b10b86102856282830064022801f003a03d407980470096065c376817903de04dc10080c10282076c0ee80c505c20b54377852f0be615042a685470faa06fc18c85ad0c5600543cc431985aa081418c893912ea25c41af87030ce20c541fc8947074a19ea18cc2d5040a04f449e89370e060d8c18c8671045a10746b2893b0b1e13a449941bf826e20ec4b385ad037d1f5609b88370fed1bbe16a813710461bbc2628609085e209c1f582350b5a0b0c2fe863b0d3510be2e3842f0faa22ee211852c904f0814413893912ea1c0c18a8947077e0f9445b841c904f04f449e8319104e22de38386a0904f081420e83f307ca250449781e91276158e2cf856286330d8c38183a5079a0ff449f879f0cde1c943c983188ddf0b54102883b0b5a24d41af88270c1225ac3818315128a0efc20e87090dde25b2413c3f307ca25bc6cb8944904704dc41b89250faa1fde494813d124216b61f585ac8fab171c217852d0e93197c2ff42e1818604dc10080c1036a242426282e10a5e17a42a0854d0a8e245c48d89150e060d8c338822d1aca24642c7891108b611fc05380b307a208a417bc19f18790b8626280c303ba076c100860912361c0c1b1879d122e04f40d382f705c21c2448e86ef8766362a170c20505c217ea17bc59f0b4a2464116891485c314d41b187030b82173448c891f03d2243431582db12020ebc1fe87130f4107a61b1870305ed050600c8045003e007407a80f3008e012c0cb86ed02f204dc100883111960b8415082d51b5a16b44668d870dda08140cb804701e6080400e801f0e060d8c18a81e9119e03441df8737083a1c5c384874911c205041d9866f0a6a0fe22d6cd630fa907a61b18703040a0c5446783bf083a1c1c384870d11c6238446e83db076618a40f486ee85c3232c1028137040203040da89c105c214bc2f485410a9a151c6cf88d911be235c470870306c619c411683cd1aca236c0e7858f033e068c1e888d285c3232c6c984c5040a1e7446c84d90c12237c38182e089b31e7446c860911be1c0c26c84f5898a08142fd85cd0d410f7e27a88d285c30b8426c85fa85c30d8c38185ad0b82173446d88e307be0b8431588cf05ef0e9c35e82f68c5708141df83e308390b861ef83630e060b6c17088c711ba0ebc3158d9c8f3b1314217844c82f308140bc479987d622ea0cdc19b0af51d86381870511f6180c47c475d826e2e6a376c01d0036007c00c8b7301da2e5a33ec0c7018a232233dc3e50839181e32b85fe8b671ea421545638b8217ea1ebc5470a0506d61eb81c0836706d400881b28a9316fc2fd450f8bca179c20e44f98b4211fa274c5c1098a101c202859b08b617ec22384a687af031c06289c087a3132c3e285c108b6129a1d5c3f307ca0fac41141c191aa030c48941bf827a24d20d3c8cd0186242a0cdc4e909d6198c2bf419783de04dc0258047009203cc07a82010182007400d801f008a006410183d103360d742008d6b03ee16b42e285cb0b9e17440d38199032a065c0df88ff11ee23ac37f83d70d7a07041b588e7074e0bde37581e99b360ff20e0c8ff0dfe23a418a88e706ee1a820dfc41108020804060837306da0dec41188b9037e07a40e0801683d3178c2f0841f0899070611b82c30c0e18f20dfc2011182363418a8cf6834f04dc0608203080207dc2e885cb0b8a177c2d68415081208040d388b511fe23dc47a86ff0b1a08b40e088f30eba1d7c39687250fba1f8c2ee850f0a6a158c47d86b50d6e19ec47e41a7826e0304101840103ee17442e5836d06f61a820cdc3d1040604dc0258047009203040228019034e0fb41f881bf033623b441988e5018e23c42e781f1032a065c3e28017047a010a0cdc1bf034e0fd41f883ed07ce101c1e783d1040604dc025804701e603d410080c1003a006c00f801903d2173c0f88195032e066c17b89611286243c498882312b21bfc35e85b3066e0eac2fd852f09f2))) (q (ReplayFast.packedGroup 6 0x1aac2ed853d0c9625043fd81810e4e01143bd8248870b1c24383870b143619ac50e432b8e0e1c3450c82cf0e16286c1b387090c3a187c37e85f708361064404880d0e4e1ca43fd877d0c9609242608045114602bc0894239847233e2170c6670bfd08e638687090c3e1c1c3858a1b143a216420a835f0bfe199c1958a090cde1c34384861f08321054695829505c22a1c0308239007209a21afc6590bfd01ae0358016862b165c1dc81c485fb176440342f78be6106c20a817d00620602170c70710b217b420d8415081e0bf418a808b002e2ad40e9899d05c22bac19982f685fb2a1c383835d05fa26721aec5ed0836103c0e9433783a6267217ec2fd0e0e17cc20d8415081e046c08a832d02fa2ad4504812312810bf617e8ad6862b2b5c54387070bda103c20d81d1133a0bf60de8ab485ef28241868b0907360bf2170c7070be6106c20a8b31005228540c08125128108e655187070bee106c20c8a6f022203bc451422d881e101c56483a2844319941cf811b060907be5948487167507a632d8d0483bb02140dc41db89be06fe00087cf0fe21c620d3c8110e5d068e3bc8d550855068619d8d1a833700fc02541978ab613720bcc70d0e1218720a0c2db043a09a207ac0f5075a0ea44ca40f593220edc4d340a78e0614d42d785dc8097107c21e4049898a1f142264047880e17940fa40438096011c02480f301ea0804060801d003e011400c81ef032e1bb40a0835d082a05e402188c511da030c0ed81dd018a23944788761098a066c47982390a5e17a42a0854d11ea23ec09e822d11d223dc1b588e70ce235942c788ef08b611fc05980a704420bdc1e8419b898a20cc20a8205026e16942a385fb05c217342e388f711fe23d409e88e906e20dac47d88e703d223ac1c2819d0341010e0bc835d026e0804060837306da0dec0cd81a703b6077406281a3107224c44a9892312ba04f438189570f8e010c0ce81a112aa14e433883f90766257c2d581be834316940df419d8342067400b41bf88120c620d1c37b06da0dcc1ae8137034606fc18a833706be24a44ba85390ce20fe41d78907074e09ac4a343378a8210ba18ac37b06da0dcc1ae8925126a25ac4b287030a7219c418a83f9128a0ebc1358904837f142c09e835f126a248449e85390ce2359426287030b1e0e9449985c108b612ac31d86a083470dec1b68373026e151c0df8337085e24e449489750e060c540d18946866f0dec1b68373124a24d44b58703062a068c4a241bf8a8e16941bd836d06e61054102813d126a248449e84c505c217ec49d85cd128207a40d1892e834f0dec1b683730402232c46688df0e060c544da8373034709ac6d1419b86da05e433e81a70382066c061813d121e245c2a0879c833705e433e81c106da069c1bd8373082a10241ae820111a2232c46f8703062a26d40cd88d70a7219c41fc83af118e068c2a088d9045a359446d858f034a0f7a0d1c4c50f3a0b8446c822d11b5066e33e81c106da0dec20a85a50a8e1e7427a4179840a04dc1bc836f033605e44f3813d13e215140bd419b86f2081409b8b9e82f308143ae41418dda065c0258047009203cc07a820101da030400e801b003e011400c814102f2231447680c303b6031447288f1037e066c53b8aab053a08920cdc3c51066081409b8761066e23cc11c85e10bd2150447a813d045a23a447b83eb09d21074169819b0346005c1c2c23b1b4d066e102819b03a2118422d80b8866f0f1426282050b4a151c2fd85c711ea04f447483eb083a0b4c1128bee837f04dc47381bf0dfa1c2438589f31b2223ea0dfc8e711da13144198205026e1d840df88f3047214bc2f085410a9a23d447d813d045a0d8c33888e911ee35941f585910b1e23f447783cd08b6107425582ab0bfe19841ad423991e61314170879d11ee08b447a41bf91da151c47684c5040a16942fd85c711ea04f447483eb1b4a10741698da282831bb4102819703de04dc025804701e603d410080ed0182007400d801f008a00640bc81411072234406181db03ba0314487895305aa06fc1e28ab1083a08e41f983e507d614bc2f48961128624c409e89570a7e2554235895909d20cdc0d18017008710d411b8042866f17a41e28319840a073a11cc3c505aa081420e83f307ca0fac4b08943126204f44ab85c70472257419b89550a7211ac4ac831905c10cde1e282050b4a17ec0e781d3098601fc1c280b88473250c102823912aa2f9c19b85fb0633130c4a8831912060e1610e8bee86330ea43c24239878a08142d2867f039e0cb408d8d60837f0b541028923075606fc20e86fd0e121c2c4af8d9112b906fe1df83c9079a257c38087c70f3206d6008827882830064022801f0036007407a80f3008e012c0cb86ed02f2081409b8141078a0c640df85e10bd217cc2a0854d0a8e06d416a841d07e60fac35041b5818604dc10080c1036a20d448b891b122a04f438181a7045a24642748238837f03140ee81db04020e1455881be86bf24dc09e8970837f0b541e28205026e10741f983e507d6182445c81bf085e25bc4a2893512d60d8433d89650a7211ac4b4859f0b7e17ec26589630b1e177438987e4837f0f1410282d5083a0fcc1f283eb0c1222e40df84c505c20d7c1d2897512ee251c4b889730a7211aa1d2c13d126e08b449d435f878a) (q (ReplayFast.packedGroup 6 0x103c0b680170056009c19481950cbe33f427a41958e161c242f985ed01a61404344416d8e0e1c3420385e5083605b402e835903e6060c3858a4d029225e41b4853d03fe02443848a4f0dfa03e408e89b101a6165c1dc8669038a0bf4353416d8e0e1c340a489790e161a7432a865f01a71c24383870d149e1c2c52685f30bda1054207832d0a06034a0aac9b10b2e048c2ec842f02d5054e20d807d0b5503e62f6841b081e06540e7405d80b61c34383886d0e1603e402e8081002e05b44ee815302aa1a820b6c7070e1a017407c805b10da020400b814912f205b4334870b149a0da429e86fd1a821c24383870d149e103c02e80f900b621b40408017022a17b420d81cf13620ee42cb814912f205b4334811903fe024437e85e50ebe20740e286d7030e1ad42be8a4882db1c24383870d149e1c2c52685f30bda106c20a840f022e046408a832d0a06073c5068a4107a219bc55a405d81f2016c383870d029225e443685e508361054207840700ba020400b828105ea07a40b6832c83d3105420381e90caa0d6c1ef42f58e1a1c2c3848707141a0bd438487070e1a293c3858a4d0cde17b420d840f076d0a06383870d029225e402e808100b621b407c80170e12293c3858a4d0bda106c2078281141a19bc17c83b7956a1364091811b039e26c217cc14900ba1c1c38689790102016c43680f9002e0a0416542f58caa1a0a140c70d0e0e179420d8415081e101c194816d85ea046c03481f30272277207cc70d0e16106420a802b004e09a430640d58a120ccc069ca4109ca283202ec05b0e0e1c340a4897910da1c2c526808101a60174015828d01f2005c3bf881f01a9034e069870d0e1603ee224860a81f3024438687070e12293c105828d13fa0edc14040d5900e0da429e86fd082a103c35585ff045219a417c832c81a7016c383870b0e1a29340a4897906d214f40ff8709149e21b437e85f30bda1054207808101a60114013816d002e1d4c395880f0d5619a4336866f14822834281811f0659034e04087070e1a1794203841b01aa07dc4ee8a8f157e2aec2fb84190222034c45782a1018a353a06acabb157e035415080f900ba00ac14682b9044a2b0c122822f0ee61c5c3f7862e81f3030402d87070e161c34526814912f20da429e81ff01220114013810102da22bc03a80770ea2091421f8727045e1cf43bb80fb0e3e12d43d7842881ab01f4383870d140a034c06087070e161c34526814912f20da429e81ff01220114080816d115e1d4416387270e7a03e2069c05d051a09da02eca5d15761c343838419082a09a455c824713e9016e383870d10da002c219805b007600dc06a80d7147a190c02e8abf1586121c5608277015e118a02ec7070e1a10cc0a4897900b6034c4ee80d7147a16f406a8a0507ba00e401b80c10e1629341b4853d03fe02443848a4f0dfa17b420d8415081e101c09c80690d520d6c40288070e5a1c943b4875f03c2060c0e789b10b2e06142ec8a2f02460bcc506405b8e161c342fb841b0832044402e805b0c2510ce386870b086a10cc030860a886733e4383870d029225e445784330dd717cc33fc5f7089908de38687070832101c11b867b8c7a0b0a219c00d0016000c38687070e16179420d8407007e00ec0fb89dd0866182c52287c5027628f40628a8e886b1c34385860c88671c3438385f70836106421a8035086628f40888a33115e01440628a5682930bdc22e867b0e0e1c2c0a581490d4119ee22f870d0e0e21b4040801688bf17cc20d8415004e060222ec41b082a17cc0be41d18e1a1c1c2fb85ed08361064207847f08be0224046845d1492043c0e88047147a22bc4d889dd018a061c54845d98772071a26ccb0915f210542038ac506b613622ddc8290ed116de0b7842f038d16b626d8d2305d916ae03f80468ac71e341764549822622ba297c5dd0d5616dc3f244f58e1a1c2c2fb85f3089a182a272c66f1a31138e386870b04b6183226cc33b00d10b2e38587090be617b434186890cb21402141c2cb076e0a0c3258d690efd12f640486aa88d71bf45b744618bee106c20c8071022510f6386870b04a21832217c75f103e1d3a1fdc7290ff90fe6386870b0c1a01cc30543df8e161c1c34e43db8ffe1ed21e8c12b024a26621e6c6610d390ebe38987fa8757016c00b43a98e1a1c2c10e8612874f17cc20d841502fa0bdc08b8016874b148c0b0439f8d5619a428443858be6106c20a818081670b4426080fe80d31c1c3858a1b0be617b403480b30a72140450a43378ac22cb2195c2d10982192a059c0690e1a1c2430e861f0e0e17b420d840f06560cdc4ce80b303a50cde383870b14361c3450c8709143a1bf42f9841b082a165c1dc86d904de20741fd836706d21c944f489410ff206043258073097a284a195c7070e16286c3848a1d0be617b4334866d1a7909be1dc85970d561b644038239903e2072034c70d0e12187430f87070e16286c50c8a1d0dfa17b420d840f047227a41b382cf070a01a4355880710121c94393881d0ff6192c2eb84c10db2228c1dc80af066d01a6195820b0e1a1c2430f87070e16286c42c85f30bda106c20a85350a7214ec29e8a17142a284c4a084e509c6060417b850900d2005c68a826f06090cae1c287070e1a286411c89e9059e1c2c50d83670dfa17cc20d84150656) (ReplayFast.packedGroup 6 0xee42cb870b149a17cc20d841500d2060c079804501b2290407bc0d30a7207f41b4812502de10bc0e140d980d21c3438380d9149215cc2f985ed0a0103ce533870d0e0e01a40c1870b149a1064203840f082a011c09b8d8112f20da429e8709149e0ee42cb81fd0dfa05a40e1875f0e4a201c35440d980d2023402381370e121c1c3868a4f077206ec436870b149a1bf42f985e50836106420a840f080e154407985d30baa16c42da85af147a277452281f70182036406f849b115e281429682c7023a197c0db84ed01ee0b9c0a38d8112f20da4354869d100e0bcc3928a0d0f2619bc0918316828f011c09b81fd0e0e1c2c3868a4d0dfa17cc2f6841b082a011407e817d0a121cf44bc86690e4e0da425e40f78e1a1c1c07985af148a011c09b85f30bca16c451e8407083616d44ee81f7093614b403480df0cbe21b42a8811d09da02342f68277051e345428440f38aa201a404681bb0e121c1c3868a4f01e628bc0db86bb023603da079c069073601a40c18147008e04dc02d870d0e0e17cc20d841502fa29dc0798978828f011c09b870d0e0e17cc20d8415081e05f44bc8123141a34ac19440f780d2060c22787090e0e1c3452783b90b2e1c2c52686fd082a103c2b287dd0e5a206c36b86690cde0cb450640f38e0e1c2c3868a4d06d214f43848a4f0772165c0fe805b0dfa17dc20d841903861d7c392874f0fc605bc2ee804501ee1522078c047026e1172034c7070e1a011c09b841b0be6105403480d382fa25e2034c7070e1a101c2f28047026e106c0f989dd10da01a2054c4e10a0101a609d8139148a01a434b85fe80cf00bc033406d811e005a033c087002d011e023872500da19a4386870700ce029e5988a4080db1c3438380470e4a20743848a4f0772165c37e86d880cf1c1c386881d0e12293c1dc85970e16293437e866d0db1011e383870d03fa1c2c52686fd0be617b43a78807008e25e429e836902d604941cf8a40808f17cc20d8415008e05f202ec6550d01011e02d87070e161c342fb841b0832011c457811300da01bc30940478e0e1c2c3868a4d0152291402e8a0d01a6019c1b3804713e9019e383870d00ba28340548a450e0e1c3437e88070e16293429a85f308361054207818100ce00a4053833280cf1054383870b0e1a293429a886d0dfa103c03383a7065a029e33486a680cf016c0e88178808f106c20a85f30302011417b87070e161c3452685350fc61cec3848a4f0b2e07f443686fd00e6019c51984bf0bba029c07e85b9149203044ee8147008e06a400b40d38e1a1c1c43685f30836105420782cd05920b1c4fa89fd140a087413681810652019c1d340a98e0e1c343cf8709149e0ee40fe870b149a1bf40a6814b02a2053c4ee806906c20f641fe87070e1a1c2c2f9841b082a060405480d3115e01b430940d38e1a1c1c43682cd05920b1c4fa89fd140a019c136801681531c34383806f00e622bc16689f480bb1e7c3b5874f0e121c1c3868a4f077207f402d870b149a1bf42fb841b08320d8c02e89790152174c29a853b148a28cc22e814d02a2277403483d907fa078c060810f115e034c38687070be610541fb82cd01e227d40f1807313ba05344dc40d38e0e1c343858a4d015214ec5198535148a174c3a7805d12f20d8c3cf876b0e12293c1dc81fd00b61bf453c814d02a2277403483d907fa078c16680f313ea01cc52940a98e0e1c343858a4d06c61c24527866f08d501761b181fd0a7a048c0b5405b8e121c1c3868a4f0e162934048814912f207fc29e8369032a283402e815500ba02a4383870d02a6277402d814912f207fc43685ed0836103c0e7818300fe06740698017145e206c0cf83d50e5a29243b485b503bd034e38487070e1a293c3858a4d032a283433783b30152016c43686fd00fe067400b8a2f033e29242c586bb0dad017638487070e1a293c3858a4d032a283433780a902a6277402d814912f20da429e809110da1bf409d8139148a01a402e86970d4e201c392875f050226c40f4807f002e047434180d2850307fc2cb81230bb107a62f6841b081e073a02ec05d0e161c1c1a783cc832b017420a840f087a0ccc0ca870b0e1219a432d86810152016c383870b0e1a29340a4897906d214f43848a4f10da1bf42f985ed0836103c280811f002e01fc0e7826f136107163ff877c833307fc2db419580ba1054207843d065105b608a80d580fe005a054c7070e1a05244bc8415081e00ac06a82cb06521c1c385870d149a05244bc802b01aa19a41b4853d0dfa10d435588090e4e1e84402872d0f2e0b2c0a989dd00ba08ac17380a900d204e41ec833e81ab1c24383870d149e1c2c52685f30bda105420780d482a7054c02d87070e1a21b40b68199002e00ac0a489790e12293c3858a4d0be617b420a840f032a03520ccc5e50836101c08b811b03e506560ca816d0cb619a402d87070e161c34526814912f20da429e87090dfa17cc2f685e50836101c0038027086a1aac34084f5100e202428087250e4e1d7c3d080a9060a06641d281f283331c1c386814912f207fc0488709149e060c0cc8315136102a602e87070e161c34526814912f20da40ff8709149e1bf41798235145e28141d683d307fa0b1c16288af015227f20cac16d0cb61c2c384868282db054c02d87070e1a05244bc886d082a)))) (q (q (ReplayFast.packedGroup 6 0xdc0bc41a990061fbc31a419f8466067638e877683330a8468d41958a2a05aa0bfc6c11ace137a0bcc11503ca05920b7c11503ca06e20b5c42d02ab00043d488130e21018e031811282a7204c2d94151806e0794075414f90261fb20a6cd570465052e285842c80bf1af435d805e8293051c51d86b91471051e38487071442289435b8a2281ff27e435c89fa818b031444b80c9113d031606280c7138503f60eb80d10002343439b40f9879202b2076c423037213bc2e581f68183135417181108167132c2cd85fa815b08140e9406f806e0382030c30f06262ff202fc40f082a17b42f9841b0e0e1c2443780b300be021c056806f12fa14240308ab11486074c4d9812d141e0ccc1968029074d01be55880b30e121c1c20d85f30bda103c284806100dd02b605987090e0e1c2c528841b0bee17cc2f68419081e018408988b10402030409b838512fa0da429e80ad10161d440b5850900df074c03740c18e0e1c242fb84190836018408988b10be610540bf897d018228d40288a6681831c2c386860d0e0e1c242fb841b00c210542f9817f12fa113402f870b14a21bf429e8369015a202c40486ab010e03b4060814681db00ec2fb84190836044c04385ed082a09a415880e5093611fc0bc40c181661c24383870b14a2087c5988148815b1c1c38485f70832106c03081131162011c37e814a80c3053402f807d01821c24383886f008e106c2f6840f00c201140178101002e22c4076820105a2130407e89b30e72073c0ce80f9033e20a40c18a3113be292c3b483d50b6a0782030c7090e0e02cc2f985ed0a12290c20d8415030225f403089b3024a2ac2030c0b3082a103c38387090be617b42848a430e1629440a78671141e0cb420d8061029a017c03e809110de17dc0e7811b002e00ec2268a35075203fc4ff88b1015a05420a7c7070e12106c20a85f3030225f405985ed0a12290c0a6805f10de103c5378ab5024a05a44d98ac5039e00dc0b6414d804e00ac030414786ba03b44d940fb8cba1b32076c0b30e121c1c43785f30bda1054207850914862ac40968125141e25f41d3832c80e7068c118406f948604944d9405f80be01bc67c844900c302cc3848707083617cc2f68415081e0ccc0c0814d0a12283c4be8ab50256290a02fc06f0e121c1c385870d083617dc20c805f116203ec088405f80de01842248061005203b402f826300f101860a3802b15621c24383809101fe28d420d84150be606044be805f016617b4039806081ff1c1c384841b082a17cc0c0897d0e16294407f8046828f1c1c384841b082a17cc0c0897d016617b420781d3028e018603089b280df17cc037867f19f1051e53b8a5b01de2a3207fc53d09820b44100805101fe110c3a087a70f6d01ce05987090e0e21bc20d85f30bda10542078181039e25f403f8017023a046c1eb832d148604ac507406f8e121c1c3858a5119f2051c67c814f00de1c1c38481550ffa1ffc406870b14a21bf40a989f700e6098c4be853d029a1aaa0aac0470dfa192a0a9c24508690546384870d04fa1892037c04501661c24383870b14a2011c20d85f70be617b420c85db0bae130425c88b1146e043c038806f015e02b404889f712fa27fc4d98367076a0664030c12500c1053e02387090e0e0b3c16889f700e222c20a6c0b30e121c1c3858a510be617b420a840f066614240a4ca0f0ce2290a030c5091485017e67c814d08621bac0a681490c4e011c3838709029e22c426082d10e16294437e806100be27dc4be83670a7a0ebc324414d8e0e1c240a788b10e1a10642038a3f029a054401e867b0e121c1c51f870d140e190c0638aa082a31c243838a3f02a205340a788b10e1a106c2f985e5082a101c0bf81f712fa277c0628a571542013c321823713ed05460a6804709661c1c384814f11620b4410086fd083617942038045006207dc4ef80c50c9203f440087eb0e7d053e20d85f70832342a0a6c00d0006002c3848707008e1c2c2f985e50832101c313862d140e0b0c11d803d039105262fb85e5086212b2059c6690e121c1c3858a510e1a1bf467c80b3029225f41b4853d0d56202440587fb029a1184306414d808e1c2438386fd065622c20a4c3f9029102ce0a487090e0e02cc1fc897c816702440a480450cd21c24383870b14a2011c37e81ff06d214f4355880910161cf40a680b311610536385814919f21c34038860c82971fec195414981e213d20a3c36706d227dc039897c81e7165c2ec80f30db103de291815c81e720943f5876481e3107c06cc6550bfd034e32d85fe80b7016c4d789a90316263202dc05b13a2061c51640a7883e17fa034c3390c95016e0c4818513b5011e38687070bda106c207805b008e074c4d8404782f21c1c385870d149a17dc02d80690e12293c023866d09f22902023c7070e161c345268419080e103c20a8047026e029c6c0897906d214f43848a4f0dfa09ba053c7090e0e1c34527870b149a1bf407889790a7a0da4053866904dd029e383870d008a029c0348047026e1c24383870d149e0ee42cb870b149a1bf42f985ed0bca106c20a84070cda14e406c818303e627740c38a490afe15ec35a84d70dae208439387d709ee049406940d98e0e1c2c3868a4d0e12293c02381370772165c2f9841b082a03da034c047026e1c24383870d149e) (q (ReplayFast.packedGroup 6 0x13ae5aa801d17dd02fe05f8005017513a60c580d087b7154428584e2873f0f6c1cf44e5804a2fe2271c6630589138612c823e89b309641a28240897b00740a444b988b20cf619e84dc896b0aac12a823e896706c410281cb0bf512be27984da87fb15741fe44a9867a1162235c1bf09b5119e00f871c88cb19941824463803e2d62230c30f05d9117e010871c88bb19940534419848a09021ccc399083110f621f84f1085610ee6a184da887305a400e81431abe052221ac71d0f1e0bb2219c3610f821152218c01d06c110be04281e500dd106e1c4830287330e3c1cc44198cae1b4436786f50dba1072095c2ed0256136a1ccc3990839105600e871c881f116428584810095101e2ae82cf05ee120428583fd88b20cf41fc43a589e60c442d640a381de006c11b83a50145054e08d8302825f054c19f4129825e04a4176874702850fe62ae84de81e707f4079426f8e0209ba141c7010505070633e81c087ef1c0c35241c783fa071a1efc7030d4d0f5e38086d887ab1c0436a43d38f4e1d9a1b0c79b06c10f463cd8790879b1f7c3ad43b78fbe1d321dac80b0fb10ebe40587d6875b207c3e143a98fe21d621d3c7f10e890e964018732873f1f9c2ee43858fca17721b3c7e30bb90d8e3d183fc80031c3c00043618e42000219fc711000107860fd81e081f302c407c432b8e0a0caa0a0c37302810cde26584f8862f00ac3a541138412044a086c2090219042e104810a82230824088410f8412043a0e6c20503990c56210846283ef080c0fb41f3840607ca17cc42309d50bde20f843a859f107c21c42cb884613b2162c42309dd0606103818082f7081c0bd417d840e05f2140c42108c907c610181f083eb080c0fa422d8e0e1bea0f7c7090dc9077e04081de81830824060416f8b3e13a20a8c1e501c503b6250803b009502ae08a81e503b901c6042815080d7116419e84de80cb12bc2f184a8808f011c031c65f00bf108c2ff40478e121c1c2f685e5008e197402f86cb074234a2023c047062e011c5948b2101da17dc2f685e5094a2c742bc855b01da2c8c59482c50e1a1c1c116886b0c5221a2023c33f01da01ac59d8afb008e2a9c2478336808f01ac57d8281008e0bdc032831500c501ae0238421011e03b42fb85ed0bca10642038071095a0b0c233827b0afa06b4210808f05020bdc21a870d0e16106420a806b0c1501c6023842105020bdc20d85f3082a00dc038811503ca17fc16580fa80e301c414082f7008e0194240842101b21c2c38485ed0bca103c203857d07460be41508d4f15ea2bc457c82cf159501c614082f7008e019424080ed15ee353c150806280cb00dc0478421083617dc2f685e50832118c233857d022a079400b843501c602ac0324063806e023c210840f080e09ec1d1811503ca349c00b806300dd011e076804700e22cec57d8aa702de0cda038c0ed080e106402382c30bda17942bc85f7094a0a0417b870d0e161054207836105f205bc1d1822d01160454305860d00d701ac6958268808f17dc07685e5094a0a0417b840f080e021c0238afb166a07bc6a782a104f605441d1404785020bdc01b80870bee03b42f284a50e1a1c2c2f9840f080e0d8402383a303ca038c305860d00e211321b0c70d0e162bdc5838b37165e156c1b0850b09be1f2c40987a919dd0d86386870b0e0e1a6c3508655066a183459c824504621ddc3b887df10261f443c484dd0cf20bb21aec4c10bba1f9c3ff87fd06550cfe386870b0bee17cc30584e308990cde1518d4e862b0a842408d4e85f3011c0f1c08f04f5077e14a827882df078c2438a9c80cb019408941498e3200020a3c03d02c9018e03180fb82b61a5c0ae405f8e121c1c07d40478bda179435a85790bee03b4252805f03c6121c5828a9d010e05bc2f685e50d6a15e438381df15a6011c1c186291459017e0a3805f029108b6384870710ba217c35b886082931c24383814883a3021c07540ed8e1a1c2c38385f70bca106420a8ce90c7a18fc24082a10572129c210808f045a03b417c82f701b2045419b8a9515f2182c30681d104f20c54409873500d609a4531828d14fa0ce607780ce80d700c403543158e22180456c8263051a298c18a8a7c83a31c1c38681d10c7d0cde383870d0c7a120431f82a1057217dc2f284a71a9e0c5e21082c581b20b1218ac01b000103b6047841b080e2b7432f811d0ae60e6c182835101d90bf6679878885f308b438587070be617941cd811b0cc233c418242f78e161c1c2f985e5082a101c1ad852d0d410bd60dc81d501a10b861c08d1a858b2c94695860115c908b62fb87070e1a18f42f2863f0572129c21082a1090233a438587090bda103c20382c515ba03641168af115962bd457c85ff0cba0e8c57d857d059d08b638587090bda1794564822d0afa353c5948b0315a22c9459082cf8706157c5148d3514550b2e1fc81808593157c26e42c7866a142c0a642c58bee1c1c386863d0bca18fc15c84a708420b84140c70b0e0e17cc2f2866119e21a72136c55f09bd08de38a800083d31fc440b41e383d2078c59141e9891a123c58e41e389122cba0efc1df066e2b520efc55f0ab62b4a0e9c11d0af1011e3868709008e291c35c8a26835306a43d541d18e1234ba0e7c55b0393343c22c41c38ac21162031c45f083617dc20c806282f3) (ReplayFast.packedGroup 6 0xf1c17f47ef98f613cc5f741b5870e06d418147ed8b7e14b22a5c3750a9606023f5c2b1047d044e16e81128fcf0ae413d4043891a11643ec87b900863544067472d891a0a8c39644c585ee131402547e587860ca23f1c65d0da11f36136855f0f99130e14084c30a251f8632b86db0d9d1f7e09a87dd83120bba3ecc48d03911f5e15a82a706611cde08d871386060dac18246ed87c608a439b82268cff121c33f8cea89c7130c33186ed0cc6138c38982ca8fab009c67a47d189ba359c35f47cf800e02da3e3c3811a65106619a841904351f16378863c8f870e0417747b78a1605723dacb170c022b7a394c5150a470cec1d244158a2a0cec69242eb887e0914308413b8412080c01d849b01c5048e08d872881ef0c3417740a98406081c08c80f680e71ab434140598412080c1028207000a000c0038059110a21dc4478aad024a229c03980a9036222ac0c38acc80e70824101888f040e21dc0ae88a902762af202ccaad14fe01cc013802b000e000c002801914ca2b7c0918381082a1e3c00081a700b209141238af304820cd41a78aff061a0baa091c2070406234410288bf035e250c0c28acc80e729fc013802b000e000c00280190406081c0918a6502d2013c55e815d02b60cd4039834d0f6a0c3457f40738a1629940b48abd0bea104c10285ef082e2bcc1348073131e2c2c09285230a0227ba3dac2070406056c19a834d086a2bfa179c6ad0c2108d632d83008247104c1048203040a105c1038a6102d2013c55b815b0246260c4c78269046a03843d789968247081c1018a6102d22adc0ad804f0826082420b812305e6278c4e28269046a038450087af81862a4a179c2070406056c2098205081a105c194834d05e609a40d789eb136e061456347ab8902038a054c5f50bde02a23d4c66507121b323d3c36f04811e961b9836b048103a6015829d0451039e073800b01d11e8e04281e501560454056c1af0b3e02b23d0c449006a0b3a09cc895027221e23cfc48902d51e761b5822689a701ec03a854109a610723cdc2d505b218323ccc5fd0d021a141e3837306611e5e20f8421098a129a2e8c5d103ed1e56423885d030e20fa14dc03102c90a5e14d829706611e4e24f831486a700f41a982428f23145426d4785899217042564613805611e414e80b8849f093c014803309f2089c309878384820fac1b580468efb1df43c0c781091a123c652478199561224653477f87ea17440fa421f8006087c11f477d979a2f242438bca8ec30a343b0477b8052098c3bcc28f04491dce1b883308ec309dc13c86fb0ec11dc61f583e303c51dae3a28d75059e012c39fc5bf0e7d1da62e585b08ec300ac14686250eb21d8411444b98ab612e23b3c00b00061d8e13c8277044a08a43ad83bb0ec51d861dd87608ecb18bc13b876387ca1d8616a83308ebf16a4056475d8b4a02b23adc22906e6089212fc02904be089a3acc28d005618941b982288ea7172c0fa475180820b3a15fc039057e090a3a7c2250786089a3a6c52b02c11d2e1288225000609023a3c04100951d1604783148e831734116406b8ab601aa2dbc27b077a09da171c25b0b6d043e26a82e30bb2043a39fc54101651cf62468458834b01040d2473985260e361c68278834b08fc39c827a81770a540ef80bb077e069418c473b811e01040f1823f0e7309dc1f1873786da1caa39ac27b0e5609da399c5cb03ed1cbe246872d88b21e54068472b85b60ef4198471f80721c7a393c209040e00cc0148726869b080c103834c8e53080c102839b035d1c9e12780748e4b0824101871e8e430e742be471f8562038238cc5151a891c5e30f8621078e169e2d381ee8e2b0acc13d800b048507c62e581f082db00c40b647138a7e1c462e3841c8e1f1bc434d470d82ce0cd40b0470b8ae20a02384c3e70b8a06ac0f94671867616f2086c113021a0b5c338470781120a0237fc1190a4a197c17c416385c6044a0afc15f001a058a37ec2b30bb11bee040827707ca09e2377c64d0c811bb62cd85a105951bae23e862b8c9a1882281c259068e0902023c0470a050e6602383988967011c25940b3808e02ca2fdc0470c55107602385fa8663011c20e432f866210241974289851209da372c5510902144a36ec5511ae919ee33d89d88db3061c4d346d789da0bc236ac49b0a251aae4c3813911851aa619a850b07491a9e33185fe8d4b04742ba81b08d2f25fc4df8189137501de08080768d130e8413c467f8ac2352a33ec33b05d9054604281508cf728ac0c289ac869b0d340ad4671810e09da325c0410481192601980168c5f023c13c462d8a1610aa314c04105ed1896146802b0449184e014824f044917de14a847e8be712040a645ed8742077a2f2c6551a4d17763c782f08bb707a436045d7854608ba023c5d7014e011a2ecc295010209da2ebc5d70e1a1c2430f828f1a7d175e32a8b188bab022c1d0827a8ba70e6c13d45bd833a08c22dcc08308f20c522dbc033047d16ce02082428b630fc40fa45ab8cc615d408e82ca82ab05542144597887e183a2b2c48708a915262e684a48a7715d408e84e28a731204322453582920ea40c7450387860b4c20e441b950a2a0c20e42bd857a2e6218fc665063e106a27cc251047d13de191830089eb098419282268873142c21c44ef866a0c02276c78d0291))) (q (ReplayFast.packedGroup 6 0x30240128c7a8f3b045c61647738aa234ca3b3c10101691d962a88d248b071ec43e985828e77147c1c447258562092238fc31102651c461ce82788e1f1574100407980f201d236cc00d0022040436c85c501c51c0e00f8025168d1b6600680110db11bf628a842c8dcb14546a387908db3040468480e307e207ca2a7c515085505f6159824280f335dc0be854f00f11b1e29f85008bbf177c2f4852c863302d405c85a90631143e198850f0bea14b223ec47d08391b162858746867b0cf422b4473810611cc20e849106291b0624b84728bd711e42f585b88c2b081410480b4847b096411e45eb8b821bf430a85eb09591af61e183bb0c5d1aee1f5804682df05bc05e46b987e61a7234bc2af048511de1f1833088e711cc23b46898d8e0f040f7467d8a26130c388467b80660902284c25704810be617c8509058905ee0bd89268ceb0fc40fb467385ae0442189c313175e0c345e745098b321422335c3bd017d0e36040838c8c2f0fcc116429f856616da14cc29f05320cc230ac5c10dfa02ec26484ac86270c3c1898ba48c270e040ef46058de21a722e9cb770285174608f83008b4b0e740ef451d807e111c28e82f68b1b16642d082808b170c3c33e4583885a1b9426f4571854208ba271c5710e16138c289458181020ebc1c687730711156601a844905ed15562ae8d1082a70e6c0a945078a5600fc17b45058a0e17a4282454985e208cc29ec381054209ea297c2f10d820cd437386a289ff120436e438d85220e3227dc3830abe349223bc477083913662be804e89830e0c2af8d32897f0a1c1548276840306fc26e4069840201a2259c07f09650ee604787648177020405d41a5834a16ca079c3b901e512ee1b6879c82db009c0b6410d82260432236c73b0b6501de013807687f700e43f543f5851e1d9a1efc0830c250f660438724869b045c1a643b5810e1c7a1d7c65d1ad90e2632e870e86d30acc32243658116174a124c03d049107e608b81f886c7021c3f340a9807e02a209dc08902750d761fa85d0849f1c9c12741238116048a0b1c4d502c50cce0458688865700f426c40f98b4a03e217fc225000a09e2168c08f05010b36326860c85070eec199426f870e1f5a126c5830bbe1602124c359048507e63308351060107162ce81ee81ff0f0436281ee81eb170c116405b875e13ea027c05b01ea013c42d80d881eb1fec02d80f504060614027884901b101a616884c100d103d6102804f00b6210406c405b809e1fec101820500b606240c5883d01b1016e02d804f0cd21fec10482050fe21fdc29e836901fe220c07a81c5133e0f7c403880d04720fec19589a30c2a0e242c583d4838b080c10289810b6a082444187f106d214f438181f90976162429740f58406081407f89810b6a082444187fb0fe2016c3fb83690a7a1c0c027866903f2155407a899f097614ba07ac7fb0aaa080c10280ff130216d410488830fe2016c3fb853d0e06013c33481f9038a201c40782390fd213044d186150c320e2407a83d6838b1fec3f8805b0fee0da429e83b5009d03fe3fd87f100b61fdc1b4853d0e06082410181f9030e163444680ff071207142b085590492271c30a835d1395092625d809906ce0eb423641c584060824446804f0fc219a43fd820507be20341fd832b1396185430b80bf138e1a5c04d8a8881ff1fec3f8805b0fee0da429e804f0cd209ba02dc6ad009f104c20685ef082e10142a481ef162e1804126867b0cd619d407f804f15de016c1998a0a80b71fec10182050d720e0c02d8adb0d221a2c17f40ff8ff61af4514404f962e10342f7854903de093433d86730cea1c0430087fb0412080c0fc8205040e13fc02d86bb1342252445283d914160ee402789ed0c12098c07f8a1f00a229c2027c2cd009e0d941b181c5049103fe10488a5040a268433d86090c0a087450f8a2701fe12fc04b82828d77080c10287fb0a92093458b840d0bde07bc33d867309fe016c35c86ba89ff17d42f7868b0bfe108c27f88628d77152458d467b8ff6080c102867a849b10342f7854903de1fec12686bb1635093658b8601081a17bc2a481ef0ff60e2433587f716361fec2f38413040608142068417080a1b6402d822d0d16193430f861d049a17e42f785ff053a108423f47e38aba076a13ac28f04e91e5668e874300011af610182050d7915263f186f10cba1fec10182050bf217fc58a8421083e2c342a48b0b090e1e52405c083050120262108d7e8d9f197436746c38d861872402c209040a227404c899285ff104c20682ff060a004413c828f0665200e104820313a622b40618a029003193431f47ff893e144a3fec08308f20a023fdc203040a06cc5664059889a01623fcc26304491a56356860a8a2f1ab4306443b887610b21f0c6950bfd0f6610189c9040a0f841ec805b0d2228421dac66907bd0e161c283b50a2d1aee10182050316062435d898a8fef080c10289cd030e26921c4c203040a0e223f8c203040a081c45e8187119d1af64d5818513ad1ae610182050d7a1ae433d46d98406081435b83898db2273a15fc34f0cc20afc3d48300857f19841a786f10d3a0ddc1a78661057e090400785fe857f0d3c33086f10d3a1fc41c98389057e181412a85ff0c7a0cc42878421083e17e425347f1869e198418287a9802a17fa1c4c3890f52) (q (ReplayFast.packedGroup 6 0x2b342ae8b0c8ecb080c10281af03620e043b24773822a080c10284f30d52002c0d781b107021dca354c203040e056c354815c929b02340d744d98bce13624a5c52514d9200e1018207100513be2f38203040a17bc0098015084615e40d8421d848a0874277823090070d440ad45f3854217ca3e7c209040a00443e740c58412080c06288029293179c10182050bde06c40d783a10af1251e28a81da8bef17e42f785f6928b15441c0804e881f34c43df800d081e137a3a6c03f0e99250e330830089ef196c27b494184820b54121492f8062056a47dc92f18ae23ec668492f925e335c2b08c58925f15742ad8c5a8f0f1934307475d8106005a266c4cd08fd1c461f583e304f5063e2ae818e80bb1c441e3805c8e23195434246ed8cb60c8c37644fd878a1d721eec4fd125d07861ee81e088ef0dac23b447d89e60c443c3847c8d770dac38886bb1ae1166636d87e10d9a170c2cc857a918713cc461491b86b200f4120468d883e156448d868d0bfd24fe32d8302927b16642e1841c8fbb1f7426e46cb856e1b2a49cc939127724ec2ae855f198524ee6648561197924e662a8c4f0ab6313249bc58d188a31042ad8c3e8b1b32242b0855f190114fe2c6853e926b023c13b46ff8646088a2a5c11f0dfe14941a881f90536152c0af49319262093210fc2a5043d0f2604583c9035d24ce6488c9509e62fe2498c57d0b361d12125c28b04f1087e125821e83e703840f980e48ba3199c2e8421f850a087a139c39b011609ca376c6ed060524be32c82ca8cfb05a400e81328a7f14fc33e492d8b3214fc2df841c92570dac1b88682925313b417749278a161a8a43bc2d310ed0ce65bd8338915f1ddc3c788a5915e08ca382c085114911ce03f84728503023414040698e0a01a241bc4211a7520c641b88308073021c01c434580620d12492c4230d4d12fe04084be80ef00bc03b488d811a2232478c08b11e10d3601e834c924711e405d87fc90ef06e41f882c28e830a8c3a0447388e615b443b492185721bba059c4470165247e2a881b888e721dc2b4847280db108403648e5883e341a44fc22911ca0892365c2a906610f6632b80a6856301041ec8087113d07fe36d86ca807300e415883d909c207fa48ec4990095246e13189198892184248bc3810e29087e111821f044924562af81da92271084303467b84b619ea3b0c0810ec12446150890f89021bba203c449006a101a113c2630052089a1fdc08704f107fe1fd82b103fe1cd207fc08f051e09e4310861f08ea03fa437c03b10dd237e46f8596921b1b6c311490b8c9a182a0b7c007002205ba0b1c16301c9242614783258db6187a12fc32504bd165e6798ced0852165c117437f851e0cca15dc26706fd07fe1aa82bb048504fe0fd81ff027d241e2ad84870e3120a60df882889ff13fc26f4905902a1afc369868080e7195403940f38d7e1c0407981909207239c0ef87fd0b3a03fa473c29511cd1a1e27886868d0319543568680920313c432a86878f1a07a417786870d7d17ae2f587fc91ff0e0c69c48fd84c6189247dc55f19a923e63bb85d691eb1b6c30e48f3826e0482478c29311df0e2c13c48ed848a0bca474c55d08b10b7e1b083f882df1ff423c829d02de03a2088c2df022121e643c82788b2f09142cb48e788f2188a472c307048a2b9a471c1bf0591238614a84790c41237e323863091bb067469048d985421bba2d1c6550b451bae14a86ea82f704dc022816902f51e1e3c3813291af075c0c948d586761b5a140c491092e107423a85690501234e00688d186c2076c3e0840e919f15740e44763800e0044147876289b310142f7840d07461362466c28f0451232623a856905a1231e2ad87d891870c4426048c1802a35fa458c5c90459168e35688b10d06168c28048bf83ae22f645e81489107075c44181488ea31d4434d48bd9abe051245cc65518c9069615981a4916f1954458c6ad0d0922be17882a10702078a455cbff02362faa454c01501b1229e356869a914b0cc43eb8783872a09ca27cc4f904a2089c3c1822491471e94023489f85620692343c6d3060e1a1a3a0c33b033d18ee1888c7e8a130fcc31d8740868b0d14284489d867610d244ac2a301a106662ec819903bd11f618882ec88f711ec23e488f8d7a1e9419447f78fee0bc21fcc55d0fa61f0420783f8911b15dc14046338dce18ca442c101016d220e1d4819290f309dc0ccc381033121de28986c1050121be24d813b0ed521b619d8d2088b7144c22d83148a931ddc3c7854883a31c240e847518d3e0fbc3a0445b88b61d4439f874690d3111c28d82f68f3b21a408f879c90d72fec08b8be290d3309c08c8c9c90c713cc26e48618912072229cc6f10a71216e011802516e521662448cfe907f31dc08c8c1c907b0e5c13d483b8572332a41ccc1d022a30f241bc11d022a30b241acbe302323012419c11518a520c66278119183120a628a83f8831705140c582f0904f04745fa482585721762411c7c10ac9207e40b8b80903b0e041b141f38b9e07ca0a5c4810295206e37886d0902f008c0108bee8f0f1d0c3c341cd839a0efc1e4c3c904f1204e279879090230acc124480d9aa203323f5c80d023e1faa406cc77100f009460247fb987a00945f347f783261fc61e6878e8db3004436c85128fd7319c0128bfa8fcf) (ReplayFast.packedGroup 6 0x80c1da8a9902722c3458d81a109de022c2f382050bf2129c5858489018a2c4408e87650aa211643e08361003202dc32484e6818b179c2f784d70ab615e4062413995fe07040d0808b00a2104c1048203040a103420b8405040e0b443a285730aa21204588852515320b8415081e3070206b426c8af30a96143c585851503b6349400c86ab027202dc0498a7e8a97078c1c080410b6601b419a80190dad13660e0841505462c2c24c8b1485c3070457f82d10aa21d1424081a10ae62c442928417080a136424c854b15e60b0c19d82e103c5152e3a281a105a215cc2a884811622149454c85f30a96082410283170e4e29fc2738a6506730ce411b45f38e8a068416885730aa213640208421066a090406c82510f6916f601281da8a972bfc56f8951155a009421a44d983822c4424084d88a4b070409d84d8834307042f38209040610342f784050746013c2a8857f0e8a078c24082a115fe2b3458d83831aa62a641da81a115e5136638c8b0a884f0084556441b854222b20c3c11d030d0d361598276843b004c0048614830f080c10281868383014455e4059810e01620cec3111251061e2b9808d0361061632e869e82bf01445668a9911062af202cc15900b235fa0acc41f1afd0166210800f00b1030e33280a9873a0c1202cc5e70412080c2fc80e30be60382029c5150b0501460288159022e048c2f382030bde081c1a8854b100619843a6815f125e0c14536800b006e29a42858a5f073a29542be8a710abe351424084890a2629aa028c159069a18b4579805102b2048c566405180a202a40298203040e056408b803f0b7a056a029c05902b2048c2f38209040608142f7820700a601544388873030e061443d872110e9014602c81590246179c1048203040a17bc103805100a601544388873030e061443d889310e90146022805902b20d342f384130412080c10285f9082e081c20d8269062e067402880c30a4a136421381bd115a29cc15081c10f5e129a061c059033a014410e84d90185109e53a80ef1515030e1038205040622cc45680c3153108760ce8159082e0d342098045083609a41048205062e080c5598a8101de117c54d8777006e021c2b880e0833b256c1028209043a20ac20b8159069a104c022841b04d2048c2f385ef084e067469d857c884f104c0228159069a105c20d842704d108760ac8417069a104c022841b04d2082410283170a4a0874213c19d02b2013c1ce8209040a105c1a68413008a09a418b812309b201642f385f90f5e129c3db8773084e0d843e9826d154a122459947af9af2056210ec1590246179c2f7819d0af620dc2be419d833a056433381170406081c10e8231045e0cd4150815b001609da20dc41b02b2048c2f38209040608142f787af10fe22240c281871132226c449c39d0a9615f23d7c0590412080c102820700a222d446287af062e149445684d9018629cc0de8a8a8f5f2b8c45684d90f5d106e02c8247082e05641a68413008a082c13481230bce082410182050bde224c028887f11121c740c281871132106c44d489382b2048c2f38203040a17bc10388b5118a1c740c2818711d623dc20dc39d0afe023c20d44d982b2045c101820709b11ede2f385ef153e15ec5958a83091203bc3b9441b82b21dbc3bb822f054209dc13e821b060e07e202cc159022e252c02c841b0f6e256a02cc959008a255444980910bea17e402c45bd866a16f24adc15902462b3c08b8203040e0d442a5866102be0c1458f850b073a245459349558102081c1018159022e00fc20f80170032056c19a8209040a0c5c4ac834d15e6255456f4959883625645348159022e00c4401495982b2045c4a5c03f1005224e04088928f6f2a040108ab28c5b006c00f801d0412081453a83171551136601b87b702b2045c1018207006e021c26c833502b5106e0ac81170246080c10383510cc2057c49783050a160e7431687ad1a5a106c52f894b04da29c220dc20302b2152c31687b108260824102840d082e10144ac83610036007c20d831715d125661018159040e0d440af850b022e1984182839d0c5a1eb46968cf30f62256419f815902460824102801b003e29ec18b8ac692b30824102826d06c2006c00f8a89062e2bb2316c15904060d44103862d02bd2336285812e8347068c11948ad833a08ba449c2950c29221e24688e88ee708241018205110e224c0c388ac8be70ae42524525956606f454044e7919a29fa26cc0370412080c03785f301c505660ac8afe85f30c3421a415989b2046410182070a4a1dcc26c8203040e05640af84e700bd056626c85f50232108c0ac865f01b20be2466c01b14c91dce02782e7081a136408c8423080a1d9435383a28ecb080c102808b03611496292815c8d530e0449444d996221aa4018800d0006002c4ac87650406081426c81af0702256c3b98a5912ba2334554495d9a2e007c276477386221dca4adc2e70826103419644d9801e0b9c26c46a985ce1aa400a811509b335fc26c46a992b21aa45564959962e1d964a9876492af091c1174953801e03623b2c9530eca2c424aac2470b791d961018207022a056c0ae850b066a19543b280130bfd254e101820705ce13644a9895502b6057434c86570bce17bc693857b03fd255626c800f0c0d254e00a860692a32ab41868ade929f))))) (q (q (q (ReplayFast.packedGroup 6 0x15e06380568a7f006c0a4453d82360c0c39b804682a7199404582210772054a29ac6f10c7d14961d183e504ed14862a080d48a1f0f8c09844f7878203320aec00f002a173c2e3815c8087010c27b45098c1e182c16a837b0199141e283884f0cde2192283c6770cda214a27cc3a307ca1762277c3e703ed132e26580d4815f133c05744e7877e19aa02dc05b1041138e1dd83e5019910361f5840c89b3022c0d244d38c9a18f225ec57707421b3a255c08703d6079406f827b0b6e0e8a23dc1e502b511de1c1892888e70c34573446d848e007c456445b8fde31da229cbff061e305a224c4490a0d10ce20584110659012e2e0804a812b00840de8094884f00dc0f2815c813700dc04d418586b214ac0c2441d92161e5c37743c987360c1212bc38b079106163a386290082090c3258609030a1424350412b8f121f2c095425384a6095c06644178cba206a209c48900d5103e00485fe8087010c376440d8086228a202c0430d950fd6021853e8773010c35d43b5808624f21ccc04312590d6e02184768167010c0594331808611ca18bc04308f50b8602184f8834b010c0d2428180860a0214cc0430ec50a5e021870484df010c3b0421d8086116a104c04309c5081e02186c0840b010c2c0420380860a620e9c04304dd07060218798835b010c14b41a180860fd20c6c04309a5061e02187d682bf010c39f413b80861cd209cc043077104c6021872a824b010c3b54123808611b2023c043008d044e021839881ab010c20e40cd80860cc2062c3511ac102fe04487fe815f02bc08940b78912055204fc02701a9027608b83510535026e0f2817902ba0dbc0c040998ab6076a04bc48908a9016624381c2809f05a425e83a70261010e02185f90bde013c02c809908fd01660278097084e29fa027c0590aa2013c240809b1aea010c2fa85e70412080c10285f90bde11fc2fb84b3000e161204dc059008617e42f78acd013611fc58685f7129e158410e8b110d4e2c6a04dc04f09021b7402c404f8bde17e4021809d08fe108453f80590aa2013c1c08203040a0d8438e87b10f1e02dc588809b011a06c408d8aad15fe0bbc188809e8137070404d8a9902761bf458540b78bde17e4021809d08fe02962108748813b027404b8b0c813b010c234843280b3016453f804308f2027402184691a222c3204ec05914fe02665568209040a009418b8ade80b3109c04e8b110bde17e4021809108fe026402c862f0702068202cc09d1622061c20684050c5e0e041d1805902bd02662f785f90086024423f8187159a0004398846904fa0264052409d813a109c05b409b81362b3205bc09d06c21f4c2f785f90086024423f842109ba2ab4279809f81b22c5a04ec0430bea179c10185f914fe027c05b809d0bee031400380bf09662b32062c1c1041208142c28615159a01f406240bf94fe070405b809d03ae2a6403e809f161a010c23482090406006400180e30902343c22940b78bde027c53f84d70bce15ec03f8949035a077a04ec4d70139027e04b8a7e813b08141018989040e236c2fa85ef155a140409289d4812f11e4021c1c1041208140218097111a2b3404e8a99017e29fc041880b016e0c542a880190902027a05fc09d1532010c04b888d019a2b3204ec09700860704044813b0e8a1c1c3858b0b0902154438c8b10812f010c04b80591531025e04b8043073a013c04e8acd0aa202fc53f80cd884e026e04c809a817f070404e8acd012e2c3402181390102006422e809f09122c2a04ec123012f010c04b88c10139025e0218059153202fc53f81c10406081456681d7012e261404cc1bd1559025e0e08043012e016454c8acd03ae2c3405f8a7f0bce082410185ef051e2b7c011833f1aa2026c04c882d019a114444b86a70af5026e0e081490752026a04bc0bf14fe025c02181c100b20ccc54c81d7159902fe57f80430382104c1048203040a081c3e780bf027200ac0138059013a2ab43f2895114ca2a64566816903ae232a09cc209040a020405b409f910614f407e409d8406081404586a51291025e04b809c8137075c0c689450129025e1048203040a026c4c280971121026e1048203040a027c04d887c812700a43fc405181121e4a021c0930086048c0288a7f084e04e416885510343048c56684271ab22ab209ccacd1636179c10482030bde2c342bf8561009e057c1b082370f821d5c22c84570322120404f80e704d62012062c1d7153102761048203040a26f44bf80991115024e1c080430126199c02f409583ae14d2049c04f0bce080c10285ef0afa15e408d894c80a308241028295017d010e0d0808b038201442098209040a101457f813900860d6c579833b018a0e0446a8019016e29fc04a88a10126266a04ac209040a027404a8880818b179c10182050bde013c0e981ae80872c6c09c8b0d034207042f38209040617e41da8a99018a0acc2558b15091a0b845858043023a2c442ad87188087082410183b515320acc58a848d0542070404582050eca06bc2a8826b0086116405f8a650f8229fc393881706c10b861048203076a2a6424680410096142c03585211621031609c8b0d163606842778aff0116179c2f780c5008216cc19a82e1129215e4588804f0ab60e0420785dc85c3022c08e85210eca005c0258551003212040e440c58412) (q (ReplayFast.packedGroup 6 0x1da620f8c4b0ed231423b9cc3d0eb61ab433087fb0cea312c4a381db18321dc6285841c8ed70d8c15c85b710021be41d14769890e351442e850b0ea11d960318c4e8ec70c34176474386c2208a2fac0c506a218b217ec743187a197462685ff014e23042078c4b077201246248c51090e1d6c26b865d0db6159c2cc8073087e0e04183842905fa0bba20ec3510d3d012600987390cba029c378864d09a6200415c82b7055217d4284841d00911d86133807487730ee4061414f829e237a257c50b095d1d7601282f8833707240ed84810a16066a04cc5590a160262250c4a112410ee633285ff0f52004c1cec39d07720c0a3adc60118a51d0e4928c4e8ddb056c3b4816084ab246c12481f9018a0954376467d8f921d0c33e474d860e1d343c8464f8cc20d3c32746c589021b1237bc6f710011cd60e983910e691d3627888b68de721a42d1432980ba0ca445b42eb99e633b421582eb04611b561478879000a227a0d4cceb090e06a2368c3590cf5159e49288090cba1b6c35686950b3201cc308865306b60eec1b9869d0de603321eec56707b9199e1cd80c48cbf0c3449445218b7e14822e8c1e701c502b605681b883bb02b40ee42a7854e323a262c6b105990eae19d83aa8923124426243f58a3e03521d5cd5704610b2e24381c88443197c16583f5075502a61a78661044200340544221869e198411088c1060908861a785d10442250a2e8c2fb0f510fee14783fa8b87142c240806a8aef12dc1c2452987060bba293c4930da10716310861d079607120a8c03702a1146e19a867a8263199c098440d80561b52098c40d0ba20e1c1c8813102711316293851a888f02341408314869b0d741a642f7898a111c17b45138a2a216226ac08d0ad2144a265c30507760c02238c47508e20352059c50b016510de21b802300362d5221bcb81003e2cf2059c0b3086d089611280cc893315dc0cd85290995111e22380d487c31264269842109aa0f8448e44d58932134c32684d50842002c28983150bfe02cc345890a89ab126426a85c3123a002c289441d883a10143a4c6b10e8f099c166441d90021bdc37c8797083a03341bd87868e7f0e44066457d8112014405f849f0b3601c438281ed0af90a9e64b855b1921011e15382b5008e138c1fd4735870e021c399c28901991cae28581788e4f0d3c6b1800f02f91c860eb870b8a2a0512384c3351a911c1e01386d48c9f193c18044f787ca13da382c03701d51c0620f88ba8ddb0dcc27146e38522020413c46dd810a03aa2e8c36d06e61742073c5410a5902be04780bf00a2127c1b182b90e1209dc05780e68dab10843ae419f917a0d843d8842d0192067a368c49d01a91b3e1db812b8256050a365c54500ed0de61bc87a68d8300840a446bb803e2d3a254c4a910c51aae618811719411a9e2ae8862826b1f7409a46a585ba0382350c3e701c11a3e292827881eb1ab42f1869f07de03d2327c2210609151e327860c8a87150c130825d01990ed62a383b48d1301f413d838d030d051e1ac814689a31ab428b861109a211322ccc5990ced03762ba80dc8be7006c2f9409b822a026a102c4bf0409020e210808281f3001c07c45e38caa229a1e4c11b0791109e08a842684970e1c12545cb8b3a1a22062c11701890176356805c8b931a7c2e4869c8a870c9c37180728a1f0a9414444e184b21acc30643998bc60e621a6c6a30d3a177c2f185cb0a86035211fc17d05660d3411f84e10a1e09ea220c00d000e0b8216bc2d70df60b0a1cfc58f073e1102340c5c70b9219120fac6db03e918f6012881e89ab171c2e4863c899f1354267447f81c6128c23f451b8a360352187cbfb09e632720c6c267031901861878ca900c231a231dc3ed0d4517162788676861f1714186830f1819171631d8bf08b2b1804665447f892a03520fac3f307ca1b320d5c5c507ce06ac0fa43d58bd217c423f42398e0212dc2ca836704720f5233bc6db0d0114f6045839b06ca14f413c4675883e358a1a3c355068e0332339c31d06420332337c02711c919b624684e90e790eae32f82c48107020c015862502de0eac1ef466b890e0552272c397019903962728c5c809f0ae40438277015e039200ec01d009d031e2048291018d0376211808b01f20e842ea8017037203741f887328c9730c461684f317c50e3e1c786cc8c9315bc36844338866088a2f1c5e30be214b20ffc65703fd18fe24786e48c5b1a7c34e83e9116108864a082430f4a138a0fec34f044107ee2e780df0ce9063e0fe81fb031d14fe1d4853e8c53091c23946158caa35ba06dc4c901b5183e28585588c17236411945f98d1e0b32267c4cf0c4103062dc8479053a0f7c24f80c10c41089612e82248bef17dc5a3801b16e517de010801d167917d62f88da88be703bc406833e8b5719942d545ef83aa059628581648bcf022436a45dd866a10d21adc3bb06b516ce16a8411080604ea2d8c0210f2916ae1ce840d86061034182458583ae14543e64581837206c41df875e81b7036c339440d86d6078c3178771008d015e02b822e847708ec206457f851e1de413c827704521d6c16a84e28af716c40b24579811e0822277c1b109de06da0abc157037103e604585ab0aea0ccc1d080f9036d031e045827904ee0e541c580c68aef00fc167454b87420d8a063c2a50199) (ReplayFast.packedGroup 6 0x30c20f3c8050353195c1d086db0cee1f8413386cd08960ed2058c1f501621754150815308da2d6a058c1f502a6164c40480ad03ea02c40f385d505420e841b180dd02a6195c64e8c9f090e19dc1678c270a2a06a437382c6859f03742ea83a1015619442b586c684cf175415a80850512099c17941e782a6326a058c1f50666175405683a102a602143358c99083e00ec00b802d0162079c0db81af0ad6037c17b82cf088a1482335c1f5015a0e842ea815303ba3262328c1e5084e095c0b8818683bb02143d0866f01be095c0ee4647883e340a30ec33b067e2274676856f842208c20f3c0850ade079c0d846118b42140229dc2a103aa1b720fac53b0e0602b429d8023004a07d440384230faa2dca2ccc601182914ee492853a8acf01f400b453b8a7607d44048601198e32f40248567198a10fc335453b924a14ec20f81f50c0e1fea29dc1f5196a14e6211839781b21f3a0fac80905fa14e429d81f5015a0e5c30087e68a7714e440485188a73202417e85390a7601241b087c10c661c3c27886770b2914ee29c81f510120bf405683970c0214ec65c43978aba195c26b86770b320e5c27883811a6d14ee01d82de8a7307d440484d70e3a18043c78cc10cae14e417783810b3114e61868c02872f195c04386db0b321a0c1cb86b305110ab615680cc83eb02b40fa8025038e2fea0fac0ad10120bf429d81f50c3a18441b087c10c66327c47482b90a71187620f86070b251846300880d195114ee40481f5193513961c684e50d1107d605681c7810e0762056c8c1015904be28a879e81f3008c5c740ad815a00940118809025e0bf42f68b72815b02b4404812f05fa0ccc2ea82d30456180407c8bd8815b202409782fd0bda07d4056871d0eee1dbc1868809025e0bf40e383a10baa0ccc30082a104fa086c5c882450466197435687e10cee145c17983350d3a19441da41c7901204bc17e80ad03ea0c340e3871d067e35443c7822b05de0e040ac853b0912022c2ea82a101a21ed42bac1d5123d14ee2ea83330c020b4c30e41c783ea02b4404812f05fa2e3418686c10e3a1e343b783330c02197413e8cc1014e086c17686ad1966091419a869f038e184206ec3a10116108c2ba80dd0a75187665c80f98092055c16140ad9012300c404812f05fa0cfc6a881591802122404583a10baa0a8406881d504ae02b206ec0f901b907d63238809025e0bf40fa864d0de2164c0afc6db0bc607fc34a815f0c391b0e04583a10baa21dc19941f58456022c1d085d5066617b447882d305860fc405641578cae07d206ec0dd02ae005a323c809025e054c17e412f918204ba319c48711d1186e28583fc87b7121c1ed45a58c0230c21d7c30d1139071e21f88cc825f24940e3812f071300945d342c78d5a178c163869c870b12dc2998384838f04bc403812f1012169401280230a3212242ae81c71a8a142c6038389075e0dc45b9838d01020814202883c845f2d6c1178b888c07101441e80cc8b4b04bc0ac83b88b271804650422f810208ba28cc02518050ee60128c00838f221c3dc8ced0426175a097c3b9025e2f52024c65d0bfe103c024412f838e20241dc812f016e10fc32e814b016e10fc32e81830ace164c3e4414b8bfe1e1c48580130b660dec39c80cd080a1bd4400412f867e19743008cdd0b26336c09788ed02950ee61dc880917a6180438785c517b10ee640481c707b20ee2097c43f02aa04bc240850b0f8a180c1c443b98772146432e8d7f081e01242c9860119c1164e38e87f3067e123c15188dd02d6165c19a850b0c8e18cc351458b83aa0a6a28cc71d0f1e10940c186570b321b6c1c080d90ace01cc2078049087e0c1c0aa82ef0f010f662ae886087a7123c151814e838f071c0ac8cb4838f071c0ac8bd0845f107c0138035002d0766332822e838f0f64404815902920ea438e878f01221694659855d03be0e0444181910326076464c81db05de1c3c298830b0b2614643ed83d3061a071a1fcc6570b310f661fc8cb507b21fea1fcc3f902b22e2a1fcc3f917a2107c30d43f990121c741b0878f0f82200c405888708ba20342ae841f06c217fc2aa83f90f6a11a401f84810b16134c32686c2901b19dc278870e901703c4402c6011981200e659870f09e219dc3e74135861a04d2057c48f02d5013e0578037009d053619d85150299186e300860717b112f644683330c3612f2027c49f009e0142144c739019a061c14447ff8ca212b236cc4210db21f523fdc601198d15e646085788ff30b5c13b458b9996327c2c58c2e8fbb18045b247d78c022f623e7c60119711f36123846711f11f263008ce48e0f00c438347b7810e0ae413b47b5804607223d7c02506c1197e012865e8ef30204018877888bf117c3c747a7866a245a129c2af04a50b2e2ad82ca89ef13dc3d2c64d0c3d06fe0df88628f37180406c8c528f33123442e4795870e07ba362c1c90d8a076a34bc65d0bfe004c00787390a1e140c06683470d2d0f6e0b583db03911e4e1a780c28ef3009c00b477384b62462322c6650f520ee21cec0130f360a22117c39d0185052e6768cf30de208c4117833505420ebc0a586448ed7021c3b54769804a22723b2c6610c5a0c1217ec2fd0eca135c1268c4d187a24e43b9875b0caa1ab406c8013083e312c3b4876b12162ee421f84891a99))) (q (ReplayFast.packedGroup 6 0xa5423c85d905ae02ea058c2eb0f121f2c3a682ec813b0a1c13b4089872a0d24066404d98f202240268c7718ce02c428a811b187a19bc1798c74809b022463b8c6707fa31d41958bbd009a241c30d8c7d02a630f2026c32b177a31d42438c1d018631f42ad88590e7a095428587b90f8231746798d5119da0b3c2eb842906c20754026809d16a90cae63a8487038e31f4483855b183a00dc3308351018a0f241c082fd065619fa1fec08905e735e463340c38b56054c17e80c3066a071c3c98351183e2ecc60d82f30c650f2e33081a8865717bc38d429b919e0bf2063c65b0351022604480c7118231f2063cc77018e31d424389070ab620e41c186330f7a12e448087ee818f31dc00a829b018e2ef431f80d908b50a6e41c824997de230c2f28c7a83d3143c0c5c32b06a5053e1e58072828f121c2e9408985ce022409b814718ee2ef428a848f085a1ec4391886d18ba053c63a879f0a36112a0a7cbbd091e145421687ad0f1a357c6a28551084a023c6ba84c3095a171c2e785cd029e31f432e84bd0d4630f419a818a829f10842a8848f0abe30f406c81b918f60e0421d4147811231dc28a80c718ea121c48383fd18fa30f42ea80390542053462e40c78a2a021c2c180390e460f4462e833b114902260448c77183a31d4243814f177a07a463e80c705fa221c467855d028e19ba063c3330baa0b4c32e8bbd018e1b0c161855107e60d5c4938d44818f0a84368832b055e2d540668339018e2e020f4c48718ee156c209873d0392051e28587b919e633b4214814718ba1cb469085d703aa0cd4026829b16a9051e124814705420754397414f98ea121c04380370e4a31740f4849305fa1574474866f0f721ef4285878d093a0e0413d82a1029d127638d870905e1124e1d085d503ca02ac12b8551030e0a8e6a283490e5507a663a848718fa156c6a2850b09260a8c17e88cf03d200642fe8066854731d463e855b1a8a142c15183ab0391124e63a848718fa156c6a2850b006e2d540688b8105460bf446781e90bfa159a151c72518ba05e419a819881a3006c0e44089901231dc60e8089177a123c2498707075602bc11b850b16f61b4462e82a311ba034419a858a89272ef4247842116aa124c62e82a301b217fc481810489272ef4247842504920a842f5810586722e02044cc7d011e108404487d517022fbc2d68c3d03ca0414249849d07ea03542b4858105a10fd60b9851f084d04166ba807102a213542b68651020a0fd2044c421011203642ff890300590ffe04783ff08160b0c2db443b8b0610ec1e8867905dd1a0e24388ce8cdf121c1fe466b8a060ca2327c38311ad159e00c8567086d0226044863d806e005a31dc1d50f55146e2438c1d18ce14540ca851b024e2fba11ac6730469051e28581468c37157428945f38066193a2e5c3d3067d170e19a85ee8673006c19c45ad870611c22bac48f0329153e19d854f0a2a03722b8c68705910a26356862c85070a240fc80c50d621ab414145238a46077a295c4050e65148e23c87fd052a172c31144718abe356a203c3430b590c56044852708e20c521d7c55b11a10e962f98575039105b60318570813f04ac04f8c9a82571a3404f812b02da15643d0850b0902319c042806b194505b60318c9c8257027c2248c8a813f1a3404cc09f0132167c0958bf30ab203c4285852b190a148c60f412b8132202a04fc0990892323a04cc68d02b2101c2e1809f0756186c04c85590f42142c295848100d6302c1d78c32813f186c01a841f02da027c0958bef183a156419d850b074a22a463d412b8c3600d420f809f02da15643d0850b090201ac4548c0b186604ac3b4461b80c631dc6028559061a0094295889d1859026604c8c7c880f101c34682fc8b8711240318c91083e35fc64b85590b861e8227dc55b0d8911262ac867b0d261dca203c407193618ec30d8407083e35fc66184fb089230aa27dc33b0c1e13ea31dc4070c7603c420388048c77323c1278c748c37101c2cfc06319790d4e06682af06a5166e03e859b0b3e2212203c4070d1a17d60318c770ae318040788cc684eb0e04676857104e9174e30d81e88b7f021463b45ad863a0c022d2c33b10f115ae3bf863b1ad5158e0128477861a11da2b0cb8d004631d229ecbf900422e1a297cc1d004a2f8a275cc5d00462e1a26dc6bb1839114e5b88b5888971c0c275444586ca31f21c4c38917790ed65ac801b170d0eae40b863d16e50e7e633801f16b50e662318c5c86cb007c0128b4a85ef075c1c185610fed0bce1388d20859f123444a42c78b4a307215ac7d7177907a62b081c307061ef43c681e90a5d07760ee8c7c83cf12dc0f3412b85ce04aa144c6610be9099e04382888263082c3f5404b8b7e012a08fc11f026107d6211835e8183020c0604085841602120f3c537073d07763008cce83530f2429e83eb06c904ae18684528253180464a4127825216b426d81270ba503763d68cf31abe04aa058cc67022e3072056c5150676121c67583ab0f5a08442b140a787420bf2042c8c1016207d405680850baa0a84300846d16c9021606e8657014e175415a83a1010a17b447886db0cee1f8414487a312560e64359869e816302c40fa80ad074203742ea880903ba06a40f387fb015a175415083a106c61f3c3008ccb090e17b4478814d0f46) (q (ReplayFast.packedGroup 6 0x5f4047833c80d303dc03482fd0c0217945f44069808200741b087c1026a0e0c38e878f05e20cd4294830b06120cfc6a887f501ee090c15080cf00d2303a09ac4890385033e020871d0f1e14a41858309067e35441b087f500d217942cc4069891e18c431a80cf0dd201a207bc01d0e3a11dc3b7878f01960bf200ec01d06ca0074605801d17b60074020806d867e354438e878f0ede0c3403680cb05fa180421a82ef066a090c15080f7091213a443040f799be07d467140cb861a10d4177833507020904317824504fa086a036c1491a5a0e9c38e878f0ede0c3420c82ef0c0209f41c0862f05fa04d41ec84f10cd6338a00ec703003a01b411f817d00260cd421a8607062501b600e804100da2eb40658bab0cc615e43d483db1751032e020801d00da2eb45d0868310122ea2057cbdd07b62f7a036c30d029200043c6876d05de10641c0827d04f2004c6bf401d8082007411f817d0026023c19a871d05fa1e3c23082f900da24943038c1280db1e3c23083d90c0e304200ec06d003a02bc4928c04815f0074404833f1aa21c743c783610f820c343008925086a0bbc19a838104860a841fc8cdd0cda339200ec01d06b2230412186ed06f206042f085450af5007602080cb003a01b640482fc803b0f641c0806d185605246af8515128e1c84057818905d22da400e8c0e80db135c090806d03be00b2065c0cb071a1c743c782f1066a090c1208941055e096406640cb89ae048406582fd005a01b2065c0410e3a0f643c782ef061a00b40368c028133020411f4041813231cc04c8063008231b434b8c71019631ac2ad809f092d032e04c804107c2130a020c099008202040d2849a80831124020843701ee17d41d78697013231f2050c55100021cc419f8d5101de0ce4065845103aa02840dd81b281ef10dc04c869701ee0f842fa8c8717e604b426c82fc81ef02cc6418bc116ae09b45c24099813203dc64c416d87521e340b640f7813203dc5e8413d8abe0e0c1ff40f781ee026429c40f7813203dc600412585660b8a07bc025061a03dc35481de81ef00940c28099024a03dc09e8cb30316156c65a418b8066022c11f87d9196d04f6012847705f903de092818501321a5c0c5808b11e232d4186802516ba1c743c780f705da0e0419a871504f60a84659855b118e0cfc0ed8b951aa203bc0f480cb027a30e20c5c2fd11f60e0c198878f079a119c69c8b3e830b108404c8396824b026434b8cba8247023c11f40fd868a0d4a04cc099178e17d40c580fd013e026464d839f09f503f61528449013201041cf8123024a0a8424080db093a312407e8185184d0a96224809916b60104092848102460a8419c8b8884db0104155418b813205ee34b8ca28133026420f80d9056905b669683830abe09b40c582f0813305b404c80410d2e17d40bd82f7003e0a941d78041197e13640be833d85fa0cd41c186d685ef01045af8b6716c613640be818505fa0cd417b8b4e82f705b42fa80990d2e05ec00f82a5118e202a152c41f0c02081e06c8cce82f72d7c5b3855b0e061b120b6c44902da1a5c0bd418b8b86064a0bdc33d0316180402081250246036c447817b093a081c60489230dc2239a103c703025a17943ad417b96e60c340208063083e2cf40c2886901b22df45c8850509e605ea0c5c041024a120409180db054a0a842228b93093a315407e8c330a3a062c103829109ce18ba19ec041024a120409182a10672107c06c87dc8557048c24981248227181c007867709e2193425a84e111ea044c234855106790646155800f032108e611c885e814711a40514559803e2d7217ac23716f61f64246855105e9146e0598bf689df008c5c944dd80462e2226ac30d0fbd06be0f281ae86bf108c1af8592898702cc63744bd804a007c5a444ad906630c220cc30d08321d8a1c7c6df071d126e0598c78892f0e7c3624491822a0bf223ec023004a2dd21ffc3310fe234e21d8c101004e01d2198c30d0a510c862f28cc684e7137438c864a836306e42fd81b08167189c1fe841f1ac602ca08dc39b023619841d883c90e6e0d2c13942b18c121a720e3c6650f52071a139c3210ce6061c143827281670ff40ac80b281bf037c2c0424989e61c7a059c06318ce0ff4158809f016631f41248c768563319c63b8c7d0166112c5f7812d8706157c1b0871d02921f4c3c783a9025a0b22059c0b31879064628180cc809700ec24d85e7009624c2096c191025a14a2059c0b307fa027c46487a10922156210ec86f013d02ce22580b307fa17d463e855b043a1f645de421d8bea041601d88d08167112c1fe8c7518ce041443780b3066217a406140b3820a21bc016821d056202cc5df8c610e823082158cb5316861d045a640b3820a21bc016821d07fe060c059849708fa0ac425685510bca116c10044ad81160b443af84ee856320e43a08c5c81671d146ba85510ada02cc0ed421d807e0454036410581160ac4091821d0542036c2408105093b0cc42f48922820b2ef40828b5488fb2e8c5dd8bb302d20cec23e85e51785124e1508481067110ee28585e287fb0134639432b9a1e016216bc40105ad0bce211835f056907ae0f583a2823b022c08e42218c2e09ea026c0630099047608e857304410b5e208834104690b3e47881e883331954356819903be0cd431640c38ffa) (ReplayFast.packedGroup 6 0x31f424484130ab6142c22c869f0f7e01b2034c06918e901b619a854880d3179401e406587161b8a02ccd311aba13fc216403d807a0126404804d0cba1ea402440418aa215740538416807b013402c800b18ba0104210804d0bfe207c01e404180c631d40268c770082016632681df052a18ac30f83c10b4d010663e881f014100f638e8777007a120426986ef0d160a8467d82cc807b0cfc3268155087e165c48582a10d16200200ec489016e1e7c1b081c90b5e14cc3e085530aee025a005c01d00161c9c24d401d80c60072019c65b1a4d00760058727003a00f45ea8033197a1224212800b198a01943308255069e30b41a680410792313c0eb87d9108e34ec49d404185ce04c42f984bc807b00cc00e800b007a2f4c12a8bb50a2a01045eb82bf17b6156c2de8ba6808309545da8515120e19bc5ed81fd177100f601e800b04aa00cc00e82e70082009402c851900d221ac2f984da80d3122417385150c3601ac45585f308890166054800a8083002c1a782550cc20f2417e83d9197e15d461540339af2002a00ec01d004a300400e84490e05007600e803317a1007600e803d8e4e002a00ec033196a00f4019801d001601943008cb7197601042fe81a91966093447d87988083231c0698cd2807b00cc005842101a61f3a019c6750015007600582bf003a002c22e8cb3196e32d42468cb302a60a6a00ec837001700740058bbc803b018c00580330082013463e8c77003a31d420985151022307200ec041001600cc63e804d0246023c159803d03c630741c08585187a0134159829f03c60e54287801c806724940058c770082002c404804d18ea00cc17e86f10cba19342ff8801071e0af40c84033809a204430d8c1c8017002c1c4806880170164034800b008200cc036809910b501b60468489084a0194036408d8066158404c842500ca32fc247806d8432085c109825b0cf62784171823b13c90166034800b00660104212885b0ffa11e42dc85c10cf6140c02c8355040501a6036806905e501b6034800b0066010404680af0082002c03480cb17ae2f4c2438bd5032a01b2065c069030102365ea8bb9011a180407b8bd2811b20a4036c6d1176901a6034806d06bd01a60368c9d011a002c034806d0082044c1b087c11936122422c855b1946230407e406980da0104092806905f902360368041084a02343be8c9b193a07242ad817a811b002c097808d11e2032a097c06d0082049417e8c9b193a1a0c64f412580da044a07ec67b04b60b341b88787006612d4171818912361a4400984d303f61e5c2e081b08197143c065406d80c6002c092806c819f1ab416640cb868e03f2036c0410016032c067806d1806301c602848903921a0c2a8855b05fa05f4605406d8082002c06580cf061a01b447885dd01fb00cc1208253048501b618680cb0082002c01982fd0e3a11dc3c7818b00d9033e06782fd011623c428780fd100a1fec09782c6831317fc12d85f90cf5032e00580330c021c743b7878f0196057e2f28c0880171c0c005411d9936044e21080ef81b2164a057c08b047d00761a3823d0199002e0058041003a02bc077811303ea2f52089c11317b60b2c08e8bd682272a5c2278669084a1ad449286db0cee181c5ea84f102260cfc11b846b00ca2f5c67987bb0a1a144424384290472159208ec08b0239042e326815e81df02bc00e85e517a502be00e81f500820074334800b011602bc0c48489016e1e7c11b81c90a6616bc3dd8455096e16245878b611626143c3f48367101e0eb4237809101de0fdc08586ad105e03620c4c0af003a179465e40af8082007400580af091206540e485510ab605f404582cf186505f61d087e0815f002c045801d015e04764a9823e815f0104005801d0116179465f88f103d230ac31f84f112a619aa00ec0630fae010400e800b100a0cfc679848901161fec37e88f103d20b1a050c489039d014e15080a0803b002c08e86010082002c3fd808d11e20d840f480531861002e005839f003901a664d83d919390166310862b0ffd00760058c4900162f1c005804100b200740348c9b06c21f0409a8925194501a621283610f82326c244813500d2327c40880af1852065465840af85661bc429a8369098e129c34085e280d31a0c64e40598bca00762c9800b8e0601a400e800f00160bf402c8601030901664a980ae801701a400e803d0016010402c817d17ce0c3462882b303c60e0417783d1189e014c60c4059801e180402c818581b2302202cc71d0f1e0c3423b8185122601620c2cccb05661f0c0f140af88ee0c3438e878f001e18046bf843505de1e9c6734069803a0104034818505fa062431381f5015d06265ea868317a5061603481818c0203da034c041003a061417e818103ea18040068069031106063008149074e1c743c783610fa6123c01e800f0301062e3e183f8830b010400e8185001e1e6a0c2c03d001e00340058601030a08240fa81898c02302423b8cce830b05241d3871d0f1e0d843e9848f03030364663819504e6192c26a8be4815f00340a48601015e1e345f08331175d05f630081f518a503de21080d917b1033e40283d90ff501a61ed8cc080b31084103401d8e0603dc00e804100d22d045d0838302920d844ae878d0f822ebc178833502fa2eb402c85e5175101a600e8069047e)))) (q (q (ReplayFast.packedGroup 6 0x18c227820b1afe004c300817f192a1b6c33b86ad00e613c41ce830701b619dc2f683a10baa13f40ab80af058502266498089192e3234612890702fd0226649820b0c0205fc2278c8d192e325432a86ad01b2051c009839d05fa23c404481df04f6048c3d182c281131954044828882ff018c64840db85fa0fe42ae87c6818723c43d140bb8bb2239c23c87fd0b72167405d80c30202036a081c4bf0f6e0d8c148873e80bf017c22780050cc206a417e80850206135c2ae824d02721f3c2ff8013002a02640bf81cd18022e2c0de88408273198404287a9027207f40ffc29503be1bac3ca87a4827319840d4844f000a0bf409c83ab037504e6300855d1722008c3da83d9090224843eb410380be040c0318cb4820719843d48103027207f604c817f83be17641c384048207040c0dd813980c61fea081c06301f1017e3308005007a017c26b810303521edc15c808706c60ef46b88381027212fc1c880cd06861ac434f869d0a161b9c0fe84d7190e24dc0bf413989ae001401e86ef093e2e0c17e89371ab62fca081c05f000a00f4412844f09ae001401e866103521edc15c808706c60bf41c883bd1ae20e042c686ef090223a43de83a9027207540ff802f01c2040c3a480cc83ff001421b81c883fb15f424f86d9009d017e002866100be31da0f4c005093506ee1b087b10c9a1a5428b843f048a10a448888ac83671a0c66641a1800a319a0cec00505f9064e28a81950c7622f20c8c3bf0129060616083e700dd05ee15484f682cb0e0c2af8d2d0ae104960c380ea82470fac35c40df8a86189203fc07f020200bc25185d0800b001432a80d9081e037a07fc0d90032037e009857e814b0a3c33b81b305320a3c48483dd099a243202cc3a101561b0a004c4f50312032a002c26f0ef617dc02c8009000a2fea02cc26f02f60024115805901270f84147886f126a18bc1f282c305aa10ca02cc0a502f600241158123051e03fc49a862f07ca0b0c02c8cb9051e18bc1c0808f126a0a6400484f319320c446998b8b0aa216c46ba82d101be312a02cc17b011e15fc00c812502f60a3c49a80ff04560024091862f07ca0b0c047857f0032029402c800509e605ec147893501fe08ac00481230c5e0f9416180930666099c1308223060e16c4624409382f60a3c49a80ff04560024091862f07ca0b0c150808f0afe006404985250d7a088c12288ac81270a3c04981a1053223c40c0826104460c1c1b5837508f62d6c0fd8c2680b313cc147862f0702068414c842100122e2418887290daa0bbc6998b7d066a1e3c2a88d7f00b235d42558164814b00240c880a5173a32bc0108004832305ec0478009051e15fc00c80a50c5e0e040ce8c9c814b02940bd40ff884217fc32680fe82f709bc0bd8193032200240028cac832305ec004819303d2326a0bdc17b037604960928005851e0012092c0091941001609283070452088c0028245083609da0bdc063001206440bd81e9862204920bdc30f193a0a3c100855b02f5070e014857e836b326401c8b5a82f7328c387817a832700845c6412592520e04147812483231dec2fb41258322091417f40c1810e18f204ac07d0ecd020e04180c08013025433285ff001200540da831f032604920dac31b09760c020c9c3930696119209cc55d0325025604a83230cb607a414782990dfe06d449f82610e7d02561478095011e24d4317824b02de088c130813882df0c6c0e18716812b1dec031828f022209bc0ff809502de24e42fb823702921eec69681fd08ae11a431582070d4e301c3ec8ba6840f2f643ec8cca82df07fc04a828f0222018c49c8b5117ce01b4629409580c60a3c088826f189e24e45c78bd5180a05bc04a8381018a30b20ffc28f07f61cd418d8261044507f65af8c0300da33020b7cb8f189e356c602411187361d52060c02b02de03041ef8625053a2394267811083f713cc33e881283d30a1412e86fe83870b6427141bb9722008460441278676145409341b383662432067c0cf0052098c113874f065a0ddc16640cf84c6033a07dc0070006079407d41b985820ab20d9c3d50c2106be28e8447050211d424c41ad82da05220d2c08b0f05064619f82751251062e244848d196d032e045840501950626045828b11dd0606043818701950436043870500de132408640cb84f6032c13b417d8d4606e435787ec80b70ecc02d83d681af07bc30f40c1818205bc20685b901ae0f7a0bdc333189104c664d83e1193d030606085b907be1e143fe412f862e02f207ac33b01e904ae02c88ae824b06b41124123850a097421940fd810e191a07bc6e70bb503d6457851500b1034e312828d04ba0a5a065c285072a0332025c063009502de32a80f4815f04540d740a989de31f2053c02f0761026632a8406812f009c2cd4039889e04aa005c039001501a604087f8807b2ef40318c77007a01a4639408d9a4209c4443406981e200f4639815900d101b621887d310c501ae0f8856a80d300f4639806918fa018c22d819709721f4c24083610f42112a034cc75007a31cc1f0849a807b018c63b803d0016317201ec063007a01a4035804d007a1bc4036855103fd01b6378843b10b101ae03686550912113c356806b18e206a449b85131a8a1dc4611406b8912156c03585130a16319c20e8c1c80db195406c86ad0026) (q (ReplayFast.packedGroup 6 0x1254284814d089a153439d8c1c80eb0dfc62e812902a601f40de406f8c023172035c29907f901a60328b8f015a2df2032cc27193e327464d890719450186045827704f20e2c202405f801e1de202ec149074e10d43868132808f1ab434f83ef0bc500c63ea800f91fa00bc018807f004e00bc03f8825178a003c20f842100ba03940238c8e80bb00bc1144047991a028464b402782ae052a007c02f0062004c023803d001e06f41c684bf0c05003e0078047007a00bc01881bd0bfa0d243588604801f011c01e838d005e00c403f85fd0026003c0ab84bf0c060dbc1be8604801f00bc03f8047007a0e34018801300ba003c3018156801f003c0098027020e16cc03a405d805e01fc6128047178a00f401885fd0842100402e85ed05fa06f40eb82050a161ac4378869d066a0db41b588bf1086083c422405d8bfa35ac1ae81f707421922023c05d00be01740b8804680bb004c035809d09c9011e017803100fe107c00980a70b6613941a4806502ae013462f402f80ba011c0188049005e04042fe806900d60d240b886b100c2185c34e40698202004c68484ab00dd00be024805d0202011c0188015002600bc3db83630522045a017c3f5005d019605380770bfa1bc41584061801e004c0f6815d01c5017602e82950df50176023801300c2019402e80690b6e033202ec065043600c42118013004e023406683c3078a0f1c05e832f00f20172046c21b008e003c00a85fd069205c4358837302c21a74306864d116101a61a4817100d101e62d086c70a02178c2f087a5045901a635882ba80cb0994030810700ca104410140658ca60b92030c21b0026009c030840b020e0b4c16a82d9017202d42d4851701ad0186030821b007a108c21080cd00ca0a44371824d077601a44288215109901a610d8423084224e2030c0470bfa1ac41a4869f0a3e00540b8892f0216172403081ab03bd01860238171001e009c3b080150026009c08480d5039606dc135812e808f01fc2fe8027008e1004208805f0d6201e41b680610d3617643068637058501860078047004e00c402f807906de0db403d843f00ea0424358836b066a086c204850b0a820184034860c80f3107c3588423001e17f434f85c90bbe1c040bb818c80d3068c150810e80c3107c21186990bbe1484211841f0d8e168c0f7806110aa214442b85070d6e336202fc4230bfa107c02f823d0d3e172429680e70d95017e1bd837d014d011e2ec803100fe003c009802700d6086c02f8065080a011c13c8069030201e2023c423002a17f420f801305a609ac06683eb07e20fcc023406b8026009c0c38291032209e202fc2a1052a004c13c868f077600f4210842305fa017c3bb83cd0e3a00942978389181624e43278bfa80bf00f421082fd0842108c126805f19f6083202fc423084224ea023c17d024500c600780130352064c018809503fe017c08080e103e600542fe804703a60c0a02fc42105fa004c0358711083e108c10d842111f6093419a8d6b1092017c0eb8bd080bf108c20f8421176e30dc61a808d00be30e2035c21b007a108417e842300d630b45da8c33185614bc050406b8846086c2108939049a17f409c8bd503ae01ac42441398846086c2108939049a145443381f11092075c5e98d0102722f5a0ffc095035217f400a83050996004c0138391047502560c9807f001e009c04a8239063a0dd41b9807503fe0a5403441ff843607fa04ac411032610840d482fd084600542fe830106060db404a803d0436093414a893b041b2144425820d109900c60d480150bfa08fc018834104720c0211fc0c50352004c0138391070e08ee0668107050e0c620c9c42100fe323c21081a905fa064c03f8bc50452107c2ae8c8d01ca21820c9c193047606a4208840b0806004c1018101004e0c6211dc0150bfa08ec1808095812a08f61b7836d014d02561f180270bf603341de8094847704040078013077608e427186a1019908e61ba8373014d064e0c98229884601fc648419380fe107c0c98c8c81c3003c00980e0832701fc0628c25084206a417e8229002a17f418283350c362f1408080e5001e004c0c940e187d60fb4070422980fe1084647422781ce1a7a0d4c5fd035108961f0809e844703344958234843f094410f828f05fe1d2c1ad822284370014042803c83030f9416a82c282b732342508bc4822f06041d14031880200c408b815a80a3014410d415b868205c40b0875302b5078e20281e2843709e413d82930809078e109827a82df088c37f816e82f7023c3a4817b03c6085e2db821282f70adc047852b052605ec317421390020fa43a4852a840f06f463141fd810e1cd413d80470605054600a836305f617fa0a5c0b318c5042e01883490dd9025e32686570cee23d4192814b052a0cda03fc24f001501f6378810a805f040403e802f03ca054403f847f092a025c25941d1800a0cec01e856f05d901260e88085000a01220e8c6b5017e001404280b3000a021401e84a118f107363d285a70c5502fe0028c73010a32ea028c387072214aa027c2b906c60144027849f017e15f401781d080a3014424f80bf05721edc36486190c8506f60ab820b0015055e6458089811203c409440898112051e64780db884202be06c81288113324c0448c8d015e121c612860102fe32542e286e4815f) (ReplayFast.packedGroup 6 0x87c0054003800601d2004c00900ee311a001c007011e000c0ec8c9704de2e1c147811104f2311c1c0847117f1000e6458075011e0024646857f000e01d426b8019000600ac0148b8716b22fe42f28c9512660c440fd8c250d82017469684ae80eb036c26b803d009e052a035c0091919017e043812480a7002c103404784362ec2020c3b918e500be32a8046802b00140174011800e017a006c0070e250026004800d083e036433a8092801b0f8462e8675037900260038c8f00c632442128009184a00345c38011013e2d641da80150aa215741538c4700b217541d0805302b5005601f806300f23242008c063002a14f40084015991e32442ae82a702a6311a008cc8f00c6066c648400d800e0024612803f191e018c648841f01021de400b8453005602cc0208c8b1a760032004c6750011003615388d08013027c2298b591916018c648841f02920e9c5fc81690492036464a4007801a01f40448075000e324c00480111182325c483814680230024212800700d50026044807d001a323404e807f05323172003c00d00fa022426b8015000e32341f080091afe0a9a004c00d011201f413f8007191a089422983e111a6323a003c011000e01ec0048075011201ec03e800d17f2027413f8c95062207ec0678b5880f701f40068c5d002a02ba02ac039192d0046044827f09ae23cc03a400d814e00145f780a70022300404e805500ea0cec04486010eea1e341768307014e135c00686f3181101560538011013a01d419d800504fe01541188bef180201ec123886d168e08745d3407b8022001413f8bef1802301c11287030e390156053809d00ea0cec3c782ed000a01541184011813a01d419d8005016a08cc11880110f1e0bb402ac21117dd004612282a100ea022428a809d0676003400380111aba0edc21586fd0e16050c21f848103aa03240b3805501d601ec5a240b580ea022428a809d06761ddc3ba8d5d076e34c43c6842b0dfa04fc385879109be0bb429b84b10b6a161c33c80e2814f027403a833b011202d428a80a70eee33b436740a7800a02d4053804d00ea022404e833b0a2a037421684810c15029e04e808900ea153c19d851501ba10b4258827f09ae04dc09080a70a6e049c0cf81830ec602f43c4878f088636546768d310f661c2c11984df0b7616d40f040b5813a01d419d80050eba02d205ec09d00ea0cec31440b580ea09fc01e8c7309360894076843916a9029e04e80750676022400685150f221b943e587d30902365467683d1028a08cc29d81d0813b09fc14c8c67002a03ba04ac2b9042e0d8a046c2b9121d02260318089011a09fc03a81370242209c00a860101b2304a044c08918ee023603e80051921022613f8c9d0416002c648830d004a227403ac0750112001441f883510621e740468119010a158c664408980ea01f40468119192101d604680750112025405e811904fe00140598085022a003404f82fd12721c0c04e88d11935027600280b304fe027c381800d11a21c0c0428c0308ee330a04ac089011a01d400280b3010a045404e80a7012a0bf2059c03d0942126a04ac005075602545b984771725025608a8119127209fc04f80050756234c5af853f0129029e13f8075013a02340448005075604540068c4905be326a04ec08d011200141d58075022a09fc22783e11012126c04e8c490262328c053804b178d029e13f87cd122a183c5ad409d81122024002807507c2126c00a8601030a03c406b84ac811301f40038011011215fc62e408984fe01f4645807500ff09fc00681bd07c20104647407580fa005404e807f0112029c105807700ea325c3038128814f001c008857f011201f4053809d002a2fb401e804d01660d8c3c785ff0702344c45c40a7814e022613f80050112319c002808900fe00545f7804918fa230c06c8c7a8113027403f8089016a005430080e1030a184c32f40e18c02021400280150756233c3f1870f0aaa08dc24284830a1a163c3ab818f01c2038e55783ce81c3180407040b581120214002807f011a045408c8015016a02f430080d501c3036406bc1dd0b5a2e4206ac60102bd02f603e80b98bb223842dc8639017502d60428c03198624e4402830d07060cc4260878b09e22412044c0150c020364355407f816a00140468115023202e405e808900fd02f600a80d90c0212b205cc005092102d603e808d022a311a059c07d01ca1c72053c07d04fe322a04ec08d022a312c03e827f193230046468005017e31cc19883b909d9025e32a8164812b31346018b8d11fe330a046c00d000e023400282e11849023600a80d9058d0226027803c80ff02cc621407d8882002a03cc3b511a101de03b8d79191501de6458c8d191e01e403b8bc480f3323c64680790c8a325a03cc0790d6a31746498907184a18043308351018a0a2464a407998ba021c2ae87b700a2054414a84eb128e309416b812880eb317404482e70d6a060c03a8c8f00ee1dac5e2407781ca0f6203ac0db18b9010622782e7013e118c10580630112234402082a6804f025c013403986fe00e40058074807300e400289250b7d00e603b821b010a001440481530d6a31d45aa8039017e0134326865d0de214d43a4838f037101de10d8085000a054c35a804518ce056405f804d0c9a197437885350f8a0e3c15082c10902))) (q (ReplayFast.packedGroup 6 0x2d845b38b5f0ab60b2c0e4894716c612040168b4e80fb0164004800300aa00145aa8b6716be18045b2807702360bf4081832b16c500260018009000a112a013c3e1004d008603b8409039a0082020c65b00ee024a007c003000a31cc3e7800f008217946594079811623c4021404180c632d400180bf0ab600146398c010c0232e418680410b7a10d428583350c29010e0f186b30e8d003e0318c99196a000c05f800518e61f3c32d800f00f2349c659400f800600146398b5d001e32cc0bd8042801f018c001800518e602fc65a8c990f9e031c625855f00f62f4403b80d90026003c028818b119d01e6031800518e6156c35a844f0456011412386610f9e17fc03b86ad018e0e741268269109501ae009805080bf018c02a800507020e6c17e89391ab50166031804f004d003e23e800f0ab101560e3821a805f01c40f58704805b0ae4043803702c61902014c029000601640428027001632fc6668c9f061a16540318055198900a6016800300b20214013800b005200bc64c8cb319760c343e7805580060014356865500d20cd4176878f1a62065c278832906d61a12017c00300b20214014800b004e00b4012800500d60c340178cc3100a017c5c685ad05fa1ab432a805500df0cd4034c5c90d3a18b4110405591ba0bb45e9878919da0bac119850b0a2a0a843a88071185500be02c8029000600b40358085000a02b4017806f0022015402f81dc805f000c02c802d0052002c03580ad090e0c340428025000a08ac494838104f601a413c82d3059605ac16181dd0a1600ba034c003000a009c00580250d060bf424384d7010a01a43da82cb0aa202ac61940698006021401380c300d10156001800b010a135c243855b1a8a142c3da8025118e0014013868305fa01ac056807916d6015403440798c02000c042806f00aa017c5ec406f8c02000c042805f186101ae001808509ae002c0128027000a326c65180650d06121c463855b05fa2f1c3da8d451712142c0188054805301ac64e8027005a326402c800b004a164c32c8029193501ae0018059010a01ac0318cc880d7009c02c802d00160c3400180250b3e021403187fb196a2c4c587848700be2e3c3da889d0e8605540b585530aae0e1202fc19900050156013803703ca026c21380670be217840ba84a500bd00b600180050bea00b4013800b00b20154078859480ab009440586010006021400280f117b2231c0ee402d80060014013809f011200b400580590bb2077c150838100aa0c34177878919da107c001860112ae03645b2405983d2000a013c003000a010c013803c80a7232429383150ada35d2021c5e5008635e42c9404380c6002c021886f000608ac05d880908420014300832101b217fc3e78b91199e03d42d682c718a6023c01b80fb03ca23c4464802d02e605c4293805e8087014c6bc804300ab03c42c940538086002c0788003061a20240318025000a18046678cc7025a227462981af058d010e2f2800b0086000c0128005056a172c2ca40438bca1f3a013c86f07f9002e0058003000a035428d400b8016300a010c3430d6201ba005cc07000600142278021004e146c02187030d060bf4045800b120e156c24380850c0230240c28be30d5a0e744638d45174e142c21381e5016e05e404d817500f9010e010800b004e156c2438003000a146c3008185002a1ed45b9402780c63012010c003000a146c3008c01083e0612005c003000a146c0428c0a8013000c00280310755000e001821f0016000e010800900d6000c6478027090212242438bc51242014a013c021004e03940bf8003191e073c02a403983ca0ae42ec810c8043010c01c8021004e324c03f8b868087009c04581c301220ed401c802702fe01ac0018c8f19262d642438195059603446128c970aa2016201cc021004e09bc04e8bc50312032c12f83b5170e01ac0018c8f0912009c045806316b201e406883a1054d009e0018021004e00e464b826f0149009e00180210072325c0048026807300e401080ff00060bf41cc84eb02fe01ac0018c8f006200445e2861b184900e60bf8009004205246458097188d0026010865b0012103c02140098042031c173800902fd00860bf8c95004200e46238003191e15740358003191e324c24384a917f100e60108129007200f461d83630f6e0e040018c8f0aba0a545bf8d5b17d900e601c877b16b100e6022802100c6000c647826f076a311c499870e80432fe40018099192a018c0108039054e06fa04ccb87025209bc62e407b8cb6024c20084110812003418e807b01320e041b886d30d0a13c43e8409d851e1eda03fc08b0006323c074828d0eb2189419380df01a6098c1ca81a5178a114c150807e8053121c0e4816b0a1615440144007800e06b204cc0070445024e00381fc80b3001c02c408f800e0302044c00701f9020e003816c80ff001c17a407d800e06c203dc007046901e600383a480ef001c04c4075800e08ba037c0070ec9010e003804280cf001c12b4031800e00c2015c00700cd00a600382c4802f001c00b4003800600a464881f5005501760e282d0805700a464a806f0052023c147808304f20e04015805d00ea07d464a8c8b17f22e1c22f8d1280eb023c147827904ee047c0b7405d800600a4648402b800e023c001802904123242001c0030053) (q (ReplayFast.packedGroup 6 0x23540038c1c80130004006800b000600140088c75009231f41c180130aba00f4043800909420d8c3db82b9001e0ef420a8c1d006e00bc04184810f7a23a2008c06300060014005803d001a060c404804f00960ff2005c00b00060214009800d0306002400a801103be13e414a83bb0782188c234855500e62012008c015001a002c001808500260014008841f001e005c0ee8cc3037606ca00bc06300160034001871d0f1e021400a893b0c02000419880168023018c00a800d0006021449d86010016004c000801b002204f400bc01306c21c7410081db0fa620643c78531002d006e06c8b908023000c042800500210056005871d0f1e005200bc013000200342af8383059214a435f859100b500562108003010a0004006800501aa0cc4008c0d903b9002e0018085000a002c00a844480170024005800f004e027a005c023004a000c04280010026003400a8b93006200440238c33001603d466140158002003400983830c02157c0118025043214a43c7878b079a20540794001802600340048003000a08ac0008019002e007c011839f09ba01d400a802b0022003c5e38c270c3602e464d40178012068400140018012000c0028c67001204740098003010a00240068017178e328c00081a70e3a1ddc4718afd16020f642aa88cf036a122c12381e700ad005e0018085001a004c0048ca30abe005c64d801b020a003a00dc009001a004c00b8c9b06c21f0446784810c66248464f40178012044a009c0630012000c0028c77193a004c04082950bb216941508c2d08da00445b0401380c6000c0028c7700123274006808519920e0c3008cc701f2005c007871d0f1e195435680d903760bc4009806e802f000c00285f4801b018c0018009001a3274010801b097a005c30e8c2c802f018c0068021003612f40018005002e17d40078cbd010a33246278b13161e04dc01a801d17a9006e031800d00421fec32a85ff0d5a0e7462788f10012000c64e808b010a005402180f900d21c4430e80cd069230b200bc00d004218040318320801b00340078027004218040018005001a003c03f808b002e002404f8029003600840428ccf19822d942ad824711a200fc33882c6801b00843008033066a00b40018029004202146298ccf186200345ec81790a16147c0298cc10ab635142408487107601c2006c029005a30c40068003004202146678c53014233042918b91067e0f4c4788ccb039a05ec326827d16ca028c02e400d801a0082019c02d000600a401080850c02333c61880330a1600e4660804117b20284006c01f00460032020c021003618040148c5303ca00dc0bc834906ae022c001887900ce03340c386a4807300a4010801b0006180429188af1722008c38e40338042006c0018601005200cc0958cc0806700a40018021010a006c3008ccf0826156c5ec8d451a4a121c1c08363199500b6014801b0006008404280f50a2a18046608ccf015a104c2ad8ccb17b2207420a40298036000c078800f0d5a00a419d8515016100a632a8d2700fe022c004802900f2018c32a8d2700fe022c00480290d5a000c078800f003600840428005089600b46198b4f18562f8c0508247176a11cc15c833512161bdc113402d8caa349c03f808b001200a406c86ad000603c400d800500660cd41a4802d10f21f940a740338d5a003c32a869f0d3a142c28f86f909a200cc20882db00c100ce35681c1087a242a016c34906ae1014066813b0a8d006e01686551a4e00840048bfb004a00b4019801b007100ce0168033007303c4007403380c600240198c27000600840428ca31936156c032808d0e3100ce0048c49006600d60f2808b001200a403383630572084c01c40338006008404280091946326c2ad8bfb004a006c0cd800e805b00242c9802180c6000c002803d001231dc61e8c67093602cc02c854b0f6e0d8c15c800f18ea31f41c0838b072a156c20a8c1d085e01c416e84810546033200dc003043600245e38ca30142326a00bc41f0032112c01a8016801319d4004400b800600142ae88610c3602a422280111865002600d800900ee01ac06c4009805a00840048003001e0154002800b17b62f4c5eb8907176a199c03f83890655002e0018005001200f40198025001500ce031800f004200b40018055000a006c0638939006601fc1ec8283185500ce38c8513091e32fa016c03300350086031801b0cb600846938cbc8043018c0048bd5089e000c02a8cc9000a00f4007802100fe04d43e087af18090086063801b80c6006c0018055000a002401e800f0fae1fec0ee84890ab61c6467f8459058e142c33080c506a21ef41c080f70d45006e0018005001200f46bc8804801b2d940088b9080130024007800d00b20104031801b008a000c02a800500421fec40281dd0ab6251c163802d0b2a1a0c1e582fc805b021c001822b0f6e0144262814103f10086031800300aa001463b8c7d18ea31ec2ad806d17dd0036007800300aa0034330809300ee18045c88295004100360018005009a20945c04009801200b4031805900621984001807b171e301402f800c80f70f2c03180030cc201f402c8055127201fc11b81bf0eae01ec69c8381001b0034049407b8062000c02a8b9300f62e4203fc19d000501f60438095001500b6031800f00fa0024001805500b2) (ReplayFast.packedGroup 0 0xc002800d00260004005803d009231f41c18009009a003c044803b0032))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24825 : (runProg 6 (evenMask 217) (s24825,get4 s24825 0) p24825).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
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
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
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
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h34 h50 h74 h85 h98 h116 h118 h123
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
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
  have u117 := (R u118 (R u113 (R u85 Z2714 85) 113) 118)
  have u54 := (R u118 Z2734 118)
  have u59 := (R u123 Z2999 123)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s24825 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z3831,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R u48 (R u32 Z797 32) 48),Z5511,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1644 96),(R (R (R Z7248 u34 34) u74 74) u98 98),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u50 (R u49 Z2531 49) 50)⟩,⟨⟨(R u85 (R u65 Z226 65) 85),Z4756,(R u85 (R u65 Z226 65) 85),(R u85 (R u65 Z226 65) 85)⟩,⟨(R (R Z1120 u21 21) u54 54),Z6066,(R (R Z1120 u21 21) u54 54),(R (R Z1120 u21 21) u54 54)⟩,⟨Z1977,Z7539,Z1977,Z1977⟩,(R Z2993 u114 114)⟩,⟨⟨Z380,Z4952,Z380,Z380⟩,⟨(R Z1304 u81 81),(R (R Z6495 u34 34) u98 98),(R Z1304 u81 81),(R Z1304 u81 81)⟩,(R (R Z2184 u74 74) u98 98),(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R Z617 u74 74),Z5062,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨Z1466,(R (R Z6949 u34 34) u98 98),Z1466,Z1466⟩,Z2346,Z3530⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3876,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z930 u81 81),Z5727,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7313,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u118 (R (R Z2783 u114 114) u117 117) 118)⟩,⟨⟨(R Z269 u5 5),Z4840,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1148,Z6156,Z1148,Z1148⟩,⟨Z2022,(R (R Z7694 u34 34) u98 98),Z2022,Z2022⟩,(R u123 (R Z3050 u115 115) 123)⟩,⟨⟨(R Z455 u74 74),Z4979,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1340,Z6576,Z1340,Z1340⟩,(R u123 Z2229 123),Z3327⟩,⟨⟨Z652,Z5143,Z652,Z652⟩,⟨(R u85 Z1512 85),(R Z7038 u74 74),(R u85 Z1512 85),(R u85 Z1512 85)⟩,(R u112 Z2385 112),Z3616⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4172,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z986 u81 81) u115 115),Z5849,(R (R Z986 u81 81) u115 115),(R (R Z986 u81 81) u115 115)⟩,⟨(R (R Z1839 u34 34) u52 52),Z7404,(R (R Z1839 u34 34) u52 52),(R (R Z1839 u34 34) u52 52)⟩,(R (R Z2836 u115 115) u117 117)⟩,⟨⟨Z300,Z4913,Z300,Z300⟩,⟨Z1194,Z6264,Z1194,Z1194⟩,⟨(R u48 Z2050 48),(R (R Z7745 u34 34) u98 98),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R (R Z3131 u53 53) u57 57)⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5001,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1389,(R Z6731 u74 74),Z1389,Z1389⟩,(R u112 Z2273 112),Z3399⟩,⟨⟨Z693,Z5225,Z693,Z693⟩,⟨(R u96 Z1549 96),Z7091,(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u112 Z2429 112),Z3670⟩⟩,⟨⟨⟨Z177,Z4648,Z177,Z177⟩,⟨(R u116 Z1030 116),Z5974,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1912,Z7494,Z1912,Z1912⟩,(R u123 (R u113 Z2934 113) 123)⟩,⟨⟨Z347,Z4935,Z347,Z347⟩,⟨(R u96 Z1245 96),(R (R Z6364 u34 34) u98 98),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2110,Z7812,Z2110,Z2110⟩,(R u118 Z3201 118)⟩,⟨⟨Z562,Z5020,Z562,Z562⟩,⟨(R u32 Z1420 32),(R (R Z6841 u34 34) u98 98),(R u32 Z1420 32),(R u32 Z1420 32)⟩,Z2315,Z3454⟩,⟨⟨Z748,Z5319,Z748,Z748⟩,⟨(R u32 Z1582 32),Z7171,(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u112 Z2473 112),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3860,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u112 (R u96 Z823 96) 112),Z5597,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1648 96),(R (R (R Z7254 u34 34) u74 74) u98 98),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u116 Z2674 116)⟩,⟨⟨(R u65 Z233 65),Z4768,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u118 (R u85 Z1125 85) 118),Z6098,(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨Z1990,Z7551,Z1990,Z1990⟩,(R Z2998 u114 114)⟩,⟨⟨Z392,Z4966,Z392,Z392⟩,⟨Z1309,Z6524,Z1309,Z1309⟩,(R (R Z2188 u74 74) u98 98),(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z628,Z5068,Z628,Z628⟩,⟨Z1499,(R (R Z6982 u34 34) u98 98),Z1499,Z1499⟩,(R u48 Z2350 48),Z3555⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3881,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z934 u81 81) u114 114),Z5744,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z7352,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,Z2795⟩,⟨⟨Z285,Z4862,Z285,Z285⟩,⟨(R u85 Z1178 85),(R Z6178 u74 74),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z2026,Z7702,Z2026,Z2026⟩,(R (R Z3077 u52 52) u59 59)⟩,⟨⟨Z474,Z4985,Z474,Z474⟩,⟨(R Z1354 u74 74),Z6600,(R Z1354 u74 74),(R Z1354 u74 74)⟩,Z2233,Z3335⟩,⟨⟨Z659,Z5147,Z659,Z659⟩,⟨(R u32 Z1521 32),(R Z7045 u74 74),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u112 Z2389 112),Z3644⟩⟩,⟨⟨⟨Z153,Z4236,Z153,Z153⟩,⟨(R Z1015 u52 52),Z5865,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u116 Z1854 116),(R (R Z7434 u34 34) u98 98),(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R Z2865 u52 52)⟩,⟨⟨Z320,Z4923,Z320,Z320⟩,⟨(R u32 Z1215 32),Z6296,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2065 112),(R (R Z7753 u34 34) u98 98),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3147⟩,⟨⟨Z541,Z5007,Z541,Z541⟩,⟨(R u123 Z1396 123),(R Z6757 u74 74),(R u123 Z1396 123),(R u123 Z1396 123)⟩,(R u112 Z2280 112),Z3425⟩,⟨⟨Z705,Z5263,Z705,Z705⟩,⟨(R u96 Z1559 96),Z7119,(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u112 Z2433 112),Z3697⟩⟩,⟨⟨⟨Z182,Z4696,Z182,Z182⟩,⟨Z1036,Z5994,Z1036,Z1036⟩,⟨Z1924,Z7513,Z1924,Z1924⟩,Z2946⟩,⟨⟨Z351,Z4940,Z351,Z351⟩,⟨Z1255,Z6374,Z1255,Z1255⟩,Z2131,Z3226⟩,⟨⟨Z567,Z5031,Z567,Z567⟩,⟨(R u32 Z1432 32),Z6859,(R u32 Z1432 32),(R u32 Z1432 32)⟩,Z2330,Z3460⟩,⟨⟨Z766,Z5362,Z766,Z766⟩,⟨(R u96 Z1602 96),(R Z7199 u74 74),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u112 Z2477 112),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3866,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u50 Z898 50),Z5658,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R u96 Z1652 96),(R Z7269 u74 74),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩,⟨⟨Z247,Z4775,Z247,Z247⟩,⟨(R u85 Z1129 85),Z6112,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z2004,(R (R Z7590 u34 34) u98 98),Z2004,Z2004⟩,(R u123 Z3032 123)⟩,⟨⟨Z404,Z4970,Z404,Z404⟩,⟨Z1317,(R (R Z6542 u34 34) u98 98),Z1317,Z1317⟩,Z2200,Z3319⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5091,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u85 Z1503 85),(R (R Z6998 u34 34) u98 98),(R u85 Z1503 85),(R u85 Z1503 85)⟩,(R u48 Z2360 48),Z3561⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4056,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5752,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1798,(R (R Z7359 u34 34) u98 98),Z1798,Z1798⟩,(R (R Z2810 u51 51) u53 53)⟩,⟨⟨Z290,Z4903,Z290,Z290⟩,⟨(R u85 Z1186 85),(R (R (R Z6196 u34 34) u74 74) u98 98),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u48 Z2035 48),Z7717,(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R u123 (R u116 Z3087 116) 123)⟩,⟨⟨(R Z480 u9 9),Z4992,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R Z1358 u74 74),Z6620,(R Z1358 u74 74),(R Z1358 u74 74)⟩,(R u48 Z2243 48),Z3372⟩,⟨⟨Z666,Z5189,Z666,Z666⟩,⟨(R u32 Z1531 32),(R Z7052 u74 74),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u48 Z2403 48),Z3651⟩⟩,⟨⟨⟨Z159,Z4452,Z159,Z159⟩,⟨(R u116 Z1019 116),Z5872,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1873,(R (R Z7449 u34 34) u98 98),Z1873,Z1873⟩,(R u118 (R u116 Z2878 116) 118)⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4927,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1221 32),Z6316,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2073 112),Z7769,(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R Z3157 u117 117)⟩,⟨⟨Z548,Z5012,Z548,Z548⟩,⟨(R u123 Z1402 123),(R (R Z6783 u34 34) u98 98),(R u123 Z1402 123),(R u123 Z1402 123)⟩,Z2295,Z3434⟩,⟨⟨Z721,Z5267,Z721,Z721⟩,⟨(R u32 Z1573 32),(R (R Z7128 u34 34) u98 98),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u112 Z2437 112),Z3704⟩⟩,⟨⟨⟨Z186,Z4733,Z186,Z186⟩,⟨(R u85 Z1082 85),Z6026,(R u85 Z1082 85),(R u85 Z1082 85)⟩,⟨(R u118 Z1953 118),Z7521,(R u118 Z1953 118),(R u118 Z1953 118)⟩,Z2962⟩,⟨⟨Z356,Z4944,Z356,Z356⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z6408,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,Z2136,(R u123 Z3248 123)⟩,⟨⟨Z599,Z5036,Z599,Z599⟩,⟨(R u96 Z1446 96),(R Z6906 u74 74),(R u96 Z1446 96),(R u96 Z1446 96)⟩,Z2338,Z3500⟩,⟨⟨Z772,Z5376,Z772,Z772⟩,⟨(R u96 Z1606 96),(R Z7206 u74 74),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u112 Z2481 112),Z3823⟩⟩⟩,⟨⟨⟨⟨Z35,Z3872,Z35,Z35⟩,⟨(R u50 Z903 50),Z5704,(R u50 Z903 50),(R u50 Z903 50)⟩,⟨(R u96 Z1656 96),(R (R Z7297 u34 34) u98 98),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u118 Z2776 118)⟩,⟨⟨Z262,Z4788,Z262,Z262⟩,⟨(R u118 Z1137 118),(R (R Z6130 u34 34) u98 98),(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z2015,(R (R Z7688 u34 34) u98 98),Z2015,Z2015⟩,(R u123 Z3044 123)⟩,⟨⟨(R u65 Z447 65),Z4974,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1333,(R (R Z6560 u34 34) u98 98),Z1333,Z1333⟩,(R Z2214 u59 59),Z3323⟩,⟨⟨Z647,Z5126,Z647,Z647⟩,⟨Z1508,Z7015,Z1508,Z1508⟩,(R u112 Z2375 112),Z3589⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4084,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z970,Z5830,Z970,Z970⟩,⟨(R Z1814 u115 115),Z7366,(R Z1814 u115 115),(R Z1814 u115 115)⟩,Z2823⟩,⟨⟨Z296,Z4908,Z296,Z296⟩,⟨(R u85 Z1190 85),Z6240,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u48 Z2044 48),(R (R Z7738 u34 34) u98 98),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3109⟩,⟨⟨Z518,Z4996,Z518,Z518⟩,⟨Z1368,Z6692,Z1368,Z1368⟩,(R u48 Z2254 48),Z3392⟩,⟨⟨Z670,Z5208,Z670,Z670⟩,⟨(R u32 Z1535 32),(R (R Z7072 u34 34) u98 98),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u48 Z2408 48),Z3663⟩⟩,⟨⟨⟨(R Z165 u3 3),Z4512,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨(R u116 Z1024 116),(R Z5962 u74 74),(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z7454,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,(R u113 Z2927 113)⟩,⟨⟨Z335,Z4931,Z335,Z335⟩,⟨(R u96 Z1236 96),Z6352,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2084,Z7795,Z2084,Z2084⟩,(R Z3184 u54 54)⟩,⟨⟨Z558,Z5016,Z558,Z558⟩,⟨(R u123 Z1406 123),(R (R Z6808 u34 34) u98 98),(R u123 Z1406 123),(R u123 Z1406 123)⟩,Z2311,Z3446⟩,⟨⟨Z739,Z5305,Z739,Z739⟩,⟨(R u32 Z1578 32),(R (R Z7134 u34 34) u98 98),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u48 Z2463 48),Z3719⟩⟩,⟨⟨⟨Z190,Z4745,Z190,Z190⟩,⟨(R (R u85 (R Z1093 u81 81) 85) u117 117),Z6040,(R (R u85 (R Z1093 u81 81) 85) u117 117),(R (R u85 (R Z1093 u81 81) 85) u117 117)⟩,⟨(R u118 Z1960 118),(R (R Z7527 u34 34) u98 98),(R u118 Z1960 118),(R u118 Z1960 118)⟩,(R u50 Z2966 50)⟩,⟨⟨Z374,Z4948,Z374,Z374⟩,⟨Z1290,Z6440,Z1290,Z1290⟩,(R Z2161 u34 34),(R u123 Z3255 123)⟩,⟨⟨(R Z612 u74 74),Z5053,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u96 Z1456 96),(R Z6910 u74 74),(R u96 Z1456 96),(R u96 Z1456 96)⟩,Z2342,Z3506⟩,⟨⟨Z777,Z5459,Z777,Z777⟩,⟨(R u32 Z1635 32),(R (R (R Z7217 u34 34) u74 74) u98 98),(R u32 Z1635 32),(R u32 Z1635 32)⟩,(R u112 Z2485 112),Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3854,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u112 (R u96 Z813 96) 112),Z5561,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1645 96),(R (R (R Z7249 u34 34) u74 74) u98 98),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u116 Z2671 116)⟩,⟨⟨(R u65 Z227 65),Z4757,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1121 u54 54),Z6074,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1978,Z7542,Z1978,Z1978⟩,(R Z2994 u114 114)⟩,⟨⟨Z385,Z4956,Z385,Z385⟩,⟨(R Z1305 u81 81),Z6500,(R Z1305 u81 81),(R Z1305 u81 81)⟩,(R Z2185 u74 74),(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z618,Z5063,Z618,Z618⟩,⟨Z1485,Z6951,Z1485,Z1485⟩,Z2347,Z3531⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3877,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z931 u81 81) u114 114),Z5730,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7319,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u118 (R (R Z2785 u114 114) u117 117) 118)⟩,⟨⟨(R Z270 u5 5),Z4848,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1167,Z6160,Z1167,Z1167⟩,⟨Z2023,(R (R Z7696 u34 34) u98 98),Z2023,Z2023⟩,(R u123 (R Z3051 u115 115) 123)⟩,⟨⟨Z471,Z4981,Z471,Z471⟩,⟨Z1342,Z6588,Z1342,Z1342⟩,Z2230,Z3328⟩,⟨⟨Z653,Z5144,Z653,Z653⟩,⟨Z1515,(R Z7039 u74 74),Z1515,Z1515⟩,(R u112 Z2386 112),Z3617⟩⟩,⟨⟨⟨Z139,Z4192,Z139,Z139⟩,⟨(R (R Z988 u81 81) u115 115),Z5852,(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,⟨(R (R Z1844 u34 34) u52 52),Z7407,(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,(R Z2838 u115 115)⟩,⟨⟨Z308,Z4915,Z308,Z308⟩,⟨Z1199,Z6280,Z1199,Z1199⟩,⟨(R u112 Z2058 112),(R (R Z7747 u34 34) u98 98),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3132⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5002,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u123 Z1390 123),Z6734,(R u123 Z1390 123),(R u123 Z1390 123)⟩,(R u112 Z2274 112),Z3412⟩,⟨⟨Z694,Z5230,Z694,Z694⟩,⟨(R u96 Z1556 96),Z7092,(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u112 Z2430 112),Z3672⟩⟩,⟨⟨⟨Z178,Z4656,Z178,Z178⟩,⟨(R u116 Z1031 116),Z5980,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R Z1920 u117 117),Z7497,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u113 Z2936 113)⟩,⟨⟨Z348,Z4936,Z348,Z348⟩,⟨(R u96 Z1247 96),Z6366,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2112,Z7816,Z2112,Z2112⟩,(R u118 Z3202 118)⟩,⟨⟨Z563,Z5021,Z563,Z563⟩,⟨(R u32 Z1426 32),(R (R Z6844 u34 34) u98 98),(R u32 Z1426 32),(R u32 Z1426 32)⟩,Z2318,Z3455⟩,⟨⟨Z749,Z5342,Z749,Z749⟩,⟨(R u96 Z1599 96),(R (R (R Z7178 u34 34) u74 74) u98 98),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u112 Z2474 112),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3861,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z883,Z5603,Z883,Z883⟩,⟨(R u96 Z1649 96),(R (R (R Z7256 u34 34) u74 74) u98 98),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩,⟨⟨(R u85 (R u65 Z237 65) 85),Z4769,(R u85 (R u65 Z237 65) 85),(R u85 (R u65 Z237 65) 85)⟩,⟨(R u85 Z1126 85),(R Z6102 u74 74),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1992,(R (R Z7578 u34 34) u98 98),Z1992,Z1992⟩,(R u123 Z3026 123)⟩,⟨⟨Z400,Z4967,Z400,Z400⟩,⟨Z1312,(R (R Z6534 u34 34) u98 98),Z1312,Z1312⟩,Z2189,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z634,Z5071,Z634,Z634⟩,⟨(R u85 Z1500 85),(R (R Z6992 u34 34) u98 98),(R u85 Z1500 85),(R u85 Z1500 85)⟩,(R u48 Z2351 48),Z3557⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3980,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z936,Z5745,Z936,Z936⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z7354 u34 34) u98 98),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,Z2796⟩,⟨⟨Z286,Z4863,Z286,Z286⟩,⟨Z1181,(R Z6180 u74 74),Z1181,Z1181⟩,⟨Z2027,Z7708,Z2027,Z2027⟩,(R Z3078 u52 52)⟩,⟨⟨Z475,Z4986,Z475,Z475⟩,⟨Z1355,Z6602,Z1355,Z1355⟩,(R u123 Z2235 123),Z3337⟩,⟨⟨Z660,Z5184,Z660,Z660⟩,⟨(R u32 Z1522 32),(R Z7046 u74 74),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u112 Z2390 112),Z3645⟩⟩,⟨⟨⟨Z154,Z4296,Z154,Z154⟩,⟨Z1016,Z5868,Z1016,Z1016⟩,⟨(R u116 Z1863 116),(R (R Z7444 u34 34) u98 98),(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R (R Z2866 u52 52) u54 54)⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z4924,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u32 Z1216 32),Z6300,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2067 112),(R (R Z7763 u34 34) u98 98),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R Z3152 u117 117)⟩,⟨⟨Z542,Z5009,Z542,Z542⟩,⟨(R u123 Z1399 123),(R Z6763 u74 74),(R u123 Z1399 123),(R u123 Z1399 123)⟩,(R u112 Z2281 112),Z3427⟩,⟨⟨Z706,Z5264,Z706,Z706⟩,⟨(R u96 Z1560 96),Z7120,(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u112 Z2434 112),Z3699⟩⟩,⟨⟨⟨Z183,Z4708,Z183,Z183⟩,⟨(R u85 Z1070 85),Z5998,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R Z1946 u34 34),Z7514,(R Z1946 u34 34),(R Z1946 u34 34)⟩,(R u50 Z2957 50)⟩,⟨⟨Z352,Z4941,Z352,Z352⟩,⟨(R (R Z1275 u9 9) u17 17),Z6392,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,Z2133,(R Z3234 u59 59)⟩,⟨⟨Z588,Z5033,Z588,Z588⟩,⟨(R u96 Z1440 96),(R (R Z6891 u34 34) u98 98),(R u96 Z1440 96),(R u96 Z1440 96)⟩,Z2331,Z3462⟩,⟨⟨Z767,Z5363,Z767,Z767⟩,⟨(R u96 Z1603 96),(R Z7201 u74 74),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u112 Z2478 112),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3868,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u50 Z899 50),Z5671,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨(R u96 Z1653 96),(R Z7275 u74 74),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u116 (R Z2680 u114 114) 116)⟩,⟨⟨Z258,Z4776,Z258,Z258⟩,⟨(R u118 (R u85 Z1130 85) 118),Z6114,(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,⟨Z2007,(R (R Z7593 u34 34) u98 98),Z2007,Z2007⟩,(R u123 Z3035 123)⟩,⟨⟨Z405,Z4971,Z405,Z405⟩,⟨Z1327,(R (R Z6543 u34 34) u98 98),Z1327,Z1327⟩,Z2202,Z3320⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5097,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨Z1505,(R (R Z7000 u34 34) u98 98),Z1505,Z1505⟩,(R u48 Z2361 48),Z3564⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4060,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5785,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1800,(R (R Z7361 u34 34) u98 98),Z1800,Z1800⟩,(R Z2812 u51 51)⟩,⟨⟨Z293,Z4904,Z293,Z293⟩,⟨(R u85 Z1187 85),(R Z6198 u74 74),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u48 Z2038 48),(R (R Z7733 u34 34) u98 98),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R u116 Z3093 116)⟩,⟨⟨(R Z483 u9 9),Z4993,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R Z1359 u74 74),Z6626,(R Z1359 u74 74),(R Z1359 u74 74)⟩,(R u48 Z2247 48),Z3375⟩,⟨⟨Z667,Z5192,Z667,Z667⟩,⟨(R u32 Z1532 32),Z7054,(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u48 Z2404 48),Z3652⟩⟩,⟨⟨⟨Z160,Z4460,Z160,Z160⟩,⟨Z1021,Z5956,Z1021,Z1021⟩,⟨(R (R Z1893 u5 5) u33 33),(R (R Z7450 u34 34) u98 98),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,(R u118 (R u116 Z2879 116) 118)⟩,⟨⟨Z331,Z4928,Z331,Z331⟩,⟨(R u96 Z1229 96),Z6320,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2074 112),Z7773,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3158⟩,⟨⟨Z550,Z5013,Z550,Z550⟩,⟨Z1403,Z6793,Z1403,Z1403⟩,Z2303,Z3437⟩,⟨⟨(R Z723 u74 74),Z5287,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u32 Z1574 32),(R (R Z7129 u34 34) u98 98),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u48 Z2457 48),Z3706⟩⟩,⟨⟨⟨Z187,Z4734,Z187,Z187⟩,⟨(R u85 (R Z1089 u81 81) 85),Z6030,(R u85 (R Z1089 u81 81) 85),(R u85 (R Z1089 u81 81) 85)⟩,⟨Z1954,(R (R Z7522 u34 34) u98 98),Z1954,Z1954⟩,(R u50 Z2963 50)⟩,⟨⟨Z359,Z4945,Z359,Z359⟩,⟨Z1281,(R (R Z6410 u34 34) u98 98),Z1281,Z1281⟩,Z2146,(R u123 Z3250 123)⟩,⟨⟨Z600,Z5042,Z600,Z600⟩,⟨(R u96 Z1450 96),(R (R (R Z6907 u34 34) u74 74) u98 98),(R u96 Z1450 96),(R u96 Z1450 96)⟩,Z2339,Z3501⟩,⟨⟨Z773,Z5380,Z773,Z773⟩,⟨(R u96 Z1607 96),(R Z7207 u74 74),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u112 Z2482 112),Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3873,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z904 u17 17),Z5706,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u96 Z1657 96),Z7307,(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u118 Z2780 118)⟩,⟨⟨Z263,Z4794,Z263,Z263⟩,⟨(R u118 Z1139 118),Z6134,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z2016,(R (R Z7689 u34 34) u98 98),Z2016,Z2016⟩,(R u123 (R Z3046 u115 115) 123)⟩,⟨⟨(R u65 Z449 65),Z4976,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1335,(R (R Z6566 u34 34) u98 98),Z1335,Z1335⟩,(R u123 Z2223 123),Z3324⟩,⟨⟨Z648,Z5129,Z648,Z648⟩,⟨(R u85 Z1509 85),Z7018,(R u85 Z1509 85),(R u85 Z1509 85)⟩,(R u112 Z2376 112),Z3613⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4092,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z979,Z5831,Z979,Z979⟩,⟨(R Z1815 u115 115),Z7398,(R Z1815 u115 115),(R Z1815 u115 115)⟩,Z2833⟩,⟨⟨Z297,Z4909,Z297,Z297⟩,⟨Z1191,Z6244,Z1191,Z1191⟩,⟨(R u48 Z2045 48),(R (R Z7740 u34 34) u98 98),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3115⟩,⟨⟨Z519,Z4997,Z519,Z519⟩,⟨Z1374,Z6700,Z1374,Z1374⟩,(R u48 Z2259 48),Z3393⟩,⟨⟨Z671,Z5211,Z671,Z671⟩,⟨(R u96 Z1546 96),Z7082,(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u48 Z2409 48),Z3665⟩⟩,⟨⟨⟨Z173,Z4536,Z173,Z173⟩,⟨(R u116 Z1025 116),(R Z5964 u74 74),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1899,Z7460,Z1899,Z1899⟩,(R u113 Z2928 113)⟩,⟨⟨Z336,Z4932,Z336,Z336⟩,⟨(R u96 Z1238 96),Z6358,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z7799,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,(R u118 Z3189 118)⟩,⟨⟨Z559,Z5017,Z559,Z559⟩,⟨Z1407,(R (R Z6829 u34 34) u98 98),Z1407,Z1407⟩,Z2312,Z3447⟩,⟨⟨Z741,Z5306,Z741,Z741⟩,⟨(R u32 Z1579 32),(R (R Z7136 u34 34) u98 98),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u48 Z2465 48),Z3724⟩⟩,⟨⟨⟨Z191,Z4746,Z191,Z191⟩,⟨(R (R u85 (R Z1094 u81 81) 85) u117 117),Z6042,(R (R u85 (R Z1094 u81 81) 85) u117 117),(R (R u85 (R Z1094 u81 81) 85) u117 117)⟩,⟨(R u118 Z1966 118),(R (R Z7528 u34 34) u98 98),(R u118 Z1966 118),(R u118 Z1966 118)⟩,Z2984⟩,⟨⟨Z375,Z4949,Z375,Z375⟩,⟨Z1299,Z6448,Z1299,Z1299⟩,(R Z2162 u34 34),Z3261⟩,⟨⟨(R Z613 u74 74),Z5055,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u96 Z1457 96),(R Z6916 u74 74),(R u96 Z1457 96),(R u96 Z1457 96)⟩,Z2343,Z3510⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5501,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1636 32),(R (R (R Z7238 u34 34) u74 74) u98 98),(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R u112 Z2487 112),Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3858,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u112 (R u96 Z819 96) 112),Z5583,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1646 96),(R (R (R Z7250 u34 34) u74 74) u98 98),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u116 Z2672 116)⟩,⟨⟨(R u65 Z231 65),Z4758,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u85 Z1122 85),Z6076,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1988,Z7543,Z1988,Z1988⟩,(R Z2996 u114 114)⟩,⟨⟨Z386,Z4958,Z386,Z386⟩,⟨(R Z1306 u81 81),Z6504,(R Z1306 u81 81),(R Z1306 u81 81)⟩,(R (R Z2186 u74 74) u98 98),(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z621,Z5064,Z621,Z621⟩,⟨Z1489,Z6955,Z1489,Z1489⟩,Z2348,Z3533⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3878,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z932 u81 81) u114 114),Z5731,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨Z1765,(R (R Z7322 u34 34) u98 98),Z1765,Z1765⟩,(R u118 (R Z2786 u114 114) 118)⟩,⟨⟨(R Z272 u5 5),Z4854,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R u85 Z1175 85),Z6166,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2024,Z7697,Z2024,Z2024⟩,(R (R Z3073 u52 52) u59 59)⟩,⟨⟨Z472,Z4983,Z472,Z472⟩,⟨Z1348,Z6592,Z1348,Z1348⟩,(R u123 Z2231 123),Z3331⟩,⟨⟨Z654,Z5145,Z654,Z654⟩,⟨Z1519,(R Z7042 u74 74),Z1519,Z1519⟩,(R u112 Z2387 112),Z3618⟩⟩,⟨⟨⟨Z141,Z4204,Z141,Z141⟩,⟨Z989,Z5859,Z989,Z989⟩,⟨(R u116 Z1850 116),Z7410,(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R (R Z2839 u115 115) u117 117)⟩,⟨⟨Z309,Z4921,Z309,Z309⟩,⟨(R u32 Z1203 32),Z6284,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2061 112),(R (R Z7750 u34 34) u98 98),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3138⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5004,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1394,(R (R Z6738 u34 34) u98 98),Z1394,Z1394⟩,(R u112 Z2275 112),Z3417⟩,⟨⟨Z695,Z5237,Z695,Z695⟩,⟨(R u96 Z1557 96),(R (R Z7097 u34 34) u98 98),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u112 Z2431 112),Z3675⟩⟩,⟨⟨⟨Z179,Z4664,Z179,Z179⟩,⟨(R u116 Z1034 116),(R (R Z5990 u34 34) u98 98),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R Z1922 u117 117),Z7498,(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R u113 Z2937 113)⟩,⟨⟨Z349,Z4938,Z349,Z349⟩,⟨Z1250,Z6368,Z1250,Z1250⟩,⟨Z2113,Z7827,Z2113,Z2113⟩,Z3207⟩,⟨⟨Z564,Z5029,Z564,Z564⟩,⟨(R u32 Z1430 32),(R (R Z6845 u34 34) u98 98),(R u32 Z1430 32),(R u32 Z1430 32)⟩,Z2319,Z3456⟩,⟨⟨Z761,Z5344,Z761,Z761⟩,⟨(R u96 Z1600 96),(R Z7185 u74 74),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u112 Z2475 112),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3862,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z894,Z5649,Z894,Z894⟩,⟨(R u96 Z1650 96),(R Z7262 u74 74),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩,⟨⟨(R u65 Z238 65),Z4773,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u85 Z1127 85),(R Z6104 u74 74),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1993,(R (R Z7588 u34 34) u98 98),Z1993,Z1993⟩,(R u123 Z3028 123)⟩,⟨⟨Z401,Z4968,Z401,Z401⟩,⟨Z1315,(R (R Z6538 u34 34) u98 98),Z1315,Z1315⟩,Z2191,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5072,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u85 Z1501 85),(R (R Z6993 u34 34) u98 98),(R u85 Z1501 85),(R u85 Z1501 85)⟩,(R u48 Z2352 48),Z3559⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),Z3984,(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨(R (R Z957 u3 3) u17 17),Z5746,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z7355 u34 34) u98 98),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,Z2797⟩,⟨⟨Z288,Z4878,Z288,Z288⟩,⟨Z1184,(R (R (R Z6194 u34 34) u74 74) u98 98),Z1184,Z1184⟩,⟨Z2028,Z7709,Z2028,Z2028⟩,(R u123 (R u116 Z3080 116) 123)⟩,⟨⟨Z478,Z4988,Z478,Z478⟩,⟨(R Z1356 u74 74),Z6604,(R Z1356 u74 74),(R Z1356 u74 74)⟩,Z2237,Z3341⟩,⟨⟨Z663,Z5185,Z663,Z663⟩,⟨(R u32 Z1523 32),(R Z7049 u74 74),(R u32 Z1523 32),(R u32 Z1523 32)⟩,Z2401,Z3647⟩⟩,⟨⟨⟨Z157,Z4352,Z157,Z157⟩,⟨Z1017,Z5870,Z1017,Z1017⟩,⟨(R Z1866 u98 98),(R (R Z7445 u34 34) u98 98),(R Z1866 u98 98),(R Z1866 u98 98)⟩,(R u118 (R u116 Z2867 116) 118)⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z4925,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u32 Z1218 32),(R (R Z6310 u34 34) u98 98),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2070 112),(R (R Z7765 u34 34) u98 98),(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R Z3153 u117 117)⟩,⟨⟨Z545,Z5010,Z545,Z545⟩,⟨Z1400,Z6765,Z1400,Z1400⟩,(R u112 Z2285 112),Z3428⟩,⟨⟨(R Z718 u74 74),Z5265,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u96 Z1561 96),Z7124,(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u112 Z2435 112),Z3701⟩⟩,⟨⟨⟨Z184,Z4720,Z184,Z184⟩,⟨(R u85 Z1071 85),Z6002,(R u85 Z1071 85),(R u85 Z1071 85)⟩,⟨(R Z1948 u54 54),Z7515,(R Z1948 u54 54),(R Z1948 u54 54)⟩,Z2958⟩,⟨⟨Z353,Z4942,Z353,Z353⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z6398,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,Z2134,Z3235⟩,⟨⟨Z590,Z5034,Z590,Z590⟩,⟨(R u96 Z1444 96),(R Z6903 u74 74),(R u96 Z1444 96),(R u96 Z1444 96)⟩,Z2336,Z3488⟩,⟨⟨Z768,Z5368,Z768,Z768⟩,⟨(R u96 Z1604 96),(R Z7202 u74 74),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u112 Z2479 112),Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3869,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u50 Z901 50),Z5692,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨(R u96 Z1654 96),(R Z7287 u74 74),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u118 Z2774 118)⟩,⟨⟨Z260,Z4778,Z260,Z260⟩,⟨(R u118 (R u85 Z1131 85) 118),Z6120,(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,⟨Z2013,(R (R Z7594 u34 34) u98 98),Z2013,Z2013⟩,(R u123 Z3037 123)⟩,⟨⟨(R u65 Z443 65),Z4972,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1328,(R (R Z6554 u34 34) u98 98),Z1328,Z1328⟩,Z2204,Z3321⟩,⟨⟨Z645,Z5100,Z645,Z645⟩,⟨(R u85 Z1506 85),Z7005,(R u85 Z1506 85),(R u85 Z1506 85)⟩,(R u48 Z2362 48),Z3566⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4068,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z967,Z5788,Z967,Z967⟩,⟨Z1809,Z7362,Z1809,Z1809⟩,(R (R Z2813 u51 51) u53 53)⟩,⟨⟨Z294,Z4905,Z294,Z294⟩,⟨(R u85 Z1188 85),(R Z6224 u74 74),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u48 Z2039 48),(R (R Z7734 u34 34) u98 98),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3105⟩,⟨⟨(R Z484 u9 9),Z4994,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨Z1360,Z6628,Z1360,Z1360⟩,(R u48 Z2248 48),Z3384⟩,⟨⟨Z668,Z5197,Z668,Z668⟩,⟨(R u32 Z1533 32),(R (R Z7058 u34 34) u98 98),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u48 Z2405 48),Z3656⟩⟩,⟨⟨⟨Z161,Z4464,Z161,Z161⟩,⟨(R u116 Z1022 116),Z5958,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R Z7452 u34 34) u98 98),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,(R u123 (R u113 Z2921 113) 123)⟩,⟨⟨Z332,Z4929,Z332,Z332⟩,⟨(R u96 Z1232 96),Z6324,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2076 112),Z7775,(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R Z3179 u54 54)⟩,⟨⟨Z551,Z5014,Z551,Z551⟩,⟨(R u123 Z1404 123),(R (R Z6796 u34 34) u98 98),(R u123 Z1404 123),(R u123 Z1404 123)⟩,Z2305,Z3443⟩,⟨⟨Z724,Z5293,Z724,Z724⟩,⟨(R u32 Z1575 32),(R (R Z7130 u34 34) u98 98),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u48 Z2458 48),Z3708⟩⟩,⟨⟨⟨Z188,Z4740,Z188,Z188⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),(R Z6034 u74 74),(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R u118 Z1958 118),(R (R Z7523 u34 34) u98 98),(R u118 Z1958 118),(R u118 Z1958 118)⟩,(R u50 Z2964 50)⟩,⟨⟨Z360,Z4946,Z360,Z360⟩,⟨Z1283,Z6424,Z1283,Z1283⟩,(R Z2158 u34 34),Z3252⟩,⟨⟨Z601,Z5044,Z601,Z601⟩,⟨(R u96 Z1451 96),(R Z6908 u74 74),(R u96 Z1451 96),(R u96 Z1451 96)⟩,Z2340,Z3503⟩,⟨⟨Z774,Z5414,Z774,Z774⟩,⟨(R u96 Z1608 96),(R Z7208 u74 74),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u112 Z2483 112),Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3874,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z920,Z5707,Z920,Z920⟩,⟨(R u96 Z1658 96),(R (R Z7310 u34 34) u98 98),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u118 (R (R Z2781 u114 114) u117 117) 118)⟩,⟨⟨Z265,Z4808,Z265,Z265⟩,⟨(R u118 Z1140 118),Z6140,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z2018,(R (R Z7690 u34 34) u98 98),Z2018,Z2018⟩,(R u123 (R Z3047 u115 115) 123)⟩,⟨⟨(R u65 Z450 65),Z4977,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1337,Z6572,Z1337,Z1337⟩,Z2224,Z3325⟩,⟨⟨Z650,Z5137,Z650,Z650⟩,⟨(R u85 Z1510 85),Z7019,(R u85 Z1510 85),(R u85 Z1510 85)⟩,(R u112 Z2377 112),Z3614⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4124,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z984 u81 81) u115 115),Z5834,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R Z1817 u115 115),(R (R Z7401 u34 34) u98 98),(R Z1817 u115 115),(R Z1817 u115 115)⟩,(R (R Z2834 u115 115) u117 117)⟩,⟨⟨Z298,Z4910,Z298,Z298⟩,⟨Z1192,(R (R Z6254 u34 34) u98 98),Z1192,Z1192⟩,⟨(R u48 Z2047 48),(R (R Z7741 u34 34) u98 98),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3121⟩,⟨⟨Z531,Z4999,Z531,Z531⟩,⟨Z1377,(R (R Z6721 u34 34) u98 98),Z1377,Z1377⟩,(R u48 Z2261 48),Z3394⟩,⟨⟨Z676,Z5213,Z676,Z676⟩,⟨(R u96 Z1547 96),(R (R Z7085 u34 34) u98 98),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u48 Z2410 48),Z3666⟩⟩,⟨⟨⟨Z174,Z4632,Z174,Z174⟩,⟨(R u116 Z1028 116),Z5968,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1901,(R (R Z7491 u34 34) u98 98),Z1901,Z1901⟩,(R u123 (R u113 Z2930 113) 123)⟩,⟨⟨Z343,Z4933,Z343,Z343⟩,⟨(R u96 Z1241 96),Z6360,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z7800,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3191⟩,⟨⟨Z560,Z5018,Z560,Z560⟩,⟨Z1413,(R (R Z6839 u34 34) u98 98),Z1413,Z1413⟩,Z2313,Z3451⟩,⟨⟨Z742,Z5309,Z742,Z742⟩,⟨(R u32 Z1580 32),Z7149,(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u48 Z2471 48),Z3733⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4751,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1095,Z6052,Z1095,Z1095⟩,⟨(R u118 Z1970 118),(R (R Z7530 u34 34) u98 98),(R u118 Z1970 118),(R u118 Z1970 118)⟩,Z2985⟩,⟨⟨Z378,Z4950,Z378,Z378⟩,⟨(R Z1301 u81 81),(R (R Z6493 u34 34) u98 98),(R Z1301 u81 81),(R Z1301 u81 81)⟩,Z2168,Z3264⟩,⟨⟨(R Z614 u74 74),Z5056,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1458 96),(R (R Z6922 u34 34) u98 98),(R u96 Z1458 96),(R u96 Z1458 96)⟩,Z2344,Z3512⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5505,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1642 32),(R Z7239 u74 74),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u113 Z2518 113),Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3859,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u112 (R u96 Z822 96) 112),Z5586,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1647 96),(R (R (R Z7253 u34 34) u74 74) u98 98),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u116 Z2673 116)⟩,⟨⟨(R u85 (R u65 Z232 65) 85),Z4760,(R u85 (R u65 Z232 65) 85),(R u85 (R u65 Z232 65) 85)⟩,⟨(R u85 Z1124 85),Z6092,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1989,Z7545,Z1989,Z1989⟩,(R Z2997 u114 114)⟩,⟨⟨Z391,Z4960,Z391,Z391⟩,⟨Z1307,Z6520,Z1307,Z1307⟩,(R (R Z2187 u74 74) u98 98),(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z622,Z5067,Z622,Z622⟩,⟨(R u85 Z1497 85),(R (R Z6961 u34 34) u98 98),(R u85 Z1497 85),(R u85 Z1497 85)⟩,(R u48 Z2349 48),Z3553⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3880,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z933 u81 81) u114 114),Z5743,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨Z1770,(R (R Z7343 u34 34) u98 98),Z1770,Z1770⟩,Z2787⟩,⟨⟨Z282,Z4861,Z282,Z282⟩,⟨(R u85 Z1177 85),Z6168,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2025,Z7701,Z2025,Z2025⟩,(R Z3075 u59 59)⟩,⟨⟨Z473,Z4984,Z473,Z473⟩,⟨Z1351,Z6598,Z1351,Z1351⟩,(R u123 Z2232 123),Z3333⟩,⟨⟨Z658,Z5146,Z658,Z658⟩,⟨(R u32 Z1520 32),(R (R (R Z7043 u34 34) u74 74) u98 98),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u112 Z2388 112),Z3620⟩⟩,⟨⟨⟨Z152,Z4224,Z152,Z152⟩,⟨Z992,Z5864,Z992,Z992⟩,⟨(R u116 Z1852 116),(R (R Z7413 u34 34) u98 98),(R u116 Z1852 116),(R u116 Z1852 116)⟩,Z2840⟩,⟨⟨Z310,Z4922,Z310,Z310⟩,⟨(R u32 Z1209 32),Z6294,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2064 112),(R (R Z7751 u34 34) u98 98),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3141⟩,⟨⟨Z539,Z5006,Z539,Z539⟩,⟨(R u123 Z1395 123),(R (R (R Z6754 u34 34) u74 74) u98 98),(R u123 Z1395 123),(R u123 Z1395 123)⟩,(R u112 Z2279 112),Z3424⟩,⟨⟨Z697,Z5259,Z697,Z697⟩,⟨(R u96 Z1558 96),(R (R Z7118 u34 34) u98 98),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u112 Z2432 112),Z3677⟩⟩,⟨⟨⟨Z181,Z4676,Z181,Z181⟩,⟨(R u116 Z1035 116),(R (R Z5992 u34 34) u98 98),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R Z1923 u117 117),(R (R Z7512 u34 34) u98 98),(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R u113 Z2939 113)⟩,⟨⟨Z350,Z4939,Z350,Z350⟩,⟨Z1254,Z6372,Z1254,Z1254⟩,⟨Z2121,Z7850,Z2121,Z2121⟩,Z3211⟩,⟨⟨Z565,Z5030,Z565,Z565⟩,⟨(R u32 Z1431 32),(R (R Z6847 u34 34) u98 98),(R u32 Z1431 32),(R u32 Z1431 32)⟩,Z2327,Z3458⟩,⟨⟨Z765,Z5353,Z765,Z765⟩,⟨(R u96 Z1601 96),(R (R (R Z7192 u34 34) u74 74) u98 98),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u112 Z2476 112),Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3863,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z897,Z5652,Z897,Z897⟩,⟨(R u96 Z1651 96),(R Z7268 u74 74),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩,⟨⟨(R u85 (R u65 Z239 65) 85),Z4774,(R u85 (R u65 Z239 65) 85),(R u85 (R u65 Z239 65) 85)⟩,⟨(R u118 (R u85 Z1128 85) 118),Z6108,(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨Z1996,(R (R Z7589 u34 34) u98 98),Z1996,Z1996⟩,(R u123 Z3029 123)⟩,⟨⟨Z403,Z4969,Z403,Z403⟩,⟨Z1316,(R (R Z6541 u34 34) u98 98),Z1316,Z1316⟩,Z2193,Z3317⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5078,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨Z1502,(R (R Z6994 u34 34) u98 98),Z1502,Z1502⟩,(R u48 Z2359 48),Z3560⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4040,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5749,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1796,(R (R Z7358 u34 34) u98 98),Z1796,Z1796⟩,(R (R Z2809 u51 51) u53 53)⟩,⟨⟨Z289,Z4900,Z289,Z289⟩,⟨(R u85 Z1185 85),(R (R (R Z6195 u34 34) u74 74) u98 98),(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z2029,Z7715,Z2029,Z2029⟩,(R u123 (R u116 Z3086 116) 123)⟩,⟨⟨Z479,Z4991,Z479,Z479⟩,⟨(R Z1357 u74 74),Z6616,(R Z1357 u74 74),(R Z1357 u74 74)⟩,Z2242,Z3351⟩,⟨⟨Z665,Z5186,Z665,Z665⟩,⟨(R u32 Z1530 32),(R Z7050 u74 74),(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u48 Z2402 48),Z3649⟩⟩,⟨⟨⟨Z158,Z4444,Z158,Z158⟩,⟨Z1018,Z5871,Z1018,Z1018⟩,⟨Z1871,(R (R Z7446 u34 34) u98 98),Z1871,Z1871⟩,(R u116 Z2873 116)⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4926,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1219 32),Z6314,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2071 112),(R (R Z7767 u34 34) u98 98),(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R Z3156 u117 117)⟩,⟨⟨Z547,Z5011,Z547,Z547⟩,⟨(R u123 Z1401 123),(R (R Z6769 u34 34) u98 98),(R u123 Z1401 123),(R u123 Z1401 123)⟩,(R u112 Z2286 112),Z3433⟩,⟨⟨(R Z720 u74 74),Z5266,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1572,Z7125,Z1572,Z1572⟩,(R u112 Z2436 112),Z3703⟩⟩,⟨⟨⟨Z185,Z4732,Z185,Z185⟩,⟨(R u85 Z1076 85),Z6020,(R u85 Z1076 85),(R u85 Z1076 85)⟩,⟨(R (R Z1950 u34 34) u54 54),Z7518,(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,Z2959⟩,⟨⟨Z354,Z4943,Z354,Z354⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z6400,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,Z2135,(R Z3236 u59 59)⟩,⟨⟨Z591,Z5035,Z591,Z591⟩,⟨(R u96 Z1445 96),(R Z6904 u74 74),(R u96 Z1445 96),(R u96 Z1445 96)⟩,Z2337,Z3495⟩,⟨⟨Z771,Z5375,Z771,Z771⟩,⟨(R u96 Z1605 96),(R (R (R Z7205 u34 34) u74 74) u98 98),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u112 Z2480 112),Z3821⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3870,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u50 Z902 50),Z5697,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨(R u96 Z1655 96),(R Z7291 u74 74),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u118 Z2775 118)⟩,⟨⟨Z261,Z4779,Z261,Z261⟩,⟨(R u118 Z1134 118),(R (R Z6129 u34 34) u98 98),(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z2014,(R (R Z7596 u34 34) u98 98),Z2014,Z2014⟩,(R u123 Z3041 123)⟩,⟨⟨(R u65 Z446 65),Z4973,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1330,(R (R Z6558 u34 34) u98 98),Z1330,Z1330⟩,(R Z2212 u59 59),Z3322⟩,⟨⟨Z646,Z5105,Z646,Z646⟩,⟨(R u85 Z1507 85),Z7009,(R u85 Z1507 85),(R u85 Z1507 85)⟩,(R u48 Z2364 48),Z3572⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4072,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z968,Z5816,Z968,Z968⟩,⟨(R Z1812 u115 115),Z7363,(R Z1812 u115 115),(R Z1812 u115 115)⟩,Z2822⟩,⟨⟨Z295,Z4907,Z295,Z295⟩,⟨(R u85 Z1189 85),Z6238,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u48 Z2041 48),(R (R Z7737 u34 34) u98 98),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3108⟩,⟨⟨Z512,Z4995,Z512,Z512⟩,⟨Z1363,Z6640,Z1363,Z1363⟩,(R u48 Z2253 48),Z3385⟩,⟨⟨Z669,Z5198,Z669,Z669⟩,⟨(R u32 Z1534 32),Z7059,(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u48 Z2407 48),Z3660⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4468,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨Z1023,Z5960,Z1023,Z1023⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z7453,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,(R u113 Z2924 113)⟩,⟨⟨Z333,Z4930,Z333,Z333⟩,⟨(R u96 Z1235 96),Z6340,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2083,Z7781,Z2083,Z2083⟩,Z3181⟩,⟨⟨Z556,Z5015,Z556,Z556⟩,⟨(R u123 Z1405 123),Z6802,(R u123 Z1405 123),(R u123 Z1405 123)⟩,Z2309,Z3445⟩,⟨⟨Z735,Z5304,Z735,Z735⟩,⟨(R u32 Z1576 32),(R (R Z7133 u34 34) u98 98),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u48 Z2462 48),Z3710⟩⟩,⟨⟨⟨Z189,Z4741,Z189,Z189⟩,⟨(R (R u85 (R Z1091 u81 81) 85) u117 117),(R Z6036 u74 74),(R (R u85 (R Z1091 u81 81) 85) u117 117),(R (R u85 (R Z1091 u81 81) 85) u117 117)⟩,⟨Z1959,(R (R Z7524 u34 34) u98 98),Z1959,Z1959⟩,Z2965⟩,⟨⟨Z366,Z4947,Z366,Z366⟩,⟨Z1284,Z6436,Z1284,Z1284⟩,Z2159,(R u123 Z3254 123)⟩,⟨⟨Z611,Z5046,Z611,Z611⟩,⟨(R u96 Z1452 96),(R Z6909 u74 74),(R u96 Z1452 96),(R u96 Z1452 96)⟩,Z2341,Z3505⟩,⟨⟨Z775,Z5417,Z775,Z775⟩,⟨(R u32 Z1629 32),(R Z7211 u74 74),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u112 Z2484 112),Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3875,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z923,Z5712,Z923,Z923⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7312,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u118 (R (R Z2782 u114 114) u117 117) 118)⟩,⟨⟨Z267,Z4821,Z267,Z267⟩,⟨(R u118 Z1141 118),Z6142,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z2019,(R (R Z7693 u34 34) u98 98),Z2019,Z2019⟩,(R u123 (R Z3049 u115 115) 123)⟩,⟨⟨(R u65 Z452 65),Z4978,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1338,Z6574,Z1338,Z1338⟩,(R u123 Z2225 123),Z3326⟩,⟨⟨Z651,Z5139,Z651,Z651⟩,⟨Z1511,Z7021,Z1511,Z1511⟩,(R u112 Z2378 112),Z3615⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4160,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z985 u81 81) u115 115),Z5837,(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,⟨Z1818,Z7403,Z1818,Z1818⟩,(R (R Z2835 u115 115) u117 117)⟩,⟨⟨Z299,Z4911,Z299,Z299⟩,⟨Z1193,Z6260,Z1193,Z1193⟩,⟨(R u48 Z2048 48),(R (R Z7744 u34 34) u98 98),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R (R Z3130 u53 53) u57 57)⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5000,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨Z1381,Z6722,Z1381,Z1381⟩,(R u112 Z2269 112),Z3397⟩,⟨⟨Z692,Z5217,Z692,Z692⟩,⟨(R u96 Z1548 96),Z7088,(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u112 Z2428 112),Z3668⟩⟩,⟨⟨⟨Z176,Z4644,Z176,Z176⟩,⟨Z1029,Z5970,Z1029,Z1029⟩,⟨Z1906,Z7492,Z1906,Z1906⟩,(R u123 (R u113 Z2933 113) 123)⟩,⟨⟨Z346,Z4934,Z346,Z346⟩,⟨(R u96 Z1244 96),(R (R Z6362 u34 34) u98 98),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z7802,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,(R u118 Z3193 118)⟩,⟨⟨Z561,Z5019,Z561,Z561⟩,⟨(R u32 Z1414 32),(R (R Z6840 u34 34) u98 98),(R u32 Z1414 32),(R u32 Z1414 32)⟩,Z2314,Z3452⟩,⟨⟨Z747,Z5312,Z747,Z747⟩,⟨(R u32 Z1581 32),Z7167,(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u112 Z2472 112),Z3756⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4752,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1116 u21 21),(R (R Z6062 u34 34) u98 98),(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R Z1972 u98 98),Z7536,(R Z1972 u98 98),(R Z1972 u98 98)⟩,Z2988⟩,⟨⟨Z379,Z4951,Z379,Z379⟩,⟨(R Z1302 u81 81),(R (R Z6494 u34 34) u98 98),(R Z1302 u81 81),(R Z1302 u81 81)⟩,(R Z2183 u98 98),(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z616,Z5058,Z616,Z616⟩,⟨Z1463,Z6946,Z1463,Z1463⟩,Z2345,Z3528⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5508,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1643 96),(R Z7247 u74 74),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u117 117),Z3830⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24825 ok24825)
