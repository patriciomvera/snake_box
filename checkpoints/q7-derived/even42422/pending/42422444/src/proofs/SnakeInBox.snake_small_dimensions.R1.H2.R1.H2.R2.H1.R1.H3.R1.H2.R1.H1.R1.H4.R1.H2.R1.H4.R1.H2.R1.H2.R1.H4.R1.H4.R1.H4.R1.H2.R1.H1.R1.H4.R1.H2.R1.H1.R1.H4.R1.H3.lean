import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1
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
private def s35064 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457353) (lf 57349) (lf 57349)) (node (lf 8560118009301034123428) (lf 8043564129339985739806) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15906480331) (lf 1044913185855119374) (lf 15906480331) (lf 15906480331)) (node (lf 8855486620552901755048) (lf 8560172037099036901396) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 43432789811215) (lf 3473789) (lf 43432789811215) (lf 43432789811215)) (node (lf 12416622757) (lf 9371864816135868874792) (lf 12416622757) (lf 12416622757)) (node (lf 119860996235458) (lf 1157554856941944858) (lf 119860996235458) (lf 119860996235458)) (node (lf 62129856913489) (lf 909809596020375574) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 118209782161559) (lf 8043483056850111528976) (lf 118209782161559) (lf 118209782161559)) (node (lf 12685107357) (lf 7600977388355065577518) (lf 12685107357) (lf 12685107357)) (node (lf 14564384921) (lf 1157540566511796298) (lf 14564384921) (lf 14564384921)) (node (lf 2072701) (lf 7748515306650433257508) (lf 2072701) (lf 2072701))) (node (node (lf 105014032031887) (lf 9372080980121890029592) (lf 105014032031887) (lf 105014032031887)) (node (lf 43435608825863) (lf 8855365009061525962828) (lf 43435608825863) (lf 43435608825863)) (node (lf 17114587295) (lf 7453232281387094294542) (lf 17114587295) (lf 17114587295)) (node (lf 3473689) (lf 8707908145663846449220) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1171591) (lf 3391829) (lf 1171591) (lf 1171591)) (node (lf 15906349229) (lf 7822257243650597011486) (lf 15906349229) (lf 15906349229)) (node (lf 61028197523471) (lf 1157516373631746068) (lf 61028197523471) (lf 61028197523471)) (node (lf 1639378441600868396) (lf 8707809040083765051412) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 7600770206283894702214) (lf 878304192388087836) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11437260579666835849238) (lf 8855220876281263800364) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 14295916693) (lf 945846090358997028) (lf 14295916693) (lf 14295916693)) (node (lf 132506789224625) (lf 8707601877799440515098) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14563877015) (lf 7600842263873569800208) (lf 14563877015) (lf 14563877015)) (node (lf 12819325103) (lf 9372062977818008420398) (lf 12819325103) (lf 12819325103)) (node (lf 14832853195) (lf 1157554862176436328) (lf 14832853195) (lf 14832853195)) (node (lf 17114718399) (lf 8707908128071660404772) (lf 17114718399) (lf 17114718399))) (node (node (lf 1351717) (lf 8043537106642709839900) (lf 1351717) (lf 1351717)) (node (lf 48933166964805) (lf 9298239990318203011150) (lf 48933166964805) (lf 48933166964805)) (node (lf 2105561) (lf 8707754993589701623822) (lf 2105561) (lf 2105561)) (node (lf 3178789) (lf 8781695123058330501190) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11342651537) (lf 3178857) (lf 11342651537) (lf 11342651537)) (node (lf 855780697969049742) (lf 9298122870339612098590) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 8191291231262545068174) (lf 747686058896179222) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 69826572574767) (lf 7231862349700968775702) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1712273) (lf 981891932828155950) (lf 1712273) (lf 1712273)) (node (lf 8120639513) (lf 9371864818334892130348) (lf 8120639513) (lf 8120639513)) (node (lf 65426781003847) (lf 1062940782329954342) (lf 65426781003847) (lf 65426781003847)) (node (lf 138555109834932) (lf 8781532969282489057306) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 102815008776331) (lf 9372080975723843518480) (lf 102815008776331) (lf 102815008776331)) (node (lf 1564833) (lf 9298122883533751631926) (lf 1564833) (lf 1564833)) (node (lf 6241820701) (lf 5682272792713718054926) (lf 6241820701) (lf 6241820701)) (node (lf 3227907) (lf 8781541983078813581350) (lf 3227907) (lf 3227907))) (node (node (lf 1324087980348211239) (lf 7600896313666168111132) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 128107668906181) (lf 9298239996915272777818) (lf 128107668906181) (lf 128107668906181)) (node (lf 1941733) (lf 1062927585304739854) (lf 1941733) (lf 1941733)) (node (lf 3244331) (lf 1044950570190569554) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11611021451) (lf 3457393) (lf 11611021451) (lf 11611021451)) (node (lf 7583703057) (lf 9150368779262130241576) (lf 7583703057) (lf 7583703057)) (node (lf 14027448521) (lf 88520753332246) (lf 14027448521) (lf 14027448521)) (node (lf 140203773485231) (lf 7305793441184017317910) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 954862087519273109) (lf 1144046259834699888) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12685107355) (lf 9298239971626505338924) (lf 12685107355) (lf 12685107355)) (node (lf 972895731106496662) (lf 1071964472111644740) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 113643749955258445145505848) (lf 945840592062660634) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14832345243) (lf 7600842268271616311320) (lf 14832345243) (lf 14832345243)) (node (lf 1728707) (lf 9150503904843137646664) (lf 1728707) (lf 1728707)) (node (lf 8523604059) (lf 7748326143371455447054) (lf 8523604059) (lf 8523604059)) (node (lf 3326223) (lf 1071947978699030566) (lf 3326223) (lf 3326223))) (node (node (lf 57727649128485) (lf 9298140883638609985564) (lf 57727649128485) (lf 57727649128485)) (node (lf 8634058124478159274122) (lf 725162012908371982) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129453998121) (lf 6125057704176870785044) (lf 62129453998121) (lf 62129453998121)) (lf 3506497)))) (node (node (node (node (lf 1597579) (lf 3195211) (lf 1597579) (lf 1597579)) (node (lf 19998818348) (lf 6862999530218191224862) (lf 19998818348) (lf 19998818348)) (node (lf 14832738501) (lf 1157554856136638478) (lf 14832738501) (lf 14832738501)) (node (lf 16040960235) (lf 7453376399873705295892) (lf 16040960235) (lf 16040960235))) (node (node (lf 9961448981879765196806) (lf 3383707) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 12685058197) (lf 7896161319033439420456) (lf 12685058197) (lf 12685058197)) (node (lf 46734814781461) (lf 88521021767706) (lf 46734814781461) (lf 46734814781461)) (node (lf 111225898279995991999184944) (lf 945838393039405078) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 963857191877664902) (lf 9371648630159615164432) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 12684992669) (lf 8043708253324154880046) (lf 12684992669) (lf 12684992669)) (node (lf 16711885001) (lf 1071967772794011722) (lf 16711885001) (lf 16711885001)) (node (lf 14020102025498287898684) (lf 7748524313849688014884) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 8191210140627843104918) (lf 6715326497336932417564) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1468220762757849094) (lf 8855419052257054507084) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 1056857) (lf 8781397854696597929998) (lf 1056857) (lf 1056857)) (node (lf 3277083) (lf 1062957272118689860) (lf 3277083) (lf 3277083)))) (node (node (node (lf 10134610055) (lf 3424599) (lf 10134610055) (lf 10134610055)) (node (lf 4228243495) (lf 9150422816960100646942) (lf 4228243495) (lf 4228243495)) (node (lf 131405666967751) (lf 1157533965818052628) (lf 131405666967751) (lf 131405666967751)) (node (lf 130307900154029) (lf 1044916485330108436) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7600842271574514024582) (lf 981891931620196380) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 12819292327) (lf 7896026213243641315372) (lf 12819292327) (lf 12819292327)) (node (lf 14832804037) (lf 1071946882073083940) (lf 14832804037) (lf 14832804037)) (node (lf 9445818464106941382832) (lf 7305658335394219212826) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1269787) (lf 7527109330774125920272) (lf 1269787) (lf 1269787)) (node (lf 12819292319) (lf 9298239976024551850036) (lf 12819292319) (lf 12819292319)) (node (lf 14967070875) (lf 141303082827884) (lf 14967070875) (lf 14967070875)) (node (lf 1056895) (lf 1071946879187402788) (lf 1056895) (lf 1056895))) (node (node (lf 1315079681447624741) (lf 6715398554930970476572) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 12101532535098593321030) (lf 9298122900026426048596) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 9445732885817342951584) (lf 8560199055398266290190) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3326245) (lf 1071965570885075014) (lf 3326245) (lf 3326245)))) (node (node (node (lf 92369178460294) (lf 3244397) (lf 92369178460294) (lf 92369178460294)) (node (lf 8781505959783715618958) (lf 9298140884738121613342) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8781650092016033906830) (lf 1157533965952270358) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1648386740367253550) (lf 8560027923010472411158) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 29139004497941) (lf 1135017070347386952) (lf 29139004497941) (lf 29139004497941)) (node (lf 16711622839) (lf 9371873825534146887724) (lf 16711622839) (lf 16711622839)) (node (lf 65426780905495) (lf 91270270599206) (lf 65426780905495) (lf 65426780905495)) (node (lf 8121147479) (lf 8560181047596826542106) (lf 8121147479) (lf 8121147479))) (node (node (lf 981871590655615114) (lf 7895909108658213191704) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1548449) (lf 9372026953419035902006) (lf 1548449) (lf 1548449)) (node (lf 14832853205) (lf 7305586271203111387150) (lf 14832853205) (lf 14832853205)) (node (lf 3293443) (lf 8707773021182350671910) (lf 3293443) (lf 3293443))) (node (node (lf 100617059377319) (lf 9150422815860589019164) (lf 100617059377319) (lf 100617059377319)) (node (lf 15638143177) (lf 9372081028500401651824) (lf 15638143177) (lf 15638143177)) (node (lf 1876133) (lf 7305586274501646270484) (lf 1876133) (lf 1876133)) (node (lf 3359023) (lf 1071984262582747240) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13758734475) (lf 3408249) (lf 13758734475) (lf 13758734475)) (node (lf 16174686383) (lf 7896026211044618059816) (lf 16174686383) (lf 16174686383)) (node (lf 16174948557) (lf 747686059164614682) (lf 16174948557) (lf 16174948557)) (node (lf 131407143362735) (lf 8707745990788493377558) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 17044108140551) (lf 6862873421732043227152) (lf 17044108140551) (lf 17044108140551)) (node (lf 1532059) (lf 9372080991117006307372) (lf 1532059) (lf 1532059)) (node (lf 5973401685) (lf 1157536168196784198) (lf 5973401685) (lf 5973401685)) (node (lf 17114833131) (lf 8781713113267584204826) (lf 17114833131) (lf 17114833131))) (node (node (lf 17044242358287) (lf 9297978751853001097240) (lf 17044242358287) (lf 17044242358287)) (node (lf 1459212463857270853) (lf 9150512912042392404040) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6376054815) (lf 693632415859687438) (lf 6376054815) (lf 6376054815)) (node (lf 3457297) (lf 8707755023276515573828) (lf 3457297) (lf 3457297))) (node (node (lf 10920940896786848227364) (lf 9372080982320913285148) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 59929625469003) (lf 738678859104550926) (lf 59929625469003) (lf 59929625469003)) (node (lf 1621361843598065704) (lf 8781388850795878055956) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3195205)))) (node (node (node (node (lf 4630814725) (lf 3342667) (lf 4630814725) (lf 4630814725)) (node (lf 3288703013) (lf 7379517371482252951582) (lf 3288703013) (lf 3288703013)) (node (lf 1695823) (lf 1157555955648282638) (lf 1695823) (lf 1695823)) (node (lf 16040943819) (lf 8781541973183208931348) (lf 16040943819) (lf 16040943819))) (node (node (lf 87420906365067) (lf 878288798419763216) (lf 87420906365067) (lf 87420906365067)) (node (lf 1482901) (lf 9298239969427482083368) (lf 1482901) (lf 1482901)) (node (lf 119311307530437) (lf 1157516374705487908) (lf 119311307530437) (lf 119311307530437)) (node (lf 132507192107241) (lf 1062931983351250966) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1253401) (lf 7600770206279531741200) (lf 1253401) (lf 1253401)) (node (lf 4228341791) (lf 7896161322331974303790) (lf 4228341791) (lf 4228341791)) (node (lf 51133398278219) (lf 141300801126474) (lf 51133398278219) (lf 51133398278219)) (node (lf 2089087) (lf 7748542328248197529636) (lf 2089087) (lf 2089087))) (node (node (lf 270367) (lf 7822131141761518780444) (lf 270367) (lf 270367)) (node (lf 127007083520135) (lf 9372026965513663807564) (lf 127007083520135) (lf 127007083520135)) (node (lf 1827025) (lf 7748515294555805351950) (lf 1827025) (lf 1827025)) (node (lf 3391773) (lf 8707773038774536716358) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13355901063) (lf 3318163) (lf 13355901063) (lf 13355901063)) (node (lf 61026049777679) (lf 7896134291938117009438) (lf 61026049777679) (lf 61026049777679)) (node (lf 113813078204559) (lf 945844442366623764) (lf 113813078204559) (lf 113813078204559)) (node (lf 9298240007368016167116) (lf 7231817313704694988822) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10035389090458612408334) (lf 878304192522305566) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 855785096552431766) (lf 9150485875051465343020) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 8117540287063797563540) (lf 1157532867514368038) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16980582581) (lf 8707610884998695272474) (lf 16980582581) (lf 16980582581))) (node (node (lf 50031738740763) (lf 8043699229632225706000) (lf 50031738740763) (lf 50031738740763)) (node (lf 17114325151) (lf 9150485880549023481910) (lf 17114325151) (lf 17114325151)) (node (lf 14698504347) (lf 6124985643284297842702) (lf 14698504347) (lf 14698504347)) (node (lf 2105599) (lf 8560172046994641551398) (lf 2105599) (lf 2105599))) (node (node (lf 99517413531813) (lf 8043564128240474112028) (lf 99517413531813) (lf 99517413531813)) (node (lf 128106595147973) (lf 9372081013107238862932) (lf 128106595147973) (lf 128106595147973)) (node (lf 1925351) (lf 8560235084195285319694) (lf 1925351) (lf 1925351)) (node (lf 3260711) (lf 945866980341727306) (lf 3260711) (lf 3260711)))) (node (node (node (lf 109962438312080) (lf 3211631) (lf 109962438312080) (lf 109962438312080)) (node (lf 3288719401) (lf 9372062969021915398174) (lf 3288719401) (lf 3288719401)) (node (lf 5436465169) (lf 945838393777602582) (lf 5436465169) (lf 5436465169)) (node (lf 132507192090831) (lf 7231871356900223533078) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10182981059645284720644) (lf 981901280086278228) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 12416524441) (lf 8855401020266358947884) (lf 12416524441) (lf 12416524441)) (node (lf 119311441748119) (lf 909834887673495620) (lf 119311441748119) (lf 119311441748119)) (node (lf 66528440148023) (lf 7748542322750639390746) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1286173) (lf 7379409281792660979736) (lf 1286173) (lf 1286173)) (node (lf 2105529) (lf 9371909862027747311674) (lf 2105529) (lf 2105529)) (node (lf 14832804045) (lf 8707538820807587446798) (lf 14832804045) (lf 14832804045)) (node (lf 3416479) (lf 8707809049979369701414) (lf 3416479) (lf 3416479))) (node (node (lf 819750800968704134) (lf 9150485866255372320796) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1486237360290627659) (lf 88521021857818) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 15638257831) (lf 675621315885056020) (lf 15638257831) (lf 15638257831)) (lf 3473723))) (node (node (node (lf 94568470151306) (lf 3506553) (lf 94568470151306) (lf 94568470151306)) (node (lf 16174686377) (lf 8043618178033072422952) (lf 16174686377) (lf 16174686377)) (node (lf 50033618231379) (lf 1157536165243994138) (lf 50033618231379) (lf 50033618231379)) (node (lf 8855513644349823500462) (lf 7748524306153106620438) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 47832447049751) (lf 6346382602065745772560) (lf 47832447049751) (lf 47832447049751)) (node (lf 8389107771) (lf 8855256906177794457646) (lf 8389107771) (lf 8389107771)) (node (lf 8120901717) (lf 1157540566243360838) (lf 8120901717) (lf 8120901717)) (node (lf 16980336827) (lf 7305658340891777351716) (lf 16980336827) (lf 16980336827))) (node (node (lf 52228882915343) (lf 7896134288639582126104) (lf 52228882915343) (lf 52228882915343)) (node (lf 117111747322053) (lf 9150548940839411433544) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967070927) (lf 7453223274187839537166) (lf 14967070927) (lf 14967070927)) (node (lf 3293461) (lf 8560199085085080240196) (lf 3293461) (lf 3293461))) (node (node (lf 128104984289447) (lf 7379472335485979164702) (lf 128104984289447) (lf 128104984289447)) (node (lf 12249124504285802504260) (lf 882794047180668942) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 128108608430249) (lf 7748380189865518874644) (lf 128108608430249) (lf 128108608430249)) (lf 3162439)))) (node (node (node (node (lf 4764852231) (lf 3277139) (lf 4764852231) (lf 4764852231)) (node (lf 11879686309) (lf 9371765731446508404766) (lf 11879686309) (lf 11879686309)) (node (lf 43435743043599) (lf 725164212334313492) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727060930605) (lf 8707773011286746021908) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 113811198697611) (lf 1135014318145765392) (lf 113811198697611) (lf 113811198697611)) (node (lf 1499191) (lf 9372080988917983051816) (lf 1499191) (lf 1499191)) (node (lf 14832804051) (lf 1157533966891794468) (lf 14832804051) (lf 14832804051)) (node (lf 132507192074417) (lf 7305649328194964455450) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10330573028833030774806) (lf 6862963493724590800912) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 4228243487) (lf 9150666020136072118318) (lf 4228243487) (lf 4228243487)) (node (lf 50033349713947) (lf 1157555960211685458) (lf 50033349713947) (lf 50033349713947)) (node (lf 14093889002893308837950) (lf 8560235096289913225252) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 1319071) (lf 9150296715071022415900) (lf 1319071) (lf 1319071)) (node (lf 8486466154191170060422) (lf 7896161339924160348238) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1810641) (lf 882783600209592334) (lf 1810641) (lf 1810641)) (node (lf 3359007) (lf 8707809067571555745862) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13490069639) (lf 3473761) (lf 13490069639) (lf 13490069639)) (node (lf 131403519221903) (lf 9371873817837565493278) (lf 131403519221903) (lf 131403519221903)) (node (lf 122609439662223) (lf 1157555956050935828) (lf 122609439662223) (lf 122609439662223)) (node (lf 9298226494919463764140) (lf 8707556839604143472662) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 11879456911) (lf 981891931754414110) (lf 11879456911) (lf 11879456911)) (node (lf 3825639449) (lf 7896125292435443646508) (lf 3825639449) (lf 3825639449)) (node (lf 65426915254343) (lf 1157536166049300518) (lf 65426915254343) (lf 65426915254343)) (node (lf 16980287669) (lf 7453367395972985421850) (lf 16980287669) (lf 16980287669))) (node (node (lf 1270064576834289691) (lf 8855364976076177129488) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 96718788214909369626001440) (lf 7896161326730020814902) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8389369947) (lf 8559955861018387841038) (lf 8389369947) (lf 8389369947)) (node (lf 3162371) (lf 7453376409769309945894) (lf 3162371) (lf 3162371))) (node (node (lf 125356406571173) (lf 8043600157037493141532) (lf 125356406571173) (lf 125356406571173)) (node (lf 128107668906183) (lf 9298276023513268551766) (lf 128107668906183) (lf 128107668906183)) (node (lf 15906709733) (lf 8707908115977032499214) (lf 15906709733) (lf 15906709733)) (node (lf 3424553) (lf 1062960570653573194) (lf 3424553) (lf 3424553)))) (node (node (node (lf 10403045515) (lf 3342703) (lf 10403045515) (lf 10403045515)) (node (lf 3288702993) (lf 8855211866882985787432) (lf 3288702993) (lf 3288702993)) (node (lf 7583965257) (lf 1062938032812687382) (lf 7583965257) (lf 7583965257)) (node (lf 140203907735759) (lf 8560036930209727168534) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 117110136316053) (lf 1080981571400237142) (lf 117110136316053) (lf 117110136316053)) (node (lf 4094124059) (lf 8855419034664868462636) (lf 4094124059) (lf 4094124059)) (node (lf 118211661586583) (lf 1044942874347372612) (lf 118211661586583) (lf 118211661586583)) (node (lf 69826975031351) (lf 909811795043631130) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10478164998020239958036) (lf 9297870665461944008728) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 9445588753034933305504) (lf 9371927876426256826426) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16980353181) (lf 6125012664882062114830) (lf 16980353181) (lf 16980353181)) (node (lf 3547567) (lf 8781695105466144456742) (lf 3547567) (lf 3547567))) (node (node (lf 1384489) (lf 9298122869240100470812) (lf 1384489) (lf 1384489)) (node (lf 120410416455883) (lf 141303082745889) (lf 120410416455883) (lf 120410416455883)) (node (lf 1071984270166769830) (lf 7453178241490100633620) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3375425))) (node (node (node (lf 112161730035856) (lf 3375485) (lf 112161730035856) (lf 112161730035856)) (node (lf 1491124) (lf 9298059825442386935848) (lf 1491124) (lf 1491124)) (node (lf 1522266157846528083) (lf 1157540563290570778) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1974385) (lf 7748542320551616135190) (lf 1974385) (lf 1974385))) (node (node (lf 10256777044239291965446) (lf 7526974222785304559632) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 8389107757) (lf 7600959373956556062766) (lf 8389107757) (lf 8389107757)) (node (lf 8120901657) (lf 1157555959406379078) (lf 8120901657) (lf 8120901657)) (node (lf 139654890078394) (lf 8707610890496253411364) (lf 139654890078394) (lf 139654890078394))) (node (node (lf 52231030431767) (lf 9371909843336049639448) (lf 52231030431767) (lf 52231030431767)) (node (lf 1026937276696404162) (lf 9372026963314640552008) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 17114587351) (lf 8781388847497343172622) (lf 17114587351) (lf 17114587351)) (node (lf 3293463) (lf 8560235113882099269700) (lf 3293463) (lf 3293463))) (node (node (lf 12416524453) (lf 6641611579735509680158) (lf 12416524453) (lf 12416524453)) (node (lf 130305886871749) (lf 909815644944941070) (lf 130305886871749) (lf 130305886871749)) (node (lf 132506789159081) (lf 747678909923115028) (lf 132506789159081) (lf 132506789159081)) (lf 3293511))))) (node (node (node (node (node (lf 17314136068) (lf 3490121) (lf 17314136068) (lf 17314136068)) (node (lf 3959808045) (lf 8855220868584682405918) (lf 3959808045) (lf 3959808045)) (node (lf 130306155323589) (lf 1044923633766301710) (lf 130306155323589) (lf 130306155323589)) (node (lf 9150634525732254580904) (lf 8707745989688981749780) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 43433863553039) (lf 3506557) (lf 43433863553039) (lf 43433863553039)) (node (lf 12416622741) (lf 7896134297435675148328) (lf 12416622741) (lf 12416622741)) (node (lf 119861130453186) (lf 1071945232335880218) (lf 119861130453186) (lf 119861130453186)) (node (lf 62129856913457) (lf 8560235088593331830806) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 100615985488007) (lf 8855139796094808195088) (lf 100615985488007) (lf 100615985488007)) (node (lf 12685058221) (lf 8855355985369596788782) (lf 12685058221) (lf 12685058221)) (node (lf 14564368585) (lf 1044946175029739594) (lf 14564368585) (lf 14564368585)) (node (lf 1711438235534458972) (lf 8781532974780047196196) (lf 1711438235534458972) (lf 1711438235534458972))) (node (node (lf 122606218043535) (lf 6346391615862070296604) (lf 122606218043535) (lf 122606218043535)) (node (lf 1468220762757857351) (lf 9298086866831360507980) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 778321) (lf 7748380186566983991310) (lf 778321) (lf 778321)) (node (lf 3490073) (lf 8781695121958818873412) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1237127) (lf 3424597) (lf 1237127) (lf 1237127)) (node (lf 1062952877965025444) (lf 7896044219945569435678) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 100949364644900102929465358) (lf 882794047583322132) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1639371844329504812) (lf 8781596016378737475604) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 7600842263877932630150) (lf 900827138327379996) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11437512784544570728470) (lf 9150368781461153497132) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 14564368581) (lf 1157540563961659428) (lf 14564368581) (lf 14564368581)) (node (lf 9445818464107210014928) (lf 8781388854094412939290) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 12416393365) (lf 8043564121643404345360) (lf 12416393365) (lf 12416393365)) (node (lf 12819325087) (lf 9372080992216517935150) (lf 12819325087) (lf 12819325087)) (node (lf 14832853147) (lf 1157555961688080488) (lf 14832853147) (lf 14832853147)) (node (lf 17114587327) (lf 1044925281423130660) (lf 17114587327) (lf 17114587327))) (node (node (lf 29140078370853) (lf 7895981168451274506268) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729259987013) (lf 9298276019115222040654) (lf 57729259987013) (lf 57729259987013)) (node (lf 1777825) (lf 8781541969884674048014) (lf 1777825) (lf 1777825)) (node (lf 3195173) (lf 1044943973120802886) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13490135185) (lf 3211625) (lf 13490135185) (lf 13490135185)) (node (lf 1071961176731410598) (lf 9371909846634584522782) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 8781587041621250719886) (lf 882794047717539862) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 62129856700463) (lf 7305649325995941199894) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 14027202705) (lf 1144021519950659638) (lf 14027202705) (lf 14027202705)) (node (lf 12416639157) (lf 8855364991469339918380) (lf 12416639157) (lf 12416639157)) (node (lf 47834326425623) (lf 1157554857747251238) (lf 47834326425623) (lf 47834326425623)) (node (lf 136354744402100) (lf 882790197279359002) (lf 136354744402100) (lf 136354744402100))) (node (node (lf 120409073901723) (lf 5829873772398985314328) (lf 120409073901723) (lf 120409073901723)) (node (lf 2105535) (lf 9371909859828724056118) (lf 2105535) (lf 2105535)) (node (lf 8389369933) (lf 6051207674188580175886) (lf 8389369933) (lf 8389369933)) (node (lf 3252619) (lf 891803993603883046) (lf 3252619) (lf 3252619))) (node (node (lf 1324083581899038726) (lf 7822257242551085383708) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 14564270277) (lf 9372026973210245202010) (lf 14564270277) (lf 14564270277)) (node (lf 15906676933) (lf 1071934784559497230) (lf 15906676933) (lf 15906676933)) (node (lf 3260715) (lf 8781713144053909782610) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13758505099) (lf 3482023) (lf 13758505099) (lf 13758505099)) (node (lf 11879702701) (lf 9297942731852075089960) (lf 11879702701) (lf 11879702701)) (node (lf 16174948559) (lf 141297311465494) (lf 16174948559) (lf 16174948559)) (node (lf 131407411798191) (lf 7453367393773962166294) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 116560313385109) (lf 1144052856904466556) (lf 116560313385109) (lf 116560313385109)) (node (lf 12819325083) (lf 9372026947921477763116) (lf 12819325083) (lf 12819325083)) (node (lf 999917878962077846) (lf 1157555959272161348) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 13872528070709319761976) (lf 8707908122574102265882) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 12684861589) (lf 7895990173451506008088) (lf 12684861589) (lf 12684861589)) (node (lf 1613893) (lf 9298077857433082495048) (lf 1613893) (lf 1613893)) (node (lf 6376087583) (lf 8559982882616152113166) (lf 6376087583) (lf 6376087583)) (node (lf 3375377) (lf 7453376426261984362564) (lf 3375377) (lf 3375377))) (node (node (lf 57728185999397) (lf 9371927859933582409756) (lf 57728185999397) (lf 57728185999397)) (node (lf 1679437) (lf 1157507577135939598) (lf 1679437) (lf 1679437)) (node (lf 66527500509225) (lf 7305649324896429572116) (lf 66527500509225) (lf 66527500509225)) (lf 3522881)))) (node (node (node (node (lf 13020250246) (lf 3244363) (lf 13020250246) (lf 13020250246)) (node (lf 19998916652) (lf 7600869293167915466782) (lf 19998916652) (lf 19998916652)) (node (lf 15906480325) (lf 1071934784021995534) (lf 15906480325) (lf 15906480325)) (node (lf 1941739) (lf 7748524305053594992660) (lf 1941739) (lf 1941739))) (node (node (lf 9961593097067841052678) (lf 3441023) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 1548469) (lf 8855401018067335692328) (lf 1548469) (lf 1548469)) (node (lf 51132995510293) (lf 84671053348890) (lf 51132995510293) (lf 51132995510293)) (node (lf 111225898279995991998988336) (lf 8707908120375079010326) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 963870386419859607) (lf 6346391609265000529936) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 16980091037) (lf 8855364992568851546158) (lf 16980091037) (lf 16980091037)) (node (lf 14564270233) (lf 1157555959674814538) (lf 14564270233) (lf 14564270233)) (node (lf 14020102025498287898684) (lf 8707755005684329529380) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 8191210140627843104910) (lf 6862900449926877265948) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 118211393167559) (lf 9298140910026889052236) (lf 118211393167559) (lf 118211393167559)) (node (lf 729121) (lf 747675611388231694) (lf 729121) (lf 729121)) (node (lf 3293467) (lf 1071964471373447236) (lf 3293467) (lf 3293467)))) (node (node (node (lf 11208351879) (lf 3359067) (lf 11208351879) (lf 11208351879)) (node (lf 3154436111) (lf 9297996769550045495326) (lf 3154436111) (lf 3154436111)) (node (lf 114912858267791) (lf 909808493555621908) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507057627309) (lf 1062930883839623188) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1187857) (lf 1080971123422527516) (lf 1187857) (lf 1187857)) (node (lf 12819292311) (lf 9371765739143089799212) (lf 12819292311) (lf 12819292311)) (node (lf 121510330671253) (lf 1157555957124677668) (lf 121510330671253) (lf 121510330671253)) (node (lf 9445818463007429755056) (lf 7453232287984164061210) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 32437673631771) (lf 7600896307069098344464) (lf 32437673631771) (lf 32437673631771)) (node (lf 17114325175) (lf 9372026952319524274228) (lf 17114325175) (lf 17114325175)) (node (lf 14698569931) (lf 141303217045614) (lf 14698569931) (lf 14698569931)) (node (lf 1056893) (lf 7305793449980110340134) (lf 1056893) (lf 1056893))) (node (node (lf 1315075283132653572) (lf 6862972507520915324956) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 12101532535098593321028) (lf 9371909876321398472788) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 1892581) (lf 8707773007988211138574) (lf 1892581) (lf 1892581)) (node (lf 3162407) (lf 8560235117180634153034) (lf 3162407) (lf 3162407)))) (node (node (node (lf 109961364504710) (lf 3309933) (lf 109961364504710) (lf 109961364504710)) (node (lf 1071961176664227982) (lf 9371927861033094037534) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5436465229) (lf 909815645481811990) (lf 5436465229) (lf 5436465229)) (node (lf 1648379043718479918) (lf 8707601875600417259542) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 46731190542357) (lf 1117004870861127756) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416622761) (lf 7896161321232462676012) (lf 12416622761) (lf 12416622761)) (node (lf 103366625961301253300994070) (lf 141298385207334) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 8121147447) (lf 8707755000186771390490) (lf 8121147447) (lf 8121147447))) (node (node (lf 981886983952629915) (lf 8043483061248158040088) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 2105533) (lf 9372062982216054931510) (lf 2105533) (lf 2105533)) (node (lf 14832853197) (lf 7453160223793056235534) (lf 14832853197) (lf 14832853197)) (node (lf 3318163) (lf 8781559997477323096102) (lf 3318163) (lf 3318163))) (node (node (lf 96218610196615) (lf 9297996768450533867548) (lf 96218610196615) (lf 96218610196615)) (node (lf 8560262142083443769540) (lf 9372081032898448162936) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15369543845) (lf 7453160227091591118868) (lf 15369543845) (lf 15369543845)) (node (lf 3359031) (lf 1071986461606002796) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13758603409) (lf 3424633) (lf 13758603409) (lf 13758603409)) (node (lf 11879686313) (lf 8855256902879259574312) (lf 11879686313) (lf 11879686313)) (node (lf 16174948553) (lf 882794047985975322) (lf 16174948553) (lf 16174948553)) (node (lf 140203773255855) (lf 8781532967083465801750) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 30238650343447) (lf 7600743184681767469072) (lf 30238650343447) (lf 30238650343447)) (node (lf 4094124085) (lf 7600878309163263246382) (lf 4094124085) (lf 4094124085)) (node (lf 5973401673) (lf 945864778902454305) (lf 5973401673) (lf 5973401673)) (node (lf 17114833083) (lf 1062934182374506522) (lf 17114833083) (lf 17114833083))) (node (node (lf 34636696870935) (lf 9371765728147973521432) (lf 34636696870935) (lf 34636696870935)) (node (lf 1459208065542299652) (lf 9371873840927309676616) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 8523604047) (lf 6125057700878335901710) (lf 8523604047) (lf 8523604047)) (node (lf 3490065) (lf 8781541999571487998020) (lf 3490065) (lf 3490065))) (node (node (lf 11342766245) (lf 6862945487022662680606) (lf 11342766245) (lf 11342766245)) (node (lf 59928820162629) (lf 1157515273717448718) (lf 59928820162629) (lf 59928820162629)) (node (lf 136905372803303) (lf 738671710668357652) (lf 136905372803303) (lf 136905372803303)) (lf 3227973)))) (node (node (node (node (lf 1105927) (lf 3391821) (lf 1105927) (lf 1105927)) (node (lf 4094009381) (lf 7600878300367170224158) (lf 4094009381) (lf 4094009381)) (node (lf 44535523139655) (lf 88520216461326) (lf 44535523139655) (lf 44535523139655)) (node (lf 1925323) (lf 891794097999233044) (lf 1925323) (lf 1925323))) (node (node (lf 96217938927759) (lf 954870333050617872) (lf 96217938927759) (lf 96217938927759)) (node (lf 12416622757) (lf 9372026945722454507560) (lf 12416622757) (lf 12416622757)) (node (lf 14564368595) (lf 882795697723179044) (lf 14564368595) (lf 14564368595)) (node (lf 132507192107217) (lf 1071939182606008342) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 31337759301653) (lf 8043492064049366286352) (lf 31337759301653) (lf 31337759301653)) (node (lf 8523341883) (lf 9150548926545760272430) (lf 8523341883) (lf 8523341883)) (node (lf 51133398278171) (lf 1157552661676752978) (lf 51133398278171) (lf 51133398278171)) (node (lf 69826975227999) (lf 8560199067492894195748) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 270365) (lf 7895918118056491204636) (lf 270365) (lf 270365)) (node (lf 118211393151111) (lf 9298276018015710412876) (lf 118211393151111) (lf 118211393151111)) (node (lf 2105567) (lf 8560172033800502018062) (lf 2105567) (lf 2105567)) (node (lf 3440925) (lf 8781560015069509140550) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13356032135) (lf 3375457) (lf 13356032135) (lf 13356032135)) (node (lf 91277957943850287122137102) (lf 8043708244528061857822) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 122609439694991) (lf 1157540562887917588) (lf 122609439694991) (lf 122609439694991)) (node (lf 9298240007368016167084) (lf 7305604289999667413014) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1225023082331373585) (lf 918841536971112478) (lf 1225023082331373585) (lf 1225023082331373585)) (node (lf 3825655833) (lf 9298059827641410191404) (lf 3825655833) (lf 3825655833)) (node (lf 1761367) (lf 891803996489564198) (lf 1761367) (lf 1761367)) (node (lf 16711852213) (lf 8781397861293667696666) (lf 16711852213) (lf 16711852213))) (node (node (lf 1270046982769180699) (lf 9371864802941729341456) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 516145) (lf 9371846809433940754486) (lf 516145) (lf 516145)) (node (lf 8191345281055680184474) (lf 7231790287708884205582) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105597) (lf 8707745999584586399782) (lf 2105597) (lf 2105597))) (node (node (lf 125905692598437) (lf 6862999529118679597084) (lf 125905692598437) (lf 125905692598437)) (node (lf 13490512069) (lf 9150666042126304673878) (lf 13490512069) (lf 13490512069)) (node (lf 1892547) (lf 8707809036785230168078) (lf 1892547) (lf 1892547)) (node (lf 3309863) (lf 8707908148962381332554) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1171595) (lf 3244399) (lf 1171595) (lf 1171595)) (node (lf 3288719377) (lf 9372080983420424912926) (lf 3288719377) (lf 3288719377)) (node (lf 5436448841) (lf 1157540563022135318) (lf 5436448841) (lf 5436448841)) (node (lf 132507192090799) (lf 7305658333195195957270) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10182981059645553156100) (lf 1080980471888609364) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 16711622825) (lf 9150548925446248644652) (lf 16711622825) (lf 16711622825)) (node (lf 119311441649815) (lf 1157536168062566468) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523800663) (lf 8560199061995336056858) (lf 8523800663) (lf 8523800663))) (node (node (lf 33537051025429) (lf 7600770210677578252312) (lf 33537051025429) (lf 33537051025429)) (node (lf 1450145) (lf 8855419042361449857082) (lf 1450145) (lf 1450145)) (node (lf 14832803997) (lf 8781325797102559870990) (lf 14832803997) (lf 14832803997)) (node (lf 3449251) (lf 8781596026274342125606) (lf 3449251) (lf 3449251))) (node (node (lf 1035923583082487942) (lf 7896134290838605381660) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 181424653697099) (lf 91270270689318) (lf 181424653697099) (lf 181424653697099)) (node (lf 16040911047) (lf 6051225691885624573972) (lf 16040911047) (lf 16040911047)) (lf 3506491))) (node (node (node (lf 112160656195722) (lf 3539321) (lf 112160656195722) (lf 112160656195722)) (node (lf 16174686353) (lf 7527172394363048755240) (lf 16174686353) (lf 16174686353)) (node (lf 5839167571) (lf 945840589646340122) (lf 5839167571) (lf 5839167571)) (node (lf 9372026984762365821102) (lf 8707754997987748134934) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10256632915856673923078) (lf 6420169578360718196752) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 4094074909) (lf 9150404811357684154414) (lf 4094074909) (lf 4094074909)) (node (lf 5973385241) (lf 1157552660871446598) (lf 5973385241) (lf 5973385241)) (node (lf 17114554555) (lf 7453232293481722200100) (lf 17114554555) (lf 17114554555))) (node (node (lf 52231030431771) (lf 7896161310237346398232) (lf 52231030431771) (lf 52231030431771)) (node (lf 125907840344261) (lf 9371909869724328706120) (lf 125907840344261) (lf 125907840344261)) (node (lf 17114587355) (lf 7748371179367729233934) (lf 17114587355) (lf 17114587355)) (node (lf 3326229) (lf 8707773037675025088580) (lf 3326229) (lf 3326229))) (node (node (lf 12416524455) (lf 8043555122140730982430) (lf 12416524455) (lf 12416524455)) (node (lf 114912724082885) (lf 1157532865903755278) (lf 114912724082885) (lf 114912724082885)) (node (lf 128108474212521) (lf 8560036929110215540756) (lf 128108474212521) (lf 128108474212521)) (lf 3211591)))) (node (node (node (node (lf 2617434119) (lf 3293523) (lf 2617434119) (lf 2617434119)) (node (lf 15906250925) (lf 7379535385880762466334) (lf 15906250925) (lf 15906250925)) (node (lf 61029271330891) (lf 1157509776561881108) (lf 61029271330891) (lf 61029271330891)) (node (lf 62129722466349) (lf 8781559987581718446100) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 113810124955783) (lf 878288799225069596) (lf 113810124955783) (lf 113810124955783)) (node (lf 31339772698647) (lf 6715398563727063498796) (lf 31339772698647) (lf 31339772698647)) (node (lf 121510330785941) (lf 909817295487451172) (lf 121510330785941) (lf 121510330785941)) (node (lf 132507057856721) (lf 7453223280784909303834) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10330573028833030774804) (lf 7895981161854204739600) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 8523341871) (lf 9298239972726016966702) (lf 8523341871) (lf 8523341871)) (node (lf 12765570287955625000986) (lf 115456640434209) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 14093889002892771967038) (lf 8707809048879858073636) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 1319069) (lf 9297870667660967264284) (lf 1319069) (lf 1319069)) (node (lf 8486466157489704943750) (lf 8855401038958056620110) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2105565) (lf 7453376396575170412558) (lf 2105565) (lf 2105565)) (node (lf 3408159) (lf 8781596043866528170054) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11342651527) (lf 3490145) (lf 11342651527) (lf 11342651527)) (node (lf 131404458746023) (lf 7896161313535881281566) (lf 131404458746023) (lf 131404458746023)) (node (lf 131405532684431) (lf 141297177247764) (lf 131405532684431) (lf 131405532684431)) (node (lf 9298240007367613317292) (lf 8781343815899115896854) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 14026940559) (lf 1080971123556745246) (lf 14026940559) (lf 14026940559)) (node (lf 8120639541) (lf 8043699245025388494892) (lf 8120639541) (lf 8120639541)) (node (lf 48934106488855) (lf 945847192018108454) (lf 48934106488855) (lf 48934106488855)) (node (lf 15369674933) (lf 7748515301152875118618) (lf 15369674933) (lf 15369674933))) (node (node (lf 87421711769739) (lf 8855419019271705673744) (lf 87421711769739) (lf 87421711769739)) (node (lf 1564861) (lf 9371900852629469298742) (lf 1564861) (lf 1564861)) (node (lf 6241869853) (lf 8707529813608332689422) (lf 6241869853) (lf 6241869853)) (node (lf 3187075) (lf 7748524314949199642662) (lf 3187075) (lf 3187075))) (node (node (lf 1368103) (lf 9371765730346996776988) (lf 1368103) (lf 1368103)) (node (lf 15638012103) (lf 9372062999808240975958) (lf 15638012103) (lf 15638012103)) (node (lf 1908965) (lf 8781695092272004923406) (lf 1908965) (lf 1908965)) (node (lf 3506473) (lf 1071967769908330570) (lf 3506473) (lf 3506473)))) (node (node (node (lf 13624270987) (lf 3375473) (lf 13624270987) (lf 13624270987)) (node (lf 7583703085) (lf 7379481348182792060968) (lf 7583703085) (lf 7583703085)) (node (lf 5436416017) (lf 1157554856673509398) (lf 5436416017) (lf 5436416017)) (node (lf 140203907735727) (lf 8707610882799672016918) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 117110136348821) (lf 1135024766928781398) (lf 117110136348821) (lf 117110136348821)) (node (lf 1414164371881811994) (lf 9298140892434703007788) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 999917878962176198) (lf 1157552660737228868) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 2039929) (lf 8560235090792355086362) (lf 2039929) (lf 2039929))) (node (node (lf 10537361557) (lf 9371657641756916432920) (lf 10537361557) (lf 10537361557)) (node (lf 1614019) (lf 9372026955618059157562) (lf 1614019) (lf 1614019)) (node (lf 1826911) (lf 7231817309306648477710) (lf 1826911) (lf 1826911)) (node (lf 3211535) (lf 1044926380934758438) (lf 3211535) (lf 3211535))) (node (node (lf 26940786663461) (lf 9371909845535072895004) (lf 26940786663461) (lf 26940786663461)) (node (lf 8634058124478226456770) (lf 17247944737) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1908841) (lf 7748326146669990330388) (lf 1908841) (lf 1908841)) (lf 3408193))) (node (node (node (lf 1171471) (lf 3391869) (lf 1171471) (lf 1171471)) (node (lf 1523892) (lf 9371846801737359360040) (lf 1523892) (lf 1523892)) (node (lf 120410953392339) (lf 1044923634571608090) (lf 120410953392339) (lf 120410953392339)) (node (lf 62129856946281) (lf 8560199059796312801302) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 87421443301511) (lf 7600761199080276983824) (lf 87421443301511) (lf 87421443301511)) (node (lf 8389107741) (lf 8855337970971087274030) (lf 8389107741) (lf 8389107741)) (node (lf 14564384981) (lf 108862456643654) (lf 14564384981) (lf 14564384981)) (node (lf 139654889947322) (lf 747687706016137252) (lf 139654889947322) (lf 139654889947322))) (node (node (lf 86441664369572614550798358) (lf 9371927857734559154200) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1026937276964839618) (lf 9298276015816687157320) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 14967038111) (lf 738668412133474318) (lf 14967038111) (lf 14967038111)) (node (lf 3326231) (lf 8707809066472044118084) (lf 3326231) (lf 3326231))) (node (node (lf 15637749925) (lf 6862972508620426952734) (lf 15637749925) (lf 15637749925)) (node (lf 13758980293) (lf 1157536164438687758) (lf 13758980293) (lf 13758980293)) (node (lf 136904835670185) (lf 7305793440084505690132) (lf 136904835670185) (lf 136904835670185)) (lf 3342663))))) (node (node (node (node (node (lf 1138823) (lf 3539273) (lf 1138823) (lf 1138823)) (node (lf 163831125229612) (lf 9150368773764572102686) (lf 163831125229612) (lf 163831125229612)) (node (lf 14027432133) (lf 1044913187533422606) (lf 14027432133) (lf 14027432133)) (node (lf 9150666052579047833768) (lf 8781532965983954173972) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 43433863536647) (lf 3539325) (lf 43433863536647) (lf 43433863536647)) (node (lf 1515701) (lf 8855364989270316662824) (lf 1515701) (lf 1515701)) (node (lf 1744981) (lf 1157555956453589018) (lf 1744981) (lf 1744981)) (node (lf 62129722695761) (lf 8707809041183276679190) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 118209782210711) (lf 9150287701274697891856) (lf 118209782210711) (lf 118209782210711)) (node (lf 12685058205) (lf 7822347324439237607470) (lf 12685058205) (lf 12685058205)) (node (lf 16711885013) (lf 1157552661139882058) (lf 16711885013) (lf 16711885013)) (node (lf 1711438235534458940) (lf 882795694837497892) (lf 1711438235534458940) (lf 1711438235534458940))) (node (node (lf 7010483411371519295630) (lf 6420178592157042720796) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1468216364308684806) (lf 9150548943038434689100) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 761945) (lf 8560036925811680657422) (lf 761945) (lf 761945)) (node (lf 3522841) (lf 1044942873609175108) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1368199) (lf 3490133) (lf 1368199) (lf 1368199)) (node (lf 1433647) (lf 8043618172535514284062) (lf 1433647) (lf 1433647)) (node (lf 131405666967755) (lf 1157532866306408468) (lf 131405666967755) (lf 131405666967755)) (node (lf 1639378441399271468) (lf 945837293527777300) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 7600842271574581174410) (lf 927848736091652124) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 12416639143) (lf 9297942734051098345516) (lf 12416639143) (lf 12416639143)) (node (lf 119311307415701) (lf 1157552658589745188) (lf 119311307415701) (lf 119311307415701)) (node (lf 9445818464107210014896) (lf 738675009203240986) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 14563877013) (lf 6862999522521609830416) (lf 14563877013) (lf 14563877013)) (node (lf 17114325179) (lf 9371765743541136310324) (lf 17114325179) (lf 17114325179)) (node (lf 14967070931) (lf 141302814392424) (lf 14967070931) (lf 14967070931)) (node (lf 1153061708313116862) (lf 8781713118765142343716) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 24741763391493) (lf 8043555121041219354652) (lf 24741763391493) (lf 24741763391493)) (node (lf 57729796874311) (lf 9372062995410194464846) (lf 57729796874311) (lf 57729796874311)) (node (lf 2105553) (lf 891790799464349710) (lf 2105553) (lf 2105553)) (node (lf 3227941) (lf 8781713137456840015942) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13490266257) (lf 3228009) (lf 13490266257) (lf 13490266257)) (node (lf 1071953480082833550) (lf 8855419026968287068190) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 8781650092566125297806) (lf 1157532866440626198) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 69826438094895) (lf 7453223278585886048278) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1220629) (lf 981891933633462330) (lf 1220629) (lf 1220629)) (node (lf 12416639145) (lf 9150512896649229615148) (lf 12416639145) (lf 12416639145)) (node (lf 65426781003799) (lf 1071947981584711718) (lf 65426781003799) (lf 65426781003799)) (node (lf 138553767657652) (lf 7453376403172240179226) (lf 138553767657652) (lf 138553767657652))) (node (node (lf 120409073868939) (lf 6715317487938654404632) (lf 120409073868939) (lf 120409073868939)) (node (lf 1548473) (lf 9371927874227233570870) (lf 1548473) (lf 1548473)) (node (lf 6241755165) (lf 6124994650483552600078) (lf 6241755165) (lf 6241755165)) (node (lf 3260675) (lf 7748542329347709157414) (lf 3260675) (lf 3260675))) (node (node (lf 1324087979945549830) (lf 8043618171436002656284) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 15638012101) (lf 9298276037806919712880) (lf 15638012101) (lf 15638012101)) (node (lf 15906676901) (lf 6051207677487115059220) (lf 15906676901) (lf 15906676901)) (node (lf 3309867) (lf 1062964968700084306) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11611119755) (lf 3506545) (lf 11611119755) (lf 11611119755)) (node (lf 11879702697) (lf 9371729708147047514152) (lf 11879702697) (lf 11879702697)) (node (lf 14027448465) (lf 738678859909857306) (lf 14027448465) (lf 14027448465)) (node (lf 140203773452495) (lf 7748515298953851863062) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 116560313417877) (lf 5756068777307456864272) (lf 116560313417877) (lf 116560313417877)) (node (lf 1564859) (lf 9298276000423524368428) (lf 1564859) (lf 1564859)) (node (lf 999917328870719638) (lf 141300398473284) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16712016089) (lf 8781695098869074690074) (lf 16712016089) (lf 16712016089))) (node (node (lf 8117414157133615939732) (lf 7379517368183718068248) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 46734412161093) (lf 9371864833728054919240) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376054863) (lf 8707556835206096961550) (lf 6376054863) (lf 6376054863)) (node (lf 3408145) (lf 7748524331441874059332) (lf 3408145) (lf 3408145))) (node (node (lf 10920724719606218145828) (lf 9372026939125384740892) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 44535388921925) (lf 725164211931660302) (lf 44535388921925) (lf 44535388921925)) (node (lf 1621361844068098120) (lf 7453223277486374420500) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3547567)))) (node (node (node (node (lf 2483200005) (lf 3260747) (lf 2483200005) (lf 2483200005)) (node (lf 19998916654) (lf 8043591150937750011934) (lf 19998916654) (lf 19998916654)) (node (lf 15906611405) (lf 1071945231530573838) (lf 15906611405) (lf 15906611405)) (node (lf 15906726091) (lf 8560181044298291658772) (lf 15906726091) (lf 15906726091))) (node (node (lf 9961593105863934074886) (lf 3506559) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 12148056213) (lf 9150548923247225389096) (lf 12148056213) (lf 12148056213)) (node (lf 12544200349672429731860) (lf 141297579900954) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 111225898279995991730552880) (lf 8781695096670051434518) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 963870386017198214) (lf 6420178585559972954128) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 4228341815) (lf 9150512897748741242926) (lf 4228341815) (lf 4228341815)) (node (lf 16711884953) (lf 111061479899210) (lf 16711884953) (lf 16711884953)) (node (lf 2072813) (lf 8781541981979301953572) (lf 2072813) (lf 2072813))) (node (node (lf 8191210140627843072142) (lf 7526983236581629083676) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 127007486189767) (lf 9150666036628746534988) (lf 127007486189767) (lf 127007486189767)) (node (lf 106390194915959185433296928) (lf 7305793436785970806798) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3326235) (lf 7748542346939895201862) (lf 3326235) (lf 3326235)))) (node (node (node (lf 13355835527) (lf 3490139) (lf 13355835527) (lf 13355835527)) (node (lf 7449468967) (lf 9371783745845017919518) (lf 7449468967) (lf 7449468967)) (node (lf 131405666967695) (lf 909815645347594260) (lf 131405666967695) (lf 131405666967695)) (node (lf 130307497500845) (lf 1071938083094380564) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1225023081257508878) (lf 878296495940796446) (lf 1225023081257508878) (lf 1225023081257508878)) (node (lf 12282290327) (lf 7527172396562072010796) (lf 12282290327) (lf 12282290327)) (node (lf 14832803989) (lf 141298250989604) (lf 14832803989) (lf 14832803989)) (node (lf 974931) (lf 7748380193164053757978) (lf 974931) (lf 974931))) (node (node (lf 50029859676187) (lf 8043618164838932889616) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819226783) (lf 9372080995515052818484) (lf 12819226783) (lf 12819226783)) (node (lf 120410684874907) (lf 5534689832924518449166) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056889) (lf 7453367402570055188518) (lf 1056889) (lf 1056889))) (node (node (lf 1315079681179164676) (lf 7600842270470639566876) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 114912455614661) (lf 9298239993616737894484) (lf 114912455614661) (lf 114912455614661)) (node (lf 1925349) (lf 8781559984283183562766) (lf 1925349) (lf 1925349)) (node (lf 3211559) (lf 8707809069770579001418) (lf 3211559) (lf 3211559)))) (node (node (node (lf 109962438246534) (lf 3342701) (lf 109962438246534) (lf 109962438246534)) (node (lf 1450033) (lf 9298239963929923944478) (lf 1450033) (lf 1450033)) (node (lf 5436465225) (lf 1157536164975558678) (lf 5436465225) (lf 5436465225)) (node (lf 13503584177088541343790) (lf 8781388851895389683734) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 46732801155093) (lf 1144026468625399884) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416622745) (lf 9298113870836938735660) (lf 12416622745) (lf 12416622745)) (node (lf 103367511432038939215151126) (lf 891820489163980868) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69827109511255) (lf 8781541976481743814682) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 981886983818403978) (lf 6420178589958019465240) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1515697) (lf 9372080996614564446262) (lf 1515697) (lf 1515697)) (node (lf 16980353243) (lf 7748308128972945932302) (lf 16980353243) (lf 16980353243)) (node (lf 3326211) (lf 909818392113397798) (lf 3326211) (lf 3326211))) (node (node (lf 127005875314855) (lf 9371783744745506291740) (lf 127005875314855) (lf 127005875314855)) (node (lf 1663051) (lf 88520216551438) (lf 1663051) (lf 1663051)) (node (lf 16040927463) (lf 7748308132271480815636) (lf 16040927463) (lf 16040927463)) (lf 3359035))) (node (node (node (lf 13758734481) (lf 3449251) (lf 13758734481) (lf 13758734481)) (node (lf 16174686381) (lf 9150404808059149271080) (lf 16174686381) (lf 16174686381)) (node (lf 14027399313) (lf 891801247240732698) (lf 14027399313) (lf 14027399313)) (node (lf 9372026984762366017742) (lf 882787998256103446) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 47830836387863) (lf 7895891089861657165840) (lf 47830836387863) (lf 47830836387863)) (node (lf 4094124077) (lf 7822239238048180518958) (lf 4094124077) (lf 4094124077)) (node (lf 8120901719) (lf 945864784204152902) (lf 8120901719) (lf 8120901719)) (node (lf 16980467931) (lf 1071941381629263898) (lf 16980467931) (lf 16980467931))) (node (node (lf 52228882915351) (lf 8043618169236979400728) (lf 52228882915351) (lf 52228882915351)) (node (lf 1459212463588810756) (lf 7896161336625625464904) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 8523603999) (lf 7231862345302922264590) (lf 8523603999) (lf 8523603999)) (node (lf 3522833) (lf 891820486278299716) (lf 3522833) (lf 3522833))) (node (node (lf 128104447402149) (lf 8043537107742221467678) (lf 128104447402149) (lf 128104447402149)) (node (lf 59929625468997) (lf 747686058359308302) (lf 59929625468997) (lf 59929625468997)) (node (lf 132506789404873) (lf 7231871355800711905300) (lf 132506789404873) (lf 132506789404873)) (lf 3293509)))) (node (node (node (node (lf 1543626759) (lf 3457357) (lf 1543626759) (lf 1543626759)) (node (lf 7315234853) (lf 8043600158137004769310) (lf 7315234853) (lf 7315234853)) (node (lf 52232104534087) (lf 141296774594574) (lf 52232104534087) (lf 52232104534087)) (node (lf 1941613) (lf 7748542319452104507412) (lf 1941613) (lf 1941613))) (node (node (lf 113811198713999) (lf 963877532305375248) (lf 113811198713999) (lf 113811198713999)) (node (lf 12416622741) (lf 9298275998224501112872) (lf 12416622741) (lf 12416622741)) (node (lf 119311307530389) (lf 1157532867380150308) (lf 119311307530389) (lf 119311307530389)) (node (lf 132507192107185) (lf 6125057707475405668378) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 48929945346069) (lf 8855148803294062952464) (lf 48929945346069) (lf 48929945346069)) (node (lf 4228309023) (lf 9298122879135705120814) (lf 4228309023) (lf 4228309023)) (node (lf 51133398212635) (lf 1157554860700041298) (lf 51133398212635) (lf 51133398212635)) (node (lf 69826975227967) (lf 8781559996377811468324) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 270361) (lf 8043492070646436053020) (lf 270361) (lf 270361)) (node (lf 7896134315035445444742) (lf 9372062994310682837068) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1826977) (lf 8707745986390446866446) (lf 1826977) (lf 1826977)) (node (lf 3473693) (lf 909835984299442246) (lf 3473693) (lf 3473693)))) (node (node (node (lf 10268844167) (lf 3408225) (lf 10268844167) (lf 10268844167)) (node (lf 97318524477583) (lf 8855364983772758523934) (lf 97318524477583) (lf 97318524477583)) (node (lf 131405532717199) (lf 1157552657516003348) (lf 131405532717199) (lf 131405532717199)) (node (lf 8855504637150434525356) (lf 7453178242589612261398) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1187983) (lf 927848736225869854) (lf 1187983) (lf 1187983)) (node (lf 8120639543) (lf 9371846803936382615596) (lf 8120639543) (lf 8120639543)) (node (lf 48934106587207) (lf 1157533967026012198) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980418773) (lf 747682208457998362) (lf 16980418773) (lf 16980418773))) (node (node (lf 1270064574955225115) (lf 7896134284241535614992) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 466993) (lf 9371864823832450269238) (lf 466993) (lf 466993)) (node (lf 6241869909) (lf 7453151216593801478158) (lf 6241869909) (lf 6241869909)) (node (lf 2105593) (lf 8781532975879558823974) (lf 2105593) (lf 2105593))) (node (node (lf 125355869667493) (lf 8043591149838238384156) (lf 125355869667493) (lf 125355869667493)) (node (lf 128107132035271) (lf 9298239994716249522262) (lf 128107132035271) (lf 128107132035271)) (node (lf 1925315) (lf 8781596013080202592270) (lf 1925315) (lf 1925315)) (node (lf 3326247) (lf 1044946172144058442) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1269899) (lf 3285391) (lf 1269899) (lf 1269899)) (node (lf 7583703087) (lf 6420241649148895789096) (lf 7583703087) (lf 7583703087)) (node (lf 7583965261) (lf 1044923634303172630) (lf 7583965261) (lf 7583965261)) (node (lf 140203907735783) (lf 7453232285785140805654) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 99516339658901) (lf 1135023667417153620) (lf 99516339658901) (lf 99516339658901)) (node (lf 16711622809) (lf 9298122878036193493036) (lf 16711622809) (lf 16711622809)) (node (lf 122609976631495) (lf 945863684692525124) (lf 122609976631495) (lf 122609976631495)) (node (lf 8523800631) (lf 8707773014585280905242) (lf 8523800631) (lf 8523800631))) (node (node (lf 51129237069845) (lf 8043492068447412797464) (lf 51129237069845) (lf 51129237069845)) (node (lf 2105521) (lf 9150566947541339553850) (lf 2105521) (lf 2105521)) (node (lf 16980353229) (lf 675618017350172686) (lf 16980353229) (lf 16980353229)) (node (lf 3482023) (lf 945847189132427302) (lf 3482023) (lf 3482023))) (node (node (lf 1035927981128999046) (lf 7896161312436369653788) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 181425459003467) (lf 141300800765985) (lf 181425459003467) (lf 181425459003467)) (node (lf 16040911015) (lf 7231817312605183361044) (lf 16040911015) (lf 16040911015)) (lf 3522875))) (node (node (node (lf 112161729937546) (lf 3187075) (lf 112161729937546) (lf 112161729937546)) (node (lf 12550856885) (lf 7600959370658021179432) (lf 12550856885) (lf 12550856885)) (node (lf 6107603027) (lf 945844442769276954) (lf 6107603027) (lf 6107603027)) (node (lf 9372026984762097385646) (lf 8781541974282720559126) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10256777031044749778950) (lf 6641530507245635469328) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 8389107765) (lf 9371765740242601426990) (lf 8389107765) (lf 8389107765)) (node (lf 8120901705) (lf 1157554859894734918) (lf 8120901705) (lf 8120901705)) (node (lf 15772377275) (lf 7748380198661611896868) (lf 15772377275) (lf 15772377275))) (node (node (lf 34636696838159) (lf 8043744270026546003992) (lf 34636696838159) (lf 34636696838159)) (node (lf 954875284611965122) (lf 9150666034429723279432) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 14967070879) (lf 8560027918612425900046) (lf 14967070879) (lf 14967070879)) (node (lf 3211543) (lf 8781560013969997512772) (lf 3211543) (lf 3211543))) (node (node (lf 15637749927) (lf 9150359766565317345310) (lf 15637749927) (lf 15637749927)) (node (lf 130306155323595) (lf 891801246435426318) (lf 130306155323595) (lf 130306155323595)) (node (lf 136905372803273) (lf 8707610881700160389140) (lf 136905372803273) (lf 136905372803273)) (lf 3227975)))) (node (node (node (node (lf 4764917767) (lf 3342675) (lf 4764917767) (lf 4764917767)) (node (lf 12684992677) (lf 7527109338470707314718) (lf 12684992677) (lf 12684992677)) (node (lf 61028197556239) (lf 1157515274120101908) (lf 61028197556239) (lf 61028197556239)) (node (lf 68726792233005) (lf 909808496508747796) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 113811198697607) (lf 878297595318222876) (lf 113811198697607) (lf 113811198697607)) (node (lf 65425170161703) (lf 7527055302971760164908) (lf 65425170161703) (lf 65425170161703)) (node (lf 14295916741) (lf 1157536165915082788) (lf 14295916741) (lf 14295916741)) (node (lf 132507057856689) (lf 7748371185964799000602) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10268893333) (lf 8043555114444149587984) (lf 10268893333) (lf 10268893333)) (node (lf 8523341855) (lf 9372026949020989390894) (lf 8523341855) (lf 8523341855)) (node (lf 12765570287955624935450) (lf 115459526410322) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 115457138711701987074490430) (lf 8781596025174830497828) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1319065) (lf 9371657643955939688476) (lf 1319065) (lf 1319065)) (node (lf 1646665) (lf 9150548944137946316878) (lf 1646665) (lf 1646665)) (node (lf 1810593) (lf 7748524301755060109326) (lf 1810593) (lf 1810593)) (node (lf 3490079) (lf 945864781318471750) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13490135175) (lf 3514795) (lf 13490135175) (lf 13490135175)) (node (lf 131403384938639) (lf 8043735266125826129950) (lf 131403384938639) (lf 131403384938639)) (node (lf 131406606491791) (lf 725164212468531222) (lf 131406606491791) (lf 131406606491791)) (node (lf 1957999) (lf 693636813906198550) (lf 1957999) (lf 1957999))) (node (node (lf 114910844559503) (lf 927848737299611694) (lf 114910844559503) (lf 114910844559503)) (node (lf 3825541145) (lf 8855355984270085161004) (lf 3825541145) (lf 3825541145)) (node (lf 52232641470535) (lf 1157540564095877158) (lf 52232641470535) (lf 52232641470535)) (node (lf 138555109966036) (lf 8560172040397571784730) (lf 138555109966036) (lf 138555109966036))) (node (node (lf 120407060603019) (lf 9371927853336512643088) (lf 120407060603019) (lf 120407060603019)) (node (lf 1564857) (lf 8855401025763917086774) (lf 1564857) (lf 1564857)) (node (lf 6241820749) (lf 8781316789903305113614) (lf 6241820749) (lf 6241820749)) (node (lf 3195139) (lf 8560181054193896308774) (lf 3195139) (lf 3195139))) (node (node (lf 25841275035655) (lf 7379535384781250838556) (lf 25841275035655) (lf 25841275035655)) (node (lf 128107132035269) (lf 9372081014206750490710) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241477) (lf 1044913186795225102) (lf 15638241477) (lf 15638241477)) (node (lf 3162411) (lf 8707908153360427843666) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13624369291) (lf 3408241) (lf 13624369291) (lf 13624369291)) (node (lf 3288670225) (lf 7600842277067709333544) (lf 3288670225) (lf 3288670225)) (node (lf 7583965201) (lf 1071945232067444758) (lf 7583965201) (lf 7583965201)) (node (lf 132507191861423) (lf 8781397859094644441110) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 98966516727957) (lf 1080983770423492698) (lf 98966516727957) (lf 98966516727957)) (node (lf 12685107355) (lf 9371927868729675431980) (lf 12685107355) (lf 12685107355)) (node (lf 8191327264458147414166) (lf 1157554859760517188) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13872528070710259417144) (lf 8707809043382299934746) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 103914386186389) (lf 9371720692151699734552) (lf 103914386186389) (lf 103914386186389)) (node (lf 1630403) (lf 7600977402648716738632) (lf 1630403) (lf 1630403)) (node (lf 6376087639) (lf 7305604285601620901902) (lf 6376087639) (lf 6376087639)) (node (lf 3244303) (lf 8781713119864653971494) (lf 3244303) (lf 3244303))) (node (node (lf 31338833174565) (lf 8855419025868775440412) (lf 31338833174565) (lf 31338833174565)) (node (lf 8634004080183119200394) (lf 725160913396727822) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 66528037642313) (lf 8707556838504631844884) (lf 66528037642313) (lf 66528037642313)) (lf 3440961))) (node (node (node (lf 17043571204103) (lf 3416479) (lf 17043571204103) (lf 17043571204103)) (node (lf 1523894) (lf 8855355982071061905448) (lf 1523894) (lf 1523894)) (node (lf 981902380739748034) (lf 1157552657918656538) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 62129856946257) (lf 8707773012386257649686) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 100615985504407) (lf 7822122127965194256400) (lf 100615985504407) (lf 100615985504407)) (node (lf 12685107381) (lf 9150485876150976970798) (lf 12685107381) (lf 12685107381)) (node (lf 14564384969) (lf 141300532691014) (lf 14564384969) (lf 14564384969)) (node (lf 138554170359994) (lf 7305793448880598712356) (lf 138554170359994) (lf 138554170359994))) (node (node (lf 86441664369572614550765582) (lf 9372026936926361485336) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1630279) (lf 9372062992111659581512) (lf 1630279) (lf 1630279)) (node (lf 17114587343) (lf 7231871352502177021966) (lf 17114587343) (lf 17114587343)) (node (lf 3408153) (lf 8781596042767016542276) (lf 3408153) (lf 3408153))) (node (node (lf 15637815465) (lf 7600842271570151194654) (lf 15637815465) (lf 15637815465)) (node (lf 130306960629963) (lf 945844441963970574) (lf 130306960629963) (lf 130306960629963)) (node (lf 9150666052579048063176) (lf 7453367392674450538516) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3375433))))) (node (node (node (node (node (lf 1597575) (lf 3162443) (lf 1597575) (lf 1597575)) (node (lf 163831125229612) (lf 9371729702649489375262) (lf 163831125229612) (lf 163831125229612)) (node (lf 15906513101) (lf 1157552657113350158) (lf 15906513101) (lf 15906513101)) (node (lf 9150666052578913616040) (lf 882786898744475668) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 43433863667727) (lf 3359103) (lf 43433863667727) (lf 43433863667727)) (node (lf 12685058213) (lf 9150512894450206359592) (lf 12685058213) (lf 12685058213)) (node (lf 51132995625029) (lf 84670314455066) (lf 51132995625029) (lf 51132995625029)) (node (lf 62129722695729) (lf 8781596017478249103382) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 819742003801809030) (lf 9297861653864642740240) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 16980091061) (lf 7896134300734210031662) (lf 16980091061) (lf 16980091061)) (node (lf 14564368537) (lf 1157554860163170378) (lf 14564368537) (lf 14564368537)) (node (lf 1711438235534327868) (lf 7453376408669798318116) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 8191075032088930599054) (lf 6641539521041959993372) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1468220762355195910) (lf 9298122895628379537484) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 729169) (lf 8707610878401625505806) (lf 729169) (lf 729169)) (node (lf 3244315) (lf 8781713136357328388164) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1630343) (lf 3359063) (lf 1630343) (lf 1630343)) (node (lf 3288719375) (lf 8855274911780210950174) (lf 3288719375) (lf 3288719375)) (node (lf 114912858300559) (lf 891801246838079508) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507057873069) (lf 8707908119275567382548) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 7600842271574581174406) (lf 963877533110681628) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 12416639127) (lf 9371729710346070769708) (lf 12416639127) (lf 12416639127)) (node (lf 14564368533) (lf 1157554857613033508) (lf 14564368533) (lf 14564368533)) (node (lf 9445818464107209818288) (lf 7231871359099246788634) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 7969822190145161576596) (lf 9371765723749927010320) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12819292335) (lf 8043618184630142189620) (lf 12819292335) (lf 12819292335)) (node (lf 14967070923) (lf 1157555961956515948) (lf 14967070923) (lf 14967070923)) (node (lf 2105473) (lf 1062939679932645412) (lf 2105473) (lf 2105473))) (node (node (lf 10773132750418941878276) (lf 9371720694350722990108) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 57730333745223) (lf 9372081009808703979598) (lf 57730333745223) (lf 57730333745223)) (node (lf 1712289) (lf 7748542316153569624078) (lf 1712289) (lf 1712289)) (node (lf 3309861) (lf 1062958371630317638) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13490266265) (lf 3178861) (lf 13490266265) (lf 13490266265)) (node (lf 1071961176731410574) (lf 9150566932148176764958) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 8781650092566125265038) (lf 891801246972297238) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1648386740367253582) (lf 7748371183765775745046) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 15944596496389) (lf 1080973874818842696) (lf 15944596496389) (lf 15944596496389)) (node (lf 12416639129) (lf 9298086849239174463532) (lf 12416639129) (lf 12416639129)) (node (lf 65427317907479) (lf 1157555957258895398) (lf 65427317907479) (lf 65427317907479)) (node (lf 8523817079) (lf 7748524308352129875994) (lf 8523817079) (lf 8523817079))) (node (node (lf 837756402579759242) (lf 6862891440528599253016) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 1548465) (lf 9150666024534118629430) (lf 1548465) (lf 1548465)) (node (lf 8389369885) (lf 7231799294908138962958) (lf 8389369885) (lf 8389369885)) (node (lf 3285391) (lf 8560199068592405823526) (lf 3285391) (lf 3285391))) (node (node (lf 1324087980348203014) (lf 8855274910680699322396) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 15638077641) (lf 9372063014101892137072) (lf 15638077641) (lf 15638077641)) (node (lf 1876165) (lf 7231799298206673846292) (lf 1876165) (lf 1876165)) (node (lf 3326251) (lf 1071972167954841682) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13758603403) (lf 3252619) (lf 13758603403) (lf 13758603403)) (node (lf 11879702673) (lf 7379517376979811090472) (lf 11879702673) (lf 11879702673)) (node (lf 14027432137) (lf 1157515274522755098) (lf 14027432137) (lf 14027432137)) (node (lf 140203773452463) (lf 8560172038198548529174) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1237015) (lf 6346364587667236257808) (lf 1237015) (lf 1237015)) (node (lf 12819325083) (lf 9372062976718496792620) (lf 12819325083) (lf 12819325083)) (node (lf 1777753) (lf 909835987185123398) (lf 1777753) (lf 1777753)) (node (lf 1153058409375531192) (lf 1044919783864991770) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 1302559) (lf 7600878297068635340824) (lf 1302559) (lf 1302559)) (node (lf 42336097181701) (lf 8855365006862502707272) (lf 42336097181701) (lf 42336097181701)) (node (lf 8523604055) (lf 8781343811501069385742) (lf 8523604055) (lf 8523604055)) (node (lf 3440913) (lf 8560181070686570725444) (lf 3440913) (lf 3440913))) (node (node (lf 10920940896786848227366) (lf 9372062967922403770396) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 59928551710789) (lf 1157509776159227918) (lf 59928551710789) (lf 59928551710789)) (node (lf 1621357445551554600) (lf 7748371182666264117268) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3178821)))) (node (node (node (node (lf 4630683653) (lf 3293515) (lf 4630683653) (lf 4630683653)) (node (lf 1417261) (lf 8855247890182446678046) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898132676) (lf 1071934785297694734) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1958123) (lf 8707754996888236507156) (lf 1958123) (lf 1958123))) (node (node (lf 9961593105864873598982) (lf 3539327) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1482917) (lf 9298122875837170237480) (lf 1482917) (lf 1482917)) (node (lf 12544200349672429617172) (lf 747687708901818404) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 111225898279994892218925104) (lf 1044917584841736214) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 963870386419851398) (lf 6862900443329807499280) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4228341807) (lf 9298086850338686091310) (lf 4228341807) (lf 4228341807)) (node (lf 1794139) (lf 111059332415562) (lf 1794139) (lf 1794139)) (node (lf 16980484285) (lf 891802894092255268) (lf 16980484285) (lf 16980484285))) (node (node (lf 1318945) (lf 7600770212876601507868) (lf 1318945) (lf 1318945)) (node (lf 113812943986823) (lf 9298239989218691383372) (lf 113812943986823) (lf 113812943986823)) (node (lf 1827033) (lf 7453367389375915655182) (lf 1827033) (lf 1827033)) (node (lf 3375389) (lf 8560199086184591867974) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11208417415) (lf 3539291) (lf 11208417415) (lf 11208417415)) (node (lf 7449468943) (lf 8043681222930297585694) (lf 7449468943) (lf 7449468943)) (node (lf 131405532717255) (lf 909808497246945300) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104127393965) (lf 6051225692985136201750) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10035389090458612408334) (lf 878297595452440606) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 105015642742935) (lf 8855337969871575646252) (lf 105015642742935) (lf 105015642742935)) (node (lf 14295802005) (lf 882796797234806822) (lf 14295802005) (lf 14295802005)) (node (lf 16980582613) (lf 8560036932408750424090) (lf 16980582613) (lf 16980582613))) (node (node (lf 50031738724379) (lf 9150485859658302554128) (lf 50031738724379) (lf 50031738724379)) (node (lf 17114325167) (lf 8855337975369133785142) (lf 17114325167) (lf 17114325167)) (node (lf 14698569883) (lf 6051198666989325418510) (lf 14698569883) (lf 14698569883)) (node (lf 1056881) (lf 7748515307749944885286) (lf 1056881) (lf 1056881))) (node (node (lf 1315079681447600132) (lf 7895990175650529263644) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 119310502125765) (lf 9372026969911710318676) (lf 119310502125765) (lf 119310502125765)) (node (lf 1876163) (lf 909805197973864462) (lf 1876163) (lf 1876163)) (node (lf 3227943) (lf 8781596046065551425610) (lf 3227943) (lf 3227943)))) (node (node (node (lf 109962438312070) (lf 3162479) (lf 109962438312070) (lf 109962438312070)) (node (lf 3288719405) (lf 9372026940224896368670) (lf 3288719405) (lf 3288719405)) (node (lf 7583965263) (lf 945844442500841494) (lf 7583965263) (lf 7583965263)) (node (lf 1648386740299874350) (lf 738672810179985430) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 10182981046451145187332) (lf 963883583041880142) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 16711622837) (lf 9371900847131911159852) (lf 16711622837) (lf 16711622837)) (node (lf 119311441748167) (lf 1157533969039278148) (lf 119311441748167) (lf 119311441748167)) (node (lf 69827109511223) (lf 891797396534116378) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 981886983952621706) (lf 6862900447727854010392) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1515681) (lf 8043735281518988918842) (lf 1515681) (lf 1515681)) (node (lf 14832853149) (lf 8559964868217642598414) (lf 14832853149) (lf 14832853149)) (node (lf 3350935) (lf 8560235097389424853030) (lf 3350935) (lf 3350935))) (node (node (lf 127004935774343) (lf 7896107269240841109532) (lf 127004935774343) (lf 127004935774343)) (node (lf 50033081294923) (lf 88520619204628) (lf 50033081294923) (lf 50033081294923)) (node (lf 15638257863) (lf 8707538824106122330132) (lf 15638257863) (lf 15638257863)) (lf 3391803))) (node (node (node (lf 13758734493) (lf 3473785) (lf 13758734493) (lf 13758734493)) (node (lf 11879653521) (lf 9371765736944066543656) (lf 11879653521) (lf 11879653521)) (node (lf 1728595) (lf 909815645750247450) (lf 1728595) (lf 1728595)) (node (lf 9372026984762366017710) (lf 7453376400973216923670) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 47832447000599) (lf 5829873768000938803216) (lf 47832447000599) (lf 47832447000599)) (node (lf 4094124061) (lf 7896026214343152943150) (lf 4094124061) (lf 4094124061)) (node (lf 5973385289) (lf 945864782056669254) (lf 5973385289) (lf 5973385289)) (node (lf 16980467899) (lf 7231871364596804927524) (lf 16980467899) (lf 16980467899))) (node (node (lf 34636696870927) (lf 7896107267041817853976) (lf 34636696870927) (lf 34636696870927)) (node (lf 1459212463857246212) (lf 8855401035659521736776) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 14967070935) (lf 7305649321597894688782) (lf 14967070935) (lf 14967070935)) (node (lf 3178773) (lf 7748542345840383574084) (lf 3178773) (lf 3178773))) (node (node (lf 11879653543) (lf 6862963501421172195358) (lf 11879653543) (lf 11879653543)) (node (lf 12249124504285802504266) (lf 1157516373229092878) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 136904835915977) (lf 7305658332095684329492) (lf 136904835915977) (lf 136904835915977)) (lf 3342661)))) (node (node (node (node (lf 2617368583) (lf 3457359) (lf 2617368583) (lf 2617368583)) (node (lf 7315365933) (lf 9297978755151535980574) (lf 7315365933) (lf 7315365933)) (node (lf 61028197556295) (lf 725162013311025172) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727060930637) (lf 8560199058696801173524) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 113810124955787) (lf 981891930814890000) (lf 113810124955787) (lf 113810124955787)) (node (lf 12148056213) (lf 9372062974519473537064) (lf 12148056213) (lf 12148056213)) (node (lf 121510330785989) (lf 891802896977936420) (lf 121510330785989) (lf 121510330785989)) (node (lf 132507192074449) (lf 7231862351899992031258) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 84628054252200188107210772) (lf 9371657637358869921808) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8523341879) (lf 9371909855430677545006) (lf 8523341879) (lf 8523341879)) (node (lf 52232909840411) (lf 1071972168693039186) (lf 52232909840411) (lf 52232909840411)) (node (lf 14093889002893308969054) (lf 909817292601770020) (lf 14093889002893308969054) (lf 14093889002893308969054))) (node (node (lf 270353) (lf 8855148809891132719132) (lf 270353) (lf 270353)) (node (lf 8486430125394151096454) (lf 9372081008709192351820) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1810649) (lf 8781532962685419290638) (lf 1810649) (lf 1810649)) (node (lf 3490077) (lf 8560235114981610897478) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11342585991) (lf 3440993) (lf 11342585991) (lf 11342585991)) (node (lf 131403519221927) (lf 9150512888952648220702) (lf 131403519221927) (lf 131403519221927)) (node (lf 131406606491847) (lf 1157554856539291668) (lf 131406606491847) (lf 131406606491847)) (node (lf 9298240007368015970476) (lf 7748326147769501958166) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 11879456911) (lf 963877533244899358) (lf 11879456911) (lf 11879456911)) (node (lf 3825639465) (lf 7600977387255553949740) (lf 3825639465) (lf 3825639465)) (node (lf 48934106587159) (lf 909818394999078950) (lf 48934106587159) (lf 48934106587159)) (node (lf 16980418741) (lf 7305793443383040573466) (lf 16980418741) (lf 16980418741))) (node (node (lf 1270064576834273307) (lf 8043708236831480463376) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 1056825) (lf 9371873831031705026614) (lf 1056825) (lf 1056825)) (node (lf 6241869901) (lf 7748299121773691174926) (lf 6241869901) (lf 6241869901)) (node (lf 2105585) (lf 882796794349125670) (lf 2105585) (lf 2105585))) (node (node (lf 125356406538405) (lf 7896026204447548293148) (lf 125356406538405) (lf 125356406538405)) (node (lf 14027399367) (lf 9372026971011221946454) (lf 14027399367) (lf 14027399367)) (node (lf 128658297356482) (lf 945833994992893966) (lf 128658297356482) (lf 128658297356482)) (node (lf 3408169) (lf 8781713139655863271498) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1663115) (lf 3309935) (lf 1663115) (lf 1663115)) (node (lf 3288703017) (lf 7895981175048344272936) (lf 3288703017) (lf 3288703017)) (node (lf 5436448785) (lf 1157552657650221078) (lf 5436448785) (lf 5436448785)) (node (lf 132507192058063) (lf 7748380190965030502422) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 117108525703317) (lf 981902379597906006) (lf 117108525703317) (lf 117108525703317)) (node (lf 1531963) (lf 9371909854331165917228) (lf 1531963) (lf 1531963)) (node (lf 122609976631447) (lf 1157540566109143108) (lf 122609976631447) (lf 122609976631447)) (node (lf 7986667575) (lf 8781559990880253329434) (lf 7986667575) (lf 7986667575))) (node (node (lf 10478164998020239958042) (lf 8855148807692109463576) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 2105505) (lf 9298140900131284402234) (lf 2105505) (lf 2105505)) (node (lf 14832738461) (lf 6051225688587089690638) (lf 14832738461) (lf 14832738461)) (node (lf 3514795) (lf 8707908129171172032550) (lf 3514795) (lf 3514795))) (node (node (lf 1035927981531652230) (lf 8043735265026314502172) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 181425459019851) (lf 141302814277665) (lf 181425459019851) (lf 181425459019851)) (node (lf 15503777959) (lf 7305604288900155785236) (lf 15503777959) (lf 15503777959)) (lf 3350935))) (node (node (node (lf 112161730035850) (lf 3219847) (lf 112161730035850) (lf 112161730035850)) (node (lf 12483739828) (lf 7896107275837910876200) (lf 12483739828) (lf 12483739828)) (node (lf 6107619411) (lf 945840592800858138) (lf 6107619411) (lf 6107619411)) (node (lf 9372022478413690945710) (lf 891795197510860822) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10256777044238889312262) (lf 6862891436130552741904) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 4094009373) (lf 7600896323561772761134) (lf 4094009373) (lf 4094009373)) (node (lf 5973286937) (lf 1071965573770756166) (lf 5973286937) (lf 5973286937)) (node (lf 139654890078426) (lf 8560036937906308562980) (lf 139654890078426) (lf 139654890078426))) (node (node (lf 52228882882575) (lf 9298122867041077215256) (lf 52228882882575) (lf 52228882882575)) (node (lf 1026932878649893058) (lf 9298239987019668127816) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 14967038159) (lf 8707601871202370748430) (lf 14967038159) (lf 14967038159)) (node (lf 3277079) (lf 909834884787814468) (lf 3277079) (lf 3277079))) (node (node (lf 11879653541) (lf 9371720695450234617886) (lf 11879653541) (lf 11879653541)) (node (lf 14027432139) (lf 1157533965415399438) (lf 14027432139) (lf 14027432139)) (node (lf 136905372803241) (lf 8781397857995132813332) (lf 136905372803241) (lf 136905372803241)) (lf 3260743)))) (node (node (node (node (lf 4765048839) (lf 3375445) (lf 4765048839) (lf 4765048839)) (node (lf 15906218149) (lf 7600896314765679738910) (lf 15906218149) (lf 15906218149)) (node (lf 52232104501263) (lf 747686058761961492) (lf 52232104501263) (lf 52232104501263)) (node (lf 1639378441600868428) (lf 8560235087493820203028) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 6420178585566483398790) (lf 878301993364799516) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 65424633159703) (lf 7600842279266732589100) (lf 65424633159703) (lf 65424633159703)) (node (lf 117112149942421) (lf 945846087204503585) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507057660081) (lf 8560027925209495666714) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12416393367) (lf 9371720687753653223440) (lf 12416393367) (lf 12416393367)) (node (lf 12819325111) (lf 9298276001523035996206) (lf 12819325111) (lf 12819325111)) (node (lf 14832853203) (lf 141301337997394) (lf 14832853203) (lf 14832853203)) (node (lf 17114718431) (lf 945846089620799524) (lf 17114718431) (lf 17114718431))) (node (node (lf 1319057) (lf 7895963154052764991516) (lf 1319057) (lf 1319057)) (node (lf 44535120453701) (lf 9150666037728258162766) (lf 44535120453701) (lf 44535120453701)) (node (lf 1777873) (lf 8560181040999756775438) (lf 1777873) (lf 1777873)) (node (lf 3522847) (lf 8707908146763358076998) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13490266247) (lf 3539297) (lf 13490266247) (lf 13490266247)) (node (lf 131404458745999) (lf 8043744273325080887326) (lf 131404458745999) (lf 131404458745999)) (node (lf 8781650092566125297862) (lf 1157509776696098838) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 69826572574799) (lf 6125057705276382412822) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1450129) (lf 954870335063883822) (lf 1450129) (lf 1450129)) (node (lf 8120639529) (lf 9150503889449974857772) (lf 8120639529) (lf 8120639529)) (node (lf 52232641470487) (lf 1157552658723962918) (lf 52232641470487) (lf 52232641470487)) (node (lf 138555109966004) (lf 8707745992987516633114) (lf 138555109966004) (lf 138555109966004))) (node (node (lf 120409073885339) (lf 9372026932528314974224) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564849) (lf 9150548930943806783542) (lf 1564849) (lf 1564849)) (node (lf 8389369941) (lf 666610818095415310) (lf 8389369941) (lf 8389369941)) (node (lf 3219847) (lf 8707755006783841157158) (lf 3219847) (lf 3219847))) (node (node (lf 10846928735012546469894) (lf 7527109337371195686940) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 14027399365) (lf 9150666044325327929434) (lf 14027399365) (lf 14027399365)) (node (lf 15638241445) (lf 8781713106670514438158) (lf 15638241445) (lf 15638241445)) (node (lf 3195179) (lf 8781695129655400267858) (lf 3195179) (lf 3195179)))) (node (node (node (lf 10537279627) (lf 3441009) (lf 10537279627) (lf 10537279627)) (node (lf 7583703081) (lf 8855220874082240544808) (lf 7583703081) (lf 7583703081)) (node (lf 14027448525) (lf 1157555956185153558) (lf 14027448525) (lf 14027448525)) (node (lf 140203773485263) (lf 747680009434742806) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 116558702772373) (lf 1135039060579942512) (lf 116558702772373) (lf 116558702772373)) (node (lf 1548475) (lf 9150666019036560490540) (lf 1548475) (lf 1548475)) (node (lf 999917878962176150) (lf 1071964474259128388) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 13872528070710259286072) (lf 8781596019677272358938) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 12684861595) (lf 6715398552731947221016) (lf 12684861595) (lf 12684861595)) (node (lf 1663171) (lf 8855355999663247949896) (lf 1663171) (lf 1663171)) (node (lf 6376087631) (lf 7453178238191565750286) (lf 6376087631) (lf 6376087631)) (node (lf 3293455) (lf 1062940779444273190) (lf 3293455) (lf 3293455))) (node (node (lf 57727112241189) (lf 9150566931048665137180) (lf 57727112241189) (lf 57727112241189)) (node (lf 8634058123378647646346) (lf 1157506477624295438) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 66528037642281) (lf 693635714394570772) (lf 66528037642281) (lf 66528037642281)) (lf 3473729))) (node (node (node (lf 25840603766799) (lf 3441021) (lf 25840603766799) (lf 25840603766799)) (node (lf 1482805) (lf 9298077839840896450600) (lf 1482805) (lf 1482805)) (node (lf 117661972979906) (lf 1062938033081122842) (lf 117661972979906) (lf 117661972979906)) (node (lf 62129856946225) (lf 8781559988681230073878) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 118208171548823) (lf 7895909104260166680592) (lf 118208171548823) (lf 118208171548823)) (node (lf 12685107373) (lf 9371846805035894243374) (lf 12685107373) (lf 12685107373)) (node (lf 16711885015) (lf 945866983227408458) (lf 16711885015) (lf 16711885015)) (node (lf 139653681987770) (lf 7453367401470543560740) (lf 139653681987770) (lf 139653681987770))) (node (node (lf 87421577519247) (lf 9372062965723380514840) (lf 87421577519247) (lf 87421577519247)) (node (lf 47834058006599) (lf 9372081006510169096264) (lf 47834058006599) (lf 47834058006599)) (node (lf 14966972575) (lf 7305658328797149446158) (lf 14966972575) (lf 14966972575)) (node (lf 3424537) (lf 945863681806843972) (lf 3424537) (lf 3424537))) (node (node (lf 15637881001) (lf 7895990176750040891422) (lf 15637881001) (lf 15637881001)) (node (lf 14832738507) (lf 1157540562485264398) (lf 14832738507) (lf 14832738507)) (node (lf 9150666052579048063144) (lf 7748515297854340235284) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3424585))))))
set_option maxRecDepth 524288 in
private def p35064 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43a824c1d903be06d46565047803e1cdc39a85fd0bfe0e740ec838503861fe441887b2a0870e741d1837719c940fe1b08ff69feb1cdc39a85e10bc62d1a52ac5e10bc62eca405c86710151f9e39987310fce295437b4a9d802206ba52ac7e70e661cc452a9043207e1be416b8a9d19c6170469385bb0b92348c6558ff503be08543e0c0110e871f040d587430f493f463a787a8953b2a742e081bb1fa20d0c1aa82430e6e0d4468a85bb0b92344c1008ca30cf6077c52f4a9d8b36164c29985bb0b821724356834b06aa088c0dd8343048634a439b8731208e329410a822d154e2a6c550863f153a0f6454f504786a20d540dd82010cf6411c0ef8caca08f1cdc399873114be2a445498a590c8a187454283d914f940fe81f859b0b262954299835f0fce16da822c5c70b6d410e3f3859b0b26295429985c706be40fc2db503d8b5640f2820c35f07f60dea81ec7350e6616842cd903ca07f1f9c39985ab0b36164c52a85330e6a168481ec35706961af435f8c1d0522059425887370e660d541a5805707f618c41118076a07706bc81cd0250f793ff60018ffd035d40de43a876ea06b008c005481b9062206a819c01f038940c61168208a05f077c0d6502d802e08c40e34a558fce1ccc398852b14aa1be2815cd2b082e33f2814c3a30709409e24e86bca04b21d43d050238e6a1ccc25086bca00b0f5457ac0031016298e433874094ab0b5c28781bb0e6e1ccc1aa834b0686090c53185ab14aa342c57a86311a4e4014810cc1d0445406605a802100a6028a802c3610b360d5c1a5900504161f143a5880f07aa0f9c54d8ce304560dec608849f00a6059403b50058b360d5c1a58215195606e40da828d03b2059403b80531822005c115900520073f640e14af59a1616ac39b873307c60f54407874b0f8a082c10786331a4e30747fa4a5594c616ac16b850f0e6e1ccc52a86310c660b5c1a181bb06aa090c80187430f4a1ebc3fa850f07c63f543e2874b101e0f5410785ab0e6a1ccc57a85cf0d7e307413f8c9d203206a257acd11045a16ac0dd87370e6a1cc467485d9003e2bd40e181d90c0e0e741c386d1203f1b64590501d802206aa801c7c11fa929562d58c1d14a92c560298b14983b1cd4399828f0d7d2a9657883d694ab16ac0dd834306aa090c1168c1d1faa1f143a5880f045a0d2c1aa822303760d0c12183d507ae105c54d8cf50b9e329c52a81df1a412a6e39b873320062a92531c2d706c216dc54d85bb14c5406e805836a9fdf1f14578c831101d298e2e081bb06860d54121850f14c617247ea87c50e96203c80c8af10b8e3fba80ccc9d03be3412578c22d06c20f541eb83e715e13fbe64a81df19b529961f383d494c717042e48a5583760d0c1aa82430e6e1ccc39883510696088c100822d1faa297c5318a6514aa1f1431f86190e96341c40783d6962b00b40054af5845a3f7a54dc3610b6e170468582d70a1e349c54d83d507ce171c6714a9b901e1d2c3e285c91fe91f9e39987310c16184c54d86fb1fde166c2c985330a1e06ec1a18355048616d42d885ad0e6e1cd458a8d27045a2bc41eb880710121cec39f87e70f5a2144325827d0532071c0e080010026006c00f81d918b633d42ff84d91a4211fc1cc85e1090a0ecc1b68cdc95e306ec39b873106a20d0c208841d082e302467a802d073634a426c8c5b05620a7c578863f15e9405e20b901587ae404e1c490119fd62022807c3d506de402e4038c3990ea1f9a58acfef0b36164c299850f03760d0c1aa82430b6a16b439a8733162a402c1ea88070e761f9c35e84a1090a127461c8ce3201b003c1b7500b87c60f9c671849d06f52c562cd85930a66143c58a827ca01311ec35e500786e2103a04bc5a50b2600c426c839b021e111404b800a962b08b4802873f10a21eb42da85b10b5a06ec39b873506a20d0c14c81c70382004c00b801f03b217fc1588b1504121f143a5880f07ae104480384d907352c562da85b10e6a1ccc80384d907361044327864b0cf618646928b150d9a2c7a803cffb17ed40163df880904120f54801c7370e66186c30e8b1a9fdf166c2c9853303760d0c1aa82430b5a342c1168c1d9a0e1cdc39a87330b4a166c1aa834b0d7a1afc24e840f051e32741118215153a2a96552861715412a6e0dd834306aa090c309860b0b5a1cd4399834b05ae3fbc60e8d0b1a22341c7ea87bd0e761e8435f827f051e0a4464e82231535400600d829f03893fce014800a983b16b416b87351fde1ccc35f828f052230743a187c11fea3fca7ffc1ad00063ff63d088750e713fee2da8ff980a63fde010800a9feb3f54105821519553fce7ea8d26983b0d2c1aa82230b6a1d0460e8ca7186e00340018013002e302461dc053001530763d285ad0e661cd435f827f0d7a30746568ff3187530763f587a503760d0c1aa82430d5a307454dc215035e2a6c006822d187130762428ca3183a127464a800f15470f9c1b74a9b8e6a1cc45518aa70d9e2a6a7f9c215001a06ba7f8c7350e661afa7f7c5ad0e661cd47f6c2750d7d3fae43b87f29fd31ab463c4fe790ce1f027f2cc851a16146468c4fe3803e3f727f0c4d909052f0630d861d17813f7e7ea8fdd838e3f6e3df8fd990ee1eb27ebc41707113f56116820c9fa7007c0e34fd19a3208b465e4fcf8b4a16847e6c38b0795) (ReplayFast.packedGroup 6 0x1cdc5a4825f0e66182c318863322261854393911f90d61d4c42f868f08ba01b4493511d89e214fc371848d104221a2612c73b0e6e1ccc30586310c66083c8898731167630942508c34a23700443d0836e984b1cc459d873507c61ccc39b8607073a0dc4612911984fe1afa612d1192046309288cc36900221e863f78fd1035d1cee39b87330c1618c41f18633041e444c39888c30e6a0d541a8834b0686076435e86bf0b6e408c242849d04fe06c43d485d10b9e1e8439d8c29183e007c0d49117a0d607123d0d04f19211cee00681a70f421e9c39d874b0f561fb41b78cb12066333a3d4cca519b630d400687a9034d44563d3905d90621fb23d4c7a920ba0dba889c60b0e621cd45a587371692230c39985a50b42176c2ef85dd14de2ccc2e086330c621af4889837107951e163ac8784a2271cd4399835506a216dc35f85d7222306c4100510f9ff6091a33ac3710d7919ce33a85b10ce544362d0835706a2008c093510b85d209f2884cd27045a330a883c5c91839441602c814ea207440468a48198006206442a8744a2031ab469450ff85d2051a87ec5d30735413e39987310dee14bc3e147b58f6a413c1c350fb86aa0d0c019802d048143e61aa8343005e00a412050f789b20e6a87ac05900150506191814103150e6e1ae839aa197164c39890caa1e70d0c2c9818aa1e30b141658278a1df0b3413c50ed80aa01d2875c055029d430e2c690c3091d43a6394853521cf163438c8887106543760cd90dca1cb0d8426e50dd8a9e4372871c19b06020c7c1ac50e1810602044a650dd8ae216a2866c35b08c215c486e90cd0b520f64281837aa1bf198c2db45f18be217cc2db46ab8e6e1aaa86ec5490a960dea86dc95300fe258286cc7db0671435e19090d5864e09f2869c67b0c95433623090cd0b5143461ad8378a17f1c6485f833882c305842d450cf8f2e0b6c3ab87d2a19b0ebc22050cb8882111c308866ea193015403850c78eb220fa862c75310d5430e41a882190fa208241dc75710761632860cf0f09863c7a85fc7d9110f222444350bd87b214ca3bac8770ee942ee28486e68f0f219c3c34c95992a324c1ac50b98b7a0de285bc4f1091d42d62eb85b6a167182c31c50b185ca0aa413e50af8b9206e2143c287037142b63058634a15716e42db50a9860609ac1ac50a78b8a172c2074c2188320e1260fcc1f18420d62852c5750a654236307908ca1470d8424e8480a1430f8c1ea509f85ae4276148827aa1370f8c1e95099851a037284bc3d31fde082a84ac60f0baa16da849c28f04f106160cc832303091d6e3ad887710114246047908fa10e1fd2846c5d30b6d41ee17d907aa117023c844c7af210f219c3ae508584fa09ec195908385860ac225fc29904f912de25f84b70b19420625084808e7f1fcc39f880907a51f3644487cca0eb0d8483a507f8c1e16da83ec2990fcd1c76394871ca0f71cac2a3833902b21f6c43e8790a0f31cbc34690778672218443187dea0eb127c240474782721e243a3880d07ad41ce2e485b6904f222441350718f7a211e43a8846a0df3fbc1ea506da0061efa831d00320b71efc10450498e76211c30f502f852e06e23f3c2d704f91ec63d8877790aa1dda3e1c1bb0e6e1ccc398859b0b260d541a187e70c1e1bdc3e1866d0cde090404c809d086a14cc1b0800a8ff320c43fc4fe995ea0f5a633d06104191d063a080028f871f9c2d585cd0f8631f47f481df18cd3fa63f387c3191a183c39987310dee40bc638852b1fd140f6115820ca05f1f9c3e1860f0e661cc437c85ab205e0b5c37b850f0e6e4124105820f0c66320410a8c67983a319a3e1d05b0fce17342d5902f0c1e1ccc39886f905ae1bdc287859b0b2640f429990631a2234943e19049041a08ac60a903f80a640fa824c7370e621efc3e2873f0e961eb440781c307ae089420886728f874124107820b0f861f143a3874b0f12203c1eb8411083204e460a816700a602d4833c0210141418e3f3860f0e661cc437b859b0b2640f4299905b0b9a16ac81786f905ae143c39b873520c6419c3398225041a1efc39f87ad0fe6071c0e1906d20de178436a8bc6a0df40bc82d87e70c1e1ccc39886f905ae1cdc8338673044a08343df873f0fe61eb40e386d7070d41b636885e3070d41ae81287aaa0d3298c3c35067a07a164c3f385d30b4a1104832c5b31ff1418e39b87331a0a418c105820f0c66348410a8c1d1949418e39b87350e661f143a5880f07aa0f8c3188d2107ce409c66d4a558e6e1cd452a47c78ff608343a7c74f0f8d40f63f3860f0e661cc437b852b207941763a787eea0b71f9c817860f0e661cc437c85d30b9a33cc2d582d70dee143c82d905ca0c31f1482fc0030e931d2c3a4505d841a1efc39f87ad0386077c60e8c98a0b7174c2d587370e661cc4112822b0ce641745fb502f8fce183c39987310df20b5c37b850f0e6e000400b801f20b616ac2e985cd17ee33cc81782250ce64176208843519d20f5c407874b0f8a082c1078c1d0c66326410a8cf4a05f1cd4399820d0f7a1cec3d08c1d0d7e326413f902ea0b7007c3f3860f0e661cc437c82d70dee143c0dd873706aa0d0c336866f082208941208435087633a482cc3d720af3fbc1065055a0220e12829c74f0f6941463da8389209f1d3c3fd504d90ee1d6a825c4d90062)) (q (ReplayFast.packedGroup 6 0xa443d4858710d2440a5c8c05521e52d962dd87ec969304740864ac199ea34542608d2890d31cdc399873110d22b045e447ed8e6a1ccc14886be8e97106c242836d0fda1d2c3d3911903592d1614887a8834f00440d38b43a22a0db259dc5e315252cde67283e71a2129ee2ef8a7a966b1cd439980d701aa1b020bbc7330e62164c1a18357031a294c39a8bcb0e4e16942d083cb180e336c6798c5716fe05dc1d0858d0dc6431441b4b3385220372560c61b15d129be2e486be919b0d441a18291004a008c158827890d31cdc39886170c3a2b8a345d1070d161cc439b8b910e662e5c43486190b0e2b02434c68b220e329c4348731119a1cd439985bb0d7e1af413f8291090a30dc0068a6f03b22aac66e8b25878a0dda555c36f150344540d64a6f8d1621a42dd8a1919861cd439986bf05221af439b85a10b3607a42ff83c50b62413c2584a198e6e1cd42e881f50bfd26ee23d814e92671d643b6486986961a2c1aa9107044621a2493c0250015230e0b48c0690d31a2c3988735172a1ccc5cb873717222b0430c8d210bba177c5b28a81008a1cdc3988b91126611743458733172e2b0430c8bd905f2096c39380b30eca1d4443d870490c317240db485d8b7e1cdc39a85d103da17fa276c4ed0dc5204e1b58801a22a06aa3d4c7350e66170435f468b8e661cdc2e0860b0c6118ee3c8887d0ef918de3aa88608c0f18ec2d686368c0b002c2c381b100c201322c3c35506f30d2c11141e98c0e16ac30241798dc60eac4378863100104f61bc87310e6e2d2439a8b4b02f22ccc2ee84f508b21ccc5a688c30e4e16842cd835706a20d2c0f485bb0d7e161c555825b0c320be4347885d10be1d443a9887b10d61c2c37185470a720b044dd8b4512d6036c0b28127027a40d22c3c1e90b761cd4399873702f21afc303858706aa0d2c1f7c1b104450aee886800a83d30de424287310e6e2d2439a8b4b02f22ccc2ee84f50b0e1ccc5a68d210c32185c5558b3507de01b40378927137607a415f82c1057629bc4b58b25036203643d443ef8e621cdc5a48733169a161c39a8b4b02f22ccc2ee8d210c2e2cd430c8aab06f213d446185a106ae0d44257806d00de01a449389bb03d20b0489b43798e6205e446183ef0b8e0de21f7c73116761a2c2cd85a50b0e1cc43998b4d0e6e2d240bc8b3310262cd420780570e6a2d2c2ee88c31a421864555806d00de249c4dd83ef057e0b04537896b0076002a409c61706ca3372345c5bb08371cd439986bc83d31ccc3988b4d05f6151c39b8b4908ba09840cb873516961c9c1ab81e887df1ccc3988b4d05f6151c39b8b4908ba09840cb873516961c9c1ab84f103d31b8c434886b0ea21d4c3c88767106e055c057858d025205c403d90f3143105e6398873716921cd45a581e90bbe29bc2ed85870e662d34393912b225e011c022896b124e065427c845d02f22cd42a1861701661d943b387690ed61d443a987550eae204c3bf883910ca0fc41f781190b1a1a2c1b1841b166e3f3c5a184c71a5105e6398873716921cd45a581e90bbe29bc0228927008e25ac01f912f22561cc439b8b4908ba1cd45a584f9032a230c05987650ece1da43a887530eaa1e443bf87df107204640bc89bb0d13019c005417981ce1ccc3988b4d0e4e164c1ab83430a8e0bec2c68157067205e40948189143107a62c387310e6a2d2c39b8b490e662d3446185a50b42166c1ab835103d2186430b8aab166a44b48899129081e015c036806f124e26ec0cb82610a8e0bec34487650ea21e440ab8159018a447c27c913792d640d4093512d8e621cd48978b4aa2271cc439a8b4b167613c43998b4d0e4e1b8c43587530ece1cdc5a481e90c2e2cd430c8aab22561a260368927032e444a0f4c5870e621cd45a5873716921c9c69083bb22561a2442f875310d644bc0f48b3b09e21b8a0f4c7310e6a2d2c2c3912f1a420eec1e28737169244ac344885f0ea61ee466e8cf5073a121489684ed09f225ac0238a6f03ce07a400f8011226b0e1c899c36d226330e43f8512f857e0b04537804712d544b62c38d2107761cc439b8b4922561a2442f875310d61cd45a587270dc51a26398873716921c9c2d285930d1e1a24227845d0c7a2cdc49380b5088d44ae12f826114de011449351298b0e1cc439b8b490e662d341b88b350c2e0f14690511f82521cc439a8b4b0e6e2d243998b4d0e4e166c1ab834b018a05944dd86e3223e21ac30c86170ea62aac59a876700da249c893c2612227117405945878b82182c398873516961cdc39985a10b3618c42c3911309e213d427c8b3b166625ac1b884b101b21afa892c1930a8e0bec891c70b11061d5c3cb8158a243098422e868ea2271cdc399860b0c6218cc398911300de26ea889d1130c2a1cc439a8b4b0e6e2d243998b4d0e4e151c17d870b223e21ec19a82bf05821d44537896b10ba1a3c02384591665447e17d85470dc61c2c88ec8690e7721f443d45878e6e1ccc30586310c66444c30a87310e6a2d2c5a487270e7629bc15f825f0b0e447c37145878b0e031439b87330c1618c431987310e6a2d2c46184f912d64434612c0690015161e398873516961cec53782bf22261c9c89086e30e4e1ccc3988b4d0e6a2d2c889846f0e7629bc15f911d184a1cdc5a4825f0c2a161c347885f0ea61ee40f451218e62) (ReplayFast.packedGroup 6 0x941e58201153229ec4be48cd8b9216ec10785c10b8e16942cd8909081e015c03887330e6227a43db86bb165a1d4c39a8bcb006a27345bf85dd194a30d40d180c9153201044c047b78e661cc45d888cd0f6d27362e485bb0e661cc439a8bcb006a00e402287b715321aec2ef8b2d12fb068c6524909841e1ccc3988735179600d45cb80790c3634842ee85df16fe011454c48cd804e1ccc398873517961d4c8868981058206542dd85c7006a16942d083cb16fe11642ee8023004230d466d848b02ed1ede2e487330e6a16ec2e085c70e622f2c47180350b4a16842c3800b15d21edc1e58b7f0bba21ee65282151a411ede43d87330e62238c3a983510e6a1b0423f85c10b8e16b41ab85a109b2015c3b281270f6e294c4c080eb0df209d45a6487b8b76171c3a987330e621cd45e580350b42166c2588bb10f5217742ef8b7f1532011c0228981128200fc130803508ba1ccc398873517960b04278875311c60d5c2cd834b0e16032c4f48a9302c91ea661a8cdb0912344a3a9c7330e62238c2d2859b0f5223343f685c70b82103c3a8c057001518ee6798d1318ae130c5de40678f521ccc39889cd00ae019c031863b15d22d943c987530ea2085465247938b9240ba3a9c751168a34823a8c7330e621cd45e580350bbe177454c8b7f008e2cca31dc0350e621d4c4d3890904b60be430c819708ba18ec43d875122791d4e3d480c5006a1cd439887270b4a166c0c9854705f605644be87930c2a18643a9840f15ce208c1b184af216e2b3a4e6c35d001525f62a39122927f136408448e186ba0ecc1bb47dd8b8e2c723cbc4850d791e4641e87968eff0ecc027425784ae278c4e681311339095e12b8a2d025a2d62382c35d1fc118ee399873113d21c9c3824607a0ee1a3a150c3b30099095e097812b1495036e17d85470e0e447436f406584ea1b0201ac7330e621cdc5e48735178e00d44be819509f20b040328b2b01b618ec2cd83570696095c303816484af1cc439b82a111c2095a303c7310e6e0a844708a9284af002c03387a881b71cdc398803512fa1f7452780ed176e039c0328b2b054223842d0859b0b260d5c1a584df0016014c02a805701b6279412b816481b7054406480dd183605a45ef40658e621cdc3ee8a4f05421cd45e3803512fa0b0427c8733179223842d0859b0b260d5c1a58065001601540b289e50a8e0bec59a80cb175e036c07380ed01d62edc09e84df01f711ec13a86fa81b71cc439b834b00ca166c1ab82a111c2181c005805502ca27943ee8a4f01f604f41568275187e04ac5ad406585421cc439a8737178e00d44be82c109f206543998bc911c2031406d800b02361df43bf87510ea61e443b3912913ca019402f806715c624fc345825908ae02ca5bcc5bb14312cd60ca8b9481b71ccc39887371792151c29f89e501b62eba58ec7350e66409a549c05500152096436877e8fbb0a8439b873111c21d94005463b93ca151c06491290c76045a3edc7dd06711d961ab80531721181e15087370e62238400587370e661cc41ab83550686014c02a87db048243cc58e8a4f00fe24fc03180610d16181c434876519851f6e02980550f862fba3e5c5bd0bf91ede6268c5b0b4a166c622840f07ce1a2a3b2c7370e620d541a1807b0456090458e42a18e621cdc3b2803512fa1cc439a8737178e008c0138025007200dc53d81e90542315a3b2c7310e6e24fc2c9802106860d5c011818d149e0094013803512fa0d541208b1d00fe0a845f147578e6e1cc42d290cb0ce51c2e0ca811b01660ad63bf886d0ecd0a8639b87310b42164c1a8834309c60ac45db80ef0279095e2d2859b0f52408c2e081758b8e103a01dc757104900d601a8023006a039c39b873111c21cd4399835706aa0d0c005805300aa00ec87989e5149e03ec09e8175025a04ac5e18b5b04ea1f0c37a82ad0d7e09045f785ab163a19bc0f2c22f198d05d639987310e6e2f2417d854703261c9c0ab87970eae220c38340fb862a1cc439a8737178e0ad43998bc905f6151c39387c30e0e0a8443c803d91121f2a01dc59b06ae0d2c02a80670f52059201ac7370e621ccc5e488e10e6a2f1c2d0835706a2049c06281e5001600ec01e80fb006a008454981e914f6293c49f82bf17ae315c603825d02ea05a483d8c7d02b627920f2c35706a2168409380c50e621cdc2c9834300a6063452781e5166a27920f2c19100a61ccc398873717921cd45e3872706aa0d0c2a382fb22521e443a887b70fb61c2c571876515260afc12b833906320c541888b1d027a2d6c12081bb04ea07940d18b2a8ecb1cc439b804700822de449f8259227d1c2e39987310e6e2f242a3819122521e5c3ab88830f221d443b282fb00a61c9c1aa834b06860184034893f0d16115c059825304ba2c74549824103d6088c30a870aa27f116c0c9913d8eca02ca89dc83d0f0544e61d18ce50982335a89bccb5045a33e2895c05b225544be39b87310baa08f4337512d99e6341420b8d22a25700ac005512985f6056259dc5fd007e17fa53dc7370e6229ec2ee8b3a94f71cdc3988a7b16f1447e2e08632a22b16343bf886d106d1d563aa876881f7164c1ab834301f600840c647598eb220ba42dc85b0f3322243cc511386b6170c1bd47a98f521ccc39a82910d812e5608d863b02b11ea6250868b220e))) (q (q (ReplayFast.packedGroup 6 0x16c42d587370e6a1ccc39887c30df21bdc16b850f14a60f5c40788310f8a082c106820f045e18cc69380610c3234ac02086c71745294e20e8419198e175c67c493980a624e24c0cd110d5a1f746804939927226044f4c3cd00a627962d2859310d2111249cc0531271273601a86c715bd26ee43b827d0f5a0a640e349399272260602b8bfa92fb0e8c1b5493980a624e24a0c1eb036924e62d585b10e6e1ccc49c8633079a21a46088c0900aa1f0c5f785d10bae301c5fb867b082e2b0c10a910717d524e62d885ab0e6e1ccc1aa834b00d218c481049238cf6105c5cf4909a0de082a471c6450c8600d2466c8c31226021c49148c38102020c50041458b621ccc39886f9028a1bda435cb8b1712186455d47658d161cdc3998b810c7e2adc30c8b8280c31d9439b8733161628d45d0807f1272018c0308b810c3a2b0a434c5b10b4a164c3ff85d30881217e57c8b6b0c822d9a402c169002a1d76047800314c61d723ffc7370e620d541a186730cda175412047cb8326032c15e811a8d6b1ad42db47b78c960f4c57888568f5315cc392479f8af2136a3c1caf3203e2c4a3c0cfdb040d1db609180e28ed70aac13e8323020d1da6233854b0b511a36397868c8eb3008c087470985f61c223a9c5bd16491b7608082c7096d1a3e2e183768c7717d42fb804c87e30d9422983f08c0b00a404f458782f6146c3ac879e8a8b000c834813289db0d8484044b78a02049a245cd23045a32fa22cc7b503890d5e39b87350b9e0ec43e543358b9a17fa15dc3fb02f3015c039417789f2117413081970bba02cc1d5876d0fca2012057c865008f20f43b540418e661cc439a8bcb006a1c9c3a981770bb601048868981032a0b0427c86e310d621b43b382bb006f1cdc39a8039006e07a2021c26108ba02ba020c1770082161c50c85db0e661cc439a8bcb11c600d43938355068605e44c08043008e250454c819704c2117415f80b30ed6002c41e80530f76219412081e70d1a08b4591417982ee176c39987310e6a2f2c01a8727032a0b0427c86e310d621b43b381790577449c4a041798e661cc439a8bcb09f20b040ca81770bb61c9c3718871107a1e0c08c80e700820eec1ab85a10b260d0c05a818d14a603b430240418b0e05dc50c85db0ea61ccc3988735179600d439b87270b4a164c1aa834316fe07a42fe845909ea173c2e680411302012c16080b50dc6111c124886b174e2c8c436864304aa217c34640418e661cc447180350b4a164c1aa83430576010402b876500a6250421f824114a62e9c591807f0c8630420bbc17706961d4c2cd8357066a059402a87330e62238c005417786961d4c2cd8357066a059402a85870e661cc439a8bcb006a1c9c2c98343221a26040ca82c1004e008c010818d14a612dc5bf84590bba05e461a8c5706c603b40758ff102ee15145de8b4d09162ec413a89ba896f008c01387330e621cd45e580350b4a16842c983cb007e1f7454c84dd0bbe18ea19ac7330e621cd45e58753066a44344c082c1000a27a401a872706ae164c1a18027004600840c68a53096e2dfc2ee8179186a315c6038363019603b40b4854517622ef463e847b029112de2d285a1096e0f2a19ac3350e621ccc4f481930e6a2f2c471803506a20d0c27682c109f21a3c2ee85df16fe2a64022894104c2117405987630ed2222443187c90f020464073800b0eca294c07680eb177a2d347e782b103922e9c0dd8b2301020c6432182328d1f1ccc3988735179613b427c82c113d2064c47187270dc621c441e87830232002c39987310eca01540298a53118631f2302c4e3177913b619a87330e6227a40c987530e6a2f2c01a872706ae16942d083511302049c30283cb0086011c4a08a9904c211742ef82bf016615143b584d9107a2ef443884ec8c0b0d5c1a887530b421cc43998981024e0cd43db8b2d13d2161c39a8bcb11c600d439385a50b362dfc22c85dd09ea30d466d800f0d7a121436e8a9904be0afc371886b10da217c34786150c0a21a45cb840f0edf015c81a46dd986a1cc4399898111c60104005894100aa31f402b876500a603446828a53180e1dbc096808110ea201c1eb45458e661cc42d0859b09621ea45d843358e621ccc4f481930e6a2f2c01a872706c615145bf84590bba13d40bc83ab066a0afc16087ff1532260443680410ece02cc4a045458e621ccc25b89e8898f1cd43998674896f1ccc3988735179612dc15f82c11532011c4c044b787661f743a987330e621cd45e580350e4e16842c986dd130213e425b85df153201144a0826108ba242436f84db177a131c5cb83711762032c61988cd1851131e0c9854501661db43b487e510c620fc3c0858d098e0462484c03508ba09840c98908896f1ccc398873517961b744c084f907661f740c98753006a1c9c2d08593186a344c37180cb10d621c45d8886d107a0dc441b8783172e046422a854501ce12dc26e8bbc8dbb0ecc3ee81930e661cc439a8bcb006a1c9c021804712822a64130845d0bbe344c67988cd0dba2426435886d0ece02ca466c7330e6216842c984c109b62ef20bcc4590bba13d40bc47b78b0e1cd439991188b0f1ccc39885c90b821edc2c38ae88f6f1cc439987b70d762cb42e485bb0b8e1d4c39a8bcb11c60d5c2d285a10b360d541a8834b119a059402a800b004e) (ReplayFast.packedGroup 6 0x1d363eb874c8f1b1f5c3c6477b8fae1dea3b9c7d70ee51e2e418878a8ef320c43bc477190621dc240bc863102d20564318814905321b4414482390da208a3e7c87d0f9d20ae444882a8f1321543c4483f90ce212241cc877108520de43a88408b1b20fc2c6483590721632419c8370b191f8641a858c8fbf20cc2c643398fc20ce239cc7df0671000e39c80028e9b1d34001473d8e7a000a60dc737028a1cc43364beb86b630ea0bdc19102f502c60cb80b082fb06440be47a98e621ea25efc735217512de0ce84b68d1f0d6c3474043832e010a5ebc72f22412f2e01890f68eaf05143ab4141833205025e4c35b217105960cd816486ef0d6c1bb43dd86be0f720c6c199031906260cc81888d531cdc35446a78e6e1a9a352c7370d491a8e39b86a286eb0d6c1ba437b86b60dea23fc36108fd11f61b0847c87330d741cc439586ba0e521cbc35d072d12061b0848089070d8424143db86be0f6a1f0c35f07c1049e0ce812687bf0d7c1ef47258e621c92373c7350dcd061e0cc8186831706640c5475386b61d4a36ec19d0db92d260118b488f7321b43dc47e38e021bf23ecc3390b1a431c3f147cd86720b6c3e687d8978f1f6419c4bc386721f943f14bbb82fe02824f4c05313d12c960bf9104889300040d5444380b22c92125c4490b22110a122c245067e092a5dbc48516812ec60b489fc8f9322243e44baf9fd61e8a5d3c7330e621bda22cc01f08b12e9668884c11a012d160178b449723006480a4b8ba0220f5a3a2c74500052e260ef81a896ff171c1e54b69a2660e125adc5af20692d06008836c967f0714596c29904f12aae0a285b69543008c5494a698e661cc45344a8587460da252ec5bb0b6d1d863eb87608ebf20c43af49e580222aaa434c6bb04f11ffe26483888f5b297453d4391a20e08020e7c1b10d7d05161c881450b661eb40e7800a8f5b05142d98a8b0ffd0e4654283910f5a16c43ff85cf209e32fa3ffcb2d15421ffc0f287ad0b621ccc3988a610df21bdc82782d70a1e416465c47ff954201ec59688688723176c1aa8343154201ec12081450b6616c44f287ff03ca0e442ec49e5954201ec59689e4967b33e433d8cf494eb1cdc53a8b3d0bc6177c5b34b3d8e6e1cd45cf85e116d1297652e8a54965b1eb42d88b138e661cc429586f695fb00441b74a5d8db2299a52dc7370e6a297458685df16150e4652d839100151eb63d681450b662a2e013800a8f5b1eb4542c1450b66249a53bca8b1a55296e39a8a5a94eb1cdc39a8a7494d314c437b4a6197162dfc67c47ad8b621ccc39887ad19962cbc37c4a5b965a2bf453085dd14b51eb62d0859309b62a8403d83550686090453481e50f060a645428a8b14ee40b43d688770f7e40f416b8b1296571cdc3998b17961618645874b138b621ccc39886f8950b1cd43988b170d8e2c4a0f2c22b03c929a65428a6894ef32d42608cbc94ab1cd452a8a7694d316842c984db06a20d0c158827d16b616ac16b8c1d06aa0d0c550807b04821e0c2d887ff082221a42e685ab0e6e1cd4399835104022cac3198b8915522cf45a08b3f14d218642ef8d2097132a845c48b9100322e5e1c48b959fd61efa5c8c22b1922330c10a820a965716c42d587370e660d541a58b2b04452e2e20e842119d12e2665a829f18912a360a7810300152a2e67c84c11a31295639a8a8b14aa2a325bfc4191a1529de5458b710bbe29da5bec3e719b52dce1c4864b10a61fd25a8c9db02562d4242fc7370e62217a5b7cb4d0fe9214e433885296d73f643f44b598c2e1a2a596c7370e6a2cb23a4c0030e921eca58ec01f16392d3643388530c9d2c8e69584c918bd2a5e54b8b5919f92a5e5a68a96956f2e945868641173d2a8655085d10baa175c5918ab696cb1cd43988035177617745b94b5b969a2d6667884c518912d3626084c918a52a2e39b8a8a968b0ab40874b339a0a44b482c4ab78e6216c439986f70b4a164c60a8c071822111c5fb8ab717f614ac3568bfe956f1cc42d887330df20b5c39b8735082e2adc604867b006a1b1c5cf4b31898600745354aa195421cc42d887330df22fbc597c2e90f852b3e39b87350e662b3a54bcd1f0986318a545ca8b14aa2dba53dc7350e6200d453d8a970bc22df257ec5df0bc22bf2596cb1914be178c57d4b2b880218c2591c02b16452bbe00e84c914d512fe25f81c6950f12cc5354a6d8e6a1ccc8044a6b87121fce00187f310ee1cf2533c7370e6a299c7fa8b2f0bbe2cc2533c7370e6a29ac53685dd14cd2a160a285b3206929d65428a870bba29d254bc7350e6229ec54b47838e6a1cc43c18b2b0d9e1b345774b2b8e621cd43c1813d0da22c5a592c02902fe02a2591c1450b66002a428c87710a12c7682881c6951b17745464af9890640d42714af39a3e2ba63ee8ce495c71cdc39a87330c3a186c567cbc51522178c5bb4ab78b6216ac39b87330c6218cc1f1820f212d2a860a285b31fed2a7e693841719e92a662d985ab06ed298e883822293d302d403a414580ae051249ccd19101f1ab46954145828a1f0c39885b10e661be416b8355127201ec1a189e9048e203c39b873513ca342c65c822f0ba2175c1068d0519d21efc00c842110ee2c2c58687f30bba0e12529caa10c7e2a7a4f4c93900f6015c434480f80aa0d5449c807b06860f34434824713d2)) (q (ReplayFast.packedGroup 6 0x5142d285930d8e488c6888cfd074633941ad85b72086183c1f18d2b087e40ac3db8225045e406460a4fed9fda1bea911c5dd006a1b1c688835d028a17742db80350d8e488c1ce841b0c1e488420883d710221d3c3998731244a1bec16b820b042a441c656522586ba05142d285a10b36164c222802d073211ec26f88770a65488e8eb8d28a443051490fc027072d48660a29219156d2a5639987311529415e82b83d2a43b077c0e1521b855a041a54ac6f70df2143c16b90588bc30e7439a8733159e17842ee8a94a43348041cb521788161a3a409c011102547e62088b1ca3af1cc4399860b0dee1be48eb859b0b264834305836123f148561b091f6a4270a64908c27f04f1483e37c86f7241b0ba4299520b8c1216da8a2d14507a52e965d28ce8a413348c1d18cf8a40f051439b873106aa0d0c1218241086a19b2902c169011d1e863d0836aa407051439b8731085e19b2900c355068600b40198248a32f077c8cb51ff8462005c0e151fd804e0e6252dc41d14b547ee30591f6a3f305148fbc5c10b6d47d67f3880b041a238c1eb47c18f82082a8f9c35d00aa2a2a8f8c73b0fc12c865eb80af815e010a552caa50f892ade59087370e6a1cc455b51ef96421cd42d28593088a47a45864b1b8c7e2c6a8f6c145239a1cdc39a835506a208048f5c3bb0bf92fde20e841717ed47a6117822d17dd479e5ca8208a3cb00ac5f54aa78e6e1cc455351e383d62bea8f0c60b187d2c8647187370e6a1cc458c863f1641477e3059072a3bb341467483a319a5476e16b86f8a3b3143c37b4aa79592294c5534ac991c61cdc3988ac30c822b2257fc60d00ae10041ee4afb804a074a42fc7370e62217c4718afb0c7e2bfa8ebc5c106be183455545c58b8a16da8eac60d07b9474e16486e6a3a3016c00551cf84d21a9a8e6c03303ad472e1228247006609940ea432d865a062a5f9cbf117e616a28e4c52f0901471e3f98384a38b0e743004fdf84f609e416b82991fbd470e20b83d2a38345dc3fa51bf882e29aa8dec57d087d315662b8c5506b146ee38391b98e7643628c7c85310163f9c20e822f231e08228dbc3e706de46d61ea84850a1e12028aac5bf03f60eec8c881b5072e09b48aa51b3851a09ea401c48508fd1f4e16d851b10061f4a8d8c5cd0b6d0da62ee8368a35f14bc24151ad851e09ea8d5c361152546a61b090f4a34f1d143c48134a34b0c0c131835898f3174c1cb4c7598f231d41ac51a38d721bf28d0d0610411467e1f188e0a33b136c084519b800630e455151998a0e049a0f6c5d103d921d600c8874a32f006c0e25149898a45220f6c1ed03a546561079080a1b7003c86d900c85270a4c43051938dde1b128c8c5bf03f60eec3005145a28a20428c7c3d30c36192a8c6c5ab072d462e3a78858a313173c1cb5187878a2f228c1c4d917960e642309182a30b089410651838732120c1dc9166a3031d048ae880b183945fe240847f099e459a8bec429228145ee37e86f906561ea28b9d17300e521d620c8874a2f31e948bbcfe7041521d643a8384a2eb08940e344b9a06a391a1d0c3a109724462850c50f214145ce1848222a2e304c404743b5876a0ee48b384830902135424c85a88b0f158c2c3516f8b7a0ec41bb516da1b60dba24dc49b090130761ce8c1ca2d7143c8b4c4b30905459e28f85250b5137b60068deca2cb171c1bb51639e5e08ac6c85161893a11fa8afc0b700e1457686d836aa2b71fe41c4515982be051a8abc2e90299455623186a6a2a7183c61f51518cf6179a8a7c5d1046e45360f881d282c305240cd8160a2971d7c3e25149853e006c07c501ba0360f4a8a3c29f0036071a8a2c74f0411450e1d990d0a2830eb41cb513f845e082289ec417070544ce01680311a8544a620881670151449e28783d6a2473f6c10451218456005c0e3511d9fba082288cc01f070d205e40b8834a21b40e410450f7842a407a879c35b0b7a16da874c11d009d438680583d2a1b730e400150cb8a1e0f52863c22b0411404e00c841920260f4a85dc17f0c0942e616f827a85c30b841738358a16f143407150a98e9e420616b820aa0f71cec383507786520632834c01d070d411e13f86c2a08b0a44444502f898213147214c1d983a0e5a806c3e709124032813c1d90355408625984110735407e3a080031fce409480ac20b035e215616b88549feb08f40e94ccb83ae075411281d919953f86112820899971d0c1044cbd855a09f263ec2ad2215318e1048c5383b208940e94c4980aa0d6c0054c3f86b6411261ac60f06ba174c8394c33823a037a614c35d1525307620883d291130ba413d487d8032106439f838690ef01647f9487587a621b61ce83e306ed219e39e8feb070d210e00c8842829b01540ad814c90930d7442448638766009c025485584fe09ea424c0311525210e20c8388908318dc41a409786c2025a2c3c1910b0d20f618990e881b71cac06d47ff803a1ffa418d0e121b520b60a290468f9713cc3e543f18a7a0fc2384c72b0e111f9616590a88dc71cb437146e18e5a1b820abc19302ad05660c981588e331ca438c471b8e521c6a38bc7290e2d02b60cb80ac8dbf1cb436f40b3832e02ca08dc1950235045e0ca81168233065408c47078e561c1a381c72b0e051f563f287d4900720f441647d7907a200a3cec83d0f39) (q (ReplayFast.packedGroup 6 0x17246898223194619ec10a89cc94d316b45344a73a3ae21e48814a6da04a2a72533c75f011d296602b83de93a3452c047492f8b92088a463c05707f60f7243ec22300e121e62d68b128e2f16941aa8343048e164c22287170fdb08bc595471787c61a1e117914483cb16942cd91d7081e0f8c608914503ca1a1c69185bd14311a1e2d2859b23ae103c2c984450d0e171c0d34687a442106e1b8837308351a1620c8019072741541e941a7834e0e4c3ee8a588727475c0d382a10bb61cd439985a50b4233741e5839320461af461b8485001e0db43f78fd1220e1cd439986bf04fe408c8eb81450b420d4465381ad03b2077c661802503aa013c156812687271cd439985a10b361af43f684b0834f0a842ed91d70e6e1ccc2d285a10b36069c1c987dd081e0f2c342861b0c3a2dda342c7370e662d7c30c8b628727069c10a9107195a1ab465141a7834e0a842ed81450b4a16842c9839307960d6c3ee85b70c1e10fc49c867b006a159c10487bf107221442f290d30d8e40aa2b3d1d7028a0d541a582251592088c8f1901923d10e4e1c9873505421ccc35f8a6714da33f21c9c2a10e6a1ccc35f8a6714da069c39b85a50b26159c34283930c7a105c21f8b6687271cdc46381450b6e0e4c5af837707ce183c671468585421cd439986bf14ce475c1aa834b0cf6177c3428ab307de29e2342ca6d0e6a1ccc35f91d706aa0d2c30b8393155a0fbc5394393a3ae05142d2859b081e0d6c1c985b68acf1cdc39a873316ea2ac45bd86850cf61a1c30b8b6100de01b44e8892f0a8e0bec38388791102221c3aa87170162159c43e4a6da3ae1cdc39a87330b4a16842cd85930da61b1c5b88b7516f6136c30b87dd081e2d82533d1d70e620d541a58a7b07de2ad20d3c2a10bb6475c39b87350e6616942d083550696341c68886ad1a021f7488386bf0d7a334c1e58223193a09fc2428215034e2abc465c5df15610e4630e820885432b142d283910b26051446583610b6e183c21f82a114ce12cc24186f50a5e09f43e18a6d19f2331c1568b2294db0e741aa8343156e090c0e48a7b14da29d2562c5a50722164c0a288cb06c216dc307843f05420d541a18b651a15299e1c885a50b26051446583610b6e183c21f82a10bb61cdc39a85a1158a2ecc5cf84e32056299c67c920915e5299e39a8737006a0d541a18ab714ce090a562c5a50722164c0a288cb06c216dc307843f05420e748eb87350b420d541a18b3d07462bcc5ce84e3158a2d968878ab6958b1ccc39a8ba323ae349c671861906ee40d40348ac495e7298420b8c1119c6248e0108bea91970e44150839d23ae1cdc39a87330b4a16842c984db15ca183c21f892317662ee45b28b9d0c7e349c68586171195248e2d28593087e248c5d24ae58e661cc42cd8593241d29b6369902a9197164c1c885a109b60a848eb81450e6e1cd42d2859b14da103c4658b8d170a16dc89c860f167929b62c983910b42136c150839d028a1cdc39a85a506b616dc307843f12462d945ce8bb30c7e24e2491d1d71582248c6788a5f8d5a33f2491c7370e6a248c49c46dd80660e621c8ca55072224e436e839105420e740a287370e6a16942d085930cf6486401a8445005a0e645368a5f09be347c533c2ad0daa2d1a52fc39d05421b741c88a5f0b4a164c90c8445005a29b40a283990cf61ab439b87350b42166c2c984df18fa14cc5338c8c94db19ec39b873506aa0d0c1218b19045a475c39b873506aa0d2c88382231922085456f4a678a322efa52fc3911a021ab46884a55828a0d7483f43918722344423786dd06ba0a841ce91d7028a1cdc39a85a50b362bcc52f87dd07ce29b4207868b171a16dc32083938c1e34aa1c8c6dd0542475c39b87350e6616942cd835506960e4488387dd044632742078215157e2b7c30b8ae487231b741ce8a5f24420e4c013839d028a1b7452f85db07320e440eb80fb8e6a1ccc39886bd01f61afa1c8c35506a20e421c9c14506a20d0c53d86d50da6299c52a839309b2074c1584ae383ca3042536c7370e6a1ccc58f8b190c2e186491084112289297e0a2835d0e6a1ccc398822521f60e641cb85b70822183c52f820d05ae402437d4a5f8f7e1f144288af107a60f9c86987dd19c51b761ae814506aa0d0c36e85b70c1e443a52cd1d722051b7636e8033073a05141cc81d70e6a1ccc39885a10b260ab426f8a6d1fd91b7615091d719861f0c1ae835506861b741218d2723de01647fb46dd828a1cdc398860f20f619b2150d10705410e96363871885430e941ce8145243e177436e85db06aa0d4410085e30e6e0d2c8eb822314b20e941ce85a50b36164c1a1907b088a090c0168a5f22122b8c53e840f016a0a8283dc1450e6e1cc41aa83430876183c120866ea08741ec3f046dd8dba0e741d28033028a0e5c39b87310b4a164c821804b016a111486fc60f0cdd410e36e839d074a0d740198145072e16942c9804b012a437c22246dd873a0e941ae8033028a0e5c36e91cd0016410c2db46dd873a0e94019814507321cd439986dd0d7d410e2d285930cc6026422246dd8dba1cd439980d90d790e9639992230a1e1cc42ee80350dee16d430786c70b4a164c21f85dd006a488c2b084f50e6e1ccc3938bdb1a2233f4695902b074a410c5d083e30a721edc41d831b111a1c62911c5dd006a) (ReplayFast.packedGroup 6 0x12f21bcc35523ae0de225ec35503c21cdc2d28593068627a422282470eca238c58143eb8b4a07842cd91d70b8e103c1f3868b0b9219ec31f8ca50022438455143a98e6a1ccc5c98619157d02568eb85a50b260e8c67a922113d21112032c4bd00ca025412f867b0d760f9c2dd85c719b5025612f85e30082019425e867b07d6178439a8733012a0afc5c18b9307162e1c36685bb1a490afe0f091d70b4a166c1b9840e812b178c020825f00ca19041f585e103c21cd439985a50b260afc5d18b1f088a480404a804c857f178c0f091d70e6616942cd82bf02ea2d8a15fc25f097a019433d85e30cfa17841be84f507521f5c43885c703c2475c39985a50b36103c53f82bf0dc501962d281e10e661cdc2f183eb17421cd45e28041097a475c2cd85c70b76103c5c78b370d9a2ed40328fcf07ce2b3c66d45e38d7616940f0859b23ae171c20783eb097a097c2f186190c2e1a2c30ec6412289178e2dd87310e6616b437b850f006a1aec2d281e10b36475c2e3840f07d612f42e487370e6a0d541a585e30c3a2cdc363822315bd178e01a87370e6a2e3453e83d1100e30e43638d2519ca32b42f184f08d770784688806584be12f40f085bb1a0a19ec01a85ad0e6e1cd439987310dee1be435686d50da61b1c6808b4700ca2eca1f5c5c704be07848eb87370e6616942cd840f07d61a2c35d863f171d0fae2d2859b04be0fac20e85e1097a16bc2d0859307ce2c545f946bb84be12f42d281e10b36475c207880f006a172439b8735171a1aec3638cac8d7716940f0859b23ae103c39b83550696088c10a8abc89e300441b543eda18a20ca1f5c25f11c610442f084bd0b9207840a287370e662f5464e879d008229ec31f856b24022a441cb839d0766334c39b87330b4a07842cd91d7081e2e3c1f583ed00221cd45e282bf09e2121435d836d16521fac0d1883f0c4113c639987350e6e2f140208727175a13c441d88710d8e1b7a3cec5c7097a097c0f091d70b4a166c207879d101f18fc5ac479d806a07842d2859b23ae103c25e87370e6a203c30e879d1719203e2e491d706aa0d2c11180350e6e1cd456f879d83c21c763638d108bc312f42e491d703c2097c2d687370e661cc42d285a106aa0d2c11186f70df2143c16b871d11c61e7410a82070f8a2bc42f0841707aa0f9c2e38cce8f3b327420b8c988e3b17241a5835523ae088c0f085a50b2610fc25e825f0e6e1ccc2cd871d158e2e8433d861b1706103c2de887a8e3b17241a5835523ae088c0f085a50b2610fc25e825f0b361c7430e8765081e0dcc2de8a7510f51c7639887330b5a1be416b86f70a1e17241a5835523ae088c0f085a50b2610fc25e825f0e6e166c5648ac30cf6185c3b2840f0b7a2cca2f0c5c70b760f2c89691dd0cf62aba25ed1d703c2097c2d68d07097a2a7c54a91d7028a08941179109181200ac0e9406588f6019225ed1d71a5212f48eb81e11a0e16b40a287330e621ab468a904f0dee1be4661850f05ae00cc0e9839b044a104482c44bda3ae34a42d681450e6a1ccc39886f70df21ab468a847b209e1b0466182750066075222bc05502b601da12fd1d71a4e078468587370e6a1ccc2d2859b06aa0d2c2e385c919c6103c1f3868b1a561b1c5c98b8d0c32088c55f41e183c2475c1aa834b125d08161f1807883c317842d682052406078440742058bc2297c0f088790b5a051439b873114f217848eb9101040a085412f85c91959097e35685e0840b21e40f089390b26168443c85ad09b6089453b85e123ae051439b87310cda10d420882051582130426184bd096a305400c82090f7e1f143de904d0f16211c046808f0e3a00d4311845704bd1c7643c91d715821784398861708ba097c34583d908ee2b7212fcbdb03c216b439987310e4e0c7438e888d0f3a20ec0bd85470a72476c09b42058e6216b40a287370cda104421a920703c21ccc56882050c2e2ae41ec86f6840b1cd4569873115ae1cdc568822523ae2f646048d2900321b3c1c48aa90fea07248438fe714ae02340478205057e177c12f845d063a0bc483c4a7783c221e42d681450e6e1cc45568a77152e19ba53bc7330b42164c26d8a7715a92a5e3998aad0bc221e42d685a10b26481c26d8ad5152e11cc1568869159921ee8eb887a955b16bc2d681450e6e1cc4556866f240e015c4934aad83c2475c69382150b9232aa53cc66f1271232e6948215195917860f088790b5a051439b87311a32480c336866f19e2104421a822517fe00644658a7923ae0d541a5820f044608242df81b30f7e344c2f08feb070929e646588790b5a078468c920319e2475c68a87330b4a168453c85db0b8e17241e58cd719460e8c10a8ab2919721e42d681e11a32480c67891d71a2a1cd42d285a106aa0d2c53c85db0b8e172411183cb19ae328c55683a3042a185c4658812955b33c48eb8d150e6e16942d08a790bb6171c2e483cb19ae328c1d18215155d29ee02087370e662c6c5874a798b76344a539c15b01c929a641f8622939b00d430b804083c307842d68ba683c329a42878a7310f216b439987310df20b5c8eb87370e661c9c1aa834b139a1ab46468bdb0b8e16ec2e48ce51a4a088c656867b042a00d4570820b0f8a1ef43c59025027204dc80e831d0ada0bec0f081e3217d27368eb87370e6a0d541a58d1f0b76))))) (q (q (q (ReplayFast.packedGroup 6 0x33cc208835506a20d2c1a183eb07a620247f582ad03c90fae8eb8d21006e02541f38beb19b50de602281a706f232fc1f586bb0be61b321c7cd2323ae34841aa8343180e091c117838e8d9b475c02281a71a42025439b85a50b42166c20783cb19b60f9c345914517022d741128641241240643ab45f38d760fac8eb8045034e348401b80950e6e1ccc1aa834b0be6088c5638ac30c2e45141128ac917d61d5c69146bb808a069c67980950e6e1cc489684190ce608f460345f3806e05141aa834323c62fac2b382468bc708948a243eb808a069c883887a86f302545bc910703c3475c66180450e6e051439a85fd073a17fc0ec8c91042a0f141bc8cb0839f08540d5403f89920a7c22c4037804e009401b820f002601140a287370e6a069c01f802903c2089410487bf1fb2073c65a8cf30bfe07640e141cf841e08243df8fd906aa0d441a58343039e32fc62a8fd3053e34920e7c34b06aa475c1118045028a1cdc39a8733039d078601f8029004a00dc1078013028a1cdc39890df03c1073e0e785fe83cb31543ff8d2483c3079404a8045034e07840a287370e6a1ccc39885a50b2610fc1c7848b226e17f41ce83850fea3f9c405820b07ae0b5c28786fa871f1cdc39981cb161d079602281a7012a051439b87350e621044339912d0bfe17f40ec839d03ca32d489b906283cb105c0f241e1a3ae1cdc3988d2119ea07842088673153d07860228737028a475c6618731105a437c884403f804a00dc1078095002601148eb81450e6e1cd42d2859306aa0d0c12084410eae110c10487bf0f8a3fac7ec8af1007e17fc2fe81d9073a078453d8bf703960e1467a41cba28a185c585403f808a069c04a91d719e6301c690912d10ea2df41e94037808a475c2d28593006e008401f8033034e11042f181b510ba072c6038d210eae29843f68d22807f008401b8045028a1cdc39a873106aa0d441a1824107d612cc2f9803f0bfe21ec0d3803105621aec3c187ad08860e3c33946bba3ae232a01fc045028a1cdc39a835506a200fc10045f3804e01140da83eb034e0d541a8834b0686008c0fd8c5519e6132469243eb87d6178e01b8045028a1cdc39a8027034e2cec43d403f807e17f2221d1e915c50fae0138045036a00841aa8343048202548eb81a70eae07ec6038d2119e6122c54d901283cb331c62f8b2308b20a7c69541e18386331a01bc021004e025402281450e6e1cd41aa835106960d0c0d380370eae089412081cb21f208242ff8c550f7e301c6798d251fd610643ff4037808a069c002809507d630446918a61006e079403a4095808a02540f081a71432341204ac0951302334a04ac0950bc6341402282a10022110c7e891d71a0e011439a87330d7e09fc10a81ae8bc70d5c66981e110ba327400880450e6e051439a85fd073a17fc0ec87330e9517860228a5483c317840f08225197201141aa834319d2069c1218d05105a10442b3c60f1835078665c81450e6e1cc40f0822d21be342a221c0450e6a1ccc3f7879706d9078665c81e1008a051439b87350ace178467481a7003e34142ff85fd03b20e740e187b30ff244642f18c4d08861f0a2f1c4c91a2117860f08cb906ba00b487a87c28acf159c6858045028a1cdc39a85a50b2610fc2f091eb1a0917868eb8d070e6e1cd433d80350e3a2c622b3c1e11972011439b87310ce610ec2088ce9034e20b468241e197f632e411591d71a0e1ccc39887c305d2442c37c82990c1e342c81687af1fce082410a8095a20e3272033cb5702562782022c7310e6616b437c80950b5a01140f0806717f644bc5978cb880cf02540f087310b5a051439b80450cda01ec337822523ae341c2e38cd306aa0d0c1208067082217241748c9d18e2004410a880519960ab462644f5856209f215fc5af151502562d68731028a1cdc022866d082219bc1128a9480cf16b439b8731028a0114337866d03c216942c990fb013a1102032c7370e6621aa022c5c9012a01942f985a50b422dfc1a5835523ae088c04a8065008a0afc87691d703c201940ec8095073a17cc1d984f50b5a1ccc39886f905ae019c6838d05193a454410a91771089019e03280950be6166c0f087310e6616b437b86f905ae143c8eb81d9073a0d541d984f50696088c022803f057e47d4422856710f601e48a885e902ca34a436380668acf078403281d9012a0e741aa83b309ea475c2d7803f0696002c111805307d513d68eb8d0b1a4e32ac67184bd842a0de61f3881282eb16bc005409580ca02540d98378812b17240f0809523ae341c68585a50b36327410a83eb02ea27a21f5c5a50b260d541a18445048e2a9a04ac5bb01290f4657887a684bf40940d6409583c2475c2d2859b0b8e1724207837904be33748eb8d211a4e16942c98355068627a404a8445048e217a12fc5c90b8e0f44655825f19c50f461f5867b07a10fae2e485c7194a336c12fc01104bd0f461aa83510b9216940f0859b23ae171c20783790e6e164c1a58343006a12f41f38c95042a27a422282470ace294a12fc5a503c2166c8eb85c7081e0f9c39a873307d61b0413f825f0d1601940ec85ad0e6206b43d387a515e220fc27a863f23b20f4227ac4bd041e188a1f5c0650b92076424283eb1956004410a880115450fae2e385c906f212141f385a503c2166c8eb840f07d6) (ReplayFast.packedGroup 6 0xe6210cc219043a0252416c3e70f6d203e19585790e49200602d843107b91fb630786708fcb00ac2ea8ff48fbb174430044358c2210d41ee42af805e0abc0eb47d794ce215a2c0c3310b02062a3a5c56f0e950cb62bd832c8f8743841b747ad89f6138a3cec57b03151e363c688108d9b00cc366479588d61aa23c1c1eb0f051e462a880968f0706d418181b68ef700cc1cd4773928207ac2d581d48ed3117c22247658bae47323adc52b09051d5e0fa8afa8e9713f40d34737883a0f5a39ac2c50e4d063619481050af60632399c41d0e630f5c3ad808e8e4f09ac17f80948e2f067c0ce80250e2d1c760cc819d24351c5e0f580488e2b066c0ce90988e2712241b746cd8bae0e5a35dc5b10b5618e431984690d511a8e2e1849f06f6434423f8481078615bc0d3468b88d61a8a344c57b030d1a0e07c83890ceb1dec3fd46538b5a16c401383b311c243441cc83970812117c30ec4fb0be715dc04b45e98a560f7a2f0c3e707a516a602980b513d201cc2d2c30902c9168627f86e68b37183c2c9c5cd14b9162e2c285890b160c4c8dd456781fa049a2a1c0a7014615ec082832900b20622263c3f923a9122e286812688ab189c32986a688871aac35385ed0c1e29720a0c57b02810ed62d985af0bfd0ea62958480865f1a442e68379065e19b21bcc5cd0d2219c21acc54b0aa212021abc6910c690d5600a904d0eea023c81080f886a3182c8554035806a46921a5c03507690d0e01a918282c300d40b042e1806a45fa0f2c03522cd078e01a82e0834f00d43b44145806a433209ec03521b9045601a87e4822700d48714097806a16a204ac03506b10116014812101b500d601a861306be0114555406580320e12030c3e308220f72020c01115020db201bc4110bc500d60d3835d006e002c02981a7008a295401a80411092069a020c35523ae0d2c531859b034e051401a85a50b2611145e5853306aa0d0c12380970082079404a806502263f9428c81e3156d010608a8041034e16942cd91d7081e00dc02281450b2611142638396806b00d404b8095027a045462f806106a201041d48be280c300d408a8c5f012e069c04a835506860f9c622805306ae0de45f1824718ae107433d806086a300d409e811518be02542d2859306aa0d0c0298be3088a091c20e822f160100d604a809706a20f9c1f181a706ba01140a28a550b6e23846718ffb0069106e2b6831d21cd0fae18e871a806b18f401a85a50b260d541a18445048e2ada1d4c41d0e2d0e3e31f861c86a3441c2d2859b23ae0d4420781a7006e05141c7839706f300dc2d2859306f10e3e2d2859b23ae0d4420d840e86f32fac08a844486a300d404b91d70e6e1cd41aa834b171a088c1d442a18ada0c743ec4035806a04f212dc98901da25120f1c6c71a3d00d608a803483c3260c4f9812f13dd04562f081a6806b00d408a86c71a5504560d38037028a16940298593088a0e6c1aa8343048e015402287350e661cc43e186bd0d7e04540f086fb220e09d48f641e18b36164c0acc47b0a6504561aa8343048e16942c98445006e025402281450e6e1cd42ff81d3197e2fbc8f48a5a82270d541a182470b4a164c2228097012a2f9c642841d045e2cac55340fb810201fc8a240db816a012a020c03723ae16942cd8beb081d00d607380db0b4a166c8eb809703ca103c01a80410c32069c1ae8037008a1cc42d08351024e0ecc06290d101ae03ec17d85470226056207dcc25134d036e07d80db022905de0ab80430eaa1e5208ac09703ca0454034813d834e0d7401b800a822b025c01a80410c321cc44d382fb0a8e055c089c79111061c1a07dc5a50b36475c04b81e5081e0d8c01a80410c32011439a87330e6201bc035895d123e05dc33a8ab481b7025c0f281a706ba00dc34481290b4a166c8eb809703ca103c1b18041012a1cc42c9811315d214cc07d851913c625ec16084f901b5044e2d2859b23ae025c0f2840f0d5a1f7407dc1a70b4a166c8eb809703ca103c1ab8035008a344c52a867b1a31025e0d3804523ae1cc42d0859b0b260d441a583431a521ab452a8d1506f2408c0f087c319020594661809718b60624093838f02261b1c365813d01f609d45a88a428227475c69486ad1a2a01140d38a5506f21f0c661809718b6164c1a181890b420d448118127190230dc8838ca70fba337400887350e661af424281e104fe166c1a5816506aa088c2d2840f1a4e2f6439381130e261c5450c8d2105420db43f487ef10721dcc7e885e50bd2034406981af0d021a0c0f1811505ee05543ec41138e6a1cc4393803500821a2c5288ae713ce25fc22a854305f605b40b5825b022a044c3ec438f8e6a1cc436986c914a203b44bf4097834e0514156809686f31ccc398852f05d21bea0f2c9cd0d15019639b873300ca2aec56d861715b1019610787370e662f0403241e1808a3fc20e5c3e72289069e0f281e1012a16942c984410ace069c1bc81bb06aa0d0c120804523ae1cdc3998443105a2c2c5878cf50c32072a1bcc09517ee298460841a783c206ec1aa8343048216942c98441008a069c04a91d71a4244b42458b2b071d07960f087c300b200dc00591a90b6a2b920f0c0450e6e051439a81e50bfe02545bc81fb03c107961bc8045034e32fc02281a70b4a164c21f8441006e051411e81d7012a)) (q (ReplayFast.packedGroup 6 0x67c4968199144a063c130845d02da045c0a9870a82db06744b6819f125a0664512816f02d6046208bc16d08ba09843ec833902aa011c89d804302d2045a0b6c26102e605c419c80470085019e11981e1118a06744b6819b033e24b40cc8a2505e605b415e82b914e22c9c2fb830d16a6095c22e856d033a25b40cd89c5033228940c786b30d622d3c033854109e6410a119c1e1118a0664512819b0b4e0d4c39787290e562d4c12b80670dd21a9c355865514b905b60f083ef05e608cc0ce896d033627140cc8a25031e0ce486c913b0e7605b453887cb04ba2d3a0b6c1e107de0bcc119819f125a17dc0b6845d16a50fbe4628199144a066c18e845085e7066c0f089c50332289417982fb164e1ac4033416d833a25b40cd89c5033228940c7833921b244ec39d825d169e150427980cb0fb205b408b425d8d5e019c2a387068467067c496825d04c229c42fb8b5283c3067c0cc818f129608cc09582ef122607842c4858509e613dc27c8a3d145e291c22a85f90bfe2f0c12e826113da0fbc52245ff83320ae43598a0c8bf3066444286af0bf111560cc88b903360c4c228c30d04ad07860cc82330256067c48988b905de252c0cd81e113da097415e845504ae1144522845d061a1f2452345838672011c0594451833e0664489818f0b4e0d4c353865904b228cc0528a0108a2230c1878bcd0e7111564a582bd033e0664095891304ba0bbc0c785a706a61ca41898bc30672223c02380b30b06117438d8a450c7a1a9a0f0c199046604ac4a581e105820ae45238a0d033204ac45c830d0d621bea186c5a30b2a0d3c1a082ed95521b9a0f0c2330256066445c819b03c20c3c18683131402285412b81c905da115433086fc88ab0d4c1a0824285db16541a086e910662adc39242598b4e0d4c32d86a683c308cc095819f0332244c0cd85a706a60bb412c825304c207845008a4508aa1a9c32d86fe85db08cc095819910de28344a5818f05da0bbc3ed8825178622142ff86b9105228f2437c18f046604ac17682ef0fb620944a580c9023520a6065811a8bff08cc177812b03322acc2fcc70714910fbe2d383530bf21aaa1d2c45b01650bb60cc872f0e5a29142fb8a468467252c0cf8199031e066c0ce899512020c4441489e104661ac435789b501c2275c17582b9019a13cc5e783a5134217dc4ee826105d90e9612e82ed92f6046a119c19b105227840cc89950622067c480894b0b4e0d4c4ef82c109f217fc35589dd04c211741d286e904660bb417589a5136a0fbc4d087c98bbe1b8c43786cb8eaa02ca1f7c34906a60fba119c19b033e240422e826109f20b04396818f17862f1c19c88730f321f2402386e310be177c119819b033e24040cc899502e202c2119c59506821c9431e819b1342067c480826103322654454834f0d9626e455b89b110f201fc11980e703760ac255bc34f06a6199c0e4907304010e960cd819f12020d4c2d3894b13be0b0427c85ff0d562774130872d03322654188818f04ae15b416c8bc3111e0e922ffc19b13be1cb41a48199132a0c440cf89011152063c2d383530bb6166c2dd86e30d4e21cc4ee826117860bb417589a5136a20cc37f85b107de17fa419c59506822aa2414c7010df61c042ca83410e4a0a8e30786fc807b00f415144cd906620a426646df831e1b7a55ac19f0332243c1308a26939306640cd8a29025a27224a3c199033606744a3812d129d1b7e41d88710dbd2ace09585471491252e0cc819b033a2554095894a8dc31cb416084f907da1b822fbc5a706a617dc355473981621d5439c4ab19536007c3fd83848e7f105c868837b073a0f8c39f913c90fb0d4c1a4819b033e21f2557c54f02c916962a785a4955b0b7413d4aab845e192a554c59b0e490416082857b031112a625184a9012d2a9e1fc83de953f43f43a58c789537007c3a64731883a08c43984a99873211841cd4a97a076082a4e8c9d104192a561ef845f07c12a46305870d0df9195e32b84630d512a061d991fc94ff20441eb4a7d8b5a1af416786c490c309ec161827c8e6b0c7c0dc873510c1187622f8359090618742404a7b89222f2253cc61107c129de263857107bd29d601680a094cf173c1d885bd0c01298e2d3859d081e296a530c243013d297e2d18595033206748ce4a5b833e066c0394a57851e218252ac19f033a25fc0254a53833e06641a98341014a02840158242948706640ce895301de28c250cc6ad182527be01480a093cf067c0cc906693c7067c0cc802d086202824bfc0270b46067c2d3819d079625fc02849cd838631a24d3c39d0095262683581aa927f06640ce893e930300ac04f47a180221e824bfc34f06a60094100497b904a1f6a4aec2fb0e0d25161f1820f00f124e620880a082b30b2c16181d4814f15242b78158814b029400280a6925f0b7404a491f8776487a471c5b92361232e00c841914d52236210902889cb001c004826f04ca028a15ac26108ba1a3208cc2c109f2046415a80b089c313942c784e08b330d6c1ae85970b320f2a43dc4fd09b521e603f831902f921ae1ad835d0b22163c1e5455586b60d7c2aa870d081d217e16086de831b063413e81850646062c26b885e831b0ca40c6818b10bf15d4241485d87f62a62424c5b1108b075c0ea827904fa0c8413282cb0516025210ec50309f6) (q (ReplayFast.packedGroup 6 0xf4c82488068107027402181990336052c2d3835306821044097808302e61a9c6418a4f0c8a280c08c8246810710440cf81990b4e0d4c05886a70d5609640528be5033e06640f080831122166a0f0c8af0b3502c6208819f0332245452686e903c2280c05280b083c3066452688bb033a255c3888c7f033608940f08c830cce038611986b5141e03840648c1883c3067c0cd864902db213c423861f128a1882097c411008606640cd814b0e02019c64186fd0c2631bc20e8be50233014c529409d8332066c2d38353113602740b68996813b06640cd814b008631fc04e8c830232266c30b8619131a260c37d86fd0c2631bc034812f082210745298be4825f16540cf81990336169c4c79145237a1114112802d013d04660cc819b0296010c63f809d190619ec63d819f11de1174130889b033a250c4ca898b17a2063c419899d0626158406689870d621ae44cc899109f21b1c41e40cd85d60ae43e6409d8336067c0cc88ef0086052c033899b02e602743338665130a02944c780b181062f9204ec60f0336066444d819d128608cc35a8987132203840668c1880cf1c041514043808605cc033809d026204bc02181e10336066405889970232066c0cc889b0c1e092429c853513361ad44c842498492066c0cf819911de1174130872f031e1b2c41a41198336067c0cc88ef08ba09840ce89430b460d3c2e685d30baa199c33286e7130a02944c789990106304c5fa8c0317da17742ef803f0231010e2ca83410e4a010c2d886fe8493066c0cc889b033a250c27c830d1331010e0f0819b00ce0274098819f033204bc47780b1132e1174130872f113606744a1818f0086266c29c82f10e0e220c41d84f309f226444cc86b3061a261c12b82b90b15010e0f0819b00ce0274098819f033204bc47780b1132e1174130872f113606744a1818f00861ac435c86b7133226442db82c109f214d4374883b04ae0c4c16c8338808707840cd8067013a04c40cf8199025e23bc058899704c21cbc0ce8943031e0d4c1a0898705d60ae412e825706260ce45e18047111e1c6c3208985048e01ec02141e180ce066c0cc85950682158412b87250336019c04e812f026206642af898f0ac2095c44d866503c20bc4175899b130e08ce35b907e83c302740338131025e06640cd856104ae157c4c7866b130a0c3c0ce894311360c344cc82c1033e23bc058899708ba0984397818f0b0502c604e819900ce04c4097819b1136169c1a9816c813b067c0cc85a706a602c4458890f013a117422d8a270886286a04ec1990162019c4a3819b131602744e484f903c214ec0c7823304ae158441d88710d8e217a119c1e100ce251c04e89c909f206640cd80b1131614ec0c78233107621c416085a706a6092435585db0dc509260cc80b103c2019c4a3809d139213e40cd898b0a76063c119858d033e243c55a8933016508ce033809d1392066405888b10aba145c2af8a23143e05c4513823304ba197c332824903320e2c2178a1b0bba340a124c5a30b2a136c37e86b5090108ce2ca83410e4a02c40cc88b10b3505c62d383530cb21a9a04ec1e1033202c44588067033608cc04e81710ac211420f0c199016222c40cd85a706a61cbc3948a2704ae20cc355409d833202c40cd88b100ce251c2d1834f09ee286c18682570dce078455a8199144e08cc0cf890f06a60d040ce85db0bf627ac15e80b30ece011c3dc886503ce1a340dd863d0c8218fc4fd8a1f0492027402441e18b4e0d4c0f042338332067c48785a706a6117422d8a27143607862fa86aa82e3019c0cc819b0162262c29d818f10761634441878500ce06640cd80b1131614ec4a381990336262c4ae8a2b0d5e1ac45108a09057220a2058c067128e067c0cc818f03360674096856311ee02c412b872902e2271c22e81e10dfe184c11989c90d5e1ac44e189b301c214d427980cd0fc230b44108519091908ce2ce80b10dfe184c2d685b1033e066c033812d11ee05c44e3845d0332095c3948563128e169c16084f905e60ccc2ee89bd05da066c033812d02e2271c0cc80b104ae1b1c1194333831e340c371851507d90bce36d819f033623dc4e3845d031e169c2ce85db0bfa1b8c438883b05db14dc29a89bf200e270a0f0c0b10df505ce30786fe82e306640cd80b104ae05c40cf80670ac6251c2d38353033a1a9c355863d0bb61c6c44590c502e627242fb85f500a105ce16084f90dc502c60cd8067025a22842d38353016205b44e340b18336019c09688a10b4616541a7834102e6097405882ed139102c60cf819b025a23dc4d5807f08ba09843978563128e063c27c80b1033622842d1819f0332169c29c85350a26272c4e1859b0dd207842e98665014a300c5fe85dd093a0f2c4de425d8b2a0d04392417380ce16541a081730e4908ce033894709f20b040cf819b025a23dc22e872f0ac61b7a0b9c19f033604b447b88a10ac6251c33086670cd6270404081e102e60c344e4417389f205ca0f0c19b114214e429a89cb0d6a270a0b9c19f033623dc22e82610e5e063c058c58d126602c20b8c19f0336019c09688f71142251c0cc8333063a05bc0b5831904ae26ac12c830d138e272422e811880cf078446285a706a6019c5a9816d8d4e166c35541178ada0faa033c19d03c225b40338b5509f20b04119819b138a) (ReplayFast.packedGroup 6 0x15c637807907c60f4c404904d00a62f9410b803700ce067449b892b11f623ac2b18311040614ec0ab878f011a1e64074817a816306640cd814b008601f4107819f18fe0854632807100a62f942d3859d00f2015c8538c6f025e107420c8c83211a31b203ec0370332066c0a5804318fe067c1a4835300fa088c06483e314b6015c0298c6f17ca0f9c63585cb016205cc49b841911c231b2058c0430332066c0a580c907c6296c02b8c6f079e31fc1f4803700ce067c0b988fb016224aa0b9c34906a601f411180430332066c0a580c918fe0f8c52d805718de0f9c63585cb00a600242ca85a702e31114307823302e502c618880b0819300dc0cd819f019224a449881e111f104be2d3859d06be0d6c20740c980fa01a41a483530446032409781710b2a0d0430983e10e4a184c01b819f112e19948394171819204bc01b819f112e01f4034834906a6088c0cc819b0296010c03385a70b3a31bc85383d510221d3c104822502e2320c30781ed17ca021c49b82338cca16da0f6c199033e027c302802b210905c6112819f033203341168be5130231a2097c037008606640cd814b033e169c1a981730dfe24f43538c830c2605c449d40c980fa0d241a98223006e06640cd814b008604bc0644171871e31ba064c19f033623dc0ce88e90e2a3064064828f124904be03380370086066c0cf819d062205c409788e482e3019c2b1807d00d20d241a98223006e010c0cc819b0296067c0f68c6f0c260aec37f83e118d605c4119853b05de055c28e882b0f1d08ce637835f0622158c0cf819b0466240c124851d105e1f5416d424998fe067c0cd85390a6a241c31288fd10961abc419905d120a0da463d41ed86920d4c03e8223006e010c0cc819b02960d3c0cf85a70b3a0d041e6840f03c208cc0f685350a2223f424e8c748467067c0cd82eb051e23d20f6c1e100ce0c442b180430fa6019c188804308de07b43cd87cf05b507b601b80430336019c2d18595033e05ec07380ed09be23fa0f0c0670622010c097c53b01630bbc867815680fb00dc021819b00ce168c2ca819f033a239c48c891d11e20c442b1853b05de055c3c78799105605ec28d80e701da11bc26f891a806f00dc1f1819f03360d241a98079235a088a01bc1990336052c0218c7f00ce067c2d3859d006e083c10a8c6500f201c4029805717ca31bc853807f00fa02040da83d303b220247ec8717139900de02181990336052c033819f016231bc07d8be500a600844f38037013d02c60cc819b0296010c63f835306920384111871718d202c4034816d17ca431c3de8847025e18920b6c19b033e0aec2d185a7033a278c01080db009207ec1e540e1833e066c070412f8c261f8a058c0430332066c0a5806714b6014c02b8be501f631ba04ec1d900a102660068c1881071ab46444067808606640cd814b00ce020c058809906be0974374819f0336166c04e820f01c3015c038409d8b460d3c373835f013a41cc332805714f1027663d819906920d4c11189f50bba03844f840998162027404c82ef0106019c0cc819b0296010c63f834918de0974644812f069e0d4c1a0816d044617240f083e307ce31ac1bd849d0d5a31d20f0cc3518da1ba40cc85a703c241cc2aa88b283c3067c0cc85d50cce199463480a517ca10640bbc22b228905b663f859d18de097409786e90b460d3c0cf81990336169c4f9890b115a01e429d817710660f8c2078c7b0dce30fc4fa85d30bba1a14636412f841e085463285c902330a3c0dc40cd883a1a1a04cc0cd0132183c0cc88b100ce010c0cd814b0b460d3c2cd8c7b0dce28a42ee8a1b01c3168c0cf819b0b4e015c15d83e1085e0f2a066c0830132019c0cc819f121e117433c8ab5033a253c4588a25013a066c0a5804318fe168c1a78c6f0b3631ec3738a29058213e42ee8a1b01c2033450e40e18c1e06641e783e7143e31ac3328c3e819b06640cf890f033a253c2d3859d081e0dc451080cb0e1502c6151809984ba020e03380430332066c0a581730dfe1bec6418613010628b4320809913f5020e0cc819b0296010c63f806702e6320c33d8c7b0dfe184c2d685b10df602740cf835306820bbc041853b0162245c066824700f605da066c19906920d4c503822f045a080c5f28c6913ee00ac0f68222816314ec63f8c830cf619fc33e8bd10332063c0ce83130ac2190404c894d019a27e43588a050d8e1b8204cc3530682091c08c83530682090c1238c7f190619ec63d85ad0b6219e42ca85a7087e026453183b114ce17f40e486b104ed020e63f8c830cf631ec33f867917a216540cc818f0b4e0d4c1a0819d12aa292c18986410c7e280451980cd048e10fc50680990d6217f41d88a6280cf06640cd814b008631fc04180b10e22019c1128259146a19ac641816d0e02193437e885710b2184c578874f18de0e441e940678162020c04e80430332066c0a5819d025e183c03381e112ae22ec51a8a4d0cca03820f0c1990b4e0d4c3558659116a166a097c0b10106010c0cc819b029616540cf85a706a61a9c51a816d0e021bf430991bd088a00b4097416d98fe320c0cf8711033605b432340b18106010c0cc819b029616540cf85a706a605cc37f86fb0d4e184c3808a35087e111401680b1025f014c04f40b198de31fc0cf819b013202c41f180728163)))) (q (q (ReplayFast.packedGroup 6 0x25ec54849ab8e9244824d2c70d0d890d560b48354934308b4774499d841e43b24cdd117035526668e986c2932f1c9437b461f8c3e06aa4c8c215037b06ac0de8208931b244c3d3498b845a24724c4c01502d225064a08744930f0a640854513872e144c1cd4983802a05a4082874492831ddc07c47838e2e1e0a400c6ad1e2d144e17584310a2620023c1c78323c607ac4a081d5036e098c19381590129194616a86510621260621d82d492f71bdc4b6c3250e49257636289578d7a253e16785a092971684361442f8c2210ba4a3c27f0d8925161ce9150927f451c00d8748927b107448c493b9faa006c83049378d5a39da499cf970b723e6221cc1df002e10e23ccc0170f31073e0ef81ce9263005c830903c925f005c3a6492d82a204ca495c22b100924a611789d0924b41c43114665880e199248fc9130f35247610a82089143083c450491b8bc2402c5514919845e201248bc5c11b0d24562e085bb1b71244e1f38904921f0f8c278490b845e0832480c5c1120110e63a491fe885710e42158096920f10747cd4905a0ba2bc460e84f08f1b0f543c68138920717047a449018b763e7a47fc6ad1d6923e63568ea48f33417c3cc48f78d5a35a247ac6dd06dd23c620e87b691df085447348eb816a01ca474c6ad1c39239e00a88e5845e4682471c6ad1a7d1f5e3eb90d2918b1ab470941058f1204e2054c1050151230e00a874c917711841e548b98b2e167c20785a89123146453246a58b8e2242345c6a50d1609cc138804c916b106439d8a7e91671ab473648b197161ad2457c419172122b63568f76915312cc42148a187c627a2448c5c11d7d223e2e38d7c8ee7171c3b9488d8832201241bc5c1106d1cd62e48734911717242dd8e9e9097172442548718b8221c2437c5c110dd21e64f48d6490e70e8c33f48378b9220da438c5bb1d1521be2dd8f5690cb17042dd8fbc90bf16ec2e08fb2909f0e8c8ae484b8b763c4a423cfd91fa521062dd8ed2907b17242e38e96906f16ec79047ed82d21fb2419c5c90b823c6a417c5c90b8e3c02415c57f031120a62dd85c11dc520960ef8989243920861f1916c903300346ff48139d2e00346ea47f3803242441c2411ba22a046a3f6c4c901f11f8e008800f1bc11f8600e8421045e1f560b489d08fa714c41f047cf842a2a5a3e5c00f1bd51f260068e068f3708543d387c518c64072030c3a30ff61fbc1c2806104b91e663e290c68f1f08bc2108b728f0b0854863477f884229aa3bec019003e35f23bdc01920bd1dce2dd85c11f011d9e14c84428e7700643a64739816a01c239ac5bb1c91034608880d08e37077c819471189820e1a385c1d900911c2602586e980920e740ec88128c3f187c31146e3894a0f0c1ba46e18a323fa213bc27700991b7e0e4866b8cd6012236eca690fd51b2e1d1801d238d085e325821724391b1e3568f6c8d6f099c04a46b5898600741c446b18d5a3c3a357c519103211e2346c01d0fe619fa343cd6f1a5e350c6ba8d6d09120e8c007836d226219fa341cd910c371ab46cc45e78746409461c8837203a097430d85e68cff130c834467d83be36ea337c4c1071119ae093850b0099199e03880750aae0592332c40d012d0cb608e8b49065a041a330c26d04e601d202fc0050a0213f406f805f0095197e10a8ffc8cb7066c0cf80708cb3054409b464d803a417a322c01103be0e8c0d68baf22310a860c882a08c8706bc312861f907e1e9209fc13f0c3d190618f80948c7f0edc0254621863e188230ec5ab0c39188619087648c3f0c040b2461d899e087423f45f387c22a542f946198642075a303c02503a917fe0f981d48bf315d40c345f7804a46aa2fac2c7024d0ee60ce819b01b90b0626783b9058117a617f80788443088410d80948bbf14641ea442f885e0f8454f83dc8b1b0ab413c458b845a48722c4c2d704f516162a4855107bd160e1d19118884b015c21283f707b9159e268847e8ac7104416a45618de6120a1c5c52b071618741f0455f8a92025a2aac02707760e6229cc519200914765b5836c8a37077c1d180408a271d2c1f0448f82a2083c03b448b87c60e748ae4455845a3f7a150c7290541055e397815682e3065c0b84451863e24ba221c01d0d05106e0c8841a87e7173c8aa43438b9e0d0a0b0c05502c10fbe2e987ec84b3172439a425588be09620f0c25503c10fb61fc8a7687d7006444643e98c1a2a9a1e0c5c7095e43421c8c3c114f50de63048378871f0b1c2b3432f8c120cba1c5c6130bd10da601287728667007c0e143118b9e4642186c0270efd0bce2a38708820b0ca408242ed806224fa175c05b13c50b662eb877a85ab173c48f42c18bae1b72151c2d5091509de168812684c30d7485a425d874613c212cc46122c9095e2108231163909262ea802f046e075a0a0c005023a2d240a08106846713241c3421790a61eba0f6c26304810786321868c82f716c42d583f306ee11841ee41738236123c410877c82e3098422e860682af11744208bd6829718248fb40c98b9a43ca01bca91006d02c60cf8199146624dc03f8b0880fb182434885cd0cdd019e30488e280870d4c1a082410baa091a01bc5a70b3a066c0cf807d041e01e40cc814b008631fc10a8c6500e2015c8538053025e16540588171033601f4107819f0332052c0218c7f00e2) (ReplayFast.packedGroup 6 0x8b410487bf1fb2067c0ce801b0e16070a2e2c0690b8a16dc2e58a62816323342ca85a70c7a01ec22283530682090c1078199033a00c417681070532295413d82d7154a02c4174822f1552005c3c081c6955332dc65d851918d12a962ca859d241929560348a43833e06740d88048919b0d04034834f0562424a034c34906a6088c03488cd0c5128660b481991486284a466c19f033601cc1ad860b0b8616dc0029217069e169c1a9819d078a012410085d50d521c3453340b1833e066446680b093df105c20e8bf48be3067402585f1009125fe5528208904b08ac412462d80323082314c06906a60d241118a5b000a002430585c10b460d3c0cf85a706a6067402580490be227bc100406986a60d24111820f07c604bc314862d00d2102c2d1819f0b4e06744bf8025009601240fa89ef84c20f2a4bfccd113de001c010897f004e2fc46668067156d27be657834f033e0d4c0ce804b00920e7410083bb199a007c342839317e21e5e20889e68e27005c00a8c408e1310841c4462f833e06644f7462b94322ff225bc35f096d05de1158332825f0d8c10783e3068201a40bb821f14c604bc309862b02da07b438983d90c5e0d8c2958a628c5f0d8c531816d0b46165400587150026008c01384dd0e1218441a7819906920d4c1a0862f001e2f7460f8c171832309c11584c302d227fa384cc31001e1c22389c71506c6087c531816d0b3a0d8c1f087130b4612c41f085950b4e002c01384470b460d3c554859b0dcd1c4e81a800b004e2a7a384c62f19761e645fe462f8e9a1d043f78fe70e260d3c1a4835306822f748638c1e8c571c5c0bbc17707c60d241a9822308022ad20bbc363041e0f8c2ca85a70b3a0f34207821f0c5218b4317862b00d205dc1308709192e1e5c5608be9088210648a282250baa19c23cbc595033e06642d3802b013e028411e843e8e131e5c00387088f2f00442d1834f0b6e1744373800b00261e5c8b645e398ba03345f041778b3a169c1b183cd00d2103c315862f0c5a18a410f820f07c60d0455f85e303da29542088ac5191e05dc5f44ac5841e00441e98807204a30e40d7894706dd29561b185a30b4e0de433885d3079629522f1c06913ce0f8c034820f0822178c0cf81990042027a561caf507a52afe1e68595033e06642d383530682090c55f809f014a00b421f4abf879a083c55f8ac1995203345f44abf86c6083c2ca85a706821c24013802112fe07b42208379157b2aec67b80cd17e92aee55b8c0d17da2ae6116841722892ade20c80cd228a08ac6624ab5841e326c0088709004a008465b879917f11c260cf819d0e1112ae000911c894b12942558096896f00848e842d185a212da140c28104f1137e2bb84de8d8712bc2e386c295670e743014aa9851e17243614aa794f6049a54fc483090213ec2bb84e2952b15bc24045a18dce1684282847e83ab075413281d69517182c8bd4a7f83de08d457d43ef806608dc0e9827107dd1ea639287a90af2120a53dc5010a0e11fa53cc3b7009928b62838a2c94ef13f47e64a719b02362420b8d7e830f0ca40868186831306240c58029021929a601181068ce7099c339413b8276062a533c5ab0b6218c235bc3270d6d299628c8134949f12cc23f4a4d8942037a525c4990901292600883a3156119061618640908b16cc0038844948f005c4d541c3845a070a157c70d0c162a4437c85730a9214ca11dc23b055d24964928208948b16ec250848108fe15bc51184e2946b173c2db4a338a9215cc04b4a2f818607f41e38050945b03640934a2ba05e130c7874a29805e041a2f9c5850be51976231865d239d289e152802f144e09e23e8c27d210609ea31bc6370fa1289e15382cd020d1aae33b86730b9a1aaa512c147065209f2415c09f1056028a328c55302c9189e01782ad03a10fce147827904b209ea188c47f0b8e1d2a0fdc5bf0ca20fcc18881fb0c4e06d24f5c5b913d517ce27d85f28e971d2c8684a23a16e1b0a510c2c305921afa3a5c37b0e96120250fc571012d1e46868837709f61e4250ec3fb06ed286e115822f1ea528563568dc2941f173c52e47d382ce023a04dc09b029d1e3e00c878e80bf13ec02f4157832e055a0b8c72f02e1106e394841a868700c41a141198b8204623c1c0250f0518fe013863e8717184c1c5416d80ae05b2227c72b2249078622781e087db18341f640db8042036a308c05d0fa5109630884248aab173c2aa471d805e1c72506c0b500420132504c15b028d281e047850f05ae059c0a74a0386ba2c52217c057085d280630585c104c127ee2c7853293f31c3437b490f873a243a4fbc1df133524b649680dc93eb0d7c2e889f38c262972303c5d103ea181a289c35d151510c602d8431005a144a4f8c35f22550fce01383f293db1c3485949eb8d2217f2022c3c90089278e283804e93c30b5c32c807693bf005c6a449dd8c62195437b49b5803e3fac7ec8385136a0cca3e9c6130fa5275e14f9120939b17547dd49cb8746077c22c49c9836e06e40ec820f0f02070a079c191032a03ca4e3c60304e21a9a4e2c299131122c628c84171161270e38686308347068c06949c1a0061cf24dfc51907ad046610f81188d771c3454886f90d7626f619f87a893731a4430049b583b247124d9c26f0401251e242894693631d24816497b8e1a)) (q (ReplayFast.packedGroup 6 0x674002810704ea0ee408484b30e3a1e5c1a7834906a60d0415c8c8f1992307c5f6800d119632cc176878085731e5c41880fb006e06640ce8005020e09d41dc8053057218ac000829905ae08ac7ee903c8c572fa40068bdc857320c402980fb033200dc0ce8005020e0a6408484b30e3a0b5c31582ed057219fa315c9310c5520c63b787d1808e196a3cbc76f008e03ec01b8199033a29a413a90ae8cff19fc5fa478f8b9a41fa3c0c6ad19751d461af875081f703ec3b7c35f0edd03ee2ca81990336167407d86ab8a66015487f45e399fe1ab468640fb8e3a06640ce82ed0d56339c65b80fb03321c7417686ab19ce32dc023819d17f21e04259878f020e0a6489087b30ff244641ce85e28f1f011c3c74781833206743cb46ab86c23fe435540fb8052041c14c81090966014c014819f0332181407d80a08d570bb40cc80470e3a143c0ce86ab0f0232cc45784b30f2f04243c7c0050cb51e06287819f03361c5410283d48e2b20244088fd90e171d3c37ad12120fa40f2355c0470d551bae007874c8d570bb45fa871d17da06640ce865b000a042408384b305320ae233fccb3037f06fc81e4669802206b2331c5c30c7118be1f1900e8bc7067c0ce88cc8b8b011c03c433987f21a3a0d9c417072506c6635851919a1063e37a8a5c80d307641ce8458808f01a438b80468163130c2648d1c80ff16542d38441033e06641a98341048e0bbc518893500fe2c1a040c5e31895011e04080690162011c002819d033e01240d88a5f04f60b5c0d9818f188e32cc00d89c9045617120c7c0b1008e0014040819d033e012452f804b073a07640c78c4f197600fc68e418f80d2011c0ce8005033e012404080b10362297c13d82d700960e740d9820f0672007c0c789c90456014c5f0418f89862cb40c743399882470433f40818102011c058878105320ce40298bec8c2f0f8c4844339869e00140cc8341033a0ac408483390b8b014c5fa433989660ae60cf819d0092063e0cf819d03b2269c22c408180d246b402380690e2a063c04080b10b2a169c03d84410b620d4c1a081ed043e1aac002819d03320ae408385a30b9a0d3c37382750dd629ba15cc0b10b2a169c220834103da063c0348715010216c42d1835309c61f4424186f3043e1aaa040c0470162083c00280810332067419c8109057212cc65b8cc51966210c21dc22f23cd0ce60cf81990b2a169c21f83530682090c052800501020bbc19c843b045608bc662443b800a067c0ce82090f7e3fac4d3806486730d4c1a082430336067467b822f184e311c4d68961018e239a177c2ef19ce27bc67b42ef8832108468442b9833206740838299044f431c0dfcfdb224102060cf81990b2a169c21f83530682090c0528bf5181a2fe45f689ef045a0204113418f80d2424c0c7860f037e0d3c1a08047000a06740cc81090561089e3858c0c837f067c023800506a60d0412185950b4e02c421f854309660a640c7800900d2083c8ef91ad04ea06fc1138ce7196e095c68441bf86a60d0412182990b5a09d437781b703b2089c0df8cc51966330455e89ef0f1e08bc30b8b0e844f2fd46068bed003e11520c7c069008e002483940478162168c2ca819f0332067421d8047044e00a4302862f0cc619a4084818f09b5089e11380b11966011c1078c41003a332426482b905ae082c3df8feb0f2e0e2215cc3410fa1089e0588047087601a41078341044e311c00d860f0e2a309c15c87c504160b5c3e842b9833e066482f800f199a00844f3835b013e19a42e24227808e008400f8047087601a40cf8199013e028411286690cc6089c01b82d70b8a16bc52189c8844f16542ce8227031e14ca113c1990336051c552818f86c2171207dc22523f1020682d801f033206747f58fd907123f4c2598986808f011c5fc8cb70456083c104804717f232dc11580b119ce00641a081ed0f7e3fac7ec9121066607640cf8199033a0144024839d00460e1c62580ef01e22532023ca5700d202c41a081ed0b2a169c2208047041e1674040850f12120b5c07d853306c2002c01187d081f706640cd81468103083c0cc819b006e0b5c10587c502922bc42d1859517ca177c5fe836115f1011e107819f0332066c02384191966431c11587c515e2020448688f314ae0f54287812d029231b2040c22b083206640cd819d106202044c28799018e1c546134047841e23ec4888a57212e45141e980fb05de0c3c1158227101232cc7f58199033a20c40328bd3033e06640c7819d073a116c0598051008e06c419c82b9141524460cc819b135a01fc4c748fb841e067c0cc819b1242244447d822b14a6295e1f18a5a94a706640cd909705ae04ac0a38c68919b008c025443b80d2087c2ca85a7016210fc52983530682090c107819f0336298c039835b07c610ec67b8d09156e303221dc5950b4e10fc21d80cd15762fd221dc199033a339c65b8bf9084208c43cc896113fa12ac0759035189502c60cf819906a60d04058802d00a610ec53040b1816201a410788cd03b206cc0d88a5504f233146068299037f005c863822b0f7e3f640df4a5586ba4232466ca5700d11e0684980688877067c0cc843b14e91c2e3858be081632334029820f0162009c3c048cd841e02c40138353068218f4121819f0332027c3c0cbed0e162f84176862a8e17) (q (ReplayFast.packedGroup 6 0xe3617e8094806f00dc1f9438b806e21121b9c0370e950d6601b86b686a700dc3c8434f806e12921a5c0370be50c4601b8310868700dc5194341806e190218bc0370cc90bbe01b842a85d700dc1c542e1806e10ba110c0370441096601b84a8843300dc10c41e5806e11420f1c03704b1073601b8848836300dc35141a7806e1c9a0cfc0370ca500d601b8034833b00dc1a5419b806e0d0a0ccc03705c105e601b81e482db00dc0f14161806e069a0a2c0370289045601b8114812f00dc04b4095806e02520a4c3a3029200041b6900b07ad05261d18b8b070904be01b85ab073615c454c847f0c3a157a07dc26d0f2902c639483170fb5020601b83b309b20e541cc85ab01624344382835908be124450f40378102066c0cf82bb129a00da074c41907ad02c62d5838d06ed020e3a688110e260f5a023c5c3241500de0978036808710641e9403782c2020424e8161090a05242d180fb0b2a138c0238043033216740ce8533006e33ec6768c6d19ce1314357851912ea03a451f4037808602c400e85950b3a14cc01b82d7008e417c39e87c51fd6178c0418043003a011c0cf819914d610444218bfd230a0292041c0470d5e020a0b0c0810b8e168c07d85950292138c0b0847d02da33ec3568cec82db010c023801d01621cf47f58043003a02041c3839d21a105862d180fb0b2a0524271859d08fe14ca0a4c19d0102067c431412f8102066c0cf82ba8233173c1a840eb803a130c8df4099800a012a03fc3f90c1a18c2023c149023200dc16b812f01d602040cd819f05761714205835b008603ec2d18595033a21f40028053013209d41dc862b10c6012402584e3039a0dcc1b8847f20fe0bbc03f80b1008d026613c829101d602040cd819f05761714205887d0292014c0028119025e0d6c02180fb0b4616542d3819d013218ac431804b0b8e11041b8848109ba286484a82ee829303ac040819b033e0aec2e2840b00aa21f208cc12f0102066c0cf82bb0b8a03ec2d185950b3a06742998863004a046204cc0eb01323192097c0eb0102066c0cf82bb0b8a102c43e800501d602041a7819f06a6067402487b504010466271804b06e211fa075c081051e14b2023c0810336067c15d80470cb6014c2e283e319ce33dc5fa822f20ad031e1168c668103020449a80c681c30a7c81940818b4e168c0cf859d02f206740638081000a012c09788f3081e182c2f883cb009204641a7835314020802063c0eb0a1e0584070816d008e052432d89090362014c66a8bf1018e13b4611416d82c203ac287803705ae05e402181990336015c200861310fa0f8420890ff18d61c5c0b68caf17e208ac3ea41618086006c00e8015195e33345f8871705d618a446641498b4616540cc85a702c103860a481790b4e16740708cd1081e011c47988cd17e2182c20e841919be33342e988fa8293052466880e18e823f9c075850f006e0b5c070820f041505260bc83e3158503ae0a48bf100a61f440a48bf100a60d040758cd500860bac666801d07b2184c1f0867f09050f660a48bf100a605e41ec89e682930d040758cd500f61f640a487808fb3010c00a834102f20f8c8028cd0868303ac66a819f03361f645f8834118d605244a6c04721911f66029865b008e1f64611800d02da324a1a0c04302d2031c3ec8c22818f01ec0cc819b06a60d040ce800d19261c5c1208caf04562614063894c8fb303ac66a819b033a29323c0c7d905ae14ac01b46ab89420a4436240eb81d61aac3c080471213010c0cf819b2192196c635805312111aae2ce80eb08de16540cc819b0d551e062378781033606644ca819d12aa168c2ce8c230962032c51e40eb86be261c07580570cb605e41af8c2481d701ec02b865b041e05e4200846f008603ec2d1859503320d4c1a0819d10fa1c5c0138caf0482333426e822b0986089c4ff80eb12c5261e7fc8bf082f3067c0cd81790b8924ee00d893b045a1cf416b89ba92c3130c535493580ae0202498c2d718cd2486107890c922317ac373490d8b8227b221ac05b086924260b48bf08e27021c63346d1845e319a353c01502d2469a2e5c60d0c71010e2e5804307c617160cf819b0b89172e02183e3033e066c0bc404381f6010c625819f03360aec02b8c430103172c52d4043833e066c1e6804700f223cc02188fb0c1e182c32d805301021bbc3768036808703ec1e680470b4616541a7819f0336169c021865b2192014c61e8be10d4e0f4c40488111fd63f643a789090baa17342e987131882311c2208c610dce0e2411591210da22c32484c0fb17c216540cc819b0b4e3174222822f13fa26b4095820c8087011c466804291f7169c2ce85b7187e170420748f38012196a466c0530cb51a9e07d8419083a311c2e98c5c813b02740d6408181f631646258be10b2a169c1a9834118ba020422286a7048e10741178b1690630b5c54b41498332066c0a445cb825e196a296c19b033e0aec2e5804703710526296805d02911f6607d8c6b17e2260c62145f1833e17c23dac19f033a0f14025479786ba283a3c0c2910771054e0aa81530fb11c76250847e8cff104454343498e761fea176cfd3003e1ed215cc41d137d03ee3cb876f01f600dc0cc819d0e3a20c40028107053209d41dc80530572326c65b8c2d17f2003452342b99062014c07d8199006e) (ReplayFast.packedGroup 6 0x139c28480ec822f152c2b890bc81df143415187590aea025a065c47f031202940858d4d1b9a3a1c117895f15da032c4d440ed81da03c4077895312a2250c08b895881db096c0c9856901da23f44b2896712d21ca4226867e8327284c5088a17022f1594226872b0cfd00ee30585c10e1a18cc35e89a5059e00ec48891fa8077243430585c10e1a18cc23486bd134a1b9401d834705fa1aa437c86550b6d00ee4d285c10e1a1af43058633103e29042db85c10e1a1af427f85090a1a1b94273890d0a96182c3198469134a0b3c30a8aa50df204fc12680950cae0d042f986a9064618f401d8ba917562b2c5888b6d12e627545cc8b3914760bec1278547054100ee08b803b032627644ed89cf1292268c4d789d3136e264c17c824f0543113415982a08327064c065896f12f225dc4b887290e0615ac441424d849a09c4134827305e6045c18d8ad512ee2a3c4ec82bd05ee032c59a431b8e561c0c43f8881110a208c3aa848d074a25244d1899f135e065417c82bd17860c6c4ed43a5819625bc1d288ec85e72ea44648bab15962a24588897313aa1cac17c82bd063646e41794a41859e182c4fc8a91064a0bf404a869d0d2a1b9c2c7897a903f0a444d241178a8214fc4ec403b891a207c01d888711061c0c520811717792a9630585c10e1a18cc37986550d752a66305870d153215cc13a86f8953309d45484a8790221d3c4039025042a40520aec15d05ba051a53ac28505160252537c52f23922224174910b0d72468c37d832b14d3183c3d441898aea0622532c2910942038a531c2310949131e309852b07b50fb620e91710e6d0d3e2e183f9098e0fb41bd837708c20d3a516c2cd1459298635c86fa94bf0d8472b86ad1cbd1f8e3f18ded1ddd296e0108053016a20aa52bc7ef1fa21fa47ec8a53a066484c3344a4d8456431c00b906c8393099419381c90485290e01985d703a528fe0ad90c8877b0ec41de40fb8e1a171c1bb890d01f618c251ec70d223d25ae08e809892b708bc89f918b21a523f64b580f112b523260cb819311f9228e451844f1191186600385b3063e186251ac71f0dce0d34354481584e20802339c4530a7a19ca1f8c53d09de20d440a83f08e333bbc77b83a31de10c7618e8718946700bc1568620943f15e44fc4a1d92fa44c411942598c26231c50e904108c209624d2c5c1134906de0db91b29437077c3ca4a198a0a1acc8e9827893f3182c4fc46218c4209e2119c3a320d1075e00e823282b307540eb81590be5282e2de837293ff0a2485c49ef82b603724f6c05b05d50a3626a8497012d06de14681b704f1169603985a500e9168e18b890c89e71bc42d1417389e605ca4f3c46108da02824e4c519116926ee00d874c93730e8c3c08582877b16f41cc8397077a16f41a944df8732137c1cb49a782f2120a4cac5c7093a43424c7c11d14d1261e27e847e930b064c0c88a64886f00a45f54429886e10a24bac3052171258e0ec879492ab06540c8801d09861cf43ba80f4929b0a4413c494b852224d613d827905ae0a640df49098942252c38e46898d12120a2e5c4010b951c461d18710861701e431c90ed061523ee029915e91e70a7c0e348cd86c21e3a43ec421123121d66ce885b8d5a3692424cf6b1d6e39846c6893d1ec50a061528280908b1fe45788874900707d4401483b80a605fc41d809502da456241dc053047202dc302482788fe1f7e1cd8a990ae2152410e809686830bf41a044cb8fbe209c26543538aee0d4a1efc5bd0aaa461c47082d509f615442bb83bd012d0dc61ae8a348373015c17541b7863e06e40db82c5034d0966309825906e2149c1ef4803804a0d6c1e287530fb7013403189268fb308d40e847d5954e141c2fa90ee8fa3102c3a94567892a159a2f7c2c90bde2f7a032d13f08422e5403247b584ea45ea3d8c02321d11e46011811d0f211e5688b81ac8f23013c024846d07951e06259880306d91a161f386848e97077c33447438f4e1c0457890cb0df91c9e26c8726825f04bc2414727890600c40974717855a1d92290c27b10c200d218cc271058a02520f0c6130a41040e081907682fb0784043831902f91c4e17286ff065609f215ac02711c20ecc8c640af815e0ad235bc00700122eea351c5af0b6618042fe826505a70b4c04a456b8ad6113441d467f8326151c8f882f28ce713bc1b290c28ccb09cc339465b8dca025a329c575031519062a88467012d0c2602989e9061201ca2f4c3010bd113e60ca84f9107518ae7768e3b053e3aca314ca1b1b0518860eb81d502b209f42f9c2fd064202522f8c5d1005e0ab42dd81cd071616da1f4c4c70b860fa40a283388bc70a7c26480f68623127418845c58b9a16e44dc45a78a12118404b417d90b605f22d1c47b0d89136e2bd84da8b3b394c72f84c11cad165610a9144885310a404b455f80222d0c0d74187830e062a290c52107bd15660088aa28a5b1e2c09b44dd84d618ca254c5970dcd0dce24f837285b3175c16c8a990ae2025a252c017228e05a4845447d805205fc084445184ea1d62220c5750af6120a0e3c01b038e1ec407c4431823a04220f9c1ef03e60252185c559061605921dec45f077a0dda217c743041510ae1b08350884b0eec013804c87e7184c218437386e611fa199d05106650f662128521012d0ee613e82790c42)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1dcc0088a6b096611dc24188648d83009c41189150d82220c43788370ee6004482f87a7105208943b28a4303b207bc0d6827f055219b2414c7731046245441b80110b5e2a4c414873d110621bc2d581d50e560a641aa88709107208c48a88370ee62206008887f8456319c16b827d107f0a645234825815601e2411c5af1ff1207e00887ed80061cf48128fd9035a09fc59f47db8eda21bc41b8773002216bc7fc8057057e245448087d9802e08ac3bd87b31fa60a64498827c8edb00943a84757803a1d32360c013002a005c43886c110dd1cc68298fd114a51cae01786c1855a1bca164c2790d820b242d0472589da1c74532856f14f6138a391c7410e9a202c383c7ef236d1c0e20283748de716ac31046db86ba4392265c56506fe13ac26546d9804a0d6c1e187db06e91b0e1bc83570822426a2f1c33f0bc50d5e30485b906ad1af60f98afa8d77015450446a98456270230bc07100e617fe1078616877310741179058810f00544a08a9b0ff60e2404387491fa5075601981d50bfe0ee233fc4210ffd19b685c8279054a025232dc4170ffd195613e86fd04f60c1c16180948c9327fc04a8283054e09e2320c6ad1af517ee3568efa8b0b161428184338866025a2f5c11101b517963098c3e8bc709bc415459d8456163e48e914b0af3005490245758036005c6a5440988120dd212ac57704aa11122b9c00d087115c6761856d8d5a3aea2b5c4a91e0115a679785478d5a3cda2a0c6ad1d85148e3568f888a2308544ad450d883a256a284c01502d21cca282c323013d13a60b3809e89cf1ab47c244a98d5a3c12246c9c70bf9062e246818b1af91236115822f1e6911b6242803a889f174c1ae814a88631afc362850523a5106e11888f0866b1a6419a43ef8a060d0a1ecc26304ce199a1dec6930c610b662a4821d05b10d4e01985d715020ecc12a8353072d095612a9140852b0a543b642af855e00ea1d2c01d0fd90e362538a22868b005c4d8425980ae09621a0c01710490cce00d85e28663039c515432584d6444216cc03305b10c8629383d8863b0b8c512431b8baa0fba187c0170e610bee2b6831c85f300ac3ec42f7804610c20f1c29703c501fe2e1807e8103009c04042f38ba645f2173c46114ed0b3e2e689ea857b0a4436142b78a061902151c5d10ead08ee2ea823a854300044c842738c161aea12dc26b22e509463898996849f00441f38215201e2a8c28887eb0fde3f9c41f8fd104160824312901d035e0c3c12882f10e0e0adc8dc424d8b9e0ef20c9c5770af219b20c5c22d1b2d062627e846d012d05f600f833282db13fc35e41478832471a085c2210615035e06b8aaf068a4662077c59d01de3d0c2618f5481df13142648f3a80db08ac1178f5880771c344d285c10d7a0b3c01d830300da03bc136809505ca182c2e0870d0df21c8408585eb0b6d042e354859f0dcd03be03689a50e1a182c07780670f6a042c13e41438aea0c8c0a1818a822f15e44b6410b80761c342e086bd134a0b3c03740f1864200d2077c9a50b821c3435e82cf007601bc386860b0b8218c401d89a50d7a253c16780ef0dce163c2cb86fd080211fc299910b06560882077c5c10e1a1af44d282cf0c1600ec03786f880db269401d83030b821c3435e82cf06be0d8408b806d01de086c1678095064a27e4373859713f503be30586fd0df215cc254853281db09b4354406f85ca0882036c70d134a170435e82cf00760c0c036826d012a0b94036870d0d22182c8bd827c80db1c342e086bd0076269416782210b821c3435e860b0c620d841ae89a5059e00ec37285b302da18041e3810b00de176c0038615067e103403683170092156c07687230ae215d437c8341064203bc07880c5089e235446f88db113213a40a3416d80761c3430585c10c6201bc35e86e50bb60d84003835d134a0b3c30a85fb022a09ac206840700da0c5c085804b0ab603b43918571153215d407786f9018a0c8445180f1089e235446f889909de051e2a0815681e3226c455889d114a229c44f80f102f9045e4d2803b0606170438686bd059e182c08b863102da08840048325066201bc0a3416d8c161c3437c82e7044105562038630822f182c386826d02da025437e86f90e421c8c29181170b3e1a6c37341178cb61aa201dc5c10e1a182c31989a5007609d437e86f90ae60cac392869514e9042e27f810b0f3e27e2085c54b0ade025a01dc03b0012182c2e0870d0c6626941458291221609f41728a7504e6199a076c9f915221c8c1c6403b8c16170438686330d7a00ec2f583508077269438685c10d7a0b3c373870d0b1e243407689f90a96182c37c803b08de0ba4200853281db243430585c10e1a18cc23486bd134a03b42a58573012e1b9455285b681db243430585c10e1a18cc23482cf15220c9417e80950d3a1a544bd858f146900ee2e0860b007616da065c9bd0d5100ee30585c10e1a18cc35e85eb00761bf455286f88077207c4d282fd05ae170438686bd0c1618cc2f5803b0966243423486790db60b3c30a8a410a1e152c379813f08fe09d417482e5012a1a54134827301de06240858117014a032c0768dcd1d0e3a0c71b8d4d121608bc3df87c5107221443c585e51556192409c813709d6113436c81550835032e25981890b821c3435e89a5059e185406580ed8dce) (ReplayFast.packedGroup 6 0x40676880a708fe124c241854905320a7c13c827d1c6a1acc2288323088229d404b81fd078e07a2053c0370b3e04042598e9b03d63b4c01281fb1d8a0e8c0088ed1014e0ab471a801d046644d41b487f1090a12042b784e30076140476a85e703b2013a0f5ce9b014e04044018eb9002207aa1b4c4b3073a254489a84e3090a2a520f5c10110063ae415181f503f63b142e88ed1146638d400e82a5096616ec3ac848d154e12042429135073a0736028860306b21acc85c415983d600941b480f103a1029e13c827d020213fc01281cd0de605642ea8ed1022e20f4053888b8d721bda41ec4810bfb1bc44ae44ff8c0e040212bc18f090104062fe8ed109663aac0808ed304ae07ec76289cb06223ae212bc1fb1d8a12cc75581011da60a6413c859f04fe160c3f890250e96424c74d410182023aaa103c4d111aa192408e8a2e8203167c08085b10b9a17f40fd8ec509663b4476b836104ae3b642598207014e3b4414c829f04f238d435c84d704a1081e76b81fb1d8a3b441b082070532095e12b84fe840f3b5c13c827d04fe0b5c01d8ed5042a08b454e9039040d040608085fd806e3a6a080ced90202167e75c83111da104060088ed106c207ec76284b3020238d414f808709ff3fe46af448d8b760d842b784e30b3610ac2cf83c909fe1232080c1fb1d8a12cc7688011003e0d840808485226a0e742cd842b1dae3b5410a85fd053222622fec5bb04f20ff413e86b3050a0b942fe860304e20252080ced1090213442dd83610b6e063c376817904fa09ec53e82ab02020a2c51780948eb323241488a4483f73b443ac8eb903f6125e8b084d5099e171c24e8497075a025a3acc0371d3600440fd8ed1107a16ac2d885d70ba63aac4b7888b1c6a1364382847f0a4a124c04b83b712860bbc6af818d126a1d6435c87b491173b64769801b10e20a7c4fb827f04f210c438682151da920f676881fb1da620f416c84cf09aa28044b78ed5012e25b41db8ed70d9a10444af85111abd20f676881fb1da63aac41e87df88fe120c01387de907b077c3508e350022133c26a8ed910e2400413f87af12de09ec7f3809705ae40f401383b71abe209e4af83968d43136401888270e0907ee76881fb1d56173c0198621054a0aa416c84d50582066c2ed8841033a46244b7809708c61f744b385bf851642e20f4c6a103d107ee41e8e9b0b7e07ec1b8483d9da23b642ed8361108220f43c78ed6907b0d842e78a5d033638d43058ed5045a085489191468b5b09e413d831f05620b14163804e87873f5c20b8b6e86970f0c74d834b12e50f0e1e1883d1d310d2e29585ad0906120402b834a907b222c41e85c11d4216bc342896887870f0c751897112e723e474e4971804e04bc30e84d512da25be28f8a4a92db009c04b8429076e31e2342c3a30d090f0e2e08ea1107a0f9c44585af0cf60f0c3db822f12d33fe46ab43c3883a105c6ab8a031d310efe1e183be8d930d847fc81b91aae1a1474d45618966158436b86d30d922d2a28ed10b216200646b4885f14e9141e35682ad04ea222471e4277a0660e8c28e404b84ee012a281c5070a06012a4b3c09503e20ac24b2c0bf004a07bc024495f899e0bba344c01f20a240ca2fcc5f90d11256e0c3810892b3102c257911292af17540a5415982b209e2337c6f30b6d198e00c866e8677029c2a490a5021d090e13182430676088a235c60d0cc510ce02b85a4867311ac19c4427884e10ca4a9c22f045a3602314c63d045a18a24a8c503130d252602b83e8875f0ebc470802706ea16ac10e4943804e0e5248acdb30cf636c2488cdc902d2375a381cfd9228d153623383ca892f171c4ae854d21450b4626784d909aa0ecc20480970e06030424f82d110c5102624b84088cb3085452643ad875a434222fc3ad004e450c1ba85ab08be4502072c65901c90efe1df809687630ec44ca490188f6255c27948fd8b8e0962478c29f038d23b62e7842a8d1f17d4877812687b715bc2bb83da8807100c1df868e91bf0e7490b48db893a00ea46ac09702f2135c24148c9823a2992455c8110fde0f5423a8aa2914f470c8088fd68e0f204438342d98bae11fc16c84828e17130c45746dda0a61c2a1fec27d05fa09e21b5c6dd06d50fd61fe83f5012d229602b83dc85c3009c17048a38d5a370244fc29f131122763568de691371ab47034899845a3f8c81846df854a1b7a321c2ad0399189610a801107ce190c312827f109a42a413d462587ce18921b7c36f22361fac13f8fe7210209ea27bca9d22361e9c2428af12196120208dc4f7032a116c08d42d384d60b4a0e3c1690456071a442cf7d0d5a3e2a07ec0fd013d06a610a81a88f8308543e04883842a44340d742d980660b620a3c5ab004e0edc1cb8465009904ee00a905e81bb00640a34091823a008c4b5804f04de0244100833d059604ec06e467583ae0a7c33a83a4859312042dd827b0de20b22398c1df00221cc452b87fb137121c60ef801b053e1e52437ca750cd9219610a871b1fb6082a37dc33b068e0b7c32a8a690df5217e0f782f885130a245564837803210845cb890a8b0f14dc2c34829a2c2428c259850f115d1e4684485788ee7132422147658ace1e42360c7db10be208c48a86c11202006420c88370ee600447f4850f10462454360890100321f6c42f8419106e)) (q (ReplayFast.packedGroup 6 0x356c3508399005a38c44a8801b05de44741cd822509aa06242a142f5831e031c17a84f71d4a3ad40438ee703be004414c83eb1dd60f9c10a836f203a27dc76784ff0f4d13de35682f5810e0bd47528ee106c211442a442f5831e031c04384f705e9179e7fc8d5c89ef021c1f584f71d5a114475844f780220a6427b85e70c860a6410a8451044e3b6c6b081df005a263480e45e780220a6476e8ee30e623b2c3938e3900361d248cb44f7853200442f384f70c8708542288edb1d8e007c4fb4451842a0f9c008845089ef0a6410a8227042a0f9c3128701086209fc27b8a9d1ac21e9c01689128bcf3b7477185e706c241fc3d587af1dd240947f3822d0e96215410645e79dba3b8c1b0907f232e190c3508e3887d71c348fd85c108620d8413a82ae85eb3a5474e8e9f06c20d2c8fd907f1d423a8c1f3867b083625a20c7c0c7031e150404386ad1d4a179c7758eb505320bd41ae8ecf06df0f9c0088a9b11550cce0028912831f031c14c8087031e3a947618ee106c210ac77582f587ce3ad42cd8eed045a085448e911d15721f1400989131d9d063e0638299031e3a9c75d836108560bc475f8e97042a4474116859b1d810bc600f801b1d6e066c718418f818e021c0c782f11d523ab42158eb106c23a54008859b1d66105c19942f1818e063c14c808707d6179c2ed82990b760dbc7638edd07ce007c63b8c730022085455c899b223a07740ed82290c4a1c0417a84850d8a09fc54b82f10f990bd610a83e70022246c88d88f508260bd483c436f8b760044466864307ce085431284f706de1c044a346439d963ba420b822d0c073f4c58e87af0da62d322f3c5b90c1610ac38682af063e288416f84bd897a02521f5ce9d1d320d842158ea10b363a8c20b85e1045a211c404418f8532021c0c7801106ba0d441f58ead1d620f9c10a8451950e46d41b743eb86ba0d44008859b07d6114476f8215045a40c488e87c50026244a228c0110e0e3f443a782a10e990e66016882707310fae1ae859b1dba3ba40cd822d07d5063e1ae8e951d3a23b40cd8ea11c5e166c751822d228e1ebc8c7848c818f031c0c78ecf1d4a3ad476184511dce077c008801f04f209fc7ff44519d4a007c008827904fa09fc172851b0cbe3baa0c7c0c7010e063c74a85e706c23a9c22891fb1d61179e3568eac831f1ab40c7459f87c6248228dc60b050a29d425ec69d044228f20c7c18f1d7615bc0e5418f810e063c2cf851b0ac23b1c76d8edd03be0e8c25e4561802209e413e827f050a0c8c2d082150ac23b2c3228ee28a3747ec01d8361090a3b1c76d92110a35167e74e8e9f1d32007c1d1856f1d420f9c0d9c36103660d2c83f8ea28adf0d848fd418f831e3aec21581cb9d7e3a5c10a8323129a204a0c7c087031e072a1dac215157108ce1f18232831f00441da818f06c209e413e8edd04fe0b5c3e7418f876a00440c784fb842a0c8e13c827d04fe20c20c7c59b1dba3b2c1918ee904f209f44b780c5045a105c13f828b05ae063c0b2905715de2a5c241848107c638e410784fb00f2030446a43b586a209e413e82e5007629d4359869d03fa0ed20e5ce9d1d3210ac00f8ea107ce0d8413e859b031e3a8c24184b3114d031e1ae81cb018e1ab47528eb51d863b9c0ef827d05ae1f042a4d1fb1dd513fe0098904818f072c0638ea51d6a3b0c7708ee703be004413c86a104fe38f423ac01b1ffd031e0638ea71d760d7413e86a105ae38c414f81bf06d33fe46ad40c78396021c12780c706d23ac4756845187ce09e413f821509ed0da600883691db63b740ef87e70f810da613c827d0d4209fc16b8a97042a3b8c4388e38818f3a5474e835d04fa1a8416b8e2f00360d2c4a6907f1ba63a8c00780c6849f0d748fd41cb86ba021c1a8859b03961ab47768c8719163a9475a8ec31dd6085412783e7206211d483741cb86ba166c1a8808705aa10440e58ec11d463ba40088333950e17820e5c1cb1d863a5c7538ebf1d760854116819b206238c438187be83970b54208808706663a9475a8eeb042a08b40e5433385aa104419984510bc220244088fd90e9e0da4116902d123a12365018d5688a33ac47508edd045a00440cd83eb927e38e2199c3330bc21b5440488510c9e08b41b4ce9500222a1a199ceb11dba0a7c0cd8e38864725346ee42f9805e190a147d0b110dd09be0fa83bb0b8908ce1078356840329d413d41fb8522038a0f5c421046205f20f4c0bf03fa01220e6c96b0f6209bc1628200820304741584087810e1ab476c40bb82220cca053c5c9051e424c13d86f10861021e01b80871db23a6c76880a708fe12140fd8ec50e3a45842498dd91d72003405d82ad054a17d471a801d099244d41ce83a31da621042e881f5039a0a8a05dc0251da2029c8b08eb908fe12140fd8ec50c0e09e413e86211da609fc14285d50746010476b8b4103b21fa40e88feb0be60fac17c8d5e810f3a6c7558ed91da2029c23f848503f63b148b08eb9010e3b4c0ef83a314ae2d02043ced1014e458475c801103f63b1400f8101010e07640ff81fd0f2a09fc13c827b063e42e404a408782023b4405391611d72004438e847f092612140fd8ec5003e07a471a868f099244d4043839d1abe014405d89a683d307a40118ed1014e11fc249804d0182269a0f4ced1014e11fc24983c7134d) (q (ReplayFast.packedGroup 6 0x15c405485cd07863bb4222c6ad1dbd0f0e2e8838d010e0f0c008801f088a3b84116836f1dd624c415744458786007c14ec417045a0a7430143c38b9e3b3c1a5c6ad1d8d0bc60e18972853b1b5c36a83c28387021c05485cd0b9e190c1258645053a00440e182f10b9a17441a58eb30c56291c6b3434b869610a2178c5cd0ba209142e785b11d523b3c7198d5d1d9a197c49a822b053e1074575870d0f69070e04380a90c860a742e785cd0496070a14ec5cd0b9e17447538ec11d6e356c17884448387039c32285cd0ba2004432d825100220634122846f0f9a114420b8d651d6226847758a470e92070c4fe829d0b0d196e00885cf04a2197a322c5cd0b9e174474a8e991d46355c00f84458dba1d243fd84448c874194054425192de17342d8803b0e1a121424988d50b221a6c128862f94ce143c31744af8992232a1bdc5c7095e0f041bd839d0c330f8c1c943738b8e0dca25ec6910c6505b61d88496815305b4054802d010e28cc25e9153187e1d2c3568ea51d9e38f47768ddf001a03aa0b6c0a9005a021c25e8619146605b474e8ee11c6e454c61f8edf0e96105c6ed800d15dd05b651985c7187e12748b090a30a4a1bb40b684e28c3312f405483111d8d12f632180a885830f9c45540a981520b0425e8541002200b404386190d5a3bac1f38a331c7a130c50e88cb1dce35a4147863f805608d48a64619810e1ab43058011146638f4261801d0e9a407c3fd820f10e63f5c7738eed0c031a4451e42c1815212f416086ad1d9d15be0fa82a307760b542dd865d0c010b06054802d010e280435682c08a87083c7f044bd91f202a224dc25d0fd6202c8e14445a2d63f5a214c417073329ac8b58fe88697007400c8d40817b45ac1eb40a9805a021c05480bd1d763a7476d8ee106963b1c1d183991dba0f9c12e87e91fd628cc0eb8e36873300441cc8a331c6d0e661d184c9003a11b489a434b849e07c476e431b818218fa05ec0a9005a021c05e8ea51d863b9c2b78eeb07ce0b04767868504ba35a482e802b0f350b2628f849a8367005439140bd8ade02a405e41478cbe00443e6841708a23b8c71c801d0f8102f6043802d146602f40a381b31d7e38c475b8215003a1c9437341b3851e28cc043865f03660c6c1a5802b05910d2e1d1801108a203746b2431b88a21b02164c23503a6014c2f141b386c241fc2db87dd0f99051e74b8e9f1d323a8471783a307ce00740d940bd80660b6431084cf0696051c75e8ebf042a25bc14780bd1ab61434760818988520c6a0a3c2d9099e13544b7828f0312025c0f78146840b0a4425082c883130d8483f87cd0b6e0044019862105b2133c26a864512de128404b828f068e059405e81f10312359400a841d11ce2b0c10780c1040902f626a84cf012e00cc4af8235017a150a1a5c2d9099e13541b08e9706963a842db864512de121425080971ba60edc00786cd0822246a1c5c70f012908f620b8aee83e300cc48f41cb88ca1112054c1f1073200b404380a91d763b1c00881cb1dba0f9c1c584110832105c6b08edf0fca08f430781d90ce2085433c861e87170f9c15182250b29072e1a882af0c32182c1c582df054a12f2054c087085602a476184511dd502a6215836114ba16ec466802d010e1f9c75f8ec11d6e0be40e58e310992196c00e87f5202e3f9c8c7850f123a356c54f8483044a00ac02980a88fcf16ec466842b010e1f34043842b06c2297401687dd80220be432f841708a22bbc71c47cd88a23ba20f8c02d00660e640438a0103e23aec48f8edc858300cc761891f1dd507c6016819d858216ec85882d9033a25bc26a86cd012e118c3ee81f110dd0e6674e8ea51d2e021c2158ea107ce0d84016808714ba166c75182f91c5e0e6474c84c9003a229a1ccc96f005a42c41b0859b1d4616ec04382d9033a0e6426a86cd1aae1114208822f08c6415c3ee82d703e208023e0c3a3070a2da43fa84851016449c240474b8b8e12bc148919321391d2620c87318e2a0f5a381c21508911bce8b58842897f0b5c25f46e79026407a32fc4511d9515ee812874a89ff3fe46b144fd929a427414c82d710c911260ef822d20621efc3de8fd9204a112490e44db88e6219a1dac03b14ae2eda0e1c36123861c547fc8d64805b070c016838d91fe3ab2016c3110059073681a898f1692024427e84da8123073404842958b8e12bc15e8291071a0a543734091931e2d242bd8090808f0d6c02341c3805a13fc1da81c30cbe3b9a362c9f705320c8a32fc1df06b6171c8a991fb1dda3bac33d822d042a247449287bf07c620e44a2837683871ab41da84ff005a0d6c8fd865f0622190c76d8ec703be007c0e1465f86223b72322c48108fe1bb44ae4643833e30fa1dac4ff005a021c1da86431dd6454c776821507be1d4c76783e315710ed601684ff0d5a021c18883df0ea63b1c1f186431dba454c1da8ede8387454c76f822d03863f6c48e464386b60d422b6c48108fe152628784b3202d0eb624e83ad033113fe0168ea506221ab474e44f7844a1a8c1ce82ec87d70a644a6439b841e0cce2e2890f06ad0bd61f3804285df0ccc289418f882e29220c4c6a108a238e2016c2f51d8600b42b640c784fe286a016c2f51d4e063c0638e971d7a0a641f58ebf042a25bc0168eb7003e21944fb82d7213a204a016c299044e) (ReplayFast.packedGroup 6 0x4480f44d3804e134c090895a898b1004486406d84ee01b212dc22b123a48743ed41cf8d5a36f2036c4b700da073c00885730002096c2f284279b1a3d9c7b482bb83be196212dc05706be40d421340d787f60dd402b82bb00ea035c12d8050884f015c1f48aff1b1a3d9c730841104561e4490e41cf896e109c03684c50b0a417c3e287b30f4e1bd46d081cf1b3d16161af91fa8ae70d7c4f9414587f6231c52c85bd028a0dda262c0130ea1109e1af861300da29721a0c5cd1f51051e43d805080db01b4309835f00ae051c008817b206a3fe47308d8d1eda096626288f0828f12dc0368341084e051c3a8825900261cf47ec90f71f4e275c6d0450383be1fb2213c5cd07e71ab47d4434180da24ec12cc05706be40d449b417b82f6063e2d5885d07f6231c0a28a5882f7015c2d5885d2082231c0bd858480db09dc036414788020da457f406d837201b402b85ab0c2609647b28011028e0f740c78f9706d23e6410a83410892367421a8f9a831f015c309814707ba07842d582591eca00442e68f9d07e63e6a0a3c35f08023e640a38f9703be063a0a3c5ab04b23d94008805706be17347ce8f9b206a39c414f8345028d0fce208805706be40d4738801b14c60a7c6ce80b50042109c37283c90a062834823896286d31c344868a670436195a13bc0270ea101b61af861314ba01b40dc82771f2e0d7c224821523f63e6213bc61306be16dc02b82be80db184c1af8a5d00d9070e10a879880db01b40e182e107e606e46da801706be08ac90e87af1fce24748fd8fc2838701b40dc835f03be47ec7cc818f8cb2051e7fc8d9c80db01b40dc8f9680db06ec17083f31f7e36ec3508e8d0eb605a42598fc900da23ca043c079038602a40438147031e0da43568ea504ee141e77685d51d6909de3568277001a141a28ec40b1219141e00f8ee703be111639e8fff1fb20a5613f8b2d0e3509de3568ee71bbe077c14a894d1d860a6400889cb08e609da1b4c18f1d3a161c77085b30b560da46ed800d088a15220c7c6030d5a3bb42e98ece828f01e40e180a9010e051c0c786ad0ae63a9420b8507001a1ab420b8eb51662179c71e82ad0a3a1632283c6ad1dce3ad46ef8295213a2534761850700221b2a2f3c417069515ce05481c3028e18f41be81bb0bb1063e20b85b10b563a740c78ead1dc20da46ed800d051e2bbc71b82ad0646083c10a8edd147a09a4138862686d30a543218eba831f3b6c0c78ebb003e105c11687030892085c76e820f0cf2102c31a4147838602a42f386ad028e3b3c2eb8eb4828f3b9c75281bb0c7a16ac2ec83691bbe15cc0a34369929a0a44218870d06d1179e03c80a90bce01e40e1865b1d760a546ed8e9d1db61914054465b80f2021c05485ab03863a743218ddb1db619162d985730a91190e4a6829108621c0438686251db9180e76f85d31d8d179e75685d71d8d161e75685d51dbd158600688ca8a9b102c07d45499ff23582246c0270102450c1d984910faa012c18690f1136511de25991608787128401d43ada0a640ca1b4c7031dd505965db803a828f280c6b44079875a0f0c0e180a9010e051c24685b308ee15242ea8311051e25bc760802503de105c1a3837d06d2006428880bf0ada0dec75f804d0a06059410d854d00f111de2d981df08ee0da6188836888ef10643a4822b0a1e45a40be4147878600441d6837d038602a42d885ab010e11dc1d184510ac215ec75885d50f9a051c20b849b055a1f041f183230032083c43c457b92de1c3401d84851432124c35f827f0abe083c4868a3d08d215c60bc8097143e269a2b0c3a306fa077c1da8a571dd615845a08299090a293c4e544778b563b9c2288ee30e1a00ec50c84930d7e0a1423b8eaf0baa42c43d4822113f2243427fc525062d11de00885b309fe111600f84190dba1fec52386d707110eb61e181c3015216cc2d88087075a111475485d521623b343d484770cbe1c344fc86f90bce143c16b83b8888b111423bc3111d6d11162d985ab0cbe3b24386803b1432179c35f8017045609fc23b921c875b0f0c0e180a90b6216ac04385d70ba60eb4222854986223a9a222c4511d623acc1c6822f140635621d6c0870152174c1e181c30b6216ac222848d075a3b041168703071a3afa246c3111d79111604380a9038611141e144778af61eaa222c5d30b6216ac22281df08be1f340088451140610e46b2445f8b6216ac386803b090a286435f827f0f6a279413e83e305ca2434533826d14e911167728451045a0e34771441b88be06621e1c1c31d3e02a404383c31d2a175c2ea90b11d323a8c3d4841b06223a5a20dc417074611144fc803b0a1e12140a443c38622070c74f808701520f0c74c801f0b6616ac74b83a3083611163648ea088371c343558dd3001e1f0420c896887873a7c2d885ab0ba63a8c116838d1d4219ec1e183e307ce238474b43c3883612321c6c0270e1a00ec50c84930d7e1ed413e82d705ca08343d487c513f22bc4287890102f20f5c1db841107290dee27685490e390a763fc8af1017a3f5a0e1c3c3015217441c68087015217342e783c312e6070c14e8eed1d9e3b8420b801f088a0dec6ef4445803e105c006834b9fd211dc535429d815217341e1834b088a007c14e8086869702a42e7834b07870c440e142f1893a15b20e1c1c305e2)))) (q (q (ReplayFast.packedGroup 6 0x6e402d40df9bc6003c77e4061802e0f8202dc13500c2037c198805b1d3904d603080df026a017474e406b8b363c72030c06100b601844f6806b01be018403d835f0a91018602b82eb00d6037c030805d1ac10186030805d0c263aec4a481451dba0aec76d406180ba015c30982771d8e0044115801706be24bc0b8874100c23b7c7f38edb00ce247476e425b80b6017206fc0df00b6017406fc3ab11f223f425b83ab01be00442a040df87560c5400f80df1ab61cf482f822b0d5205c43e281df1d82247475e8ebf0b9a2bfc34885b9082226d206fc3ab062a0d7c1f480df1ace1dbc6a0859b1ac60e8c0ef803f1ad1037e00f80570c260d7c0dd822b125e1dec03087b30f8a448448e825b0ede0fac06f8ee287d70d7c3c7862a87d323dc0b8c799084208540b8431583c209dc6ae4171845a005c3cc83e9125e1aa439e8439068a084c18a885903ba413455581710119026e261844280b714c4308805b06be0ba404d90f487c310848ad85b6829f07f43d8405d80ba14c4308861307c20ba40a7857d0dfd053e88582e920ee053a1f4c01704561d721f0c05d0a620d7c88582e915190eae2378331896e04d2190d05f0f66070e11684bf18cd063e3568e4e826b01ac30981c3026a0cc46b98321031e35b2190c06b1aea007c1be80570c260d7c1b190351a861a1c26188730fe21fdc3fc8c390eee18d44a682911af20a6407b811101c612142538a8506420f8c52c433180ae01ac309835f06620eac78088c7082208ac2db875f0af212e21d5c06b0c261ab40c78f04866304d40e1806b06623c641d1805706be40d472386751e3d0cc63b7806b04560cc426188f1038e0a6413e82d71e461f1c439433180d61f64007894b1b8904d60e1801f00d6184c1af8145026a35b42cd8d790c6a115482f800f052234ba09ac613028a176c0e1806b06be04d478082fb0b363c0a09ac1c3003e015c035861306be0cc411587d9001e40d46f38e4713fe05a41ff8f1d00ce16dc3af878b0af2022420880ab07c2143c1908135024a0f240a8805100e207f411143318ede0eac035835f0b760df43c78e4d1e520cc447843ab80d610841ff86350ff2198c3b78e4e838701ac0e182771add070e03583ab038609dc78441c380d607840e182770c26063c77e41c3801e09dc02b806b06be378c81a8e4302d2070c3d9877922923c3a0c7c18f0bc90eae02b806b0c260eac78482bf06e10eae03585bb0c260dc435843698966059c17b41cd812207341ce829905d90bee115801f084218d43fc875f0cc60e241c2808d011e12d422d83ab0ffa221c17d864f0dba21621a7c6ad1e51078600b887e838708ac0dd912105323c3c0e691471c85035e53a8695147901ae25b806a80db0f2409280da80d70fa40e1806b00da06ec09481b908020da407380d71ef236448b181df02ee1ecc3d7875f1fce15e448e841115fe3dea06bc0570c260fec463834f14b207843718527077e025c23280d686d306e402b848f06d20d3c1f58215149a0fda200c06b0372070c02b806d003e184c008840120be2a6c3d980611b62275c7e04401802206e402b861308010fa6036806b038611c402b86130372111c0068d371bfe08ac1f4876f118e38846e684110b1d111e03581b900da070c23886130b0e180c2238d908c07007c82f87b30c2624ac1158411243a231c7bc4587837201b403581c307ee007c354848f83be1dbc74144718022015c00f8613037211c482f8a9b0f8a01846d8822b125624742088aff1f7911c600880570803007c3b78e83153601820e1c06b00ae01b4309835f028a070c0dc8d91206a399430183ff845618d4210875f0af1070e03581c300d90fde3b78d4c87d71dbc74243dd803e417c31a43698ede39920e1c35f0b36070a0fdc3e3091d070e0e1801103721f6449d8db483871dbc008835f0b3606e46a686571d0d03961ce820f204e283206fc40115fe0da48fd409d890a11c4072406b80ae01ac1af8ff680d723f40e1806d00d6191404e81c300ae01b41af865b003e1cf47ec861300ae1d3435680611b7a0fac890409d838601b42c3806b8d5a01ac008801f013a1d3c3b08d9902d208ac047891d08222bfc7c4409d80ae130c30987fb103a1ad420883dd07c20ffc1fb850f0a4e025c0fd847880d7130c02b801f0c261d34346905f14d620741ce87a708220f741f083ff07ee143c293809708f2121409280e301be09fc035809c8b0f161c322c0110d5a1dbc7364587803e417c356863500ae0d7c2cd90351d2507ee242812503f5070e47e81c2888f05ec61f44339f12166c4c58884838712dc03686130d5a10cc0e18446886710cc03686ad00ae0d7c322800d0b0e196e32d84451b25196e00f877b0f6608ac90e90351ccd161e0068489003e1d343f78b4107461cf482f8dbd1fb2161a219c61300da1ab4219865b038700342618057003e1d343fd881d0d6a104457f83e10a1e11e42448d9903863e2232dc06d088f1ab400f8d3f1102381a219c06d0c8a1ab402b835f086640d47364433803e00343a687ef00ae184c1af848915fa0f8c52c83dd0a4e166c1be8129088e119421946578ef618d2322c6ad00ae0d7c81a8dd08c870e7434646358f8a1ecc1168fd520fa3f4a301c59b1ef911160ef801f0889031e14c80c68b6f1ecc2c3c7c50de91616264889e8ae7) (ReplayFast.packedGroup 6 0xf40c6805b06ea01a4048c0170a060ad2034c37d06c206ec17b9035131e1d942598091053201a21bac37d0eb10c2e044803d00b60784008800d06160c3400b8dfd1c2e08ac90e87b30f5e1fe47f387851c32100c90b839d12a20dd41c3430b801a0044186830a86eb12cc4d3430d838e16dc28787f91152120a185cdfd0b7a0c3c4668dcb07fe386a168c7f90c590ad673d85851f6907ae20c8017073106c620c839881130784044803d0362252c0f54259893e106a0f5c027037607ac040848d0c3a04bc34782d1061907ae006801100b638046fe81df04561964701860b0b82113c1c641b1804e06ec126819b11da0eec16a841103620a442d641b1801a00446e3859d1c0502260f0800d002200f4094805b03d60e2404482b50362096424f82c920ea14941df837507c6143c38a83d4856b0f0c2134089802e38346fd891103be08ac2db8a4d056a1d7c107860b0b86102c04480ab06150e2646483111bf507ae094818d06c206ec0f583891416398411581690722019c7b4891d0f7e3f644eb8f6c87233d8c12582451ed610744fe43899bf638246e4822b0b7a1f444668e0f1c2210742c741eb83d637ec187c753078a0e44204840511a9061e0138186857b009c15e42fb825e29520c3c70509b2047417d8525030d0af615e8a5485f7136417b42bd8c3a04bc26a896c8577319c0988fe8840f0b241b090350ace23541e380c112d507b620e8a6283d70b24011811d0ed6081c17b403d83da00f40f5800d1a6e00440c88d9083d700f40f6800d00221a0c0e6c19111c5069680883d483230af43a5894d078217bc61f4177882e10e431a411b95e218d201ec05b03da00f40e6811b001a00040f581770456071c28b8515032238920bbc03d039a016c0f6811b03d608ac0e381770456106400087f90ebe210c04781310dae06fa0c8c19102ef1ecc3e281a502ed064620c87f90ebe2bc4421862d0af2023c02184b308a613ac0b38191099a0bdc62841a5834a082214dc8450b6d07ae00680011c2a08ac0f58faf0c1e03247d5921d0f5e3f9c48e89591f5907ae115800d1c2a000421081eb07fe18d425984011cf1073601e81ed0236252c0068e0b07be0c3c70f82bb1c41046e0068011129637fa01ec1ed007a046c28c81c7883208ac23841398af2423c35a411b80b607b401e846505f61ab4006822b0712183c0648e1d039a08ac00680011a1e3a047da8169038e0a6c0ef921d053205f43d9827d083e1fe43af87790f160b5c1c3808901ea04cc09c853b0235073630780c903990e2600684b30986387474081e90c1e000409482f7169204747da81670b020ca4329921d0dfe1ecc16b82750f1624b20e6c35b06fa06ec0e6903485f707b401e86ad00b60df412581bb048a0bec7dd81eb800210840f583890877069421d42fb80b63eec210822b002200042db845505f61fe410b83850bba11cc58686b3160911c64bf83d7034a20247ec817688cb119420c85190e6111960068011129637f222ec35d0c1e283a22dc6ad1f290c3e1d99216856b383415d8e0e84b33e3c15d8f9082df1d4c7b5403d83da00f40b7860f04b20ad4356830f0ba630fa21ccaf1137d0c3e7d382bb1f450ad600680110d5a252c7034259801a09648f085d30d5a05c47094259801a004435681711c0d05be30780c9001a00443cb8f6d1bf607a412c8e60807b10e428c803d02de0034008830f0b6e2bc41eb83d508220f8c15a81df0cb21ab47e5430f8d5a22144ac8e2c856b3e8415a8f8282df00440b782b9045608544bf84110d5a0b547d442b99f0e0f7c7d2416f82321f447b5403d8a32000415c8231083a0c3c404816902de41347ec8851011a47fc816864b08ba07740ed80b30d5a00f43b1443980b6252c21c44479f220f7c7b94439801a23a21f0c1190fa23d8a12fc41107ce16520f6c1ed07c2097c00f85031b620f746da860f203e083c10a86011b6510960489034852b077c3d387b3052a06b2200c75f0fa60bda1fdc60f01910fde1558094873707641cd41ed84be016c1f081ed0d5a11146de43eba1ee36fa0f6c01f028a417c3d98a9b1022146435681ed1b820b044df8d99082e0d6c2de878f1b8507b654d8811003e06ec0e183d707aa370c20883e306f20cbc0f6835687d343dc6d543e18fb2097a169c6ad1f75035e30580d6854311cc5a0425f85a6016c0f08da71b3a0a846d881df04be36cc10a8703035636d43d385d314aa1b1400983ab9226171c341425f85a6016c0f08d9d054236c40ef812900761704157870d089e286416b8db50d7e3f5413f825f0f790a866d381191b6608542e7901f00260f7c6c889130f4e1f14150437185aa15542128577039507a608e80230ed607a432442d380b607841698371028a216c1d588a30d5a1a0c2e38a551b7a1c0c6e143ab914622441f38807102214e4812874f05410dc616981e100b6051442d83df06ba14640dd859b06e236540c582150ac625fa1b8c35d0b36173c3568371002637044898dc30f8a262a1b8c5190ac63fa2169c1e106e20b4c42d83ab0816170c3058a5501f50eae30d85190076113c242900f0d5a0f8c6de8dc3121a083c22442d383c20b4a1b8c11910b50cc62dc837085a7016c0a242cf8b8a0b4c1674315823205c64a682910b821c34218411986ba04620a2c6ad1b5d04d60ef881e80b7)) (q (ReplayFast.packedGroup 6 0xba4885800d0022068c1ad81031a72455c35d8aa1039d040e1ad910b05320ba42de878f1892040c00680011a7a08b43e8911d042a34ea0e3c2e92216076c69a41a385d2442c6c981dd1a6500e602d803d010e2224885829904fe29bc17480d3001a0044000803903be07143d987ab0ff240945c4820f035205ac1ad81a3038e312408180551c422a842898dcf1c1e106435a41c795e20b6a0d1c05b0a3a08ca0b5d10b053207143d98af105d205ac84e82db1c0505ae444910b058605ac6fe41038206455a0b5c05513fe056c51f831d017e025201cc05b007a021c885829905d2034c0b581a3038e00e40068227042a42747134039a2160a64113820f00aa312490b840b007201d20e3c00d0022380402a851322ae3d9c28781c68347016c01e808701a605ac88582990022068c115820706b616f43c7830b0b7a16dc5788845057201a41f18752840f442c14c82e904560c2c0068011213a380a0b5d10b053200340088001040e05ac115823306170854255423385d2442c70c81db1ee5081e174910b1ee2385c0edd1571892040e35d8529020505ae115860b0c2a442c14c82e907c23f4c3d987af0ebe3f9c42981db02d603246fe81dda2ae07a435d81cf8a5241da0b5c7d11ee9034e0b581dd00b600f404381bb1112442c537827f053208cc0e781df143606b4009801f0f461e9c7ec81c101a6081c6d98d9d0c5236d452a85d31226171c8b1420780b600f40438a6f0d5a081c50a8dc11b4a29542e983aa839f073c6d842f78c16243451e83e30cf21eda16dca9121422432065c60b0e1a2a444868a3d0df211a406541dd82d6016c01e8087037622248858a6f04fe0a6411981dd1b62077c50d81ad003e1e8c6ce8fd9038218a42278db483bb05ac119805b007a021c8858299111209fc0ee82db1436007c356844f1b490b6e0e78233807a016c043883f2215082620c86910b9a16e411589b50f7e2024104823307a50946548811713f108a633c8aaa82d705ac02d803d010e22241748a6f04fe07840d182290c1e032412882db1b66364410a83e70c4a1d0c0d742db91461ab41b78d9884a308a430781e100b600f40438a6f04a21e5c6ce42518c1e03242e6805b007a021c444827f11461ab410a8d991b4a06bc1f387a7004e2412114c05b007a021c0f0888904fe29bc11482511b6a36cc116888284a3007c02d803d010e442c14c888904fe0fac20b822d11062c742608dc08453078402d803d010e29bc11482071b6908a60f0805b007a021c50a8207911209fc116888323e636820d1c05b007a021c174910b034622220eec03d00b6021c88582e90c161c348bd41a38c16146c386832b0df105ae02d803d010e29bc02d80d3034605aa0edc421121644fc555808d0c9e0c4c1098bd70c6e0b6a0d1c05b007a021c8858299003e26aa0b5c05b007a021c0b58d9b11120d7408c827f1b5608540d787a51fce40c42cd8dac82d716ec02d803d010e05ac7c6910b0232295414c8fad1f5e40b47ed878482d7016c0b582d314aa116a0b5c05b007a021c885815385320d12070c417137d034e0a28da68113423c2bc4069883a0f4a01ec03d056a01a401e82f700d20944044801f007a016c0d182070a060c2c6a78391003e140c3918db9085236ec3078c051802000c81b873d0eea1d343fd905f0f661704386803b1b7a15ec2428a1901c21ffc14f83a109920e7c35f81dd03b6105407c827f02d6054c06941a380b600f4034808904a20c3400f8429071200f4044801f0e46000c81b874d0ff6417c3d9842900d20d842cd8d531a7a303c6058dbf1b8600ec07087ff228e0e8424281dd03b610542098229203e054c0d1430d803e0c32128c03d056a00f4034825105ef004400682f684a3016c01e80690112007c128830f0a0610a46dd837507230c446c943758e4636e4307896f0b8200ec3868485092645b446a83e307790c3e69a8da9001a140a128c089003e01a401e837504a20044006830f1a650946214825107130d842cd83111b2d094639183610b3636fc128842a86eb016c0348d35001a022400f803d061b0d8482f87b307d2070c0338dac861734b40488d3881130224006801100d200f415a82f7862234ca15ac4ed0e3a081484e829109e5081e2ba85031b51024600d850281130224188803c81130244034803d037602246c682071b26140c00d8d470d421c9c2d885d31b2e062c381838d1b29081e476819b1b2a351c0f5c01b21ed02260488069007a07ac228812912de081c15e82b51b7236fc0ef822d127602246a882990e0a13640e0850f0a4a1ecc269809715e20edc1eb841112850ad61b0860b23f617041c6845f045a19f2103c96f08a20d840dd8d9f1b421c3401d91fb0a06124c00d8d4911aa1764349840714cd07ae0488069007a11441b0859b03d623b40cd8d51127636fa0f5c3610b3636846d1842b04a224ec6a4409180d200f402d8d9b0622016c034803d1b1e02446d481df0a0615d435085d31b5a112422f82151b550246476819b0aea0fa2044c27904fa09fc16b81ad20720832034c089007a0c2c034830d00d2004401e805b01220c4411580171ee248743d78fe70f0a0f0c7b9409186c2282c1038e6307fe3dd40338f73042a089c14f8f7680d300f40f5803d05920d8402d81bb00d241d45058525077e109404840698252) (q (ReplayFast.packedGroup 6 0x417c87b86351ef63df434885b90c160abc01d870d147a0b9416f8631059e15441e482d5096106f602d806d008a00e40de81c703d6008400f859b0012407c10789e9016a0f8c038915d158627fc119837f02e907ae00f905f21ee18d47e141c7803e16e4157870d03260b9416f869d038729d404a8a2104f106f67b7801f20be43dc31a8fad1f5e16e4348819283471d343f78ffd07363ffa0c9c60b00761c3424288210c61011601c8a03008905be37b81170df90116022806d1eca039681f8038808b0114064ca0300710116064806d007205bc81f860f0c7a039400d80210bb601ec6778ceb1ce208cc0298ff9016a2d6c0228071041e064c40887ef109a071c7cc83e70c4a15642f0862309e20f54380853f089a02bc28786f709961e7c44a41939fa21d3c0de416f807201b406480e5003640fc01c802100da06ec7cd8e71045a08cc02980b500e2083c19182ab054e08841218f9904be4062038c07112ea199a072c0e5207e1d343f788110c1e176c87b901f12663e6410786910d860ccc319823f047207fc1c540e5a07e417c3d981c31f35032601c8a0300b600e4036903f1f1902761ad8ff680db00e404e892302de0324008805b010e00e40c981770346016c04381770a320df44ff846f0bb601ec010823300da3fe405a80e509c222cc26188d7112a02bc46c86990d2e088c4f4854b081d039630780e5038b13042618e6c834727fc0108233038a39aa0c9c9ff0022008411981c51cc503962d985db0c2a1a4407281930db505be01c8a031246004436340e5912a2c8446c40c9801a004402d808700720394501816502ee05bc30780c882df248c7024165924637ea064c0c9113503964918dfc813b016c043803901ca02740b2816f0346183c06481eb0026007c00d898105a507ae30780c903d5068e0dd82b90026007c00d82330346248c73042b9a0be43dc29c87b307c6070c18c416f80b600e404380e5013a0594305811902de019c15c80c9000e007c00d82d3846639820b7c05b0072021c072809d02ca05bc009801f061a08cc01c416f8b72046428c80c520be1d047f485390f661e1c1f181c3130a05bc356841506260b4c1bb86431d250b4e6708e6b0d1a130c33986ae82df248c7b5416582de183c064816505da004c00d82331cc505960b7860f019227fc348806702ca001c00f82331cc61a344b0839d08220de419786a282df0b4c176801f02dd0b4e0b2801f20be18d4169416586260c2a04ec05b010e00e40dd809d02ca0c3c28c8741203e14e43c3820f07c6208c3c7800913c2427216ac94d213a1c3451e831f1442088215cc51920be3fa429c87c508220f8c15c416580b6021c01c809d020606ec0b282d5061f006c18781a3020624da187c01304650b5682f90f70f66070c5018fa4820714640814165823202740b28313061d059680f859f0a7102760b2801f1536207c82f90f70fde076431a8341013a008411982d51cf902763a0878706661714107839d1ffa219c1b6827f0b1202721a0c021046639fc16ac68d073a28320b2c16502de183c18982d5003626047374313805208ca16ad0f70f2e3e420b7c1bb0626004c00d8233034639ba0b2c11902de3e4c0338007046639bc00d873d0e9a3f643f78165073a17140ec90011f2908ce08e876b0c9207f405c804882df24ec0f48e6e81cb016c04380e5046605bc00f86ad02ee43dc29c83e305aa0c6430780c91f110c663a98f8685ab007c29c83e30a323fa4208905f0f8a05dc35682b90ea63e2a15cc3790a860d5a0b7c23300b6021c0728039057205ba0f5d0f70a4505be186816f0c1e03244c0893703d63da20b7c51902de0f7c16a84110d5a3fa400d8e6c82df05bc187c01b126d0c3608c8937003624ec356816f0682011c7b642b98466039415c803900b6021c21b851908de1b1c1ae82d508221ab41eb8fef08650ae608c82b90b9a011c36342b982320fcc02d80870072146415c87c515e2177c1f1803b090a089a15ccfd520620b5c107827d1516014c05a870f0ccd05be82f85390f660f8c0e1816e8467039402d82b9061e007c11982eda1ee0c34189423385da08ca187c30b061d0c4e82f90f70f66070c7db430f888e43dc00d8e6307be39ba185c60b02323d8c73780c912763e4a15cc0e500b600e415c801f20be18d487b805b05a60c2c186c60f01923dca185c05b05a60bb62e6804711590ae615c83df11590ae621b8f6284671ab4740893b1f75039602d80870072039428c82330207007c081853906ca136a119c519040e122480783e3044f014c05a8ff90b521694039855311a1081e50188c483bb407c450853881cb076c00f905f0c6a207c0ec803900b6039454d87ef003e01ec6178c2b141a0e74558886722ba0db42b2844b084612d4243881683b700e450181cf80b6116a0e3c03b0e1a1a44258840d0c61039624486eb20be45b43f787a707c62d0407289e8838b130c0bac0531fee16cc0108175016a253484e8299063e296c11284f705da18ec18c8ab28347253484e85bb0f2e0b943778a210561040e00f8a9b1fd220743f7847906fe2d02069c4c3119500f61be863d0842091412588bc8073034c00680110002016c01e80871112442c174827f053200e408181df038a1ecc3d58af1204a2e2410781a3038e06a484e82db1a75068e84e8d328207) (ReplayFast.packedGroup 6 0x314020805b01223eac00d8039153643dc4088fbd203e083c02980b500e20ba416d404581ee00a40228091024a00e2022c0f70052031401c80910022280c7fc835b1ec900a60728029018a010401c805b008a39e4741805300da0274732406d83be00441d1829520ba09741f383b51d090116014801f018a00e4064804500da04a4281800d086e05846ff4129808a01b400f813480db00e400f80c500823efc03684371ef2004402980b502c201c4081c20f203d011600f80c5082e040c0ef822d0b16011410b87b30f5e1cbc34087f915e2214c1c291c307ae193c1d385370aba1b4c68d84cc820703140208039003e10dc7bc801106410326062804100b63eac01c8029003e10dc09a8f6e8053039408180c9018a00e402d8e711f3600a4121808680530314020803900b604a40f584370052047405a876b01b60124324859909ca09ac21689e902e2103a094c1291f2e077c0dd8e0b001a014c21b80b500e2083c21782d704f609f416182ab064a088401a8a0d117222ec80c410380b6040c0438a6f00b6040c04380c5008200e411680591112442c13f829902ca077c38184490382083c3d59025035a19a4000800d013a05aa0b2d1f31f2d0496008800d056a280c0b2410381ca03dc062804100721c0c224820f019204a47cc8053016a05c403840f7807240fc01c8041018a280c7cb40f3a3f61c343498a66818f182c2a640c584be031400d8039018e077c08185030022003409284c302fa222488582e904fe0a648cb868908b21ecc3d5841508261de4578881b204a03dc07c80f302ce441428781a907aa11e429e83f1066e05ca0bec0c50206006c0638503001a004401c805b010e14643568053016a381c84e894d05ae0a6430b919702a214b43d941258036031c11385028207031406381250206016c008800d1bfa130c0ef80e7007206ec84e894d05ca0a6422c839d0562048c06d41258072016c09280110445049606281038122031e0638011040d031e0be8103008200e402d80c7010e222488582e910c209fc14c801b01ce1e540ec80210249031e261801b018e26ec357868d14d6255466c8811082a104c87b83f10bbd05f6081801b01ce010401c805b03ba05f4043888905d2218413f8021016a3ffc7fe81d9041e28fc33541dd8022280c7b3417d80360772081c01b01ce010401c805b1ee2004401081031112442c174886104fe0a643ca81d9024b02d484e866a82070044020805b003611bc87b81bd1f65031612f80c4818f004408140c5818a05f40928445018e004445940c7818a05f40928039018e1114006801f0d5a381c0b0c0b51ff2014c014811d01b61dac024839d0c9209ac272807508221862063c01f00b6004408180c6824b11bc020803900f6016c0928011001a399c70082b900520b540f5811d016a021c06d876b009205dc43585990c9209c42998897015e2372092c01f008200e402d82a11cce040c043888922160ba4430827f05321e540108ff9016a07643358a0d0092082c8ab886b024a0582150c0410542139a15cd10b00da0a647c28f83098205d2150c05b0072040c0438029003e0df402c888922160ba4430817f04fe0a641558b2521fe1e54294830503b2025443b80b900da283435b89e7087d031e0438889018e442a0bec0c5003e016c0be82b91cc600441d182950ff2417415083868573077c00f80410072016c0148445002200346fe8ff9016a047406d876b00920e7432484e508220b9c1c28b490ff60a641d6417d8082016c0be40c5818a097e1ad8ff90071031606282278072004412f41cf8bbe021a062c0c50072280c0e741db80b202720e7c937086e00e2062c2b903b6032401c81cf126e1224062805b05aa1ab480783e307ce02d44f48309044e3e9c10d910b05d221841fb42d58a1e146404382d385d22c920edc1db057300e412fca030d8d081e02084e683b7076c10380391406010401c802100a6002c2d786ad02e20a444a684311f4e1c043124207840e00e2111ca031ec505f63568fb4827b06f47cc40d1802200346fe4045845a105c0be4041808a29bc01c804500b2027401c80450082097c0068011000237fc068910b044604f414c8dc703b240cc26187b308b21de41ce85eb01ed0a761f187c284bf411402242439ce201b47cd423389660a640ba420b80b2056c4754175882e08b458e4041808a22241488039008a05d4020413d8042082a020c04511120a440208039008a088c444827f00422a4c501813d046639c2020c039008a088c444827f004201045498a03027a08cc73040d1940637ea020c039008a222413f802104861224549813d03b219a402087a7073a1dc406880da848700e40228223111209fc0108a93140604f46e4823383b211d2111d10b11120b0c010805902fe0aac41d8a93016a04f40e4809e84172a4c09ec0b52216222416182e90042016409e4175803e442c14c8889058609fc174802100b21e540ec8a93016a04f6506866b07920f1c0bf8b250d6e04f487f406da216222416182ab10750116022803900da40fc491800d002237fc0f489ff1cca280c7b28f7f099205d208dc11b2385011601c8923008907fe00f8417053a18d2022c0e5008907ae0298ff2838f008405a86e901b506f682f87c5055e00ec16b84850416167c8b6404580b601b402281bd003e))))) (q (q (q (ReplayFast.packedGroup 6 0x1e02002c751000a17ec77a4005800a0baa039c0ab00e504be1998f5282571cdc20e822f140e242a094c3e30e821e1c8438169130604cc1e78151104a022a085cf4d0d5a3d12084ca011f71029e01f80291e31024604880a681870d741a8812881330794100402d940600b2040c50f00e30944241405183ee06d2016c03702da00b201cc1290c1a0cc2016c277005a00e40288d710ba604ac77986a11c8a29bc03c8f1711e212cc3ef4051805a0144025812b0071014601680390ba61a84040812b00e200540148a5521ee240a01cc02d0072014478a8eff005a136416c8ef31ae229bc0c3818d1bca412c007815280a300e426c82d9005a01440148f4a80a300e426c82d9005a012c8f9803909b20b64016819b00523d1c018818d021229ec4d38727076e0e5408584110a223d2201cd1f3005a01e401c8f151ae23c5c72280511de608c40b48eff053e23cc1a284b3001e02646f240519dfe175c0d6800f1bca27fc16481dc80730144016804b00a200b40618011025e173c01480711e96005401c88e70da2083c16b8272825f0044016835d00e247ec01c40c380523cb2053c1f506e1014616c84cf056a0142040c2e1033a0342038ce450052395201cc04b00723d2c4778f488097360401c8d70805b00b404083b304b2029c02591430faa01c2025c027079a16ac097861d072e13540e5804a805b0ad401391ab027e00dc0c68027005a0f3404387e30052059449a81df037e1364350819b0e4e412c23f85b10ba61ae406141df836607b447881c109660bea09fc0270bae0b643108a332162133c15285f512ca04fc04a83070df60c6c0bc40d99cda004472740c19af600446cc4099804e144c23f8495134e0edc06085ad01b202620eec0270bae0b6431090b1099e135415286bd03e6025c1ac8a78837f06fc008800f1b8906ce0d980110f9505960b28d6c83833c0c0078de8837f39040068dc683671f24782419982ca35b40068d3282cb00440078d2e828735ac0088d7c814f174c053402d806e00b2085c60b11da1c340a180c38f6a10c2038c35d004e23844318063001500b60168029018629bc0c680711a8644cc26c86a10e4e0204382904b021211fc2d88d6d0a1e0b1c1558a7b090a269c80783e307ce061c060810b1aed01c60168029018601c449d8d7880e300b401485d30d42030c6a189bb089e35dc38380708187078401640a7804e0592016c0a705b2133c2eb86a1005a0664028c68f05b21354267828f12de07bc04b83b7018601420c5c2a5055204fc04a83070f69062613581d282570b64267828f12de0622088c095019f08dc35e40a7805a029c06780e70d421c9c04087050b62174c6be8f311e6a143c20e8737101221440c590d3071a077a067ca6f019e029c016812b02220772095c3111af9044624b81ea819f029c1ae85d320fe18f40168497038230d44478e511dde005487b40a7840a00b41e681bf0b5616c4103818d0366412c26c80310e0a0a9c23f81090a1e149428f85a1090a044453d8097056a029c03c83b7128610443b48463138609141eb8809100e214481b8c3915463d5c6fa8d871df23d7406783b915562d04117812b0bba28120d9c1bf0b6216ac102802d03661c3401d8a1909261afc3da827d05ae0b943d48a7513f2143c0bc869f14ce17fc07b41b3840a06fc2d88207005a06ca103c52f235e0ba4885880f0dfd06fe102802d06ba1a8453791fb036706cc72c8d451cba396c20e822f0cf620b20d9c1b3037e114438388c3006e35aa0d9cd5903663ac2102c96f057907c611787328333128438e84cf040a2534148899882cb03ec179812f02ca06620f5cea7127a3cd20efcf330102396a0eec16d1ca1070679a844f1e65050e26c8705209646bc2c081430df1067616482bc805b00dc0ce802c835b00cc16c8621096627120d5c2150f4e1f140d58c53123900b647683b1033600b47288e5b08a238fa016c8ed076206b41e683b10b9e23b4537802d08ba06fc2288d7d11de3cd20dfcf5d127a361a0d6cef91dde06cc6b5417d8bae07c20b9c7130ca905c613285e282d70d1c1ec416589220a320b0c5d703a904fe858866c826b1cb427c40918ba20242094c5d10add04961fc846a821f0d844ab40fb86c241fa07bc60b147903962a7813e8053068401440c98c1603ea048c26f0add01c68a98d6c808b1d343f7847306d900fe0148f1f008a3c740388d73083a08c40488001007e0d7402d85b70e621d7c578850f011a023c03480ab02ce0f8c0648e4700622a4c04383ed1faa06fc3df829910a2043c86982511e35032602d829f094a12ac4ce8086818b0ba405dc16721d5011601f8029008a02440078a03013b379c4a58d72812300a403881e11ae501c6501803e80db29d413c4045807e2954014882e807f00a478480451e020e8c036800f1bce00a4038801f005202d401081611c8e3c7c0eb803f0fee07643bb80bb009101c66b982d10b6d01b601480451e12007c78083a30006457461c83e706da11b478d404586c600a441780291e120d6c0148ff9053635ca020c8011e2100a6014804501ca00e403680c500220034048804100e2014c04e84fd02e23dea048c9231bfd01c64918f7880db031402080390122014c036809d1ef101b602080c5012201b401c805b003643dc80f8fbd041e02d451f81bc80db) (ReplayFast.packedGroup 6 0x7b4147823513e21ab40fb8059040a3f2c7dc80eb1d2101668f2805903650816147806923ca43dc00e8e931d023a3c73681ff87ce126a0fbc2ad10bd06a610a91790351016602c8a5a83db07b435841f58c1e0a3c2e0870d0d2a13720f6c005018b175406241df80762434242829c839317548a941258bc22bc43cd40ed824a03b403f4189807e3c72098c01d0261011e2ea804682ef00fc781405980b200ac549815b0b660c743108289054a025411a818911f5059e0028f08826313245779129128104b60088818809302d402440ab8822028a046c215003a407a034c5d10c7d00fe31e8005007e00b45378e9902ee3bc4116805b1e0e059c6b7818d048a092c2db80170e2a10744fe875f011a1cdc034812d026202ac28783e3135a2bdc2f48651090105de31e8005007e00b45378e992162059c6b7818d045e06e4783824b083a05dc721816913fa00941238267069a07bc33541778c7a023e65e8a330b1a2d1416b81170b62023c1dc4167a07e00fa047c50f1116120201fc63d02ce0d740bb803f011e3c0478881df1dea029c2e783511e360f9c0e481cb1ae507ae2eb8620811f07240bb81eb011e20020f5c5fb03bf18f40b380270bae28cc8588621051e0a941a381ef0d7a099c335418f8bae031653f828e807f05dc31e8167031e0f7c01f81770392063c2fd80c5011f190400b808e839716dc5788068818b05dc400408f883a08b42db87310ebe143c28c808f018a021a0e4c63d1406059a0c7c1770c7a059c0c780330bae0ecc54082550d99063e31e816700662faa0bbc05b02ee07ac77a41778c7a05dc0b3417f86aa005439e41778c2618f41ae85d7006619bc0c58347055228cc35e82670dbd05be2eb82ad0e2e435c8e54167800a05963588f08829f37842448eee82370cf41a682a700d9018602d80a71e21013e0b38766807f3c4478c803f1de900160308005009e40fc6bc81b91e2a027415a81c0813b106400c839881031b7439887fb0de5013e002806106fa02741e68417029e092c0408a6f00f206340ff8165045e013c1228bb11c7d013e0308005013a053c0408165045e105c1e68a6f00f2046c0c6819d0ada0df4125816f0fc205a416b87f313fa009413e827b073a0724516804e82df15b4242841702de0ad40df416f8f82246c72480e11c9505960ce842902bb0ad40cc411b9c8235b41178579210e1fd433f8f04810302740a7800500c207fc040819b085223243f1408194de063420b8a3302362d142e88d6d096635d41d1913d0fea202c2f083d7010235da070c5d108550276002809d01c205747228165001e0ad46f24165a07e35c4210891914de01e20aec1b90009053e81f8004829312043d6848281c30274002836106fa0384000800f0ede37947fc8d7102920b5c0f48cbd00050526117842103bd0386002876f029235c400c8a6f031a046c07041498ede05241ee8ef282930ab442f828e826705bc093c6b90b19046e1568b4504fa12cc0b240e186423bca04ec00500c200f60dc8efe800b0014030803d01c23c04723809d024e007478f84c9114e0f8c1f38f1b121a086c147409d9c8e3c443b68ef51276003c25b809c81c300f403084a901c2105c1e6818f003a130c5989017001e22c4356850f1bd6455c04340e18266009435687511e2d01be0b38938807b018401e8f0100de3bd400f876f1e22105c31a811b0ff20e141b3832080df00f40308f01055a1dbc78884170b1a09f41fe90b105ae07cc313822520ae0f9c78d82f7050a01ba01ec1ed079a0184070817700c207b40708417079a008c1be8149029e092c122803d045a22f4549403d879a35ac117803d1525053e08e841700460df40bf805903ea072c23e815d131e1fd4259876b054e44f404a839d029e1c620a4c0e10292442c356829903663bec1a28d7a8293105c0e587f50bf6007c2f38fd7098206ca070c417079a0ab43038c7d010e038428c86ad10123c147918feb07460524239838283eb04740bf847d0466263a0f6c76f100107ae356805b1df5079600c877e83bf27441b48836808b0114433414d88ae46540a641cb90160f5c28782d2835b19046b9417585c64352030c31100c205d478e41878a321c2a0bac34f00c30c44030416585ae20da093c1751de901860d688fd00c2049c77a801f039616f4053412786c63c7c0b28e47099220bc39f8191051e128c1a6812712c905964018f190e5610dc6b98165030e19ec78d41dd82ce12cc5a2406183ba01840bbc0870d5a05dc77d412b9fce202c095406183be1ab41ad837d1c9e430477d8ff900c235ea0efc35b1541077620b81df03ba021c07086ad10123fac35a8e4e83bf077435681df003210dc6bd41df8e560ab4012808701c220247f584170a32405c1c284b3073a2d14868816706761d1c16b82f9234609e20eec35b004a2a4a0bacf1f09920a7c0ba41cb882e18d408d87f907c60e141ce8376836b015409541ad91fa06b47884139884208bc09c41ad91fa20020cec019003a350a0cdc019003e35aa0c3c5c3108a05943e28679227e083c07b416d958621b48e34165882e211442b8aaa800b0d3c78e400380063c1c02d8ef08007001402083111e263bfc1d18ef3003e0ad46f2800f0005001602d800482a7104445241339002016c099413f8746000a099c0051de5000e00188671872)) (q (ReplayFast.packedGroup 6 0x2ec73b8fa9197a31f416b80870a320ee205dc0390bae05f4519808394023a4201cc011002a43dc01c80831f4e0a3c2e086950325020e008801521ee00e42ea901f06ba00cc0ea829902fe005439e851906aa080c0414039802a1cf4826813b0f8a230c408803901763ea201cc0150e7a413409d87c51186204401c80bb802a24f40da808681231ab4005876d01223e542eb8a331d010246008801521ee04247ca406d855a08ec124806c808f175483f8047003200443a690f70ff602442ea8a3302963a42048c7110d81011e00c8011118643dc3fd88730d8100e65008fca801700e4023876d0016364405d85d5012201fc09640918baa02445198e64812302447bf40bb8072011c0058d910eda0df41258f7f1efa031c09690b113fe07cc05d8f7f1efa3dbc20c837d01ce132407684e108762a0a063cf7d012202ee0608e64812312bc7b7400b808e186c048804700161ab42ea809b836601fe0128062801702443b68047007201fc04d80bb005e0ab45198cbd18fa16cc043800b018e146445740c78282034205dc6ad01b1026e01c804700fe0df43b6824b01ce1384063808722160ba414c813908321c2c04d850f017504e67ba80250842233c54940c781ce04e40e840918072011c3b680910baa28cc0e286ad11963dda048c07f119607947ba407f898207140608f8a808f00e4023800d0eda01fc04881911a6d024601c80470eda072403f8803001a064470a8419018e088a03fc00d039a072403f81c9012101fe3568803001a06447158e1d1c5238b420c8510808f00e403f8161008e200c0638161839205820bfca93010d026615482a502220d1c04c416182c236cc10a8db510062454012868b06fa36dc3a8824b1b4e105c0bf837d01ce13242708b9a82ff060c6a641618032200c3b6821b083205840b7872b02d905860b08fc711de3f120b7ce851d0e085c741416191861fec076c67f0992210c7d740c1845e108400c8cbd05ae27440ee883680ff072401c809100fe1db43568dc31b5e370420b82151662060c6aa407f80fe024640180c680ff1db440186ad00fe3ee47dd82171f6901fe00c841913922cc404385e718fa3a4a01cc07f007205fc00680910322382a048c00d0d5a06447094063a16227fc31082a5022100e601c80330bae42c431082a50b7e044201cc03902de018c03f80911b221ab4060409180660d7400080911efa3de47328a930ea208bc0438f6f02d210744e887d705ae0abc7bd409180660d74000876d0d5a03647c58f771526021c0b4851903e100e601c809080c70d4c395806280ff01fc43a807f01da07243414147855a0582031c0330bae0ecc1a98a81057e137c1d7850100c6218a076c07f0d06051c2eb91e101da36ca0a3c5d723c2228c2eb80ed8066085466585d7146600cc1d9819f09be062c10e81ef0db1030e2ea862080ff01fc07685d506ba0724061814b14663994019813b03ed030e2ea8a33116617541ae801521ee052c291407f80fe051c2e88a331006030c7b18f6b1eca398420e80150dc21cf409d874d010e41343e288110369030e2e880c2828f01fc0a382291ec63dac7b3841d045b14440d48f68845308a47bc8f7d1ede10742888a011ef508a62eb8a33045239ac7318e67083a14445008e688453280444286ad11de3e220a3c229045a3e6c7cb8f8d0352051a116c22d126e32f463e82d7010e116c28c83b907e508b600a8741045a1ab47ca81a91f5108c67c988ef1f2108b63568f951f52463c7d341ab802a417c11681ab1f8508b6477893d1f5908a62e3835280ff01fc17080ed839205fa03fc9f501da2804386807f02fd03b647e80ed02ff1b1c7b240ed8bae28cc0768f7b1efa23bc73240ed8bae28cc309826104b603b476086a511de38c2076c5d703aa0a645198033110a1ab4117817f1cd901fe03f833901d9089e20c80190695017e292805f09c5088e7108e230a22387a10dcfad1f5e3eac10bc4210a21082e0a58d94840f36fc6a8801d085107fe3f781fe8257421c09542059cd60dec6e341ff87461e0443341f783563dea0f6c20f03bd076e107855e82f716c40bd41d19eea3df40c38e6a820b1cec3fd884303ca3eea041c745010604120d4c5c10c16107411782f7041e44fc06687bf07c6214411489c2831f3e5c0a3cf9b1f32051c28841679402024c7d6416382c602520a3c9071b39031624984fe817300fc78640a38baa03ea049d05f0f3501a61f1901a809f063c02740598d5a3c9a027c04f028e07dc027c0c5005601640b3804f1f323e6c10a89f11f1a0a3c0348f970cf647947b2801107ce0dac30f839d03b202e4026404f80b2059c0278fc5042a024c00e91e50ae63dfa027c0930992039c01590b1051e08d402980b71056028c04f910b0822013a049c05902ce03ac4f891e501263a0c7428e791d0e07fc7324093a16232f42c682df0125060e156832281d701a4147405981d601640a3c1f50fc903ae0fb8059a16203ac0f686ad1f4e0a3c11a89f100b2296c65e858d0c4e0b5c13f81d9035101667ca828f046a3e9c10a90b118fa222402c827f052206bc70987a703b641748068f6c81d703140754093855a00ac42f81f3012a07441668a27021a060c049814681d703ac0fbc60b03ee0a3c2e0803b0e1a286435f87b510bd07de01585d100d2062c31040eba162) (q (ReplayFast.packedGroup 6 0x3c4484f80d080bf002c1a7800b007e01543b680870d5a3c5c7278519045e142202ac025055a0cb438b40439466391a005c00b0bee01e4021803900160d8402a85d5037228cc6a38d4b08a2020a02ac00b0072010c03c818d00aa02440498451011e022402f408f811e3542049c08f1a9502460478d4681132d14044847b007501e6005876d00f2010c01c80910baa024c03f81988127028c2ea8361003a1d3487b820b03fe1b02048c00b00721db403c804302ba0074073874d21ee0244070809303fe36a42148dba8127363c2148d968123081c6d54079801600b401c80431b1a00b46cd84511b42039c02fc2b5051e00ec3ea89648073033c01c4047883222bc221850f053221a42404039801629bc01c8055010e002c0c6804700be01e4047c5f10e5632f45a2808908f617f2044ca330b62031c5a24079803239fc20c82b5105206fc1cc405fa1621ea400c84210182017c008809103ca12cc23f848516d20e8c73d80250ba203840498e7c80bf006402f800d06220814731405f803202440f284771cc501560dc800a808f002c2fb804700221db401c8019001606ec0c680870e9a21f44088055096613242418fbb0a1e03a202ac0110ef61e9c00c873d0eea1d340ff87ef02d2039c016898901ea0a640ca82b304f209f413f82d71ffa19a44c185450422084c287853b090612040a48117090a156c1b6839f03ce1eec3dc813501621acc5284047801617dc3b680390016021c02384b3099211fc241850f00aa3eec7c588b5093e0034716405582d20064210822f03e2163c3f98fb911be3dda023c0390eda021c02a816900160634016824b01ce0d840238fbb1f1610645188105001a38b483a805f124d011e01c876d010e01540058311008e3dd202ac421045e022400c8708808f106442187f70eee00b412584c901ce0d8453790b10bf2021c3d48169074a28e451882990d9e09e413e8a37129e1acc2e882568073033c0618011001600b401c83cd049629bc0c68079008e023c228802d21623ea473b8fa7083a289c02a408fa16200540b480ca808f42c40168047011e39d4519872b197a2d1451384510b62134426b8fa504420c5c31c86f1024e1202047c08f0189031e0998480818b00b422881a91ce5011e85887a9002200b400a81690e46011c7d2901f041e27e448680c50075011e00a841d008e28e2061c00b005a030c0058a6f031a00e401680c701da00341888e611bf604741568a2881db00e420e800b005a0f345378311109217c41168f66812308bc20e82bb0121034620e8928819700b47d487a90121031e1e68a6f00f205a400a90b1005a1ea404880c386223daa048c41d045e07c44e8850f05ae1204530827a808f1d143bb86d30daa03e201cc039001629bc0c68047002200b40dc8e6f055a163465e8b4509ae09fc16b84d10f9e3e44191820f0b45011e00a8011005a011c7c986d111ce08c416b820f01c2032a023c0e7002200b429583a90c261d6c0a4848510420f6a021c311001500e6005802d03720c447b1400b80161db401c80431b4e011c6a6802f055a024406380c31b69031e20b82ad002232f413c82d704fe1f3c6d981ed064502460218039008e3534156802f03d63672023c0390086002c0238d9d003a02442ea80bb1b660a3c0fa814b046e001c0e940bb802243da048c0430072011c6ce876d1b4e002c0088db5047a36da023c0390eda010c6d3800b0bae05f41278db28087010c0488039008e17545198e88808f02ec021c091008e006401c876d0016004402185d51f6210640688087111209fc0638fc500221b2c0d18fc0818f106406340d1883200644468ac3203e080c10781288087024402380390eda002c0088fb10086021c4448fc704fe08bc44181a91f8902ce05f8a3e8087106400c8011118605a444687411fd2204442c90870a2a145c17a804301160f9412981970d9629ac25d80b302ae1d5441a87290c8e345a048c091019f1754858828f068e033a048c0910177011c01c876d001602ec20c80d1003200445198cbd0b1a03042e882d704fe3efc3e783a31f8603662368b6881a33a1c0d4816f0ba2106474280c7804a049205dce7901823eba048c039008e1db4076800b00220d2202ac22103bd011e01c876d0016011c02a80911ce228cc2ea85d11f3606a40c7409180aa175c519817d14023a1202acf8d028e39e2023c02500aa42c42ea8621054a011c444828b0221011e005876d0072011c02a8091002a004487b813c812317543b6800b06ba00cc0ea829902fe0054008901f0e7a46041078355040604a202ac00b00221db401c804700aa3e6c49e822f1d8e222413f888303523e6202ac01500721db4005801102fa02440438a011f8601540958740812300cc2eb8a010355011e00a80111f1a175c0198166807302ec04880470072002c35680c70baa28cc6aa40c7802235546e182ad197a163420b82d704fe0c8c3e7820f03be370205dc00b0022011c04886ad003a00e487b901f0bce37041078dc3051e1a5407b409180721db40a2408382963542023c0390eda002c0a286ad1b4a05f45008dc08073002c0088039044e00e4356876d0016011c7408a3301822732023c0110986230c0f287fb1f7621cc0238fb5000e453c147403980161db43568091007202ec2ea8a331cee05f404140bb8072) (ReplayFast.packedGroup 6 0x173401480608003007c00085d50a8e026400085cd0baa16cc3568f5b0746024c01b8efb0022011204cc0010ba6175404bc6ad1e8501463568f4c8003175479785ab0002003c0088df1036e010a000c0010baa3cbc2ea85d31e7617347a783a31eaa01444be87e91fd6075c03ec76f1cad01462ea85d31e7617347a783a30b620f8c21a8d830032054c8e340018baa3cbc00085d50ba63cec2e68f4f0b663d141d180dd00433fe46c140018baa3d142e98f3b1e5e17347a783a30002003c0088df100861e4c028821f1ea201f41f380b500a6008411f80ab0725024e00c8ff91b1502466f886ad1bf101f67a28f3b1ea23cbc7a786851b05018e00c80151ca501761a3826b0ccd01062cb85a9016a04841f18667041e071a00fc029003e00dc5018002803f007c0208059805200dc0b240418052024a00fc03700b6007a01ec0910506048c4f7401f8052007a017c011141a122c4f4401f811200f42e08037000a182400f894d0522427414c82d7063e018c112803b0e1a27fc25684310d7e12f41bc805d0b4e0b3a00fc037000a007c0208097004e06f434a82e9005d0106002860900761704386800306c22334249849914321afc142828b00fa101c079403d806e024c01e80591e3500f6049803d006e010201ec089012600dc1f3803d129a427414c82d7063e018c1129045010e00dc00180990a321e3402980b5004213a204cc037014e07a452d40639fc6083201ec3e7006e001401e8003003e025c8cd87411536457456184ef10160b041ce839f06fe104420a83d51942327c0538f1f0a6a166c01088350012018c3aa80b501b6391c05680a101fe225204bc363001e22740d94093806e0d847fc800281230a240ad831d012a088405940898112023e01b802900050226014808880df130c598806f12810226491903f006e15aa031c01f053e1934031813080a302042e48219050e0142041c4190ff6204405e8842810307e4149407f80a61ce203ec09702f2110421e871f0e26025411c8665014901e615582e504f9014604a821900a101ae7fc8da880c71ecc8ba405f803e006c4ef405d86f215f403e4055804a050a027c60b1385012e01687588093001405c404780420122021c03f1de900f603d803c8073068401c400b8342002a01fc04f0049009e2e081928007009400180271ae60d840168d6f000a066c2cd8d75007e35dc46d83c3007635b40cc8d2f090a0e8c1b686eb0fdd00fe00180271ae60d840168d6f000a166c6ba80251ad6016c025819b007e010c6b6819907ce213a021c003004e0c446b9403f8006009c6b98361005a35bc002859b1aea00946b5805b00960dcc276871d1ada143c25983e7034a160a013c6410007000c01e80271e12009477a805b1e22029c08c8f1b06ba00fc78083e7039601aa01fc05b1e22029c1fd916f1e3a0f8c0e54027804a17ec01e86b10086011c013805b007e3c541158de9002e05dc0e090db18ce1e643a08f2505ae083c40582da804f016c01f8f1506ba171c2db8af1004e238454983e3039d011e021805b002e064418a909d05220b5c174808708aa3c547818f25207a3fbc44840438ba6454c4a581e10d5a06ca01ec003004a00140218ef500b63c4405383fb1e023c7c0238f1b007a0f9c40490131fb21b5c890404780b63c4405382090009010e01285fb0086011c3568227129606ca023c5c70535010e02d8800807b3c0478882f51e35000e1888002805f183c38686f90e420802001c003000a00b40214003804a00b40018ef11dfa00bc78586dd00b60ad478380df0e0d00be01680031de2005c2db83c301be417a001c3610c1e164c00c802d000610640178eef1dee1f04019c2b50fc500be20c8080804b009402f8311004b009400580791ae600b46b78005037235c42ea8a33033a35b408782b51aee0664391402580f2002c0128033010600bc156803d1e1201542e98620807b002c03c80250066020c156802d146617544a680b88067002c03c803d1e0201540128f0906ba174c1708f110066005483f804700c6379a023c00f23020f9c419403d804a002c016803d00870ad405c403d805a00f43b68f06807b00b42ea8efd007a01fc06f403d805a0054391810f1e15009603c800b004a3c0400285d5146629bc74b803d1c8205a478284c9000a011c07d4025801600142ea8079004a010c00285d5146601740dc8e4480bb00142ea80fb0e6a043c3428e4a804b002c02e80050baa0224047800f004a1db40318de4811f00142ea801901f606e446181ff1095022604780050baa0f3420c80a902d20244012862105321dcc04440918832230c40286cb0ff608943ff82a31e45023e00285d5004a0264310405d801601e478f84c9000a175402e8e9d011e003c03f8de6811f0064433898907460a643038f1880bb002c03c8f1f099201747888419108622bc80987f50a1e0f8c7f3814d1bce003c57740839c8e00b4721407980161904237805500161ab403c80831d4a01b472781870eda3c5a041c00b08de0154356808300ba3c5a041c07918fa393c2ea809b01a501e62ea8f0f06ba00cc1708f1700f202a40368e4f0c1e19bc14c80830113018c0d94083802a262481086e080f33c3c0198c2880bf072402ac00b035a002c0028165004a0d74549800b00be062478e8e9d00aa391c00a81690eda)))) (q (q (ReplayFast.packedGroup 6 0x146416b836100360d740048011139201341f183e71e7e001c6f78489008e02ac03b40478602039432888d0800f001c004811d0ed6011a026c51906c2006c1ae83d5201e203424284890f1237bc09b8151186501061b0801b06b60d742d7800906be3cbc79d80110081011e110807500ee02fc0b140419e8a106400c874d10220b7c17283d305ea02541f18f510cc208848564035808a0b5c1b0835b06ba00241af818514be018c0b480351e5e3cec7a2801108321d5c2a2873d1022054482683d301160f8c039403586be0d741ad836105ae297c0b480351e72130c27088b6806b14640c3898300223caa010c02f007a0d8400d8009006a0cfc1a6802104ea01340238041020205aa026c34d067e02d4003800900ba05c413281a709ca047404f89e90afe036c15b80e2804301340178035068e0cfc05a803d000e0d6c00482790042045402e817109ca07f40378b4905ce036a010c27f069a0d1c19f80b500f60d7c2d980a906c2006c003835b06ba16bc0048047141a01bc285820f01e209b452d9019013e0474208857f08c21f8c21f83cb0c7a176c19a86b30042053c02881af07a226fa026c02f006a0d341a3833f007a0d8400d835b00120d7c7978f45008600440348047141a01341ce827904fe01bc10782210f420f9c7a8406f816a01fc06a866680d30d8400d835f1e8a0d6c797834d067e0d740d384e503fa27a420880a100d101361b0801b06be3d141ae8f3b06b63cbc19f8047141a0e740208263047227a47a983e3082e406a020c0b5000e002407e8a5a806b00d413c8041058e0b140234041863e044c04a82ff00fd00d605a800700120bf401a85f30a0a025201ac2cd0596011a017c03d06c2006c13e827b058601bc0218085008a02d4026802f012a0c0c182807e805f0d8400d8085008a09f405a804d06ba3cec1ad8f2f04f60b0c00380090082297c52d8171003a00d40174041868e02d41b0801b06b63cbc13e8007001242740b5804100ba023c04f408586c2006c1ad8f2f00220d7c7a2835d1e76106400c827b04fe00242da873b116a3ff4408850f041e0f4c0b983e3017e01d2037c27b04fe09f41af85b3007a02a41b0801b06b60d7400480850a32026c52f80a700de3cac00880a3008a0054353853903f63ff2051c0b5009a028c52d404d800e0024026406f86c2006c04d8a5f06be16cc01e80a9010a09f414c835b030e011405a806f213a1f8a037c01d000e002403740a786c2006c2fd409b86be16cc01e80a9010a0d8400d85fb06c2006c1ae809b012d028e1ad836100360d74795801104fe0d7c1128883055e3cfa04dc36100360d6c2a3827d055609ec1b0801b001200444e4804505220a2c10080b5008201740b58605011f0e3c023408586be0d8400d8050809b0c9c194809e807b023c01e836100360d7c085403d86c2006c047835b0ad20d8400d85b50136023c0228003009a0d7400485b30022028c79d80a71e7e00f46f78489010a1f0c1f182e910c22a442878fe900c62434055c079044102161ae8361003616d42d98411083a3d043388695010a143c1748172810b0d741b0801b083a3d042da85b3082219c4349867706f23cec6f784890022001c80783e30156021403188c1117e046c1f78343102a278a055c921203d029e00883e7042a03347a080a7082219c433c8925010a43da053c01112360294242848904fe29cc6f740a3811e0d8400d809b008a000c0088227111209fc04d83610036023c02284190032000c008835b06ba02947a880a301420362051c3610036026c04780450006222413f8009014502962f0821514da201a051c01900221cec7ff8741203e43dc3f781d90256083c0978f50811f023c04dc2e901360d34003804d001202d404f818121760d8400d84f481433cbc79d83a31e9d026e003804d001202d404f818105d209ec430809502be0c0c03f404d809a0ba4430404d82ea0d8400d804d0482025416e815f0a4201fa026c00706b600241af826504d202fc131804d00ea4324233855701ee103a00dc5af0b661e0c01f4015802a006c022409985020ab42c6815904f902060009152808b003c0228d82801f00b4047800f006e00946bf808106221df2040c037004a023c007802d1afe00746a280810ede3602040c037004a023c04c8d87122e020204cc03708a2000a040c037004a023c007802d1afe00746a28079023625bc001860b00761c3490a8485092623540408d850b4217641d186bf04fe076c06b40818c161a6c0aa400f801e015601b8024801f023c00781b91b01003e04780811afa0d8402a859b1b1200b46bf837b1a62003c2144081811e0d8402a859b1b1200b46bf849d05e20ea46c040558622023c6c28d7d0132015400785c91a62020414b8908813300b4047813f1afd0226000907e80470cf401182a7023e04343ce810680b700dc02d402191a602bc4494001804200041b18088804300040bd802081271ab47af40218baa008402885d50ba60004010809320ca025c3568d8b013206444e4800d1bf102662ea80930ba616cc31e8507208a2a846fc80ef0ac1024e01b85d50bf60082030c5b10b562772022c6ad1b150086022802100c2003401b804280c301142ea8001032237c2010c5d5008a174c79d80010b6616ac0308f450042106400c816c80c305ec0004045806e) (ReplayFast.packedGroup 5 0x10c10a8511124a104400d83e3098d00160158017000a0024014801f06223cc47998217003b001c00540058622002401b800500523e1c10a801f1e6a01d4702800d203e017c00e8e6a8013002400bc0370009002600f801700723d6401e801108a208540048751000e00d201cc017007a00dc00280390372015a030c0110119015e228836100d5005e01b80050022018402b802d06c2249c81a84b7002e04fa030c03d006e007c002845100e60082005c00b008900f601b81b900e6007c0028011005200847ae8f57082e001c01e87c080bf28cc15680990baa13ec002405380262fac00b403d8032003a015c00700a900a6188803700a600a4015803d03720084003800f004e06a479a4053807a00ac041403d807a000e0038002807b00ac0148011007625bc24985710b22014c01e802080a700ec249870d06c247ec29583f500c201c201ec3cd004e00ec242870d06c247ec01685d900e21a6c317402ba16200941478347016e07cc02390b1004a0a3c11a86270056014c4154033800e00440014027806e009c08d82b506220d8403680810066020c01e80670b36168402f8f3321ee001c3be40678622009c03680330052020a01ec02d003e3caa019c02700da046c016836108de00cc01e801f0086114479f80670b42017e2e0811b00f21c34110805e80670ad4013806d003e00cc010405f81ae1afa019c06d000e007c188808106c2000c007801908321f04019806700ee37ca019c451003e0d842cd8f56804f00dc188802d000e009400b8027003e011401080330361009e0168007004a005c0018311003e00f415a8f2b08a2020479f901f0e821704107880b05b6009c38682e505be1a540e14017802e017c0224083803e3bba040c01f0fc501fe003800e80ef1bac041404d80a2013200dc01b14e1018e02382ae802f005c031404f8b82013a01cc07b007101d684e894d03c601ce01f8361005630ec012406f80520012034c0971e75010e021802d1de101763568f60805700ac012405186220202026c5c30c1630fc06485ed009d011e885860b05d2222438686f906561ed4444910b0586088406b4041805a024201ec01f004300f40108f2d00a200247a2403d806e3bca01ac01311ca0112010c311021500260168f3900220d847a6802f000e0114004873b0b3607fc7a340099e96011439d800903ca216436980210c9d00be00c8023808a001e7fc8037000d00864a98f4a8037002479c841d1e81002621084191e95001e00f835f0b6600f40548361003600bc0108003008a00d4011804100a20d7c2d9803d015200bc010800306c2006c0228035004601041ad85470082)) (q (ReplayFast.packedGroup 4 0x37e400d800f086e01148cf80cc801f004c00a8e5e801b003c00281911be200340028e5721ee004c00acbeb0029003e0028007002e00c410a805111fa3d4c0108437049a01142868f4e800f001c10a8437008a006400786ad0322006c6fc400f800a08540038437008a23f401085c7001e0d6c0448f52800f171c0c8805111fa00841be821500a6001c022800f003637da007c0cd10da0192000c1a100660854000800f003a0084043889115e200a200ec27700020684011400fa08a000410a888904b609fc01080a507ce02ec88d87a10702003c00b40018002008413b8017000a0004010806100f9000610a81a1006600a45788001002e0bd400e4001800a0f9c10a82ef00023d4c066800b9406002a014c7a70f8a4052011c0330045009602d8023804a016c0114027800a01747a94025802e006400e4023800a068401f86ad21ee407c10784c51ebd005e0028059002d006e006901e802f001401b803f00d1003e2448040801315a4002c0050372009a002c1b9000a012c0078017004600240078311006e020400b809d0041005e01b806f00130024007c005006e03ac0124009803e00b40dc802100523cfc18882b5006e3cac2288048800b001403f807b00a9001600f8005005a3cf4003801f001e00dc0168f41045e00a479f867b08de) (q (ReplayFast.packedGroup 3 0x400580208003002400380250001002600888fd0011001e13b80010042001c002c013001a0006007802104ee00140008f510e1a17040078021002e005479781a1006600bc08185ca802b003c47e8020801f00140078f2f00023d44009c40b009a485a007c3630017001400080071ea211b40d080090066001c0058017005e040c4108005000224347a8400b800e00140008f51089e3d4c0d4800a800f001c004400d8002024a003c1a1006600040498005079a011c04385190b7e018c2e0870d00760b940e18485201e0f8c486826d009d000600380010011001e0038017042a003435685c700a223f40108191004e) (ReplayFast.packedGroup 0 0xf802b000200dc0014001800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35064 : (runProg 6 (evenMask 217) (s35064,get4 s35064 0) p35064).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [15, 63] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 51] [63] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 36] [63] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 51] [63] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 54] [63] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6645 := (m.poolC false [40, 58] [15] 0 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  intro h5 h9 h21 h50 h57 h68 h70 h73 h89 h122 h123 h125
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u70 (R u68 (R u65 Z62 65) 68) 70)
  have u4 := (R u68 Z141 68)
  have u6 := (R u70 Z247 70)
  have u85 := (R u21 Z1042 21)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have u61 := (R u125 Z3105 125)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s35064 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3656,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1037,Z5230,Z1037,Z1037⟩,⟨(R u70 Z1960 70),Z6145,(R u70 Z1960 70),(R u70 Z1960 70)⟩,⟨Z2677,Z7251,Z2677,Z2677⟩⟩,⟨⟨Z309,Z3877,Z309,Z309⟩,⟨(R u89 Z1335 89),Z5389,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R (R Z2134 u73 73) u121 121),Z6332,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z2846,(R Z7375 u123 123),Z2846,Z2846⟩⟩,⟨⟨Z548,Z4763,Z548,Z548⟩,⟨(R u96 Z1548 96),Z5551,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2275 112),Z6604,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3158,Z7524,Z3158,Z3158⟩⟩,⟨⟨Z764,Z5056,Z764,Z764⟩,⟨Z1772,Z5792,Z1772,Z1772⟩,⟨(R u112 Z2437 112),Z7099,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3436,Z7754,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3708,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u70 Z1141 70),Z5261,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨Z1996,Z6184,Z1996,Z1996⟩,⟨(R (R Z2756 u50 50) u53 53),Z7273,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z348,Z4148,Z348,Z348⟩,⟨(R Z1381 u25 25),Z5427,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨(R u122 Z2172 122),Z6375,(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨Z2885,Z7406,Z2885,Z2885⟩⟩,⟨⟨(R u68 Z600 68),Z4818,(R u68 Z600 68),(R u68 Z600 68)⟩,⟨(R u96 Z1600 96),Z5585,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u125 Z2329 125),Z6656,(R u125 Z2329 125),(R u125 Z2329 125)⟩,⟨(R u125 Z3252 125),Z7552,(R u125 Z3252 125),(R u125 Z3252 125)⟩⟩,⟨⟨Z883,Z5083,Z883,Z883⟩,⟨Z1820,Z5833,Z1820,Z1820⟩,⟨(R u112 Z2482 112),Z7140,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3488,Z7783,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 Z184 68),Z3793,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨(R Z1195 u85 85),Z5301,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2025,Z6242,Z2025,Z2025⟩,⟨Z2796,Z7310,Z2796,Z2796⟩⟩,⟨⟨(R u70 (R u68 Z392 68) 70),Z4404,(R u70 (R u68 Z392 68) 70),(R u70 (R u68 Z392 68) 70)⟩,⟨(R u32 Z1432 32),Z5480,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2203,Z6430,Z2203,Z2203⟩,⟨(R u122 (R Z2995 u121 121) 122),Z7449,(R u122 (R Z2995 u121 121) 122),(R u122 (R Z2995 u121 121) 122)⟩⟩,⟨⟨Z658,Z4903,Z658,Z658⟩,⟨(R u96 Z1646 96),Z5696,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2361 48),Z7053,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3321,Z7601,Z3321,Z3321⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5140,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1858,Z5864,Z1858,Z1858⟩,⟨(R u122 (R u113 Z2553 113) 122),(R Z7165 u123 123),(R u122 (R u113 Z2553 113) 122),(R u122 (R u113 Z2553 113) 122)⟩,⟨Z3521,(R Z7821 u123 123),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3829,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u32 Z1221 32),Z5337,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2061 112),(R Z6286 u123 123),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2828,Z7353,Z2828,Z2828⟩⟩,⟨⟨(R Z508 u73 73),Z4720,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u125 Z1502 125),Z5504,(R u125 Z1502 125),(R u125 Z1502 125)⟩,⟨(R Z2239 u123 123),Z6555,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3077,(R Z7472 u123 123),Z3077,Z3077⟩⟩,⟨⟨(R u70 Z706 70),Z4971,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5758,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2404 48),Z7075,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3390,(R Z7628 u123 123),Z3390,Z3390⟩⟩,⟨⟨Z1002,Z5185,Z1002,Z1002⟩,⟨Z1923,Z6106,Z1923,Z1923⟩,⟨Z2647,Z7202,Z2647,Z2647⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3663,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z5236,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨(R u70 Z1968 70),Z6152,(R u70 Z1968 70),(R u70 Z1968 70)⟩,⟨(R u113 Z2708 113),Z7257,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z321 u5 5),Z3881,(R Z321 u5 5),(R Z321 u5 5)⟩,⟨(R u89 Z1339 89),Z5397,(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨Z2145,(R Z6342 u123 123),Z2145,Z2145⟩,⟨Z2862,(R Z7381 u123 123),Z2862,Z2862⟩⟩,⟨⟨(R Z560 u73 73),Z4767,(R Z560 u73 73),(R Z560 u73 73)⟩,⟨(R u96 Z1559 96),Z5561,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2285 112),Z6614,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3182 u61 61),Z7532,(R Z3182 u61 61),(R Z3182 u61 61)⟩⟩,⟨⟨Z773,Z5061,Z773,Z773⟩,⟨(R (R Z1791 u33 33) u51 51),Z5807,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u48 Z2466 48),Z7103,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3446,(R Z7761 u123 123),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3719,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u21 Z1159 21),Z5265,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z2009,Z6200,Z2009,Z2009⟩,⟨Z2770,(R Z7281 u123 123),Z2770,Z2770⟩⟩,⟨⟨Z352,Z4172,Z352,Z352⟩,⟨(R u89 Z1397 89),Z5448,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u122 Z2179 122),Z6386,(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨Z2891,Z7414,Z2891,Z2891⟩⟩,⟨⟨Z618,Z4850,Z618,Z618⟩,⟨(R u96 Z1604 96),Z5648,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u125 Z2337 125),(R Z6684 u123 123),(R u125 Z2337 125),(R u125 Z2337 125)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7562 u123 123),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5103,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R Z1843 u4 4),Z5841,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u112 Z2487 112),Z7146,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3496,(R Z7792 u123 123),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u68 (R Z188 u66 66) 68),Z3813,(R u68 (R Z188 u66 66) 68),(R u68 (R Z188 u66 66) 68)⟩,⟨Z1199,Z5305,Z1199,Z1199⟩,⟨Z2029,Z6260,Z2029,Z2029⟩,⟨(R (R Z2809 u51 51) u53 53),Z7314,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z471,Z4584,Z471,Z471⟩,⟨(R u96 Z1446 96),Z5487,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2209,(R Z6442 u123 123),Z2209,Z2209⟩,⟨(R u57 Z3002 57),Z7455,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z666 u73 73),Z4915,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1650 96),Z5704,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2375 112),Z7059,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3325,Z7607,Z3325,Z3325⟩⟩,⟨⟨Z967,Z5145,Z967,Z967⟩,⟨(R u68 Z1864 68),Z5871,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u122 (R u113 Z2557 113) 122),Z7179,(R u122 (R u113 Z2557 113) 122),(R u122 (R u113 Z2557 113) 122)⟩,⟨Z3536,(R Z7838 u123 123),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u70 Z283 70),Z3859,(R u70 Z283 70),(R u70 Z283 70)⟩,⟨(R u96 Z1236 96),Z5357,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2070 112),Z6298,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2832,Z7357,Z2832,Z2832⟩⟩,⟨⟨Z517,Z4740,Z517,Z517⟩,⟨(R u125 (R u89 Z1511 89) 125),Z5508,(R u125 (R u89 Z1511 89) 125),(R u125 (R u89 Z1511 89) 125)⟩,⟨(R u48 Z2243 48),Z6572,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u125 Z3133 125),Z7479,(R u125 Z3133 125),(R u125 Z3133 125)⟩⟩,⟨⟨Z735,Z5000,Z735,Z735⟩,⟨(R (R Z1733 u33 33) u50 50),Z5765,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2408 48),(R Z7080 u123 123),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3395,Z7736,Z3395,Z3395⟩⟩,⟨⟨(R Z1015 u4 4),Z5192,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨Z1932,Z6114,Z1932,Z1932⟩,⟨(R (R Z2652 u50 50) u51 51),Z7211,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3670,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u21 Z1096 21),Z5248,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1977,Z6156,Z1977,Z1977⟩,⟨(R u113 Z2719 113),Z7261,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z328,Z3984,Z328,Z328⟩,⟨(R u122 (R u89 Z1343 89) 122),Z5413,(R u122 (R u89 Z1343 89) 122),(R u122 (R u89 Z1343 89) 122)⟩,⟨Z2164,Z6352,Z2164,Z2164⟩,⟨Z2867,(R Z7390 u123 123),Z2867,Z2867⟩⟩,⟨⟨Z565,Z4776,Z565,Z565⟩,⟨(R u32 Z1575 32),Z5566,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2300,(R Z6624 u123 123),Z2300,Z2300⟩,⟨Z3211,Z7539,Z3211,Z3211⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5066,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1801,Z5813,Z1801,Z1801⟩,⟨(R u112 Z2474 112),Z7130,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3452,Z7771,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3756,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1167,Z5286,Z1167,Z1167⟩,⟨Z2016,Z6206,Z2016,Z2016⟩,⟨Z2781,Z7297,Z2781,Z2781⟩⟩,⟨⟨(R Z378 u4 4),Z4212,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R Z1411 u123 123),Z5470,(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨Z2184,Z6412,Z2184,Z2184⟩,⟨(R u122 Z2985 122),Z7418,(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨Z634,Z4871,Z634,Z634⟩,⟨(R u96 Z1608 96),Z5669,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u125 Z2341 125),Z7040,(R u125 Z2341 125),(R u125 Z2341 125)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7591,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z920,Z5110,Z920,Z920⟩,⟨Z1847,Z5852,Z1847,Z1847⟩,⟨(R u113 Z2511 113),Z7152,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3503,(R Z7801 u123 123),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 (R Z193 u66 66) 68),Z3820,(R u68 (R Z193 u66 66) 68),(R u68 (R Z193 u66 66) 68)⟩,⟨(R u32 Z1206 32),Z5311,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2039 48),Z6267,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2816,Z7322,Z2816,Z2816⟩⟩,⟨⟨(R Z483 u9 9),Z4656,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u96 Z1456 96),Z5495,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2219,Z6538,Z2219,Z2219⟩,⟨Z3009,Z7461,Z3009,Z3009⟩⟩,⟨⟨Z671,Z4927,Z671,Z671⟩,⟨(R u96 Z1654 96),Z5742,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2385 112),Z7063,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3331,Z7613,Z3331,Z3331⟩⟩,⟨⟨(R Z983 u81 81),Z5154,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R (R Z1892 u33 33) u53 53),Z5895,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u113 Z2605 113),(R Z7186 u123 123),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3594⟩⟩,⟨⟨⟨(R u70 (R Z294 u66 66) 70),Z3863,(R u70 (R Z294 u66 66) 70),(R u70 (R Z294 u66 66) 70)⟩,⟨(R u96 Z1245 96),Z5368,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2084,Z6320,Z2084,Z2084⟩,⟨Z2836,Z7363,Z2836,Z2836⟩⟩,⟨⟨Z531,Z4753,Z531,Z531⟩,⟨(R u32 Z1523 32),Z5528,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2254 48),Z6576,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u125 Z3141 125),Z7492,(R u125 Z3141 125),(R u125 Z3141 125)⟩⟩,⟨⟨Z739,Z5030,Z739,Z739⟩,⟨Z1749,Z5776,Z1749,Z1749⟩,⟨(R u112 Z2429 112),Z7087,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3418,Z7742,Z3418,Z3418⟩⟩,⟨⟨Z1022,Z5212,Z1022,Z1022⟩,⟨(R Z1950 u6 6),Z6130,(R Z1950 u6 6),(R Z1950 u6 6)⟩,⟨Z2664,Z7220,Z2664,Z2664⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3703,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u70 Z1133 70),Z5257,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1990,Z6174,Z1990,Z1990⟩,⟨Z2749,Z7267,Z2749,Z2749⟩⟩,⟨⟨Z342,Z4044,Z342,Z342⟩,⟨Z1360,Z5417,Z1360,Z1360⟩,⟨(R u122 Z2168 122),Z6368,(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨Z2873,Z7402,Z2873,Z2873⟩⟩,⟨⟨(R Z590 u4 4),Z4802,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R u32 Z1580 32),Z5581,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2313,Z6640,Z2313,Z2313⟩,⟨(R Z3234 u61 61),Z7546,(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5070,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1815,Z5817,Z1815,Z1815⟩,⟨(R u112 Z2478 112),(R Z7135 u123 123),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3460,Z7777,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3761,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1184,Z5291,Z1184,Z1184⟩,⟨Z2021,Z6220,Z2021,Z2021⟩,⟨Z2785,Z7302,Z2785,Z2785⟩⟩,⟨⟨(R u68 Z385 68),Z4236,(R u68 Z385 68),(R u68 Z385 68)⟩,⟨(R u32 Z1425 32),Z5475,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2197,Z6420,Z2197,Z2197⟩,⟨(R u122 Z2991 122),Z7445,(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4879,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1642 32),Z5687,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2351 48),Z7047,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3317,Z7597,Z3317,Z3317⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5133,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨Z1852,Z5860,Z1852,Z1852⟩,⟨(R u113 Z2549 113),Z7158,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3510,(R Z7810 u123 123),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3825,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u32 Z1215 32),Z5323,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2047 48),Z6274,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2821,Z7326,Z2821,Z2821⟩⟩,⟨⟨Z501,Z4680,Z501,Z501⟩,⟨(R u21 Z1474 21),Z5499,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2230,Z6547,Z2230,Z2230⟩,⟨Z3018,(R Z7466 u123 123),Z3018,Z3018⟩⟩,⟨⟨(R Z697 u6 6),Z4935,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R u96 Z1658 96),Z5746,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2390 112),Z7069,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3339,Z7619,Z3339,Z3339⟩⟩,⟨⟨Z989,Z5181,Z989,Z989⟩,⟨Z1899,Z5934,Z1899,Z1899⟩,⟨(R Z2626 u123 123),Z7194,(R Z2626 u123 123),(R Z2626 u123 123)⟩,Z3614⟩⟩,⟨⟨⟨(R u70 (R Z299 u66 66) 70),Z3873,(R u70 (R Z299 u66 66) 70),(R u70 (R Z299 u66 66) 70)⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5380,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6324,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2840,Z7370,Z2840,Z2840⟩⟩,⟨⟨(R Z538 u9 9),Z4759,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u32 Z1534 32),Z5543,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2261 48),Z6588,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u125 (R Z3153 u121 121) 125),Z7496,(R u125 (R Z3153 u121 121) 125),(R u125 (R Z3153 u121 121) 125)⟩⟩,⟨⟨Z743,Z5046,Z743,Z743⟩,⟨(R Z1762 u66 66),Z5785,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u112 Z2433 112),Z7091,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3428,Z7748,Z3428,Z3428⟩⟩,⟨⟨(R u68 Z1029 68),Z5222,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨Z1956,Z6138,Z1956,Z1956⟩,⟨Z2673,(R Z7225 u123 123),Z2673,Z2673⟩,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z3658,(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R u21 Z1044 21),Z5231,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1962,Z6146,Z1962,Z1962⟩,⟨Z2678,Z7252,Z2678,Z2678⟩⟩,⟨⟨Z310,Z3878,Z310,Z310⟩,⟨(R u89 Z1336 89),Z5391,(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨(R (R Z2135 u73 73) u121 121),Z6334,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z2847,Z7377,Z2847,Z2847⟩⟩,⟨⟨Z555,Z4764,Z555,Z555⟩,⟨(R u96 Z1556 96),Z5555,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2279 112),Z6606,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R (R Z3179 u58 58) u61 61),Z7527,(R (R Z3179 u58 58) u61 61),(R (R Z3179 u58 58) u61 61)⟩⟩,⟨⟨Z768,Z5058,Z768,Z768⟩,⟨(R (R Z1786 u33 33) u51 51),Z5794,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2458 48),Z7100,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3437,Z7755,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3710,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1143 u85 85),Z5262,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z2001,Z6194,Z2001,Z2001⟩,⟨(R (R Z2757 u50 50) u53 53),Z7274,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z349,Z4152,Z349,Z349⟩,⟨(R Z1383 u25 25),Z5428,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨(R u122 Z2176 122),Z6376,(R u122 Z2176 122),(R u122 Z2176 122)⟩,⟨Z2887,Z7407,Z2887,Z2887⟩⟩,⟨⟨(R u68 Z605 68),Z4821,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u96 Z1601 96),Z5586,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u125 Z2331 125),Z6660,(R u125 Z2331 125),(R u125 Z2331 125)⟩,⟨(R u125 Z3253 125),(R Z7555 u123 123),(R u125 Z3253 125),(R u125 Z3253 125)⟩⟩,⟨⟨Z894,Z5096,Z894,Z894⟩,⟨Z1821,Z5835,Z1821,Z1821⟩,⟨(R u112 Z2483 112),Z7141,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3489,(R Z7785 u123 123),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z185 68),Z3794,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨(R Z1196 u85 85),Z5302,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2026,Z6254,Z2026,Z2026⟩,⟨Z2797,Z7311,Z2797,Z2797⟩⟩,⟨⟨(R u68 Z398 68),Z4512,(R u68 Z398 68),(R u68 Z398 68)⟩,⟨(R u96 Z1440 96),Z5484,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2204,Z6432,Z2204,Z2204⟩,⟨(R u122 (R Z2996 u121 121) 122),(R Z7451 u123 123),(R u122 (R Z2996 u121 121) 122),(R u122 (R Z2996 u121 121) 122)⟩⟩,⟨⟨Z660,Z4904,Z660,Z660⟩,⟨(R u96 Z1647 96),Z5697,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2362 48),Z7054,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3322,(R Z7603 u123 123),Z3322,Z3322⟩⟩,⟨⟨(R (R Z959 u17 17) u51 51),Z5141,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨(R u68 Z1859 68),Z5865,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u113 Z2554 113),(R Z7168 u123 123),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3522,Z7823,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3830,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u96 Z1229 96),Z5338,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2064 112),(R Z6288 u123 123),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2829,Z7354,Z2829,Z2829⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4732,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R u89 Z1504 89),Z5505,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R Z2240 u123 123),Z6556,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R Z3078 u58 58),Z7474,(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨(R u70 Z714 70),Z4973,(R u70 Z714 70),(R u70 Z714 70)⟩,⟨Z1712,Z5759,Z1712,Z1712⟩,⟨(R u48 Z2405 48),Z7076,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3392,Z7733,Z3392,Z3392⟩⟩,⟨⟨Z1004,Z5186,Z1004,Z1004⟩,⟨Z1924,Z6108,Z1924,Z1924⟩,⟨Z2648,Z7206,Z2648,Z2648⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81),Z3665,(R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81),(R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81)⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z5239,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨(R u70 Z1969 70),Z6153,(R u70 Z1969 70),(R u70 Z1969 70)⟩,⟨(R u125 (R u113 Z2712 113) 125),Z7258,(R u125 (R u113 Z2712 113) 125),(R u125 (R u113 Z2712 113) 125)⟩⟩,⟨⟨(R Z322 u5 5),Z3883,(R Z322 u5 5),(R Z322 u5 5)⟩,⟨(R u122 (R u89 Z1340 89) 122),Z5404,(R u122 (R u89 Z1340 89) 122),(R u122 (R u89 Z1340 89) 122)⟩,⟨Z2154,(R Z6343 u123 123),Z2154,Z2154⟩,⟨Z2864,Z7383,Z2864,Z2864⟩⟩,⟨⟨(R Z561 u73 73),Z4769,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u96 Z1561 96),Z5562,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2286 112),Z6616,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3184 u58 58),Z7534,(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩,⟨⟨Z774,Z5062,Z774,Z774⟩,⟨Z1796,Z5809,Z1796,Z1796⟩,⟨(R u48 Z2467 48),(R Z7105 u123 123),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3447,(R Z7764 u123 123),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3733,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u21 Z1160 21),Z5266,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2010,Z6201,Z2010,Z2010⟩,⟨Z2776,(R Z7285 u123 123),Z2776,Z2776⟩⟩,⟨⟨Z353,Z4176,Z353,Z353⟩,⟨(R u89 Z1398 89),Z5453,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨Z2180,Z6388,Z2180,Z2180⟩,⟨Z2892,Z7415,Z2892,Z2892⟩⟩,⟨⟨Z621,Z4851,Z621,Z621⟩,⟨(R u96 Z1605 96),Z5649,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u125 Z2338 125),(R Z6696 u123 123),(R u125 Z2338 125),(R u125 Z2338 125)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7588,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5104,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R Z1844 u4 4),Z5842,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u113 Z2506 113),Z7147,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3498,Z7797,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 (R Z189 u66 66) 68),Z3816,(R u68 (R Z189 u66 66) 68),(R u68 (R Z189 u66 66) 68)⟩,⟨(R Z1200 u85 85),Z5306,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u48 Z2032 48),Z6262,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z2810 u51 51) u53 53),Z7315,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z472,Z4612,Z472,Z472⟩,⟨(R u96 Z1450 96),Z5488,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2211,(R Z6444 u123 123),Z2211,Z2211⟩,⟨(R u57 Z3003 57),Z7456,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R Z667 u73 73),Z4916,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1651 96),Z5706,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2376 112),Z7060,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3326,Z7608,Z3326,Z3326⟩⟩,⟨⟨Z968,Z5146,Z968,Z968⟩,⟨Z1865,Z5872,Z1865,Z1865⟩,⟨(R u113 Z2558 113),Z7180,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3572,(R Z7844 u123 123),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u70 Z288 70),Z3860,(R u70 Z288 70),(R u70 Z288 70)⟩,⟨(R u96 Z1238 96),Z5359,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2073 112),Z6310,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2833,Z7358,Z2833,Z2833⟩⟩,⟨⟨Z518,Z4743,Z518,Z518⟩,⟨(R u32 Z1520 32),Z5524,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2247 48),Z6573,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u125 Z3135 125),(R Z7481 u123 123),(R u125 Z3135 125),(R u125 Z3135 125)⟩⟩,⟨⟨Z736,Z5001,Z736,Z736⟩,⟨(R (R Z1735 u33 33) u50 50),Z5767,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u48 Z2409 48),Z7082,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3397,Z7737,Z3397,Z3397⟩⟩,⟨⟨(R u68 Z1018 68),Z5197,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨Z1936,Z6116,Z1936,Z1936⟩,⟨Z2659,(R Z7213 u123 123),Z2659,Z2659⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨Z88,Z3672,Z88,Z88⟩,⟨(R u21 Z1100 21),Z5250,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1978,(R Z6162 u123 123),Z1978,Z1978⟩,⟨(R u125 (R u113 Z2724 113) 125),(R Z7263 u123 123),(R u125 (R u113 Z2724 113) 125),(R u125 (R u113 Z2724 113) 125)⟩⟩,⟨⟨Z334,Z4024,Z334,Z334⟩,⟨(R u122 Z1348 122),Z5414,(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨(R u122 Z2165 122),Z6362,(R u122 Z2165 122),(R u122 Z2165 122)⟩,⟨Z2869,(R Z7393 u123 123),Z2869,Z2869⟩⟩,⟨⟨Z568,Z4779,Z568,Z568⟩,⟨(R u32 Z1576 32),Z5574,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2302,Z6632,Z2302,Z2302⟩,⟨Z3228,Z7540,Z3228,Z3228⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5067,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1809,Z5814,Z1809,Z1809⟩,⟨(R u112 Z2475 112),Z7131,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3454,Z7772,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3758,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1173,Z5287,Z1173,Z1173⟩,⟨Z2018,Z6208,Z2018,Z2018⟩,⟨Z2782,Z7298,Z2782,Z2782⟩⟩,⟨⟨(R (R Z379 u4 4) u6 6),Z4220,(R (R Z379 u4 4) u6 6),(R (R Z379 u4 4) u6 6)⟩,⟨(R u32 Z1419 32),Z5471,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2189,Z6414,Z2189,Z2189⟩,⟨(R u122 Z2988 122),Z7419,(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4875,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1629 32),Z5671,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2343,Z7043,Z2343,Z2343⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7592,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z922,Z5116,Z922,Z922⟩,⟨(R u68 Z1848 68),Z5857,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u113 Z2513 113),Z7153,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3505,Z7803,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z3821,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u32 Z1209 32),Z5312,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2041 48),Z6268,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2817,Z7323,Z2817,Z2817⟩⟩,⟨⟨(R Z484 u9 9),Z4660,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u96 Z1457 96),Z5496,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2224,Z6540,Z2224,Z2224⟩,⟨(R u57 Z3011 57),Z7462,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z677,Z4929,Z677,Z677⟩,⟨(R u96 Z1655 96),Z5743,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2387 112),Z7064,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3333,Z7614,Z3333,Z3333⟩⟩,⟨⟨(R Z985 u81 81),Z5166,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5903,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2613 113),Z7188,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3595⟩⟩,⟨⟨⟨(R u70 (R Z295 u66 66) 70),Z3864,(R u70 (R Z295 u66 66) 70),(R u70 (R Z295 u66 66) 70)⟩,⟨(R u96 Z1247 96),Z5373,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u57 Z2086 57),Z6321,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2837,Z7365,Z2837,Z2837⟩⟩,⟨⟨(R Z533 u9 9),Z4754,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u32 Z1531 32),Z5529,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2255 48),Z6580,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u125 Z3147 125),Z7493,(R u125 Z3147 125),(R u125 Z3147 125)⟩⟩,⟨⟨Z740,Z5036,Z740,Z740⟩,⟨Z1750,Z5778,Z1750,Z1750⟩,⟨(R u112 Z2430 112),Z7088,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3420,Z7743,Z3420,Z3420⟩⟩,⟨⟨(R u68 Z1023 68),Z5217,(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨Z1951,Z6132,Z1951,Z1951⟩,⟨Z2670,Z7221,Z2670,Z2670⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3704,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u70 Z1137 70),Z5258,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1991,Z6176,Z1991,Z1991⟩,⟨Z2750,Z7268,Z2750,Z2750⟩⟩,⟨⟨Z344,Z4124,Z344,Z344⟩,⟨Z1368,Z5419,Z1368,Z1368⟩,⟨Z2169,Z6370,Z2169,Z2169⟩,⟨Z2878,Z7403,Z2878,Z2878⟩⟩,⟨⟨(R Z591 u4 4),Z4807,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u32 Z1581 32),Z5582,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R Z2318 u61 61),(R Z6645 u123 123),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R Z3235 u61 61),Z7547,(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5071,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1817,Z5824,Z1817,Z1817⟩,⟨(R u112 Z2479 112),Z7137,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3462,Z7778,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3762,(R u68 Z175 68),(R u68 Z175 68)⟩,⟨Z1192,Z5292,Z1192,Z1192⟩,⟨Z2022,(R Z6228 u123 123),Z2022,Z2022⟩,⟨Z2786,Z7303,Z2786,Z2786⟩⟩,⟨⟨(R u68 Z386 68),Z4240,(R u68 Z386 68),(R u68 Z386 68)⟩,⟨(R u32 Z1426 32),Z5476,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2198,Z6422,Z2198,Z2198⟩,⟨(R u122 Z2992 122),Z7446,(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨Z646,Z4894,Z646,Z646⟩,⟨(R u96 Z1643 96),Z5692,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2352 48),Z7048,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3318,Z7598,Z3318,Z3318⟩⟩,⟨⟨Z936,Z5137,Z936,Z936⟩,⟨(R u68 Z1854 68),Z5861,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u122 (R u113 Z2550 113) 122),Z7159,(R u122 (R u113 Z2550 113) 122),(R u122 (R u113 Z2550 113) 122)⟩,⟨Z3514,(R Z7813 u123 123),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3826,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 Z1216 32),Z5330,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2048 48),Z6276,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2822,Z7327,Z2822,Z2822⟩⟩,⟨⟨Z504,Z4688,Z504,Z504⟩,⟨(R (R Z1489 u25 25) u61 61),Z5501,(R (R Z1489 u25 25) u61 61),(R (R Z1489 u25 25) u61 61)⟩,⟨(R Z2236 u123 123),Z6548,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3052,Z7468,Z3052,Z3052⟩⟩,⟨⟨(R u70 Z702 70),Z4936,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5749,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2401,Z7072,Z2401,Z2401⟩,⟨Z3384,(R Z7621 u123 123),Z3384,Z3384⟩⟩,⟨⟨Z990,Z5182,Z990,Z990⟩,⟨Z1918,(R Z5946 u123 123),Z1918,Z1918⟩,⟨Z2628,Z7195,Z2628,Z2628⟩,Z3615⟩⟩,⟨⟨⟨Z300,Z3874,Z300,Z300⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5381,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨Z2110,Z6326,Z2110,Z2110⟩,⟨Z2841,Z7371,Z2841,Z2841⟩⟩,⟨⟨Z543,Z4760,Z543,Z543⟩,⟨(R u32 Z1535 32),Z5547,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2269 112),(R Z6594 u123 123),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u125 (R Z3154 u121 121) 125),(R Z7499 u123 123),(R u125 (R Z3154 u121 121) 125),(R u125 (R Z3154 u121 121) 125)⟩⟩,⟨⟨Z747,Z5050,Z747,Z747⟩,⟨(R Z1763 u66 66),Z5786,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u112 Z2434 112),(R Z7093 u123 123),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3430,Z7749,Z3430,Z3430⟩⟩,⟨⟨(R u68 Z1031 68),Z5224,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R u70 Z1957 70),Z6140,(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨Z2674,Z7248,Z2674,Z2674⟩,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3660,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z5232,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨(R u70 Z1963 70),Z6147,(R u70 Z1963 70),(R u70 Z1963 70)⟩,⟨Z2679,Z7253,Z2679,Z2679⟩⟩,⟨⟨Z319,Z3879,Z319,Z319⟩,⟨(R u122 (R u89 Z1337 89) 122),Z5393,(R u122 (R u89 Z1337 89) 122),(R u122 (R u89 Z1337 89) 122)⟩,⟨Z2136,Z6336,Z2136,Z2136⟩,⟨Z2852,Z7378,Z2852,Z2852⟩⟩,⟨⟨Z557,Z4765,Z557,Z557⟩,⟨(R u96 Z1557 96),Z5559,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2280 112),Z6608,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R (R Z3180 u58 58) u61 61),(R Z7529 u123 123),(R (R Z3180 u58 58) u61 61),(R (R Z3180 u58 58) u61 61)⟩⟩,⟨⟨Z771,Z5059,Z771,Z771⟩,⟨(R (R Z1788 u33 33) u51 51),Z5804,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R u48 Z2461 48),Z7101,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3439,(R Z7757 u123 123),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3713,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1148,Z5263,Z1148,Z1148⟩,⟨Z2006,Z6196,Z2006,Z2006⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7276 u123 123),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z350,Z4160,Z350,Z350⟩,⟨(R u89 Z1388 89),Z5429,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2177,Z6380,Z2177,Z2177⟩,⟨Z2888,(R Z7409 u123 123),Z2888,Z2888⟩⟩,⟨⟨(R u68 Z606 68),Z4827,(R u68 Z606 68),(R u68 Z606 68)⟩,⟨(R u96 Z1602 96),Z5597,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u125 Z2333 125),(R Z6668 u123 123),(R u125 Z2333 125),(R u125 Z2333 125)⟩,⟨(R Z3262 u123 123),Z7557,(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩,⟨⟨Z895,Z5097,Z895,Z895⟩,⟨Z1824,Z5836,Z1824,Z1824⟩,⟨(R u112 Z2484 112),(R Z7143 u123 123),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3491,Z7787,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z186 68),Z3795,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨(R Z1197 u85 85),Z5303,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2027,Z6256,Z2027,Z2027⟩,⟨Z2807,Z7312,Z2807,Z2807⟩⟩,⟨⟨Z459,Z4536,Z459,Z459⟩,⟨(R u96 Z1444 96),Z5485,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2205,Z6434,Z2205,Z2205⟩,⟨(R u122 (R Z2997 u121 121) 122),Z7453,(R u122 (R Z2997 u121 121) 122),(R u122 (R Z2997 u121 121) 122)⟩⟩,⟨⟨Z664,Z4909,Z664,Z664⟩,⟨(R u96 Z1648 96),Z5701,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2363 48),Z7055,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3323,Z7605,Z3323,Z3323⟩⟩,⟨⟨(R (R Z960 u17 17) u51 51),Z5143,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨(R u68 Z1860 68),Z5869,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u113 Z2555 113),Z7174,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3524,(R Z7825 u123 123),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u70 Z281 70),Z3831,(R u70 Z281 70),(R u70 Z281 70)⟩,⟨(R u96 Z1232 96),Z5339,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2065 112),Z6294,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2830,Z7355,Z2830,Z2830⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4733,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R u125 (R u89 Z1505 89) 125),Z5506,(R u125 (R u89 Z1505 89) 125),(R u125 (R u89 Z1505 89) 125)⟩,⟨(R Z2241 u123 123),(R Z6564 u123 123),(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R u122 Z3092 122),Z7475,(R u122 Z3092 122),(R u122 Z3092 122)⟩⟩,⟨⟨Z720,Z4992,Z720,Z720⟩,⟨Z1723,Z5760,Z1723,Z1723⟩,⟨(R u48 Z2406 48),Z7077,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3393,Z7734,Z3393,Z3393⟩⟩,⟨⟨(R Z1010 u4 4),Z5189,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨Z1925,Z6110,Z1925,Z1925⟩,⟨(R (R Z2649 u50 50) u51 51),Z7207,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3666,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z5242,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨(R u70 Z1970 70),Z6154,(R u70 Z1970 70),(R u70 Z1970 70)⟩,⟨(R u113 Z2713 113),Z7259,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z323 u5 5),Z3885,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨(R u89 Z1341 89),Z5405,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨(R Z2159 u58 58),(R Z6344 u123 123),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z2865,Z7384,Z2865,Z2865⟩⟩,⟨⟨(R Z562 u73 73),Z4770,(R Z562 u73 73),(R Z562 u73 73)⟩,⟨(R u32 Z1573 32),Z5563,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2287 112),(R Z6622 u123 123),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u125 (R u122 Z3189 122) 125),Z7535,(R u125 (R u122 Z3189 122) 125),(R u125 (R u122 Z3189 122) 125)⟩⟩,⟨⟨Z775,Z5064,Z775,Z775⟩,⟨Z1797,Z5811,Z1797,Z1797⟩,⟨(R u48 Z2471 48),Z7128,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3449,Z7769,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3739,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u21 Z1161 21),Z5267,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z2013,Z6202,Z2013,Z2013⟩,⟨Z2779,(R Z7288 u123 123),Z2779,Z2779⟩⟩,⟨⟨(R (R Z375 u4 4) u6 6),Z4196,(R (R Z375 u4 4) u6 6),(R (R Z375 u4 4) u6 6)⟩,⟨(R u89 Z1400 89),Z5464,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R u122 Z2181 122),(R Z6396 u123 123),(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨(R u57 (R u49 Z2907 49) 57),Z7416,(R u57 (R u49 Z2907 49) 57),(R u57 (R u49 Z2907 49) 57)⟩⟩,⟨⟨Z622,Z4854,Z622,Z622⟩,⟨(R u96 Z1606 96),Z5652,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2339,Z7037,Z2339,Z2339⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7589,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5107,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1845,Z5848,Z1845,Z1845⟩,⟨(R u113 Z2507 113),Z7148,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3500,Z7798,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 (R Z190 u66 66) 68),Z3817,(R u68 (R Z190 u66 66) 68),(R u68 (R Z190 u66 66) 68)⟩,⟨Z1201,Z5308,Z1201,Z1201⟩,⟨(R u48 Z2035 48),Z6264,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2811 u53 53),Z7316,(R Z2811 u53 53),(R Z2811 u53 53)⟩⟩,⟨⟨Z475,Z4620,Z475,Z475⟩,⟨(R u96 Z1451 96),Z5492,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2212,Z6534,Z2212,Z2212⟩,⟨Z3005,Z7457,Z3005,Z3005⟩⟩,⟨⟨(R Z669 u73 73),Z4923,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1652 96),Z5707,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2377 112),Z7061,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3327,(R Z7610 u123 123),Z3327,Z3327⟩⟩,⟨⟨Z971,Z5147,Z971,Z971⟩,⟨Z1871,Z5883,Z1871,Z1871⟩,⟨(R u113 Z2602 113),Z7181,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u70 Z289 70),Z3861,(R u70 Z289 70),(R u70 Z289 70)⟩,⟨(R u96 Z1242 96),Z5360,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2074 112),Z6314,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2834,(R Z7360 u123 123),Z2834,Z2834⟩⟩,⟨⟨Z519,Z4745,Z519,Z519⟩,⟨(R u32 Z1521 32),Z5525,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2248 48),Z6574,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u125 Z3139 125),(R Z7484 u123 123),(R u125 Z3139 125),(R u125 Z3139 125)⟩⟩,⟨⟨Z737,Z5007,Z737,Z737⟩,⟨(R (R Z1736 u33 33) u50 50),Z5768,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u48 Z2411 48),Z7085,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3399,(R Z7739 u123 123),Z3399,Z3399⟩⟩,⟨⟨Z1019,Z5203,Z1019,Z1019⟩,⟨Z1941,Z6118,Z1941,Z1941⟩,⟨Z2660,Z7217,Z2660,Z2660⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3675,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u21 Z1102 21),Z5253,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1988,(R Z6164 u123 123),Z1988,Z1988⟩,⟨Z2734,Z7265,Z2734,Z2734⟩⟩,⟨⟨Z336,Z4028,Z336,Z336⟩,⟨(R u122 Z1349 122),Z5415,(R u122 Z1349 122),(R u122 Z1349 122)⟩,⟨Z2166,Z6364,Z2166,Z2166⟩,⟨Z2870,Z7398,Z2870,Z2870⟩⟩,⟨⟨Z569,Z4780,Z569,Z569⟩,⟨(R u32 Z1578 32),Z5575,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2304,Z6636,Z2304,Z2304⟩,⟨Z3229,Z7542,Z3229,Z3229⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5068,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1813,Z5815,Z1813,Z1813⟩,⟨(R u112 Z2476 112),Z7132,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3455,(R Z7774 u123 123),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3759,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1180,Z5288,Z1180,Z1180⟩,⟨Z2019,Z6212,Z2019,Z2019⟩,⟨Z2783,Z7299,Z2783,Z2783⟩⟩,⟨⟨(R u70 (R u68 Z380 68) 70),Z4224,(R u70 (R u68 Z380 68) 70),(R u70 (R u68 Z380 68) 70)⟩,⟨(R u32 Z1420 32),Z5472,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2191,Z6416,Z2191,Z2191⟩,⟨(R u122 Z2989 122),(R Z7421 u123 123),(R u122 Z2989 122),(R u122 Z2989 122)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4877,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1636 32),Z5679,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2349 48),Z7045,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7593,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5122,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨Z1850,Z5858,Z1850,Z1850⟩,⟨(R u113 Z2516 113),Z7154,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3506,(R Z7806 u123 123),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z3823,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u32 Z1210 32),Z5313,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2044 48),Z6270,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2818,Z7324,Z2818,Z2818⟩⟩,⟨⟨Z497,Z4668,Z497,Z497⟩,⟨(R u96 Z1458 96),Z5497,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2226,Z6542,Z2226,Z2226⟩,⟨(R u57 Z3012 57),Z7463,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z678,Z4932,Z678,Z678⟩,⟨(R u96 Z1656 96),Z5744,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2388 112),(R Z7066 u123 123),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3335,(R Z7616 u123 123),Z3335,Z3335⟩⟩,⟨⟨(R Z986 u81 81),Z5172,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5922,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2614 113),Z7192,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3596⟩⟩,⟨⟨⟨(R u70 (R Z296 u66 66) 70),Z3866,(R u70 (R Z296 u66 66) 70),(R u70 (R Z296 u66 66) 70)⟩,⟨(R u89 Z1281 89),Z5374,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u57 Z2089 57),Z6322,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2838,Z7366,Z2838,Z2838⟩⟩,⟨⟨(R Z534 u9 9),Z4755,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u32 Z1532 32),Z5531,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2259 48),Z6584,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u125 Z3151 125),Z7494,(R u125 Z3151 125),(R u125 Z3151 125)⟩⟩,⟨⟨Z741,Z5042,Z741,Z741⟩,⟨(R Z1760 u66 66),Z5783,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u112 Z2431 112),Z7089,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3424,Z7744,Z3424,Z3424⟩⟩,⟨⟨(R u68 Z1025 68),Z5219,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨Z1953,Z6134,Z1953,Z1953⟩,⟨Z2671,Z7222,Z2671,Z2671⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3706,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u70 Z1138 70),Z5259,(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z1993,Z6180,Z1993,Z1993⟩,⟨Z2754,(R Z7270 u123 123),Z2754,Z2754⟩⟩,⟨⟨Z345,Z4136,Z345,Z345⟩,⟨Z1378,Z5422,Z1378,Z1378⟩,⟨(R u122 Z2170 122),Z6372,(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨Z2879,Z7404,Z2879,Z2879⟩⟩,⟨⟨(R u68 Z593 68),Z4808,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u32 Z1582 32),Z5583,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R Z2319 u61 61),(R Z6646 u123 123),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3236,Z7548,Z3236,Z3236⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5072,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1818,Z5825,Z1818,Z1818⟩,⟨(R u112 Z2480 112),Z7138,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3465,(R Z7780 u123 123),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3763,(R u68 Z176 68),(R u68 Z176 68)⟩,⟨Z1193,Z5293,Z1193,Z1193⟩,⟨Z2023,Z6234,Z2023,Z2023⟩,⟨Z2787,(R Z7305 u123 123),Z2787,Z2787⟩⟩,⟨⟨Z389,Z4392,Z389,Z389⟩,⟨(R u32 Z1430 32),Z5477,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2200,Z6424,Z2200,Z2200⟩,⟨(R u122 (R Z2993 u121 121) 122),Z7447,(R u122 (R Z2993 u121 121) 122),(R u122 (R Z2993 u121 121) 122)⟩⟩,⟨⟨Z653,Z4897,Z653,Z653⟩,⟨(R u96 Z1644 96),Z5694,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2359 48),Z7049,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3319,Z7599,Z3319,Z3319⟩⟩,⟨⟨Z942,Z5138,Z942,Z942⟩,⟨Z1856,Z5862,Z1856,Z1856⟩,⟨(R u113 Z2551 113),(R Z7161 u123 123),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3517,Z7818,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3827,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u32 Z1218 32),Z5332,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2050 48),Z6278,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2823,Z7328,Z2823,Z2823⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z4696,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R u89 Z1498 89),Z5502,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2237,Z6552,Z2237,Z2237⟩,⟨(R Z3074 u58 58),Z7469,(R Z3074 u58 58),(R Z3074 u58 58)⟩⟩,⟨⟨Z703,Z4965,Z703,Z703⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5753,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2402 48),Z7073,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3385,Z7623,Z3385,Z3385⟩⟩,⟨⟨Z991,Z5183,Z991,Z991⟩,⟨Z1920,Z6102,Z1920,Z1920⟩,⟨Z2645,Z7197,Z2645,Z2645⟩,Z3616⟩⟩,⟨⟨⟨Z305,Z3875,Z305,Z305⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5386,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R Z2130 u121 121),Z6328,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨Z2843,Z7372,Z2843,Z2843⟩⟩,⟨⟨Z544,Z4761,Z544,Z544⟩,⟨(R u96 Z1546 96),Z5548,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2273 112),(R Z6596 u123 123),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u125 (R Z3156 u121 121) 125),Z7522,(R u125 (R Z3156 u121 121) 125),(R u125 (R Z3156 u121 121) 125)⟩⟩,⟨⟨Z749,Z5053,Z749,Z749⟩,⟨Z1765,Z5787,Z1765,Z1765⟩,⟨(R u112 Z2435 112),Z7097,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3433,Z7750,Z3433,Z3433⟩⟩,⟨⟨(R u68 Z1034 68),Z5227,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨Z1958,Z6142,Z1958,Z1958⟩,⟨Z2675,Z7249,Z2675,Z2675⟩,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3661,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z5234,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨(R u70 Z1966 70),Z6148,(R u70 Z1966 70),(R u70 Z1966 70)⟩,⟨Z2680,(R Z7255 u123 123),Z2680,Z2680⟩⟩,⟨⟨Z320,Z3880,Z320,Z320⟩,⟨(R u89 Z1338 89),Z5394,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2141,(R Z6341 u123 123),Z2141,Z2141⟩,⟨Z2853,Z7379,Z2853,Z2853⟩⟩,⟨⟨(R Z559 u73 73),Z4766,(R Z559 u73 73),(R Z559 u73 73)⟩,⟨(R u96 Z1558 96),Z5560,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2281 112),Z6612,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R (R Z3181 u58 58) u61 61),Z7531,(R (R Z3181 u58 58) u61 61),(R (R Z3181 u58 58) u61 61)⟩⟩,⟨⟨Z772,Z5060,Z772,Z772⟩,⟨(R (R Z1789 u33 33) u51 51),Z5805,(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R u48 Z2465 48),Z7102,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3445,Z7759,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3716,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u21 Z1151 21),Z5264,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z2007,Z6198,Z2007,Z2007⟩,⟨Z2764,Z7278,Z2764,Z2764⟩⟩,⟨⟨Z351,Z4168,Z351,Z351⟩,⟨(R u89 Z1389 89),Z5430,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨(R u122 Z2178 122),Z6384,(R u122 Z2178 122),(R u122 Z2178 122)⟩,⟨Z2890,Z7413,Z2890,Z2890⟩⟩,⟨⟨Z614,Z4848,Z614,Z614⟩,⟨(R u96 Z1603 96),Z5603,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u125 Z2335 125),Z6676,(R u125 Z2335 125),(R u125 Z2335 125)⟩,⟨Z3264,(R Z7559 u123 123),Z3264,Z3264⟩⟩,⟨⟨(R Z904 u17 17),Z5101,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨Z1826,Z5837,Z1826,Z1826⟩,⟨(R u112 Z2485 112),Z7145,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3495,(R Z7789 u123 123),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3810,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R Z1198 u85 85),Z5304,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2028,Z6258,Z2028,Z2028⟩,⟨(R (R Z2808 u51 51) u53 53),Z7313,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨Z470,Z4576,Z470,Z470⟩,⟨(R u96 Z1445 96),Z5486,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2208,Z6436,Z2208,Z2208⟩,⟨(R u57 Z3000 57),Z7454,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z665 u73 73),Z4910,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1649 96),Z5702,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2364 48),Z7058,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3324,Z7606,Z3324,Z3324⟩⟩,⟨⟨(R (R Z962 u17 17) u51 51),Z5144,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨(R u68 Z1863 68),Z5870,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u122 (R u113 Z2556 113) 122),Z7178,(R u122 (R u113 Z2556 113) 122),(R u122 (R u113 Z2556 113) 122)⟩,⟨Z3525,(R Z7828 u123 123),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u70 Z282 70),Z3854,(R u70 Z282 70),(R u70 Z282 70)⟩,⟨(R u96 Z1235 96),Z5353,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2067 112),Z6296,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2831,Z7356,Z2831,Z2831⟩⟩,⟨⟨Z512,Z4736,Z512,Z512⟩,⟨(R u125 Z1508 125),Z5507,(R u125 Z1508 125),(R u125 Z1508 125)⟩,⟨Z2242,Z6570,Z2242,Z2242⟩,⟨(R Z3103 u123 123),(R Z7477 u123 123),(R Z3103 u123 123),(R Z3103 u123 123)⟩⟩,⟨⟨Z724,Z4994,Z724,Z724⟩,⟨Z1725,Z5764,Z1725,Z1725⟩,⟨(R u48 Z2407 48),Z7078,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3394,Z7735,Z3394,Z3394⟩⟩,⟨⟨(R Z1014 u4 4),Z5191,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨Z1930,Z6112,Z1930,Z1930⟩,⟨(R (R Z2651 u50 50) u51 51),Z7208,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3668,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1095,Z5243,Z1095,Z1095⟩,⟨Z1971,Z6155,Z1971,Z1971⟩,⟨(R u125 (R u113 Z2718 113) 125),Z7260,(R u125 (R u113 Z2718 113) 125),(R u125 (R u113 Z2718 113) 125)⟩⟩,⟨⟨(R Z326 u5 5),Z3886,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u122 (R u89 Z1342 89) 122),Z5406,(R u122 (R u89 Z1342 89) 122),(R u122 (R u89 Z1342 89) 122)⟩,⟨(R Z2162 u58 58),Z6350,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z2866,(R Z7386 u123 123),Z2866,Z2866⟩⟩,⟨⟨(R Z564 u73 73),Z4773,(R Z564 u73 73),(R Z564 u73 73)⟩,⟨(R u32 Z1574 32),Z5564,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2295,(R Z6623 u123 123),Z2295,Z2295⟩,⟨(R u125 Z3193 125),(R Z7537 u123 123),(R u125 Z3193 125),(R u125 Z3193 125)⟩⟩,⟨⟨Z777,Z5065,Z777,Z777⟩,⟨Z1798,Z5812,Z1798,Z1798⟩,⟨(R u112 Z2473 112),Z7129,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3451,Z7770,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3741,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u21 Z1164 21),Z5272,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2015,Z6203,Z2015,Z2015⟩,⟨Z2780,Z7293,Z2780,Z2780⟩⟩,⟨⟨(R Z377 u6 6),Z4200,(R Z377 u6 6),(R Z377 u6 6)⟩,⟨Z1403,Z5469,Z1403,Z1403⟩,⟨(R u122 Z2182 122),Z6410,(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R u122 Z2984 122),Z7417,(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨Z628,Z4865,Z628,Z628⟩,⟨(R u96 Z1607 96),Z5668,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u125 Z2340 125),Z7039,(R u125 Z2340 125),(R u125 Z2340 125)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7590,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5109,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1846,Z5849,Z1846,Z1846⟩,⟨(R u113 Z2509 113),(R Z7150 u123 123),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3501,Z7799,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 (R Z191 u66 66) 68),Z3818,(R u68 (R Z191 u66 66) 68),(R u68 (R Z191 u66 66) 68)⟩,⟨(R u32 Z1203 32),Z5309,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2038 48),Z6266,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z7318 u123 123),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨(R Z481 u9 9),Z4628,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨(R u96 Z1452 96),Z5493,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2217,Z6536,Z2217,Z2217⟩,⟨Z3006,(R Z7459 u123 123),Z3006,Z3006⟩⟩,⟨⟨(R Z670 u73 73),Z4926,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1653 96),Z5733,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2378 112),Z7062,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3328,Z7612,Z3328,Z3328⟩⟩,⟨⟨Z972,Z5151,Z972,Z972⟩,⟨Z1873,Z5887,Z1873,Z1873⟩,⟨(R u113 Z2604 113),Z7183,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u70 Z293 70),Z3862,(R u70 Z293 70),(R u70 Z293 70)⟩,⟨(R u96 Z1244 96),Z5362,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2083,Z6318,Z2083,Z2083⟩,⟨Z2835,Z7362,Z2835,Z2835⟩⟩,⟨⟨Z522,Z4751,Z522,Z522⟩,⟨(R u32 Z1522 32),Z5526,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2253 48),Z6575,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u125 Z3140 125),Z7491,(R u125 Z3140 125),(R u125 Z3140 125)⟩⟩,⟨⟨Z738,Z5015,Z738,Z738⟩,⟨(R (R Z1737 u33 33) u50 50),Z5775,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2428 112),Z7086,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3412,Z7741,Z3412,Z3412⟩⟩,⟨⟨(R u68 Z1021 68),Z5211,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R Z1948 u6 6),Z6120,(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨Z2662,Z7218,Z2662,Z2662⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3684,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u21 Z1104 21),Z5256,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z1989,Z6170,Z1989,Z1989⟩,⟨Z2748,Z7266,Z2748,Z2748⟩⟩,⟨⟨Z341,Z4032,Z341,Z341⟩,⟨(R u122 Z1353 122),Z5416,(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨Z2167,Z6366,Z2167,Z2167⟩,⟨Z2872,Z7401,Z2872,Z2872⟩⟩,⟨⟨Z588,Z4783,Z588,Z588⟩,⟨(R u32 Z1579 32),Z5576,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2310,Z6639,Z2310,Z2310⟩,⟨(R Z3232 u61 61),(R Z7544 u123 123),(R Z3232 u61 61),(R Z3232 u61 61)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5069,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1814,Z5816,Z1814,Z1814⟩,⟨(R u112 Z2477 112),Z7133,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3456,Z7776,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3760,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1181,Z5289,Z1181,Z1181⟩,⟨Z2020,Z6216,Z2020,Z2020⟩,⟨Z2784,Z7300,Z2784,Z2784⟩⟩,⟨⟨(R u70 Z382 70),Z4232,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨(R u32 Z1424 32),Z5473,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2193,Z6418,Z2193,Z2193⟩,⟨(R u122 Z2990 122),Z7444,(R u122 Z2990 122),(R u122 Z2990 122)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4878,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1638 32),Z5686,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2350 48),Z7046,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7595 u123 123),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5132,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R u68 Z1851 68),Z5859,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),(R Z7156 u123 123),(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩,⟨Z3509,Z7808,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z3824,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u32 Z1212 32),Z5321,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2045 48),Z6272,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2819,Z7325,Z2819,Z2819⟩⟩,⟨⟨Z498,Z4676,Z498,Z498⟩,⟨Z1466,Z5498,Z1466,Z1466⟩,⟨Z2228,Z6544,Z2228,Z2228⟩,⟨(R u57 Z3015 57),Z7464,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z695 u6 6),Z4933,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u96 Z1657 96),Z5745,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2389 112),Z7068,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3337,Z7618,Z3337,Z3337⟩⟩,⟨⟨(R Z988 u81 81),Z5173,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5930,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2617 113),Z7193,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u70 (R Z298 u66 66) 70),Z3868,(R u70 (R Z298 u66 66) 70),(R u70 (R Z298 u66 66) 70)⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z5376,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨(R u57 Z2095 57),Z6323,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2839,(R Z7368 u123 123),Z2839,Z2839⟩⟩,⟨⟨(R Z536 u9 9),Z4757,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u32 Z1533 32),Z5534,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2260 48),Z6586,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u125 (R Z3152 u121 121) 125),Z7495,(R u125 (R Z3152 u121 121) 125),(R u125 (R Z3152 u121 121) 125)⟩⟩,⟨⟨Z742,Z5045,Z742,Z742⟩,⟨(R Z1761 u66 66),Z5784,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u112 Z2432 112),Z7090,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3427,(R Z7746 u123 123),Z3427,Z3427⟩⟩,⟨⟨(R u68 Z1027 68),Z5221,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u70 Z1954 70),Z6136,(R u70 Z1954 70),(R u70 Z1954 70)⟩,⟨Z2672,Z7223,Z2672,Z2672⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3707,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u70 Z1140 70),Z5260,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1995,Z6182,Z1995,Z1995⟩,⟨(R (R Z2755 u50 50) u53 53),Z7272,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z347,Z4144,Z347,Z347⟩,⟨Z1380,Z5423,Z1380,Z1380⟩,⟨Z2171,Z6373,Z2171,Z2171⟩,⟨Z2882,Z7405,Z2882,Z2882⟩⟩,⟨⟨(R u68 Z599 68),Z4812,(R u68 Z599 68),(R u68 Z599 68)⟩,⟨(R u96 Z1599 96),Z5584,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u125 Z2327 125),(R Z6648 u123 123),(R u125 Z2327 125),(R u125 Z2327 125)⟩,⟨(R u125 Z3251 125),(R Z7550 u123 123),(R u125 Z3251 125),(R u125 Z3251 125)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5082,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1819,Z5832,Z1819,Z1819⟩,⟨(R u112 Z2481 112),Z7139,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3467,Z7782,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u68 Z177 68),Z3764,(R u68 Z177 68),(R u68 Z177 68)⟩,⟨Z1194,Z5298,Z1194,Z1194⟩,⟨Z2024,Z6236,Z2024,Z2024⟩,⟨Z2795,Z7307,Z2795,Z2795⟩⟩,⟨⟨(R u70 (R u68 Z391 68) 70),Z4396,(R u70 (R u68 Z391 68) 70),(R u70 (R u68 Z391 68) 70)⟩,⟨(R u32 Z1431 32),Z5478,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2202,Z6428,Z2202,Z2202⟩,⟨(R u122 (R Z2994 u121 121) 122),Z7448,(R u122 (R Z2994 u121 121) 122),(R u122 (R Z2994 u121 121) 122)⟩⟩,⟨⟨Z654,Z4900,Z654,Z654⟩,⟨(R u96 Z1645 96),Z5695,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2360 48),(R Z7051 u123 123),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3320,Z7600,Z3320,Z3320⟩⟩,⟨⟨(R Z957 u17 17),Z5139,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u68 Z1857 68),Z5863,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u113 Z2552 113),Z7163,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3519,Z7819,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3828,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u32 Z1219 32),Z5336,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2058 112),Z6280,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2827,(R Z7330 u123 123),Z2827,Z2827⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z4716,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R u125 (R u89 Z1499 89) 125),Z5503,(R u125 (R u89 Z1499 89) 125),(R u125 (R u89 Z1499 89) 125)⟩,⟨(R Z2238 u123 123),Z6554,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R Z3075 u58 58),Z7470,(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨(R u70 Z705 70),Z4967,(R u70 Z705 70),(R u70 Z705 70)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5757,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2403 48),Z7074,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3388,(R Z7625 u123 123),Z3388,Z3388⟩⟩,⟨⟨Z993,Z5184,Z993,Z993⟩,⟨Z1922,Z6104,Z1922,Z1922⟩,⟨Z2646,(R Z7200 u123 123),Z2646,Z2646⟩,Z3617⟩⟩,⟨⟨⟨Z308,Z3876,Z308,Z308⟩,⟨Z1307,Z5388,Z1307,Z1307⟩,⟨(R (R Z2133 u73 73) u121 121),Z6330,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨Z2844,Z7373,Z2844,Z2844⟩⟩,⟨⟨Z545,Z4762,Z545,Z545⟩,⟨(R u96 Z1547 96),Z5550,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2274 112),Z6602,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u125 (R Z3157 u121 121) 125),Z7523,(R u125 (R Z3157 u121 121) 125),(R u125 (R Z3157 u121 121) 125)⟩⟩,⟨⟨Z761,Z5055,Z761,Z761⟩,⟨Z1770,Z5788,Z1770,Z1770⟩,⟨(R u112 Z2436 112),Z7098,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3434,(R Z7752 u123 123),Z3434,Z3434⟩⟩,⟨⟨(R u68 Z1035 68),Z5229,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R u70 Z1959 70),Z6144,(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨Z2676,Z7250,Z2676,Z2676⟩,Z3654⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35064 ok35064)
