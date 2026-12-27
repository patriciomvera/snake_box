import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s37431 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178773) (lf 9002776801278559600660) (lf 90117)) (node (lf 97318121824393) (lf 9371765730346996776988) (lf 1098987168515031110) (lf 97318121824393)) (node (lf 4899528711) (lf 725160913396727822) (lf 4899528711) (lf 4899528711)) (node (lf 6376054815) (lf 6567788562548890320904) (lf 6376054815) (lf 6376054815))) (node (node (lf 42333143965709) (lf 3162443) (lf 9076680872263355498518) (lf 42333143965709)) (node (lf 855780147877691534) (lf 9371729710346070769708) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 130306155323595) (lf 765703206922960934) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906726091) (lf 9224479997138087886856) (lf 15906726091) (lf 15906726091))) (node (node (lf 7674638256168252833928) (lf 3473791) (lf 9076861025044543668262) (lf 7674638256168252833928)) (node (lf 105015642841255) (lf 8043618185729653817398) (lf 105015642841255) (lf 105015642841255)) (node (lf 185823505596499) (lf 945863684692525124) (lf 185823505596499) (lf 185823505596499)) (node (lf 136905641205941) (lf 882782500161093644) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 119859250970780) (lf 9371864802941729341456) (lf 909824988646293554) (lf 119859250970780)) (node (lf 9298010295745849426076) (lf 111061479989322) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 9076798002144061472918) (lf 141303753916520) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9372081034554964132026) (lf 8707628892800135020558) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 4764852231) (lf 3490077) (lf 9002893894868871446548) (lf 4764852231)) (node (lf 129204227498123) (lf 9371720695450234617886) (lf 111058057232458) (lf 129204227498123)) (node (lf 48933166948361) (lf 88520216395790) (lf 48933166948361) (lf 48933166948361)) (node (lf 663585) (lf 7231925392399170682888) (lf 663585) (lf 663585))) (node (node (lf 112711552966797) (lf 3391829) (lf 1125982378402840598) (lf 112711552966797)) (node (lf 11879653521) (lf 9371756733043346669614) (lf 11879653521) (lf 11879653521)) (node (lf 8707800064226900869260) (lf 141298385141798) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104127393965) (lf 7305577262904345001996) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 116558702772373) (lf 1144052856904466556) (lf 882798992835510314) (lf 116558702772373)) (node (lf 8120639541) (lf 9371864826031473524794) (lf 8120639541) (lf 8120639541)) (node (lf 102762974726248130400632852) (lf 945864784204152902) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8523800631) (lf 9076707888363561631756) (lf 8523800631) (lf 8523800631))) (node (node (lf 1302559) (lf 7895909108658213191704) (lf 9224471013028577312818) (lf 1302559)) (node (lf 17114325167) (lf 1157532865501102088) (lf 17114325167) (lf 17114325167)) (node (lf 16711885013) (lf 6272523563778688778248) (lf 16711885013) (lf 16711885013)) (node (lf 69827243729007) (lf 9076680867865308987406) (lf 69827243729007) (lf 69827243729007)))) (node (node (node (lf 79791760605864921497911300) (lf 3506477) (lf 945837292990906388) (lf 79791760605864921497911300)) (node (lf 15906218155) (lf 7896134291938117009438) (lf 9003074072938827055186) (lf 15906218155)) (node (lf 972891882211803272) (lf 1157536164841340948) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 9445732885817342951584) (lf 9224254817156718952456) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 96216999387275) (lf 3285391) (lf 8707664934791293583398) (lf 96216999387275)) (node (lf 31339638579221) (lf 8855364992568851546158) (lf 31339638579221) (lf 31339638579221)) (node (lf 114912858267791) (lf 141298653528106) (lf 114912858267791) (lf 114912858267791)) (node (lf 111225898279995991999184944) (lf 7305658327697637818380) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 118209782210711) (lf 9371648630159615164432) (lf 9002920928561263624234) (lf 118209782210711)) (node (lf 67623924949035) (lf 9372081006510169096264) (lf 67623924949035) (lf 67623924949035)) (node (lf 8117540287063797563540) (lf 945866983227408458) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 66528306077753) (lf 1107962482066833420) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 270367) (lf 7379517368183718068248) (lf 8707809066472044118084) (lf 270367)) (node (lf 1548465) (lf 1125988426656464904) (lf 1548465) (lf 1548465)) (node (lf 122610245066955) (lf 7231763262812585050120) (lf 122610245066955) (lf 122610245066955)) (node (lf 2105593) (lf 8707809036785230168078) (lf 2105593) (lf 2105593)))) (node (node (node (lf 5033287691) (lf 3473729) (lf 7748380190965030502422) (lf 5033287691)) (node (lf 61027123585067) (lf 9371783751342576058408) (lf 1108015258624966764) (lf 61027123585067)) (node (lf 8634004080183119200394) (lf 765700457405693974) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 860231) (lf 945830695921139720) (lf 860231) (lf 860231))) (node (node (lf 44531361898509) (lf 3473785) (lf 7748542329347709157414) (lf 44531361898509)) (node (lf 16443154581) (lf 9372026949020989390894) (lf 16443154581) (lf 16443154581)) (node (lf 5436416017) (lf 1157540564901183538) (lf 5436416017) (lf 5436416017)) (node (lf 16309182643) (lf 9076563773175485513740) (lf 16309182643) (lf 16309182643))) (node (node (lf 101715094446217) (lf 6715398548333900709904) (lf 9224471008630530801706) (lf 101715094446217)) (node (lf 9224227824150620029098) (lf 9372026971011221946454) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 135804250415303) (lf 1157554860700041298) (lf 135804250415303) (lf 135804250415303)) (node (lf 69827243499579) (lf 7305586271203111387150) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1368103) (lf 7526983236581629083676) (lf 9076897070334237114436) (lf 1368103)) (node (lf 46734412128261) (lf 1157536164304470028) (lf 46734412128261) (lf 46734412128261)) (node (lf 8389369885) (lf 666607518621007880) (lf 8389369885) (lf 8389369885)) (node (lf 3547567) (lf 675621314945531924) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 872488965) (lf 3162391) (lf 7748434233061047418900) (lf 872488965)) (node (lf 828759099802173576) (lf 7600977378459460927516) (lf 9003074066341757288518) (lf 828759099802173576)) (node (lf 118211393167559) (lf 747686058359308302) (lf 118211393167559) (lf 118211393167559)) (node (lf 17114587355) (lf 8707610875103090622472) (lf 17114587355) (lf 17114587355))) (node (node (lf 42334217805837) (lf 3342667) (lf 9076689879462610255894) (lf 42334217805837)) (node (lf 3288702993) (lf 7527172396562072010796) (lf 3288702993) (lf 3288702993)) (node (lf 112713566560397) (lf 882796797234806822) (lf 112713566560397) (lf 112713566560397)) (node (lf 15772246187) (lf 7231763265011608305676) (lf 15772246187) (lf 15772246187))) (node (node (lf 46731190542357) (lf 900827139535339566) (lf 9076897053841562697766) (lf 46731190542357)) (node (lf 135801968418983) (lf 9371846809433940754486) (lf 135801968418983) (lf 135801968418983)) (node (lf 8929206034056162730178) (lf 1062957275004371012) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 9298276040563618513076) (lf 7453376395475658784780) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 51129237020685) (lf 9150539902853831098384) (lf 945853785665323058) (lf 51129237020685)) (node (lf 8523341879) (lf 725156514947497992) (lf 8523341879) (lf 8523341879)) (node (lf 8120901719) (lf 1157559260491448428) (lf 8120901719) (lf 8120901719)) (node (lf 68727732084845) (lf 7231925395697705566222) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 1122313) (lf 3211559) (lf 891794097059708948) (lf 1122313)) (node (lf 1053944578930204810) (lf 8043564129339985739806) (lf 1062960570116702282) (lf 1053944578930204810)) (node (lf 99135754527527676485861384) (lf 1107974028549603342) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1827025) (lf 801715507442368520) (lf 1827025) (lf 1827025))) (node (node (lf 918828892453707914) (lf 3391835) (lf 7231889380094826070054) (lf 918828892453707914)) (node (lf 1378133375436881971) (lf 8855256906177794457646) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 1695823) (lf 1125991177113255974) (lf 1695823) (lf 1695823)) (node (lf 9298240007368015970476) (lf 8707529812508821061644) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1237015) (lf 6715299469142098378768) (lf 7453376411968333201450) (lf 1237015)) (node (lf 12416639157) (lf 9298239979323086733370) (lf 12416639157) (lf 12416639157)) (node (lf 121510330785941) (lf 108860309045318) (lf 121510330785941) (lf 121510330785941)) (node (lf 136905775538391) (lf 9002956940865608237068) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 10551960982613844549654) (lf 7379409281792660979736) (lf 8707755023276515573828) (lf 10551960982613844549654)) (node (lf 516145) (lf 945844441561317384) (lf 516145) (lf 516145)) (node (lf 16711884953) (lf 7453115184498247565320) (lf 16711884953) (lf 16711884953)) (node (lf 140204310257855) (lf 891790798524825614) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 110512261177481) (lf 3227955) (lf 1107966880113295380) (lf 110512261177481)) (node (lf 15906250925) (lf 8043744273325080887326) (lf 9224471030620763357266) (lf 15906250925)) (node (lf 1486230763086635018) (lf 141297177133076) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 1990891) (lf 8707754990291166740488) (lf 1990891) (lf 1990891))) (node (node (lf 96217938911371) (lf 3457393) (lf 7748515307749944885286) (lf 96217938911371)) (node (lf 12416622771) (lf 9150539919346505515054) (lf 12416622771) (lf 12416622771)) (node (lf 999913480378728646) (lf 1098971778372239402) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 140753663525040) (lf 8707610877302113878028) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 963870386419859607) (lf 7526983229984559317008) (lf 9002956957358282653738) (lf 963870386419859607)) (node (lf 138001394393267) (lf 9371900864724097204300) (lf 138001394393267) (lf 138001394393267)) (node (lf 9003002018649834291348) (lf 1062960573539254346) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 113643749955258445145505848) (lf 9224479999337111142412) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1319071) (lf 7896107267041817853976) (lf 9224317900536851087428) (lf 1319071)) (node (lf 1515681) (lf 1157506477490077708) (lf 1515681) (lf 1515681)) (node (lf 14698569931) (lf 639585920856735752) (lf 14698569931) (lf 14698569931)) (node (lf 3195139) (lf 78072708399118) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11476770955) (lf 3178821) (lf 7231889371298733047830) (lf 11476770955)) (node (lf 97318524510375) (lf 8855364989270316662824) (lf 1126035154961088622) (lf 97318524510375)) (node (lf 44535388921925) (lf 909809593067249686) (lf 44535388921925) (lf 44535388921925)) (node (lf 909351) (lf 1062924286098735112) (lf 909351) (lf 909351))) (node (node (lf 82209907356971112272592904) (lf 3244411) (lf 8707809049979369701414) (lf 82209907356971112272592904)) (node (lf 65424767508519) (lf 7896026217641687826484) (lf 65424767508519) (lf 65424767508519)) (node (lf 16174948559) (lf 1157554858552557618) (lf 16174948559) (lf 16174948559)) (node (lf 68727597867061) (lf 7453286323483111211020) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 7969822190145161576584) (lf 8043564121643404345360) (lf 7748515314347014651954) (lf 7969822190145161576584)) (node (lf 4094009373) (lf 9298239996915272777818) (lf 4094009373) (lf 4094009373)) (node (lf 135804653068499) (lf 1157559258746617938) (lf 135804653068499) (lf 135804653068499)) (node (lf 140204713140459) (lf 675618016813301774) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 3691307015) (lf 9371657643955939688476) (lf 8707773038774536716358) (lf 3691307015)) (node (lf 1459212463857246212) (lf 141296640262156) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 14832853149) (lf 9076464691784659927048) (lf 14832853149) (lf 14832853149)) (node (lf 3326217) (lf 7305658332095684329492) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 4630618117) (lf 3408153) (lf 9002812830075578630164) (lf 4630618117)) (node (lf 1342097980676988938) (lf 9371873816738053865500) (lf 1126008766681956422) (lf 1342097980676988938)) (node (lf 117661570228418) (lf 801729253887852558) (lf 117661570228418) (lf 117661570228418)) (node (lf 14967038111) (lf 7305676339897124077576) (lf 14967038111) (lf 14967038111))) (node (node (lf 95117487743115) (lf 3359055) (lf 945838392099880982) (lf 95117487743115)) (node (lf 7583703057) (lf 8855364991469339918380) (lf 7583703057) (lf 7583703057)) (node (lf 114912724033677) (lf 1157536166049300518) (lf 114912724033677) (lf 114912724033677)) (node (lf 68727060930605) (lf 639588119879991308) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10182981046451145187332) (lf 927851487487967304) (lf 801734199542693930) (lf 10182981046451145187332)) (node (lf 135801968320663) (lf 8043744286519220420662) (lf 135801968320663) (lf 135801968320663)) (node (lf 1089990970954113218) (lf 1098986072023400516) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 9298276040562678857908) (lf 891789699415851020) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10537312397) (lf 9371927853336512643088) (lf 97863917699122) (lf 10537312397)) (node (lf 12819325111) (lf 725160912994074632) (lf 12819325111) (lf 12819325111)) (node (lf 8120901705) (lf 141303753916526) (lf 8120901705) (lf 8120901705)) (node (lf 114852675792886373586534460) (lf 8707664921597154050062) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 40133315338245) (lf 3162411) (lf 9224263830953043476500) (lf 40133315338245)) (node (lf 33538124898317) (lf 7896017198347805163550) (lf 1126010965705211978) (lf 33538124898317)) (node (lf 114912455614601) (lf 747686058761961492) (lf 114912455614601) (lf 114912455614601)) (node (lf 1810641) (lf 7305793433487435923464) (lf 1810641) (lf 1810641))) (node (node (lf 43432789811215) (lf 3440993) (lf 765703203097755686) (lf 43432789811215)) (node (lf 102816619602099) (lf 7896044228741662457902) (lf 102816619602099) (lf 102816619602099)) (node (lf 43435743043599) (lf 882798996258062378) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584210991) (lf 9224038646573628030988) (lf 7584210991) (lf 7584210991))) (node (node (lf 47832447000599) (lf 7895891089861657165840) (lf 891806192090267690) (lf 47832447000599)) (node (lf 12416622761) (lf 9372080998813587701818) (lf 12416622761) (lf 12416622761)) (node (lf 134704738771141) (lf 108862456578118) (lf 134704738771141) (lf 134704738771141)) (node (lf 140204310192311) (lf 76973196771340) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 12819095703) (lf 9371702677753190219800) (lf 9224263857341322543172) (lf 12819095703)) (node (lf 1056817) (lf 1062938031873163272) (lf 1056817) (lf 1056817)) (node (lf 67626341195859) (lf 9002641686692668473352) (lf 67626341195859) (lf 67626341195859)) (node (lf 1153061708849987774) (lf 9076689875064563744782) (lf 1153061708849987774) (lf 1153061708849987774)))) (node (node (node (lf 109962438246537) (lf 3391797) (lf 9224434967738883866644) (lf 109962438246537)) (node (lf 15906218125) (lf 7600842277067709333544) (lf 1126029657402867816) (lf 15906218125)) (node (lf 113813212455051) (lf 141297177182228) (lf 113813212455051) (lf 113813212455051)) (node (lf 16443613413) (lf 9224263824355973709832) (lf 16443613413) (lf 16443613413))) (node (node (lf 783713206245908618) (lf 3178869) (lf 9076680881059448520742) (lf 783713206245908618)) (node (lf 12148170901) (lf 9298122879135705120814) (lf 12148170901) (lf 12148170901)) (node (lf 5436465229) (lf 1125993376136511530) (lf 5436465229) (lf 5436465229)) (node (lf 16846332147) (lf 6567806579146423091212) (lf 16846332147) (lf 16846332147))) (node (node (lf 31337759301653) (lf 9371657637358869921808) (lf 1098971775352242218) (lf 31337759301653)) (node (lf 12819325107) (lf 9150666037728258162766) (lf 12819325107) (lf 12819325107)) (node (lf 52232641470487) (lf 1157559258209747018) (lf 52232641470487) (lf 52232641470487)) (node (lf 1153058410315284664) (lf 7748299121773691174926) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12148121769) (lf 8043708241229526974488) (lf 1107993268392362052) (lf 12148121769)) (node (lf 2105505) (lf 765700456734605324) (lf 2105505) (lf 2105505)) (node (lf 6241869909) (lf 9076437670186895654920) (lf 6241869909) (lf 6241869909)) (node (lf 3293443) (lf 1062927584767868942) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13624270987) (lf 3342661) (lf 7305712376390724501526) (lf 13624270987)) (node (lf 96218744414351) (lf 9371927866530652176424) (lf 96218744414351) (lf 96218744414351)) (node (lf 59928551710733) (lf 141297311350806) (lf 59928551710733) (lf 59928551710733)) (node (lf 8121098345) (lf 1125974681821446152) (lf 8121098345) (lf 8121098345))) (node (node (lf 97316511015053) (lf 3391869) (lf 9224317884044176670758) (lf 97316511015053)) (node (lf 65424633258007) (lf 9371864822732938641460) (lf 65424633258007) (lf 65424633258007)) (node (lf 14027432081) (lf 1157559256599134258) (lf 14027432081) (lf 14027432081)) (node (lf 1675407239156768820) (lf 801717706868277260) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 14698143901) (lf 8043600150440423374864) (lf 9002893911361545863218) (lf 14698143901)) (node (lf 12685107373) (lf 9372081016405773746266) (lf 12685107373) (lf 12685107373)) (node (lf 135804653068487) (lf 1157562557281550418) (lf 135804653068487) (lf 135804653068487)) (node (lf 139105067163835) (lf 7748380186566983991310) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 11678318759) (lf 7600833263271384809500) (lf 945864780378947654) (lf 11678318759)) (node (lf 8412670172896167502018) (lf 141296640311308) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16980353229) (lf 7305586267904576503816) (lf 16980353229) (lf 16980353229)) (node (lf 3162383) (lf 747678909386244116) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 2617319431) (lf 3375389) (lf 7748515297854340235284) (lf 2617319431)) (node (lf 96218878664843) (lf 9372080982320913285148) (lf 945866979402203210) (lf 96218878664843)) (node (lf 57729259987013) (lf 945844441963970574) (lf 57729259987013) (lf 57729259987013)) (node (lf 778329) (lf 8707628889501600137224) (lf 778329) (lf 778329))) (node (node (lf 112711552835723) (lf 3227987) (lf 9224317875248083648534) (lf 112711552835723)) (node (lf 16174686383) (lf 9372080991117006307372) (lf 16174686383) (lf 16174686383)) (node (lf 130305886822541) (lf 141298385092646) (lf 130305886822541) (lf 130305886822541)) (node (lf 1639371844329504812) (lf 6124985642184786214924) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 117108525703317) (lf 963886881576763476) (lf 7453367404769078444074) (lf 117108525703317)) (node (lf 9076653869361651826838) (lf 9372062982216054931510) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 64327135158293) (lf 1126007669787672644) (lf 64327135158293) (lf 64327135158293)) (node (lf 69827109511223) (lf 7748542315054057996300) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 14832345229) (lf 9372080975723843518480) (lf 9003074055346641010738) (lf 14832345229)) (node (lf 12819292335) (lf 765700456466169864) (lf 12819292335) (lf 12819292335)) (node (lf 14564384969) (lf 5239505895649074839560) (lf 14564384969) (lf 14564384969)) (node (lf 9445872513900345131196) (lf 7748515294555805351950) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 40134926016521) (lf 3309867) (lf 9002920916466635718676) (lf 40134926016521)) (node (lf 11879686315) (lf 7600959365160463040542) (lf 1098993765584797778) (lf 11879686315)) (node (lf 7969930299079227113608) (lf 1157532866306408468) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 2105561) (lf 8707745983091911983112) (lf 2105561) (lf 2105561))) (node (node (lf 81604190059559036492267526) (lf 3178861) (lf 9076563787469136674854) (lf 81604190059559036492267526)) (node (lf 133053122248883) (lf 8855337970971087274030) (lf 133053122248883) (lf 133053122248883)) (node (lf 61028197523471) (lf 1157536166317735978) (lf 61028197523471) (lf 61028197523471)) (node (lf 8523735087) (lf 675616917301673996) (lf 8523735087) (lf 8523735087))) (node (node (lf 10256777044238889312262) (lf 7379400270195359711248) (lf 7748542331546732412970) (lf 10256777044238889312262)) (node (lf 16711622825) (lf 9371873840927309676616) (lf 16711622825) (lf 16711622825)) (node (lf 121510330671253) (lf 1107994370789785670) (lf 121510330671253) (lf 121510330671253)) (node (lf 1144050661371592886) (lf 1062926485256241164) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 14966841503) (lf 7600842268271616311320) (lf 9002920942854914785348) (lf 14966841503)) (node (lf 1564849) (lf 1098966828892192776) (lf 1564849) (lf 1564849)) (node (lf 121510733439179) (lf 5534662808028219293704) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056889) (lf 8707773007988211138574) (lf 1056889) (lf 1056889)))) (node (node (node (lf 1006739467) (lf 3350935) (lf 9076897043945958047764) (lf 1006739467)) (node (lf 26941189349415) (lf 8043618178033072422952) (lf 1108019656671527016) (lf 26941189349415)) (node (lf 120410416439435) (lf 1125988427461771284) (lf 120410416439435) (lf 120410416439435)) (node (lf 2007269) (lf 9076707886164538376200) (lf 2007269) (lf 2007269))) (node (node (lf 927837191354310794) (lf 3252619) (lf 891803992664358950) (lf 927837191354310794)) (node (lf 16443187381) (lf 9298140893534214635566) (lf 16443187381) (lf 16443187381)) (node (lf 5436448841) (lf 891810593559330866) (lf 5436448841) (lf 5436448841)) (node (lf 16577880275) (lf 7748398199865981878284) (lf 16577880275) (lf 16577880275))) (node (node (lf 84628054252200188107194376) (lf 7527046280379342618640) (lf 9076861027243566923818) (lf 84628054252200188107194376)) (node (lf 12550824107) (lf 9372026969911710318676) (lf 12550824107) (lf 12550824107)) (node (lf 65427317907479) (lf 1157562556744679498) (lf 65427317907479) (lf 65427317907479)) (node (lf 2056315) (lf 9076464695083194810382) (lf 2056315) (lf 2056315))) (node (node (lf 125356406571176) (lf 9372062965723380514840) (lf 9076861041537218084932) (lf 125356406571176)) (node (lf 1663171) (lf 882794047046451212) (lf 1663171) (lf 1663171)) (node (lf 6241820749) (lf 6567707497755597504520) (lf 6241820749) (lf 6241820749)) (node (lf 3416479) (lf 1125977980356378638) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1155085) (lf 3424585) (lf 7748515298953851863062) (lf 1155085)) (node (lf 855780697969082534) (lf 7527055302971760164908) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 59929625468941) (lf 1107974029086474262) (lf 59929625468941) (lf 59929625468941)) (node (lf 66528037642281) (lf 9224434961141814099976) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 6493974569610265067656) (lf 3506557) (lf 1107976775717945382) (lf 6493974569610265067656)) (node (lf 101717107957927) (lf 9371927873127721943092) (lf 101717107957927) (lf 101717107957927)) (node (lf 50033618231379) (lf 891820489163980868) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104664576181) (lf 7453367388276404027404) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14698143883) (lf 7527172381168909221904) (lf 891810590136778802) (lf 14698143883)) (node (lf 12685058205) (lf 88519813898248) (lf 12685058205) (lf 12685058205)) (node (lf 9076798002144061571270) (lf 8657944680) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 138004481663163) (lf 7231889366900686536718) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 10920940896786848227336) (lf 8043564128240474112028) (lf 9076743949046417866822) (lf 10920940896786848227336)) (node (lf 1026937276964839618) (lf 1107974028415385612) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 6376087631) (lf 675614718278418440) (lf 6376087631) (lf 6376087631)) (node (lf 3440913) (lf 7453250299084138692628) (lf 3440913) (lf 3440913)))))) (node (node (node (node (node (lf 141837671120900) (lf 3227925) (lf 9076563777573532024852) (lf 141837671120900)) (node (lf 101716168335497) (lf 7527109337371195686940) (lf 1107994367903989830) (lf 101716168335497)) (node (lf 5839118407) (lf 1157506477624295438) (lf 5839118407) (lf 5839118407)) (node (lf 6375989279) (lf 7231871349203642138632) (lf 6375989279) (lf 6375989279))) (node (node (lf 42334217707533) (lf 3244363) (lf 7453376400973216923670) (lf 42334217707533)) (node (lf 3288719405) (lf 7822230229749414133804) (lf 3288719405) (lf 3288719405)) (node (lf 114912724082829) (lf 1157518573862993958) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906726059) (lf 5460875833932270125068) (lf 15906726059) (lf 15906726059))) (node (node (lf 1220629) (lf 3506559) (lf 1098969576329035814) (lf 1220629)) (node (lf 105015642841239) (lf 9297996782744185028662) (lf 105015642841239) (lf 105015642841239)) (node (lf 120410953392339) (lf 1157540566109143108) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905641074869) (lf 9002893890470824935436) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 119859250954378) (lf 7896134284241535614992) (lf 9002920932959310135346) (lf 119859250954378)) (node (lf 4228341815) (lf 141301337702433) (lf 4228341815) (lf 4228341815)) (node (lf 9076798001593970114710) (lf 141304022384744) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9298289549712696230074) (lf 765690009360875534) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 2617434119) (lf 3359007) (lf 9224254823753788719124) (lf 2617434119)) (node (lf 102816082649227) (lf 6715398556030482104350) (lf 1098989367538286666) (lf 102816082649227)) (node (lf 57729259970569) (lf 141296774529038) (lf 57729259970569) (lf 57729259970569)) (node (lf 106390194915959185433296928) (lf 7305712368694143107080) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 774704907479523466) (lf 3424597) (lf 1098960780236013590) (lf 774704907479523466)) (node (lf 16174686377) (lf 7379517380278345973806) (lf 16174686377) (lf 16174686377)) (node (lf 8707854109071898132620) (lf 1157559255793827878) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9298240007368016167116) (lf 7453151215494289850380) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 116560313385109) (lf 5756068777307456864272) (lf 9002893906963499352106) (lf 116560313385109)) (node (lf 3825541145) (lf 8855419042361449857082) (lf 3825541145) (lf 3825541145)) (node (lf 102762974726248130400518164) (lf 1157540566243360838) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 69826975031351) (lf 945832894541742092) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 52228882882575) (lf 8043483061248158040088) (lf 7453376426261984362564) (lf 52228882882575)) (node (lf 17114325151) (lf 891801246032773128) (lf 17114325151) (lf 17114325151)) (node (lf 14564368537) (lf 6567671468958578475016) (lf 14564368537) (lf 14564368537)) (node (lf 115457138711701987074490430) (lf 9224254820455253835790) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 79791760605869319544422404) (lf 3408175) (lf 9076743921558627172372) (lf 79791760605869319544422404)) (node (lf 103915460059277) (lf 8043708244528061857822) (lf 9076861049233799479378) (lf 103915460059277)) (node (lf 1663051) (lf 945844442366623764) (lf 1663051) (lf 1663051)) (node (lf 1925349) (lf 7453376393276635529224) (lf 1925349) (lf 1925349))) (node (node (lf 96217938927759) (lf 3375473) (lf 801732000519438374) (lf 96217938927759)) (node (lf 33538661834773) (lf 9150512897748741242926) (lf 33538661834773) (lf 33538661834773)) (node (lf 122609439695047) (lf 1062942981353209898) (lf 122609439695047) (lf 122609439695047)) (node (lf 111225898279995991998988336) (lf 7453232280287582666764) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 100066162573463) (lf 6346391609265000529936) (lf 9076707904856236048426) (lf 100066162573463)) (node (lf 11585104751533025091626) (lf 8855365009061525962828) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 9003002018649834406036) (lf 1157540566511796298) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 113643749955258445950943320) (lf 1125976880844750860) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 270365) (lf 9371765728147973521432) (lf 945863681269973060) (lf 270365)) (node (lf 1548449) (lf 725157614727577612) (lf 1548449) (lf 1548449)) (node (lf 14967070931) (lf 7305550239107557474312) (lf 14967070931) (lf 14967070931)) (node (lf 2105585) (lf 945833994456023054) (lf 2105585) (lf 2105585)))) (node (node (node (lf 5033517067) (lf 3506497) (lf 747680008495218710) (lf 5033517067)) (node (lf 61026049810447) (lf 7600959370658021179432) (lf 1126029657402884204) (lf 61026049810447)) (node (lf 8634058123378647646346) (lf 801729254424723478) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 860199) (lf 9002956938666584981512) (lf 860199) (lf 860199))) (node (node (lf 26939175854089) (lf 3506553) (lf 909818391173873702) (lf 26939175854089)) (node (lf 9002857885867424759956) (lf 9298276001523035996206) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 7583965201) (lf 97867340251186) (lf 7583965201) (lf 7583965201)) (node (lf 9224480056519836713138) (lf 9224137725765430362124) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 119307280490633) (lf 7379481334988652527632) (lf 9224480015829785559082) (lf 119307280490633)) (node (lf 4094124061) (lf 9372062999808240975958) (lf 4094124061) (lf 4094124061)) (node (lf 119311441649815) (lf 115459526344786) (lf 119311441649815) (lf 119311441649815)) (node (lf 1702429936701104186) (lf 7453160223793056235534) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 30239724216359) (lf 7600770212876601507868) (lf 9224471022924181962820) (lf 30239724216359)) (node (lf 1459212463857270853) (lf 945844441829752844) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14832853205) (lf 8707529810309797806088) (lf 14832853205) (lf 14832853205)) (node (lf 3383707) (lf 675621315348185108) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1409359877) (lf 3211543) (lf 801722104512135188) (lf 1409359877)) (node (lf 1400875) (lf 7822338307344378200092) (lf 9224434995226674561094) (lf 1400875)) (node (lf 963883583378350274) (lf 1157516373229092878) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 14967070879) (lf 747672312316477448) (lf 14967070879) (lf 14967070879))) (node (node (lf 81000833945388945089052676) (lf 3391821) (lf 9224263832052555104278) (lf 81000833945388945089052676)) (node (lf 7583703085) (lf 7600977387255553949740) (lf 7583703085) (lf 7583703085)) (node (lf 130306960629963) (lf 1157532867514368038) (lf 130306960629963) (lf 130306960629963)) (node (lf 1126029664986939562) (lf 7305550241306580729868) (lf 1126029664986939562) (lf 1126029664986939562))) (node (node (lf 46732801155093) (lf 927848737299611694) (lf 7453286339975785627690) (lf 46732801155093)) (node (lf 135801968418967) (lf 9371864823832450269238) (lf 135801968418967) (lf 135801968418967)) (node (lf 981902380739748034) (lf 1157554859760517188) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 9298276040563618382004) (lf 7748524300655548481548) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 10478164998020239958036) (lf 8043744265628499492880) (lf 9002956961756329164850) (lf 10478164998020239958036)) (node (lf 4228243487) (lf 1157502079175065608) (lf 4228243487) (lf 4228243487)) (node (lf 5973385289) (lf 1157560360003092588) (lf 5973385289) (lf 5973385289)) (node (lf 68727732084797) (lf 7305712371992677990414) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 40133315338247) (lf 3309863) (lf 8707754996888236507156) (lf 40133315338247)) (node (lf 1053944579064422538) (lf 8855220868584682405918) (lf 9003074068540780544074) (lf 1053944579064422538)) (node (lf 114912455614661) (lf 1157560353694859278) (lf 114912455614661) (lf 114912455614661)) (node (lf 2105567) (lf 8707664918298619166728) (lf 2105567) (lf 2105567))) (node (node (lf 918828892453732493) (lf 3318163) (lf 7305676356389798494246) (lf 918828892453732493)) (node (lf 168228903354419) (lf 9150404811357684154414) (lf 168228903354419) (lf 168228903354419)) (node (lf 44535523139599) (lf 1157562554328760358) (lf 44535523139599) (lf 44535523139599)) (node (lf 9298226494919463764140) (lf 666609718046916620) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 17044108140551) (lf 7526956208386795044880) (lf 7748524317148222898218) (lf 17044108140551)) (node (lf 12416639145) (lf 9372026955618059157562) (lf 12416639145) (lf 12416639145)) (node (lf 134704470319301) (lf 141300532576326) (lf 134704470319301) (lf 134704470319301)) (node (lf 140204444672183) (lf 9076743917160580661260) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 10551960982613844549646) (lf 7600770210677578252312) (lf 891820485741428804) (lf 10551960982613844549646)) (node (lf 499769) (lf 1157540562082611208) (lf 499769) (lf 499769)) (node (lf 9150562459341049888920) (lf 7748263089678137262088) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 1153061709118619838) (lf 8707754993589701623822) (lf 1153061709118619838) (lf 1153061709118619838)))) (node (node (node (lf 110512261243017) (lf 3277107) (lf 1125981278891212820) (lf 110512261243017)) (node (lf 130304007577741) (lf 9372026940224896368670) (lf 129749754937448) (lf 130304007577741)) (node (lf 1486237360156401674) (lf 1062938032678469652) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 1925315) (lf 891787500392595464) (lf 1925315) (lf 1925315))) (node (node (lf 113810124955787) (lf 3482023) (lf 882796793409601574) (lf 113810124955787)) (node (lf 101716973740181) (lf 9298113871936450363438) (lf 101716973740181) (lf 101716973740181)) (node (lf 8191291231262545068174) (lf 1157559256062263338) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140753663295664) (lf 747674511339733004) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 117659959279767) (lf 7600770206279531741200) (lf 9076743933653255077930) (lf 117659959279767)) (node (lf 12685107371) (lf 9372026965513663807564) (lf 12685107371) (lf 12685107371)) (node (lf 1761367) (lf 111061479833674) (lf 1761367) (lf 1761367)) (node (lf 113643749955257345633878072) (lf 5534689832924518449166) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1319069) (lf 7822338305145354944536) (lf 1062957271447568452) (lf 1319069)) (node (lf 2105529) (lf 1157507577001721868) (lf 2105529) (lf 2105529)) (node (lf 16846119123) (lf 8707502788712033533960) (lf 16846119123) (lf 16846119123)) (node (lf 3227907) (lf 1098956382189453326) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13624254603) (lf 3227973) (lf 7453250300183650320406) (lf 13624254603)) (node (lf 97318524510351) (lf 9150512894450206359592) (lf 9224480056511715786868) (lf 97318524510351)) (node (lf 51132458688581) (lf 909815645481811990) (lf 51132458688581) (lf 51132458688581)) (node (lf 974919) (lf 74774173515784) (lf 974919) (lf 974919))) (node (node (lf 82209907429036952849072136) (lf 3277179) (lf 945847188595556390) (lf 82209907429036952849072136)) (node (lf 34638307680295) (lf 9371765743541136310324) (lf 34638307680295) (lf 34638307680295)) (node (lf 14027448465) (lf 97867340300338) (lf 14027448465) (lf 14027448465)) (node (lf 66528305913909) (lf 7748434228663000907788) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 7969822190145161560200) (lf 8855220860888101011472) (lf 882803390479368242) (lf 7969822190145161560200)) (node (lf 8389107757) (lf 9372026973210245202010) (lf 8389107757) (lf 8389107757)) (node (lf 135804116164807) (lf 1108000967859552338) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204713140411) (lf 9076473702282449567758) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 10846928735012546469894) (lf 9371702679952213475356) (lf 909835983762571334) (lf 10846928735012546469894)) (node (lf 117111747322053) (lf 1062938032141598732) (lf 117111747322053) (lf 117111747322053)) (node (lf 14832804045) (lf 6124994647185017716744) (lf 14832804045) (lf 14832804045)) (node (lf 3178765) (lf 7748380189865518874644) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 4630683653) (lf 3424537) (lf 9224173758960495902740) (lf 4630683653)) (node (lf 1342104577746755594) (lf 8043744272225569259548) (lf 9076897071433748742214) (lf 1342104577746755594)) (node (lf 1646665) (lf 882794047180668942) (lf 1646665) (lf 1646665)) (node (lf 17114587343) (lf 7453250292487068925960) (lf 17114587343) (lf 17114587343))) (node (node (lf 112709673787531) (lf 3457359) (lf 8707809041183276679190) (lf 112709673787531)) (node (lf 11879702701) (lf 9371873825534146887724) (lf 11879702701) (lf 11879702701)) (node (lf 130306155323533) (lf 945847192018108454) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129722466349) (lf 639588120282644492) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10182981059645284720644) (lf 954873085252239432) (lf 9002812842170206535722) (lf 10182981059645284720644)) (node (lf 7010591510958326464662) (lf 9371909859828724056118) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1744981) (lf 1157559257807093828) (lf 1744981) (lf 1744981)) (node (lf 2023543) (lf 9002902897670079692812) (lf 2023543) (lf 2023543))) (node (node (lf 12684861589) (lf 9372026932528314974224) (lf 1107983372787712050) (lf 12684861589)) (node (lf 12819325103) (lf 1157506477221642248) (lf 12819325103) (lf 12819325103)) (node (lf 5973286937) (lf 141304022384750) (lf 5973286937) (lf 5973286937)) (node (lf 139105067245805) (lf 801718806379905038) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 40133852209157) (lf 3195179) (lf 909808495569223700) (lf 40133852209157)) (node (lf 59926403964941) (lf 7379517371482252951582) (lf 9224471026222716846154) (lf 59926403964941)) (node (lf 119310502125705) (lf 765700457271476244) (lf 119310502125705) (lf 119310502125705)) (node (lf 2105565) (lf 7453367386077380771848) (lf 2105565) (lf 2105565))) (node (node (lf 43433863553039) (lf 3473761) (lf 8707628905994274553894) (lf 43433863553039)) (node (lf 133603213615283) (lf 8855274920576303972398) (lf 133603213615283) (lf 133603213615283)) (node (lf 61029271330891) (lf 882798994110578730) (lf 61029271330891) (lf 61029271330891)) (node (lf 69826572574799) (lf 7231799293808627335180) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 47832447049751) (lf 8043465042451602014224) (lf 9002902914162754109482) (lf 47832447049751)) (node (lf 12416622745) (lf 9371864833728054919240) (lf 12416622745) (lf 12416622745)) (node (lf 119311307415701) (lf 141300532625478) (lf 119311307415701) (lf 119311307415701)) (node (lf 1144050661371822294) (lf 1098955282677825548) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 14966579351) (lf 6641602569237720039448) (lf 7748542345840383574084) (lf 14966579351)) (node (lf 96718788214909369626001440) (lf 1157554855733985288) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 67626072694859) (lf 9076428662987640897544) (lf 67626072694859) (lf 67626072694859)) (node (lf 2105473) (lf 9224263827654508593166) (lf 2105473) (lf 2105473)))) (node (node (node (lf 109962438312073) (lf 3424565) (lf 1098959680724385812) (lf 109962438312073)) (node (lf 130304812884109) (lf 9371729708147047514152) (lf 134148204118120) (lf 130304812884109)) (node (lf 129207314784459) (lf 1157559254585868308) (lf 129207314784459) (lf 129207314784459)) (node (lf 15906676933) (lf 7748542312855034740744) (lf 15906676933) (lf 15906676933))) (node (node (lf 927828394321764490) (lf 3277173) (lf 9224254833649393369126) (lf 927828394321764490)) (node (lf 16443154611) (lf 9371909855430677545006) (lf 16443154611) (lf 16443154611)) (node (lf 5436465225) (lf 1157562554597195818) (lf 5436465225) (lf 5436465225)) (node (lf 16443662547) (lf 7231889365801174908940) (lf 16443662547) (lf 16443662547))) (node (node (lf 48929945346069) (lf 9371702673355143708688) (lf 1107978974741200938) (lf 48929945346069)) (node (lf 138001528610995) (lf 9372026966613175435342) (lf 138001528610995) (lf 138001528610995)) (node (lf 65426781003847) (lf 1107996569813041226) (lf 65426781003847) (lf 65426781003847)) (node (lf 9445854497302812229816) (lf 666610817155891214) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 15369347241) (lf 9371900836136794882072) (lf 1126007667170279492) (lf 15369347241)) (node (lf 9445588753034933305504) (lf 1157518572118163468) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6241869901) (lf 5534689829625983565832) (lf 6241869901) (lf 6241869901)) (node (lf 3318163) (lf 9076861011850404134926) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1400971) (lf 3342663) (lf 7748434234160559046678) (lf 1400971)) (node (lf 105015105904783) (lf 9372026945722454507560) (lf 105015105904783) (lf 105015105904783)) (node (lf 44535388872717) (lf 88520753266710) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584161865) (lf 1062924286232985608) (lf 7584161865) (lf 7584161865))) (node (node (lf 114908697059469) (lf 3416479) (lf 1062940778773151782) (lf 114908697059469)) (node (lf 65425170161703) (lf 8043744285419708792884) (lf 65425170161703) (lf 65425170161703)) (node (lf 16174948553) (lf 1107983375673507890) (lf 16174948553) (lf 16174948553)) (node (lf 1675405039931916340) (lf 9002812825677532119052) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 12550643851) (lf 9371765723749927010320) (lf 9224254840246463135794) (lf 12550643851)) (node (lf 12685107357) (lf 9372063014101892137072) (lf 12685107357) (lf 12685107357)) (node (lf 122609976533143) (lf 141303082745960) (lf 122609976533143) (lf 122609976533143)) (node (lf 139105067032763) (lf 747675610448707598) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 12215189671) (lf 9371720694350722990108) (lf 8707809067571555745862) (lf 12215189671)) (node (lf 954875284611965122) (lf 1098966829160628236) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 14832738461) (lf 7453160220494521352200) (lf 14832738461) (lf 14832738461)) (node (lf 3211535) (lf 9002758786880050085908) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 4764803079) (lf 3391773) (lf 882786897804951572) (lf 4764803079)) (node (lf 129204361732267) (lf 7527046288075924013086) (lf 8707809069770579001418) (lf 129204361732267)) (node (lf 40136939708425) (lf 88520216346638) (lf 40136939708425) (lf 40136939708425)) (node (lf 761945) (lf 765686710825992200) (lf 761945) (lf 761945))) (node (node (lf 95118293082253) (lf 3277139) (lf 1062931982680129558) (lf 95118293082253)) (node (lf 11879686313) (lf 7822230230848925761582) (lf 11879686313) (lf 11879686313)) (node (lf 130306960629901) (lf 1062940782329954342) (lf 130306960629901) (lf 130306960629901)) (node (lf 1639378441399271468) (lf 6272559594774731063308) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 117110136316053) (lf 1144031966183538774) (lf 7748515309948968140842) (lf 117110136316053)) (node (lf 3825655861) (lf 9372080996614564446262) (lf 3825655861) (lf 3825655861)) (node (lf 64327672045637) (lf 1157562556342026308) (lf 64327672045637) (lf 64327672045637)) (node (lf 8121147447) (lf 909804097522712588) (lf 8121147447) (lf 8121147447))) (node (node (lf 14832607389) (lf 6346382606463792283672) (lf 1098976173398802482) (lf 14832607389)) (node (lf 12819292319) (lf 1157518571849728008) (lf 12819292319) (lf 12819292319)) (node (lf 16711885015) (lf 5460866824533992112136) (lf 16711885015) (lf 16711885015)) (node (lf 9445872513900345000124) (lf 882783599270068238) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 40134926082057) (lf 3326251) (lf 9224281845351552991252) (lf 40134926082057)) (node (lf 97318390292621) (lf 7896107270340352737310) (lf 1108000964973756498) (lf 97318390292621)) (node (lf 936859236700815496) (lf 891801246838079508) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1777825) (lf 882780301137838088) (lf 1777825) (lf 1777825))) (node (node (lf 81605370723237347941498886) (lf 3244397) (lf 9224137740059081523238) (lf 81605370723237347941498886)) (node (lf 133053390684339) (lf 9371846805035894243374) (lf 133053390684339) (lf 133053390684339)) (node (lf 100949364644900102929465414) (lf 945849391041364010) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 69826438094895) (lf 6272640659568023879692) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 100615985504407) (lf 7600761199080276983824) (lf 909820590197129258) (lf 100615985504407)) (node (lf 16711622809) (lf 9371909869724328706120) (lf 16711622809) (lf 16711622809)) (node (lf 134705007206549) (lf 1157560357452955718) (lf 134705007206549) (lf 134705007206549)) (node (lf 1144050111280234678) (lf 9003074034455920082956) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 122606218043535) (lf 9371729699350954491928) (lf 9076707919149887209540) (lf 122606218043535)) (node (lf 1564833) (lf 1157559253780561928) (lf 1564833) (lf 1564833)) (node (lf 138003542139091) (lf 6124958618387998687240) (lf 138003542139091) (lf 138003542139091)) (node (lf 1056881) (lf 909805197436993550) (lf 1056881) (lf 1056881)))) (node (node (node (lf 2885787659) (lf 3375425) (lf 9224470996535902896148) (lf 2885787659)) (node (lf 25841409253391) (lf 8855274917277769089064) (lf 1126034055449444456) (lf 25841409253391)) (node (lf 129206509461643) (lf 1157562553120800788) (lf 129206509461643) (lf 129206509461643)) (node (lf 1876165) (lf 9224281838754483224584) (lf 1876165) (lf 1876165))) (node (node (lf 1187857) (lf 3408249) (lf 8707755006783841157158) (lf 1187857)) (node (lf 134702591025301) (lf 9371927869829187059758) (lf 134702591025301) (lf 134702591025301)) (node (lf 7583965261) (lf 909824992068845618) (lf 7583965261) (lf 7583965261)) (node (lf 16577880243) (lf 765688909446594572) (lf 16577880243) (lf 16577880243))) (node (node (lf 84122774184073) (lf 7600833256674315042832) (lf 1098971775352291370) (lf 84122774184073)) (node (lf 138001260109995) (lf 9372062998708729348180) (lf 138001260109995) (lf 138001260109995)) (node (lf 65426780905495) (lf 115459526295634) (lf 65426780905495) (lf 65426780905495)) (node (lf 69827377979483) (lf 6124994650483552600078) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 15302230184) (lf 9372080980121890029592) (lf 1098986069003452484) (lf 15302230184)) (node (lf 1728707) (lf 1157532865769537548) (lf 1728707) (lf 1728707)) (node (lf 8389369941) (lf 7231790284410349322248) (lf 8389369941) (lf 8389369941)) (node (lf 3449251) (lf 9076897040647423164430) (lf 3449251) (lf 3449251)))) (node (node (node (lf 15944059559941) (lf 3457353) (lf 882787997316579350) (lf 15944059559941)) (node (lf 792729753094504590) (lf 7600842279266732589100) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 100344827939109294114947084) (lf 1157560354231730198) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129453998121) (lf 1107960283043577864) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 7674566190327676371080) (lf 3539325) (lf 1125991174495862822) (lf 7674566190327676371080)) (node (lf 101717107957911) (lf 9372026952319524274228) (lf 101717107957911) (lf 101717107957911)) (node (lf 1522266157846528083) (lf 1157533969039278148) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 134706483601589) (lf 7748515293456293724172) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 14698373259) (lf 7600959357463881646096) (lf 9002902918560800620594) (lf 14698373259)) (node (lf 16980091061) (lf 88520082333708) (lf 16980091061) (lf 16980091061)) (node (lf 8191327264458147414166) (lf 17247879272) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9372081034555501134042) (lf 7305676343195658960910) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 11879653543) (lf 9371729701549977747484) (lf 9224317901636362715206) (lf 11879653543)) (node (lf 1630279) (lf 1157560353560641548) (lf 1630279) (lf 1630279)) (node (lf 6376087583) (lf 9076473698983914684424) (lf 6376087583) (lf 6376087583)) (node (lf 3457297) (lf 7748398204264028389396) (lf 3457297) (lf 3457297)))))) (node (node (node (node (node (lf 1597579) (lf 3277077) (lf 7231925398996240449556) (lf 1597579)) (node (lf 11879653513) (lf 9371783744745506291740) (lf 1126008766681907270) (lf 11879653513)) (node (lf 5839052807) (lf 725162012908371982) (lf 5839052807) (lf 5839052807)) (node (lf 14967070935) (lf 7748380183268449107976) (lf 14967070935) (lf 14967070935))) (node (node (lf 42333143932933) (lf 3260747) (lf 891795196571336726) (lf 42333143932933)) (node (lf 3288719377) (lf 9371765739143089799212) (lf 3288719377) (lf 3288719377)) (node (lf 121509793849541) (lf 801732003941990438) (lf 121509793849541) (lf 121509793849541)) (node (lf 16846250187) (lf 6124958620587021942796) (lf 16846250187) (lf 16846250187))) (node (node (lf 15944596496389) (lf 927848735286345744) (lf 1107976775717994534) (lf 15944596496389)) (node (lf 135802505322675) (lf 9371783759039157452854) (lf 135802505322675) (lf 135802505322675)) (node (lf 133605092925651) (lf 107762944901188) (lf 133605092925651) (lf 133605092925651)) (node (lf 139104664330421) (lf 9076680866765797359628) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 119859250970762) (lf 8043708236831480463376) (lf 945853785262669874) (lf 119859250970762)) (node (lf 4228341791) (lf 17247830049) (lf 4228341791) (lf 4228341791)) (node (lf 5973401685) (lf 129753177505900) (lf 5973401685) (lf 5973401685)) (node (lf 9372076526007534436538) (lf 9002776797980024717326) (lf 9372076526007534436538) (lf 9372076526007534436538)))) (node (node (node (lf 4764917767) (lf 3408159) (lf 7453376399873705295892) (lf 4764917767)) (node (lf 837765199746654346) (lf 7379481342685233922078) (lf 1107996566927245386) (lf 837765199746654346)) (node (lf 99135754527527676485877828) (lf 1098966829294845966) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1827037) (lf 7453286321284087955464) (lf 1827037) (lf 1827037))) (node (node (lf 918820095555379338) (lf 3359063) (lf 1107967979624972310) (lf 918820095555379338)) (node (lf 1466419) (lf 7600878309163263246382) (lf 1466419) (lf 1466419)) (node (lf 8707854107422429315212) (lf 1107976778603741222) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298240007368016167084) (lf 7748299120674179547148) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 116560313417877) (lf 5829855753602429288464) (lf 9076680883258471776298) (lf 116560313417877)) (node (lf 8120639529) (lf 9150566947541339553850) (lf 8120639529) (lf 8120639529)) (node (lf 119311307530437) (lf 108858631045153) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986667575) (lf 8707809035685718540300) (lf 7986667575) (lf 7986667575))) (node (node (lf 10551816850933027094542) (lf 9371648634557661675544) (lf 7748524331441874059332) (lf 10551816850933027094542)) (node (lf 9371806279240076607646) (lf 1157533965012746248) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 16711885001) (lf 7231754255613330292744) (lf 16711885001) (lf 16711885001)) (node (lf 140204578889951) (lf 7453376396575170412558) (lf 140204578889951) (lf 140204578889951)))) (node (node (node (lf 92919001391241) (lf 3162419) (lf 81371243282452) (lf 92919001391241)) (node (lf 130303739125901) (lf 9371873817837565493278) (lf 1108000964973805650) (lf 130303739125901)) (node (lf 50033081294923) (lf 1157540562887917588) (lf 50033081294923) (lf 50033081294923)) (node (lf 1990885) (lf 7748524298456525225992) (lf 1990885) (lf 1990885))) (node (node (lf 113810124972175) (lf 3408241) (lf 9076599816266155704358) (lf 113810124972175)) (node (lf 64324987412501) (lf 9298086850338686091310) (lf 64324987412501) (lf 64324987412501)) (node (lf 113813078204559) (lf 93469293789226) (lf 113813078204559) (lf 113813078204559)) (node (lf 111225898279995991730552880) (lf 7748380185467472363532) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 117658348617879) (lf 6715326490739862650896) (lf 945849387216158762) (lf 117658348617879)) (node (lf 103916399648939) (lf 9298086866831360507980) (lf 103916399648939) (lf 103916399648939)) (node (lf 9002984002601856041108) (lf 111061479784522) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 113643749955258445950943288) (lf 9076897039547911536652) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 270361) (lf 8855274908481676066840) (lf 9002956971651933814852) (lf 270361)) (node (lf 2105533) (lf 1157503178955145228) (lf 2105533) (lf 2105533)) (node (lf 16846151899) (lf 7453124191697502322696) (lf 16846151899) (lf 16846151899)) (node (lf 3162371) (lf 9076743918260092289038) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9597722763) (lf 3522881) (lf 747680008897871894) (lf 9597722763)) (node (lf 61026049777679) (lf 9371846801737359360040) (lf 1108019656671527022) (lf 61026049777679)) (node (lf 8634058124478159274122) (lf 1157522970835828758) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 974959) (lf 9076743914961557405704) (lf 974959) (lf 974959))) (node (node (lf 44531361898505) (lf 3187075) (lf 909818391576526886) (lf 44531361898505)) (node (lf 1499191) (lf 9372062977818008420398) (lf 1499191) (lf 1499191)) (node (lf 14027448525) (lf 141299190399026) (lf 14027448525) (lf 14027448525)) (node (lf 2007157) (lf 7231925394598193938444) (lf 2007157) (lf 2007157))) (node (node (lf 6789122479188201341064) (lf 7527055287578597376016) (lf 7305793456577180106802) (lf 6789122479188201341064)) (node (lf 8389107771) (lf 9372081014206750490710) (lf 8389107771) (lf 8389107771)) (node (lf 135804250415255) (lf 141301337931858) (lf 135804250415255) (lf 135804250415255)) (node (lf 1702428837122097210) (lf 7748308128972945932302) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 3691372583) (lf 7895918118056491204636) (lf 7748542346939895201862) (lf 3691372583)) (node (lf 1459208065542299652) (lf 1157540562351046668) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 14832853197) (lf 666607519023661064) (lf 14832853197) (lf 14832853197)) (node (lf 3178761) (lf 6567788569145960087572) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 4630585349) (lf 3277079) (lf 8707664924895688933396) (lf 4630585349)) (node (lf 10994520702001000833034) (lf 9371864809538799108124) (lf 1098987168515080262) (lf 10994520702001000833034)) (node (lf 113263121064130) (lf 765700456868823054) (lf 113263121064130) (lf 113263121064130)) (node (lf 14967038159) (lf 9076545756577952743432) (lf 14967038159) (lf 14967038159))) (node (node (lf 81000834017446539126980612) (lf 3457357) (lf 909809595080851478) (lf 81000834017446539126980612)) (node (lf 3288670225) (lf 9371864818334892130348) (lf 3288670225) (lf 3288670225)) (node (lf 130305886871693) (lf 891803996489564198) (lf 130305886871693) (lf 130305886871693)) (node (lf 1941613) (lf 7453124193896525578252) (lf 1941613) (lf 1941613))) (node (node (lf 46732801187861) (lf 1144021519950659638) (lf 7748434245155675324458) (lf 46732801187861)) (node (lf 105015642742935) (lf 9371873831031705026614) (lf 105015642742935) (lf 105015642742935)) (node (lf 1089988771796639938) (lf 107762944950340) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 9150688575524852891828) (lf 891789699013197836) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 10478164998020239958028) (lf 9150566924451595370512) (lf 9076743938051301589042) (lf 10478164998020239958028)) (node (lf 8523341871) (lf 725157614459142152) (lf 8523341871) (lf 8523341871)) (node (lf 8120901717) (lf 141303619682414) (lf 8120901717) (lf 8120901717)) (node (lf 68727732019261) (lf 7748434229762512535566) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 40133852209159) (lf 3424553) (lf 891794097462362132) (lf 40133852209159)) (node (lf 1417261) (lf 9371729702649489375262) (lf 1098989367538335818) (lf 1417261)) (node (lf 119310502125765) (lf 1125988427059118094) (lf 119310502125765) (lf 119310502125765)) (node (lf 1826977) (lf 801715507845021704) (lf 1826977) (lf 1826977))) (node (node (lf 1171471) (lf 3375457) (lf 7453250308979743342630) (lf 1171471)) (node (lf 168229171789875) (lf 9297978763947629002798) (lf 168229171789875) (lf 168229171789875)) (node (lf 52232104534087) (lf 801734202965245994) (lf 52232104534087) (lf 52232104534087)) (node (lf 9298240007367613317292) (lf 9002677717688710758412) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 30238650343447) (lf 7600743184681767469072) (lf 891806191687614506) (lf 30238650343447)) (node (lf 12416639129) (lf 9298276008120105762874) (lf 12416639129) (lf 12416639129)) (node (lf 117112149942421) (lf 1062958374515998790) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905775308983) (lf 9224317869750525509644) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 86441664369572614550765582) (lf 7895918115857467949080) (lf 9002902928456405270596) (lf 86441664369572614550765582)) (node (lf 499761) (lf 88519813693448) (lf 499761) (lf 499761)) (node (lf 1794139) (lf 630578721601978376) (lf 1794139) (lf 1794139)) (node (lf 9445881521099733975230) (lf 891790798927478798) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 92369178460297) (lf 3309875) (lf 1062930883302752276) (lf 92369178460297)) (node (lf 12684992653) (lf 9372062969021915398174) (lf 1099008059235991656) (lf 12684992653)) (node (lf 1486237360290619402) (lf 1157554856539291668) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 1990851) (lf 9002902895471056437256) (lf 1990851) (lf 1990851))) (node (node (lf 113811198697611) (lf 3506545) (lf 882796793812254758) (lf 113811198697611)) (node (lf 12685058227) (lf 9371900848231422787630) (lf 12685058227) (lf 12685058227)) (node (lf 999913480378728590) (lf 1107978977626996778) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 1153054011597390000) (lf 9002758782482003574796) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 1253401) (lf 7895918111459421437968) (lf 1062942977796407338) (lf 1253401)) (node (lf 16845873339) (lf 9372062994310682837068) (lf 16845873339) (lf 16845873339)) (node (lf 48934106587159) (lf 141300801060938) (lf 48934106587159) (lf 48934106587159)) (node (lf 136905775554777) (lf 6567707501054132387854) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1319065) (lf 9371864807339775852568) (lf 107759522349124) (lf 1319065)) (node (lf 1450145) (lf 747686058225090572) (lf 1450145) (lf 1450145)) (node (lf 16846119115) (lf 639585921259388936) (lf 16846119115) (lf 16846119115)) (node (lf 3252619) (lf 1107963581578412046) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1171595) (lf 3260741) (lf 765694407004733462) (lf 1171595)) (node (lf 97318524477583) (lf 9371900844932887904296) (lf 97318524477583) (lf 97318524477583)) (node (lf 59928551710789) (lf 1157540563022135318) (lf 59928551710789) (lf 59928551710789)) (node (lf 974887) (lf 1098953083654569992) (lf 974887) (lf 974887))) (node (node (lf 82209907429036952849055752) (lf 3309947) (lf 9002956955159259398182) (lf 82209907429036952849055752)) (node (lf 30239992635415) (lf 7822257255745224917044) (lf 30239992635415) (lf 30239992635415)) (node (lf 14027432137) (lf 141299190448178) (lf 14027432137) (lf 14027432137)) (node (lf 68727329169461) (lf 801717706465624076) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10671595659) (lf 9371729694952907980816) (lf 8707746006181656166450) (lf 10671595659)) (node (lf 8389107741) (lf 9298276025712291807322) (lf 8389107741) (lf 8389107741)) (node (lf 118211661586583) (lf 1157560358258262098) (lf 118211661586583) (lf 118211661586583)) (node (lf 139105067229403) (lf 6272640660667535507470) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 100617059377319) (lf 6641602571436743295004) (lf 9002920943954426413126) (lf 100617059377319)) (node (lf 125907840344261) (lf 1157554856002420748) (lf 125907840344261) (lf 125907840344261)) (node (lf 16980353237) (lf 6567716504954852261896) (lf 16980353237) (lf 16980353237)) (node (lf 3244301) (lf 747678908983590932) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1006706695) (lf 3473689) (lf 7305793440084505690132) (lf 1006706695)) (node (lf 1342104577880973322) (lf 9372026939125384740892) (lf 9224471024023693590598) (lf 1342104577880973322)) (node (lf 44535120453701) (lf 891801246435426318) (lf 44535120453701) (lf 44535120453701)) (node (lf 14966972575) (lf 7748398197666958622728) (lf 14966972575) (lf 14966972575))) (node (node (lf 95118293049483) (lf 3162451) (lf 9002956946363166375958) (lf 95118293049483)) (node (lf 11879702697) (lf 8043744281021662281772) (lf 11879702697) (lf 11879702697)) (node (lf 130306960629957) (lf 1157540564095877158) (lf 130306960629957) (lf 130306960629957)) (node (lf 68726792233005) (lf 9002650696090946486284) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10182981059645553156100) (lf 1080973874818842696) (lf 9224173771055123808298) (lf 10182981059645553156100)) (node (lf 9076653869361651925158) (lf 9298140897932261146678) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 64327135158341) (lf 1107993271278157892) (lf 64327135158341) (lf 64327135158341)) (node (lf 8523817079) (lf 9076689873965052117004) (lf 8523817079) (lf 8523817079))) (node (node (lf 14832345237) (lf 9298275985030361579536) (lf 1125997771565629490) (lf 14832345237)) (node (lf 12819325087) (lf 725162012505718792) (lf 12819325087) (lf 12819325087)) (node (lf 8120901657) (lf 1157562559563251828) (lf 8120901657) (lf 8120901657)) (node (lf 139105067180253) (lf 7305793436785970806798) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 22541666230281) (lf 3244331) (lf 8707773011286746021908) (lf 22541666230281)) (node (lf 11068316686594672508940) (lf 7896026205547059920926) (lf 1062964968028962898) (lf 11068316686594672508940)) (node (lf 119310502109321) (lf 801729254290505748) (lf 119310502109321) (lf 119310502109321)) (node (lf 1810593) (lf 7748515291257270468616) (lf 1810593) (lf 1810593))) (node (node (lf 43433863536647) (lf 3514795) (lf 765703203500408870) (lf 43433863536647)) (node (lf 102266796671155) (lf 9371783754641110941742) (lf 102266796671155) (lf 102266796671155)) (node (lf 52232104534031) (lf 891806195512819754) (lf 52232104534031) (lf 52232104534031)) (node (lf 69826572574767) (lf 7748308127873434304524) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10256632915856673923078) (lf 5829873768000938803216) (lf 9076689890457726533674) (lf 10256632915856673923078)) (node (lf 16711622837) (lf 8855365006862502707272) (lf 16711622837) (lf 16711622837)) (node (lf 134704738771093) (lf 1098987171535028294) (lf 134704738771093) (lf 134704738771093)) (node (lf 1144050661371822262) (lf 1107962482066784268) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 12819095695) (lf 7527046284777389129752) (lf 909834883848290372) (lf 12819095695)) (node (lf 1564861) (lf 88519813742600) (lf 1564861) (lf 1564861)) (node (lf 12765696389844770185298) (lf 9224002615577585745928) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 1056895) (lf 7748542316153569624078) (lf 1056895) (lf 1056895)))) (node (node (node (lf 900812294652559497) (lf 3359031) (lf 1107966880113344532) (lf 900812294652559497)) (node (lf 8707709976289488486540) (lf 9371765736944066543656) (lf 135247849963624) (lf 8707709976289488486540)) (node (lf 120410282221707) (lf 1107974028952256532) (lf 120410282221707) (lf 120410282221707)) (node (lf 1941733) (lf 909801898499457032) (lf 1941733) (lf 1941733))) (node (node (lf 927837190414786698) (lf 3309941) (lf 7453376409769309945894) (lf 927837190414786698)) (node (lf 134702322573461) (lf 8855419035764380090414) (lf 134702322573461) (lf 134702322573461)) (node (lf 7583965263) (lf 882803394304573490) (lf 7583965263) (lf 7583965263)) (node (lf 16443662515) (lf 7305676342096147333132) (lf 16443662515) (lf 16443662515))) (node (node (lf 84628054252200188107210772) (lf 6420241635954756255760) (lf 1125993373519118378) (lf 84628054252200188107210772)) (node (lf 12819325099) (lf 9372062995410194464846) (lf 12819325099) (lf 12819325099)) (node (lf 47834326425623) (lf 1157560357721391178) (lf 47834326425623) (lf 47834326425623)) (node (lf 1153058410315055288) (lf 666610817558544398) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 15369412781) (lf 8043744270026546003992) (lf 1062957271581818948) (lf 15369412781)) (node (lf 1614019) (lf 801729253753634828) (lf 1614019) (lf 1614019)) (node (lf 8389369947) (lf 6124985639985762959368) (lf 8389369947) (lf 8389369947)) (node (lf 3326211) (lf 1098956382189502478) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1663115) (lf 3375433) (lf 801723204023762966) (lf 1663115)) (node (lf 105015105872015) (lf 9372062974519473537064) (lf 105015105872015) (lf 105015105872015)) (node (lf 51132458639373) (lf 141297311399958) (lf 51132458639373) (lf 51132458639373)) (node (lf 8121032745) (lf 9003074032256896827400) (lf 8121032745) (lf 8121032745))) (node (node (lf 114908697059465) (lf 3441021) (lf 91266847932454) (lf 114908697059465)) (node (lf 65424633159703) (lf 9150566944242804670516) (lf 65424633159703) (lf 65424633159703)) (node (lf 14027399313) (lf 1157560356110778418) (lf 14027399313) (lf 14027399313)) (node (lf 1675407238955171892) (lf 9224173754562449391628) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 14698127499) (lf 7527109330774125920272) (lf 7748524321546269409330) (lf 14698127499)) (node (lf 16980091067) (lf 9372081028500401651824) (lf 16980091067) (lf 16980091067)) (node (lf 135804653068439) (lf 7382827041) (lf 135804653068439) (lf 135804653068439)) (node (lf 140204578791643) (lf 747675610851360782) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 12215238823) (lf 7527055294175667142684) (lf 945864780781600838) (lf 12215238823)) (node (lf 1026932878649893058) (lf 1157559254048997388) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1826911) (lf 7748308125674411048968) (lf 1826911) (lf 1826911)) (node (lf 3244303) (lf 7231889370199221420052) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1543626759) (lf 3440925) (lf 8707745989688981749780) (lf 1543626759)) (node (lf 102815948431499) (lf 7600833264370896437278) (lf 9002956974950468698186) (lf 102815948431499)) (node (lf 57729259986953) (lf 141296774479886) (lf 57729259986953) (lf 57729259986953)) (node (lf 761937) (lf 9002776794681489833992) (lf 761937) (lf 761937))) (node (node (lf 112710479126669) (lf 3293523) (lf 82470754910230) (lf 112710479126669)) (node (lf 11879686289) (lf 9150395804158429397038) (lf 11879686289) (lf 11879686289)) (node (lf 8707854109071898132676) (lf 1157554857747251238) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507057873069) (lf 6567707499954620760076) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 117110136348821) (lf 1144046259834699888) (lf 882798992432857130) (lf 117110136348821)) (node (lf 3825655833) (lf 8855337977568157040698) (lf 3825655833) (lf 3825655833)) (node (lf 64327135043605) (lf 909835981346619425) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528440148023) (lf 909804097925365772) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 121506572181645) (lf 6715317487938654404632) (lf 1107983372787761202) (lf 121506572181645)) (node (lf 17114325175) (lf 801729253485199368) (lf 17114325175) (lf 17114325175)) (node (lf 14564384921) (lf 5534653800828964536328) (lf 14564384921) (lf 14564384921)) (node (lf 9445872513899808129212) (lf 882783599672721422) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 79790579942186610048679940) (lf 3391789) (lf 945837292588253204) (lf 79790579942186610048679940)) (node (lf 12684992683) (lf 7600977379558972555294) (lf 1126015363751673938) (lf 12684992683)) (node (lf 972888033719779464) (lf 1157533965818052628) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2105553) (lf 9002893888271801679880) (lf 2105553) (lf 2105553))) (node (node (lf 81605370723245044522893318) (lf 3309933) (lf 7231925408891845099558) (lf 81605370723245044522893318)) (node (lf 133053390700723) (lf 9371864819434403758126) (lf 133053390700723) (lf 133053390700723)) (node (lf 100949364644900102929432590) (lf 1157540564364312618) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129856946281) (lf 6567788564747913576460) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 118208171548823) (lf 7895909104260166680592) (lf 8707773023381373927466) (lf 118208171548823)) (node (lf 1531963) (lf 9372026963314640552008) (lf 1531963) (lf 1531963)) (node (lf 134704470204565) (lf 1126008769299300422) (lf 134704470204565) (lf 134704470204565)) (node (lf 66528440393833) (lf 9076861010750892507148) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 8191210140627843072142) (lf 6715425574329711493144) (lf 9224281871739832057924) (lf 8191210140627843072142)) (node (lf 2105535) (lf 1107974028146950152) (lf 2105535) (lf 2105535)) (node (lf 14832853203) (lf 6272532570977943535624) (lf 14832853203) (lf 14832853203)) (node (lf 2105599) (lf 9002920913168100835342) (lf 2105599) (lf 2105599)))) (node (node (node (lf 5033271307) (lf 3408193) (lf 9224480003735157653524) (lf 5033271307)) (node (lf 61026049810471) (lf 9150422822457658785832) (lf 1126035154961088616) (lf 61026049810471)) (node (lf 8634058124478226456770) (lf 747686058896179222) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 909417) (lf 945830695518486536) (lf 909417) (lf 909417))) (node (node (lf 9346855575561) (lf 3424633) (lf 891803993067012134) (lf 9346855575561)) (node (lf 12685058197) (lf 9150666020136072118318) (lf 12685058197) (lf 12685058197)) (node (lf 5436448785) (lf 1157536166854606898) (lf 5436448785) (lf 5436448785)) (node (lf 16846315731) (lf 765688909849247756) (lf 16846315731) (lf 16846315731))) (node (node (lf 101715094462613) (lf 7895981161854204739600) (lf 1107978974741250090) (lf 101715094462613)) (node (lf 16845856947) (lf 9372081013107238862932) (lf 16845856947) (lf 16845856947)) (node (lf 103367511432038939215052822) (lf 141301337882706) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 69827377979451) (lf 6567716508253387145230) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 15302295720) (lf 6346391615862070296604) (lf 1107993268392411204) (lf 15302295720)) (node (lf 1613893) (lf 891801246301208588) (lf 1613893) (lf 1613893)) (node (lf 8389369933) (lf 7305577260705321746440) (lf 8389369933) (lf 8389369933)) (node (lf 3482023) (lf 9224470993237368012814) (lf 3482023) (lf 3482023)))) (node (node (node (lf 42332338626565) (lf 3490121) (lf 882787997719232534) (lf 42332338626565)) (node (lf 855780697969082510) (lf 8855220876281263800364) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 100344827939109294114897932) (lf 1125988427595989014) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 66527500509225) (lf 1125974681821495304) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7674638256168252850316) (lf 3359103) (lf 1062940778907402278) (lf 7674638256168252850316)) (node (lf 101717107859607) (lf 9372062981116543303732) (lf 101717107859607) (lf 101717107859607)) (node (lf 185823237144659) (lf 909834887673495620) (lf 185823237144659) (lf 185823237144659)) (node (lf 139104933028053) (lf 882782499758440460) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 102265185861770) (lf 7600977371862391160848) (lf 7748542335944778924082) (lf 102265185861770)) (node (lf 12684992669) (lf 88520216551438) (lf 12684992669) (lf 12684992669)) (node (lf 9076798002144061571222) (lf 141303619682408) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9372081034555501134010) (lf 7453250295785603809294) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 12416524455) (lf 7896026204447548293148) (lf 1062958370959196230) (lf 12416524455)) (node (lf 47834058006599) (lf 1125988426924900364) (lf 47834058006599) (lf 47834058006599)) (node (lf 6376054863) (lf 9224047651573859532808) (lf 6376054863) (lf 6376054863)) (node (lf 3490065) (lf 765693307493105684) (lf 3490065) (lf 3490065)))))) (node (node (node (node (node (lf 1589386) (lf 3326229) (lf 7453286327881157722132) (lf 1589386)) (node (lf 12416524425) (lf 7527172387765978988572) (lf 1062958371093446726) (lf 12416524425)) (node (lf 12027664488512367419398) (lf 1157507577135939598) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 14967070927) (lf 747672311913824264) (lf 14967070927) (lf 14967070927))) (node (node (lf 42334217674757) (lf 3293515) (lf 891795196973989910) (lf 42334217674757)) (node (lf 7583703087) (lf 7527109346167288709164) (lf 7583703087) (lf 7583703087)) (node (lf 130305886871749) (lf 1157522971909570598) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846250155) (lf 6272532573176966791180) (lf 16846250155) (lf 16846250155))) (node (node (lf 29139004497941) (lf 927848736225869854) (lf 1125991174495911974) (lf 29139004497941)) (node (lf 100617327796375) (lf 7896107283534492270646) (lf 100617327796375) (lf 100617327796375)) (node (lf 133605361377491) (lf 141300398358596) (lf 133605361377491) (lf 133605361377491)) (node (lf 9298276040563618513108) (lf 9224254819355742208012) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1286173) (lf 9371873810140984098832) (lf 8707809056576439468082) (lf 1286173)) (node (lf 4228309023) (lf 17247879201) (lf 4228309023) (lf 4228309023)) (node (lf 5973401673) (lf 141303082762348) (lf 5973401673) (lf 5973401673)) (node (lf 2072701) (lf 9224137726864941989902) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4765048839) (lf 3490079) (lf 7748524305053594992660) (lf 4765048839)) (node (lf 1053937981860438154) (lf 7600842271570151194654) (lf 1126010965705162826) (lf 1053937981860438154)) (node (lf 99135754527527676485877768) (lf 1157559254183215118) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1827033) (lf 7748434226463977652232) (lf 1827033) (lf 1827033))) (node (node (lf 918828891648401546) (lf 3473751) (lf 9224470997635414523926) (lf 918828891648401546)) (node (lf 32439284441139) (lf 7896026214343152943150) (lf 32439284441139) (lf 32439284441139)) (node (lf 8707854109071898083468) (lf 1157560355305472038) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8855504637150434525356) (lf 666609717644263436) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 954862087519273109) (lf 6346364587667236257808) (lf 9224254835848416624682) (lf 954862087519273109)) (node (lf 8120639513) (lf 9298140900131284402234) (lf 8120639513) (lf 8120639513)) (node (lf 121510330785989) (lf 108862456528966) (lf 121510330785989) (lf 121510330785989)) (node (lf 140204444672243) (lf 945832894944395276) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 10551960966121102950414) (lf 6641539518842936737816) (lf 891820485338775620) (lf 10551960966121102950414)) (node (lf 516153) (lf 909815644542287880) (lf 516153) (lf 516153)) (node (lf 14564270233) (lf 7305541231908302716936) (lf 14564270233) (lf 14564270233)) (node (lf 140204578889919) (lf 7748524301755060109326) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 110511187435657) (lf 3195187) (lf 1098959680724336660) (lf 110511187435657)) (node (lf 11879686285) (lf 9371900839435329765406) (lf 1126015363751723090) (lf 11879686285)) (node (lf 1486237360290627659) (lf 88520618999828) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1876163) (lf 891787499989942280) (lf 1876163) (lf 1876163))) (node (node (lf 113811198713999) (lf 3441009) (lf 9224173768856100552742) (lf 113811198713999)) (node (lf 11363716799950966136852) (lf 9371873826633658515502) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 122609439662223) (lf 141298653577258) (lf 122609439662223) (lf 122609439662223)) (node (lf 111225898279994892218925104) (lf 747674510937079820) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 117659959230615) (lf 7379409277394614468624) (lf 945849387618811946) (lf 117659959230615)) (node (lf 12685107379) (lf 9371873843126332932172) (lf 12685107379) (lf 12685107379)) (node (lf 9003002017000365523092) (lf 141300801011786) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 113643749955258445950812216) (lf 9224470992137856385036) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 270353) (lf 9371783742546483036184) (lf 9076743947946906239044) (lf 270353)) (node (lf 1515697) (lf 725160913262510092) (lf 1515697) (lf 1515697)) (node (lf 138003407855819) (lf 7748272096877392019464) (lf 138003407855819) (lf 138003407855819)) (node (lf 3187075) (lf 1062927584633618446) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1155211) (lf 3547567) (lf 9076545764274534137878) (lf 1155211)) (node (lf 91277957943850287122137102) (lf 9371864816135868874792) (lf 1126034055449444462) (lf 91277957943850287122137102)) (node (lf 1679437) (lf 891801246972297238) (lf 1679437) (lf 1679437)) (node (lf 909383) (lf 9224317867551502254088) (lf 909383) (lf 909383))) (node (node (lf 44531361882121) (lf 3219847) (lf 945847188192903206) (lf 44531361882121)) (node (lf 31339772796951) (lf 9372080992216517935150) (lf 31339772796951) (lf 31339772796951)) (node (lf 14027448521) (lf 1062947379399721010) (lf 14027448521) (lf 14027448521)) (node (lf 68727597867093) (lf 7305712370893166362636) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 7969822190145161576596) (lf 7600842263873569800208) (lf 7453367409167124955186) (lf 7969822190145161576596)) (node (lf 8389107765) (lf 9150666044325327929434) (lf 8389107765) (lf 8389107765)) (node (lf 122609976631495) (lf 1098993768604794962) (lf 122609976631495) (lf 122609976631495)) (node (lf 1702429936633724986) (lf 675618016410648590) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 3154436103) (lf 8043492070646436053020) (lf 909835983359918150) (lf 3154436103)) (node (lf 1459212463588810756) (lf 88520082128908) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 16980353243) (lf 9002677715489687502856) (lf 16980353243) (lf 16980353243)) (node (lf 3211529) (lf 7231871355800711905300) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1409392645) (lf 3375385) (lf 801722104914788372) (lf 1409392645)) (node (lf 1342104577880981547) (lf 7896134290838605381660) (lf 1107994367904038982) (lf 1342104577880981547)) (node (lf 117661167575234) (lf 1157518572252381198) (lf 117661167575234) (lf 117661167575234)) (node (lf 17114587351) (lf 7231889363602151653384) (lf 17114587351) (lf 17114587351))) (node (node (lf 81000834017453136196747268) (lf 3490125) (lf 8707773012386257649686) (lf 81000834017453136196747268)) (node (lf 7583703081) (lf 7896134299634698403884) (lf 7583703081) (lf 7583703081)) (node (lf 130306155323589) (lf 909818394999078950) (lf 130306155323589) (lf 130306155323589)) (node (lf 68727060930637) (lf 7748272099076415275020) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10182836931263069331460) (lf 918844288233209928) (lf 801734199140040746) (lf 10182836931263069331460)) (node (lf 135802505322663) (lf 9371900852629469298742) (lf 135802505322663) (lf 135802505322663)) (node (lf 1089990970819895490) (lf 141300398407748) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 9298262528114529304756) (lf 8707754992490189996044) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 85837127663781805736230924) (lf 9298140877041540218896) (lf 1062947375842918450) (lf 85837127663781805736230924)) (node (lf 8523341855) (lf 1157503178686709768) (lf 8523341855) (lf 8523341855)) (node (lf 5973385241) (lf 135250735710318) (lf 5973385241) (lf 5973385241)) (node (lf 114852675792889672121417788) (lf 801718805977251854) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 13745036271621) (lf 3457321) (lf 9002902902068126203924) (lf 13745036271621)) (node (lf 26941055131661) (lf 6715425577628246376478) (lf 1107996566927294538) (lf 26941055131661)) (node (lf 110514274869385) (lf 725162013311025172) (lf 110514274869385) (lf 110514274869385)) (node (lf 1810649) (lf 9002812823478508863496) (lf 1810649) (lf 1810649))) (node (node (lf 25840603766799) (lf 3408225) (lf 7748398214159633039398) (lf 25840603766799)) (node (lf 168229171806259) (lf 9371765740242601426990) (lf 168229171806259) (lf 168229171806259)) (node (lf 61028197556295) (lf 1157522972178006058) (lf 61028197556295) (lf 61028197556295)) (node (lf 8523751535) (lf 9076464693983683182604) (lf 8523751535) (lf 8523751535))) (node (node (lf 47830836387863) (lf 7822104113566684741648) (lf 8707755008982864412714) (lf 47830836387863)) (node (lf 16711622839) (lf 9372062984415078187066) (lf 16711622839) (lf 16711622839)) (node (lf 134704470319253) (lf 1157554859894734918) (lf 134704470319253) (lf 134704470319253)) (node (lf 135805995245751) (lf 1062926485121990668) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10671546511) (lf 8043492068447412797464) (lf 9076689904751377694788) (lf 10671546511)) (node (lf 466993) (lf 141296371826696) (lf 466993) (lf 466993)) (node (lf 52232909905995) (lf 630578722004631560) (lf 52232909905995) (lf 52232909905995)) (node (lf 1153061709118423230) (lf 9002902898769591320590) (lf 1153061709118423230) (lf 1153061709118423230)))) (node (node (node (lf 109961364504713) (lf 3326259) (lf 9003074038853966594068) (lf 109961364504713)) (node (lf 15906349229) (lf 9372080983420424912926) (lf 1108015258624950376) (lf 15906349229)) (node (lf 120410416455883) (lf 88520619048980) (lf 120410416455883) (lf 120410416455883)) (node (lf 133056612303042) (lf 9076689871766028861448) (lf 133056612303042) (lf 133056612303042))) (node (node (lf 113811198828687) (lf 3539313) (lf 9002893904764476096550) (lf 113811198828687)) (node (lf 134702859460787) (lf 9150548926545760272430) (lf 134702859460787) (lf 134702859460787)) (node (lf 999913480378695822) (lf 1157560355573907498) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 16577896691) (lf 9076545758776975998988) (lf 16577896691) (lf 16577896691))) (node (node (lf 13745439023113) (lf 8043492064049366286352) (lf 93465871188010) (lf 13745439023113)) (node (lf 105015911276715) (lf 9372081008709192351820) (lf 105015911276715) (lf 105015911276715)) (node (lf 65427317907539) (lf 1098989370558283850) (lf 65427317907539) (lf 65427317907539)) (node (lf 136905775554745) (lf 7231790287708884205582) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1319057) (lf 7896134288639582126104) (lf 1098986069003403332) (lf 1319057)) (node (lf 2105521) (lf 1157516373094875148) (lf 2105521) (lf 2105521)) (node (lf 9224371956933029675210) (lf 9002650693891923230728) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3260675) (lf 1125977980356329486) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11476787339) (lf 3293509) (lf 765694407407386646) (lf 11476787339)) (node (lf 105015105904807) (lf 9298140890235679752232) (lf 105015105904807) (lf 105015105904807)) (node (lf 42336231399437) (lf 88520753217558) (lf 42336231399437) (lf 42336231399437)) (node (lf 581671) (lf 1107960283043528712) (lf 581671) (lf 581671))) (node (node (lf 79724190736521) (lf 3342715) (lf 9076743931454231822374) (lf 79724190736521)) (node (lf 65424633258023) (lf 7822338320538517733428) (lf 65424633258023) (lf 65424633258023)) (node (lf 16174948557) (lf 1098976176418750514) (lf 16174948557) (lf 16174948557)) (node (lf 1675407239156768852) (lf 8707664920497642422284) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 12550660253) (lf 7896026197850478526480) (lf 882803390882021426) (lf 12550660253)) (node (lf 12685107381) (lf 9372063002007264231514) (lf 12685107381) (lf 12685107381)) (node (lf 135804116164759) (lf 1126015366369067090) (lf 135804116164759) (lf 135804116164759)) (node (lf 139105067163867) (lf 7453232281387094294542) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 100067236446375) (lf 7379472334386467536924) (lf 9076707920249398837318) (lf 100067236446375)) (node (lf 125908377215173) (lf 88520082178060) (lf 125908377215173) (lf 125908377215173)) (node (lf 14832803997) (lf 7231799291609604079624) (lf 14832803997) (lf 14832803997)) (node (lf 3293453) (lf 8707610881700160389140) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1543577607) (lf 3490073) (lf 7453367392674450538516) (lf 1543577607)) (node (lf 102816082665643) (lf 9372062967922403770396) (lf 9224480031222948347974) (lf 102816082665643)) (node (lf 48933166964805) (lf 909815644944941070) (lf 48933166964805) (lf 48933166964805)) (node (lf 17114587295) (lf 765686710423339016) (lf 17114587295) (lf 17114587295))) (node (node (lf 112710479093899) (lf 3195219) (lf 9076743922658138800150) (lf 112710479093899)) (node (lf 11879702673) (lf 9372026947921477763116) (lf 11879702673) (lf 11879702673)) (node (lf 121509793800333) (lf 91270270484518) (lf 121509793800333) (lf 121509793800333)) (node (lf 1639378441600868396) (lf 5534689831825006821388) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 99516339658901) (lf 1144026468625399884) (lf 7305793452179133595690) (lf 99516339658901)) (node (lf 9076653869361651925142) (lf 9372026953419035902006) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 46734814781461) (lf 1157560357318737988) (lf 46734814781461) (lf 46734814781461)) (node (lf 69827109511255) (lf 9224263826554996965388) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 12684861581) (lf 9372062961325334003728) (lf 1062947375977168946) (lf 12684861581)) (node (lf 17114325179) (lf 747686057956655112) (lf 17114325179) (lf 17114325179)) (node (lf 14564384981) (lf 1157562559697469558) (lf 14564384981) (lf 14564384981)) (node (lf 139105067180221) (lf 7453367389375915655182) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 40133852274697) (lf 3260715) (lf 909808495971876884) (lf 40133852274697)) (node (lf 11068532865974057410572) (lf 7896044219945569435678) (lf 115456103743570) (lf 11068532865974057410572)) (node (lf 972891882211819716) (lf 882794047583322132) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1777873) (lf 882780300735184904) (lf 1777873) (lf 1777873))) (node (node (lf 43433863667727) (lf 3539297) (lf 9002776811174164250662) (lf 43433863667727)) (node (lf 1089973376620331187) (lf 7600959373956556062766) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 61028197556239) (lf 909820594022334506) (lf 61028197556239) (lf 61028197556239)) (node (lf 62129856700463) (lf 675616916899020812) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 10256777031044749778950) (lf 6420169578360718196752) (lf 9224263843047671382058) (lf 10256777031044749778950)) (node (lf 12416524441) (lf 9150512912042392404040) (lf 12416524441) (lf 12416524441)) (node (lf 134705007206597) (lf 1157559257941311558) (lf 134705007206597) (lf 134705007206597)) (node (lf 1117028513516011702) (lf 1125976880844701708) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 14966579343) (lf 8043555118842196099096) (lf 909834884250943556) (lf 14966579343)) (node (lf 1564857) (lf 141296371875848) (lf 1564857) (lf 1564857)) (node (lf 12765696389844770185290) (lf 5460875831733246869512) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 1056893) (lf 909805197034340366) (lf 1056893) (lf 1056893)))) (node (node (node (lf 1138699) (lf 3522875) (lf 1125981278891261972) (lf 1138699)) (node (lf 1433647) (lf 7379535391378320605224) (lf 137447141654632) (lf 1433647)) (node (lf 129206375243915) (lf 1157560354097512468) (lf 129206375243915) (lf 129206375243915)) (node (lf 16443547845) (lf 909801898902110216) (lf 16443547845) (lf 16443547845))) (node (node (lf 927837191354318991) (lf 3342709) (lf 7748524314949199642662) (lf 927837191354318991)) (node (lf 12416622741) (lf 9150566940944269787182) (lf 12416622741) (lf 12416622741)) (node (lf 5436465169) (lf 1157532868319674418) (lf 5436465169) (lf 5436465169)) (node (lf 16846348531) (lf 7453250294686092181516) (lf 16846348531) (lf 16846348531))) (node (node (lf 84628054252200188107210760) (lf 7379472327789397770256) (lf 9003074050948594499626) (lf 84628054252200188107210760)) (node (lf 16845889723) (lf 9372081009808703979598) (lf 16845889723) (lf 16845889723)) (node (lf 65426781003799) (lf 1126010968322555978) (lf 65426781003799) (lf 65426781003799)) (node (lf 1153058410180837560) (lf 9002677718788222386190) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 12081004712) (lf 9372026936926361485336) (lf 9003074065242245660740) (lf 12081004712)) (node (lf 1630403) (lf 1157522970164740108) (lf 1630403) (lf 1630403)) (node (lf 6241869853) (lf 6272559592575707807752) (lf 6241869853) (lf 6241869853)) (node (lf 3350935) (lf 1107963581578461198) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13624500363) (lf 3408201) (lf 7305793441184017317910) (lf 13624500363)) (node (lf 7010555477762724118670) (lf 9372080988917983051816) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 59928551661581) (lf 1157559254720086038) (lf 59928551661581) (lf 59928551661581)) (node (lf 66528037642313) (lf 9076861008551869251592) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 97316510998665) (lf 3473789) (lf 1098969576328986662) (lf 97316510998665)) (node (lf 93696104730989123407757334) (lf 9298140896832749518900) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1728595) (lf 1157562555134066738) (lf 1728595) (lf 1728595)) (node (lf 139104664576213) (lf 7305793435686459179020) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12550660235) (lf 7896044212248988041232) (lf 891810589734125618) (lf 12550660235)) (node (lf 12685058221) (lf 9372081032898448162936) (lf 12685058221) (lf 12685058221)) (node (lf 135804116066455) (lf 10805428328) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204578791611) (lf 9076545759876487626766) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 1384489) (lf 7600842270470639566876) (lf 9002956972751445442630) (lf 1384489)) (node (lf 1026937276696404162) (lf 1107962482066202636) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 6376087639) (lf 675614717875765256) (lf 6376087639) (lf 6376087639)) (node (lf 3408145) (lf 7305676346494193844244) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 2617368583) (lf 3473693) (lf 882786898207604756) (lf 2617368583)) (node (lf 129205167038635) (lf 8043555122140730982430) (lf 1062960569982451786) (lf 129205167038635)) (node (lf 44535120437257) (lf 1062938032275816462) (lf 44535120437257) (lf 44535120437257)) (node (lf 729169) (lf 9076563770976462258184) (lf 729169) (lf 729169))) (node (node (lf 112711552868493) (lf 3342675) (lf 1107967979624923158) (lf 112711552868493)) (node (lf 16174686381) (lf 9297969756748374245422) (lf 16174686381) (lf 16174686381)) (node (lf 8117504253868195217548) (lf 91270270533670) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 130307900154029) (lf 7231790286609372577804) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 98966516727957) (lf 1144050657881211000) (lf 8707746001783609655338) (lf 98966516727957)) (node (lf 8120639543) (lf 9150485882748046737466) (lf 8120639543) (lf 8120639543)) (node (lf 102762089264516544363790356) (lf 909835987185123398) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8523800663) (lf 9002920912068589207564) (lf 8523800663) (lf 8523800663))) (node (node (lf 8117414157133615890572) (lf 7526974227183351070744) (lf 1125997771565678642) (lf 8117414157133615890572)) (node (lf 12819226783) (lf 882794046778015752) (lf 12819226783) (lf 12819226783)) (node (lf 14564368585) (lf 6124949611188743929864) (lf 14564368585) (lf 14564368585)) (node (lf 9445872510601273245884) (lf 9002893891570336563214) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 79791760533807327459983364) (lf 3457325) (lf 8707809040083765051412) (lf 79791760533807327459983364)) (node (lf 11611234445) (lf 7822338308443889827870) (lf 1062964968163213394) (lf 11611234445)) (node (lf 972891882211819656) (lf 909815645347594260) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1712289) (lf 9076680864566774104072) (lf 1712289) (lf 1712289))) (node (node (lf 87420906365067) (lf 3342701) (lf 801732000116785190) (lf 87420906365067)) (node (lf 1482805) (lf 8043708253324154880046) (lf 1482805) (lf 1482805)) (node (lf 114912858300615) (lf 93469293740074) (lf 114912858300615) (lf 114912858300615)) (node (lf 62129722695761) (lf 7231871351402665394188) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 118209782161559) (lf 8043483056850111528976) (lf 909820590599782442) (lf 118209782161559)) (node (lf 34638576115755) (lf 9372062992111659581512) (lf 34638576115755) (lf 34638576115755)) (node (lf 9003002018649834406084) (lf 1157562556476244038) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 66528306077785) (lf 1098955282677874700) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1318945) (lf 7896017195049270280216) (lf 945863680867319876) (lf 1318945)) (node (lf 1548473) (lf 1157560353292206088) (lf 1548473) (lf 1548473)) (node (lf 16846135515) (lf 6567680476157833232392) (lf 16846135515) (lf 16846135515)) (node (lf 2105597) (lf 945833994053369870) (lf 2105597) (lf 2105597)))) (node (node (node (lf 2885804043) (lf 3440961) (lf 7305658333195195957270) (lf 2885804043)) (node (lf 34637770743823) (lf 9297996775047603634216) (lf 1099008059236008044) (lf 34637770743823)) (node (lf 8043708269824413548682) (lf 1157516373765963798) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 974953) (lf 8707809033486695284744) (lf 974953) (lf 974953))) (node (node (lf 26939175854093) (lf 3449251) (lf 9076689888258703278118) (lf 26939175854093)) (node (lf 16443220149) (lf 9298239972726016966702) (lf 16443220149) (lf 16443220149)) (node (lf 7583965257) (lf 945853789087875122) (lf 7583965257) (lf 7583965257)) (node (lf 16846315699) (lf 9002776796880513089548) (lf 16846315699) (lf 16846315699))) (node (node (lf 119307280507029) (lf 9371720687753653223440) (lf 9076897056040585953322) (lf 119307280507029)) (node (lf 16845856939) (lf 9298140915524447191126) (lf 16845856939) (lf 16845856939)) (node (lf 119311441748167) (lf 1062964971585765458) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727731871803) (lf 7231799294908138962958) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 15302295724) (lf 6715326497336932417564) (lf 1126007667170328644) (lf 15302295724)) (node (lf 46734412161093) (lf 909815644810723340) (lf 46734412161093) (lf 46734412161093)) (node (lf 6241755165) (lf 7748299118475156291592) (lf 6241755165) (lf 6241755165)) (node (lf 3514795) (lf 7231799298206673846292) (lf 3514795) (lf 3514795)))) (node (node (node (lf 24740957921293) (lf 3539273) (lf 9002893895968383074326) (lf 24740957921293)) (node (lf 855780697969049742) (lf 9297942734051098345516) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 114912724082885) (lf 1157562553255018518) (lf 114912724082885) (lf 114912724082885)) (node (lf 16846266603) (lf 9076897037348888281096) (lf 16846266603) (lf 16846266603))) (node (node (lf 7674638256168252850312) (lf 3383707) (lf 9003074048749571244070) (lf 7674638256168252850312)) (node (lf 135802102669479) (lf 9372080995515052818484) (lf 135802102669479) (lf 135802102669479)) (node (lf 185823505580115) (lf 1157536168062566468) (lf 185823505580115) (lf 185823505580115)) (node (lf 139104933028021) (lf 8707745985290935238668) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 119857371906186) (lf 7896125277042280857616) (lf 909824988243640370) (lf 119857371906186)) (node (lf 16980091053) (lf 108862456733766) (lf 16980091053) (lf 16980091053)) (node (lf 9076770979996205891734) (lf 135247849914401) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9372081034555501002938) (lf 765690008958222350) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 11342766217) (lf 8043600157037493141532) (lf 108859033976902) (lf 11342766217)) (node (lf 5839069255) (lf 1157562552583929868) (lf 5839069255) (lf 5839069255)) (node (lf 8523604055) (lf 6272640657369000624136) (lf 8523604055) (lf 8523604055)) (node (lf 3522833) (lf 765693307895758868) (lf 3522833) (lf 3522833)))))))
set_option maxRecDepth 524288 in
private def p37431 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x944542828b06d608dc41e883f0fb21f7446288f70f221874361927926f92c169c58b050cfe1a0434186490c861a343de87c116321f0c58b87bf16361ecc31e863307a20f140cf8a010bc20db43c888f10fb223149ba927f0e0e4e249a486ad1616074426d8a55051e19e4363538b8c92190c3de87c116321efc58d8aeb0e124e163749374960b190c34687bd0f822c643df8b1b0f66040c5828aeb03be1ba41b383210d3e0b1c58588530bba1f6c47a8790960b4e149bf867f0d021a0c32187bd0f822c643e18b170f7e2c6c31e83c5077a0b441b08b0527021b9c587938926921ab40e88a550cf24e1a9c4c7bd077a0f141b08b050f822c643e18b17161219dc9c3cce519820d046c153858c92190c3e087bf05c21c229c1c7bd121a4d429bfd37f020619fc341864300f21a343de87c116321f0c58b87bf16360f141de8251150a077c145836b046e0b4441f83610fba2c1440f93810dce2c3c08d811d138628040e285e1031d4e066ca8ccb068233c29bfc64300f21a343de87c116321f0c58b87bf16361ecc31c863304a22a14356828b06d608dc24c883f0a921f7458788f70dce176c3c8537d8f7a1f0c58b863d0c560f3c1de827d099a2abc35b8b0ca6f709549bcc073000d4dd63de890d079e0ef4003937500e601b49bbc27d03e94dd665187bd079e0ef4039806d1996309c13b825b155d4dce36f835d05794db603084489a7f34fc2578d92a4ff196436a927ea6d30d04950536780da06129b2c5011137000c44d88c10f9d2ede1ae817c906b053c3f2c00300861f143e9c8e50fc91f2e9b293671a9a1f2c6c347cd8ada4b223e5c7c30f7e1a8c33f8d93198e018c356822d042220d43e6889910621f1c434884910721f4c44393691a1e1f2c3258bb707f2144c296936c976f1efc3e186ad0d46192c628825117e2003c0018bb726e301b40034bb7879e0ef4611827d003e00546508bb726df07fc0f8536d9aca4dae2d984fea6d31f0c3df86a30cfe364c324806326d236343e087bf0e120afc93f8ced06820ab29b4c7c30f7e1a8c33f8d930d5a1f043de825117e211bc008844b07d21d6c3738b4ca6cf19546c353659b0e19549b1c7c30f7e1a0c35153618f7a184c320535d8bae17dc9ae535f8f7216242fb8622a6bb4c9c0c7535b82e6001a992c623264a148a9acc1cb06e60e441e953578a7a048a99ac39903da4cd499553558da2193a9a9c29304a94d460338006a69f3a9c32e8eaaa69b167c2a14bdb97b22f6c1e9534b8c5618b41e9534987d617ac24f534798aa197c62346cd8f861b329a2c5e30bca0fe29a1c44f09954cde27393370c814d0612683d2a67f198c77e4a39800a01d420784ca944b28e405980b1144928e651c80af156d4cf61ea83f6a67705b400353398d9e1cd299bc42d09954cd618c93338db60aea998c06701454cbe36b8732a65b0d0415747e18fc222da995c1ed06254ca63ed88dca64f188c40d88f3115d17462e885f70b0a13e4311851f264b22bc991c8f31141223e1b588418bba1a5411b847d108222d4447472386361c8c1d987a310b623f647f88fc9017239c405532191e6214298fc5a50ea94c763178440a6370d4c36f8301056d4c6633f86aaa62f0d4c18093158dbe0af2989c67f0d4d4c460e692eb0c720f4a987c6d70c9d4c3604c8006a6170ddc14d83d2a613195432d849c82cb07340b253078b3e13b4982c3eb08814c0e6578cad07a54c066408c8307a54bfe1eb8006a5fb0b5c0fe81dca5f70cdc97b52f9918220da97bc5a325d54bd6168811ea51b4a3410952f38ca6193a978c30107a54bbe0fd83d2a5db07342d38168a5d707340b452e987aa001a973c4ff08964b964418898a5c722ac47652e18cd23bc296fc6870c9d4b763348eaa8feb23643fa52db8aa2153431152d98d0e0d6c115440b87ae102a96bc46708951e8e3da87a290c31eec36283b31192232c43052d5913223a646c88e8a5a701a411f80a2a5a3196432752cf8db6193a966c00508214b2e47f88a49123230c47f8890a5930f5c208489d89fe227437a87d311a94b1e41888b991ca22e2962c8310f8e22e434d52c385c2077a406c8c110194b0612e8265181d29763e187bf0f7a2b9c570868f1579296e31e83d1079e027c07e4a578f861f0452e8a570cee296a94ec6d925394afe94b844ca57b1f2c00152bb80c6113495cd28d042920ee02f825b04291f5e3eb883aa56f20e43e8c0030fa61f423f9c8e70fe54ad6209841907ea345a441c8d911054ace33186691af54a8e3e187bf25454ac69438894a54b1f0c3df92a49003239440052af8dd21b9c956c2ad25574a7c27f52a991562272953c8c111354a9612086a4a547121c35152a18a020abc94fc89d1156213294ec7c10f7a0f2c1de87330e6a15bc1894c7b85da31ea3f5c8e50fd54a6e460884aa533112c94bc003110623643e552958cf2351a949c72315c94a46031844aa4ff1f043df82d30e1149f63e187bf24fe49f2947d28907c94a3641c928b9156221a944c881250f239443452858f821ef42b58732a50718f4315856d0822052c26692818196001a93fc7c30f7e1a4c34a8adea4fb29fc3478a7ca4f71f0c3de8ad515b61acc22652798c9649de0328006a4eb236441a52738c9619242b68510a4e319b43348d909053239c414526f8c7a18e4936c409086d) (ReplayFast.packedGroup 6 0x243498687bd0f862c5c3e08b1907da2c2433b87bf163608dc6b9868f16161a44542890d0c7a18cc1e783c504aa128c259c077000d109632b83f887db4e0c3de83ed16161094014863d07a20f3c080937b12e50fb621280290c7a18e498287bd0f862c5c3e08b1907da295433c8325084a00a411b87bf163624343d9863d0c7218cc1e883cb161e1b9c2c685db0e96236c3ec88a109661a44542932312e600d44e1816b0206148c1ee85dc89671ef43e08b190f862c5c1f68a550cf223121f6c425005208dc3de890d0f821efc31e86390c660f441e583c50966186c6c4844107d60fb4587871105c231340b589c30212280462b819e90ef00341f2461b846e1ef43e08b190f7e2c6c486863d0c661b9c58783eb0bbb1274253852180d6001a259c425005218f431c84410f7e1ef458d83eb161e1f0458c86e707da1f0c58b8691150a07443888d7d08f71af46c64425846e1ef43e08b190f862c5c3df8b1b0c7a18e4212867914aa11ec5d984410d221a3c32d8a85161607441f58aeb0e221ba45dd447b8f7a1f0c58b87c11632109433c8a55046e1efc58d87b30c3621dc0258049138625cc0e2859509c6148458585dd0d1e4dec03c80ed0fee1fe43fd87fd0fb21f6c3ee87df1116204c45988cd08fa11ec0ab86230d860f742598b0d24de2c4c39c85591b154dee3de87c3162e1efc58d868f046e24341e783c517da020c9bd8a848a431ef43e18b170f822c64212867914aa01244b9804b1386186c11b890d0c7a18cc29084a326fb01d400345218f7a1f0c58b84e3038a243403c80ed0fee1f6440d85211402315e04b80068a431efc3de8b1b0bc20db40c64425846e1ef43e18b170f7e2c6c31e8633118a1a443478a8516164df462b8521094e01e404f80a112e628040e382910bc20db421287f70fb2206c0c6537d8f7a1f0c58b87bf16361a4454287c116320c941908a5503a22baa62bcbaf0f7a1f0458c8b0f0b1a1efc58d86e70f661d2c47087dd105e23743ed87f90f862c5c462868f16161a4454282370c7a18cc30d8425094e0fb46be81f90e22074452a442580f2027c4b981c70849231611b8d7290ef0c941938a550096270a30dc28f0522295402489728a4308dc3de87c3162e1efc58d83eb16161a3c6b9442589c603b21d7c15910ee204211bc65518ae08dc34687bd0f822c643e18b170f7e2c6c3d986390c6618ac35286a30a420ebc30d861f0b1216342c8859516262c3c58489c307d614fc2a086e50232046c500870906da1b3c3c8857d11e2056c3ec9323118a25cc14886c6875f14843e187bf046e1a8c62b87bd0f822c6458d86390c664df408183af0dca1b9c3748b0f15d614fc08d811d07ba0fac4e18a01161207142f0836d084a21de3ec881b031510963de87c3162e137c3e08b19064e07143d986390c56204443b88db02aa10943a481290ab61c4c2be8b12875f4df40818c570d1a1ef43e08b190f862c5c3df8b1b0f6618f41e883cf26fe28040e185e106da49e43c883af064a0c9c47888f914aa270c3ec87df118a2084363818f09be138c03c8b0912e6012c080537fa6fa040c3e187bf046e1a8c3528c570d1a1ef43e08b19162e1ecc9bf874b11b6237447187d90fb61f7c47888c7102e4e244e181c502b200a49918973271b0a4427186c6a7131efc3de8b1b0f66046408b8b0f15d6176c9c2c3670f214dfe19383211386045c575537d8a421f0c3df82370d461a943de863307a20f149be937f140202840cf537f98ae1a343de87c116321f0c58b87bf16361ecc31c83d1079617841b6879124f223c41d78325064e1f6452a89c3118a05ac363804b09be2c229bec7bd0f822c643df8b1b0c7218cc37286e70a862c3a93cc36d0bc21d2c3c888db0c4323cc47845218f861efc11b86a30d4a315c34687bd0f822c6458b8b1b0f6618cc1e883c526fa2954192828f0a42040c310937f0e96236c46e87d90fb623c446386c70c3a138c3c8897306da027c93c537f8a42040c3e187bf046e1a8c3de87c1163218f431c83d1079616242c685910b2a2c4c5878b0913860fac0b3856d086d18862908103046e1efc3de87c116322c6c48683cb078a1b943748aeb26fe0b8a290c7bd0f822c649be8a55064a13dc3e187bf046e1a8c3528c5716361ecc31c83d107961484587938527121d2c3748aeb0c422ebc9918973006a270c9c5c11b02d54c8e31e83d1079e4c8a310c7bd0f862c5c14787c116320c9462b868d0f6600a40fc882d105e1f6c3ee88c7102a1b1c31084df09c605645848973008e270a9c4c7b30f7e1ef458d87c11632315c27b937d14aa0c942908b0f046e24342c48b130a0a193a9c2c7bd0f862c5c14787c116320c943df82370d461a9462b868d0f6618f41e883cf11ba23843ed87dd118e20bc36381f909c600a44b99323813e0402290c6e70b1a176c3a585212646236a437c8ab10dd4dfe370864ea6fb1f0c3df82370d4a1ef43e08b19163624349ba81d1270a2baa9bac6d30c9d49e60cf8a0098af1ef43e08b190f8619c458b4b059b06351c2d98d5c846f1ef43e086490e6a08dc47bcd8106d719946bd42378f7a1efc58d87c1163208dc3738b0f0dca4dfc9c586810c861f0c58b863d0cf219dc52a836b161120fe62b873d18910dae0e893490d5908de58286810d061a343de87c3162e1efc58d87b300f2)) (q (ReplayFast.packedGroup 6 0x27a2463c7c10f7e1ef436787330e6a1c242a582e5057e1e3627e929f05551a5693f86950a5e10944c080c50f861efc48b823714ca191432486cf0df61a8c3c688c702b6050c99d811e918f18e4315857d118e217a533c4cd259129963e087bf05c2295632c8708922f1f043de83cb077a0c4c18a86cf0aee1cca34ac4250c7a18e421b852f084a260406287c10f7e18e431583cb077a245c170865924fe27a438481ff0d9e0c542bc86950f1a08dc4638d81256a34ea463c7c30f821ef4463442587aa10924c0c0c51302295443489170c7218f421c87c10f7e0b8432c870b0e1214bc367869490d3243421188688d2b18ac31c85790f7a1a5459d8a5d9a5e35842a98d8a94ab260431c863d087203145d08cfb1a0e107434a89171a151a563e187bf0f7a2d043478b3c8d271f0c3df87bd0d2a1a4c5ba4a4780ee0952510c7c10f7e1b5416a8708939b16cc9b4478d99d2362c1e583bd0f19260631e86390882245c4c089cd141b0b844f44a018cfa29ca4f4c65903b927361e783bd078a0f2c98883d704120b8432c81df000e103c09f81f504324d4412a498187ae0f3c1e282e10cb2077c003811f012a01cc12a491785c21ab247bc67914c904663e087bf0232045c385403980722eba464c7bf0f7a1f045bb87c316ea18f431c8441168219dc01b8bae918f231c3478b730e3a2d82463c7c10f7e1ef45bb871d16c9105e3df87bd0c560ef41e881bd149e1f045bb87b30c7a18e421b8c1d1a0e34ac6388b410346105c311874b265222c2349c69315311a563e187bd0d2921a620d8d2a80771f0c3e087bd16e6275c5398b3d0cfa00ec5d7485f99ea31ec65346958d1e1a5454b44258a7a1092428c3110e711aa66a885b31b2911ee01a8bae84c31f043df86390c661c2438586d30a81075631e83d1079e02ac054806501fd031635482610f821ef45a687bf169e1f0c5a586390c660f441e583c503aa19dc33c8b3314ce1f1c4c080c5038e217c0e881d315e20d9c23d819f141a21440b589cd020e314435e8c4c90a30c84014804b139a16540838159058e4c84408447b8f821ef45a683210f7e2d3c1b387c3169619e453386771666098448b8103058e21443ec881108f600a402589cd0b2a056223dc63d0c7211041fc853d08f6362242fc0c50f7a1f045a687c31696075433b8b330cf2299c3e3898104c21efc5a7863307a20f14546869117da362403f8659141a4b0c0cf40c58f7a1f045a687c31696075433b8b330cf2299c3e3898104c21efc5a7863307a20f1437486e715e22d240e88a8d018a283408e819e8f8f18f41e883cf009204023c6cc9d0d8f0c5410dc2ef046d075613087c10f7a2d343df8b4f0f862d2c6b98691151a086c32c81d51afa1ba4578421b878a09841e787bd0f862d2c3df8b4f1ae61a445468255122e086c6be87891b064b7c36b88f684370f1413083cf0f7a1f0c5a587bf169e35cc3488a8d04aa245c10d864f0dca1ef43df8b4f04c235cc5f489170f822d3431c863307a20f2c1e286d10da6360c363878d15e21c2c3e3853d033e31240ee83f5141a041c4e6804b02d51f1e28983211aba1ecc31c86330a82341c081801107d20b1c43488510f8e1f6444a88db09fa20b62c4874a8d8f1b4c6ae87bd122e0b8462486fb084a2d2428b8d0684371ef43e18b4b0f7e2d3c1308d730d222a3410d8a5d0d6235ea130c7c10f7a2d343e18b4b0f7e0f141de828b1192098432886a326c619fc0e8927f14ce0d8433c9387164109864f487bd0f822d343df8b4f0dce2d2446487c305161a345a587b3079e0ef40e8824103aa299c3518325051e19e433f8cc1170a35ec6c1878b140200a40fc882d0fb6217c46383b30d8e098426a84e3157a2d1c4c080c704f9280635488c90f861efc14587c10f7a2d345a581d114ce19e431e863907a20f3c1e58101175e260401a938b139927a646487bf0f860a2c3de87c1169a2d2c0e88a67138719e46be48c98d521efc3e1828b0f7a245c3e08b4d169e18f41e883cf15e21ab43748bf5048219540ee88c903fe04045dd898112a303749b88c269193363466587bd079e0ef413c8ca304ba2af2356c7c30f821efc32887090c921a8a354c7bd122e4d4230dc81b11e620422eec7dd11910a2e35686430d5103160c3822d0d2201fc0558bec813704a411b812d018a040c18e87c30f821efc3de87b30c660f441e285dd0dca186c5278a4b149a19dc93c874b13d223740cf87db118e1b1c14582911442026c4a8461b825208dc098862b07a20ef430d81bc92e71f043de8734921b2e945d08419175d186e094806d0c3521ee3a584290e232384465887a8e171c44322870a8bbb04a411b812d018a040c31583d1077a17744b9890d037925ce3e187c10f7e1ef45278a4b149a291c33b86e71af92436094806d046e04c430dc61b000d231636d87348c371ef431c862b07ae0f6c2bd891a818b1f0c3de862b07a20ef426f84e109a6292c4c98b53018a06f22eec6390c6615241ea87c30f7a18f431583d1079e0ef42ee861b037a292c14582911442254407e88798122001a30dc6390c6601b497485488bbb0f7431583d1077a17741f681bc8bbb1f0c3e087bd0f66292c526867708521b1c43c88df118d0fb603692e8846f1ef43e18b170f7e2c6c11b87c116320fb458486771ae61a3c5858691150a) (q (ReplayFast.packedGroup 6 0x55c0aa8029021204045ac8993006a00dc5398b3d03a22a5c03f844105120f741f580c509ba2102070c7bd0f86037c57d863907a20f2c070816716160b8463b40e191b62bc43de87c10f862dcc3d9863d07a20f3c0748b610b1203844c9810111ea0114539832517d22e843a440e18f7a1f043e18b7301d22d842c488af104a1efc5ba85e103862bc43d980e3074e0c9418f8a73046e069409d815b1496180431181ad01ca03845c540e391b61ef43e180df15f61f045b980e916c2162445788250f7e2dd42f081c315e21ecc0718b0b02b61d1c38e82370276292c30086231742069c0728b8a81c721740e187bf0f7a1f0c5ba836d0f66038c1d988af034a0f441e5863902d6036c3de87c3123a014400387bd0f821f0c5b985890f7e2dd42f081c315e21ecc31e862b051a292c300838b0c462b8426e84d7018a2d4c1c280cd08a210bc265428d8f861ef409d8237070605dc59541a587a20f2c31c816b0f7a1f043e18b730b1222bc3df8b750bc2070c48e87b300962cf4270862326be18045b58b09149503a63de87c310ba1efc5ba836d03861f045b987b3027a04fc5258237063e0e1c1d987bd0f86037c57d882503862bc431e83d1079e038c4c980fd015a0692071c7c30f7a0a341448a7303a22a5a06fc85d104a20443df87bd0f862dd41b681c315e21f045b987b30c7a0f441e786e906422d1c4eb80e90c3216242c6859116c22d6459e83a9027a04fc5258237070e0ecc0d680ad01fa264c06f80e287532bc43e187bd123a18e41e883cb02ce2d3463b40df8f861ef431c83cb07520a3406f8a73035a012c525813d25d5038e3de87c30f822dcc0748591167a16245b0861910222d1c4eb832110ba20943df8b7506da070c57887b3179604f409f8a4b046e0e1c1d981ad051a038c539804b171503a63de87c30f822dcc4088b4713ae0c843df8b750dd20afc46d87f703862bc448e87b30c720f441e5874b1692040c086816b16b200a40038b8511ea264c5d28bf501d203b25d2caf10f861ef426e84e1018a2cf41f5838481d300a43e187bd079e0ef41468289050a29cc54b8ae10096086459e84e1150a03a4056827691eb011402388f4970b0f441e587bd0f861f045b98811168e275c31c8b490206059c19087bf16ea1ba43d988db0e8e2174412836d03862bc431e83cf17422d8409e813f149608dc1c381a5076602b406f8b84974322bc41287bf0f7a1f0c5ba85e103862bc43e08b730f6618f41e883cf0e3a08dc09d8a4b0c02188c0d380ad01c22e1607e899296c71ef43e1891d018a0fd4040804713252d362978b4b8a7a20625a4c7bd0f821f0c5b983210f7e2dd4374836d0bc2070c16388530fb620740c54b478642070c2ca810702a920fe41f8c52918b1f043de830911892cfe40a88cb105d2cee93b80fe8c37071430d4b338f821ef499c4b218f821efc29586d30e0d2c663de87c3123a001a58bc3cf077a09e2589c7c30f7a0f3c1de80ad04b609dc5704b0f838a0564076881311be1fe2586cb59023a2bea585c7bf0f7a1f0c5ba87c116e61b9c3748b5902362bea57ec2631941215647f885495e31f0c3de891d26a117ee0e185fb157b4c9c0c643858c7a18cc1c24a4d91c622d440b40398cf600e2500cd2b1a8e12bc6bd498186da063a48fc7c30f7a136c2688b52921b1ba49c2486990d2243467d841d1a0d05be0b786e70a261a5455e48f78f861f043df86510e0e192435248f58f861ef447a8677140123d63e187bd11ee2cf223dc67908f5206631e86330fc74df424f45db8a2604820b7c7c10f7a247c0b789810c7a18cc2ed800700ea127c04c80932661176e3e087bd123e18f43198007012e0e1603a849e82df260428987c10f7a18f41e883cf07aa194c24c83f711ea05bc0e281c713b2265c023810082df1f043de88f507aa144c32983f71302121c2ed81030c7a18e431583cb02de18642c2858f16c6276457885810af64bac36c80470a1e001c4cb8b0902ea05ec0368a4d142e2cbc265838506da062c5aa881901621f8c41181aa95e318f431c815b087d147e47f882282df1f043de88f50f862dcc4c0848707ba0f542ed87b30c7a18ac578816f15fa147c3114afd93020f5424388f50f821ef431e862b15fa2dbc5848a4d0c062d549b884ca961305e40034afd8f821ef431e862b0bf217ec5aa8a4d2502132a28fc4d509922d520b7c5db02061f043de87b30c7218cc31588ad115e22c43f187d90fb6208c40d88a111e2204c291851f0f1e1bb427b875915fa173c5b7875f09f216c4597818b16c6285c0b7857b022e293409489d903520e9c0aa4af18f821ef41b68365142e4d6c59748f587ba176c08187b30dce163429188a111461f643ed88db11ea1e441d58aeb8e96197c3a349818a262604532c3d514412606532852f018a26043738abd9a6e19846be49818c7a18e421b87c10f7a260459f86731a0d299629780c50a261f0c3e087bd0c7a18e448e8b730dce288468983df086e2cf2510c65307f126063e087bd0c7a18e41ee83df086e2cfa34ac7bf0d29186e0ac861b031d246e0b681428df705b40a2452f8f7e14bc34ac7c10d1f0b84385452f818a1f0c3df87bd0c7218ac289852f0d2a0f5c323864b123a248451086a30d1e34bc6b08ce9118e15e46c5855312351a56532842513021a5437d8a8583fe) (ReplayFast.packedGroup 6 0x1654193818b020e2bec05f86e501be04a43d983cb077a1a343c8927f03a223c43ec88db0e8e1c4c18b823703e60bc417a8c86817f070c3df87bd0f862dd42f0836d01360634578891d0c7a0f441e780bf046a031205fc7bf0f7a1f0c5ba85e106da00a40d68b5901ca275c3e08b730b2a0c9c0c581030c7218cc0838afb0a92070c04d818d15e2247431e83d1079e0fac06d81a481371ef43e18029035a2d6407289d70f7e2dd42f0836d0f822dcc2ca83270316041c57d810301c6037c57887b30c7a18e431983cb078a20843ef88f9043a1b942a1854905c602fc06283eb09462cf4346809b0f1e0ac4595875f16d6140c5b0812f149605e497440bf8f7e1ef43e18b750bc20db401481ad16b203944eb87c116e61654193818b020618e4319821d0dca152432d83dd103e1f74446881b0fb222bc07181c315e224743d9863d0c560f441e7846707ea10bc11083870102264c07e84c9000e2d4c48f80bf0c46180c52543878c7a18ac23e84c9123d08863de87c30f7e2dd42f0836d005206b45ac80e513ae1f045b98595064e062c08186390c661b941e5810715f60f142a182e315e20f3c34687890d260e1c12a8bff0d0e0d642e58780843b206c3ec88db0f7a1f0c01481ad16b203944eb87c116e6165419387b315d5062e0e183ae81cb037c09487bf0f7a1f0c5ba836d0bc2070c3e08b730c720f441e581670236040c57d818b103a1f6c42980e4835b1ef43e087c316e616343df8b750dce038c06f812906da17840e18af10f6618f431c863307a20f2c0d689d702ce040c0c5881d10421f6c3ef88a311f2148c3c883dd093e0314297847717e906b62c681c3064e04241d740e380ea2c62070c651094d037e06f87d911e2222c40d87bf0f7a1f0c5ba836d0bc22bc448e87c116e61ecc31e86390c6618ac1e883cf01c2038c0d6868d0caa1e4437286e716b2087406286a30d0208842a483dd085e132448f847d046b02040d2c1a5132508863df87bd0f862dd41b685e10386040c0c5421d8f861ef43df8b750f822dcc1b680df0fb223c42f087b3035a1a343c886e716b2038c578891d07d620620d6c0e301c2037c3ec88a10f7e1ef43e18b750bc22bc448e87c116e618f431983cf078a06b425384a307ba0fac32d8b590dce1634291810913ae012c0038a4703b506b60628387035a03143de87c315e224741e783cb078a0ef45ed8bed08da1a4c5f084b304a906b606f87d901c2038c0d680c515e21f0c3de87bf16ea24743e08b730c7218cc1e783cb078a08d437286e915f60ea4081854305c61b841c38bed0f121a4c0038bff04aa088410e877c870f2bc43e187bd123a18f41e883cf078a0e1a1d4c7bd0f861efc5ba80df0fb2031440d85e103862bc448e863d07a20f3c1e28981070f02040448993152e03f4163c25500de001a11ac0e101c6037c3ec81ad07de206c3de87c30f822dcc1638b6313ae165411a42c78f7e1ef43e18b7506da1784146c1c3031908d63de87c3018a1ecc07183ef01c200a40e18af10f822dcc0408b631326275c3e3832702ae29cc40b87df11c619d43a541ad818a23c43df87bd0f862dd41b685e115e224743e08b730f660f3c1e28b590dce16343c8869304aa08d40d6865b07f108d6450881b0bc2070c4c084770a4506b657887c30f7a24741e783cb078a0ef408489d7008e001c4c9807701022f842368bda834f196c1fb40e98d1a18f431983cf078a01cc03a825509461a4c06240e381c2037c3ec88f1107a1efc3de87c316ea1784578891d0f822dcc3d983cf078a069c0ff80e915f62434346800700da01cc0718255152d069e0708af10f861ef448e863d07a20f3c02881a5a6e203f2074c0e101be1f6441e87bd0f8607440ff8a9701c61f0c3de891d26e1038e3df87bd0f862dd41b68af10c7a0f441e780fd132601fc1448bcf046a2f141058b1281b71f0c3de80db00fe038c54b40e58dd20c8416340e383a20142070c0df0fb2206c3df87bd0f862dd42f081c315e21f045b9863d07a20f3c080899301c22d6407486e50dd22bec071898100fe2a5c0e881a5167a00ec08d80e4834b2bc43de87c30c7a0f3c1e8810113261efc5ba85e10386037c3ec881b01d21b943e08b730dd22bec0718981010203140708b590c724c12071c7c30f7a03845ac863d079e0f4457881011326222c40d87bf16ea178431c86330796040c071816b0a92275c1ee83eb018a020426e81a508f903a63e187bd01be1f640708b590c7a0f3c1e88af10202264c478881b0f7e2dd41b685e10f6618e41e5879101d2040c0b589d7020e2bec071844107d6031404081a58d262e2c0e8803514e5038e3de87c307a20f2c31c810302d6275c0838afb0c7a0f3c578810113262cf401d80e3031f074403f8a9681d31ef43e187bf16ea0db42f081c3031503963de87c30c7a0f3c1e88af10202264c31c83cb02d62e4c01b89d681c31ef43e1863d079e0f445788101132623c4450881b0f7e2dd41b685e103861f045b987b30c661b9c2c687910d1a03844c0852301020f7425380c481c31f0c3de863907a20f2c081810901c1038e3de87c30c7a0f3c1e88af10202264c3df8b7506da17840e186390796063c5c58103006e03860b589d681bf1efc3de87c316ea0db40e18af10f822dcc31e863907a20f3c40880df15f603844eb8595064e)))) (q (q (ReplayFast.packedGroup 6 0x18f431c83cb070e05ac21f89db01360ea40ea81d114ee11ec43c8998875306b432c818d0f821efc3de86330c560fac2448b5d0e0e04243688c4518b631042e785b316e10e1e3df87bd0f822ddc1c38325064e29dc02589da870f10bc01481ad031a1b943df87bd0f822ddc01d87b30c7218ac1d489db0b2a0fbc33c8a770092266414884e308aa1d1c389857916ca11f45a783eb16ba04246228387187911f60e185df010203b43ff87fb10ce232c45b88150c4615640ab44558076138c14887bf0f7a1f045bb85950386237447188df116a1fe440b80ed02b202040848b4f07d62d721f7c7bf0f7a1f045bb83a913b616542178029035a070c0c686e500761ecc31c862b189235743a5810911ba238c5ae88df116a0fac4588817169e055c26d85df02524b6c2bd8b64875310bc01481ad0386196437287bf0f7a1f045bb803b0f66011c025899914ee0a4427186791aba34ac1c38d810e8a1b3c46e870711be0fac3fc8b4f010203b21c3c7bf0f7a18e431587130aa615e45b242618f7e1ef450c8659031a1b943e08b7700761ecc1e8863907960afc190826107ba0e1c4ed816b00520ebc1d48b40875f137c33b859110f50ea60c683d1079618e40b5804b13d10e1e3e087bf031a1ef45bb803b020e19c46244385a6a2026a0f1cc491a0e145c6ae418d8f7e1ef4490863d0c6614bc1c281e30c86191432b8651031a148424e41e38f7e1ef449083850a5e0e1c9a881e2870f0e14191852f02061efc3de892100761f043d986390c6618ac1ee81ad0a7a2d7447b87070da21b3c1c3857916e22d9427c8a5d1706357435f85d0870f173c22a8006870b0e1429787bf0f7a248431e86330d2a14f43f1436d8f7e1ef41b643858f7a1efc297809906db2484003403994ee00e45a0432381360b1e1eb9350846b196496142218ada051205fc7c30f7e02fc062421d87ae10bc1fa41e38c7a18cc24f84a70d0205d20d6c6571641069645a8820831f1b3c327409b81364bfa0c6c63d0c6605d43278657094d062e32b864e81c3195c07041758f861efc0b7c6510d49039e3e187bf018a0a2c34980e6823300ec3e087bd165e19e453040db83fe110204dc03b0f861f043df87bd0c7a18cc31583d1079e0f141de80e900ea01b403980fd0136067c06d80c509b6039c356865105160744351927f0c9219fc266827d06c207c448b82370e6a04640e3829102de02045e78bd705de2fea0b7c03b0f821efc3de8a17143228144f58a1113f60c7c1b283830cf21adc430411980761f043de899712a625b433c81e31931039e3de83cf078a2fb412a80e581ca2504044895e81cb020404189f281b70f4403a80730c7a0f3c03680fd01d2036c9a483d70c7a18ac266840c81bf32646c082ef19c9036e319863d0946194424f8b21078a0f4404d819f0dca0f5c3e087bf0f7a18e431583cb077a1c2c47b83f70e0e074421786d10daa05ac2e7836101b6037c5bb8b5b132e29d44ec85e106da163c08480350646062a06fc3d1079618e40b5803b0f7e1ef43d980e70b2a0c9c06f899901ca254a073c03b0f7e1ef43d989d31362276c2c6832501cb19e493c40df80761efc3de847b14e229b453b8a610ebe042462d40db80761f043de8a1713d6250423d89a481371f043df863d0c6614bc24f853d0d1d00ee3e187bd0c7a18cc1e883cf078a2474578803b142a067c04d80db023214bc06f800700da0e1407e80e3885e013a06fc3c515e218cc1e887bd0f8600ec50a819f01b614bc3df8b75123a18f400380e900ea0e14251853d02de2d6206dcaf10f7a1f0c01d8a1501b61efc5ba891d000e4d6c0748175165636245b5875f1b2a19fc3c0409b81b62bc404d80df15e21ef43e1803b142a0f1431983d1033e1efc48e87c101c62d2c38540e38f7a1f0c01d8a15078a2bc431983d105c2067a06fc3c515e218cc1e887bd0f8600ec50a819f0a5e036c04dc09b17e9036e1e28af10c660f443de87c3007628540cf87bf16ea1f045b986e70dd22c3204dc7bd0f8618f41e783d115e204044c9891d12a22eea01dcaf10f7e1ef43e18b750f822dcc31e83d1079e0f2c1e283bd01be04a404d81012622264c4eb803b018a02045c5814f006a2f24539852f17ea1ba457d81d1017f0a2c3498bec80771ef43e087c316e60f3c1de83c50796037c094809b2622275c31e83d115e204044c980e30f7e2dd405f86e70dd22d6457d9349167a00ec01b818f171502fe05f863d15e2038c3de87c3079e0ef41e283cb01be04a404d931113ae0f440808993030e2eec5fa814f006e00d403f8c53167a29cc54b934903a2049a05fc63d15e2038c319849f0946194c34687bd0f821f0c5b983cf077a0f141e580df0252026c98889d7064e16541e8810113261efc5ba836d0bc2070c3d986390c561b94590879111e21f6445788db0e8e1c4c2be8b610aae15645f28bab01ce188a04dc0e301be04a43df87bd0f862dd41b685e115e224743e08b730f6618f431c86330c5600a40d68b5901ca275c2ca8327017e1b9404d80c52692128c24f868d0a561e4447887d911b61d1c389857d16c2155c2ad840f1a45026e0e187bf0f7a1f0c5ba85e106da026c0c68af1123a18f41e883cf078a02040448993152e03f416387bd0f86070c3df8b750bc20db401481ad16b2026c0c68089152e03944eb87c116e6) (ReplayFast.packedGroup 6 0x3740578ae703da29dc0ee81db0cf2046c5f4809907f10566130803701d21ef43df863d079e0f4402380ff133206243e08b7712422d5c208813d0aee293c05880e7984e307439e8c2a806f1efc3de8921007203a4003809d0c7a0f3c1e8804701fe266413089db006e00d45a08a7702b223240b4840903c607b448d80e682d318f41e783d101fe1bec073c0670242047c03983eb03a2039a0acc7bd0f7e18f41e783d1008e03fc4cc809d006a29dc1e5820881d302743de87bf0c7a0f3c1e8804701fe26640e38039020609841fd89210c7218ac1e583bd02d206f44ed8a4f006e00d45a08a7701d210245ab81e30162301c0968b1b265607b41688277000e088c99a40e98f7e1ef43e08b770b2a0c9c0c48b65025e180463b8155101e23fc452855d0e7a31c204ec04704c21efc3de87c116ee0f4431c83cb01d205a44ed8595064e0272074c18917761efc3de87c116ee00ec1e783cb175e19e439e8a77177e08242bb8850813b00ec3de87bf0c7a0f3c1e8804701fe266427182910072040c1de814d161e0274464865b074e1af45d980e904fa03b6341838481d32e3c3de87bf0c7a0f3c1e880ff133218ac57381e304c613345cd8689254502765d780478072040c3df87bd0f822ddc01d802901d20a3c04e8049008e29dc4ed8679064a07e40e28595167e056204ec0e904c210bc04e828f005200e408181890f7e1ef43e08b7700761ecc1e783bd1332071c0ea867914ee012c0ff89db070e328c193859502b22c3c6138817063e22d446680ed0d850e1e3de87bf01d21f045bb803b03aa19e453b804b13b607fc4cc81c704c210bc04e828f005200e408187b30c7a18ac1e783bd0e821cfc0ac8b0f102e204c45a88df119a1fe4075831f0d8609fc57381e304ca098c2668c9d19061a241c2c65525490c7e03c87bf0f7a24841c341f9864a07e20eac7bf0f7a24841e783bd03aa07fc0f8937904f907566bd8c1d0f7e1ef41e783bd03a903a6014826107f61efc3de87c116ee00ec3d983cf077a2d0426f86770b22109c43e88b5119a3074074899900a20a440ff86c503ab3264076c265063d03a61e8863d079e075407e403984c206243df87bd0f822ddc490803b07a218f41e78039133203fc07e80e9168219dc6be80ed0cb60fd4049800681d306243df87bd0f822ddc01d842f009203b44e18a76807309840c487bf0f7a1f045bb803b07a218e431983c5007207540cf8a1901d210bc2a480ed16ba35f46298bf5021a19e403f8aff14ee074454c40e98f7e1ef401c81d5005200ec271826107f61f045bb89210f662d0433b8591084e21f400388b501d223349c640ed8f7e1ef43e08b77031218e4319854916ba03b41e583c50a320e143758d031a0e2bfc39e82e31a2e1b8494240ed98a630e441f8515017e311201cc1d5007102fe36c928480731ef43df83d1079618e40b589db031200ec31983c5033e0ebc50c8109020e2d7457f8549017e01fc0408a99169e07441f58038817f0f743df87bd0f822ddc01d8b8b01da00d45a08a7707d6074405f42618c7a098431c843f03aa1ef43df863d079e0f4413080ff13321f045bb803b168219dc60e8baf01ba2fa21d7cbc91726037460143a989120db603580a481db16542718291038e19dc01b80ed08521ffc433887e84c31ef43df803b0f822ddc1308677168219e453b8049133207fc1b643a780f200ec27187bf0f7a1f045bb89db0b2a0c9c0e289210f66056440b88b5119a1b0c1c3c0e9000d027601481890f7e1ef43e08b7700760f4431e86390c660f3c30f861d09c6136c4cc8b4f01fa0124023809f013a01e453b89db1532286419283690c3604241c3428f80761efc3de828f052229dc0248998870b06243df87bd0c7218cc1ee851d07090db631e862b079e0ef41b642618f7e1ef431589210c7a3074695800700ea09821c3c103070b15245ae436d899e09fc0f1431f84fe2b9a130cd47099612c45ab41e38f7e1ef45ab803b15ce1adc3df87bd16ae2b9c0598c22831b233445a87fc83130f140c6863307a206240cf81d580ce0db20c4c7bd0f7e063449083d10c7a18e41e783cb03aa06240b5844113b62d04464886913322cec04d418983aa1ef43df87c116ee248401d863d0c72062433b8b41070a10da0c4c7bf0f7a24849a887bf0f7a1f045bb81e30b2a0c9c0148a1903861b943d9874b11c622d440b8157025206340ea8d071892248431e863901362fa421b8d2b03122d0420a9371082d078e01481d50f7e1ef450c81c3031a1b943e08b7700761ecc1e8863d0c720f2c4ed816704c210dc023804b0136266453b80790522138c33c832501da078c3fe856d116a2d94471882c84c31ef43df802904c2286437287c116ee00ec3d98b410cee164418f8a77051e0c943a588e1119620bc0fc431f8f7a1efc4ed8aff1242011400389990f7e1ef40338be903a201fc54c41e38f7e1ef431c86330a82078c5ae41d58f7a1efc50c81c3031a1b943e08b7700761ecc1e8863907960f740d681d51682137c33b85911aba0e1c01483af08520e9c18f832710ea21f458d89db11fe22d40b3882311c604a409f813b0e862d94527854f03510e1e01d87bf0f7a1f045bb867712420f4431e8639079e0f2c0b58baf13b600dc4cc8b3b020107563de87bf04c22bfc50c818d0f822ddc490803b07a2)) (q (ReplayFast.packedGroup 6 0x7fc735810110f63f2403688dd835e034246dc34905752366195831691830d3446048d385b207f44f448d1858a0aaa466c65b03bd232e9b9883f05f20c0416683d2919313c407f48c186ae0f4a45dc2dd03bd22de0fd81f0916b1fe442248b3892e0fe2458c2bf03ad22be1cd81bc90cb07fc43248ad80161f4243bc46d10ed22ae06e808c91530afc156484190821032427c46d0a2e213a453c2e503e92296226854b09524b22451d3511e61228697292908e470cf43914893802e1f42446c7ef1071222e1bf879e910f1464162878c90ff095c0fa487d882612a4206482f8a2e20ba43dc01501ba002495e87ed011921e636f8307057921d600a8df690d30c1c9b9486783ee219612b81f090c7019c974418b87aa1b440c5485f855a084c42ec2bf10b708b40ef485986e2095242bc51509f9214e169883e90a3196c1fc484f80260fa2425c23308e21a6a420c4a9089120fe36f835d057520f695484fc905f004c416c4fd25620fa2413c6d125a1209603381910305208e23884489043204c4444723857e0aea1c4c3890e45207e1ed928288771aec21d404787aa011a2fdc5d70bf51eee0368a388d1f01d434741e38f76078a074c3d501d120763dc890c90370cc4985481986564caa3a4c7b90e911b063dd86c082ab07140aa4157838a055a3c7c7b70f1d205e4338856902b22d441347d590b21f52409c859109d201e42c88068fd321643f447ef91561fba408c8cb1125201647988a88fff230446947fd918220123fdc8d911751fb646c87ec8fcf239c3f347f991ca2342311c8b30c451fde45886228fc722bc31147c5915a188a1d9c8630765000e3e280028fab1f5400147c98f92000a3f0c3d524ed06a60e081a8835707040d540eb838e03aa147c607051d0e163de838483ab1efc0ea47df8f824c7a0fcc1cf03f105e61ed817882db0f540b6418986e206223eec3d5268904060e7810081f7073c07d40f9839e03e207fc1cf01fd0fd61ea83f481fb073c07e446187b211820dec1c903791b2e3e186ca8d931f0c36443f387aa0fca1fcc3d507f114361ed850c8a170f6c285450987b614221f8c3d507e1103e1eb840e881b0f5c206450f87b6143a288c3db0a2111761ec845c88cb0f64232416b839a05aa0b3c1cd02cd117e1ec845e88c70f6423147db8d024a8a3cfc7bf0f3d1d5e3e087568f631ef43d847558f821d523a9c7c10ea51d463e087508f5f1ef43d747ad8f7a1eb23d5c7bd0f551e763df879c8f371efc3cd47998f7e1e62363c0690d8d1f6632f90f48f9f0abc3a182128f231e1c3c147618766188c3f088648e97216c1d947478766219c4324745855e08543a1d2f910951d060d780d28e7f019407780a688fb06bc9b3428180da11f213dc27b07720a0238ec2e5055d1c5e38b8d330cba34aa01cc06f00711c5e33386611af51bee97188868d8f1a0c12282288d8b197c6bd46c38f9e000a35fc27103e91ab66bd865f1b21039e3df87bd01cd1a5667682ef1b211a4e06e80ba8d2316b419e92a08b131624655467d948a02bc4c3467b9126232c45344b38f8612cc33d867d0cf22cd233dc7c30f822d4433d8b368d1f172423246758dce2b32338c8c111d5187e4b680b1145912ce3e187c1096516363e0858d14ad18763e187bf15821a44562461b8c36096c1328cc68c372bf464146198f821ef401d8b6f0cf229c223dc47b08aa1efc11b847b0eba2c522f0c7c30f7e00ec5b4875d164517463d087668b1f328467682ed18e9163633c8b1e8b1333dc1768c7e8ab32d5456186b516a1137e26f8c5f10be0bc4643454f8ece4b54280452f8cee2aea291c1af0295137e42f82ef05ea319226bcccf079e0ef41e583c526021b1c98144b394d229ac33b8a62864b1f043de832509661c6438b8aa689671ef43e08325046e1c74569447d835e036206fc3cb077a0c5406f823688f71efc11b8b010eb62c0a22ac7610ebe00da21ec7bd006e2b6c3af8ab488771acc4b580b1145510a653e86b314f5105e3de8a930c7a110c31984a30f862a2c5488a7b0d6a104220acbf10466361a208cbf108e2361a1fbc6bb0d6e00ea1f7c96512fa02dc4a443d187a2253c05b896887a302c40598a28875f03143e187bf16861acc545869116890e9e55b8b390d6a2cd21c3ca2512f50e1630487b0864b2aac9498ace82c30584091431f887618dc21e428f89ca4d0a130c4ed0bca1902111c7bb0d8907e627a80fc83c70a1c36141d58e0a17b43cd419f8396067a0c4c21726a505e636d851082db194c1fa41698c4a18a425141598b321834273864081d31a8451040e78dae1df204ecd7b04ba3262023c3f307ee194c251403984e208aa01bc7bd0f7e00dc4909370806f1efc3de87c116ee248401d83d10c7a0f3c02380ff1332027401b8b410cee307406e935117d100de07380370f7e1ef44908039000e027431e83cf07a2011c07f89990f822ddc01d863907961104104865b14ee07740ed8679023630741fc80dd01322fa2073c0370f7e1ef4490803901d2001c04e803b0c7a0f3c1e8804701fe266427181c7020609840c487c116ee1ecc31c844102b210245b2858902d205b40bb813b02f22864598873916e20d8c07380dd26b905a632d80370f7e1ef4490803901d2001c04e863d079e0f4402380ff133206243e08b770076293c0a5831101ce) (q (ReplayFast.packedGroup 6 0x302a214c7c30f7a10a25aac65d1a992d4e15881de95274acc65045dd83c617744804a9187ee1f0c3e087bd15ba1acc5724a818caa1a8a214ca9108522a02548c3f70f861ef454886b515252d4602d82108fb7194c3ed4b4f8d0211825a6c32f0ea92d2e9a880fc969303f407d82a100a52d1e36f8876968b0df412a4b4384f609f414a81f29683012c19b816a967f10b499e4b3b8dba172c2874b3781b2034c14b81009663095c4534b2f888218a42be4b2b895e1122591c399062d2c866388c6f07a52c6e0da827501b12a163688a7c949716740b549d98cca146a478c55709f9238e23683e90896144c2d6850e915b4adc10948a983e6095c172874490f30064725451b8cbe146a43bc2d10575210645481de8fb3005c456451b908247342368d771af621e434680630e261f6452589d910ee146c8c88b1b04ae08544f58011001a004c7988e6b208a238c0ff88f08a37292c3ec846d00c6146c9298b21106e27ac94d800d055a39ac15f8a849643234c6bb8d7b00c608541098257045a07c40fa81df046a07fc0fd82e5057e0b7c8228e6b07a60aa4186929b1302427243bc7130d1a21e442091cd08da1f6452589d91aee35ec03186430cb2494c28d919111b64c5c58d8257042a20e49458449089612a42d692c910ee159c3d84b1b83e207d40fe8b1a8a37292c3ec866b08da018c28d8839106e4a2c94d8449145212a43e6909c8a3735e46ba8063042a095c0f881f503fe0b9428d8e6a93b31b741ed89d90c9e018c2e58b03161649cc7e48f31213a007458fc01113b5276619e86430cb21b742e587850f06143c4d2860f0bda2762420c8790cb6018c58f8b2310721fbc9458a4b10822c847354b2390f2018c108823316163cc258fc257163d2c6e0fd8b1a963f21e43ec81f103fe2c7c7354b2180c62c0c5858fc91e620374238800914f52c7e0318b0b1e6208cc2388b0310f63f2258dc8db25e12c6620d8f0c9627172c4d24b0f83260602536c1fd05f207ca43bc6dd0ef629b4287485b90b6084a311c29b04a9146e006846d055e2134437928b0fa221dc1f484490896005420f84210a3617e43114b0d803a276a585c3db26a12c0e1ed937096030ddc14983d295ff3a9428e8f2895fb00544ed4afb97ca2f8c1e94af1a56e0842575c5150de92b9e217820895c315e40a24ad38a2a3fca4cbc47108da3afa1f1c3e310d6220c22484a9132e4b2246dc6df059a236a567c003250e298a3a1c1dd03b60afc11682ab0e860842566c29f0d992b160ad8122958312c47df4ab789d21032470c01911c12a9e21188769533220c2254a978662082253ec2d30571213e009890d109d0f8e1f18413081e265e2a5899694f708cc0464a7789fa29d6209854b081d21e632f87d910f248da539c4e5099929c623383f892832504444471d8e3a07d2536c5ed0f3d29ae1f485130a1d29a643783e894c711b41f44a6184ae085252ec01713b74af44c3888313b5295e1578a4fa5361b0a525c66b148f197c8ff4a458f061df41ce838494731e143bd83750f3d28ae1bd879e94530bc41574a218cbe48da420c21d085e119c4204a198cbe47c250bc213142b1d0c1564a11885e103a502c52b267927ee2d6850f0a2627ce48683e89363195c4d849eb907221bc94583e513b721f422449d98f3e0ed43d849d78cda274e32f90ca9387432412d8f98936314ac1fc49a58dba14423ecc66d0fb1266607880a2932f13f444c889511064a1c224887d07c5264e209840c914322842804987921a0f924c0c01700161b0a4bdc1b3099925b622692e509fd25ae00a8f5e92d305fc0e581990c81259628c84fc92bf226c27e483d842220f441c49538a2613fa4a8c41307c525063eb8210924310bc99e4781885610323bfc7810c921dfa48fc2630421247640a83b28c4712f4408862292374a24224490da50e000a47fc33d107523e612d821091ef0b8454248798cbe21e247ac1f703e523ae0ff81d691cf00543ea487990f219ac8ff48df950a07fc16f81f103e60e641e948cb829e002c00b8139101a1b0a43cc06311be464443c88531196494a471c2d125fa4c6c9a081de919735dc6bd88cb26e620fc0fd830705a207c484e9045052609b428c8fc909fa007444f87d50026076c32d91cc90f31b7c6bb8d7b0a96155c84e830710f2051c98b81f305720d2419992ee91bf018c38982a511be238c92982c71e6208cc23888e707720f1c0fd81f103e60a5c13682e5062e3f24443887b208a39ac0ad804c91cf0b1c798823307ae4dc41eb806304163f2447a88eb04fa0e6447381f291d70f5c47548f587ae11c445148e38cb2238c0fd81f111e30a4c0ed48e387ae238c8e6846d105e411411a8007045a01b4031820b1f9223c412b827d073208440f9883903fe39ac00688f3802a1f42478c46d07ae018c475c1f111cf07fc735887b1145238e38988e304660b1c79848e58fa2213415548e39aee35ec46988c107ae018c9b886590da2082c7e488e304ae09f410883a1107220c495488b909fa140428985ad07f21dfc23387870d35238e469865907ae07d40f882e503fe39ac00a88e307f2069c23387df0e0e1c343c382bf0d360aac40988be91c7144c29e84fd208a227c470c00b0fa9237e031854b0aae103c964909d0952139c1638f31046611c422488890fae084412b81f103f6) (ReplayFast.packedGroup 6 0x273204ec71707ae0354329864f0cfe1f043de86330c560f3c1e583c5077a086c0fa87350cea35ec6a38cc11b02360c64c809d0f4208dc17a8b21103e173c6ae85b315b519d610d87c10f7a035439a83228ab32a443e187c10f7a1562297ca910f8218f431584cd0d2a2b0a191c65f0cba364210dc21b05670c2415988ab1af50ace32e82b285d316cc28042b38cc6328210dc3230d59078e031844881ab078c06a80df8d721ac401d40d58f861efc32286490d4a1a8c38b87c10f7a037c0f882b309320ba401d803715ca026c10d8d7d01aa14ba174c2e90c8a1efc3e186490d460acc24c8717090e037c0f881e30d4a08b43e0867703161b3c33a83eb03a21c2a33ac1ad0d820f5c31e862b081a103c33a84cd0a96144c003805700de20f42c746778c8a1efc3e186490d460acc38b848707ae18f431580d511e2103233ac63d0c66011a06ac6450f7e1f0c32486a30566121c6a8849917ea017438b80df03e21a941168467085e1f1c5dd800901da332c10888390fde4a2c046844901ba12a406a8c2685d30acc38b80df03e207d43e187bf0c8a192435286a30f8219d439781d1081e0fac1748ae3153e1bac56542e985d21b14564467583c60c8e33282f38cba3602174c6e70ced0ace38b80df03ea07c417981e30f861efc32286490d4a1a8c3e086390c660acc1748d130cea345c3d083231a362b8c36e853f03a22b2433bc6ed153919d668987bf0c7218cc05f86d70db61cbc681853f1a36335c96486b3089e2d843ad8ad109f22b2a191c2e91a261cf468342e98da21b3c68d87a11a2d0ace38b80df03e20bcc3e187bf0c8a192435287c10f7a00dc572821b0646344a10dc6e903a22a8206fc2f30c8a1efc3e186490d461c5c3e087bd0c7218cc174803715ca1e2c06f80bf0d9e19d438b87bd0c6618ac24385cf15b62c143e087bd15ca00ec1e783cb0ced037e3e087bd05d22b9401d82f30e2e0f3c1e580df1a2e19dc6c040df8f161f043de82e915ca00ec17986450f7e1f0c32486a30e2e0f3c1e5821b090e0acc06f86778cf219dc5298ae715750ace3de86330c561b5437085cf15b60acc3548d6885671f043de8ae5006e1ba439e8aa11b060acc21e421b8f821ef457280370c7218cc10d86d50dc219d6689853f0ce9086e64583cb077a0c5410d8cd685d30ba43c5c6d703c619a42c4c665194d0c96039878a85d3078c19281e305d21b6c3d08669194d0ba617981e30e2e0ba448b87db259216243348c8a8d67340c319862b19fe173c2d98b608b1319143df87c30c921a8c38b83d70c7a18ac47e44df8eba2b62192c66919550ba60f187170f861f043df82e9064a15dc2b6858915562aa455686b309be2a9420488cf15450c9638b82f30c8a1efc3e186490d460f5c3e087bd0c7a18ac96483250e72345c47ec48711e34dc4266458985e6078c32287bf0f86192435187170c6618ac2bb856d0d8216243d084df1a2e121c6aa85cf0b662b622c4ccab1b2e0bbc67b44df83c60bcc32287bf0f86192435186330c561e843ad8d17090e173c3578ad485d30bcc0f186450f7e1f0c32486a30e2e1f043de86330c560ba405f86cf0e72137c47e85890d5e2b7c56e875b11e22b5466b84870b9d23f66788c7705da328a478c75b16ba31b41768c9489bf1f0c3e087bf15562aa455686b3154a102455186771b0635746be8ce50eb62d72174c7c309be0ba2467c6771b05230e1eb937c915719a464c487b80b222aa3edc72f16b615b4371478b86be08aa3a3c05910f51b163748a9a8d8335b43d08d708d2b0f3c1e583c5077a4b045ab93008b1f334c3d08cce85e7163c03a82f28bbb0d64115458f87ba1f0c3df86450c921a94351871707ae18f4319930d093d0e362be8a6685e74bfc38b42e98d5e2aa20f1c7170c8a1efc3e186490d46078c6a687db1a1e12345f8801105e60ba467684670d8a364405f86d70d9e35946c98d8d0a2a0fa4438886d10264a9c157845509fd0ba632287bf0f86192435181e31a9a12345f887db1a1e004423386db0daa1b846c88d8d1aca14541f4886d254e0ba465081f5060e23c463a42f38e2e0b940fa8ca1071a0ba636d927083c72e1c38b868d0f821ef43d986330c56110c0f182e503ea32841c686db0dbe1b546c88d931b1a0ba437085cf1aca16cc179858f007600dc56d8b6f050e1e2c39e8747119e1b022c7c7190f82079456b438d99420b943e087bd0d2a163c2bb873883c7110c38b868d0f861f04319862b0d5a1c4c05f86d70db61b3c6b28d930b9e33b46c685b316c226344c7838d03c61d745ae92a116ce17fc27185dd0f45078e1c687130f861efc58a8b690e5e138c5af81e30bfe230c47e87a2931f1f043de803716de1ba437392ab0555263638b86ad017e359436b8d930b6618cc221862b0b9e1f0c3df86450c921a9435187bd0c7a26344c88b63046d263638b86450f7e1f0c32486a30d4a110c35680bf1aca1b5c6c985b3131e1b6c67686cf1b1a18cc31585cf08ce1f043ae8b5d055e26344268a5b25162a4c2548446931f18cc05f862b0dae173c3df863d131e2c545b1d323013e1cbc508849e96c31f043df87bd15b62b5c56c8b5d8eba4aba5adc6390c560f2c1de83170dc215f2549c7170f861efc32286490d4a1a8c2068a9303e20354024932281ab01b406a4b598b6622825abc26304ba))))) (q (q (q (ReplayFast.packedGroup 6 0xc8c0d682170966039c15281750f861f043df87bd2702178439a86450db21a94354834108aa11ec65e82a70c36074408c461b8f821efc3de8af515ee2d7457c45e1842e0a9419181ad0966156401b83cf077a0b942f081ed103211f413b45e1842e0c8c0d684b301ce156408c8cd300c6334c01b82570caa1d0a2acc323035a085c25980e706d618cc31585cf07b61b643278653161615622c6c7c30b1a2c72259c2a506d600dc12b87c10f7e1ef41e283bd067a0d8436b877b0e661cd42d685cb0a960b949508d43197a08de0318744842f0c8c01b83cf077a09e4462865d19d906b6191836b006e1f043de86330c560f3c1e283bd0c9219fc39a827d04f207b446283610d5208dc08c417586d600dc3e087bf0f7a18f431c862b079e0f141de86510d9e2ccc39987070a2605d433f827903da23141b082170232356467b88c71ae202fc0d68437099234fc25942178c6618ac28185ce82eb1f0432887bf0d9e1c1c289870906d600dc12b87c30c6618ac30d81750d46119c2f0861f03a219d42d685cf01ce0cf410b88c719ba018c95c9290842f0dac10b8d428ceb1f043df86cf0e0e144c3de83c5077a1dec1b081191ae2231c67b461f8f821efc36787070a2632f44638cae8bc323142f0458f80c6163a10bc67f006e095c3e187bf0f7a194436881750d461df43bd822d042e119c2d68cbd2522018c4a0461b87b61866328864e8b1f250422441198b1e04622f0cb17006d046608c84550c31163e3e187c10f7e163c22a875b16522cb433c8a5e8b1f1efc2f0858f0cf229bc3ae8a588b1f1f043df8b6d0eba2c922c4c3e52512078a2acc36b0f861efc31e8633093e2a02297c6830139137e1a0843da56e08521e5c6550d490dae01b83cf077a03b4159827c85e719c441b42b387b24dc210dc68107b2027206ac3d70c9d00de38b83d701aa00dc09fc681013900de076803681bf1a0c1228069044d036e237882e806f036c01b80d50e2e0f5c32a864f0cfe19746c140db806e035438b83d71b26031633f809d8caa193a01dc3d724ed00de38b863d0c5600dc04d84cc806f027438b863d0c7200dc0f880db081900de01d80370c3603146114037807635346638063013a343c06a87170d1a04fc01b821b09521f2c23380df0b5a11542d982151aca20e4287886f0a26254420640df80761a3438b80d5198e086c06f813f006e1f2c23384a90f7a353403187590c6618ac1e583bd15b6112c2e788850f9a19c43b3833d068233b415e82bb09be0c6210dc7bd027e1d6431e86330c562b1c266821b15b608de58185ce843718f431587bd027e2b1c266803b1a9a16cc5818d64827f00ec6638d4d00c6035438b868d01be08dc09f8d910f821efc10d42379b221f043df875b04371c54571413f8eba1f2c10a846710724a2c22540df9a9a1d643e087bf0f7a18cc31580bf0e66173c6b2854b0b66228456c84670f9500ee06f80d500760acc4b9403b80761e84179403b81be035438b821b00762c0c05f83bd0c7a18ac26687cd037a04fc15881f5046e0fdc1b58c0b18560bd460343f787ae18f41e78b4a827f18ac1de81bd0c7a0f3c1e582b9063207c4206813f06d6012407f436b8f7a0dac30f8ac686d71ef41fb867c827f1994615403b8eb2086c06f836b056218cc31585cf0e2e0f5c9b8803a818b1c5c04dc3d726e100ee01b809d0e2e1a343de863d0c7218cc31584cd0ab24b2401d857d06121a541638adb15422b1c24f809b0dd203142228d508077156401b803b0f7a1ecc183813f02821a544dd8a2d15b62a8456381c50b2a180c2ea881d09aa18843f1436b8c661d6431585cf01be00ec04e80d50e2e0f5c3de863d03ea0ae49b884cd0d2a14bc56d8ac7058e127c21e80c514a6111494a421b81be035415e80df0e2e0f5c31e86390c560dac10d83070b1215f447892c88b13037c10d80d50576137e04e81f1161610f63e187bf0c7a18cc24f81d10515086e1b5821b0eb21c5c31e86330c560f2c1de83190b12097421e85cf0f9a135e58184cc86d71d6438b86330c561ab210dc0df01aa0f3c1e583c5077a086c4b983090cd24c0210dc665199d037e3ac809d0e2e0f2c1de80df06d6163c26b81f504360c5a1b5c3bd078a0f2c1e780df260632e43ac836101aa1c5c3e087bf0f7a18cc31580bf12e61ccc2e78cbd05ca152c2d985e12542140444f881305560afc1b5898f27021944384436b8d6a137a06fc759078a0ef41b080d50e2e1f0c3e087bf0f7a18cc31586650cea1acc05f89730e66173c172854b06d633746a193690eb6037c3578ade8d6719d467a834101be1f0c3578ab28ceb1ef433a8cf50682037c55a46758eb21c5c319862b017e173c1b586751a8d1ab605f85cf01be10f210dc759078a0ef41b0863d0c7218cc31581f103fe1104206840f099a05042b685cf26cd027610d871707ae0354329864f0cfe0274354c65d1b2519de233851310a1027610d83230436027438b83d701aa194c327867f0c6618ac05f85cf0cea1974663467596aa0dae06a871712e61ef43e087330a960b9405f87c30f7e018c1b58d6519c20d043a287cf055e0fdc116884d05164a2c23381e286d7018c2d9936919da140444c8883089a0fdc93d421b8e2e0f5c06a86530c9e19fc04e87c10f7a351c6728cc11b060dac6c080bf12e61ccc6ae82e50a96) (ReplayFast.packedGroup 6 0x10b420741d586f6075237bc3d7090e1a041fa8851013a1a8c353842d085617b437b824f08221e6c261876d08b92d9e13a80d1073607d25b2c071098a11820acc3d7081205641fa85eb034d2ade56e8ab70d9513a620692c90b32110214cc29909d22b742064b638d0a4c3a074c0e90e152d8618681f496bf155427e4b5d829e043a5adc65b03b908de11b8b59865a07ca11bc04d03f208da2f3c7990f3e18942f387b10f092d5e220840e96ab13ac08044a789da4c742534b4f91d60ca41b5426f84de0f4a59ac23f16692d2e12086550d4d2ce632c818e966b089c11487cb15f1031e14b80c701f92cce28a89ba965b16942d081a69603196c03b868915ca077c0ed822906de2c02594c0770d122ca4252415982b218340d3859708212ca632d885108c60fd42cf86070bc6139c2084b27881a4b24130c60504c12c9623783e4963b090458bc6550d552be611f845515c62be40ef4b158b6625b2582c07304512be61b78af896031a2420b822707262be614a83d295ef17cc0cf4af58bde067a572c1df0662076a103c20703b92b8e11f84550662077a56fc0dd00812b7627986ca95b707fc56b4ad98bd6104256bc1db06ee077256ac577028d254632a8683047a0f040ef837b12a1129603b84608943129431884a095a308f4969837903bd2b2e39a873b0b361d5a564c6130f5d1fa63f48870957715ac39d47f18fa61fc255ac41b07c92ace057803c955b080c0f74aab829e010a554c37f07a52a8e2e389a484c316641304aa1896e113254fc44d153b4b942804a9b90d62a4e441936c9523179424f4a81890a10b42084a6f86560dc252fc22b06e2089a0a0c39b028218440de44178d12105a1b8c29b06e20f4a52dc32b07a5296628e83e694a72e54500c1cf039a280235ac1c9039a1ad2516c1c903960d640be4a0183fe01324f7c1cf039226824e7c1cb039a4bd24ddc99307d1268613880d0933b017c3ea4993a56213fa4c8c36102f9263e3378cd8931b072c0e6812092e7073c0e481cd139e24c405889ac92d31b8428649578d4a1a9c1bd85f10f3513a627482990d95254635589418d4a24e627786ca922f165c47ec60d082123c62e3846291bf1b7c15d48cf88da078a463c2d3056d231636f82b8865f0cbc3ab48c18b361d52281c5970a0615f2455c3390ead04ee09d8166911b183c1ce87310f5920f62438b4e906b0dfc350879c8b5316a419d816a905f20bc040808912ad20be4f78083127120b62cc85a7028d207e2bb92c8903b08cc53d888d16a1206e2d487569033171c36e850e8fb712641fa47cb80d2089c1c982288f8f17942f5850e8f8702a4052829d01fd14a629487c1824a048419992ea806f00dc58047bf806e237a3dec03712d11ece01b88c084c300dc1304159806e056238bc037103519e601b93588c8300dc99b4411806e19021e9c03707a50fde48683e6879f16b42548464878b21bc46a4037806e0ef61ec937c875f4aa446a436b83fe07ca01bc71707ae001c0368036835b08cc5a84037835a0f3c1de827d06d61c5c33c8037078a0b1c1fb8255075e11c493e841117a6098c5e2478b8a2a20b231ec9e5025a2682319c9df025e2672315c2e50a96221a214c6d725bd10562e5817e875f0f3c1e2803704aa0dac31e862b077a133413e83af178a308c2148233181d0ebe01b863d0c66128c1b58679082a0eba3adc0b1015e163a3a0c68706be08a238ec2570e390dae01b836b1ae51c5600580171069083e22684a9041e4b22375c06d0e810c9634383248dd315dc18a46e780e60612362c3410e891b062b685108d7322e444046b5860e050a359c0730c35029e03480a68cf319e46a644298c7a18ac1e783bd099a09f421446ada6521fda354c99307cd1a5620983e68cfb14541f346798cba351a33ac0630c734a34948461f80ce0644054461da54e13ea30dc647000d178602f80ba8b1b064409245598ff61a62259c7a10a9d11ee03a85c908c5105e03b8228875f00dc31e8633079e0f1412a84a3082e18741d78bf104c62f4a1d7c47104660ebc6634415879e0f1401b8255096e331c20a8959016629e222ac23f03b50dae32e8d868647020455e423783fe014a10cc3d725bd085e0e1836901122af2107c54b0a0106b638b80bf87ae4de201bc0370e2e02fc31e836b0c56133406692fe817f264c05f40ed83fe076a05fc0bf0ca600dc3e187bf01da06b434182190d4906b60768037079e0ef4036827c81db4ba405fc0ed006e0f3c1de827d00da4bfc1b5863d0c56132405f81ad0c7218f421b87c30f7a2ce459a86af1af506b61b58a0082eb4a2c0f1411987ca4a1c41840e7848a127a05fc0ed06460dac31e86390c6618ac0ba81ad042e12cc07382371ab232e46a88341041e04642c685cf07b602fc36c92f3086d083e152836b006e1f043de820f1a861b6494e81ed0e69083e073836b1ab20d0401b82570f861f043df87bd08aa1cd439c86450a961a94116820f107220dc954929b09fa0ab437686eb165911561b5803703da198c6484237864606b410b84b301ce00dc12b83cf077a156422a847b046e04640f68278846f0b9411b8cd288f712cc07381750f861f043df87bd0e6a1ce432286d90a961a9435184670d5204640e8847b1ad22d64665447b88f619746b2447b8f821efc2d9861b164a1ba459344558ab2)) (q (ReplayFast.packedGroup 6 0x3efa6a3c64726a1350e7ea865d1f9534fe7c7865d1f2522d645a86f49a7734ec33386611f9134ee7d4865d1f5934de18382b89a670c2415c4d2f802634ae44f887109fa0ffc1f34d1b9a36348e33486631f9123c64788f769a373dd432e8f729a2f198c7e648f18cbe3dca3e3c5c711e21f1c2324d138bc61042687cf6f0cc63eda685c4131781341e444844a8a8f0d6415d45458a8e18bc2a24d03845a187a1d7c3af0de533fe97592ed0b3a102a67dc11f25ee049267bc7fb10d533d62308b27964e1192667c89b09fd2da632d8b6887131ed41c4485b8cb2216a549c06115251bde32d86f6903b016c40e42178bbe085a3dec0670f791ab60e286ac846f07fc11b49178cb2245a0acc65b02b12be61c98af8950310ac5404a7b80b629ea143c4e5199d088e1438222970f0cac5c3487b801221ea678c269116d32f62ca8cbc98e31a046384c498cb23122676c6570a7a4cf2601c6e10a212ffe0388bfe82770cb409d45038c0a140a478c68511e127be03789ee934301bc4d046e786b21b9a43bc6e110ed177603985dc90ab195442a40a186fa0282381c5a10e052e560388c02970719545ca4a2d87462e0a455c0731459206e2d288aa86770cec40d4b2d87aa2cb23edc6530fb51d060398740906b17c441a4b418b4e2d02674c6e10579339632d83f4918f1b8415d485b8daa0b4c463833d10b53386006842307cd09be0f981f503fa07ec13744eb89d603f266ec37f19af17b43ce4cd397360ae2667c6310c6e139c1fa83f30cae150a665c31103e9331e36a870c99830a4c13b485584a2076a111c6b70445203e7d48fc9095e3eda17bc295073207b413b415782ae0bdc42a880e997b0c9c3a44bc18aee103a55fc01113e5290e36e864e91f72f045de87a11769205e40b88fa930b073c0e48a43130a02bc55f448d8d0201ac2468462940701fc5014cb98c5a18fc2664caf8c7e18d41ec83d5093932ae03881cf0392327254eca9d0895329e0e483c30c7e18d41e684a304aa286a651c4b704c6163a650c1c90396060264ec25701a132662aa850082f31b6c15e873102f11ab63dc83270b2a1ab43a44c958aa62592648cb770821322e20692c90826152c5b64c878cd219bc33191fe96af31bc5ab48f980be23e2641c6050af5046e199811b18ff168c0b54c7b84e207c2252c689094902860508af68e070cd4381875698ef0a740804c758b4614fa298c5310a6e1042638c48708c531be20784e725911866367861898db118c272846498cf018c5674c658cfe1b443c9878298bf1794251463980b608cc238863898b7196c29683f8956b003455a4c57802a12dc95f4a5b86b201cc16882b50576192432285dd045207741498399047a296a629c84911320ab427f82bf18a3144c0924c4da54e3102624c2d30daa1c3a347c3d90d1e1724622c6490a2129be139826b07a528e615d8329057927a63428a38922f0e440ef8a6f13d11f1e27286dd0f8e1b744d289170a1d310628b84fe987b15ac96441a787aa069a611c4ff25aa1d92227c6350c5a113c27b8c230b9e015c0e581c9184e30e40318c0e9873352c32e8d44985718fc31a849d179d309e1af817c98470f644f6c057000d26ce0e581cd136604244f644b38aae12ca374c3c903920eec0e681430dd2051260ec33d0559303e662865d197d302e3358c6697f72fec69c866d19192fee337866b194900060008b3297af1e2444e4bcb839207341888142889f015c5e58bd71806113a5ebcbcb17f601645eb4bfb97f62fb45e54bf5839e0724069444f97962fd42e48bcb17f62fb402c8bd7039e015c0e4844f134219bc6494c07839e07340264c03839e07245ffc4c501a52fee0e781cb25a6113a5fac5c91a412fc65f08be98cde199c64f4be599f2199c6864be19a6219a4646444f9796073c0e481cb00ae2fa45f08be500b6113c5f6c3c907860f341dd85c915f52f965f28bca889f029422780d297d32f2c02f8be58b9232ea5f0cbcb17af172460c4bcb97962f5c5edcbdb00c601846064bdb996e017c60b4bd79796073c0e58bd7182e01649698bde97af2f2c0308c1907b60174030935117852f4e3338c14979f073c0e580a497972f2c0e780570392034c068862d0c7e0f341dd84c9179e09e25e2cbc917892f3e31681c903960f0c1dd8057179e018c65d8cc5082a19940be83610f5e2aee55d8ccc979f18b40e481cb07860eec6a08d4b082a19940be83610f5e354c55dc6e106122aea5e5c1cf00ae0724069862d0c7e27bc26483d717964d4402e8baa9797323c3348d4a844307240e682209793018c02d8bde978b2f4402e8cb6977f199c6b14bbb87920f0c1e683bb15f6145c5ec4bb38392072c0be4baf8daa0ae25d5cbcd0cd22fba3bbc7770f5d2e9608484fc9743108c20c8ba2818f13ac0634b9b86620ca40f94b9584a2077a5c9c06d035e11f45c7c17d0bd2067a5c5c94d025a24c217acc8f05ea31aa549c02109622a4c95e4b87878e0efc19481dd03ae195412a45838522138c111457f8b06189c2bf47f788d211ac3fb4b8586560a540f682089707185c0de42cf8c9207d40f982b9057a0e4c14a8331059e0f4a5bbc59f0b2e103a5bac73b0e6a15843ab4b738c4a18c42664b71849e09241e94b6f848e09341e94b6d89fa4ac41f34b6b873a183c39887b096d3130426381590822) (q (ReplayFast.packedGroup 6 0xf3413e4a45801a2912a17ca0128413db603180611ed93a16030805d1d09010e0098042a85b26749fa542b8026145c64554298952207a819c6632065450e3369142a84f08fc0ef54258cca43baa11c70d19bb3374384542195b64dbc0ff80ed03e60774149839917360f4aa0fc01913b5507627684e8a837018c4ed5419973600da564c7370e662b2496454178ef650561cb87b09557005c5555413966a08fc7b753d5802e4f52a08c4b726d9503e3878707066a2302a06c8892521502e00b814f08461f92521c68514851efe076936f05261efa3f4c7e921094ebe00f93aea813196490053cba796464aa03c65d0cbe46728c6c65f2319501632e9064a5ab007c96a54038c8a15dc39b49bf85fa26fa92fc09d0cb2497aa00d2b710754ffe32f9054a7fb0cf415753fba13e199484e53f98cbe42929fbc81303d223429fac0130a2e4df2851c66921454fce17688e4a7e30dbc171538183c2198c9c053ef8cc645129f6c66320514fae1768a56a7d3198c8c753e5801a4f929f3cde10cba37929e3d3c721e5442687b865f2211431685f865f21894f962118017130d4f2e3329190a64f4c9c8195367a79643da829cfed0cba3fc2823d36722751c468299046884f1d243888426a7c74b1c34c50438cbe410a9e6d3cd23094f86793865d1e4549be730865d1cb94106820865d2079124e249926ea7bf198c90c53dd9c5a4f6e32e8e28a7b3451c32e9144a7af198c8964ffb8a3a3fea9eac42315554f4e3349188a7a315c426392c8a79f19a43319236891b173424650e7a1ce197487553cd8cba46229e5c65d22052a6654c83e8a79319a4331924aa78f197487e53c58faa4df29dfd3bf231d4f0e2e68462a7833ce432e8f2ea6ff14549bf53bf8cba465a9dec66323f94ee633192009f774ee47dd53bb8cd2198c91050e3a1ca197487153b98cba3eda8cfc669233d4ede33191e6a76b4d7489653b3a21e197488852d58fa24b529d7c47700b227ca9d3d3af0cc64e9a9d7d3af23214ec601189f2a75f19a485f53ad9dda197477853ab88da0f8a9cdc46d27354e969d29176a75319748c053a78cba430a9d2c65d22f14e8e00e93a184c62bc29cfc66923014e763349178a0a71974829539b80c60f8a9ccc06116194e5e32e8f1ca72b4e5432e866321c94e56871866924414e4e32e8fbaa7234d8c8f3538fa71a197433190b4a71b453c33490b0a717197476e5389802e37229c3cffd0cba3ffa9c2c39904ed4e0e3348f30a70341143348fec964f2e54593537f933a4df644f887114ed4dee089813109f94da6858865d21694d9e32e913ea6c719748f5535f8cba198c86e535d8cba44c29adc01d13394d6639b8ac9873a2b226bac561081d2d962b08d74964f2d942628b26a487197c921534b8a3213fa9a4c46d268b004c28e89f2a6870b146c553418962113296dc66125b54cee32a86592455205e32a8816a6730d0410a53378cb2488a99ac6670cc2492a40bc65924990d0e40b8342a657195490f53278cba40da991c6670cc24882990c05d13e5100628a8400a63f0b14156531d8cce3cc298dc23304254c463338661232134be28b84010faa34ba7efc47713e52db60068dac880b20044224401880a10045b64eb39d6600440078fde9d673acc0098e969dff3bfc008800f20393bfe77f80131d51400628b9000a09f145c28a904ea61b145c28a9046a617145c28a8eaca60b195432d91caa607196c7cd52f98cce198479850018a2a400297bc0590fa14bd602c8986a5e3145c69752ef8cc648e2454d36f03fe22a2971c20903ad11962e68464a5b719bc33390f4a5ab20e447c47918b5a1e4437a52d18b5a4ab2961c2ff03e94b0633386611cd54ad6333866123994ace18881f2a5630b1408948ef902623ba957ce470cba392a955c66123694a9628b83e6a4831474920435b86b608a2951d27d00994a7e8fa865d23e115662ac886aa53b199c3309236a37f46fc32e91c2a52b199491d5293a34e19748d5528d852e0f4a3f4c65d210d010e00b814f084633843f48042a513481432e9210a50b0c2439b5283a052197481652818a2a145c817527f8cce19848224a4599c2005c48645e78bce291254cca9910d549f60b281670b4e014293dc6250c5e15ea93cc23b045149c61e9934b0c7615ea937c49b08213fce7df865f1f893f5e43792a914ef29dc1f348f19a2e23c27eac56d081d3ec60c881209a2f19b468b4f9388da276a464c01918cd0d3e31885eb0f8508ae3228643069e0af41cc822a8153028c46480a89eeb0cd43ab4f6f8396073c0514d978b2e15226cac0250fa12f5e2d98bd69b271e243b24d9186164dca6c6c399006d067624d819d0151362e52782ac9b13106c4c34d878c6e360e24e87c29b030e8439a4d7d87220f4a6bdc1f511b207c26bcc39115d135c63228d709aeb10cc2074d738c622dcc2744d718abe2ddc28648fd88ca31b447e4ae9872607d2518c6250c4e1522517c6310c6e15224dfc20303e526f65748a2f025e26f24d3c9a7146204b44df4d6d865a059a4d3c1330262269a6acc50d1ab214426b4c39f037935966b286650cbe3f226b2cfcd0cba3f5a6b0c1cd0396047a6aec29701fd35662f185489aab21c41f44bd397a630826a8c27d03e1094e6a88fb10cbe3ea2125c25304960f4a6a8c6670cd63f5a6a6cfc30cba) (ReplayFast.packedGroup 6 0x258c05b8946870f073c0e48386976318fc31684cf07ba18ec21c8c1f176234b46c2841b09720e9aaa4c62d039e072431f84c901a5551e10995458b5a0cf465055439ac632ec6518c189b13006c6c455418c7618b40e4863f0f7954fe031953da52e078a107d2a92516083a459d53b11662cfc208553b8a6614e420855398db60ae2a9bc3392a6b0a6c1044f75965a206c7ba8b5a94fb1b5453e55338bd6150aa98c1fd03e52aa65ad81df03f62aa2a97c60d0af954365968754998f54b40fa839f07a508161698659198d015632d82052a1a0152a93c46f15311e7ea9381668bdb2d6c1b881de8b771e643cf85bb0bda540aa96c1f3052a07d2a95c7b1070a183c6015529866653e2a93c59d0b461432a92c6db1a6549b62cc926caa470a8408055218b2e17b4208551f86f61e6aa8ec333022e059a1a4c34911bd16de3f188050b6d546e1fe84bcaa3319540ed55178d960a2a946c3992519545632d81daa41f192c907551380d208fc1125511840a076aa87c3d526f1200e3f68802a9e31b5416994f0a5ef007c97b4b4585362d12a86c29d03b5542e1bc819ea5b30e2c0d54d8d80b6003c3e44d7d865235f2202c519058a101446848b784da22da1adc32906b6363496c53e3a7c60842a84c00925a90b3e18482ceaa0f1b5415d5505860e07ca4dec6e11196260417287fd05720afca7749a7934e26f2648cc91099d540e370850e963b1a0c58e550180ee1a2411354ff85a619640ec50ed8ade0c2c0a550cf8db60c2439d4feb95a6432486785191fcd2b4e8768ad31fd543b628e851721d953f62bf857d0b321032a7dc23d059a08a432181dea9f31b8415c54f78db60af2a7ac6db0dbe1eaaa79c35900e60892a78c917057553be0a7800b022553b62b1816b028553ae35386a306fe53a62f6879aa9cf1b4c295850ca9cb178c2cb86050821536ea6d933ca9c70174237844aa9c311b485954df86c253761ca817ea9b70fe4130850e95b34cf41fa859715b13fee28a8ffa8d271fd434954d986824ab2a6bc8c3190d504e2628464a6bf096c96a81eb045a07dc0ec45ff8cb245421c4c5ff07111efe32c87bea50701a4a094a4387b2290a5b1c3d916c52aae0058aaa8f8f1a143e3527fa4fe4a0a11bc3c7046d42263379088a4f319849af520f80d249e21adc68706b5088e26a82229d2b01d4907446580ea1192741c19102f900e603780070c9600e247bcd991d0623dc74a538ba7163b6a4f7c65d1b5d236632e8eca8d7f3c3432e8f1080731afc63d803913de0e4446c54d584b61d12a69c65d0cbe4572a68c6d10cfe194406a522f8cba48ba882c65d0cbe4412a64d4c921f1533e3c9877aa6ab19449aa4fd98cba3f62a66c65d1b99532e28b804294bf1ff408849ef84e227bc9618a5ea993199487a549fa93e3dfa883c65d220d531e3318f7ea98b198c8aa54c38cce48baa60c6651cad52fe3348e7a966b01a459a52698cd249a29f9c02327e552f6037822894bf31ec13894af14bd52ee262840c964f01c459353198f264c62a09c687282552e633586611e694f0e335866122a547be8f7866523d5483e34293c288cb1a142324a47948e483aa54c665295152de1208740a84332d4a108e10a427484c332920ca96b19b48f754b38d9e485242fd2752536217aa58c1dd03be07f45b754af861e09d40fa54ad80ba3b520e2c1c1038a04d24c9c5b313251ed63da87b70ec552ae2d9846d0ce9264e4c98a6291df50bc73847258cd2484238fc7250e3e23bc15754a98cba480a844c6690cda483a843d0890cca421aa53d2170cca4842a52d1350cca44c2a51c7930d45466e334919aa943094411a549f8cba3e0aa4ec51512d9031e0638050a9370a8407f549980c21f52a4bc3b9070923be4778766a92b0074a49c0610fa12a0e00c8e5e936726cc54153d580264f528a5c66d2295524691d865d2489523e1d187b0a5bf1b4496f548d84c6017c21e4a4f949e28a2a0bc793282e3192a45c7930e1d52163369484a91350cc97e83d2a90f007c4ce54838cda198ca4154858cd24982a41c66924a904e600b814f027152062378ec8a8ff006400688a4a8fb493c332924aa8f739bc3328e6aa7ff19749ff5479a7f64fe632e93f8a8ef32043348cc4a8eb19a470d54738cd2495a746c05b1d1951c689d805b1e351016202811291270034449546f8cc63c8aa36c46f13b551ae3318f1aa7d7008c9f554699c36197470b4c8ba20e197487d496d92da322aa33c51526f9519623783e2a8c716cc452c7d526ca222445254618a2a29da52bc0630682295aa2fc6bb0ecd51762d983412575516e28e921ca47f48fc33490e8a5974b2c2ae54598cd2415aa2bc65d20d91cfe128873ea48f19a492352638cd2498aa2ac0630899514e3319452a803007c1a0805f2801514e334909c98af018462b545192ae077aa15c517285625b62d984a912d9513e30787aea89b19a4336922ea17319a4336915ca16b42d433290b8a897197c8a75449a84a511e336866924895096a1290eaa46319a491854458cd244fa94ad2951443288492252958cba4a528ced19d0cba4f2a8ced19d0cbe4642a21c6651eb13ffe3348ffea8831314964543f8cd2499aa1ec669245950ee0f0866327194b5602f92d4a8731e1c3b25359a6b21ccaa1bc65d1d8d50d632e90bea86708f445d54318776)))) (q (q (ReplayFast.packedGroup 6 0x1ad42c0838d006a0f341dd8d510a0a1b8442d80350b020f5c4e78a01000e2814601850f0a96144c9a38bdb14a1294e32e8bb494a326f4aa78bbc90b700d42c085050d6a273c5ed822d14a630146358c61185e0054005885b256e08b4108821304ae0cf40f881d1118d216e31d862d0afa4b243ea87d10952222441c95468b0300d428286b50b02302c63c45818a0a273c01a86b514a218ec31685810c7e132c5008aa510b619ac5de485b939e216c3358c5490b72abc5ed814f0fb2260441c92a712e6232c6068c2918320b9464a885b18492abe2aa855b1ad52a965d18c151a7230ec690814f0aae25ca542cba7029e30fa528c5050c7600d435a862d0b02300c1ed80072a9628160e8817b118d237e46f8b3d19f1221e6028b8d11963002282c505110e00d4aa98006910f00d41e483cd07760c5c9bb473d8cd633ca282c03507920eeca188505062e07d2282c03528621cf450081c907860f340e68143028a0b942a58a050a0a305c5d38d4514a2347c11081f100ce10ec6a081d104aa53446b08d4f110e30fa502c1cd039205142a5803502860b9450083c3079a30345cc8cbf14a232d411081f100ce10ec65d81d104aa53446b08cc9110e30ca282c1cd039205142a5803502860b94a18873d17b62804116863b0c5a0f0c31f8635079a1414033843b0af20954a68865503e207446b08543140a13a42548a85154335ac32f8d5a950b1f3c19e8ca10b5a2a7a502c54b045a0fe42339543114255143e74505806a50c4500863b0c5a18fc11084cb087e289c2828659140a2a12282c63b140218fc110843f150a196c99e852d0cb64cf40e681c90a0a0512542c63b0c7e10fc46f83870cc2306a282c0050c7618d42a4850519ca02643274a279a72197c6934989888a4d9239ec3cd077609f46798c11144e318c01a8a01173a18ec1e481cf078618d41e6875519c6294466c822103e2019c21d8cdf03a209545ea94d11ac203742a18cef186a146439e898894a318ec316863f07f61074265843f070d289e1e483bb02520c5c01a83cd07764dda511c7e70f9126e613c80d6932312c460449618616050a46fcb3d1a0a10745cf47a186ba172c65047538ea6347caac8d308ea712c425c8d4a81330f0c1e680990d3e095201ac03517e11a7617a843a8a0f07240e589f7015e278a132c6dd018900d601a8265006a327c28389cf006a08b434e471987860f3412a806718551a760e781cd198a313c96a8013001634340718bb48a0f00d431683c9039e072431f83bb0a0e02b46608cc5193e33ac266825b0cda363c40f831318e60bb455289610162288a283c03504c910ee31683c30c6a0eec1b085cf194109960e781c9079a0eec13c8c21041b01b40684035806a0994036820c85eb07240e583c3077610544c84265879a0eec13c81cf03920344106c669181100d62838035107e10ec9b9403585ea18b431f80ad099a30f41dd862d0f5e141c4e7863f015a133417a881f2aa209945ed83cd04f208b41e483c30c6a173c65083d12a820cf412a8655081a00d415881dd15ce1a741068cb7197616cc668469d90721f443348bb1191100d6316863f015a133417a840d0a0e1b6c4e7881f2aa209945ed822d039e073415c873503a20b4c02680351eea084441c87d115723acc61b87d9173d141e316863f015a133417a881f07920f0c31a83bb06261a743d783610a0e1cec650856b0b9d1a7617a83d707860f3436b869d00ce031412a469d8c5a18fc05684cd05ea0f5c36b881f079210341328bdb045a073c0e583c3079a073434e86430cfe095461580a515ce038c23380351946323c6358cdb05da1d0a34ec3c3079a027432782550cb630aa17ac62d0c7e02b426683d70c761c6417a8acd0d3a02743d085070dba1d4a283c62d0392072c1e1863507760d8465085cf0a0e4b340be47a18c7618b437087538afa4b2238cc62d0c7e02b426683cd077609e40e481cd0442050c374843b0e321d4c1e8835d0cd2323c64985b319511d4e316863506ba173a38cc62d0c6a328446f85ce887709940568bdb045a073c0e681d1009a00d4108883925160ac43348ca1191e16b455042f5877618b43d882650c7e02b426683cd04f218ec1e481c9039a0c6417a89b9144e2b1c552812d18f2317438c87a105de2b0c63e8c63150a1d4a132c3c907860f341dd8a50806b18b431f80ad099a0f341dd827907920f0c65b8b99260212dc132803485eb0f241dd8319039e072425b843b1aa60bd45574a5184c609949804035839e07344dc8967006a29424c2c06701490f460e781c907a22612aacc4af096e3052aa3d5470899555e612851d18011a5634a804eaaab18b40e481cb0c6a05fc0be835f0b9d554e31d862d039207341eb83db028605141888578aaa3007c00e8c5caa9f19945da40e78c7e18d4073849caa9b19845ee554b879a0eec6a84387839e07241c34d8592c618d431f83dd077a127a657c1cf039a013a5d8c01300222f1a5d0c2e11ac128963378c3a92c702641288caf000d1b3631d81cb0c6a07346b0812105c214fa21cc963167a0f3431f86cd07ba18ec21c8bb1144a0e9c60d84b91a4d2cf65d08bad0836349a55cc00d00262e42512c63f07ba18ec21c8ba10d7a0e9c55c86bb1679258e31f862d099e0f7431d8439039e07246988bb51842106c1c3ca25070e) (q (ReplayFast.packedGroup 6 0x7240e5828f02fe239c01a828f19420f240e483cd039a0014374814305624b8a4adcbdf17f22f444ec8bea8dd3239c14783150c5a073c31f83cd077632b466d9541190a1ba45ce937117aa132c66c8c1104ee12c412d80dd12cd24f647380350cb6077c0ed83d5051e328418a81c9039a050c1588ce326e20bdc4798ccb0cbe33ca479c315190a1ba44c748e7851e22860e481cb0edb01d40bf469d839e07245588a37015e25da30ec0090fa90a3e1de828e887716b49b243ef927a2574044897e870f073c0e481cb070e0fbc21d8a7900fe27d221dc0af016628f2147c28f0d6a113c2d6862d0392072c31a83cd0776073401a843b0b9e2edc9b9806d00ce0c2c0a282770a961a743b68513114219b46b58ccd18522fe4366861d11091b3622785ad0d9922861e683bb04ee324c6048c81179a13ec44c88830d991db62d6876d192632946408bcd13b2228464d846708de2994644476d8cd219b46c746cda522113425483868d3b354c3368c8e88770a3c0e490ed04421ad45fd428f8392073414786cd02890a3e18a87190d3a33541ea8cdb006a32b422785ad039e072c31f843b0cb64dc40ef933118222f54479929111120a3c62f876d195e2e7400488e68edb19fc1e481cb078607341f5812103160b8a147c65b07aa073c3b68ce704660a3c4ac48f38cb60f54233847119ce1db633f86ab0eda027239ec6530d550a3e22785ad252222243eb821111021fac0e781c9039a304443d875b173a02cc50d80e3051e287238cc5c90b9a242234ec31508b22f5465685ad0392073466d846f2522221495381450a961a74366c315044215bc39e8cd88d3b0f7466f86cd186a145c27d46398c6a18fc22c83dd093e336c01a8bd5195a16b40e481cb02fa1a7419e87730e3218e458b8ce688b3019c0e781cb1ede258c052431591e6116411081c9039a0c540a18311144d0bd603682f4862b116415283c903920eec0e68315028924de4c88c8e91e711640e481cd028a15bc348482f839e072c4178a0712f201fc544478d857e23923bcc03501551dbe0e481cb00e605fa38cc3c307761de41b046a983960734296812082db121c0b64315828615bc18a46918cce19ac6c74579a6ca1f442d6884d27fa328222cc45907f615e422c8bcb17d118ae64486691a1915e631d862d03920734570445988b218ec31681c9039a050c0a2857906222f8222cc62b126e07240e68143028a2814172854b0ede256c22c8d150cbe341222cc62b054a24dc47981c9039a050c50281450a960b943b7895b0d222454a6889610a2e004c3c684fd057e225444f928710260abc19e8ca10e321164354471980e61c6432c81de92c30a9448a8c5518960ef461f89d900e630ca348c2e50392072c348495b854a07240e5886312b61a460be869102fd256e32b863f0c6a245403a83f929a2128a3b7c1cd039205142a5814305ca0a9450288f30c5624dc31d83c9039618d428985410f1a13f432b82bf113e204c157833d194205f448a86d103161dbc3aa870891e724dc479898c8c5724dc0e581cd0c560484479cd610a260afc3c6c1c9039a050c0a282e50a961e32315c62b187628149a3462b926e0a940e483c3039a18ac1628d35058e0f5c3748bf302860514500800f05ca152c5dc88f309fa227c40982af067a32845c985ad089e309400a936491e7073c0e581cd0216043449180dd26e23092315c9370c7618b40e781c9039618fc0e6862b1a6a050c0a282e50a960aac42692a909fa140428b85ad1a2205fc3de80e300ae01b45f98bb9184a0024479495582fa05fc19e92d08c5707240e681430c56051249bcd21140a2a8248ac0731211244631d86350a7e2632484c1c903960f0c1dd843b06c2237e03a817c8eeb11c43ba8d068f3b11bc9a247758c7210e2283c1c9039a258226bc6350c7e128c01a81cf08e211244448439046625643ad8ca6887330cc00787d4874f18d41e1879d006a32dc6478d491a9e355c5ef825b04661e2453f438d9a9e30fc9a28cfc870f073c0e48387071a0e9c0448943016e25521d3c1cf0392072c49b80b712690e360e481cb010602c404089dc870f074c040850683a7073c0e5895b011224ea04cc62d0392072c31a800507b6173c0bf4035879a0eec316863f09ae132451d827d006a0e34500863b03ea07c421f86cb0612074c51987750c9e10e434e87af0132339446f8387182e3084aac83a68eeb18fc1e686cb0c7610fc1ea88df1222242448a83870d6e308221cc03514020e3426b862d0c7e132451d83cd077609f40fa830903e2074c51980070c7618fc21f83cd077609f41e180050c9e031404c825519ca550446f8775070e10e46094a3b839e072403680d293931b5c06244d7871a0f0c1e683bb07ae272451984d706c2031412a88630e31135e650838d147615ac26b92c89477303c1eb838d139228cc1e183cd0876031412a80670b5a113c61c81cf03960294233844b11121f5c116862d039218fc108825701a21334aa192c90a962282519c6d90dae10ea502c1c9039a15dc0a244d78c5a18fc26b49c9806a0e3436d830903e6074469949c18392073450289c1135204cc4e44a05940a2c1c0978a32940b04c40968a3a871b0e3403692ff2a91216e66d8c3f058a353a2c0c62d0392072c31a85cf0a0b01b40bf438d806a18ec316863f0a0a) (ReplayFast.packedGroup 6 0x4dc460b41ab841600d4008805b08de180c0d581e3105e222410687d714c106ae237801100b6073c0e484a903560e9c06b85ad04ae4ae450541ab80b625740d58215139e20e460087d9171a10f450080231811180e4ae81c9039a084c4da8a1b0d3a20e20d5cb7d12ba073c0e481bf039a08bc11889cf1802180c03f892b03562522301c95d039206fc0e581cd13c2267c0d5c38b0c0606ac0a8891c905f073c0e5897d151601fc504420d839e07241068cb88d7704fc10580351212004402d869512ba007435d825704b60e1c254882f08de54f2417c20b006a18ec31f8c8f14022e9c6a28441084620ba230c95d003a016c21e425d839607344cd8081136904fe484801100b61a544ae825d08c20e24484889304ba0f6410583cd077609f4610866518521b6c09f807904160f0c1e68255183e08cc23b8a788d77016c008895d08c3007421e425d84ae224c484801100f2082c34a862d07860f341dd825d131e01d423086810f5e308412a8c1f046611dc54586bb1519263e02d895d003a28ec1c349858eda348212ec2571126242402d8389044218ec316863f099e2614131825d181207d417289cf1402221c2a58b56930b095c610825b193e07d41848d8f0cbe35da4bfc95d003a016c511489392121a540e781c900e232745ca801100b6257410a883912fe1f44449898f14022e8a4bfc05b00222a22484c695071225740e481cb130a28dc4bf8bc3150e2f740128aa500e232ac484843c954b2a1c550c06d2a912a264ae802508792a1e0e781c9172a2f7c53fc06d074e034c06885ad0952095c95d497f80ce25fa4c2c1cf0396004c4c28a51939e2f1a51bc95d003a017c34a81cf039628dc0558a3b845a22b251bc05f12ba0074492c7d1107208541318bee8ebb073c0e481cd016e02cc49246958712257431d81cf039a0cf465085ad089e237c37088c719d20b94503806700e61db44b38439146e1d745e189cf05a62ec45e38d5917e6152c28e935b119621c434a8b888ebb0e2419e8ca111be231c6748a0700ce01cc3b689670b5a113c21c8a37006a00443ae846f1416222444689cf05a6555c54c488da6b625723aec011067a237c46382bf19d21b84650844f12ba18ec0e781cb1aae305c00e89cf05a630fc6ac8d4f111a4d1428e935b01ca235c3ae86f4946f00d417286e1089e257431d83cd17b2304c67e89cf05a630dc6ac800f0a964d6c4658889173e1b345009384941711bc948443992ba32c45e88c0d196e11bc00e844b1112273c21c4a07867a2eca501c63f079a545a4c7c95d0046009464648df994218b40e481cb0c6a237c2e748e7867a05f21c4c38900e6239c00349758392072c0bf4909889e05fa3b3c1c903961c662d6817e8d3b04ac3e8469389524afa315c69325790e2634e863b0c6a18ac2a483c307920b8c4c7890907760d840e481cb02fa1c6417a806707122f1c5f98bd917fa25d45e843898ece0e22315c98f12120f0c1dd8361194207240e5817d0e320bd40338d61057e280c1c4801100122e7c500862a94072f0c5ec8bfd17a2282c1a082ad17122124500927510762f321b6c1cf03960db24c7c3c307760d8466a898f1942113c2d681cb039a1c6422c8cdb17aa0484008846f0a262a624c7ccd50d3a33bc1e1863b079218d41718549186a14744c7871908b2336c2378bd492eb0d0428e82c515d91a7634e89088ecf00440078c368d3b0f0c1dd83611942113c2d6895d0392072c0be871905ea019c01a8a0714660e2466a8cad19b63044237801d252e4a421c4c0351942113c2d6895d071232c465b8c0d08de007494c438992ba32842d683891a32355c616846f26b650321c4c1cf03960d041c48c13182e11bc5438a0312e90e261a0895d1942113c2d6862d037e18fc00e87d1257a20e442688ed1106084c10a932d14520ab43b3822f0462095c13183890d9a0e1c34e8d530ad6132a519c011001e08d461b4a0787860eec1b08ca1089e25745e18bd517b22ff45e8801d140e2e845d84a07868225743e88a06944f2cc49964a0b868225742278893001a281e41c884d27d608549968b311799281613e86cc93ef1ac434c497f92fe2f3a4fac67f07aa4bca4dcc65b03b624f401a47198392072c03a871902fd264603f89f68edb07240e5876c931f072c0e68aef1416041c4e5497f9b0a3dba4b3c1c90396259a4bcc5c9074d25de01a933092cf01b40be476d8b921db24b1c413034d251e36b87368067073c0e481cd128e00cc4924961881a23cc316863f12b613324aec22107920f0c1e683bb18e61974590495b86be173465048f3839e07244d088f3193e197464b493d84825462479c6630cd235da411c05d1045239e1ec83db2aa91ba65e380dd18011ad62338ce4862b288c0204221862a22ac1104507939e310a18ac31519c6197467545058a2e27ca1d3c1c903961412147c4cd070d0886473828f062a18ec0e781c9039618fc31a893d04421ad45008cdb2a822e7466a8bd502fe01b424f846f182203742208ce3084625e2110c93d11ce00d41478ca10c76073c0e481cb0c7e18d41e683bb039a1ba40a18caf028a49b447984370a96273c28382b10442077c98486550cb202ac4ad80ad04ee0d741e88387074e2ff42d98be292b725745e1895b0b0125760e781c9079a0eec4dc8c171802304c06d8c188dd3))) (q (ReplayFast.packedGroup 6 0x24540398947025600d413e927107ea076c0fa8ae6805f02640e781cd00fa00bc018800f17ce2e24071954c806300bc04c81a70a2633940e481cb039a00c40198bad17221aa44e78ba9173a197c5de812b023e245415f8954806702640e781cd01c600cc3548601188d00ce0e68099039e038c4ae82210c7618b42bd84390eb6088431681cd0132073c071863b0af628044ae83c90776273c18989c107fe2f82018c099039e07345e38b890d52038c082402f83920734019802f006226a2082c3bb07920f0c1e68afb12ba088431d862d0af62f742aa810482571b5c04c865b07aa18fc31a8b63018a128a03ec5db00fa0db2042c2c5134d01f604c895d0c76073c0e481cb0c7e003c004807d07d6021434a8603087e28043b986a9186a04ac618477392ba26343adcc3b0aaa310a301c099039e072c0e680e30c051a5611083c903960eec0e683131402180e0908b90810b152c04c895d039e07344e789691722141c0718555187501f60e781c90396021449a807d13c102160e781c9010a01ec4a445db8bb60db2300c6611875176e21c8009001e0264110863b0c5a18fc2ed857b087e1aa45008be91875176e04c81cf039a038c5298bac820b257411083c9039e07240e583bb039a27944a689ad005e04145c48a5114022f541898bcd05da28d221cc1cf0392072c4a6807b13c902661de8098821f053c4c087fd021d08364ae81cf0392008c00b80e713422e5a073c20d12b9026604c81cf039618fc31a849f01ce4cc2095c2ed13be01ec4a240e781ce00d204cc0991d2a04aa1c3c38d03560bd604082658112249a0d5c1cf039607341c6899b0106248a095c09902560e1c67e895d0392072c1e683bb176e22ac1ae806700da32c401a8ca117b2304c0d5935b11122812095c09908720e1c67e85db17b2099426b86011962017466a809912ba073c3018d11146612cc6848471071a2564096812b025e1d6c2bc8c1305ea3402301c38719aa026431d81cb0c6a07343728603023e30dc2a482c51365180e37283c907860afc17189110b96328419e8a1684cb0e1c3008cb101320f241e182331a12195425981df05c624441ed82648c031d0404c45db8132073c0e580ab08731a5401a4387870e004400684390bb62e245008baa8bb7073c0e580ab014a01a401a44399d2a02621c3c0991d2a0e1a1c4c02526c90e1e04c869507120e1c04c863b0c5a0f240e781c903960f0c31f8635079a0eec01a843901562f245ef8bc70bb62bec2a08bbb0c022fac30187d5113e21c497884ff09fa0f9c5ee85ad0a96104c0bf86398f76102a301c1cf039602ac4ae801d1786259c1d38773140518064ae81c9039a11b442789cb025628fa2edc95d039e072c05580990c76072431a8415167601b42898549178612cc00e85da87130e1c04c895d039e072c0e68695006a10e40558bc917be0e24036811f02422f0c15f8513003a18043d085cb17aa328419e8d8a8c03073c0e580ab0132244425985db98ce2faa1c4c1cb0132072420a823512210e1e04c81c9039618e41c3895d006a135c1c4838d0256180c0e581cd0bb627ca1c4c035070e180c04c81cb039a11bc23b83891a9212cc48887a10b96336c650811f067a0afc6c543878c0602643ac895d0c7606fc31a838708de11dc2398475170230fc6a48695006a0e2426b84b30faa15246a7889f167614746a084fd188218042a685b68d2b07240e5863980e61054aaa460380f2113c3b78bc4870f02644ae838711e600d41c684d7025604bc09687d5111223cc0e481cb00da10545db86030af218e40bf460397ea12a465d81e31a81135e34a87d8871b072c0e68779133d0e1e04c8603071a224c61f895d003a00d4619888d11120e1a1c6c95d0132180c00e93450faa2224484803509ae12cc66483870719135e01a895d003a4af493a80030fd6135c65b8d490466084453d80af0fb1135e01a895d003a1f5444484d719860e1e0f19291095216b41c38ca104ae0cf421e44d792ba00743ea887100f2298c42784d7130e144c25484b108262cec2068d2092130264449c1c90396224a301c1c903963004301889380e6309a301cc1712ba00d460686030046005c6048a0117191de60e781cd136a01fc49546038faa4d144448c25252212cc2d68c1f194208cc19e86028d2b073c0e481cb0d2a278403f89488d2b073c0e481cb0112020c49a44b38ca24c621c4c95d002e008c5d38a01191d0db65f3865d17dd083600b801d1719026604c8695071207240e5820d06da02641c488ab0873073c0e5877917a10db61b6807901320e24316863f079a0eec455803508721ebc2598c0d04fa0a3a259c8ab198a18b40e781c90c7e0f341dd806d17ea132406882790cca2aea21cc8ab196e2f146688581197616cc21c436d81321a541c481c903960836455876d00ea05fc2d68cd119762574110862d07920f0c1e683bb0f5e33142598ccd28ee0c248679271172a04fe5a181f48133073c0e5820b013204fc5ec80ab06da00d209fc0990d2a073c0e4813f19fa083453f8c12841b0e2404c81ab0d2a08323ecc1cf0392072c50d89dd0102250a106c20d08c11aee4ae801d00b61a7605b843c827f257404c83890d2a04fc609801d0356016c21e820d84c634320d5c00f139e30da09fcb9517c9026634a8389121204fc04c86bb0356) (q (ReplayFast.packedGroup 6 0x38c10680e717322e5403680d301a22e9c254825725760cf44b3410992ba007404c83d526e23052072ca23007901f603e807509f501f604c895d039e073407288f300fa041e00e80e701c6305203ec0e500e601ec45581c900fa072c20a835f1942113c083895d0d0e00bc04c83c9039e0f0c0e687c904ee1f9c071896102f6062c20982e3155607dc5ad40e580fa00bc0e781c903960394300806d178a105408487d51112034c2549365089a350213bc02f26ca3482084c06d013225740e781c9039a005c06984a90212038caa4410997522a7c5d34107813225740e781cd18760f4407180171721039603e895d039607345ed80e5020e09dc60a8c3b1a4200740908513021109de5ed802f0132073c0e680e301ce09dc0738bdb039607340908513021230645d48d41005e315c6b143d1805e09de9b28c42820f00bc04c895d0d522c4c2e587a1187630042b58ca1186a007462a833d149d03964ae8bdb00fa00bc07282771a3e305465a801d133a041a13bc10317b600bc04c895d0442073c0e680e301ce09dc4438c1126ca0bc460c8c2905ef15ac5894277839a02640e780e3005e09dc65b8b9918ae331213bc1cd0132073c07180e717b600d417b833d0a0609da17bc02f0faa222408181cf0392137c2e583d105ee113421e80b3129d0f464ae8a8507a1137e017895d0f92202c0bd814f026e0bdc9b28d4085ef1f54444869d089909de0178bdb12ba073404c81cf01c6039c3e487e70faa222401a83cd077632842e5817b029e232c17282b11a822f8c36680dd04ee23d401e42b1805e4d920bdc02f26ca2ea2072c95d17b601f40178099039e07240e581cd176e0d743d0937300ce328417288cb01ca038c5d480e726c9039601a802f12ba347c60a8cb517ba2e8c00e899d180e222417b86cc80fb00bc4ae807d01ca347c60a801d00c21f54083c8890ea61132072c95d013200cc35480e50ede113c0398bb3067a22ac0e681cf01c6039c01787d1109a041c66d8a29055a354c42d856b29cd041e04c876f089e07340e780e3020e220c22782b081cb073404c81cf01c6039c01986a912ba18ec31681c9078618fc1dd803517b6039461f8b9102f632843de833d06c22f1c3748775129e24cc625812d0ca62d4c4b8417b813200cc35480e5187e316460081cd039e038c6198bdb006a039c1e683bb0a062f1c27d817b0a0e095c26f82770b0230d226fc02f09bd160604c86a919d20c249a34507805e2574366935b111113ee974809881cb2f6c01a81cd0132073c07180e700661aa44ae80e5182e2a141e884fb17be140e0338f6e89f7073404c81cf01c62e9c4ae86a9150a00bc11080dd12621f242b585030fce258c01f43d18c7618b40e781c9039618fc0e687bd134624cc4db807f17bd03964ae8bdb006a073404c81cf01c6039c019802f0c7618b40e481cb078618fc1dd87d511120f4465087bd06c2300ca81856b0a261eb44de8b9917124a4447d80e487a300bc0e68099039e038c0738bdb0faa222401982b1889a112c23384a90132088461e92c90a062142083c02f041a4af203ecb030067160401981cd0132073c110862d0c760ac42bd80e30c6a173c0e481cb01ce01f408380b180ae05fa03ec1cf039a24cc0e489af0c5a18fc05884cd13a100ce0e68099039e0884316863b056215ec07186350b9e072431f803311560e9c3de8bc501ce01f4081898d0a26141c084c02f113613ea083c02f26ca306203ec62d0c6a173c31981cd0132073c110863b056215ec07180330c7e07243de88ab178a01f41d380e7005e257454287d5113e041c08483d118322e946004109915650c2083c1cd0132073c110862d0c7615ec07186350b9e0e9c073863f03921ef44558bc5005e1a4a03ec1c903960e9c4558ca112ba08840e783cd13ce24fc09689ff06124e1403e89f9015e221a019c1cd0132073c110862d0c760ac42bd80e30c6a173c650833d12ba07240e583c307760d84039807b041a2a14083814f00662ea45ce89e7025a4a82083c02f12ba073c0e48c43186a18f49b282ed00c230c44d08c00806725740a78107021200ca158c62d0c6a173c65083c307760ac41b080732aa918f662192a118690ac60e689d512ba0724524812d1622072c50981cf1316328431d862d0c7e0ac2319cca112ba088431d862d0792073c0e481cb0c7e0eec0e6857d131627545248a13025a2c4418b82b1856222ac3de8d6115e600d40838a9500fe2f1a301c4b126d9180603288f3006a3dba2edc2bf119910e60178b5d12b90ffe24386810d4504ae2d9844a820b32d49488d1e80fb08841e483bb06260ac46b0407b81321aa4aaa4031987e12dc627402f8132072c0e7802f07524b4c4bb402f805e0db4018800f00122e445008c31039a02640e780e3144900c604c895d044218ec31683c9039e07240e583bb039a1aa44e78031062e15f403d4031801204ac018407b80fa0414097863300f624a2095c1cd03960484289811f057e273c04c86a912ba088431683c90c7e0eec172831314022ea45ce82ab109a4aa45af84fd09fe2e8c2a585ad25920e9c1de84cc806307340e5811f02421c0c0184105839e072c4fe807b12dd01f64ae81cf0392072c0e681330c7a01ec5c5403397524ab45ce4031939e0264354865b07aa08841e483c3079a0eec1de9371000e) (ReplayFast.packedGroup 6 0x72c01980d18e3201f2019c0730392072c38c83fb0c5a18fc01984cf094900ce4ae8d410aaa00ca041c8ab00e60214017809912ba07240e5876d0d521dbc0be85ad067a01f401287d10faa034442688890106039c08382ad1362216a083c95d0ede16b403e8025010a00bc3ea88892681039e03e80852682336a068c76f0b5a01f4039876d0219020e4ae876f0b5a01f401281c9039601cc0be833d082a1db4042802f182e30b46ca87d511da1d94444878708962c742388c1e810303440838bd3020e03440828085005e2574110863b0c5a073c0e5863f01022f745bd812d0346039c5f1857b0aaa020c3ea803509962f7c439897309622a4c2038a8f141e260c2708593042d039e5ee8bd116f60414042802f0132257431681cf0392072c31f81cd0eda1aa42658bdf178e12c408487d10faa16b441c88890302078c19e843d042602bc496893b01ce054c1b484d90bf504b6083808117ba2f445bd80d1020a0214017809912ba18b40e781c9037e072c31f81cd025a1db4354803509962f7c5e384b1147a2874084894b13c64af414483690ba61fd414680bd1356069412f8151076504b6083808117ba03444ae82210c7618b40e4863f17c615ec2aa808309962f7c2588a408107041c5ee895d0aaa03440828085005e10ec4504081820e034404c82210c7618b41e1863f079a020403a876d114215ec2d6808304aa133c41e40e7810a00bc4ae812f0faa21cc203408380fa0214017895d09ae04b4041812f01cd0206316863f006a132c3a98080825b257426b81ab025e073c0e583ee820f03440828085013200bc0e781c9039607341fd80e300fa16b40c0833d020e04c409a8133087a16b4450803509ae07240e58181010a00bc4ae8cb7173216cc06e8cd103560d74097812d0af232b2099c3fb00fa16b445080350c5a18fc0994135810a00bc0e481cb07f601f42d68181067a24945e84131820e0fec03e85ad0392072c0c0833d039a02640e780e301a20414042802f12ba04c45f18bd117121aa45e3814f13021f2421e880d0fce095c12d8bcd03ea07c417281f7156604d2098c10707f601f42d688a1006a07240e58181067a073404c81cf01c60344017862d0c7e135c098817b17321aec266808082f7026435483fb00fa16b44508035020e07240e58181067a03440828085005e257406e81ab029e30cc0bd843c8357073c0e6838d04ca06aa0bdc62d0c7e0fec03e85ad1142034408380350267095c147413187f601f42d681c90396060419e81cd0132073c0718105005e32ec5d480dd12fe118412b825b192607c40fb804108263392083c3fb00fa16b445081cd0132073c07180d117862e340988107183104c60828085005e1f44426883916fa30340e481cb0b5a060419e81bf182e00d42d985af09ae30b421e821306ba0a0c1c592d90462304428f874b055a0c6c1574107813225740e781cd0eda1aa401a8c01029e0e1a082c09912ba073c0e68025020d03460e481cb00da03440bf4083871a020c12e4081839620bc0e98083010227c2068c0d10b5a041403e410d87f65522082c3fb1541034603681c9039605f40368e9512ea16b41dd862d0f5e0f0c1b0895d00fa01b4110862d12f218ec0e781c917fe15ec042802f079a0eec0688279219e2abc073c389177d02c632d809880fb01f4042c44f0392072c058407d80fa039c0bd802f0132073c0e481cb0faa4af444f9275021a021466c88ab196a04141d4807517ba05f419e84ff0426144c1198d2d024f121c428408581ce00bc3ea8084820b01f4073817b1a3e257408685510a9a00bc3ea8889024e2dfc0e781cb039a041401a844d08ce02ac2688bdd0356085c0408926821b039c017807d02f61b0c3fe87d51112049c2a58099039e072c0e68d21130a1aa468f8c3b0896119c0428cd9115625a401a85130156044417a8bdc810b01f40bd889f026230ec0868d1f1112152c099820d010a348428c83d0810b30ec152809912ba08841e481c907860eec0e6850d29ce1b6469a82e3062e0212106c07d01ce05ec0988c3b005e1b0c3fe81270a96026495884ff1a6a539c690413380fa039c0bd8131187600bc36187fd024e026428992b109fe34d42958d20826302640e581cd0d5234844a98120821b01f40bd81cb039a261427f85130242144c03e80e702f625744c285571a72049c017809907aa07240e68c3b0a3234d432b810d11ca04cc4d7818f08a62142086c07d02f625744c285571a72146469a86cf0132195c28981270396073415f810d0e1e268c2e681df106a2142093c07d01ce05ec017895d03960734098820d1156336413b89850faa239444f82bf09fe144c0858127187509de03e80e702f6257413b820d11563364098802f1a3e01ec3ea87d11876227c444884d11a20f4669a92d70132195c1fc89b10a2613fc690420d8132073c0e5820d075225da106c07d01ce05ec65a895d025e00bc04c83c3079a2f7410689850faa4af444f927507a20954243895310a10f463b6807d02f602640e484d7090e34b41198213143e0cf42e688de841b257403e812f01ce05ec017820c84ef257403e812f01ce05ec017806700e601d45ee820d806a347c26b87d508ce341a084c02f252e04220bdc54b09f618b431f806d00ea299a084c44d17bd039e04c895d039e07240e680170212)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe540c145938a262cea2c1c5ad153116062d68a6a84d301cc114822706aa0d2c13445798cba199c8f8456f8aee0c440a3833b0e6d106620c84231c8915a607980a484d309a404244d78a5a2cea26ac2bb147200da12fc6df00e64dcc12f854689a70a8c1958084897b134c26b422389aa1adc11188910979154e1a98785073a0af22a6c3b5078209f2298d35305260ed413e451f8c0e1332283c5270a0e0fe2177c2ef11c9141e29386450a1d140e1ba8084831b0f6c1ec86090b9d03ae2c1818d01d500be0178a7c89f7004499044e385462b7226fc17d030201d42e74395872a06f226cc4ed013101ee278807a89af17f4a8d40eb89c603aa070c4ed10361d5436780e10e1d132e36c85690a2113260fa839f173607cc0a1814b0b3a0b440ff816a894b0dbc1c980848947077c0ee82b515d204ba249d29b254e19c415684ff0dda1d92230c1f103e62d6ca8a828d87320a3222cc3c1076a09fc11244538b660d0458a84ff113249d4474945f0429113e2738098887715c49644439835e050a20ad05f20ce154c830441193a643421f7c56701310f4e334916e87a33fec88d85191fe90f36800912287934074827903e87870a7c36543bba86e3b2a1d9c5ad030503ae14880ea87530f041e382e2874f0ccc0b2438d8a5a0a3a1c5c399006d0e261ed86d9062215bc0a58b090a210e1e30392c886e34b24637860701310246048804c86db018c02d8ec286d3185c1d186870f5d0d6e1ac82bc8637056c0a242f58c1a0fd42728282859f1b4c295828f851e1432158c2bd057235e41b7808481031914360856d010100be01794f0851f00bca6d428d805e5062144c02f25190a0e0178ad884f300bca9d4277805e2aa2137c02f2a41099601788b284c300bc47e425f805e0d6a12ec02f29c9092e0178d7c846300bc2f6422f805e0b3a110c02f1921085e0178cc6841b00bca5841e3805e52220e9c02f0925073e01787be839b00bc59a41cb805e33d20e4c02f0f8d06fe017824a835700bc29841a5805e09ba0d1c02f16d1063e0178a5a82f700bc5b74159805e2dc20a9c02f14dd05460178260826b00bc48b4133805e0562098c02f0ded04be0178370825b00bc57c410d805e2c02083c02f165104160178a80806f00bc01b40d1805e1eca05bc02f26c102c60178716813f00bc3204099805e1042042c02f07a5000600085151531020e000851525cd020601792c90c0e31bc2868d711a2501fe2d98a9c80fb0c2ca7b407b813e31da01ac06d036e2cda019c145065a05aa018c42f1fa900be22c8085005e25740e581cd00f601b408280310242144c3ea889f00fa2d7c03e8035005e01ec0368105010a026401886a90faa2224039803308ce306465d84b103c501f6040807f006a01ec0368105010a00bc04c80310d521f4442681cd0396047c15f81c900fa16b40c0833d1a4216cc69e82ad06ba3362040c035005e01ec0368105010a026401886a90faa222444f8033039a072c09083eb0a2601cc233862d0c7e12a43dd81e30a9613f465d407f813200cc0e681cb006202040904035805e01ec0368105010a01d404c80310d521f5444f81cd0396048401983eb0a262574316863f1a822d7c27e8d1f0a9618e2018c07b00da041403a8635006618fc251836d010a00bc04c895d039e07340188035182e01fc68f80e3174e2a1406e87c90fce00f40fb89b880ff01ec03a806d006200d460b8073196e18fc082836d010a00bc4ae862d03960f341dd83fb257a132c3fa827d1a961d4c13193a31322178201ac03500f601cc0368c0d005e041404287d5111200cc2338449096e331201ac02f00f601b408280850faa22243e88839013218d4019863f00ea128c3298073006a0db423381cf0392072c0e6929103c616b40c0833d04260854118822f0106077c4dc82bf03ee01fc5c680e314023054337893680ff01ec0368105010a00bc3e487e70d861ff41b6895d029e10e403f803c810717e404c895d039e07240df81cb039a12ac258825f016e02cc3ae893502a2053c0a985d70ec22dfc0718b78806300cc03d807500da04140398467005e30cc61f8c01133a222401881e280f7281c019846701a2020c31a863f094601ec0198083005e25740688025010a1f54444846712ea16b4225895d004a021401783fb196e10f465b862d0c7e13245fa8d4b04c6305a03dc099005e257401280850faa22243e8884d115601ec3418bb3067a02c466d8a29055a354c086885a81631dbc2d680850895020e0e481cb11ce0264019848701a2119c083868901060434348408392b622ac3b6802f12ba009404287d1117a21340e481cb01621c6404140b199be357c6b78d670f120ab434d82bf045a02c40ef410d87aa042632b818e820f026401984870eda00bc4ae80d1004a02143ea889f0fa220e41b681c9039605fc2d68c99010a357c98d8cba81a307240e580d081cf19fc987408187d61032019c95d0066039c03e8025021202040418bec81030204455803317aa01cc042802f12ba073c0e481cb17be05f4083833d178626849f58bcc82131dbc04040e7810201cc3b34033810200cc073807d0b5a0e9a073c1cf039200cc4d08be8810725742aa8085056100ce041803300e6020c221955480670414042802f12ba00cc1af8e95194235042d693650aaa01f2019c0730392) (ReplayFast.packedGroup 6 0x1c140d2486180c64ce23d7c65b02360e9c16b92ed267916e62dc80988e1311dc97a45a18e121c3c2d08b4c8ebf224c15e43b1a9da052a1d6c7af0dae1ec21a1c75f06861e3a0e1c1c307620eb455e438f8622052a0e0c1c1071e21822e1c3410f12170a4a9c2bb025e54e2143c2870f011db602e846f27c9114e1dc876c863b018c2294157863a055a417c05f27451f2e00b882e8e5700443e5455b8dca156a393c7270e55179e19585e68fb300346c4469d8dc21a7201ac629006909de32d82768f8f19fc3ec41d583aa233231cc42f0f8d0e161db8384800b001431c45538dbe154a4a7c013254908c632d82308933196c24c46e980261ba231dc6550c75247e02f891e826b0b8409a43ff8ca60ffa4a6c6831695252e273926c868b0d14a7d46b78bca1ada3edc617291d1f66368941683c733c40f144998fb6126412888551706138c98981d4809313d4024949a85330a640f841d5aa2a299467281d509c60a2a3bac7d90c8a1dd2417c013029e20ba3e5c05b1fbd166e39d873524f62444308859b013109fe238805d0b664a6213dc27b052e1f2c13f4949873e0e640a149458cde19b489a494388ee207249fc66f205d127e176849e9277197c6e849378ac2026248bc61129fa28b439a455b922a146428e91688aab198492a4155864e055220ac4150ab6437c2aa90ee8ab7155c2ad90d691fb096c13190f48f8b018c109449f80be53521d1d2cb0f890cd63079414837f06fc498429f8c5e18dc24f41bf91fa245c0e886d10ca21e4c38388fd066a245c1bb867f053e1a8c49b81bf000a28340ac885515ee0e5c1d1817c837f0f541ec867f0f261b443be88f506ae17940df849e926f1e4c33f86510da21c1c47e8335122e24dc3be835702b124de31b833502b20cd43aac7a70ea90a7e33f87930da20a7c06880850efa1e9c36586370ea924d62e280989267001406c80d3052e129248bc9170ca2076a48bc4b30cfe19443c986a509de245a498c67f26a922d6a4b86ca82ab32f42ca8a4d02a921ce119887a8b8722d415644d5915610d62e18098809f10d40d385a3009d08a603983590bba135411444dd87ae0c2c36d807d09ba193a203c7d510e622242038d2a8e0b0c3c17f808482f3172c59d883f06ba4dcc382877f073a05e4a95492d8d0a171c22e46c787f20fd42738278825b1954363812d01bd24ae236808292535014831492788de0002492c3590569248e30d81de821f002c08744c9860e54b426480848bdf064499844c38b9201d423d845f0c92130c25f850f0a220e542cb85ef013104ce26184bf04f204cc08283f88d6b104c35a416f8f2605ba167c657059d24761ed93788ed71fac943808f07d2061c628472b8e561dac15e491785461b2a1e8d253208a146491b43cd87a20f348a44915a012404428a9004922318a431b857a9213003c6d0447f88fe026247ec6d10ca2522a462cb4705a204bc46248fb803e36f247ac6d10cfe533a110c4c3097e0882479c2e1046a2834a9b870c91cf29f45a6820491270dbc6bc952d1125237e0c8811e916701c40e448ab8a22143c2b385270131228632d82d1025e0ae2449cb9b010922461849372911b04540c38c1d0305221e27384f501a51c0632287370e020ae242dc40f2a5e1032067c615019e35a241ec6dd071920be511803e8a1b191428647d9a5fa0c1c16884a28f8f2844343840c8f7f1f54a3347bd8bde14fa3ddc2d5175d1ece1ec83d71c851eb616893328ecf0034008876713de36b23b3c0670ecd1eae2d994d886e71de41b947a18c8a1e7e0f981dd03e20a340ed46798cbe39fa1b9ca6d05a21dd415d82b919f60e4409783730cf219542f38cf103ae07c412393528ef30b44a92477784ea2d823bac2d11a6d1bee94886fb1b251dce32f8e4e8edf0e441cd817c8edb12941cf817c8ecf4bfc006875da5824aba3adc65f1bc11d4e034861b25051d2e006801327cd1c6603289988e2f0f6429046f788da16cc04146ed8dda004c008800d1b351bb63748ddb00123a7a374c00f001636922f3c31903f602121c2c3b9060208220f6c1ed074253d453683850f5e513c3d58627250a1d5c32c82d303bd0e161ae8384889b3e7432e8f9a870b0e8453694f503da0aec16682d3010a0a5415e83090f5611340ed42b7a242197488e41ed874229b4149808506fe05640bd8189006e53d415b830903da0e143d58ad70c861e0a27cc2c9006d113632186550bcd0b2e17d82cb0569101e20384f908991b362b586bb8a22169e28692c918de181c2f18b770131137632492c90e76184c1cb8776808f169c2d186370c5e011c24f424b86de092a191c4dd06451ade30384e5013104be1c881df03ba0cac09746a98cb650ba0c5c68503151a763cf85a31ada54a234acec70cbe3b3a349c47704661a6a348c01314b11a2632d81df03b60afc0fb94ef1556144c4b146878c1a04ca320c477156918fe25b846f26d918f617f830f02f518e632586470c7118ee0398683048224f431cc229044e077c5728295094918d619b82088c670374238881c83774bf410b82dd0326047a099c3f5267a139413c40fd881a103c272813281eb0fac0ad80e300aa13c404980fd04f215cc0ad831b009e06ec07a82788c5b103c18d814502be1102300c82d16ad17ee5b0830d073e050a2f6c053009a13d421b439582fe)) (q (ReplayFast.packedGroup 6 0x3b82307c6691db909ee30789e881ef45747a080f724c1089e13d8226949f006400f8dc0949b198c4ac4a498cd219b48ee4a418cda496247dc01911f528fe00c8dc2947b198c8d3456b8a7a06fa21bc437015502de284899b0ad630f4637832f16e602da51dc0171149169e36e85a6946f16cc95f4a359112538a519c51719c1155e00b8556945308b43a34a27890a2b22512c34100c6295c598843c9447144c4ad476985e2007447242f385e6364a1e2c3c50de91c1e1ea86cf0cae193c99787a50ed206ac38346098c120cba508c7d31555226e28b89928e03018c44d936a8a57015c4ed44dd8aee0c2c38084dc8803145420042f5942210bc17a840c8a1314ac28445f98d32088e2fc8222943f11bc55f49a180c626e2496c65b02b2255c46641ed83ea1b6c0f68b7481fb03f4672492185c233b4976935681d30b8411a853d01d1243600a942c901f29b40ac94fe845f0f5c11789a1259d1c2638280851b0207d22b1c6db06121d7a275c33d00f9102e1708ced00964d5a14bc65b0d9e14f447942738db622843d640f5885e103c14385710505032e2bb829709b9015632d821d12420f5407a8006809f196c2178921043a09cc2b1804f0b46102c0498055028a032c27546cd877e33ea360c90d19c117c616883848a1314244d8899b0d6e4b22295c56b0ace157c32b852b0be224b404c467b8dc2169e2b685a70d8116862b586ba870b53e409788c686eb0b4c32c86d514fa16841c283070bce0dd415d45fd8db21b32100c0110e1103de12d81ac809b03dc100804c883b10742118ef68abb203c2ae9221096247fa2aec4b9096e479a25ec3411b150ff62c385fd07fa12f433d855c943b183404c4a1b8c261332509cc4d0d85283e71d865d1c6d1f1e47a86130f8d1cce972936a865f1ccc197873a941315b4019497585c60de405547f18ca64c4c0ea473d8d021cf205dc7f1017511ee622847a8bd30dd466b450d89e605b2204c6530d0253aa1f9cce510a21aa42cf843e87e314b428683f3085e0fc429685670ada0fcc1fc842b0812191445580990bd225d2286c52d0a1a0fe2364c16d0d91130e03a85c908f6117c93984c28d771b8435d4a078c4a189c2a145b9858a170a288c5c32421117629385b90132117428843f18a4a10b46b883f0806700cc0a544558cb6115221ac40f07d7281427683eb085a10d42854a058bca17ac28546d389e235721bbc3a906ee0952284c52b0da61422501c5110a161b4c5184a01919a2b949f8443789da10da4ffd211240e1e249064859853621624fecfc301ba3982261c4c5098517c632b86d3281e17c44d849f9a44e487c3c492229307026421f898293e3124467249838a4e260a4f7c6310c6e150c4964937945a1dfa496c42b07e213943c044858ae224da0a8c3f902a24cf2227c47f0a4e24b422783f488ff121423f445d8c0a183422e48e39112238a44ec519058a22722cdca2d0b35279e36c838c93cb016476d49e3803a005c6de4975824a25d409049e1802200346cc49df8cb250ba2acc0110466156208cc01108ee04622acc4770ab1170602f86c48ab315641f245b98b8216e224fc341093d277632f8ea693ab197c71f43c9879227548e0851923ad275628b9240823304640d649cd802200543844975866633fa3f2c0150fc9136620692c90ae61362075c83910621fbc45c808d01d61a62390c1fb03fa021238fc1fb03fa196410682df0109153e2d983410e3e0d042d989cd0e42153a16ac2d52a0d100620087d51a55129631b862912e909ce99e953307e909ae1358273006e1294a5e49d38d2a274633686691e8127063368f2a92bf199478043af8a2a0ebc42b474985620be44e086450c364dbc0ff874912be0b44166828924f9257e475818905751fde32f87f6852f0c2c14b45578a2a155c4af47f78cba3d023f1c11d15e91ef632e8f008f73191c3228643013a4f023c7c15b0e934dbc0ff81f88ddf048c08f8b770f790a5e56a833b280507e6029804d01820a5c0fc45bb8dbe0af45b5877e869316ec1bd8348839301d40e446218c8e4dc21d5c0750b9a06121b3cf350cca3cc2190c7b708d21fdc3f193290c420d9c3a483ab06421e3c37a43678de61bbc1b3878e8f6f1edc3dc86ee939f101c1ef8d2a9397191c93b49c1860e0ac2115c6450c8601cc1158228937b191c322864324bd26e695e87d51106238e43888e28ebf1d7c15c45038726140a022c337008a4baa4dbc331094926d6121806908b126ce2cc857a935f19141968333057126b632c93749357019c74149a988462b7a4d3c65523f9268e11993e293430c24158d52d0c8a334c1584687881a1a1c207448b8f2e1a92231cc6d08c6122c04c499f88e208cc3a3499b885a157c2074999931a05924c5c5b3041e20e44268a2710c126164c580231309262e4c58f5b003236e24c5c01f003a262a4c8c42d1ae9263e9c48f66931b0cdc5ac498b802a37aa4c2c01d002e36ea4c1c49707e525fe33492528f231914321879109fd12262448e9492fb197c8d749798cbe47724bbc65d0caa47524bac1d3051525ce32c865523ad25c633491c292df19a483e49698cba46da4b3c0190fa918f631e81f2914f229c99649638cd2407a4b0c6692241257600e805f133a1b0c472889f0ffa4dea4adc9810ffa53ba4acc6692399255633291d0834b) (q (ReplayFast.packedGroup 6 0xc0417c8b4d014e245c16988e7039e231c52a83750ee2203c2f440a7814e0f5c17b8030814f029c04f80310dc21d7c17286bb0a9619ec2fe83d70a5e195458585f1285e0fbc45593f907de197c32e8e7b11964152053c4430062027c35d86e10ebe0504172854b0cf617f4585818f0d160fbc06a874906e622ac9fc809f006219ec35d854b0dc21d7c1728b0b0282063c221868b01aa196c3a483730bfa0fbc455865f07e2029c5018fdb1eb20c249a443f1803a0fc421a865d23ba4d2482a44358cba49921f8d1d913f61ee20c7c35900e6063c3738345171d0fbe02e806100c63a1a184c01d002e24ea17bc6e116260314184409f8b76168401840418cb6266c17a868707e210ac28383ef086900c602082f7006201046b285a709aa027c32d846101fa1aa441e81f708264fe4030801d00061f4c32e865f27fe2aac73d409f89aa0f5c36e80c5013d02ce4118471035a02cc53d44d58dba14244cd80fd08561352284c3d70dba0314284451b803a21d2284c5a728fa4fec03086dd003a14244dc89548a13018436e801d1372474428d891d2239029e32f8fd2813f169c36e809f003a4fe204fc0610cba197c8ee89b924c101062fe8d650082005400e80310886029c04f8509010250bc53789d48a13007432f90810d5225aa04fc4430a1202047ea87cd285e027c71b4509a0f61aa46fb40a7808200c40538015003a197c5578081285e0d2632e8e7a814f00749fd83dd0a3d0106030803100061f4c1a480a7280e45ac32d846105ea03f40fb8e290826010406e8b0b1dd9029e1a48031014e018400187d307ae197432f91dd0cb6118417a80fd03ee39ec209804101ba4d447a042f18cba25e2053c34900c21f544448031014e142448b91d3144a447434191cb13524732053c0a700c2000c3e987d511120bc44d4c4b71046199479a886323a10bc61eb91cd0cb6118417a80fd03ee39ac209804101ba228a053c06100061f4c3ea8889260a50bc05389a905e239c48e9846101fa07dc20980411616037479b42f180c2000c3e98a2505e126a667882410d0626a455b8aa90d4d0bc688e82f11c2e118407e80dd03ee29924d4ccf104821a0c55b8957119a4732053d305285e018400187d30faa22249288e692396289423080fd229a07dc20980490082492c06e94111e5e119c11f80a686930d24018463f8c7e453a1a4c349280e4f2c1a4c06106923e4c32e89a913b611bc32f89b116163d224d8ca25136204b47a049b196163b824d4c65d0cbe49821a4c06106923e4ca3e434993b6119c237834916163cda1a4ca2505e233c455b894c85e32c2c76d40318bfa23c42fe9105006242fc87c82f1003a0d22178c6dd00c2524c3ea884d111226a4865865b0b4e0e348318fed05e2234487b8ab1136126a603086dd07ae26e406290f2806343144d4801d002a44140184a9b8cb60bd2018d0631c0e00c48658fd50f9a104c2548a9b08de0b1c7634a9b95360f924d4d10513512aa623394109403213441c834104260ab42edc22d0bb526a650090f921962aa44d44ab188ce504487a4aa98cb643ec22182f5155229bc8314aa98cb6524c426806105e21da452b88d1057e42c47f681df03ba14b411c863502452806882806113b611bc5858ec69353142487b45bba20a53221a4c5a720c50c2642985cb06ba0d242dd41ed861207b2316c65b1401113e292844e88bb149422e45df802226a21a1c5d50685071e2ef81c68b2331bc31642b194da0ac2213c591084d1e7602e879c8a0f18bc28349b7802e2aa248ac3dd12291026243840892a71b6c4a94453876e114a4d6c011275d0a5e20582968e9319543a446c995ba1b22231c68108c50e1e30283868817102c506447b8b9211ea39ec4870e7914861eb8520922f0f6c4d6416f8cfe05ba3f1c3790fc51dae14a89b6894700443b543238282245a070c33901c1071e0e3832285630ac425148f38cb223ca27dc46f09f529be2b692c9013e103a504d1d10cca4732114c35b04520e642ee4a039ebe3d3c4658dc0915716f4332909f2092232c73745bda13a2ac473544d589aa16f445548a784ae4a6c45343eb888615b420792c90a3e027e2b6803113360fac1f88a090c2a027a28fc56d2592110c2b68c6f0a3e133431381b3140629bc5ab4ab58cca25ae6fd80151ed514a64b58dee8a0f0654294409f813e16f42834ab3956636fc00e8dec9567005400b8f5c8f0318a46c144c189821e02558c8cb20892abe32e90a49553053c01e4aa587b624c2550c06300ba3b6a26ec5130a3206fc8dc40cb89ba032a54fc66f27392a7633793ec922b24542ad851723152a365469188952700645494a958cde4f5a549c05d28d91dee2f58540866b1dec19a878293f71f54444846f13f6538a547c0191c392a3628b900e951719bc9db4a898cde3a82543c06100b23be2542c663270529fe78082c723550d7e5428f22864b0d7c53f8324950b0b1c8f84a818cc60b1c33791e694ff20944d585c51ad11e46334866f235511ae28a8790864311ac1904a7d98ca0cd447a4a79a03640a417a8de094a319a4528497d92fa469a537c56d063529ae331866d2325299ea608e589483198c52046398dae27d207ac63901e92996209804094c3198c8da4a5b8a2e145481c4a358faa28d252cc1e1274d294ea2b906e94a3198c73549e98cda) (ReplayFast.packedGroup 6 0x11461eb89c88863145ca324411a90e4fd21f1c01114690cee4bc807e82eb02d403f83d701224d44003805700da01cc7bf8edb003e00443ea88890c7d02d603f89590123198c03fc3d701220cec1f1841100c64d442dd8175016a11441eb935102ea02d4031843100fe441a218c3d726a2236205ac3d70dae193c33f875f016a3b1c1eb90f521e608cc9b88430816b018c1eb88d9002227ac4ed865d21fa4dc40d68d1b016a00742c48d0b20c905d6018854f21e20d041eb803126a23b14237801100c627ac430821313b608b40ef8007057e01b41568f71109a02d40ba454f87ae00c49a88ec508de1b5c875864f0cfe43a41198ca326e23dc2228cec700fe43ea208c33b07ae4de49b443e3930e0cee048942e8553017403f42378cca453a03fc5b308de114453a807e841f16cc107409187ae0aa4048823726e2190c1eb833b26a23a144cb856707c614542a793790821153e1eb935111ce190c2a78b392205153e119865d0863328c7b94411967242da19dc98707ae4d443dc846f1d0a190c1f18515102e1974881861921f908de31083d7046e0cec346846d26a202fc1f783e30a2a145c32c936f03fe031c0f9841305ca0fbc014853111d60afc155884d10de4a2c4d4844911ee12dc79f433b87ae4d442084237836e2d94322803107ae15bc9a880bf07de19649b78221046e031c12b833b02ce10c42a78471056e22a40d68233067a20e42c7928b0952112c96483230b5a12140ca818092ab00749ad94950006222441c87eb016515be4bb93048a9f0f5c9a883fb0add024604d809088231ee402e846f07c614544de865d102d024615483d701224d4420889971d0a153c1f185150cb24422473c6591d99153e868854f017e42a22a7c9d90a9e434a208c3d726a21ee402e841108de0f8c28a86590caa43fa048c2a907ae4d4432c86550c3607fc048822100ae07cc0a6815b05ca239c178846d07c6145428b930d0cbe4162473c0310f720f2477f946512e6101480e456f9dfa197453f42a987ae239c9b8896b07ae001c039935100ae195432c8b650c8a00c49b781ff0ade088411b81f30676059c17280c7082610c44ea895513521144237886b10e216b44418813089212a49648323090a06540c08531067a23ac15f82a893ab00c49f040c7818e10320dbcbc100974acc188804b15a9034e03680310dd64b2406981b729f9031e9b781ff018d013e02a804e93630b8456249afa85e42b24d1c1e903ce1d1235ec6bd134526a60088b24933729a441c4987949a159a4bcc031279d25ae01890e692bf198c7e74955806246fa49dc011124d245e2fd804d0109239e01894910062199451048c7a122197c84b477186824c7a3afc99729011b868b7865d22d51a7633190488d1f018c02e8eba86db0db4856468980c60174769419b8336060a2e4c47714f515b6332944a88a300442284567a19a1974865455f802227ea285c22d0d110cd636e8b130b962cec33f8d970f2a0cd2261c0112a4d12fe3408b2680632c0c018447b80b62912228c46f251e538a110d36f03fe07e40034031806208842b6845108f5088601885c9098612fc3478a050442142a25fc03100ea130c2e4855f0ace0e542f98099097e13b420646958fc60352343c98d25d517f602c805f1d7517c658985cb14f902de00980111d4500c605b80310bfa1686917922488a34b2422892fe80ef01dc97f43858cc651ca1b9c66323a502de01880938cca197c910408186825232020d1b70cca46ea018c0310082020458586e1088629bc32d85f1051e0e1434e82cd012602dc2d083728b4f1dc4005800f1b5d16863af846106021c821b9d48306e514be2d3852e86e71d6c0078694810300c458580410b42020437688ab13a6520c008868681031b842f880810e920dca455c749285d21de21589f090eb0a84054483d801638da407c74b101d147e7f880132199135628f84d4901f407c0058e3a8f9b1f34005800f1b451f366ec80091d391dc675580091bc91d6e74c80091ba91b9e705865d1c0d1aee77e800f20351a1e7f3800f1d7d19ee33694be86eb0c243b3895f00120dd2020c5fd008110be3a58e0300163f9a05bc6d9016d0fae15c80091da501061f580408123024421745e993c23a240048dc08b4f002c0078d9c8a5f374c0048e968a3f00340088da28a13380400690bc8a0f38a40048eec89ab38840048ee4886b10d472080111b6910d6004800d1e0d0106a41804087e319b4184c3091c7e00446d943098012003478242b99b42004470740418612196c17a8309161600c402082b9062f0c5c6d9800f1bd10c5e004800b1d5d0ae618b875b001e0ae218bc00900162772048d42f03fe4dbc30d81f307320c5c5a7898d01210c26018830907e22c2c21790d100223b3a1f8c031161610bc1f889d6885f07fc11b936f164607ca1f8c01113a50c26018830907e21d9c71f43f1806200240068b0b1e090c2618480310ece0dd632f8e3686132c2c018800d0012257a17cc66d24d10bdea1a90c2857319946d7421d8952104c2c440e383ba54d40ef409387ae10bc10e80e3000e13c40498b4881031b842f882d110ee190c04082b907220c644d7822911be2e1a178c2f11411073e09280d583ba2d140ef40a7803e4d7a018c5fd0061027e23789868063520c01886e1013e17f435d875f0abe)))) (q (q (ReplayFast.packedGroup 6 0x1fcc00f878905e61d8c34d86970b621e8c26d89011206204440a84bb035202f20f5c25b00be078408181eb06be29ac33682f910c250041a08a01106e4a2c95486710cc651243da8d7f0b660bcc174435f83d619bc0f0829706be198c900920523e245dc2d9834105e50d7e0f5866f04b6196c07a88290cc63974319835e90530e140f0829704b629642d9945d0682127c25482f3103e428a0f5c25b00be196c00f81e104e60b4401781df16b608b40fb86630cda0844419882903d60b9415a833d24b2512417c85b305e518ce00486328d8300343604505802614120cdc3bf03351d7e1ee875e8987017426141ed94da07b24c1c03113dd177e018898286cb00542ef434386ca0d0a143c031050d216e018885a8f0300244df470f8fee25f235bc6590e1d1a3e95a92928a5718dc35b41b7836e14aa2ecc67f29450db6347836c8163002c4db4039816200e22ddc05f1449169601289ea8b0b01b458d44b5a90616ea255c2e126ad03d601880f480ff110c03f40e18b4a0382113c069044d0f8631287808787194c1e142e98b665174948936b05d212d425585d90b0a0f8499246c9a52e5042204c8e1113e4d2a179c2f310750f0e24a853907f10f060d692c70d25049e09384090d920f0c1e094e8955733dc1f44aa984b62182114c6db0451279602f89e49547158c17b4a9b9f9e263ca318fb68a1b158c6b243ff8c16173a1e1c3ff0a1a0f0a4e7c4b100c200844ce89cf2a7d137626e903a8b8f19ac757444f8962208a13dc5270b8e2a8c13d844e9313443428a9112880f1fac04644038036106c20387d9080626223e3c05d1d11194632883d90b9a119407387c694ff128c4404a7d80b23b5a53dc79b0d4529bea668dc894d319847bf4a658c8619241c64991803636e2222c717008102e64c88098811716b400a80030fd61f243f980dd0be202e422281a10116061c0c04a5ba9ba2092325c64b26a1291e2338d02897b005402f84bc946b12a42f84a2580c63a32510ce930cba3a4250ccfd91f9d26fe00a8059137d284638b8f309413017c00489548d7b11dc02f82630d791b0600a86c0940b16342d188de937f037418a4917802a4f720b7c93902dd056e0ad89bf122d230e461804094070afc4fdc513024a048c0c3814d01160f7c01f49f188de017458649eb803a005c6e149e180b622b24eec6670cc242724ebc03112f127560d7817c935f26bc8f7419b8b7e03440cd47f78cce19ac8ee44af895e208a26ec513037e296c26e901687871cf41e183fe8bdb4a7494f45a1932e4ed22cfc66724ad024e04985a084074f0ca52416186821fda029c98d1736080c02981610b3e17b2366c36106de1b3201ac60700691ef695e92750f7926f632e900a9363197480d49af8126530a30cc3d90c31265e3338661229d25e62aa94a9148d25de33091ca92e728648fc45558cce19ac2aa496b8cce19ac92249698c6218dc2a1470f85be1c3a353c65502b21a9a4acc883252109c600a948c816309c405886490bb90a6614c82a3156d23de162895a91cf146495848418622210246cc019114922a638285610e7117c600a85f0914f07dc50840b184e20d6c2a394f3060202c463d4841871e051c4c682168067189c3068615006518ae31786270b9d17c602c862a866b17c419a46eb802634ba30cc6810c311ade27886b70dd5208641088d08c570024315481788e2003ca9f47f780b618fc00492b688bb121c32986810dba206422e8629089d1ef61a08215114e1b0a31fc05b2635180602d800f256e06b2185c30b0a45163e1888ad48b13373400e8df88adf026c68d454f8f7a3bf2295cbc10aee0c4430044339b6e00746e944059bee0f4e32e8df886fb1454a32436780c22bf21a4d1231262447a19dc7f706cd0bdea3d865f06910abe00a9492844300c46a6421d8cbe399205ac0b517810806a68923c82eb3ca4a688f2c8277026c7df40c780624264a689094808301fc020917f00824ea403fca9b00fe01041eb800707a64d4403692e10cc63e3c00f801108de14aa05ac21d103d01fe54d804107ae001c03f86e126a201b417b8041285e4dbc063865504ae104c9d6846f002204642c48f91096e465a03fc04107ae001c03993b2809719747764041953601fc1eb800700da015c9a88041016a012c3318fb71e36007c12d80110fa219b4a008839244a489c0d68451243d012e03f8a61008301fc1eb935102ea080419d90e307ae001c0399351285e4dbc0ff8221018e196432a81f3082610cc1728d6d0276012c02080b714b63f5c1f3884d10da0abc15592a7067a0afc27f88eb0b5a4d4c1be8180867701fc871807f0676104c1eb817526a250bc9b7822104ae056c20291b51e3604649954405a6de095ca17865508260f5c9a881750402001c036939712d204640088fb92676423c33e935b10e10cee1eb9351018e438a100c0312366438478c942f018e4dbc32a841304ae046490d417580620f5c9a8800700e601b489c9119215a26bc76b8f7d018e07fc11086590caa004420981f3029a450489e82e5080a08047fc801d02b641aa05ad2ff00e65112048c5171fad01fe54d83d700fe02d40ba80630676001c04886630a9d159e116929b1081153e036846f0022519428985150a2e276c00f80231ece3f2c4d88f52839f0b840e7409180fe02441eb93512705) (q (ReplayFast.packedGroup 6 0xe8a3e3c01f02e601047d2431b8252004428a89f30faa11cc23a889f10e2235c336885709fe19f43db854b0bee104c2c3840f1a3a0e8a15cc0f7057244cc18d8041151d0ae615c8ed9227244ac008846f00ba0104a0f8e14893f01742378b1e857303dc01e849f0f8e3b5477180410bea0ae4a4e47c78a2a03dc49d805d0b66519489b449f9dae44a400880410bea384c2609466863745848a491411dbe11bc02e85b300224a62043c0f7007a19bc043916522e6459c8b480410bea16cc71084d511b1021e337803d0636021c04d91ac810f00f424f808701363bda043c03d010e026c8d2408780b612ec1a087c70b66124c442883702ee2184109808703ce1b0a3e3c03d0136468a25dc03d01ee026c8d8449f807a026c88b431b8cde03dc01e831b23c6448c8d68f031f3e0104a0080091c790c6e165866f01ee00f418d849f1df23bec78384bb1d11127e07b803d03c21f1c8e491b313863e648d28861003e127c3368041106641e48e38e350fe6207c06e84a90bc11f1e01e83eb06821f1c2d98493110a20dc0bb883b04263e540438041149e1b0a3e3cf972346500402080091c650fae01e80f706e50c6e07b803d2232446c88b91271ef201042d98e0f07d6315c890403588fa01b40d789d5032a173c302831b00691ed625188308f5f095c08c458190de4a2c2c040f781ee1e960188c868f4701742af479980c600440d687d711c51606008846f0b02282a3b1d3711f591d5e120893d000a001a07bc0f714b20b4441f46f180823892356c08501a21a6e0da89aa8c3b0b444a940f781ee4f3a2d8c011001a36aa07bcc87017e03da273c46d08de1ee21f8c443150e1f1a07bcc87058e03da190c061298d03de64383d726e2139c643861d0b6217d4152807f07ae00f485c83f101ee0c8433680e886431a343ac87d50fa2198c3368889107224c41908e7f1fb63d1412d883b29c618d619e808a86431f5446b8871113e145433e8857143e0fa427f85f70b0e2fdc19040f7854a01fc2fa83f10cda03a43e888390cd219b407b8d1689cf321c1eb9371190e114430e85b10bea0a9403f943b09ce18d234bc01116d918d633486631f9218d4a2993c912aa3cc231ac011001a36ba273c443007a139a319c03d12c1164601e8a4889cf207c5e0857709ce25ec2c8461da9ae4eea2fac05725fd029e15f80a68bb700f453045bb82f6076a2d8c03d149915a600884a30005130600c861c8957004476a4487807a28f2165c5bb05950cae00692d48573003415c42978a662cfa01ec03d290503a600f80191ba100f601e80e90cb62d8a074c03d0cb61b5c0f0832b01d2321c43b82650c4e15c43d2832e81d30f5401e865b085200f436b89f507aa4dc401e93bb03c20a5ca1d8c87008219a43318d1b27923cc40748e6a884b01942488568848f091c0bd80d107df06c44d5432b8da214f420588f2852f1b7c25542239f621ebc2c6403d807a196c4f38031211100f6a87803c82e7007c00c8dc480ab007c14b403d807a1a3402a8c86820f19bca5a40b989824f4405c403d807a041a08fc223252103a612d863281c312641e1853d046a33b4506842505c203a441a80e0820f015433793bc80ab01549e48487084a049a02ac055020e047c24c83ef07da05cc9f7804103c2261432d8663059616c20b9c1730cc64614848849f1f7d05ce33185bb008207844c2817306560d0424f93eb0a0f3a440048dc8865701048bf850728c505ce83a8df71d6e3d9c0049400823f196c0f082d116b60bd4071832b066e047c15a817325fd16c617a913b1db6385c26dc00928c512ae16884aa87df12641ea83ef00824dc4a6281e1130a16ec8cf895f0cc6428479b8e7105da0024a8485db11c90fbe13982f886bf19b48b1410783c20f541af810724c64dc426d42cb87de29f47be41778b664a42086c6691e8501561ea92e900aa043424c838526e2078402b81770cc619a468d943b274e39ac798801f11fa0d04004843c82ef196c1688b5b01c60cdc17d82cb02ee050a086c1e100aa0434083926307da136e0f0923f0cc645348c7921f249a3f1c25dc3410b66124c41b8aa8807b00f41f68d228957228415d4479868218fa1afc40b02190bce94592a9252219dc9b54297804e28fa0f5c1e5265900f601e9482820f196c17a8106821b08d450684ab053618d2083c65b05a2077c5ad80e305360cdc1df88df04a900f601e8c8681f32cb43ab40bd8cde1c9201ec1e1052e09cc389865b0d1a03d40f580bd28660b1c3cc866301f2488c4fc803c81f319a43318107021a119c7358a291e6100f632d801f015a040c8bf8e551e36002406e80590d864af43e487ff0fda1fec3f3803d045a08e4046869701f2119c26d847919ca0fe42098f75085609e401f89950bea1ab20f5c1e1052e0e140f592ef058e196c03080f504e61c4c00f81030f124f4c3318f231cba11c43a3800901ba08b436187c90ffe1f9c01e42e99cda06a479941eb858e196c07a801f0cd2198c73581a91e6102f605e943a82ab19bc8f6403d83be076c15f81f727e61bc40aa803c8353002413f40bda90607ac0f0871304e60a5c1c281a9153e198c3378669017a47c20d4c71307f629643318669279e02f602f825b0682085441b929b093e196c15685c1057e0bac0ef822d24a6017c12d8215106e19c441888b91066) (ReplayFast.packedGroup 6 0x40e4237817683d718fc02d823308ee1ed2000c7a5190e0f5c9bc8000838b08e40ed829504490676039823d069611620aac9570d9624e4318951f163903de31386050c1100061de800081070d0490840358d864af41a0885e8003000401780830cc6461401e80f70002020c33186692386055411a803504a21964043822d03c248fc90c923d08da0d0412c867482ab4fbc041c001046a00d41288659010e08b417080f7007a198c336866f033a05548bf919522d6463ca55833d01050556331866d0cde067407b823504a208b45408155038a0d0423994ab001a47f40208e68838b198c05e8041007639c41958fce82ab19bc07b8a0d046a0b8432c803d03c229240aa8486833b08d412882e1141a196407b81e1225a454c0aac0410d9e038c479833919b9020e2c6810d135614ec1ff4035a79e00d40008235045a0b8401e819d00c6198c33780830b6629340aa8eed1e1a010434b84728107198c07b803d1e6e474c0088082833b00d40008235045a0b8407b803d0cc6447476d915500ba16cc0aad4e308de29fa041c66f25aa020c031846f0ad2128c0f3883116a1020e07b803d09763e8a01ad445000208d411680f7007a198c3378a8b236a3c6c8bf9227008200441a0803501363c244f08045804e00647214035859605cc45640018002351c01a861d290500d60008155006a19bc16391f6806b05549e98035038a07ac0aa80830002021c07b803d0cd20ae4128885515ca019c086861f0bde06742d684670542173c94880850c4e181430588890a7e26ac3eb8fb107222aa47e1852300890ae63378341010e03dc08685ad05720b1c8f942b988da1bea0f5c155000219bc16391e482ab020c0e28001006a05540f5919b00c616cc1a0819118a649d44418213148e05da0f5c5b303d609441af41eb8a2a07ac2d9892b27d1055601a81c50106000415c8b83057e0bb48c18341055a212493a883b1f7a00ec0aa42ed97060afc07b8515273e021c1a0825925590ae633192230cc645fc01a85150cc607140418001010e03dc1a0810d0b5a27e4611408381ee491c01a800101ee0ae4176866924ce09445728855010e0644033861f0bde119c1508083010a16b452d42ed800200d415c80f70cc6496c043866301ee494407b825912550ae607b9230838b00d40e2861d0572452c00082d11706450c2d9866d22b224ac8af42b9857207169f781c5006a0004a2282ed04a219a48ad85b306bf020c233861e85db16cc33782ed22ae44cc236803b00823e1447d8e1d00c2003494c42ed8a2a24ac27f912f113e010401d8e1911f63e04006949884b316b408641c581ee5312086c19100ce537c412408785ba09340ef40358cde19b4000803d006a187416391ae806b0fac33485db0c66000401e91c300f2021c15f8035007a19bc1639164810f19a401e81df045a45bc2d9866f0cda018c1a087cf04260794176883728ba071425491e1235a207c83f40358b66018c1a082ad142e2134424928b24ea23a40bb945510c21d942688259111d000607b803d006a021c1af837309ce00043dc946f021a16cc495813b8cc63cca000c65501ee078400092470cc619bc91f923923e21e241e0825b0275000600884750b660004331897e88eb004407b8663017a496c92885150466298c435809b24ea23e47e74373a8d64f7c008865501ee198c99b932b13f2145423b8aab0d250d7e01e80f7006a021c2ed8971007a4cfc07b803d06e6198c8e7930508e21e240bb86b9109507161a08492810f25849f7944509ce021c3dc8edf0dee3b8a043c011298a16cc00086630bfd00d601a861d010e071423a835f1382018c16881df045a187423784a3106223e4336866f1f8a026c8fc447588ea00d430e89d088eb07141af8063010e00d416881df045a11bc23a861d01ee0be223aca7f02ed0d7e01a861d2899071601a861d2296071404380350c3a27a416881df045a11bc02e82b90b6629fca7142b98c3a03dc1af41c5806a18748a14087806a18742c8403581ee021c01a866f038a46848bd918b2306444c77985b30082018c00894e31c5e259c44441c58cde03dc01a80870572071477591750082389c00c917d08de0044a0d41c581ee00f428a939f038a3bd4773804109aa368c00c8700838b018c0e242b9a22a442c4c4910d1da2029e2d984c2806b021c07b866f057200d40539249243a3ca40088472814f03dc23a8063014e3d1c78985b3008251fc6d840a781ee004423780a70b0e0d042d981770cea159c442458781ee026c90a40a780c616c47ee858725ee0bb49f9882b014d16c6031940102ee3ebc44480410982373a2c3d2151fba429c00f866d2a7e50a4935447581ee47b49198f1f0022500404d8fbc806b021c33782b901ee00d49ef84751e163cb402085b108e511d6043866f057200d49ef80f7086b0044031843508e7018c1a089a30682018c52b81e5087910d6237801123f601044ed80191ccd00d607b803500c6071428a810d03d70d042d9936b0926227c41b881303d6218218dcf17008210d49e241c58a2a03dc49d85b328ca02f201ad46b00b6071401180190f8e00d484180411be500d607b81e703d21d1419e8034838b016c008851513e61f54361831b08e611d444f887111ae203494d866d10ae13fc33e87b70bee161c3fd82ed265a07142db47fb98d2))) (q (ReplayFast.packedGroup 6 0x50ec0f093950cc6063c32d87a5000207840318a4d038a5124a429089261a4eaa0e2c0012702198c00087a5279e4c3400980271b22514c27f93c8833b39d44278e3c831f50eca4186630cd2009c3d2800103c2063c9e79395190e4f241e8806301ea4eac8e6418f8cc619a40f0939527020f44735883f1b22018c15f895b28a5054e1a983032629034e3d38aca80ab0fac02a8dde809f1964466804f16b5033e32d8986804f009c0678001038a07840c7819d02a6034c10f85dd04720e7c6b4808509f20bec49241538c4a182c0cf82f881a7000432481cd2905033e01381c500de0d1400081e106b2063c5c981b502a6177411480cf0186034c844415386b201bc1a2864906b628e40a98318845716cc493421f86b22c120e6c359031e151c1ad807d115e1894305950b05f1054e10f815329e5071611581cd0c920712023c11b02d6011c1fc42f986b201cc0c1421f8db608e410f867d01090a6e48889b30505009e1de8026844b23345ad829b0c460efc104413b9bba002475041138a2e26b205bc3f5269a0fe202ac3eb001e36aa013c0b7288a00bc013404588de01742608d54804f02dc0008fff004e04ec02a80b700021e9402283cd02264584337913700763e1c03082248227004c54a92ff00ae25b2013c0450f4a02dc0008055079a04ec0898ee300ba287c013801f226e026c7c341138b664dac44c888329c6183a02ac055016f00bc08982c7016d0a56331866900024112112c013293a0e1209dc045149902de09d943d0cc61a4c000813b044a02dc089829500b6519ca4187d50196008c84642958cd204ec78e422582760114530413b82261a4c022800100c60a5409d82f909763ab4112888907ae0004a4393711ead0be628a946525b904ee03182f906160a7c09d430b80c60be428b94651e8d0be600985170cd25274a328f42852b044c34980450002258c14a866923b50a5614a866923be0b26331851907ae1c0400f800700da3e6a14ac0010cc61aea089c693008a0b2454580010f222a7428b801305f2044c90a82950e02264c233801f003248247d7873f1c99044e39280130a2e018c2d983ff162a0a543808993081219b444c889508d219a4331801f0046079c4d3927510024a1c1088691045a0ff40ef82bf075e044c193842685f3004c28b8063004e1004380943e85931a4c0228a8b00021e44164893f05f219bc81842f98a2a16cc2618a888593145c16482f9242a3d1c01384fa85f3004c28b829f0e02009c78942c98026145c03184010cda19a41648f17242e11bc50f878b2762007c2a5908b06163eca164c01300c6100414f8f10840f00643ce41079cc200643ce8f26817b0b241034045808a511432d810705ea041c05e804500023ffca6283d526e20c8447d94750016518a083c045152902f602280558f4a4fba022c02f0089013ea11833901c501161ea87a507ba01540228007009e2a2a022c3dd008a032ca41404580aa0f7433783d51c8601144f68001204a002c3e8883926e23e9441d84eb020d01561ee80550f4a0f54003804f190d01561ee86930cde01540658001017a19b434e40bd81960be432d81770cf501562b383d508ba015405e445d80c60f5422e8e511e2e485400c800b08121f4441c93711f66096c47f808a88bb196c1ea81771b4e393400785190e02007c22e43dd8d26196c64382f507ba000432d82f520660f540f0866329063954911908d0d12017c9b88d0e8d13146432d86b912b50f7634983dd0dee0004a2c869307ba1bdc34b80630cc60be4738925b21421b6c00585190d121c8c4ad46f7893200043348663208a196c37b8177803205da37bc6630cb619ec7368e690a322f5c35cc2bf12a50f769dd8c870d2619bc32d82f500c6196c1ee80010cd2198c35c904b14f2006437b46b9a4ae1ae400c80231bed1ae603181770d72518a37bc4db1d4d1ae60078dac8d2f00640118dfc817b198c05e865b02ee391a349c7a5279d1a264c087c9115a142e3fe87e70a1519f618282bc82ef018c00588e10e0222242898a7102ed161e00785868ceb16cc2044633919a21645ad461d8cb603541bc85da8c131f742e745ff940e05a41fc45db95ea2bdc1fc45b180b63c222b4c6550ad1132e00780091bcd03de07b84ca8b23002c6d64587801636a22b4c08502b254422b3c00127d914ee0188a94838b019c1158359068a2b8c1ad9513038a0e6404244ff88da4ec2268c35105790f161e28a6280ab49dc02a44bb89763c0c0098eac897700440079020895712ac75080131ded12ae008800f2029128e7fb800f1da9124e2559116890f3c44007902c88fb0f54334876288eb362c42e88ac88bb4dc46e14459952e54521f5c00b00123a9213dc2cf04f50bbe0188ff5224611641e682c500064fcc47282ef100241a417291252562053456a43c1800200c400c87d1109a0f041f588a5000200c400c87d1109a0f041f585ad0b66408c23a91e284f71b7422e827b103111d6162801927e6362c19e847d12dd1166344911887ff16cc9a543eba37246f480b834126850f068e491c50ee240621c8c639103e15dc14387070e9e038c15f82df0e06362c1fc833d02d22e4c5394373896e17c21afc4950a6e0fe2195c7850fb60602176c00b00123a6a15cc3d526e23f3a14fc46f052b145c399817684b30a7c3bd4225a0b6) (q (ReplayFast.packedGroup 6 0x4eec3378669008a03bc034801f25fe483200fc04501de01a400f866f0cc619a4013811325fe14740348013019e269c8bb846d00dd033ea1382bf019d044e02280ef025a007c33187a5004e1d4c28e8013230a48f491a82c5033903be00f866901de145c0bb811303ca3cfa089c11302ef007c07785170cc619a40bb8f3103cb0174a324177803e03bc28b80130cde19a40138f1100ba11bc50f83e903d221c440988d122f1041e2d9893a81df007c009866f0f4a009c0778f2923ee2a4c0bb40ef8cd2009c077807f020d06763c483c481df1474009866f1e1645d423783e90f3a4fdc438401f808a007c0f08001004e293411f865b08aa23343168ae307520b8c56889b501de2a5a00fc6630cd21e9400f923923b601141ea865b033a10a4520419d808a009c00081e50cc6009c089807f24b639b4926801905d1044e33793b8803f01140f3868d02e60b1434985190cde19a41058027000207940ce801f00fe3c0471d805d0032044a00fc68d0cde082c77b801f00ba044a0f2c24103c9079e0f38a4d008a0f5432d84292905079e0b98693058a1464331802703ce01fc1c283ff17ae227c7348f2f00ba13020f3c66f0cc647f416285190cde19a45eb921083cb5454466833112a20b8a037c2c50a3a0fa459988710b5a201c409888c803f007c7ca806f0ead06763768041095505de8fb807f1cc5044e47287d51b16333c17588d706861bd2067c12d2506481c4ff83c4808b0114a1d40898cb609ea022c0012702011408980cf0caa02245b1948281131c5c25f81730cc619a40f08127130e3cc47e492530026007c04441138cde19a402280cf0e2e19541ec800106ee42242438b63242250043b140cf808a00040f087a5019e044c3218c87164e4f3c9c08d1b00261042089c0cf0f4a05cc022800102ee4e0438b86690cda07840ce8b632826511c4e992610226345a0cec6630cd24f2492983530709033e0f080cf008a05dc2908177004e00040f09483130e03d418c417780022a743d2866f02e619a40229089240e47d49068b630a320b142884045808a03ae1638c8681170f1c1d480e2808b022c334913f0002022c0bb80450caa14ec336866301d619fc0ce845122a5067633789451daa3fdc987805d07aa06720bbc08b004e0c82075c001011614ec33186691dba01747fe8e17228a455433a915081170114013808b01d6010454540eb8cc619b454580eb08a24892075c0010caa19a40758f1d206e016c0bb408980b6000c40087d1109a20e4162851d268a234408a81e501122d420bbc5870cc60e1472a8019006903ae01391808117011432a8c8701d611440b9866d004e01fc00083170cc600c41eb806303c23cd452094490cf6412416284090032362c472833d03ca4dc404588f082e7009c52c40eb804e01fc01883fb00c600040f380eb0dda0d14239817302ee416c1be902282ef11cc0318431004e01fc03191e31c820f04162840900323e8c6c5825b0c6905ce00080271d623c1c7a38db50a32006418d40eb83ce198c013807f0062018c000817701d6412c6f0903d0032136a075c66300c6003c075923d1ce2496c2048019058a11d4472833d02e60ae20bbcea71b5a3cdc0bb8f2283cf198c013807f0062018c00087cd03ce0c9c1039013202240141159008840f0004013803100fe1f3403183270592389c8c5820722d1079e013807f006200047149195201605dc8c2419d8cde19a43c8846f033a21e49a2419da3ee393400c850482e7079404540eb801e11ca022c66301d644ec0758669004e00040f08173006201fc888831905da0f340228edd00ba5194707801905dd05ce54a80eb8cd2009c00081e106b203ac0ce804106323c7491490370cd248b4000802700820be40f382c50672026c0b9433980b618040f288e483cf009c00086f122de006448a872a833b2a2c075c359004e00040f08063190e01fc18c80eb0dda06740f3901d207e0f24a3241e78466009c03f866f0cc619a400092d5023e00646f2411f846611c40318003257a54fc45c927511061a6408f81ac833b00043768ea51b363a7c754801926162b3a075c02700fe018c33480010dd20ebc19c80eb0792475423789f328ca2a0a075c0630cc619a4238823306b64b5407581ad03ce079447282c5033a398a19cc02700fe018c000833922de2454a3243af80c63ce40008f271e024c2c9d543778cde198c013917686b7018c33786630032130444488bf00c6003c00187eb08e208cc300881710e617e494843598cde00c4334866306b20d6c1bb823323f90dde000803109560f6c96a876286b719a4337835900620004243920704664b5423e435980623c42022d11b1db2011470a4353858a14742e143458cde009c1a28473086a47221a2c4731e590b260008027064e0b248d091730ab65192164c027053e0b248b8433980021bb4013918b230e389c8b4855b11910c9e7758ef51de65274772432180822a5218cc22507520ddc22c430b8016003c6d343039c8e0024786418f9db211bc89c40bd8caa02f40a988db0ad1009ea418027031e114464342f98e96073471942ed85da0be46eb41c58caa02f446d81c50ad10bee34283d9104d0be60058908831f0ef40c7422989963ab210fc00b001e36c20c7c02704be063a0e6c74b0016405a0e2c353060a4c520c7c02710a6) (ReplayFast.packedGroup 6 0xf2638b9394878b163463a88de87832f5c85d429d8322019c052829d0c3d0cb6033832d02190ebe19e9438865b0efc1da817b05ba248a189c19100ce1dbc189832d0652237a1d1c7dd12690e5e0188ad327350dce13183728723005468d437786ee4d421c5c51707ed0d463a38d1a860b1b6c18284d083bb019c0c882d11a8e077446f81df066e05ec1a8876f05690dc61bb927686bf0dc487040af87ae0f641af890b120a02bc483435f87160d7c86a438b897212c4872437786ee0c8c1eb811284570f6c1ea83d704550dde1eb8c86831b0f6c32683d90b9e0634302873a86e311b4874435f896e43721a1cca321b90c8e323942e8553263434392ed1ae90a1e0ff863d11d509a6536828903e109760ff8a6d05d607cc4758749060205ea110c1ff2a09083e5ab8b2f10b5055646087df081d027669d81e7013a350ca68815102aa527c04e8d4302a217d4134820f04420ed413d4221813a350c14c85f529a205440f38155065e07ec469820f03522e0c12884a51aca1be437f8708835335cc27484cd0c4e28745ab4151a9a2195407e849901c206a41af8287085a0ed46bc80990bb60e5c1b8825d02a1083e04e8d4329a2286404e8d43005e2884107822103ce02746a194d11aca06dc19182a92725083e110809d1a8653440f38f891f3a0d0c7cb8341036e083c7d04269813a350c30c8d6482ab0a643418155068a2532107c20f0b6623b42e842418caa090434182e904d10da604e89311a850d66748805b1efd0d4e32a9450813b0ef404e432f8caa07c442a81f303b607745c3838a813b027469d83690dca0a641a9832f1ac90d161a28a730c1a189c5ab43538caa09043419450865f0a6432a942f06a60bfc18783590e420564164895706f61924145834509ca29cc50d860d0c4e0cba1a9c1f303fa54b40fa827d074207cc5ba83530e52206c2074353aa5a07d413e83a116ea19242a682990caa0d4c39c840d0ae22dcc5398a7a86a70a6432a942f03ea153413e83a10e121ce44548649129611041a2863114f5027669d83690dca03f4230842d08563dd42718377054a0c9c1c8809d078602646b2830f090a1ea439c43238a0e0d4a04ec12708c203f42718327072235e41da81fd1eea10ac2168499006219542ed82e303be027405b885116e61f74a7592c903021924191409d80620f5c34f8495013a0264371843b0c0e0e5e0dc8180872311840fd81fd01fa138c7ba842b125a056432486830fe209f424a8a271af50c9e23081fd01fa10ac2168655285e0c9c5a085fb02b21fc424a803389b200cc04c43778dca0dda1c2c21707610dde69f81ed1ac90da633f83d70caa4c3c6b2435b83fa19fc32a872102b2122a1acc65503e20e6413e824903b5082e32a92fd02b2082c0ed434380620d0c7cc435380622a6c7df4345a83a10321a1c5e91f4637047cb8f5f0b660fc451d43398cd60c5a198c61b285d0c9e07e842d08c207f4215820b078606c418680990ae6052a190c05b0012005c01a431b80ba0f8a18cc1ad1b310bce2d289911ec10bbe0188d3a85db0e8439042eb83fe0772174c1fd1736076216cc65511890b2632a81dd03be093c39042b98a2606fc7f542198a2e516a034c1430296292c199806881cb005406e80e484130bf410c417d81a2021418681b1028605f40a5859d02d6045c0ef40e393aa02a2045c0e301160b8c1048ad684171954105429586660cdc0ee42818052002c3ad427f85022d5446e427b8cb2234c38f85ba84df07dc1b2415599e2090432a9501082e09bc28181fd03b20b640aa426f8caa09044a08b1c84b71b7412d8a2f0a1d096e36e850f134a28c4137422b8a8a15fc7f584151231089600880130b8d0866186815884171c840ac88ba840f0b1400988e483d31d9c9bf41e78caa50ba0d4c8d302b2545446682df0e4106260c495150ed623320cec88b145623320bbc063140216cc1794173804226720a4c05f274104261eb8108825b018400e86c88227044c86e866121e9044e93c866721b103be7bb80151c1903ae29f8fb0809f018c02f8fb4804f4c2c57f402382d616a42b28736803f018c2d84001a9ae000200cc8f5072e3192000c2952776009c643804100020f5c31d801902e6198c33481e11cd6002c239938c8033007c4988384800303ac000805d150900060138c87008200c41eb81e1022619b4331800102ee04b2000c66302e6044c4708889001600646438023004e0104018801f0cb200040f0881f009e12a40778a3727ea052441192510722472a0a4c6591dfa0e4479b404f8cb21b3c40f8577043205249ac82e50e9a23945ab82bf009d05261eb86590d9e207c2bb821916724d6439d85a906d20522089cc87004e01045284023990e009c020817300620f5c089802302ef007c32c81e10cda198c33d89d3290a512496f801903524972011cc87004e01040b9801f0d9e044c32c82190062008c00c800b0cd2198c9e78385279209fc79840238cc636b46fb8e691cba39c4007802304fd044e3318aa1022504b64e9948506b6454a089c0310cd2198c73580ef001600640f088e102260afc11293f51499044e33193f321363adc19c906c81df198c0f09145247e0d6c79140cf8732360203bc5f7074501be367865903be038c3a79422808b14540f2401f852a011400f8077190d01a619b81d8803f))))) (q (q (q (ReplayFast.packedGroup 6 0x1b440df879305c214d40ac40e38cfe110c0718655036a1b440df87930032082c97e82e10a6a0d5c0acca550eaa1df200cc67f0da21e4c0df8aa50492094407982590bb2234c0ac80d100321df42df87a7116a18dc2a041b581c606ce127824912f206c638281f303fa034c39040e38caa110c0718079035e08d422180e300f206bc10592fd12f2034e36b830f01a506be079807d0cfe19540c88185035e25e436b81df15ca0b8c3cb80a381461e0a0d7c34d06ae1c840ec82e905c5064607983db01ce0cd20c2c1bf096608d412c40e38e8203cc03e8185222e3bdc0318039031a126c0c891a50caa21545c180ed15ca07ec068816f1c620afc01c901500ce46b41718519032e256c0719076832303cc59d8b13154a365a0c2c7410322119c35f819b035e00e40798655030a03b481391f70a8a47c420c831f0a3a197c48980e723f106be01c8aa5037e409c895851304f6004c03185830031066e01c846700fa195442a8b8301da2b940fd874b01a205bc033803925020b8c4dd81970765064635f818d80fa00e4259867f0caa2e0c3558ae50f2e0b8a0c2cb3b1626165c32a80f300fa00e4033825117062a9457283a90a92066c171410199ca069c247827881e703cc080817f88a212d20afc15f05ed03ae3ad828101d504ee185813a82f34bf4068417192d20fca080c1010ca650bc1ea80e705ed043614c83268203194ca17849907aa039c07980fd08c2104c21584e303ee07ec080835b021a0da40afc7810675057600a800915bd054e1da839b042d04360368b6681e7194c1ea80bd81ce25e2057c063295901f636f89f506ba2d1c32a807c81471aac35284ef152101f605780a300f902be46d8853000219fc079883f26e60ca415f825f077a02bc18281c5112202140ac842f272a01f49b382b906da16b4086815900021a9c1e584670f0e02f2086c2a303b502f62258a99017a4322057c8db107e4dcc19480af262e03fe0ac872103b502be057885300021b7c08640bd910222143fc92a726962bac7f340af90d212d2051c8db0002171433f883f26e60ca41de86df00ce215412880ff02ba21a40a980bd010a134c5c282a10d4e028c46e864f02e2346c53980ae82bb215442988db00021b7c9b985e7262e043611580c481ff224422880de80fb19fc079883f26e60ca436f835d18ca1e143c185530a8a1e543cb856901fe067c0338855030a134c30b86a703a61f6c03e87270e6211441d3831f0b5503fe1ae8183030201b430b8a2d00fa1ec2079c6df06ba05e42e5825b0f0503c619e862d045a285a002c00503b503ae0078d9e818700c41ee80a98ac625e2052d4af04f501ee0a78a5f130100e60c8806701fe01ec0bf81b5007205ec16b88df13960a5201cc07b104a064407f806702fe06d401c837103ba06bc366834d07da2c2c30f8719046a02a404282d7078901ee38b80ff01e601ec312860b0c0e26ac052861f2612077c572893324ed029603d860b13560cf430386050b8a189c2d6871701fe0dc40008039161607740c88067045a09441268361076e1dbc2c28523272a1f0467d8513057e0b849b380a50f8a030c41b40a5a15e0f04859407b8b5a1c5c07f8371000200e40ee819100f6187c128824d014a18bc2df85e31f62163442887c106660afc170937101d606bc0bd833d126635e4254939526ce03c444280c3a53619c406140f1a8aa111ca7090a8814b01ec30f80ff014a03c407987171616173c04c8a0505ae034434d817a80f703fc05280f101e61c5c1b88b0b0bca4c2403d85cf010e2b9435640a581e61c5c07f83710322019c99880a504a217940af849c81e703fc1b88b0b0322019c3188637084a03cc052852b09ca1f04086853f11be4bec506410d83224cc407f806705ae05ec0da845301ad03fe01c8b0b03ba0644033815d01fe4cc4052824d021a06342f286290906173a0c6c067032203fc052803903ba0574998824d021a179412888630e2e127207fc71701fe05740ee8039065a17942788863093a21541bb949a81ff057401c8b0b03ba187c14e824d021a0ddc07f86310c521c5c2e740c3855a030a0aec37710c60644033818d036218bc31b87c302ba0e542e6849d04a2215443a85ee836306340d8815d82ba091c2f783d12936351c0ed415d82ba0b5c46f41b190c62c2c0c880670f820e542f1853f05c2283446f833719f506364318b0b0322019c31286270b8a05fc0d986150f82119429f94a107c1057e0338191031a09e404c8fb102be088a0c6c491014a13d467240c3a182364c863403990c60ddc0d887171616064403380c3048a00e419283e1072a173c315834f0f8100e60d880390076037e6438112818706c40ee803906261c5c0c880670bde187c3a083d10152127406f86d301864d440bf818d096902a631785eb0f8100e60c88067007233c411f8377015106c603381b10476089c30d81e2847706c41bb8717161606440338fb111be09ac11d8243048a021419482db08720d3c6c3853e84d7237c7d883770e2e17bc30f83d10bd6127406f86830da609ac1948438844f06c40c8815d06aa0d2c042823b0bde1c64325822686ab05740d8819100ce27544da8085241e4d420d8c35507dd03ae14e83771616064403389ab13aa06c43e180850c6218dc0ae82db01d50f7601887a502250f462f784f10c3d) (ReplayFast.packedGroup 6 0x1cac2c9922685470ae41de808902fa0094136866100064a1c096866b05ae0a8c36c82db1caa190490f42db811205f40128661257a220c23789b91656492a16bd42f07b90ae61de808904da04b433582b9011205f40128661257a220c16a922508de2cac92a42d587ba02240be80250cc20f6c4e487bd0b3d0ae6044817d004a198495e8883123a44ec2378b2b229d0a8e92786411cdd09b6096808900b6078e48e899683bb1984044412da5f20226585808900621afa044c089025a0f7436e817d006207740f181ff27221e8c00b92ae83bb04b40ee8a4283c707743cf83dc827709b413a8084811300c409683dd03ba02248d581e302fa0f6c09d89c9285e290c8d48e312346005c0048a0904ff197408f413b811200c43874089806225e409686dd03ba0a3c289824907ba022416781e300b601e40be803107b62724a17813b054608cc13f91ff23ce391c4178017023d09fe018827f26c50a8e724920911ee40aa13fc1e300f200c409d817d07b6089c9b882ee83bb0774018865b2525077600881e3025a1b740be803103ba269c119847723fe20bc17788b323ce16043cc88bd13ed07760f1805b025a0f740be80310caa077432e8e4b240e4dbc119847704ae4f8c339811883bb00c452293e50eda144c23b881923d104b603c83dd02fa2474018827f077a44a40578b031ef604b4167865b22660a8c7fb84a3058a1da489a86d9051e1aa40ee42a38062247413f817d07ba0ef45818f7b025a196c03c9129015e279c97e852d226a069c35492ed1c22048c00482bf0ed104b603c8031123a44a488b849308de04b4898427f877a0ae413f805b00f20f740be803105aa191436c942f05461dcc02d801700121ef2151d42f1c8e0c0c15142d587ba0b540be803105ae469c3d18581002e20e4723886510c10b5e16a865d07ba05f401891ab0eda1e8c725801d1a761884a1742d587ba05f4018865b0d520c84957427f80b60f740be803105aa485c36c827f059e196c3548249051e485472890310a2623da13fc079006246c413f936f03ce095c3cc920a85ab1c4c01894a6857300c49c842a3802e1ef20f1c031123a078a150c03519150a7680e846f1d510a3641e901a85030be47fc911920d6384ca05913a84ff46c49028e510eda3c5a125c6c325361c7421e412f849604ba12fc7470d6a1e020bcc1b90e15044e32e8df680e700c412f400582261acc039800707ae00140ef817912f109ee18082b0800b1acc08981b9000909ae17e830d0109097e0d4825b8c6e083a0ebc1fd1736075a12cc1c5049f00c4377424d838a1bba124c65b0719091e236875f00723fba0b2c1651b3d09161ee90e6822702fc089424388de246c4d4424180723b1a030c0611371059601c8dd48047008c0b2423f80260e2a11cc06d04fd07160e292ea82f308e40bc40d3876e034a077c93d065d03a607480ee839b00a40e6423d8022250a0a9c3b702a508ee1eb8b3881c315ac070423580da275209ac2d5026a1eea115c00d0805089e02e8954844b05dc72142238a3216e20f4ce7f059e38fa0f1d12d00624d720eeca231c21076e205892083a711840fd86330496224a0e2d2ed0b3a103a0dfc4130e2906e60e881f3051a07c20dac27d0a6207eca8a41b39f7e3c8c3c08e5c83631e0477741af9e7239cc3c08fd0834b0f1c1df825515c9066e29b86b6830b185430892c882fb00c44ee87e882f308f40d2402180420bca0acc78904664b1423c40f3a0e600c483840ed802e002c4c087c90a160522068c443054a02f602086e6804302b401085a5002a37c2051c4231399006600c83fb0179006606f801908ca3a5424080ed0caa05f405192fd056603441d58615099d028e00c865107b22724a5b81c9091a03cc05e87f7044a198403ed3c3297219ac4b5805b0802496200cc65501e601f40518aa5030a0064124817902b1028e07280a312f1064637687d4814705f403e80f30cfe039c36b81b107b2028a0c6c7770415028e1278797069a028a0bec24902df07ec0ed407d8caa01f401c825110aa2e0c0c68ae503f605bc17183b512720d6a0b7c85503f609440b740bd817a114405e80e50969045e00b892881cb0394076c0f303ce0f5c003807500da0d12072c3d700620314228824103ce53440798e9501da00e4003805700da1e8404e81f7022e08b40e886ef029a0dd4072817d0cbe00c40c88e551b5a39741be8e6c832300540188191243251b47914191802a1f9495e87d50f7e1fb49be8f3307be21ea0bec0310dde05340c8801502fa454c91d81e924b106460188e591b6639940228e7e82fb108c3f240e586ea05f432f8e3f01ca3c120bece3701ca3bf208bc655022d03b632a80ed022f0a6498940ed806203cc74a845103ce038c107863707ae4dc40d440e3849e079c10481f303fa0e1205ec0df01da195405e80e30ca20062071c1b3017b195407183d90179038e07681af01da19540c880e301e61c5c0c691a303364792076c03901c619fc32a820b076a0ee41ab8159036a077c0d881bf01da1b7459d87e3065503b6105835702b2195497e83b9076a06c43a881df01e603b418f89af00ea0eac0be8183037215fc08b811d0b56118a0dac0e3036906fe2e689ae836b082c0da81bf0b9a4e420dfc3570efe0e741d081f4836b1a8474a939082b3195497e820b0cfe)) (q (ReplayFast.packedGroup 6 0x82c06682dd01a9033601a865b061e1c14390816f03722d6a04ac0350cb64bf40418039007a00140d381010d2a02541888cfb05ba033204ac025006a020c0d38533007a001401c865b02021a5497e80f9006202542bd8cfb0e721cdc16e80978f420bb40fa4095804a020c01a8ce5034e14cc23f803d000a00e432d81010d2a14e40ce846725fa03e46658189012a025c26f80d30369025e09e81ba812b009401a8ccb04ae00f4002803905961de40188841128e0b741c0822d012a025c3308f8b1ef63e9c7d281771f65025e0128f8f1f9e3efc7bf81771f6d025601280950cc2025c7148e5d1ce2385c0bb8e54812f025c10888390fde4a2c43d86031e35025e3a38eda812b025404b87471da9025e012821110721fbc43d8ee71e123c2c0bb8f16812b009432d94211c4639441128e44810700c401a865b25fa18a4313843f19da03e404183110aea1ce430b814a8107020c01a865b25fa00c43138629087e33b407c8ce5007200f40028cfb05ba02540b68097019a1ce43d48721036a07ba066c705037205ba04bc0310c4e18a421f8ce50c4a0f5404b8457000d025e0128c8300ea098204ac65b25fa03e4314803907aa05a410580e707720c3c3d487350c921b2c0dc8352810700d432d80310c4e18a421f8ce508ce069c3bc8039007a00141ea8695023a039c0b6809d119a0b2c1168095276a1afc04b87ef1072247c109808322f1025e43d92ae806300d432d92fd08c207ec04b8031019a15c421d81850c26181c1c781db01f21ce40978b0f0e0903361f680fd0856196c14b809904f213340ca881f0f8100c601a846103f603f4215865b052e4bfc0188133098e068c06682790d8e07d42f987c1024a0b741354031804a00d407e842b0cb60a5c01c803d000a4b24018857d013209e41e187dd10a2074c2f98121027a0602018c035259203f421584610cb64bf401c803d000a06142b98133006204ec13a82dd0416035606a8cfa826700e419d803501fa104c23081f705ee1e046b24097806a11840fb80fd0856104c32d829700720acc09992c9012e15c40af8d6481d31e0417b409784f211fc4284035812e00e401e80050cb60acc25a86e70776346c5b18273001217f400a8c8b274e00d49b44097812e09cc25a409781be00f49ca8039000a0db404b815913a642d48628177191605cc32f8e0d0012026c00c8d1b01d2440406e8003046611c420341739c0e026c00c8d1b133e43ca0acc0df007a4e5401c8097274e00149b4812d82ee322c31c86e707764f1c119847101360d4204bc025007a439a04ac0250cc2199c988929d132e495c0bb9322810f196c043846110ee1c841328153012a15cc186814a812b1f8423080fd0092196c14b92ff25fa1aa404a81b9012e1f0498380aa812f047404b8850812b233404a8cfa81ef0b4413d40d994da03dc09a87790eea0b4406c820281ef3ff4330865f1fee400c11781ec81b3097412c40d780b63a2a061cae505c5019670880151ef500c606b80d900ca548a012c0c30062037c018802501ee4e92012c031004a0e244bc40f7a6224b6c01283890aa9018620e8b18804b05640ee83dd054a04b41138025007203dc167865b0d52018207bc3db24ee247407b81ff050e4dbc4ef81f307520c3c13e40f78ece0a32044c7210b7501861ed86d90c9e03dc93b891d13ce0a3c1de85250d16177c0698491041a33941d484f504fa4b0c0bd8974804b0224330808903c6018401283dd044e1b6416786a90cb60a3c333851300be05f44f38e6b208a23dc9294025804a09b2030c3db025a49dc177402582b2089c36c83db011204b493b817d004a05cc0e486610e2e01820e4c91d14d1018648e913b00c245320b9c12d0e2e02243308159044e1b641ed812d24ee05f401281731f8e26847db41738112199c330815907b604b493b803102e622242ae924b119e48820acc3dd044e0f6c044812d24ee247424c809d03ce4ad44cb876700be0b52096c089025a52e40e4826707ba0a94044812d123a0ae412486dd0ece0a14004833918b6119c335891d03d23a0473b81591c3d0ae60ff936f03e62e1c591424981120724096828504920ce2114c21f04510a163358308825b0724096801107ba0a1404486a925690a160e48089050a196c4f3866105470a8c2c88ea68547003c0048de0850b07243b3826da56a0222133c1c907ba022432a822707b61b6432781e70ece099c33385a714ca38ea133c0890392002497c42278aaa02220e4c26d0392089c4eb808902fa365448e83db1392198433389971402495a113c08905464ad20e4c2a3011205f41368d95107204b448e8267050a089c330911d08f207248e942278546089c13392ab01110a164bb808884cf02240f182672669078e0f1808884cf022432d82cf02fa09b46ca8839025a24741ed863f067a099c36e84d7051e187429385cb26e206040ce893684cf02240be826d1b2a20e40968479044e19841de9226844f09b40968089266a05f40448025257a220c1ee81e1123a13dc2578997004a4af444180030fd6365445e883908f208cc23882270c7e06b4411884b011a4a4419f84ad0baa0a1413385b5100a210a151c3bd011205f4012826d0cc204b448e82a30cd644ec8a986d90abd0a8e15c83bd011205f4012826d0cc2365441c812d054619142af921f08f2) (q (ReplayFast.packedGroup 6 0x11bc0298015002e3ea484288b726e2063411c84a123fa095c487802b1039014e01291f11e1a0c6c27d85b30a2614549029409240200640e74051804a0044006804d0ece014401c81e1000a199c3308053010a39ac00d807d228a48643ec84671d2a1ef491e407d801a004402687670cce198401c8053010a39ac00d807f001207840028401257a1f243ea87ed0fce34ac28980d100fa024c32c8619039d01f6012804d002200343b3866b0cce198401c80531cd6006c3ea8d2b0f921f9c95e87ed00fe07840028fcd00fa028ca5c40d19f6e3c6c91180a381ba0b844fd4085804a01fc00680390cc2014c008804d0ece028c04280d11cba273c6e440d1804a198420d822b1582090a042c025001a00e43308053009a00440f08005228a08ac70b407f801a00e433080530cce0134008808500fd028e012800d00721984029804d002236b41158f22810b009433086671cd608ac91b407f85664882029c1e1000a2a844f28359056651c201ac03501ae3dea028c03100a2014c330916b001a00c43bc87f680a70024006803122ca1de44be4051801201449d28025001200343bc8775210e25cc0068779026a0024909851503c20014081803101b200443b3803900a6197c78a847b1c9d014e7868e472406016c2ab4051804a00440068767007207840028661262204d43bc807c809b0024018868e80230024006803103fe4dbc1b58053073200440bd88eb05ba056c0428289009a01440b1951d086d0046004807f00224c747864011804a0034004803113be079c198868f002201fc3c780570646078400280930cce15e4900908523fa14549b88fa9276a00743954093804a48dc8ff840124a501fe018800d0012079c198936f04ae015c0f080050cc2197478891ab276a481c119811908ee19cc9f14009801a002446182d104b90026004800d006200e403f81b7067501fe0128009007200340518f231b5a024c3b392ff00ae3adc00b87d50f7e4df4799851300fd028e012800d01261d9c01c803100124bfc02b865d067636bc79381b71d72005c52287bf0a2601fc79f409380720024018854e80b3162400a80171ed1002600681e1000a00c400482b7004a024c00681e1000a040c018800901b20f5c051910f228a385c02c93711efd028e049800d03c2001401880090cbe1974051915d1c3606dc3b6906e814719740128009001a07840028103006203648888093228e386c89f805905663e0a049c00d03c20014081803100120364461400980f200340f080050062002404981ff11564dbc1b581e700820acc12b854d170e0a240288413277e0464370409380620034051800901264672051c02514da04d43ba82d10499024e03c80090126003497f805700621de40db84d51a7e2acc9ee80d10fa2033441c830f0416028c0fd8a0d03e2095c0d6916d0f7e4662068c0252799024e0068031116e024c8ce81b7295e028a049c77501ee028a004c02500f2003497f83d7006200240db929505e21e3c17b805926e2359202cc011001a4bfc02b801501ba033495e80030faa0b943f687d326fa280c4724009854a230c012800d00f24bfc02b80310126082c05183c703f654b445b81c5141a07c417286ef04ae1d1436282bf0e860cf4155884d108a21243fc9275035a01640048e3880b3009495480591cbe39e42358e7480b30ef402c40a3841607840028095038a021416e80d50cb2093a049c00d0062028ca5782b328f20bdc1788093002e127a051c00d25fe00c4051830f00ea03443b3805901de19740708dc881df395c2c4849e81c339544f88df681a30034018844d141e03360f981f703ea095c2f8887d0f0102f650a821481470ef4039409583c200141df825503ad020e04282dd032633ea004c0090fa2005c294405980b21d9c97f8057010607949be87d5002a005c7b1408380b200343b392ff00ae144c28a807f1a86005424f80dd002a488c0518423062a48ac0fb80ee80ff234c17081c502450166012800d0ece00c402c8e531cba371c237865f273239940db8df480b3009400692ff00ae0164001849f0fa648647da8365014607dc077921a80b300940068031002a005c7b281b71fe50036000805926d202f400693950e2e0eea006c0bd012a020c06f80310206018c03f800d019a026c0b28afd1a35003603f800d01a21422066c0df012a01fc03180bd0106040c01c82470136059475e84e70032033468d40bd81be02f4070856e817b037c04a83bd017903e632c81ce81c3020c1de939508de037c02d801115f9033600a82a0812f1b7c36a8c8b020e4d9a04ac0950482197401c8eca812b12d404a939505a2020c36d87ad04364f1c19e81ea812b0094017936705a2020c04a865505b2254c645810728490256168883f004a00bc9b382d10106322c08390e903d60cf43d6944880b302fc06f401f803e44a201ac05f00b200d2041c031130d00d601c8ed4806300c4354865b05ea037a018c03112f200e401e83d526e200d201ec65b007a001429e80e1039d00d601a80310cb64bf401c803d000a03e404a80cd0106332ca96882d087e18c427984ed012e082c0da409790a2332c32d83b50bf6034c067879b0236192435182551199020e01280cd006a196c97e80f9010600c414d87390e6e0eb41da8096819b00d432d92fd007200f4002830f0622) (ReplayFast.packedGroup 6 0xc4466592e903f607f401181430bf6032413e4053801a006c1de805302ee4e42029c01b251100360068030809b4dac33b812a80230f941f38517002100e601881e1000a0a940048039009a014c35481ff06624dbc1b5844500c207e45c3812902ce2d9415c405380124f9a026c00924fd00e6004927f006200e41ea800908c203f40fb8413009a218c755878126e23d52026c03910c6002432e8039006203f4230841303ee0f54029878126e23d4a01cc02500124104004927f00620f5c026806513da00e2032c009002e00547a58f55036e510a01cc02900da01341eb80390012000c3e887eb10720194037807d209a3d549a88eab01ba172203ec65d07ae00e4004935100fa3d4c131808106e617c40d684a9206a1194828407d8cba0024753406fa03e40747a7826326a206b474f406d8012203c3b389b080cb0134018809d002a019401c805f001201bc00c806c80df0ef40e6406d806200e400487d50f7a227c438903b2046415ca3086810cca416c11d905c80cb00e4018809d00be00244c5801920460b1c24f8eb0809b00c4014804d002e01860048061208a3f8c0db93fe80c30024332865d209206dc7f0405380124d3a028c0090e21013601c804d00120f5c93b86ed05660144a31932680a300241eb92770dda00e402682b300a23a8c74f8eb113b60064236829c80a3002401883d724ee1bb401c804d05661f54028805301ca408a029c00926fa127c26e405180120f5c93b86ed00720acc056805100a6127c99340538036002480f827f202d0146004901d093e40d2026c3d724ee002402d934e807300c40f0800500124e1a01ac3bd272900c6000801f8062261c00f80350792009401a8053009a322c1a080510072004c06f80632856381432a803b072211d201ac02500a60134645834100a200e400980df006a381476290eb0cca09c48778d1b097e4e54237849f016a045a01ac053009a322c1a080510072004c06f8517006a367c765831d04e24e5425f8d1a806b00e428b8051009a322c06f829f272a12fc68d803526ce186425a405381be0a94461405181be0a94028844500a501460288053803e00e4009804d19160eec12293c708f211dc28b899a80a3009401c8013009a322c0028051215e42cc44d83c880a3009401c8013009a322c06f8717272a018ca1580531c090136004905301be01349ca824500a201840f282a500820194031939b00323824764803b1a361b048794065800a37fc75d803b1a363db400a884f003242ca030c031130d01461228031001201444c3405386be43ac33290ef016a2974494404d848a00c44c38009003e0134028c51720a5013606f94131a3600c44c3800905f64d9c829803580be004c16287bf12ba005404893f5109a235440388d1055a1bcc473871b070616540ab4031804a01442d6804d272a006c01a90d700624d9c0048fe90a320b1400290ab00ea31c486d82231916122474a8ec108ce016c0078233142e0cf40c18187011e200c08a4051804a01349ca801b006a435c018936700123fa428c82c5000a42ac9a5889d255a225444f8787067a0d043fc881319161bcc46886850b9a1c6c3c186d721bd0136012801b006a435c018936700123fa400290ab0cb601342d687dd269602dc44c846712b101360128031054a006c00280352156018c00493671fd20b1486b85190f56322c00c80f121b601340288ec10c3a11c40c1806d0686346a028c0250cb6019c0c18199032e02dc05080c31199013632d801b000a42ac004822d046623345728ec105c6019c1bc8182806b12d432d82f5006200141528009006a4e542908b63024e06940454035800a4da432d82f5006900e600490528063002482984b50cae037c17a801f0062322c0c59395006b0914163812c8063037c25a801f021200c4340939502ee0912018c65705ea1b9c00581090eb2007c002868b00de0acc15f84bd1a35007e0029368803700d4018801f003619bc00286610cce0fec004904501be25e42d0800b0dd6158c3ea87d10d1e464444483d50cb6280492b801916c64dc492592211a76113c45140358cde0014330866707f61684031805b14224c8a018c0252539007e012929d25b6198433383fb0012411473586a906621a3c02b86ea802300940c7400d83c200142d040098072002400681e1000a014400880af006a0acc00f4011804a0144008804d0ece00e4004805300c23c2c20c83bd23ca00c404f4061877a014402680390022002400681e1000a00c40308da71c860c6c27d85b30a2614547288e4d003203e2030c053002201343b3803100064a1c32e8051001247ac026842300a200e400489a90d7d00c6029865d00a200248f580530cba197c028804d00720044004800d0062082c0308e4b08460054121809d09521612030cda71e2a0054a578e8a80630144018801100120c7c0268039094201946d38f0f00c20054236890f26e23a2a032c0530cba0144018801100120c7c026800d03c20014237807d00ca0034004801100720134018831f00a2014c32f846f0106197403f80151c95020e01088b726e202544878083084652bc727407f8cba0144018801100120c7c026800d00fa094c6e18fab1996108c3d7407da6e2243c2118e4a80a70144018801100120c7c006804d0ece00e40f080051e1a391c89683bd23ce)))) (q (q (ReplayFast.packedGroup 6 0x132417140458ac60bc201dca6d05920b3432a80fe806b4bfc036401f930e00d4000803b1916006401d804500fe00240028001003e006c018800d1fca145c9cd401f8002007a022c009000a020403f80011916214c9b3801b001a011416383971d9102060008c8b003605fc006403b806a0094000807f010200240418e99003600c40068fe5007600bc68d8feb000a018c4b68b15096e147a041c00500c61baca15800c810300142d9800900020a7c08380a729c600e47f293670a26221404b82d3189219c41d782ba80ff00041224005800a01f600d80bf0019001e34084bf039628d404e4005a71e001c0f080050cbe19740f0807d0ac64442002c2370009001e018800703c215b403ed4d3000900f623080fd007a2d040fe842b005a17eca86872105be233413b8179035606142b98144807b021c01e407b88c207f40fd8d79025e224c1184077830a054c0de4071860e0b3415a4005800a454c2b18007221d017600a805c803f007c860406d80360032026c99d113e0132032c25d25460b34134836a80c329b410682cd01110136444804c8017016c005801504c6284c1e785f080bb002c4ce400d81be02a400693a4807f0b341584005800a42c2014c00d0136004e0038029001200c4006802d0072004c01f805f00ba016403080651b5e169c75c899d27ea008c7804065858e0032030c02500ba004c00683d726a23c9a02ec025002600341eb865d00ba4d44791405d807e004c00683d726a21974003805f00520024018800d005a00e46d68eb705464d6c07693f51df900fe009800d07ae00fc32e8053a6a23a4201fc00d07ae4d447494013804a001c014800900620034016803900b6003c01f809d14de014c32e80591f863da47e887d50c024fd412b8f9d002607c2029c025005200fc5378031013a00e4007800700b60024006802d0036263c7df8fc70faa047c0b093f51f763f3c9818b62807f00a40048031001a00b401f8053003a044c02c4053805200fc0208039001e001c02d8079006200343e887d5000620e444487eb27ea014c71d846101fa28041de81f71cfa395c22880b3082606ba029c039001e001c014800d0cba05240408e71046611447344041804a49ba01fc039001e001c02d8029001200c4006802d002a03740668d8d0d861f5417287e70fe64a9c43888e50022005c2a5803f0826103407e84a90bc2095c13181f120fa09bc2de403f804a037400a800f02ba00fc0fb810b08c20f9c27e9078802f037400a840f2592104c254815d10ce1782008c14f119629d401f4007801a0f5c003802500720024018800d005a014c0148017029e002c00881e1000a278c14c82a900ae26043ea87c9101a22243f3804103ee1c540588413081a103c07e84a90a96232c09b82e505ce07d45a18d79074201740878d8b12b60d8c1e6858b0476116c03093d9257e11249fa85af1966071a02ec4e100720b0c15389c5138e19cc14886af0381010602b80390052005c0058011006207840028009001a00b402989e303e207cc2a682e50e0a239414988b080530024018800d005a0a940ff833126de0dac2228b651ada07e2008c00d00620a940088017066201c402040178062078400294688023009401881e1000a00341eb9277271600240168053007200a400b814f0022015c02e92e900c212fc2629441164e13a42a585610c8618c4a5d84a708be221c2a085ad08260684032813703e6229c4044065804a152c172872f0e5a04e44058847112e234415582bf0e1a14048a440618062078400290468023014c00b803900620784002800d07ae49dc9c5800f0faa21c403081f703e6118417288cb0a96103ca20841300220ada030c02500a6005c01c803103c2001400683d724ee4e2c00787d511122604953802900121c54209840d081e03f4a5d84a90a960a049ec8a371046259406d8349224d014e01881e1000a294a016cbc125662d042c7402388c2004e07e81f7037d003601881e1000a168401289790062003402b83310072006c004806300be016c69d86bf10c6029493b87170d1e0c7c2a282190f66479c2118912801b25e4018801b00ca4acc0ff92af00a600e403085170026008c1f483e700620194665825702520034389801b14663494694841f084201b444c8895113e49d440087d5042a0054016833d1f5204440c3823480db00e428b801b188213f42e98076804700c40328ccb04ae4acc0ff81fd0622014c01c80610a2e004c006801b001221ac438886d24ea201c953821509fa0d042a58147029a16a401192b1128e52ca032c01b00ca1fa4029803900c2145c009800d0062006c522895b00f6005c4c08d251a520b04161823f14264a9c20f84210bae13f43de824b0aa20cfc2db876109f6070a032c75d00620784002800903fe0cc49b7836b05fe4a8c060854d0511018601285ec80a7009400d929f0d1e00861ea9371007200c435480530eba002c36b80611a760084036806505ca239415f8b5b03ee00c432d86a900362334106822d0d7e097c957406580621b5c030806503e901be1b7823080db009401880530dae0184032830f0f4e166c1ab83a480cb009436b865b07aa039c3548065061e034c3d380cf07261cec3a68911087e320c0d386fd0efd01960f080050a9a196c390827d036a0f1c2dd40618d52078400280092566) (q (ReplayFast.packedGroup 6 0xa653387811e41009e18b80271d5e36cc46882af1099009e3c08823104237a200fc02525fe196c03d807503020e1c304401187460602003cd3f00da001c23081f701fa104c431801f00221e047744011800a007c036801110c6098c97f805708c207dc07e8413096e4eb400a80dd0176057200fc0110cb650bc9ed401187aa4d44778806d08c207dc07e84130cb650bc3c08e2c800f001423081f701fa104c97f865b285e01ac27181311a7e001c00f823300223bc200fc1b11c55004600282330095001e0028007123e20cc3f393db02ba012a003cef104be38b2001c06d000a009400f8045011600ac0018007010a00240088a6d0ac61434183815500be083c5bb8205009e00946d58f231d6a009c5224011804a007c022808b0056000c00380850012004404e8029003a00546fa8e5d06220872014c005004a017c172874b00523a94804878d170500a61728025000a017c3a593cd000a00943e8884d11a223943de82bf170605d2008c025003e0114045802b000600a400383d726a23c92001c005004a00a400380850012016c02080031f8240fc06e923508461f2c84983112485000e01280030012001c81e80110ac6410a008c02500724022001c005004a002404280070082027406e801500b601e417280030dca14742a2820707f600440128563060e2664107863701f624bc0a788c6800700140128085000e010404e80dd00b6000c183802f212a48e421187ca8007001400480850e96001c020809d0006037402d83fb002300948c284230f9603cc188918c8007001401280dd002a195402d82e50f7a239400182bf0fa60044063820903b207dc1b28201247100a60128005000e02140148051007608cc23b874724dd01460128dc708463efa01dc085000e00a416380251b56108c7914029804a001c00480850e9600a4028803b0e2e4f82028c025010a001c004874b005201441eb846d06ce4d446d54051804a0f5c9a88e8e8077001c01283d726a23c62014c005004a016c08c8029046611dc1f286b110d61fb44fe808c800f001c28680168053156400240179aca004c69f400b80723d32003c017000e0c0401d4007800a005c02f83d705ca0024042874b00324d44003851700a20164340807500161b0401482f6801700140058e6b1ce2098c2e0400b800a017c00a87bd24ae002c79b405980a2005c003851707ae4d4400c82e5001202143a5937d000a145c409805d265a396c0f28db480a3005c0038009010a0142003c3d726a20024042874b0072376474e8005002a0064809805f28c6401c03a900f04c6001a028c74b122e50b4002401787ae4d4400b404f8e2e013a00bc009010a1d2c029801700a20bdc2b1809280a324340024017800a009402f874b00b200543ea8003257a1efc44f87d30fea00e400b854b00a213f401789bd151901660028de11bc61af46f240538676004c2b193ac809f158c1838072805701f4045801f001202140f981fd005601b40fa83b1073e2d0a021c0251cca0334795402b80da007c022808b03e6002403881f7011e02140fa825700b2025c021802b0a2e00e2015c005004a1d2c7df8f511f82371c7b2802b28163a3c38b804e808700940298fbf1ea2371c0218f6480a7001404b83d70e96014c6db8dcb01224d4441c831880a70f5c04f8fc71ea600ac029409f807219740218f68812f00946df8f4d1f1a3e3ca658f5c80b30014012801f03ea095c1fd8045011607cc004807103ee023c042874b00be01645598097133a1f2443887e7013e02940508517230a03cc9ea8e268143403474e8dd920161c5c5539006813f0014022801f001202143a5899d10e2227c045807114ee027a02cc1f3001207dc0428059019a028202cc025000a0214004874b011e07cc05181f700b207d412b80971cbe08cc0504059800a4df44ce851b0cba0162051c0050012021404781f30e9607d412b805f014e025405281f70143028405140a7804a007400a84330a2e37d2051c00500be1d2c051819126b600546ce40a5800a009406682331cbe145c6f140a3804a21c43a580a5014e028c2118eb5129e3a5a053c0251b364fd46d540a5804a3a9c9fa8f228147502c01c40a1810a1c5c0098072813f0014012805f230a1b047134097800a00943a5805f012a084400e8015086620e40488df480e30214038809700d901c6004808503e607f403683b100e2085a04bc50d0ac62a8c06680730e2e0cea04acaf10009023ea98807d011e0214004801b001a07d45a1839f0762025414c871704a22e0c1a2807305161bfc36780ce812b01f401281f516860e7c6bc854d29a2025c30c820f0c5e189c04a409780fa00940fa8b43073e35e42a681a91ae618a404ac19f09bd023e0048085011e01b403e802503ea2d0c10d83a102a606a456583b104b5023e03e808f027d024e00993dc811f00141da81f3013a017c32a8009010a1d2c04782e303be08b4049806d03ea038c12b821110721f4400e8ab500b1024e04283b50c921954069806d077a0a641a28d7314f5023e32486df00da195414c827b03a2255a015c005023208f401586008117026c036408980723a72042c00900ca230c036408380ca2b6c17182ea80cb08840324081852a07e45564045808a007a032ca6d03fe0192022c045010101c61a3807081031b8401482f080ff) (ReplayFast.packedGroup 5 0x6c006800b005e00f4007401180fa001c00d800d03ea218c00581510a61002e00480070016004c5368065002e00440fa8007007e005c3908a6d02762524286801d002a101200bc007056229b4a8a81ef0f4200dc1c982bc80270fb403e86a9000e002c00b81f303fa00440fa8015003a2d0c2fd83d30a35002e01a8067001500465a08c7f034d002e003865b00164ba40ff80810105002e1f6800a801f00a48ce400b800e006c00681f301fa07dc209800b0ac6004c286400b800a01f400381f504ae0064005801104521f34151865f00720b1418b800f017a0d0400f8db4802301f400381f504ae07cc0fe8019012a08b4466854d05c5002e0088007003600340f980fd082607dc00c802300421e0400540218022006400d800d0046022200fc0d31685006602b803480230f544f68025002214bc02a82a30cbe0c5c2b1802d00421f32008c07d004a001c32d801125d200640d2801f19ca2144209882d0a2625a463f843f0286051c0f981f50b1e152c0fb80c90d864a9c27e8ff30086197c0d9401f804a004400f81a712d217ac013401f80fa004432d8019034a4ba4003882d02d6050c0fa82170192153200cc0070032038c00f848f092a009c0d3882d087d009e01280070cb6281c9a685430506168c0a3401f804a05c442840198cb62334572801906f601fa00cc65b15ca001c03488cd0e7a011c0a386110032075424a848f0132166414140118cb6009c4668ae5003e0ed403783790021007e32d8ae5119a007c1714027800e08b443f8094803f158ca3c401187aa4dc432d801b001a03f44c18077085a004400f400787aa4dc432d806d285e03f4230841303ee001c2b183010a1a0184009c0e900a5001e0368007004e004c014d2ff00ae196ca17803928f2008c17b402780da11840fd80fd00920c34135802708c207f407e842b085a196ca178087041a05ec1bc80ab092e00ca013c00500da196c01e80070622005c97f805708c207dc07e8413285e0b94014802700560afc466822d0f9e01d41a0803b1cfe1e047a2403b800a00ec3c08f471e76276478f403b8cbe39b2015c039043e239400a86791cd900a6086806c804f0014004806d0cb6001c188801725fe015c23081f701fa104ca1782e5004e08b446682bf0052197c18b88e5002a36cc1198e768053001415188e5005200541198dac804f01f4012800500121874036865b007a001c188801725fe015c23081f701fa10ac216841300f650bc17280750bfe02643ee818102824b2425480270cbe0a8c3e78341005200ac00a88e5058a00e2015c00511de276453340299e5e1e0473440278052009c73b87811e79))) (q (ReplayFast.packedGroup 2 0x4f1c05983ba8023218c001400f8002000c00382448017000c25a800780da002c01e802f001e01f40058011119a0b7c00381f502a2545439083a101fa10ac32d807b07aa1b3c59c873b019e15c424287030dfe1f74428877f020a1a2a008c00b11a6001c00d800d03ea004409d837f002602e4367819a8027) (q (ReplayFast.packedGroup 1 0x3404d80050016006c00680cb0db600040088003000e002432d80f501d6003c1de939500c60f5468d8985009a2674a4992bd1916222441c87ed018a) (ReplayFast.packedGroup 0 0x6001c01893a70036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37431 : (runProg 6 (evenMask 217) (s37431,get4 s37431 0) p37431).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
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
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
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
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 58] [15] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [63] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6657 := (m.poolC false [51, 54] [15] 0 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6659 := (m.poolC false [51, 54] [63] 0 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h57 h66 h67 h73 h77 h82 h116 h119
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u13 := (R u77 Z618 77)
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s37431 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3412,Z7235,(R u1 Z4 1)⟩,⟨Z1021,Z5137,(R Z7784 u116 116),Z1021⟩,⟨(R u51 Z1775 51),Z6102,(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u48 Z2408 48),Z6807,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z262,Z3661,Z7360,Z262⟩,⟨(R Z1200 u119 119),Z5430,(R Z1200 u119 119),(R Z1200 u119 119)⟩,⟨Z1953,Z6402,Z1953,Z1953⟩,⟨(R u113 Z2713 113),Z6883,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z405,Z3884,Z7625,Z405⟩,⟨Z1397,Z5658,Z1397,Z1397⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6542,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2987,(R Z6997 u119 119),Z2987,Z2987⟩⟩,⟨⟨(R u77 (R Z667 u73 73) 77),Z4875,(R Z7708 u119 119),(R u77 (R Z667 u73 73) 77)⟩,⟨Z1570,Z5923,Z1570,Z1570⟩,⟨Z2240,(R Z6668 u116 116),Z2240,Z2240⟩,⟨Z3155,Z7113,Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3456,Z7254,(R u1 Z101 1)⟩,⟨Z1078,Z5221,(R (R Z7804 u116 116) u119 119),Z1078⟩,⟨Z1833,(R Z6154 u119 119),Z1833,Z1833⟩,⟨(R u48 Z2469 48),Z6829,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨Z293,Z3708,(R Z7387 u116 116),Z293⟩,⟨(R u96 Z1244 96),Z5520,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1973,(R Z6436 u119 119),Z1973,Z1973⟩,⟨Z2780,Z6908,Z2780,Z2780⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z4732,(R Z7648 u119 119),(R (R Z507 u66 66) u73 73)⟩,⟨(R u32 Z1426 32),Z5724,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2159,Z6574,Z2159,Z2159⟩,⟨(R u51 Z3017 51),Z7014,(R u51 Z3017 51),(R u51 Z3017 51)⟩⟩,⟨⟨Z724,Z4915,Z7731,Z724⟩,⟨(R u96 Z1607 96),Z5992,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2280 112),Z6719,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3222,Z7135,Z3222,Z3222⟩⟩⟩,⟨⟨⟨Z164,Z3533,(R Z7274 u119 119),Z164⟩,⟨(R u82 Z1128 82),Z5286,Z7824,(R u82 Z1128 82)⟩,⟨(R Z1870 u116 116),Z6204,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u112 Z2487 112),Z6847,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z329,Z3823,Z7583,Z329⟩,⟨Z1310,Z5562,Z1310,Z1310⟩,⟨Z2010,(R Z6472 u116 116),Z2010,Z2010⟩,⟨Z2862,Z6962,Z2862,Z2862⟩⟩,⟨⟨Z557,Z4767,Z7664,Z557⟩,⟨Z1484,Z5788,Z1484,Z1484⟩,⟨Z2184,Z6602,Z2184,Z2184⟩,⟨Z3067,(R Z7032 u119 119),Z3067,Z3067⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4992,Z7749,(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1649 96),Z6026,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2332,Z6738,Z2332,Z2332⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7153,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3617,Z7325,(R u1 Z207 1)⟩,⟨Z1163,Z5372,(R Z7844 u119 119),Z1163⟩,⟨Z1920,Z6246,Z1920,Z1920⟩,⟨(R u51 (R u49 Z2578 49) 51),(R Z6865 u119 119),(R u51 (R u49 Z2578 49) 51),(R u51 (R u49 Z2578 49) 51)⟩⟩,⟨⟨Z357,Z3862,Z7605,Z357⟩,⟨(R u82 Z1353 82),Z5583,(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨(R u48 Z2048 48),Z6508,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 Z2939 113),Z6980,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z605,Z4814,Z7686,Z605⟩,⟨Z1514,Z5859,Z1514,Z1514⟩,⟨Z2223,Z6636,Z2223,Z2223⟩,⟨Z3121,Z7059,Z3121,Z3121⟩⟩,⟨⟨Z936,Z5064,Z7766,Z936⟩,⟨Z1730,Z6072,Z1730,Z1730⟩,⟨(R u48 Z2364 48),(R Z6758 u116 116),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3339,(R Z7182 u116 116),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3422,Z7241,(R u1 Z36 1)⟩,⟨(R Z1040 u116 116),Z5157,Z7788,(R Z1040 u116 116)⟩,⟨Z1796,Z6118,Z1796,Z1796⟩,⟨(R u112 Z2430 112),Z6813,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z267,Z3670,Z7368,Z267⟩,⟨(R u32 Z1215 32),Z5464,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1957,Z6410,Z1957,Z1957⟩,⟨(R u113 Z2726 113),Z6891,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z472,Z4384,Z7630,Z472⟩,⟨Z1401,Z5671,Z1401,Z1401⟩,⟨Z2130,Z6550,Z2130,Z2130⟩,⟨Z2994,Z7001,Z2994,Z2994⟩⟩,⟨⟨Z689,Z4886,(R Z7714 u119 119),Z689⟩,⟨(R u32 Z1579 32),Z5954,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2248 48),Z6680,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3163,Z7118,Z3163,Z3163⟩⟩⟩,⟨⟨⟨Z141,Z3500,(R Z7259 u116 116),Z141⟩,⟨(R Z1093 u81 81),Z5230,(R Z7808 u119 119),(R Z1093 u81 81)⟩,⟨Z1844,Z6162,Z1844,Z1844⟩,⟨(R u112 Z2474 112),(R Z6833 u116 116),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨(R Z298 u66 66),Z3735,Z7568,(R Z298 u66 66)⟩,⟨(R (R Z1275 u9 9) u17 17),Z5528,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z1977,Z6446,Z1977,Z1977⟩,⟨Z2784,Z6912,Z2784,Z2784⟩⟩,⟨⟨Z512,Z4739,Z7652,Z512⟩,⟨(R u96 Z1440 96),Z5748,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2169,(R Z6579 u116 116),Z2169,Z2169⟩,⟨Z3028,Z7019,Z3028,Z3028⟩⟩,⟨⟨(R Z747 u13 13),Z4927,Z7736,(R Z747 u13 13)⟩,⟨(R u32 Z1629 32),Z6002,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2287 112),Z6723,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3256,(R Z7139 u116 116),Z3256,Z3256⟩⟩⟩,⟨⟨⟨Z186,Z3557,(R Z7281 u116 116),Z186⟩,⟨(R u82 Z1134 82),Z5298,Z7831,(R u82 Z1134 82)⟩,⟨(R (R Z1894 u33 33) u53 53),(R Z6212 u116 116),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u113 Z2515 113),Z6851,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z340,Z3829,Z7590,Z340⟩,⟨(R u82 Z1335 82),Z5569,(R u82 Z1335 82),(R u82 Z1335 82)⟩,⟨(R Z2024 u119 119),Z6482,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R (R Z2888 u116 116) u119 119),Z6966,(R (R Z2888 u116 116) u119 119),(R (R Z2888 u116 116) u119 119)⟩⟩,⟨⟨(R Z563 u67 67),Z4775,Z7670,(R Z563 u67 67)⟩,⟨Z1499,Z5801,Z1499,Z1499⟩,⟨Z2188,Z6610,Z2188,Z2188⟩,⟨Z3077,Z7036,Z3077,Z3077⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5015,Z7753,(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1653 96),Z6036,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u77 Z2339 77),(R Z6742 u116 116),(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨Z3319,(R (R Z7159 u116 116) u119 119),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3632,Z7333,(R u65 Z226 65)⟩,⟨Z1175,Z5393,(R Z7851 u119 119),Z1175⟩,⟨Z1925,Z6261,Z1925,Z1925⟩,⟨(R u51 (R u49 Z2588 49) 51),(R Z6869 u116 116),(R u51 (R u49 Z2588 49) 51),(R u51 (R u49 Z2588 49) 51)⟩⟩,⟨⟨Z375,Z3869,Z7613,Z375⟩,⟨Z1369,Z5592,Z1369,Z1369⟩,⟨(R u112 Z2064 112),Z6516,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2959,Z6984,Z2959,Z2959⟩⟩,⟨⟨Z616,Z4821,Z7690,Z616⟩,⟨(R u32 Z1533 32),Z5864,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2227,Z6644,Z2227,Z2227⟩,⟨Z3133,(R Z7064 u119 119),Z3133,Z3133⟩⟩,⟨⟨(R u51 Z956 51),Z5072,Z7771,(R u51 Z956 51)⟩,⟨(R (R Z1737 u33 33) u50 50),(R Z6080 u116 116),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2378 112),Z6762,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3359,Z7218,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3433,Z7245,(R u1 Z42 1)⟩,⟨(R (R Z1065 u17 17) u53 53),Z5171,(R Z7793 u119 119),(R (R Z1065 u17 17) u53 53)⟩,⟨(R (R Z1817 u67 67) u115 115),Z6126,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 Z2434 112),Z6820,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z276,Z3680,(R Z7377 u116 116),Z276⟩,⟨(R u32 Z1221 32),Z5484,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1963,Z6420,Z1963,Z1963⟩,⟨Z2749,(R Z6895 u116 116),Z2749,Z2749⟩⟩,⟨⟨(R Z481 u9 9),Z4560,(R Z7639 u119 119),(R Z481 u9 9)⟩,⟨Z1406,Z5693,Z1406,Z1406⟩,⟨(R Z2135 u73 73),Z6558,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z2998,(R Z7005 u119 119),Z2998,Z2998⟩⟩,⟨⟨(R u77 Z702 77),Z4897,(R (R Z7719 u116 116) u119 119),(R u77 Z702 77)⟩,⟨(R u96 Z1599 96),Z5962,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2259 48),(R Z6696 u119 119),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3184,Z7123,Z3184,Z3184⟩⟩⟩,⟨⟨⟨Z154,Z3517,Z7264,Z154⟩,⟨Z1103,Z5241,(R Z7814 u119 119),Z1103⟩,⟨Z1851,Z6182,Z1851,Z1851⟩,⟨(R u112 Z2478 112),Z6839,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z309,Z3760,(R Z7572 u116 116),Z309⟩,⟨Z1281,Z5536,Z1281,Z1281⟩,⟨Z1990,Z6454,Z1990,Z1990⟩,⟨(R u51 Z2794 51),Z6916,(R u51 Z2794 51),(R u51 Z2794 51)⟩⟩,⟨⟨Z522,Z4745,(R Z7656 u119 119),Z522⟩,⟨(R u96 Z1450 96),Z5752,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2176,(R Z6586 u119 119),Z2176,Z2176⟩,⟨Z3044,(R (R Z7023 u116 116) u119 119),Z3044,Z3044⟩⟩,⟨⟨(R u77 Z762 77),Z4951,Z7740,(R u77 Z762 77)⟩,⟨(R u32 Z1640 32),Z6010,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨Z2307,Z6728,Z2307,Z2307⟩,⟨(R Z3262 u119 119),Z7143,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3564,Z7286,(R (R Z190 u66 66) u67 67)⟩,⟨(R u82 Z1140 82),Z5332,(R Z7836 u116 116),(R u82 Z1140 82)⟩,⟨Z1901,(R Z6220 u119 119),Z1901,Z1901⟩,⟨(R u113 Z2553 113),Z6855,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z347 u67 67),Z3842,Z7595,(R Z347 u67 67)⟩,⟨(R u82 Z1341 82),Z5575,(R u82 Z1341 82),(R u82 Z1341 82)⟩,⟨(R u48 Z2032 48),Z6490,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u113 Z2924 113),Z6971,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z568,Z4783,(R Z7675 u116 116),Z568⟩,⟨(R u77 Z1504 77),Z5832,(R u77 Z1504 77),(R u77 Z1504 77)⟩,⟨Z2202,Z6620,Z2202,Z2202⟩,⟨(R Z3100 u116 116),Z7046,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u82 Z920 82),Z5031,(R Z7757 u116 116),(R u82 Z920 82)⟩,⟨(R u96 Z1657 96),Z6054,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2349 48),Z6746,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3325,(R Z7163 u119 119),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3641,Z7344,(R u65 Z233 65)⟩,⟨Z1186,Z5411,Z1186,Z1186⟩,⟨Z1934,(R Z6272 u116 116),Z1934,Z1934⟩,⟨(R u51 Z2633 51),(R Z6873 u116 116),(R u51 Z2633 51),(R u51 Z2633 51)⟩⟩,⟨⟨Z382,Z3874,Z7617,Z382⟩,⟨Z1376,Z5624,Z1376,Z1376⟩,⟨(R u112 Z2071 112),Z6524,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z6988 u119 119),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R u77 Z648 77),Z4844,Z7694,(R u77 Z648 77)⟩,⟨(R u96 Z1547 96),Z5868,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2232,Z6652,Z2232,Z2232⟩,⟨Z3140,Z7100,Z3140,Z3140⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5094,(R Z7776 u116 116),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1759,(R Z6088 u119 119),Z1759,Z1759⟩,⟨(R u112 Z2388 112),Z6770,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3382,(R Z7223 u119 119),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3451,Z7250,(R u1 Z91 1)⟩,⟨Z1071,Z5192,(R Z7797 u116 116),Z1071⟩,⟨Z1821,Z6142,Z1821,Z1821⟩,⟨(R u48 Z2457 48),Z6824,(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z283,Z3701,Z7382,Z283⟩,⟨(R u96 Z1236 96),Z5508,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1969,(R Z6428 u116 116),Z1969,Z1969⟩,⟨(R (R Z2757 u50 50) u53 53),Z6904,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z498,Z4652,Z7644,Z498⟩,⟨Z1411,Z5706,Z1411,Z1411⟩,⟨Z2146,Z6566,Z2146,Z2146⟩,⟨Z3006,Z7009,Z3006,Z3006⟩⟩,⟨⟨(R u77 Z706 77),Z4903,Z7724,(R u77 Z706 77)⟩,⟨(R u96 Z1603 96),Z5982,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2273 112),Z6713,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3206,Z7130,Z3206,Z3206⟩⟩⟩,⟨⟨⟨Z160,Z3524,Z7269,Z160⟩,⟨(R u82 Z1122 82),Z5269,(R Z7820 u116 116),(R u82 Z1122 82)⟩,⟨Z1866,Z6196,Z1866,Z1866⟩,⟨(R u112 Z2482 112),Z6843,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z321,Z3810,Z7576,Z321⟩,⟨(R (R Z1304 u73 73) u81 81),Z5547,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨Z1996,Z6464,Z1996,Z1996⟩,⟨(R u51 Z2805 51),(R Z6928 u119 119),(R u51 Z2805 51),(R u51 Z2805 51)⟩⟩,⟨⟨(R Z536 u9 9),Z4758,Z7660,(R Z536 u9 9)⟩,⟨(R u96 Z1457 96),Z5767,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2180,Z6594,Z2180,Z2180⟩,⟨(R Z3050 u115 115),(R Z7027 u119 119),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R u77 Z766 77),Z4971,Z7745,(R u77 Z766 77)⟩,⟨(R u96 Z1645 96),Z6018,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2326,Z6732,Z2326,Z2326⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7147,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3613,Z7290,(R u1 Z195 1)⟩,⟨Z1149,Z5368,(R Z7840 u116 116),Z1149⟩,⟨Z1912,Z6230,Z1912,Z1912⟩,⟨(R u113 (R u82 Z2557 82) 113),Z6861,(R u113 (R u82 Z2557 82) 113),(R u113 (R u82 Z2557 82) 113)⟩⟩,⟨⟨(R Z352 u67 67),Z3854,(R Z7599 u116 116),(R Z352 u67 67)⟩,⟨(R u82 Z1348 82),Z5579,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R u48 Z2041 48),Z6498,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u113 Z2933 113),Z6975,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z591,Z4804,Z7680,Z591⟩,⟨(R u77 Z1509 77),Z5849,(R u77 Z1509 77),(R u77 Z1509 77)⟩,⟨Z2208,Z6628,Z2208,Z2208⟩,⟨Z3105,Z7051,Z3105,Z3105⟩⟩,⟨⟨(R u82 (R Z931 u81 81) 82),Z5055,Z7761,(R u82 (R Z931 u81 81) 82)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6062,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2359 48),Z6753,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3331,(R Z7169 u119 119),Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z247,Z3654,Z7355,Z247⟩,⟨(R Z1196 u119 119),Z5422,(R Z1196 u119 119),(R Z1196 u119 119)⟩,⟨Z1944,Z6286,Z1944,Z1944⟩,⟨Z2646,Z6877,Z2646,Z2646⟩⟩,⟨⟨Z400,Z3878,(R Z7621 u116 116),Z400⟩,⟨Z1388,Z5646,Z1388,Z1388⟩,⟨Z2084,Z6534,Z2084,Z2084⟩,⟨Z2979,Z6993,Z2979,Z2979⟩⟩,⟨⟨(R u77 Z659 77),Z4859,(R Z7701 u119 119),(R u77 Z659 77)⟩,⟨(R u96 Z1557 96),Z5875,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2236,(R (R Z6659 u116 116) u119 119),Z2236,Z2236⟩,⟨Z3151,Z7108,Z3151,Z3151⟩⟩,⟨⟨(R Z1015 u18 18),Z5110,Z7780,(R Z1015 u18 18)⟩,⟨(R Z1763 u66 66),Z6094,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u48 Z2403 48),(R Z6775 u119 119),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3394,Z7230,Z3394,Z3394⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z3415,Z7236,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z1023,Z5139,(R Z7785 u116 116),Z1023⟩,⟨(R u51 Z1782 51),Z6104,(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u48 Z2410 48),Z6808,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨Z263,Z3665,Z7362,Z263⟩,⟨(R u32 Z1203 32),Z5436,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1954,Z6404,Z1954,Z1954⟩,⟨(R u113 Z2714 113),Z6884,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z459,Z3885,(R Z7627 u119 119),Z459⟩,⟨Z1398,Z5661,Z1398,Z1398⟩,⟨Z2110,Z6544,Z2110,Z2110⟩,⟨Z2988,Z6998,Z2988,Z2988⟩⟩,⟨⟨(R u77 (R Z669 u73 73) 77),Z4877,Z7709,(R u77 (R Z669 u73 73) 77)⟩,⟨(R u32 Z1573 32),Z5926,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2241,(R Z6672 u116 116),Z2241,Z2241⟩,⟨Z3156,(R Z7114 u119 119),Z3156,Z3156⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3460,Z7256,(R u1 Z102 1)⟩,⟨Z1082,Z5223,(R Z7805 u116 116),Z1082⟩,⟨Z1834,(R Z6156 u119 119),Z1834,Z1834⟩,⟨(R u48 Z2471 48),Z6830,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨(R Z294 u66 66),Z3710,(R Z7392 u119 119),(R Z294 u66 66)⟩,⟨(R u96 Z1245 96),Z5522,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z1974,Z6440,Z1974,Z1974⟩,⟨Z2781,Z6909,Z2781,Z2781⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4733,Z7649,(R (R Z509 u66 66) u73 73)⟩,⟨(R u32 Z1430 32),Z5743,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2162,Z6576,Z2162,Z2162⟩,⟨Z3018,(R Z7016 u116 116),Z3018,Z3018⟩⟩,⟨⟨Z742,Z4916,Z7733,Z742⟩,⟨(R u96 Z1608 96),Z5994,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2281 112),Z6720,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3236,Z7136,Z3236,Z3236⟩⟩⟩,⟨⟨⟨Z165,Z3538,Z7276,Z165⟩,⟨Z1129,Z5287,Z7825,Z1129⟩,⟨Z1871,Z6206,Z1871,Z1871⟩,⟨(R u113 Z2507 113),Z6848,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z334,Z3826,(R Z7584 u119 119),Z334⟩,⟨Z1313,Z5563,Z1313,Z1313⟩,⟨Z2014,Z6474,Z2014,Z2014⟩,⟨Z2864,Z6963,Z2864,Z2864⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4769,Z7665,(R (R Z559 u67 67) u73 73)⟩,⟨(R Z1490 u13 13),Z5792,(R Z1490 u13 13),(R Z1490 u13 13)⟩,⟨Z2185,Z6604,Z2185,Z2185⟩,⟨Z3073,(R Z7033 u119 119),Z3073,Z3073⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5001,(R Z7750 u119 119),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1650 96),Z6030,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u77 Z2334 77),Z6739,(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7154 u119 119),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3618,(R Z7326 u116 116),(R u1 Z213 1)⟩,⟨Z1164,Z5374,(R Z7845 u119 119),Z1164⟩,⟨Z1922,Z6250,Z1922,Z1922⟩,⟨(R u51 (R u49 Z2579 49) 51),Z6866,(R u51 (R u49 Z2579 49) 51),(R u51 (R u49 Z2579 49) 51)⟩⟩,⟨⟨Z359,Z3863,(R Z7606 u116 116),Z359⟩,⟨Z1356,Z5584,Z1356,Z1356⟩,⟨(R u48 Z2050 48),(R Z6510 u116 116),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2942,Z6981,Z2942,Z2942⟩⟩,⟨⟨Z606,Z4816,Z7687,Z606⟩,⟨(R u32 Z1522 32),Z5861,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2224,(R Z6638 u119 119),Z2224,Z2224⟩,⟨(R (R Z3127 u53 53) u57 57),Z7060,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z941,Z5065,Z7767,Z941⟩,⟨(R (R Z1733 u33 33) u50 50),Z6074,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2375 112),Z6759,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3341,(R Z7184 u119 119),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3424,(R Z7242 u116 116),(R u1 Z37 1)⟩,⟨Z1042,Z5158,Z7790,Z1042⟩,⟨(R Z1812 u115 115),Z6120,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u112 Z2431 112),(R Z6814 u119 119),(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z269,Z3672,Z7369,Z269⟩,⟨(R u32 Z1216 32),Z5473,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1958,Z6412,Z1958,Z1958⟩,⟨(R Z2731 u119 119),Z6892,(R Z2731 u119 119),(R Z2731 u119 119)⟩⟩,⟨⟨Z475,Z4392,Z7635,Z475⟩,⟨Z1402,Z5679,Z1402,Z1402⟩,⟨(R Z2131 u73 73),Z6552,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨Z2995,Z7002,Z2995,Z2995⟩⟩,⟨⟨(R Z694 u13 13),Z4889,Z7715,(R Z694 u13 13)⟩,⟨(R u32 Z1580 32),Z5956,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2253 48),Z6684,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3165,Z7119,Z3165,Z3165⟩⟩⟩,⟨⟨⟨Z148,Z3505,Z7260,Z148⟩,⟨(R Z1094 u81 81),Z5231,Z7809,(R Z1094 u81 81)⟩,⟨Z1845,Z6164,Z1845,Z1845⟩,⟨(R u112 Z2475 112),Z6834,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨(R Z299 u66 66),Z3756,Z7569,(R Z299 u66 66)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5529,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z1981,Z6448,Z1981,Z1981⟩,⟨Z2785,(R Z6913 u119 119),Z2785,Z2785⟩⟩,⟨⟨Z517,Z4742,Z7653,Z517⟩,⟨(R u96 Z1444 96),Z5749,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2170,(R Z6580 u116 116),Z2170,Z2170⟩,⟨Z3032,Z7020,Z3032,Z3032⟩⟩,⟨⟨(R Z748 u13 13),Z4929,(R Z7737 u119 119),(R Z748 u13 13)⟩,⟨(R u32 Z1632 32),Z6004,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2292,Z6724,Z2292,Z2292⟩,⟨(R Z3259 u119 119),Z7140,(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩⟩,⟨⟨⟨Z187,Z3559,(R Z7282 u116 116),Z187⟩,⟨Z1137,Z5309,(R (R Z7833 u116 116) u119 119),Z1137⟩,⟨(R (R Z1896 u33 33) u53 53),Z6214,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u113 Z2516 113),(R Z6852 u119 119),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z341,Z3830,(R Z7591 u116 116),Z341⟩,⟨Z1336,Z5570,Z1336,Z1336⟩,⟨Z2025,Z6484,Z2025,Z2025⟩,⟨(R (R Z2891 u116 116) u119 119),(R Z6967 u119 119),(R (R Z2891 u116 116) u119 119),(R (R Z2891 u116 116) u119 119)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4776,Z7671,(R (R Z564 u67 67) u73 73)⟩,⟨(R u77 Z1500 77),Z5813,(R u77 Z1500 77),(R u77 Z1500 77)⟩,⟨Z2189,(R Z6614 u119 119),Z2189,Z2189⟩,⟨Z3078,Z7037,Z3078,Z3078⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5022,(R Z7754 u116 116),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1654 96),Z6040,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u77 Z2340 77),Z6743,(R u77 Z2340 77),(R u77 Z2340 77)⟩,⟨Z3321,(R Z7160 u116 116),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3635,Z7335,(R u65 Z227 65)⟩,⟨Z1177,Z5394,Z7852,Z1177⟩,⟨Z1929,Z6262,Z1929,Z1929⟩,⟨(R u51 (R u49 Z2589 49) 51),(R (R Z6870 u116 116) u119 119),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩⟩,⟨⟨Z378,Z3870,(R Z7614 u119 119),Z378⟩,⟨Z1371,Z5597,Z1371,Z1371⟩,⟨(R u112 Z2065 112),(R Z6518 u119 119),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2962,Z6985,Z2962,Z2962⟩⟩,⟨⟨Z617,Z4822,(R Z7691 u116 116),Z617⟩,⟨(R u32 Z1534 32),Z5865,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2229,Z6646,Z2229,Z2229⟩,⟨Z3135,Z7066,Z3135,Z3135⟩⟩,⟨⟨(R Z957 u17 17),Z5087,(R Z7772 u119 119),(R Z957 u17 17)⟩,⟨Z1749,Z6082,Z1749,Z1749⟩,⟨(R u112 Z2385 112),Z6766,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3372,Z7220,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3434,Z7247,(R u1 Z44 1)⟩,⟨(R (R Z1067 u17 17) u53 53),Z5178,Z7794,(R (R Z1067 u17 17) u53 53)⟩,⟨Z1818,Z6130,Z1818,Z1818⟩,⟨(R u112 Z2435 112),Z6821,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z277,Z3684,Z7378,Z277⟩,⟨(R u96 Z1229 96),Z5487,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1966,Z6422,Z1966,Z1966⟩,⟨Z2750,(R Z6897 u119 119),Z2750,Z2750⟩⟩,⟨⟨(R Z483 u9 9),Z4564,Z7640,(R Z483 u9 9)⟩,⟨Z1407,Z5697,Z1407,Z1407⟩,⟨Z2136,Z6560,Z2136,Z2136⟩,⟨Z2999,Z7006,Z2999,Z2999⟩⟩,⟨⟨(R u77 Z703 77),Z4900,(R Z7721 u116 116),(R u77 Z703 77)⟩,⟨(R u96 Z1600 96),Z5964,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2260 48),(R Z6700 u119 119),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3189,(R Z7124 u119 119),Z3189,Z3189⟩⟩⟩,⟨⟨⟨Z156,Z3519,(R Z7266 u116 116),Z156⟩,⟨Z1105,Z5248,Z7816,Z1105⟩,⟨Z1853,Z6186,Z1853,Z1853⟩,⟨(R u112 Z2479 112),Z6840,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z310,Z3761,Z7573,Z310⟩,⟨Z1287,Z5538,Z1287,Z1287⟩,⟨Z1991,Z6455,Z1991,Z1991⟩,⟨Z2795,Z6922,Z2795,Z2795⟩⟩,⟨⟨Z531,Z4746,Z7657,Z531⟩,⟨(R u96 Z1451 96),Z5760,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2177,(R Z6588 u119 119),Z2177,Z2177⟩,⟨(R Z3046 u115 115),(R Z7024 u116 116),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R u77 Z763 77),Z4953,Z7741,(R u77 Z763 77)⟩,⟨(R u32 Z1642 32),Z6012,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2312,Z6729,Z2312,Z2312⟩,⟨Z3264,Z7144,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3566,(R Z7287 u119 119),(R (R Z191 u66 66) u67 67)⟩,⟨Z1141,Z5339,(R (R Z7837 u116 116) u119 119),Z1141⟩,⟨Z1905,Z6224,Z1905,Z1905⟩,⟨(R u113 Z2554 113),Z6856,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z348 u67 67),Z3847,Z7596,(R Z348 u67 67)⟩,⟨(R u82 Z1342 82),Z5576,(R u82 Z1342 82),(R u82 Z1342 82)⟩,⟨(R u48 Z2035 48),Z6492,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u113 Z2927 113),Z6972,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z569,Z4798,(R Z7676 u116 116),Z569⟩,⟨Z1505,Z5834,Z1505,Z1505⟩,⟨Z2203,Z6622,Z2203,Z2203⟩,⟨Z3101,(R Z7047 u116 116),Z3101,Z3101⟩⟩,⟨⟨(R u82 Z922 82),Z5041,(R Z7758 u116 116),(R u82 Z922 82)⟩,⟨(R u96 Z1658 96),Z6056,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2350 48),Z6748,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3326,Z7165,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z237 65) 77),Z3651,Z7346,(R u77 (R u65 Z237 65) 77)⟩,⟨Z1188,Z5414,Z1188,Z1188⟩,⟨Z1937,(R Z6278 u119 119),Z1937,Z1937⟩,⟨(R u51 Z2634 51),(R Z6874 u119 119),(R u51 Z2634 51),(R u51 Z2634 51)⟩⟩,⟨⟨Z383,Z3875,(R Z7618 u116 116),Z383⟩,⟨Z1378,Z5638,Z1378,Z1378⟩,⟨(R u112 Z2073 112),Z6526,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z2970 u50 50) u57 57),Z6989,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R u77 Z652 77),Z4848,Z7696,(R u77 Z652 77)⟩,⟨(R u96 Z1548 96),Z5870,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2233,(R Z6656 u116 116),Z2233,Z2233⟩,⟨Z3141,(R Z7101 u116 116),Z3141,Z3141⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5101,Z7777,(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R Z1760 u66 66),Z6090,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u112 Z2389 112),Z6771,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3384,Z7224,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3452,(R Z7251 u116 116),(R u1 Z92 1)⟩,⟨Z1072,Z5213,Z7798,Z1072⟩,⟨Z1822,(R Z6146 u116 116),Z1822,Z1822⟩,⟨(R u48 Z2461 48),(R Z6825 u119 119),(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z287,Z3703,(R Z7383 u116 116),Z287⟩,⟨(R u96 Z1238 96),Z5514,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1970,Z6430,Z1970,Z1970⟩,⟨(R (R Z2759 u50 50) u53 53),Z6905,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z501,Z4692,Z7645,Z501⟩,⟨(R u32 Z1414 32),Z5707,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2153,Z6568,Z2153,Z2153⟩,⟨(R u51 Z3008 51),(R Z7010 u116 116),(R u51 Z3008 51),(R u51 Z3008 51)⟩⟩,⟨⟨(R u77 Z707 77),Z4906,(R Z7727 u119 119),(R u77 Z707 77)⟩,⟨(R u96 Z1604 96),Z5984,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2274 112),Z6714,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3207,(R Z7131 u116 116),Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z161,Z3525,Z7271,Z161⟩,⟨Z1124,Z5271,(R Z7821 u116 116),Z1124⟩,⟨(R Z1867 u116 116),Z6198,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u112 Z2483 112),(R Z6844 u119 119),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z323,Z3813,Z7577,Z323⟩,⟨(R (R Z1305 u73 73) u81 81),Z5550,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨Z1998,Z6466,Z1998,Z1998⟩,⟨Z2807,Z6959,Z2807,Z2807⟩⟩,⟨⟨Z544,Z4760,(R Z7661 u116 116),Z544⟩,⟨(R u96 Z1458 96),Z5778,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2181,Z6596,Z2181,Z2181⟩,⟨(R Z3051 u115 115),Z7028,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z768,Z4978,Z7746,Z768⟩,⟨(R u96 Z1646 96),Z6020,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2327,Z6735,Z2327,Z2327⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7148 u119 119),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3614,Z7291,(R u1 Z200 1)⟩,⟨Z1160,Z5369,(R Z7841 u116 116),Z1160⟩,⟨Z1913,Z6232,Z1913,Z1913⟩,⟨(R u113 (R u82 Z2558 82) 113),Z6862,(R u113 (R u82 Z2558 82) 113),(R u113 (R u82 Z2558 82) 113)⟩⟩,⟨⟨Z353,Z3859,Z7600,Z353⟩,⟨Z1349,Z5580,Z1349,Z1349⟩,⟨(R u48 Z2044 48),Z6502,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 Z2934 113),(R Z6976 u116 116),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z593,Z4805,(R Z7682 u119 119),Z593⟩,⟨Z1510,Z5851,Z1510,Z1510⟩,⟨Z2209,(R Z6630 u116 116),Z2209,Z2209⟩,⟨Z3108,Z7055,Z3108,Z3108⟩⟩,⟨⟨(R u82 (R (R Z932 u66 66) u81 81) 82),Z5056,(R Z7763 u119 119),(R u82 (R (R Z932 u66 66) u81 81) 82)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6064,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2360 48),Z6754,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3333,Z7170,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z258,Z3656,(R Z7356 u116 116),Z258⟩,⟨(R Z1197 u119 119),Z5423,(R Z1197 u119 119),(R Z1197 u119 119)⟩,⟨Z1948,Z6288,Z1948,Z1948⟩,⟨Z2647,(R Z6879 u119 119),Z2647,Z2647⟩⟩,⟨⟨Z401,Z3879,(R Z7622 u116 116),Z401⟩,⟨Z1389,Z5649,Z1389,Z1389⟩,⟨(R (R Z2105 u9 9) u33 33),Z6536,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2982,Z6994,Z2982,Z2982⟩⟩,⟨⟨(R u77 Z664 77),Z4860,Z7702,(R u77 Z664 77)⟩,⟨(R u96 Z1558 96),Z5879,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2237,(R (R Z6660 u116 116) u119 119),Z2237,Z2237⟩,⟨Z3152,Z7109,Z3152,Z3152⟩⟩,⟨⟨(R u82 Z1016 82),Z5114,Z7781,(R u82 Z1016 82)⟩,⟨Z1765,Z6096,Z1765,Z1765⟩,⟨(R u48 Z2405 48),Z6777,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3395,Z7231,Z3395,Z3395⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z3417,Z7238,(R u65 Z30 65)⟩,⟨(R u82 Z1027 82),Z5147,(R Z7786 u116 116),(R u82 Z1027 82)⟩,⟨(R u51 Z1785 51),Z6106,(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R u112 Z2428 112),Z6811,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z265,Z3666,(R Z7364 u116 116),Z265⟩,⟨(R u32 Z1209 32),Z5453,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1955,Z6406,Z1955,Z1955⟩,⟨(R u113 Z2724 113),Z6888,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z470,Z4020,(R Z7628 u119 119),Z470⟩,⟨Z1399,Z5662,Z1399,Z1399⟩,⟨Z2112,(R Z6546 u116 116),Z2112,Z2112⟩,⟨Z2991,Z6999,Z2991,Z2991⟩⟩,⟨⟨(R u77 (R Z670 u73 73) 77),Z4878,(R Z7712 u116 116),(R u77 (R Z670 u73 73) 77)⟩,⟨(R u32 Z1575 32),(R Z5930 u116 116),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2243 48),(R Z6674 u119 119),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3157,Z7115,Z3157,Z3157⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3462,Z7257,(R u1 Z103 1)⟩,⟨(R Z1089 u81 81),Z5225,(R Z7806 u116 116),(R Z1089 u81 81)⟩,⟨Z1839,Z6158,Z1839,Z1839⟩,⟨(R u112 Z2472 112),Z6831,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨(R Z295 u66 66),Z3716,(R Z7393 u119 119),(R Z295 u66 66)⟩,⟨Z1254,Z5524,Z1254,Z1254⟩,⟨Z1975,Z6442,Z1975,Z1975⟩,⟨Z2782,Z6910,Z2782,Z2782⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4734,Z7650,(R (R Z510 u66 66) u73 73)⟩,⟨(R u32 Z1431 32),Z5744,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2164,(R Z6577 u116 116),Z2164,Z2164⟩,⟨(R u51 Z3019 51),Z7017,(R u51 Z3019 51),(R u51 Z3019 51)⟩⟩,⟨⟨(R Z745 u13 13),Z4920,Z7734,(R Z745 u13 13)⟩,⟨Z1624,Z5996,Z1624,Z1624⟩,⟨(R u112 Z2285 112),Z6721,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3249,Z7137,Z3249,Z3249⟩⟩⟩,⟨⟨⟨Z184,Z3553,(R (R Z7279 u116 116) u119 119),Z184⟩,⟨Z1131,Z5291,(R Z7828 u119 119),Z1131⟩,⟨Z1873,Z6208,Z1873,Z1873⟩,⟨(R u113 Z2508 113),Z6849,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z335,Z3827,Z7586,Z335⟩,⟨Z1317,Z5564,Z1317,Z1317⟩,⟨Z2016,(R Z6478 u119 119),Z2016,Z2016⟩,⟨Z2865,Z6964,Z2865,Z2865⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4772,(R Z7667 u116 116),(R (R Z560 u67 67) u73 73)⟩,⟨Z1497,Z5794,Z1497,Z1497⟩,⟨Z2186,(R Z6606 u116 116),Z2186,Z2186⟩,⟨Z3074,Z7034,Z3074,Z3074⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5008,Z7751,(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1651 96),Z6032,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u77 Z2337 77),Z6740,(R u77 Z2337 77),(R u77 Z2337 77)⟩,⟨Z3317,Z7156,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3619,(R Z7328 u119 119),(R u65 Z221 65)⟩,⟨Z1167,Z5381,(R Z7849 u119 119),Z1167⟩,⟨Z1923,Z6252,Z1923,Z1923⟩,⟨(R u51 (R u49 Z2586 49) 51),Z6867,(R u51 (R u49 Z2586 49) 51),(R u51 (R u49 Z2586 49) 51)⟩⟩,⟨⟨Z360,Z3866,(R Z7608 u119 119),Z360⟩,⟨Z1360,Z5585,Z1360,Z1360⟩,⟨(R u112 Z2058 112),(R Z6512 u116 116),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2946,Z6982,Z2946,Z2946⟩⟩,⟨⟨Z612,Z4817,Z7688,Z612⟩,⟨(R u32 Z1523 32),Z5862,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2225,(R Z6640 u119 119),Z2225,Z2225⟩,⟨(R (R Z3130 u53 53) u57 57),Z7061,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R u51 Z954 51),Z5067,Z7769,(R u51 Z954 51)⟩,⟨(R (R Z1735 u33 33) u50 50),Z6076,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2376 112),(R Z6760 u119 119),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3351,Z7216,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3427,Z7243,(R u1 Z39 1)⟩,⟨(R Z1063 u17 17),Z5164,(R Z7791 u119 119),(R Z1063 u17 17)⟩,⟨(R (R Z1814 u67 67) u115 115),Z6122,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2432 112),Z6816,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z270,Z3675,(R Z7371 u116 116),Z270⟩,⟨(R u32 Z1218 32),Z5480,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1960,Z6414,Z1960,Z1960⟩,⟨Z2734,Z6893,Z2734,Z2734⟩⟩,⟨⟨Z478,Z4512,Z7636,Z478⟩,⟨Z1403,Z5686,Z1403,Z1403⟩,⟨(R Z2133 u73 73),(R Z6554 u119 119),(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨Z2996,(R Z7003 u116 116),Z2996,Z2996⟩⟩,⟨⟨(R Z695 u13 13),Z4895,Z7716,(R Z695 u13 13)⟩,⟨(R u32 Z1581 32),Z5958,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2254 48),(R Z6692 u119 119),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3167,Z7121,Z3167,Z3167⟩⟩⟩,⟨⟨⟨Z150,Z3510,(R Z7261 u119 119),Z150⟩,⟨Z1095,Z5234,(R Z7812 u119 119),Z1095⟩,⟨Z1846,Z6166,Z1846,Z1846⟩,⟨(R u112 Z2476 112),(R Z6835 u119 119),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z300,Z3758,Z7570,Z300⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5530,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z1988,Z6450,Z1988,Z1988⟩,⟨Z2786,Z6914,Z2786,Z2786⟩⟩,⟨⟨Z518,Z4743,(R Z7654 u116 116),Z518⟩,⟨(R u96 Z1445 96),Z5750,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2171,Z6582,Z2171,Z2171⟩,⟨Z3035,Z7021,Z3035,Z3035⟩⟩,⟨⟨Z749,Z4931,Z7738,Z749⟩,⟨(R u32 Z1633 32),(R Z6006 u116 116),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2295,(R Z6725 u116 116),Z2295,Z2295⟩,⟨Z3260,(R Z7141 u119 119),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3560,(R Z7283 u119 119),(R (R Z188 u66 66) u67 67)⟩,⟨(R u82 Z1138 82),Z5311,(R Z7834 u116 116),(R u82 Z1138 82)⟩,⟨(R (R Z1897 u33 33) u53 53),Z6216,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u113 Z2518 113),Z6853,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z342,Z3831,(R Z7593 u119 119),Z342⟩,⟨(R u82 Z1338 82),Z5571,(R u82 Z1338 82),(R u82 Z1338 82)⟩,⟨(R Z2027 u119 119),Z6486,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R Z2892 u116 116),Z6968,(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨Z565,Z4778,(R Z7673 u116 116),Z565⟩,⟨(R u77 Z1502 77),Z5815,(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨Z2193,(R Z6616 u119 119),Z2193,Z2193⟩,⟨Z3081,Z7042,Z3081,Z3081⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5028,(R (R Z7755 u116 116) u119 119),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1655 96),Z6050,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u77 Z2341 77),(R Z6744 u119 119),(R u77 Z2341 77),(R u77 Z2341 77)⟩,⟨Z3322,(R Z7161 u116 116),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z231 65) 77),Z3637,(R Z7337 u116 116),(R u77 (R u65 Z231 65) 77)⟩,⟨Z1180,Z5402,Z1180,Z1180⟩,⟨Z1930,Z6268,Z1930,Z1930⟩,⟨(R u51 (R u49 Z2590 49) 51),(R Z6871 u116 116),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩⟩,⟨⟨Z379,Z3871,Z7615,Z379⟩,⟨Z1374,Z5601,Z1374,Z1374⟩,⟨(R u112 Z2067 112),(R Z6520 u119 119),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2965,(R Z6986 u116 116),Z2965,Z2965⟩⟩,⟨⟨(R u77 Z646 77),Z4825,Z7692,(R u77 Z646 77)⟩,⟨(R u32 Z1535 32),Z5866,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2230,Z6648,Z2230,Z2230⟩,⟨Z3137,Z7095,Z3137,Z3137⟩⟩,⟨⟨Z967,Z5089,Z7773,Z967⟩,⟨Z1750,Z6084,Z1750,Z1750⟩,⟨(R u112 Z2386 112),Z6768,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3375,(R Z7221 u116 116),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3436,Z7248,(R u1 Z89 1)⟩,⟨(R (R Z1068 u17 17) u53 53),Z5189,Z7795,(R (R Z1068 u17 17) u53 53)⟩,⟨Z1819,Z6134,Z1819,Z1819⟩,⟨(R u112 Z2436 112),Z6822,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z281,Z3697,Z7380,Z281⟩,⟨(R u96 Z1232 96),Z5494,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1967,Z6424,Z1967,Z1967⟩,⟨Z2754,Z6898,Z2754,Z2754⟩⟩,⟨⟨(R Z484 u9 9),Z4576,Z7642,(R Z484 u9 9)⟩,⟨Z1408,Z5700,Z1408,Z1408⟩,⟨Z2144,Z6562,Z2144,Z2144⟩,⟨(R u51 Z3004 51),Z7007,(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨(R u77 Z704 77),Z4901,(R Z7722 u116 116),(R u77 Z704 77)⟩,⟨(R u96 Z1601 96),Z5966,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2261 48),Z6708,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3192,Z7128,Z3192,Z3192⟩⟩⟩,⟨⟨⟨Z158,Z3521,Z7267,Z158⟩,⟨(R Z1116 u18 18),Z5252,(R Z7818 u116 116),(R Z1116 u18 18)⟩,⟨Z1859,Z6190,Z1859,Z1859⟩,⟨(R u112 Z2480 112),Z6841,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z319,Z3763,(R Z7574 u119 119),Z319⟩,⟨(R (R Z1301 u73 73) u81 81),Z5541,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z1992,Z6458,Z1992,Z1992⟩,⟨Z2796,Z6925,Z2796,Z2796⟩⟩,⟨⟨(R Z533 u9 9),Z4751,Z7658,(R Z533 u9 9)⟩,⟨(R u96 Z1452 96),Z5764,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2178,Z6590,Z2178,Z2178⟩,⟨(R Z3047 u115 115),(R Z7025 u116 116),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R u77 Z764 77),Z4957,(R Z7742 u116 116),(R u77 Z764 77)⟩,⟨(R u96 Z1643 96),(R Z6014 u119 119),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R Z2318 u13 13),Z6730,(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7145,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3572,(R Z7288 u119 119),(R Z192 u67 67)⟩,⟨Z1145,Z5362,(R (R Z7838 u116 116) u119 119),Z1145⟩,⟨Z1906,Z6226,Z1906,Z1906⟩,⟨(R u113 (R u82 Z2555 82) 113),(R Z6857 u116 116),(R u113 (R u82 Z2555 82) 113),(R u113 (R u82 Z2555 82) 113)⟩⟩,⟨⟨(R Z349 u67 67),Z3848,Z7597,(R Z349 u67 67)⟩,⟨Z1343,Z5577,Z1343,Z1343⟩,⟨(R u48 Z2038 48),Z6494,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 Z2928 113),Z6973,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z588,Z4799,(R Z7677 u116 116),Z588⟩,⟨(R u77 Z1506 77),Z5836,(R u77 Z1506 77),(R u77 Z1506 77)⟩,⟨Z2204,Z6624,Z2204,Z2204⟩,⟨(R Z3103 u116 116),(R Z7049 u119 119),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨(R u82 Z927 82),Z5042,(R Z7759 u119 119),(R u82 Z927 82)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6058,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2351 48),Z6751,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3327,(R Z7167 u119 119),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z238 65) 77),Z3652,(R Z7347 u116 116),(R u77 (R u65 Z238 65) 77)⟩,⟨Z1191,Z5416,Z1191,Z1191⟩,⟨Z1942,(R Z6280 u119 119),Z1942,Z1942⟩,⟨(R u51 Z2637 51),Z6875,(R u51 Z2637 51),(R u51 Z2637 51)⟩⟩,⟨⟨Z386,Z3876,(R (R Z7619 u116 116) u119 119),Z386⟩,⟨Z1380,Z5644,Z1380,Z1380⟩,⟨(R u112 Z2074 112),Z6528,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z2971 u50 50) u57 57),Z6991,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R u77 Z653 77),Z4850,Z7698,(R u77 Z653 77)⟩,⟨(R u96 Z1549 96),Z5871,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2234,(R (R Z6657 u116 116) u119 119),Z2234,Z2234⟩,⟨Z3145,(R Z7103 u119 119),Z3145,Z3145⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5106,(R Z7778 u119 119),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R Z1761 u66 66),Z6092,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨Z2401,Z6772,Z2401,Z2401⟩,⟨Z3385,Z7228,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3454,Z7252,(R u1 Z99 1)⟩,⟨Z1076,Z5214,Z7800,Z1076⟩,⟨Z1828,(R Z6148 u116 116),Z1828,Z1828⟩,⟨(R u48 Z2462 48),Z6826,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z288,Z3704,(R (R Z7384 u116 116) u119 119),Z288⟩,⟨(R u96 Z1241 96),Z5518,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1971,Z6432,Z1971,Z1971⟩,⟨Z2764,Z6906,Z2764,Z2764⟩⟩,⟨⟨Z504,Z4720,(R Z7646 u116 116),Z504⟩,⟨(R u32 Z1419 32),Z5713,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2156,Z6569,Z2156,Z2156⟩,⟨Z3009,(R Z7012 u119 119),Z3009,Z3009⟩⟩,⟨⟨Z715,Z4909,(R Z7728 u119 119),Z715⟩,⟨(R u96 Z1605 96),Z5986,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2275 112),Z6715,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3208,(R Z7133 u119 119),Z3208,Z3208⟩⟩⟩,⟨⟨⟨Z162,Z3528,(R Z7272 u116 116),Z162⟩,⟨(R u82 Z1126 82),Z5277,(R Z7822 u116 116),(R u82 Z1126 82)⟩,⟨(R Z1868 u116 116),Z6200,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u112 Z2484 112),Z6845,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z326,Z3816,Z7578,Z326⟩,⟨(R (R Z1306 u73 73) u81 81),Z5558,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨Z2002,Z6468,Z2002,Z2002⟩,⟨Z2841,Z6960,Z2841,Z2841⟩⟩,⟨⟨Z545,Z4762,Z7662,Z545⟩,⟨Z1466,Z5785,Z1466,Z1466⟩,⟨Z2182,Z6598,Z2182,Z2182⟩,⟨Z3054,Z7029,Z3054,Z3054⟩⟩,⟨⟨Z775,Z4979,Z7747,Z775⟩,⟨(R u96 Z1647 96),Z6022,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u77 Z2328 77),Z6736,(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7149,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3615,Z7292,(R u1 Z201 1)⟩,⟨Z1161,Z5370,(R Z7842 u116 116),Z1161⟩,⟨Z1918,Z6242,Z1918,Z1918⟩,⟨(R u51 (R u49 Z2576 49) 51),(R Z6863 u116 116),(R u51 (R u49 Z2576 49) 51),(R u51 (R u49 Z2576 49) 51)⟩⟩,⟨⟨Z354,Z3860,(R Z7601 u119 119),Z354⟩,⟨(R u82 Z1350 82),Z5581,(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨(R u48 Z2045 48),Z6504,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u113 Z2936 113),(R Z6978 u119 119),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z594,Z4807,(R Z7683 u119 119),Z594⟩,⟨(R u77 Z1511 77),Z5852,(R u77 Z1511 77),(R u77 Z1511 77)⟩,⟨Z2214,(R Z6632 u116 116),Z2214,Z2214⟩,⟨Z3109,Z7057,Z3109,Z3109⟩⟩,⟨⟨(R u82 (R (R Z933 u66 66) u81 81) 82),Z5058,(R Z7764 u119 119),(R u82 (R (R Z933 u66 66) u81 81) 82)⟩,⟨Z1712,Z6066,Z1712,Z1712⟩,⟨(R u48 Z2362 48),Z6755,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3335,Z7171,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z260,Z3658,(R Z7358 u119 119),Z260⟩,⟨(R Z1198 u119 119),Z5427,(R Z1198 u119 119),(R Z1198 u119 119)⟩,⟨Z1950,Z6290,Z1950,Z1950⟩,⟨Z2648,(R Z6880 u119 119),Z2648,Z2648⟩⟩,⟨⟨Z403,Z3880,(R Z7623 u119 119),Z403⟩,⟨Z1394,Z5651,Z1394,Z1394⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6538,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2984,(R Z6995 u116 116),Z2984,Z2984⟩⟩,⟨⟨(R u77 (R Z665 u73 73) 77),Z4868,Z7705,(R u77 (R Z665 u73 73) 77)⟩,⟨(R u96 Z1559 96),Z5883,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2238,(R Z6664 u116 116),Z2238,Z2238⟩,⟨Z3153,Z7110,Z3153,Z3153⟩⟩,⟨⟨(R u82 Z1017 82),Z5132,(R Z7782 u116 116),(R u82 Z1017 82)⟩,⟨Z1770,Z6098,Z1770,Z1770⟩,⟨(R u48 Z2406 48),Z6778,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3397,(R Z7232 u116 116),Z3397,Z3397⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),Z3420,Z7240,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81)⟩,⟨(R u82 Z1029 82),Z5148,(R Z7787 u119 119),(R u82 Z1029 82)⟩,⟨(R Z1787 u33 33),Z6108,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u112 Z2429 112),(R Z6812 u116 116),(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z266,Z3668,(R Z7366 u119 119),Z266⟩,⟨(R u32 Z1210 32),Z5455,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1956,Z6408,Z1956,Z1956⟩,⟨(R u113 Z2725 113),Z6889,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z471,Z4224,(R Z7629 u119 119),Z471⟩,⟨Z1400,Z5666,Z1400,Z1400⟩,⟨Z2121,(R Z6548 u116 116),Z2121,Z2121⟩,⟨Z2993,Z7000,Z2993,Z2993⟩⟩,⟨⟨Z671,Z4882,Z7713,Z671⟩,⟨(R u32 Z1578 32),(R Z5938 u119 119),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2247 48),(R Z6676 u119 119),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3158,Z7117,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3465,Z7258,(R u1 Z104 1)⟩,⟨(R Z1091 u81 81),Z5227,(R Z7807 u116 116),(R Z1091 u81 81)⟩,⟨Z1843,Z6160,Z1843,Z1843⟩,⟨(R u112 Z2473 112),Z6832,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨(R Z296 u66 66),Z3721,Z7396,(R Z296 u66 66)⟩,⟨Z1255,Z5526,Z1255,Z1255⟩,⟨Z1976,Z6444,Z1976,Z1976⟩,⟨Z2783,(R Z6911 u116 116),Z2783,Z2783⟩⟩,⟨⟨(R Z511 u66 66),Z4736,Z7651,(R Z511 u66 66)⟩,⟨(R u32 Z1432 32),Z5745,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2167,(R Z6578 u116 116),Z2167,Z2167⟩,⟨Z3026,(R Z7018 u119 119),Z3026,Z3026⟩⟩,⟨⟨(R Z746 u13 13),Z4924,(R Z7735 u116 116),(R Z746 u13 13)⟩,⟨(R u32 Z1628 32),Z5998,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2286 112),Z6722,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3250,Z7138,Z3250,Z3250⟩⟩⟩,⟨⟨⟨Z185,Z3555,(R Z7280 u116 116),Z185⟩,⟨(R u82 Z1133 82),Z5297,(R Z7829 u119 119),(R u82 Z1133 82)⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z6210 u116 116),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u113 Z2509 113),(R Z6850 u116 116),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z336,Z3828,Z7587,Z336⟩,⟨(R Z1333 u18 18),Z5565,(R Z1333 u18 18),(R Z1333 u18 18)⟩,⟨Z2021,(R Z6480 u119 119),Z2021,Z2021⟩,⟨Z2866,(R Z6965 u116 116),Z2866,Z2866⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4774,(R Z7669 u119 119),(R (R Z562 u67 67) u73 73)⟩,⟨(R u77 Z1498 77),Z5795,(R u77 Z1498 77),(R u77 Z1498 77)⟩,⟨Z2187,(R Z6608 u116 116),Z2187,Z2187⟩,⟨Z3075,Z7035,Z3075,Z3075⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5011,Z7752,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1652 96),Z6034,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2338,Z6741,Z2338,Z2338⟩,⟨Z3318,(R Z7158 u116 116),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z225 65) 77),Z3620,Z7330,(R u77 (R u65 Z225 65) 77)⟩,⟨Z1173,Z5389,(R Z7850 u119 119),Z1173⟩,⟨Z1924,Z6258,Z1924,Z1924⟩,⟨(R u51 (R u49 Z2587 49) 51),Z6868,(R u51 (R u49 Z2587 49) 51),(R u51 (R u49 Z2587 49) 51)⟩⟩,⟨⟨Z366,Z3868,(R Z7612 u116 116),Z366⟩,⟨Z1363,Z5586,Z1363,Z1363⟩,⟨(R u112 Z2061 112),Z6514,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2958,Z6983,Z2958,Z2958⟩⟩,⟨⟨Z614,Z4818,Z7689,Z614⟩,⟨(R u32 Z1532 32),Z5863,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2226,Z6642,Z2226,Z2226⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7062 u116 116),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R u51 Z955 51),Z5068,(R Z7770 u116 116),(R u51 Z955 51)⟩,⟨(R (R Z1736 u33 33) u50 50),(R Z6078 u116 116),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2377 112),Z6761,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3352,Z7217,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3432,(R Z7244 u119 119),(R u1 Z40 1)⟩,⟨(R (R Z1064 u17 17) u53 53),Z5166,(R Z7792 u119 119),(R (R Z1064 u17 17) u53 53)⟩,⟨(R (R Z1815 u67 67) u115 115),Z6124,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2433 112),Z6819,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z272,Z3677,Z7372,Z272⟩,⟨(R u32 Z1219 32),Z5482,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1962,Z6418,Z1962,Z1962⟩,⟨Z2748,Z6894,Z2748,Z2748⟩⟩,⟨⟨(R Z480 u9 9),Z4556,(R Z7637 u116 116),(R Z480 u9 9)⟩,⟨Z1404,Z5692,Z1404,Z1404⟩,⟨(R Z2134 u73 73),(R Z6556 u119 119),(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨Z2997,Z7004,Z2997,Z2997⟩⟩,⟨⟨Z697,Z4896,(R Z7718 u116 116),Z697⟩,⟨(R u32 Z1582 32),Z5960,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2255 48),(R Z6694 u119 119),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3182,(R Z7122 u116 116),Z3182,Z3182⟩⟩⟩,⟨⟨⟨Z152,Z3512,Z7262,Z152⟩,⟨Z1098,Z5235,(R Z7813 u119 119),Z1098⟩,⟨Z1848,Z6170,Z1848,Z1848⟩,⟨(R u112 Z2477 112),Z6836,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z308,Z3759,Z7571,Z308⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5531,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z1989,Z6452,Z1989,Z1989⟩,⟨(R u51 Z2792 51),Z6915,(R u51 Z2792 51),(R u51 Z2792 51)⟩⟩,⟨⟨Z519,Z4744,Z7655,Z519⟩,⟨(R u96 Z1446 96),Z5751,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2172,Z6584,Z2172,Z2172⟩,⟨Z3041,(R Z7022 u116 116),Z3041,Z3041⟩⟩,⟨⟨(R u77 Z761 77),Z4932,Z7739,(R u77 Z761 77)⟩,⟨(R u32 Z1636 32),(R Z6008 u116 116),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2306,(R Z6727 u119 119),Z2306,Z2306⟩,⟨(R Z3261 u119 119),Z7142,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3561,Z7284,(R (R Z189 u66 66) u67 67)⟩,⟨(R u82 Z1139 82),Z5312,(R Z7835 u116 116),(R u82 Z1139 82)⟩,⟨Z1899,(R Z6218 u119 119),Z1899,Z1899⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u115 115),Z6854,(R (R u113 (R Z2521 u81 81) 113) u115 115),(R (R u113 (R Z2521 u81 81) 113) u115 115)⟩⟩,⟨⟨Z346,Z3832,Z7594,Z346⟩,⟨Z1340,Z5574,Z1340,Z1340⟩,⟨(R Z2028 u119 119),Z6488,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R u113 Z2921 113),Z6969,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z567,Z4779,(R (R Z7674 u116 116) u119 119),Z567⟩,⟨Z1503,Z5816,Z1503,Z1503⟩,⟨Z2201,Z6618,Z2201,Z2201⟩,⟨Z3082,Z7043,Z3082,Z3082⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5030,(R Z7756 u116 116),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1656 96),Z6052,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2342,Z6745,Z2342,Z2342⟩,⟨Z3323,(R Z7162 u116 116),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3639,(R Z7339 u119 119),(R u65 Z232 65)⟩,⟨Z1185,Z5410,Z1185,Z1185⟩,⟨Z1931,(R Z6270 u116 116),Z1931,Z1931⟩,⟨(R u51 (R u49 Z2591 49) 51),(R Z6872 u116 116),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩⟩,⟨⟨Z380,Z3872,Z7616,Z380⟩,⟨Z1375,Z5618,Z1375,Z1375⟩,⟨(R u112 Z2070 112),Z6522,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z2967 u50 50) u57 57),Z6987,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R u77 Z647 77),Z4843,(R Z7693 u119 119),(R u77 Z647 77)⟩,⟨(R u96 Z1546 96),Z5867,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2231,Z6650,Z2231,Z2231⟩,⟨Z3139,Z7099,Z3139,Z3139⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5092,Z7774,(R (R Z984 u81 81) u115 115)⟩,⟨Z1752,(R Z6086 u119 119),Z1752,Z1752⟩,⟨(R u112 Z2387 112),Z6769,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3378,Z7222,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3437,Z7249,(R u1 Z90 1)⟩,⟨Z1070,Z5191,Z7796,Z1070⟩,⟨Z1820,Z6138,Z1820,Z1820⟩,⟨(R u112 Z2437 112),(R Z6823 u116 116),(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z282,Z3699,Z7381,Z282⟩,⟨(R u96 Z1235 96),Z5505,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1968,(R Z6426 u116 116),Z1968,Z1968⟩,⟨(R (R Z2756 u50 50) u53 53),Z6901,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z497,Z4620,Z7643,Z497⟩,⟨Z1409,Z5704,Z1409,Z1409⟩,⟨Z2145,Z6564,Z2145,Z2145⟩,⟨Z3005,Z7008,Z3005,Z3005⟩⟩,⟨⟨(R u77 Z705 77),Z4902,(R Z7723 u119 119),(R u77 Z705 77)⟩,⟨(R u96 Z1602 96),Z5978,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2269 112),Z6712,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3193,Z7129,Z3193,Z3193⟩⟩⟩,⟨⟨⟨Z159,Z3522,(R Z7268 u119 119),Z159⟩,⟨(R Z1121 u18 18),Z5262,(R (R Z7819 u116 116) u119 119),(R Z1121 u18 18)⟩,⟨(R Z1865 u116 116),Z6194,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u112 Z2481 112),(R Z6842 u116 116),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z320,Z3764,Z7575,Z320⟩,⟨(R Z1302 u81 81),Z5543,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨Z1993,Z6462,Z1993,Z1993⟩,⟨Z2797,(R Z6926 u116 116),Z2797,Z2797⟩⟩,⟨⟨(R Z534 u9 9),Z4754,Z7659,(R Z534 u9 9)⟩,⟨(R u96 Z1456 96),Z5765,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2179,Z6592,Z2179,Z2179⟩,⟨(R Z3049 u115 115),(R Z7026 u116 116),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R u77 Z765 77),Z4961,(R Z7744 u119 119),(R u77 Z765 77)⟩,⟨(R u96 Z1644 96),(R Z6016 u119 119),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R Z2319 u13 13),Z6731,(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7146 u116 116),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z194,Z3596,(R Z7289 u119 119),Z194⟩,⟨Z1148,Z5363,(R (R Z7839 u116 116) u119 119),Z1148⟩,⟨Z1907,Z6228,Z1907,Z1907⟩,⟨(R u113 Z2556 113),(R Z6859 u119 119),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z351 u67 67),Z3849,Z7598,(R Z351 u67 67)⟩,⟨(R u82 Z1347 82),Z5578,(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨(R u48 Z2039 48),Z6496,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2930 113),Z6974,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z590,Z4803,Z7679,Z590⟩,⟨(R u77 Z1508 77),Z5837,(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨Z2205,Z6626,Z2205,Z2205⟩,⟨(R Z3104 u116 116),Z7050,(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨(R u82 (R (R Z930 u66 66) u81 81) 82),Z5053,Z7760,(R u82 (R (R Z930 u66 66) u81 81) 82)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6060,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2352 48),Z6752,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3328,(R Z7168 u119 119),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3653,Z7353,(R u65 Z239 65)⟩,⟨Z1195,Z5417,Z1195,Z1195⟩,⟨Z1943,Z6284,Z1943,Z1943⟩,⟨Z2645,Z6876,Z2645,Z2645⟩⟩,⟨⟨Z391,Z3877,(R Z7620 u116 116),Z391⟩,⟨Z1385,Z5645,Z1385,Z1385⟩,⟨Z2083,Z6532,Z2083,Z2083⟩,⟨Z2978,Z6992,Z2978,Z2978⟩⟩,⟨⟨(R u77 Z658 77),Z4853,(R Z7699 u116 116),(R u77 Z658 77)⟩,⟨(R u96 Z1556 96),Z5872,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2235,(R (R Z6658 u116 116) u119 119),Z2235,Z2235⟩,⟨Z3146,Z7105,Z3146,Z3146⟩⟩,⟨⟨Z989,Z5107,Z7779,Z989⟩,⟨(R Z1762 u66 66),Z6093,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u48 Z2402 48),(R Z6773 u116 116),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3393,Z7229,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3455,(R Z7253 u119 119),(R u1 Z100 1)⟩,⟨Z1077,Z5217,(R Z7803 u116 116),Z1077⟩,⟨Z1831,Z6150,Z1831,Z1831⟩,⟨(R u48 Z2465 48),Z6827,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z289,Z3706,(R Z7386 u116 116),Z289⟩,⟨(R u96 Z1242 96),Z5519,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1972,(R Z6434 u119 119),Z1972,Z1972⟩,⟨Z2770,Z6907,Z2770,Z2770⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z4728,Z7647,(R (R Z506 u66 66) u73 73)⟩,⟨(R u32 Z1420 32),Z5714,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2158,Z6570,Z2158,Z2158⟩,⟨(R u51 Z3016 51),Z7013,(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨Z723,Z4912,(R Z7729 u119 119),Z723⟩,⟨(R u96 Z1606 96),Z5990,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2279 112),Z6718,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3210,Z7134,Z3210,Z3210⟩⟩⟩,⟨⟨⟨Z163,Z3531,Z7273,Z163⟩,⟨(R u82 Z1127 82),Z5278,(R Z7823 u119 119),(R u82 Z1127 82)⟩,⟨(R Z1869 u116 116),Z6202,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u112 Z2485 112),Z6846,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z328,Z3817,(R Z7582 u116 116),Z328⟩,⟨Z1307,Z5561,Z1307,Z1307⟩,⟨Z2004,(R Z6470 u116 116),Z2004,Z2004⟩,⟨Z2852,Z6961,Z2852,Z2852⟩⟩,⟨⟨Z548,Z4763,(R Z7663 u119 119),Z548⟩,⟨Z1477,Z5787,Z1477,Z1477⟩,⟨Z2183,Z6600,Z2183,Z2183⟩,⟨Z3066,(R Z7031 u119 119),Z3066,Z3066⟩⟩,⟨⟨Z777,Z4985,(R Z7748 u116 116),Z777⟩,⟨(R u96 Z1648 96),Z6024,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u77 Z2331 77),Z6737,(R u77 Z2331 77),(R u77 Z2331 77)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7152 u116 116),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3616,Z7323,(R u1 Z206 1)⟩,⟨Z1162,Z5371,(R Z7843 u119 119),Z1162⟩,⟨Z1919,Z6244,Z1919,Z1919⟩,⟨(R u51 (R u49 Z2577 49) 51),Z6864,(R u51 (R u49 Z2577 49) 51),(R u51 (R u49 Z2577 49) 51)⟩⟩,⟨⟨Z356,Z3861,Z7603,Z356⟩,⟨(R u82 Z1351 82),Z5582,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R u48 Z2047 48),Z6506,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 Z2937 113),Z6979,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z595,Z4812,Z7685,Z595⟩,⟨(R u77 Z1512 77),Z5855,(R u77 Z1512 77),(R u77 Z1512 77)⟩,⟨Z2217,Z6634,Z2217,Z2217⟩,⟨Z3115,Z7058,Z3115,Z3115⟩⟩,⟨⟨(R u82 (R (R Z934 u66 66) u81 81) 82),Z5061,(R Z7765 u119 119),(R u82 (R (R Z934 u66 66) u81 81) 82)⟩,⟨Z1723,Z6070,Z1723,Z1723⟩,⟨(R u48 Z2363 48),Z6757,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3337,Z7178,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z261,Z3660,Z7359,Z261⟩,⟨(R Z1199 u119 119),Z5429,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z1951,Z6292,Z1951,Z1951⟩,⟨(R u113 Z2712 113),Z6881,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z404,Z3881,Z7624,Z404⟩,⟨Z1395,Z5652,Z1395,Z1395⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6540,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2985,Z6996,Z2985,Z2985⟩⟩,⟨⟨(R u77 (R Z666 u73 73) 77),Z4870,(R Z7706 u116 116),(R u77 (R Z666 u73 73) 77)⟩,⟨(R u96 Z1560 96),Z5919,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2239,(R Z6665 u116 116),Z2239,Z2239⟩,⟨Z3154,(R Z7112 u116 116),Z3154,Z3154⟩⟩,⟨⟨(R u82 Z1018 82),Z5133,(R (R Z7783 u116 116) u119 119),(R u82 Z1018 82)⟩,⟨(R u51 Z1773 51),Z6100,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u48 Z2407 48),Z6806,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3399,(R Z7234 u119 119),Z3399,Z3399⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37431 ok37431)
