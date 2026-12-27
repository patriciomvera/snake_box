import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s21242 : Store4 := (node (node (node (node (node (node (lf 1122313) (lf 8043591156435308150824) (lf 1122313) (lf 1122313)) (node (lf 1548469) (lf 7305550239107557474312) (lf 1548469) (lf 1548469)) (node (lf 8120901717) (lf 9224317882944665042980) (lf 8120901717) (lf 8120901717)) (lf 3350935)) (node (node (lf 82209907429036952849072136) (lf 9372026953419035902006) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12685058205) (lf 78074720927756) (lf 12685058205) (lf 12685058205)) (node (lf 14967070879) (lf 8560235099588448108586) (lf 14967070879) (lf 14967070879)) (lf 3293509)) (node (node (lf 8117414157133615939724) (lf 10805641224) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 57729259987013) (lf 93468018163726) (lf 57729259987013) (lf 57729259987013)) (node (lf 9150666052579047833768) (lf 9003056054142271029322) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3383707)) (node (node (lf 12550791339) (lf 1157536166049300518) (lf 12550791339) (lf 12550791339)) (node (lf 8191291231262545068174) (lf 7748524308352129875994) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 140204310192311) (lf 6862900449926877265948))) (node (node (node (lf 900812294652559497) (lf 9372026945722454507560) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1499303) (lf 7453223270889304653832) (lf 1499303) (lf 1499303)) (node (lf 52232909840411) (lf 93469628776486) (lf 52232909840411) (lf 52232909840411)) (lf 3408145)) (node (node (lf 14228357272) (lf 9150666026733141884986) (lf 14228357272) (lf 14228357272)) (node (lf 17114325151) (lf 91268860657676) (lf 17114325151) (lf 17114325151)) (node (lf 1810641) (lf 108864805060676) (lf 1810641) (lf 1810641)) (lf 3391821)) (node (node (lf 1319057) (lf 1157552656979132428) (lf 1319057) (lf 1319057)) (node (lf 114912455598217) (lf 9224281842053018107918) (lf 114912455598217) (lf 114912455598217)) (node (lf 140203907735759) (lf 9224471030620763357266) (lf 140203907735759) (lf 140203907735759)) (lf 9371648630159615164432)) (node (node (lf 1433647) (lf 945849391041364010) (lf 1433647) (lf 1433647)) (node (lf 14027448465) (lf 130852219371546) (lf 14027448465) (lf 14027448465)) (lf 9445854497302006923448) (lf 9371729701549977747484))) (node (node (node (lf 42334217805837) (lf 8043708252224643252268) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416622761) (lf 9076563770976462258184) (lf 12416622761) (lf 12416622761)) (node (lf 138003407790235) (lf 127554489745446) (lf 138003407790235) (lf 138003407790235)) (lf 3195173)) (node (node (lf 10330573028833030774792) (lf 9372081008709192351820) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1515697) (lf 8781596011980690964492) (lf 1515697) (lf 1515697)) (node (lf 15369543845) (lf 134153572876356) (lf 15369543845) (lf 15369543845)) (lf 3539297)) (node (node (lf 100617059377319) (lf 945844441963970574) (lf 100617059377319) (lf 100617059377319)) (node (lf 14698520779) (lf 90170288537626) (lf 14698520779) (lf 14698520779)) (lf 13577380161131920359472) (lf 7600842263873569800208)) (node (node (lf 8781442908838841073806) (lf 945866983227408458) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12544308438262711230546) (lf 7305676355290286866468) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 139654890217658) (lf 9372026939125384740892))) (node (node (node (lf 43432789811215) (lf 8043708253324154880046) (lf 43432789811215) (lf 43432789811215)) (node (lf 12550758555) (lf 8560235080896750436360) (lf 12550758555) (lf 12550758555)) (node (lf 14832804045) (lf 9224254835848416624682) (lf 14832804045) (lf 14832804045)) (lf 3244331)) (node (node (lf 102815008792731) (lf 9372081016405773746266) (lf 102815008792731) (lf 102815008792731)) (node (lf 116561924391109) (lf 9002704740385986658318) (lf 116561924391109) (lf 116561924391109)) (node (lf 62129453998121) (lf 127556637229126) (lf 62129453998121) (lf 62129453998121)) (lf 3252619)) (node (node (lf 128104447402121) (lf 1157555956453589018) (lf 128104447402121) (lf 128104447402121)) (node (lf 61028197556295) (lf 7748398207562563272730) (lf 61028197556295) (lf 61028197556295)) (lf 139104664461493) (lf 9372080975723843518480)) (node (node (lf 11879686289) (lf 1157560359734657128) (lf 11879686289) (lf 11879686289)) (node (lf 12617996333166656897094) (lf 9076680879959936892964) (lf 12617996333166656897094) (lf 12617996333166656897094)) (lf 140204578889967) (lf 9150422816960100646942)))) (node (node (node (node (lf 40134926082057) (lf 8043618178033072422952) (lf 40134926082057) (lf 40134926082057)) (node (lf 2007221) (lf 78074452492296) (lf 2007221) (lf 2007221)) (node (lf 8120901657) (lf 9076843009546522525732) (lf 8120901657) (lf 8120901657)) (lf 3514795)) (node (node (lf 97316510998665) (lf 8855337977568157040698) (lf 97316510998665) (lf 97316510998665)) (node (lf 4228341791) (lf 7231817308207136849932) (lf 4228341791) (lf 4228341791)) (node (lf 17114587343) (lf 9076743933653255077930) (lf 17114587343) (lf 17114587343)) (lf 3227975)) (node (node (lf 52231030431771) (lf 1157560353292206088) (lf 52231030431771) (lf 52231030431771)) (node (lf 99135754527527676485877828) (lf 7748515294555805351950) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 909355) (lf 134153975529546) (lf 909355) (lf 909355)) (lf 5829855753602429288464)) (node (node (lf 11068316686594672508940) (lf 11141390374) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 8781650092016033906830) (lf 9076689881661633511450) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1144050110474928310) (lf 9297870667660967264284))) (node (node (node (lf 1663117) (lf 7527055302971760164908) (lf 1663117) (lf 1663117)) (node (lf 16577388711) (lf 7453232278088559411208) (lf 16577388711) (lf 16577388711)) (node (lf 67626072694811) (lf 9224137740059081523238) (lf 67626072694811) (lf 67626072694811)) (lf 3408153)) (node (node (lf 12282224793) (lf 8855365006862502707272) (lf 12282224793) (lf 12282224793)) (node (lf 1056831) (lf 7305793435686459179020) (lf 1056831) (lf 1056831)) (node (lf 2105561) (lf 8781560013969997512772) (lf 2105561) (lf 2105561)) (lf 3293523)) (node (node (lf 160532187676709) (lf 1157560353560641548) (lf 160532187676709) (lf 160532187676709)) (node (lf 128107668906121) (lf 9076743918260092289038) (lf 128107668906121) (lf 128107668906121)) (node (lf 140203773452463) (lf 137454523727976) (lf 140203773452463) (lf 140203773452463)) (lf 7379409277394614468624)) (node (node (lf 61026049777679) (lf 17248370730) (lf 61026049777679) (lf 61026049777679)) (node (lf 16174948497) (lf 9003083049351756234778) (lf 16174948497) (lf 16174948497)) (lf 69827377979483) (lf 8855274910680699322396))) (node (node (node (lf 10537279629) (lf 9298140892434703007788) (lf 10537279629) (lf 10537279629)) (node (lf 16711622825) (lf 8560172030501967134728) (lf 16711622825) (lf 16711622825)) (node (lf 9224371956933029609626) (lf 134151559610406) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3326245)) (node (node (lf 1269787) (lf 9150666037728258162766) (lf 1269787) (lf 1269787)) (node (lf 2105521) (lf 134149814779916) (lf 2105521) (lf 2105521)) (node (lf 15638257863) (lf 9224471022924181962820) (lf 15638257863) (lf 15638257863)) (lf 3309929)) (node (node (lf 126456052433063) (lf 1157559254183215118) (lf 126456052433063) (lf 126456052433063)) (node (lf 51132458688581) (lf 6272640667264605274138) (lf 51132458688581) (lf 51132458688581)) (lf 1153054011731607728) (lf 9371765723749927010320)) (node (node (lf 1450033) (lf 13557309514) (lf 1450033) (lf 1450033)) (node (lf 121510330785989) (lf 93469494558756) (lf 121510330785989) (lf 121510330785989)) (lf 68727732084797) (lf 6420241643651337650206))) (node (node (node (lf 1216014783430656015) (lf 9371927869829187059758) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 4094124077) (lf 8781695088973470040072) (lf 4094124077) (lf 4094124077)) (node (lf 14832738461) (lf 108863060230186) (lf 14832738461) (lf 14832738461)) (lf 3424565)) (node (node (lf 12550660251) (lf 9372081032898448162936) (lf 12550660251) (lf 12550660251)) (node (lf 1630279) (lf 7453223274187839537166) (lf 1630279) (lf 1630279)) (node (lf 1621357445551554600) (lf 134153707094086) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3424633)) (node (node (lf 128105521160329) (lf 882795697723179044) (lf 128105521160329) (lf 128105521160329)) (node (lf 61028197523471) (lf 9002776804577094483994) (lf 61028197523471) (lf 61028197523471)) (lf 1135043461982617780) (lf 6198817661073102192664)) (node (node (lf 16174686353) (lf 16778535034) (lf 16174686353) (lf 16174686353)) (node (lf 14564384967) (lf 108862657576996) (lf 14564384967) (lf 14564384967)) (lf 9445881521099733975230) (lf 7896107270340352737310)))) (node (node (node (node (lf 1188989886728962057) (lf 8855337967672552390696) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 1499191) (lf 7231817306008113594376) (lf 1499191) (lf 1499191)) (node (lf 14564384921) (lf 137449960325156) (lf 14564384921) (lf 14564384921)) (lf 3211529)) (node (node (lf 7674638256168252850312) (lf 9298086856935755857978) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 8523341855) (lf 84671790792716) (lf 8523341855) (lf 8523341855)) (node (lf 761937) (lf 9224416965435002257450) (lf 761937) (lf 761937)) (lf 3424585)) (node (node (lf 8191210140627843104910) (lf 882782497342234636) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 119310502125765) (lf 7453376396575170412558) (lf 119310502125765) (lf 119310502125765)) (node (lf 1957999) (lf 9224480033421971603530) (lf 1957999) (lf 1957999)) (lf 8043465042451602014224)) (node (node (lf 97318390243469) (lf 1157560355305472038) (lf 97318390243469) (lf 97318390243469)) (node (lf 7583965261) (lf 8560235090792355086362) (lf 7583965261) (lf 7583965261)) (lf 66528306077785) (lf 7379472334386467536924))) (node (node (node (lf 1400987) (lf 9297942734051098345516) (lf 1400987) (lf 1400987)) (node (lf 8120639541) (lf 7231889363602151653384) (lf 8120639541) (lf 8120639541)) (node (lf 121510733439131) (lf 108862791794726) (lf 121510733439131) (lf 121510733439131)) (lf 3522841)) (node (node (lf 12215107736) (lf 9372026963314640552008) (lf 12215107736) (lf 12215107736)) (node (lf 1564857) (lf 9076680866765797359628) (lf 1564857) (lf 1564857)) (node (lf 9445732885817342951584) (lf 8560235113882099269700) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3359063)) (node (node (lf 98967590600869) (lf 738678859104550926) (lf 98967590600869) (lf 98967590600869)) (node (lf 8560262138234951729288) (lf 134149948997646) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1144046262788341934) (lf 137454926381166) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 7379472327789397770256)) (node (node (lf 105015105904807) (lf 1157552660737228868) (lf 105015105904807) (lf 105015105904807)) (node (lf 1522266157846528083) (lf 6272640672762163413028) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 68727731871803) (lf 7527172387765978988572))) (node (node (node (lf 13758603405) (lf 7896044228741662457902) (lf 13758603405) (lf 13758603405)) (node (lf 67624193450011) (lf 8560181037701221892104) (lf 67624193450011) (lf 67624193450011)) (node (lf 6241820701) (lf 7305793452179133595690) (lf 6241820701) (lf 6241820701)) (lf 3260711)) (node (node (lf 3959660571) (lf 9372026969911710318676) (lf 3959660571) (lf 3959660571)) (node (lf 46734412161093) (lf 6051225688587089690638) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040911015) (lf 111063962566726) (lf 16040911015) (lf 16040911015)) (lf 3408241)) (node (node (lf 57727112241161) (lf 747686059164614682) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912724082885) (lf 8560036932408750424090) (lf 114912724082885) (lf 114912724082885)) (lf 68727597867061) (lf 7600959357463881646096)) (node (node (lf 7583703085) (lf 1157560357721391178) (lf 7583703085) (lf 7583703085)) (node (lf 16443416787) (lf 9224137738959569895460) (lf 16443416787) (lf 16443416787)) (lf 14020102025498824769596) (lf 8043564129339985739806))) (node (node (node (lf 13892722831) (lf 9371864822732938641460) (lf 13892722831) (lf 13892722831)) (node (lf 4094009373) (lf 137448081276936) (lf 4094009373) (lf 4094009373)) (node (lf 6376054863) (lf 9224263843047671382058) (lf 6376054863) (lf 6376054863)) (lf 3408193)) (node (node (lf 981886983952629915) (lf 1157502079175065608) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 118211393167559) (lf 7231871352502177021966) (lf 118211393167559) (lf 118211393167559)) (node (lf 132506789388489) (lf 8560235117180634153034) (lf 132506789388489) (lf 132506789388489)) (lf 3539321)) (node (node (lf 8560118005452542083208) (lf 945846092506480676) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 114912858267791) (lf 7748515301152875118618) (lf 114912858267791) (lf 114912858267791)) (lf 2023543) (lf 8043492068447412797464)) (node (node (lf 1523892) (lf 5682227753418909384712) (lf 1523892) (lf 1523892)) (node (lf 14430134471) (lf 8560199067492894195748) (lf 14430134471) (lf 14430134471)) (lf 1056895) (lf 9371873817837565493278)))) (node (node (node (node (lf 92369178460297) (lf 8855364989270316662824) (lf 92369178460297) (lf 92369178460297)) (node (lf 1515703) (lf 8781343808202534502408) (lf 1515703) (lf 1515703)) (node (lf 16711885001) (lf 7231889380094826070054) (lf 16711885001) (lf 16711885001)) (lf 3293453)) (node (node (lf 14295474329) (lf 8855419042361449857082) (lf 14295474329) (lf 14295474329)) (node (lf 17114325179) (lf 7231862344203410636812) (lf 17114325179) (lf 17114325179)) (node (lf 1827033) (lf 137450362978346) (lf 1827033) (lf 1827033)) (lf 3162443)) (node (node (lf 270353) (lf 891801246301208588) (lf 270353) (lf 270353)) (node (lf 114912455614601) (lf 9002902898769591320590) (lf 114912455614601) (lf 114912455614601)) (node (lf 69826572574767) (lf 130855977467986) (lf 69826572574767) (lf 69826572574767)) (lf 6862891436130552741904)) (node (node (lf 792728653582860428) (lf 1157532867782803498) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7583965201) (lf 8781695098869074690074) (lf 7583965201) (lf 7583965201)) (lf 113643749955257345633878072) (lf 7527055294175667142684))) (node (node (node (lf 1155085) (lf 9297996777246626889772) (lf 1155085) (lf 1155085)) (node (lf 12416639157) (lf 8560054936911655288840) (lf 12416639157) (lf 12416639157)) (node (lf 138003676356811) (lf 9002920926362240368678) (lf 138003676356811) (lf 138003676356811)) (lf 3490077)) (node (node (lf 14362787998) (lf 9371900864724097204300) (lf 14362787998) (lf 14362787998)) (node (lf 1548473) (lf 111060070252556) (lf 1548473) (lf 1548473)) (node (lf 15638241477) (lf 127556503011396) (lf 15638241477) (lf 15638241477)) (lf 3440993)) (node (node (lf 1368103) (lf 891801246435426318) (lf 1368103) (lf 1368103)) (node (lf 5302231115) (lf 7231862351899992031258) (lf 5302231115) (lf 5302231115)) (lf 1974385) (lf 9371720687753653223440)) (node (node (lf 131403384971407) (lf 17248600134) (lf 131403384971407) (lf 131403384971407)) (node (lf 14631485651) (lf 91270471270436) (lf 14631485651) (lf 14631485651)) (lf 8255135803) (lf 8855419025868775440412))) (node (node (node (lf 112711552868493) (lf 9371783754641110941742) (lf 112711552868493) (lf 112711552868493)) (node (lf 138001394393259) (lf 7748542312855034740744) (lf 138001394393259) (lf 138001394393259)) (node (lf 14832853205) (lf 107763548586026) (lf 14832853205) (lf 14832853205)) (lf 3506473)) (node (node (lf 6107160603) (lf 9298276023513268551766) (lf 6107160603) (lf 6107160603)) (node (lf 117111747322053) (lf 7748326143371455447054) (lf 117111747322053) (lf 117111747322053)) (node (lf 9076870068535266164902) (lf 9224281872839343685702) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3506545)) (node (node (lf 97318121824421) (lf 1157540563290570778) (lf 97318121824421) (lf 97318121824421)) (node (lf 8117504253868195217548) (lf 9076545766473557393434) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 139104933028053) (lf 9371864802941729341456)) (node (node (lf 11879702701) (lf 1157555960211685458) (lf 11879702701) (lf 11879702701)) (node (lf 9003002018649834406084) (lf 8560172045895129923620) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 2089087) (lf 7600896314765679738910))) (node (node (node (lf 26939175854093) (lf 9371846809433940754486) (lf 26939175854093) (lf 26939175854093)) (node (lf 12685107373) (lf 5682236762817187397644) (lf 12685107373) (lf 12685107373)) (node (lf 8523603999) (lf 8781559999676346351658) (lf 8523603999) (lf 8523603999)) (lf 3522881)) (node (node (lf 10478020867438799962124) (lf 891801246032773128) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 126458200129735) (lf 7231889366900686536718) (lf 126458200129735) (lf 126458200129735)) (node (lf 132506789159081) (lf 9076743951245441122378) (lf 132506789159081) (lf 132506789159081)) (lf 3416479)) (node (node (lf 32438747504683) (lf 882796797234806822) (lf 32438747504683) (lf 32438747504683)) (node (lf 131405532717199) (lf 9002893898167406329882) (lf 131405532717199) (lf 131405532717199)) (lf 140204444672215) (lf 9371864807339775852568)) (node (node (lf 11363716799950966136868) (lf 76974940848136) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 16577650887) (lf 9076707901557701165092) (lf 16577650887) (lf 16577650887)) (lf 2105599) (lf 9371927861033094037534))))) (node (node (node (node (node (lf 22541666230281) (lf 9371756729744811786280) (lf 22541666230281) (lf 22541666230281)) (node (lf 16443220149) (lf 7453124191697502322696) (lf 16443220149) (lf 16443220149)) (node (lf 5973385241) (lf 127554355527716) (lf 5973385241) (lf 5973385241)) (lf 3416479)) (node (node (lf 82209907429036952849055752) (lf 9372062982216054931510) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16980091061) (lf 6051225687487578062860) (lf 16980091061) (lf 16980091061)) (node (lf 14967038159) (lf 115460130095146) (lf 14967038159) (lf 14967038159)) (lf 3342661)) (node (node (lf 1302559) (lf 17248092168) (lf 1302559) (lf 1302559)) (node (lf 40136939708425) (lf 8781415869095107444750) (lf 40136939708425) (lf 40136939708425)) (node (lf 9150666052578913616040) (lf 9076843030437243453514) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3506559)) (node (node (lf 102266259734699) (lf 945847192018108454) (lf 102266259734699) (lf 102266259734699)) (node (lf 8781587041621250719886) (lf 8560181047596826542106) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 1144050661371723958) (lf 7526983236581629083676))) (node (node (node (lf 1171597) (lf 9372062974519473537064) (lf 1171597) (lf 1171597)) (node (lf 16577388711) (lf 8560027915313891016712) (lf 16577388711) (lf 16577388711)) (node (lf 67626341195803) (lf 8781415882289246978086) (lf 67626341195803) (lf 67626341195803)) (lf 3440913)) (node (node (lf 116560313417880) (lf 9372026955618059157562) (lf 116560313417880) (lf 116560313417880)) (node (lf 516157) (lf 7231889365801174908940) (lf 516157) (lf 516157)) (node (lf 2105565) (lf 9224263857341322543172) (lf 2105565) (lf 2105565)) (lf 3359055)) (node (node (lf 1351717) (lf 17248124940) (lf 1351717) (lf 1351717)) (node (lf 119310502109321) (lf 8560235084195285319694) (lf 119310502109321) (lf 119310502109321)) (node (lf 140203907735727) (lf 9224480037820018114642) (lf 140203907735727) (lf 140203907735727)) (lf 6198817656675055681552)) (node (node (lf 25841409253391) (lf 945849388893880362) (lf 25841409253391) (lf 25841409253391)) (node (lf 14027432137) (lf 134150754304026) (lf 14027432137) (lf 14027432137)) (lf 9445854496202495295672) (lf 9371765730346996776988))) (node (node (node (lf 1206988891270283277) (lf 8855364991469339918380) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 12416622745) (lf 9224137723566407106568) (lf 12416622745) (lf 12416622745)) (node (lf 9224371956933029675210) (lf 8781695105466144456742) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3227941)) (node (node (lf 10330573028833030774792) (lf 8855419053356566134862) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1515681) (lf 9224317869750525509644) (lf 1515681) (lf 1515681)) (node (lf 1099005867796758692) (lf 135253084520516) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3178857)) (node (node (lf 100067236446375) (lf 1157552657113350158) (lf 100067236446375) (lf 100067236446375)) (node (lf 14698537163) (lf 8781388854094412939290) (lf 14698537163) (lf 14698537163)) (lf 132507192074449) (lf 8043564121643404345360)) (node (node (lf 8781505959783715651726) (lf 945866981079924810) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12544308438262711230532) (lf 7453250307880231714852) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 138555311210682) (lf 9372080982320913285148))) (node (node (node (lf 43433863553039) (lf 9298086850338686091310) (lf 43433863553039) (lf 43433863553039)) (node (lf 16845856939) (lf 115457848393736) (lf 16845856939) (lf 16845856939)) (node (lf 16980353237) (lf 7453376411968333201450) (lf 16980353237) (lf 16980353237)) (lf 3309867)) (node (node (lf 12550643867) (lf 9298276037806919712880) (lf 12550643867) (lf 12550643867)) (node (lf 125358017413317) (lf 9076491716680959082510) (lf 125358017413317) (lf 125358017413317)) (node (lf 66527500509225) (lf 8781695123058330501190) (lf 66527500509225) (lf 66527500509225)) (lf 3277175)) (node (node (lf 97318121808009) (lf 1157559254988521498) (lf 97318121808009) (lf 97318121808009)) (node (lf 43435743043599) (lf 8560054946807259938842) (lf 43435743043599) (lf 43435743043599)) (lf 134705544077493) (lf 6198808653873847435288)) (node (node (lf 16174686381) (lf 17248927854) (lf 16174686381) (lf 16174686381)) (node (lf 119311441748167) (lf 7453376408669798318116) (lf 119311441748167) (lf 119311441748167)) (lf 140204578824415) (lf 9297996769550045495326)))) (node (node (node (node (lf 1188972293469110281) (lf 8855274917277769089064) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 12416622757) (lf 8781289765007005958152) (lf 12416622757) (lf 12416622757)) (node (lf 14564384981) (lf 130852890460196) (lf 14564384981) (lf 14564384981)) (lf 3547567)) (node (node (lf 114910844559497) (lf 9150485882748046737466) (lf 114910844559497) (lf 114910844559497)) (node (lf 4228309023) (lf 7305604284502109274124) (lf 4228309023) (lf 4228309023)) (node (lf 14966972575) (lf 9224317886243199926314) (lf 14966972575) (lf 14966972575)) (lf 3260743)) (node (node (lf 10551960982613844549658) (lf 725164211797442572) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 99135754527527676485877768) (lf 8560172033800502018062) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1007691) (lf 137452510462026) (lf 1007691) (lf 1007691)) (lf 6420151563962208682000)) (node (node (lf 97318390292645) (lf 17248337958) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436465229) (lf 9224263834251578359834) (lf 5436465229) (lf 5436465229)) (lf 2039929) (lf 9371657643955939688476))) (node (node (node (lf 1269903) (lf 7600842279266732589100) (lf 1269903) (lf 1269903)) (node (lf 3825655833) (lf 8560036922513145774088) (lf 3825655833) (lf 3825655833)) (node (lf 67626072629275) (lf 7453367402570055188518) (lf 67626072629275) (lf 67626072629275)) (lf 3424537)) (node (node (lf 14429708441) (lf 9150512912042392404040) (lf 14429708441) (lf 14429708441)) (node (lf 466993) (lf 7453367388276404027404) (lf 466993) (lf 466993)) (node (lf 1777825) (lf 9002920942854914785348) (lf 1777825) (lf 1777825)) (lf 3391829)) (node (node (lf 99517413531813) (lf 1157562552583929868) (lf 99517413531813) (lf 99517413531813)) (node (lf 8560262142083443769540) (lf 9224317870850037137422) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 131407143362735) (lf 9224444021117626990696) (lf 131407143362735) (lf 131407143362735)) (lf 7526983229984559317008)) (node (node (lf 97318524510375) (lf 1157555957527330858) (lf 97318524510375) (lf 97318524510375)) (node (lf 1728595) (lf 9076870025646728658970) (lf 1728595) (lf 1728595)) (lf 69827377979451) (lf 9150422815860589019164))) (node (node (node (lf 11611021453) (lf 9372026947921477763116) (lf 11611021453) (lf 11611021453)) (node (lf 16711622809) (lf 107761266884616) (lf 16711622809) (lf 16711622809)) (node (lf 6241869853) (lf 135251071254566) (lf 6241869853) (lf 6241869853)) (lf 3162407)) (node (node (lf 2080612379) (lf 9372026966613175435342) (lf 2080612379) (lf 2080612379)) (node (lf 2105505) (lf 135249326424076) (lf 2105505) (lf 2105505)) (node (lf 15638257831) (lf 9224480030123436720196) (lf 15638257831) (lf 15638257831)) (lf 3342697)) (node (node (lf 1384489) (lf 1157560353694859278) (lf 1384489) (lf 1384489)) (node (lf 42336231399437) (lf 7231871359099246788634) (lf 42336231399437) (lf 42336231399437)) (lf 1153054011328954544) (lf 7896044212248988041232)) (node (node (lf 3288719377) (lf 17248632906) (lf 3288719377) (lf 3288719377)) (node (lf 14832804051) (lf 8781415881189735350308) (lf 14832804051) (lf 14832804051)) (lf 14020102025499227619388) (lf 7822194193255813709854))) (node (node (node (lf 1216014783430770703) (lf 9372080992216517935150) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 4094124061) (lf 9224416946743304585224) (lf 4094124061) (lf 4094124061)) (node (lf 16980353181) (lf 8781541985277836836906) (lf 16980353181) (lf 16980353181)) (lf 3473717)) (node (node (lf 14698143899) (lf 141302814277665) (lf 14698143899) (lf 14698143899)) (node (lf 179225630408775) (lf 7748371179367729233934) (lf 179225630408775) (lf 179225630408775)) (node (lf 1621361843598065704) (lf 137452242026566) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3449251)) (node (node (lf 6789194545579406164104) (lf 1157532867380150308) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 100949364644900102929432590) (lf 9076563780872066908186) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1117027413064843444) (lf 6420178589958019465240)) (node (node (lf 12550856885) (lf 17249026170) (lf 12550856885) (lf 12550856885)) (node (lf 122609976631495) (lf 8781541981979301953572) (lf 122609976631495) (lf 122609976631495)) (lf 9445881521099197104318) (lf 7600977379558972555294)))) (node (node (node (node (lf 110511187435657) (lf 9150485872852442087464) (lf 110511187435657) (lf 110511187435657)) (node (lf 1396149973103861798) (lf 7305604282303086018568) (lf 1396149973103861798) (lf 1396149973103861798)) (node (lf 14564368585) (lf 9076870031144286797860) (lf 14564368585) (lf 14564368585)) (lf 3293449)) (node (node (lf 7674638256168252833928) (lf 9371873833230728282170) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12819325111) (lf 8781343810401557757964) (lf 12819325111) (lf 12819325111)) (node (lf 729169) (lf 130853293113386) (lf 729169) (lf 729169)) (lf 3457353)) (node (node (lf 1318945) (lf 882794047046451212) (lf 1318945) (lf 1318945)) (node (lf 128106595147973) (lf 8560181040999756775438) (lf 128106595147973) (lf 128106595147973)) (node (lf 7584211023) (lf 127557442535506) (lf 7584211023) (lf 7584211023)) (lf 5829873768000938803216)) (node (node (lf 103915460010125) (lf 1125991177113255974) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436448785) (lf 115459056353306) (lf 5436448785) (lf 5436448785)) (lf 66528306077753) (lf 9371720694350722990108))) (node (node (node (lf 1663131) (lf 9371729710346070769708) (lf 1663131) (lf 1663131)) (node (lf 3825541145) (lf 7305676339897124077576) (lf 3825541145) (lf 3825541145)) (node (lf 138003542139083) (lf 8560199068592405823526) (lf 138003542139083) (lf 138003542139083)) (lf 3375389)) (node (node (lf 14362591384) (lf 9372062992111659581512) (lf 14362591384) (lf 14362591384)) (node (lf 1564849) (lf 108861046964236) (lf 1564849) (lf 1564849)) (node (lf 1892581) (lf 115461874925636) (lf 1892581) (lf 1892581)) (lf 3318163)) (node (node (lf 125355869667493) (lf 747686058359308302) (lf 125355869667493) (lf 125355869667493)) (node (lf 8560262142083443769480) (lf 137448483930126) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1080995317645164718) (lf 137455329034356) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 7600833256674315042832)) (node (node (lf 96218744414351) (lf 17248583748) (lf 96218744414351) (lf 96218744414351)) (node (lf 120410953392339) (lf 7305658340891777351716) (lf 120410953392339) (lf 120410953392339)) (lf 8523833435) (lf 9371864809538799108124))) (node (node (node (lf 13758734477) (lf 8043618181331607306286) (lf 13758734477) (lf 13758734477)) (node (lf 67623924883483) (lf 108860778528776) (lf 67623924883483) (lf 67623924883483)) (node (lf 8389369933) (lf 7453367404769078444074) (lf 8389369933) (lf 8389369933)) (lf 3309863)) (node (node (lf 6107144219) (lf 9372081013107238862932) (lf 6107144219) (lf 6107144219)) (node (lf 178125984563269) (lf 6125012664882062114830) (lf 178125984563269) (lf 178125984563269)) (node (lf 16577781959) (lf 8781560015069509140550) (lf 16577781959) (lf 16577781959)) (lf 3441009)) (node (node (lf 57727112224777) (lf 1157516374034399258) (lf 57727112224777) (lf 57727112224777)) (node (lf 121509793849541) (lf 91269800181786) (lf 121509793849541) (lf 121509793849541)) (lf 66528305913909) (lf 7896107262643771342864)) (node (node (lf 3288670225) (lf 1157562556744679498) (lf 3288670225) (lf 3288670225)) (node (lf 16443449557) (lf 7305793448880598712356) (lf 16443449557) (lf 16443449557)) (lf 1153060609606975676) (lf 8855220868584682405918))) (node (node (node (lf 11745353871) (lf 9372026952319524274228) (lf 11745353871) (lf 11745353871)) (node (lf 8389107757) (lf 9003083039456151584776) (lf 8389107757) (lf 8389107757)) (node (lf 6376054815) (lf 7748542331546732412970) (lf 6376054815) (lf 6376054815)) (lf 3440961)) (node (node (lf 1286173) (lf 765700456466169864) (lf 1286173) (lf 1286173)) (node (lf 127007486189767) (lf 7305658328797149446158) (lf 127007486189767) (lf 127007486189767)) (node (lf 136904835899593) (lf 115462277578826) (lf 136904835899593) (lf 136904835899593)) (lf 3187075)) (node (node (lf 8560118009301034123400) (lf 1157552658589745188) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 131405666967695) (lf 8560172040397571784730) (lf 131405666967695) (lf 131405666967695)) (lf 66528440148023) (lf 7600842268271616311320)) (node (node (lf 1523894) (lf 7231754255613330292744) (lf 1523894) (lf 1523894)) (node (lf 16577650899) (lf 111061680865316) (lf 16577650899) (lf 16577650899)) (lf 1056893) (lf 8855419026968287068190)))) (node (node (node (node (lf 109961364504713) (lf 9150512894450206359592) (lf 109961364504713) (lf 109961364504713)) (node (lf 12819292327) (lf 6272631650169745866760) (lf 12819292327) (lf 12819292327)) (node (lf 16711884953) (lf 7305676356389798494246) (lf 16711884953) (lf 16711884953)) (lf 3211535)) (node (node (lf 14295670937) (lf 9150566947541339553850) (lf 14295670937) (lf 14295670937)) (node (lf 12819292335) (lf 90169349013516) (lf 12819292335) (lf 12819292335)) (node (lf 1827025) (lf 9224443987032766529578) (lf 1827025) (lf 1827025)) (lf 3195211)) (node (node (lf 1319071) (lf 1157533965281181708) (lf 1319071) (lf 1319071)) (node (lf 128107668906183) (lf 9076689875064563744782) (lf 128107668906183) (lf 128107668906183)) (node (lf 62129856700463) (lf 134154512400466) (lf 62129856700463) (lf 62129856700463)) (lf 7379400270195359711248)) (node (node (lf 846773498580123788) (lf 891806195512819754) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14027448525) (lf 9003056027753991962650) (lf 14027448525) (lf 14027448525)) (lf 9445854497302812360920) (lf 7600842270470639566876))) (node (node (node (lf 24740957921293) (lf 7527172396562072010796) (lf 24740957921293) (lf 24740957921293)) (node (lf 12416639145) (lf 93467615510536) (lf 12416639145) (lf 12416639145)) (node (lf 138003407855819) (lf 9076707902657212792870) (lf 138003407855819) (lf 138003407855819)) (lf 3359007)) (node (node (lf 1253401) (lf 9371927886321861476428) (lf 1253401) (lf 1253401)) (node (lf 1548465) (lf 8781559983183671934988) (lf 1548465) (lf 1548465)) (node (lf 15638241445) (lf 8781695121958818873412) (lf 15638241445) (lf 15638241445)) (lf 3473761)) (node (node (lf 161631296618535) (lf 1157533965415399438) (lf 161631296618535) (lf 161631296618535)) (node (lf 6107537483) (lf 7305649328194964455450) (lf 6107537483) (lf 6107537483)) (lf 13577380161132323209264) (lf 6862972500923845558288)) (node (node (lf 131404458746023) (lf 1157555959406379078) (lf 131404458746023) (lf 131404458746023)) (node (lf 1744981) (lf 8781397866791225835556) (lf 1744981) (lf 1744981)) (lf 139105067032763) (lf 9150566931048665137180))) (node (node (node (lf 918828892453732493) (lf 7600959373956556062766) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12819325099) (lf 8560199052099731406856) (lf 12819325099) (lf 12819325099)) (node (lf 14832853197) (lf 8781532978078582079530) (lf 14832853197) (lf 14832853197)) (lf 3522857)) (node (node (lf 50031738740763) (lf 9372062999808240975958) (lf 50031738740763) (lf 50031738740763)) (node (lf 125907840344261) (lf 8559982882616152113166) (lf 125907840344261) (lf 125907840344261)) (node (lf 1908841) (lf 8560235114981610897478) (lf 1908841) (lf 1908841)) (lf 3539313)) (node (node (lf 101716168335525) (lf 1157552657918656538) (lf 101716168335525) (lf 101716168335525)) (node (lf 990906280989769868) (lf 9224119719063502241818) (lf 990906280989769868) (lf 990906280989769868)) (lf 139104933028021) (lf 8043708236831480463376)) (node (node (lf 11879702697) (lf 17248878696) (lf 11879702697) (lf 11879702697)) (node (lf 1761367) (lf 107763145932836) (lf 1761367) (lf 1761367)) (lf 69827243729007) (lf 7896044219945569435678))) (node (node (node (lf 44531361898509) (lf 9371864823832450269238) (lf 44531361898509) (lf 44531361898509)) (node (lf 12685107357) (lf 7231763265011608305676) (lf 12685107357) (lf 12685107357)) (node (lf 14967070935) (lf 9002920928561263624234) (lf 14967070935) (lf 14967070935)) (lf 3547567)) (node (node (lf 10478164998020239958042) (lf 1157533965012746248) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 126458200178887) (lf 7305676343195658960910) (lf 126458200178887) (lf 126458200178887)) (node (lf 136904835670185) (lf 9224317903835385970762) (lf 136904835670185) (lf 136904835670185)) (lf 3441021)) (node (node (lf 1342104577880981547) (lf 891803996489564198) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 122609439662223) (lf 9076680874462378754074) (lf 122609439662223) (lf 122609439662223)) (lf 140204444672183) (lf 9372026936926361485336)) (node (node (lf 12416622757) (lf 5682236760618164142088) (lf 12416622757) (lf 12416622757)) (node (lf 9076798002144061571270) (lf 9224281854147646013476) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2105597) (lf 9372026940224896368670))))) (node (node (node (node (node (lf 40133852274697) (lf 9371765736944066543656) (lf 40133852274697) (lf 40133852274697)) (node (lf 1482917) (lf 7748272096877392019464) (lf 1482917) (lf 1482917)) (node (lf 8120901705) (lf 8781695104366632828964) (lf 8120901705) (lf 8120901705)) (lf 3449251)) (node (node (lf 79724190736521) (lf 9372080996614564446262) (lf 79724190736521) (lf 79724190736521)) (node (lf 16980091037) (lf 6125012663782550487052) (lf 16980091037) (lf 16980091037)) (node (lf 17114587351) (lf 8781596028473365381162) (lf 17114587351) (lf 17114587351)) (lf 3162439)) (node (node (lf 34636696870927) (lf 1157555955245629448) (lf 34636696870927) (lf 34636696870927)) (node (lf 57729259986953) (lf 9224137726864941989902) (lf 57729259986953) (lf 57729259986953)) (node (lf 1007727) (lf 9224416983027188301898) (lf 1007727) (lf 1007727)) (lf 3539327)) (node (node (lf 1417261) (lf 1157540564095877158) (lf 1417261) (lf 1417261)) (node (lf 8781650092566125297806) (lf 108861986488346) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 1144050661371592886) (lf 7600770212876601507868))) (node (node (node (lf 1269901) (lf 9372080988917983051816) (lf 1269901) (lf 1269901)) (node (lf 2023607) (lf 90169080578056) (lf 2023607) (lf 2023607)) (node (lf 67626072694859) (lf 9002776811174164250662) (lf 67626072694859) (lf 67626072694859)) (lf 3490065)) (node (node (lf 14228553880) (lf 9372080998813587701818) (lf 14228553880) (lf 14228553880)) (node (lf 516153) (lf 7748398199865981878284) (lf 516153) (lf 516153)) (node (lf 1810593) (lf 7748542345840383574084) (lf 1810593) (lf 1810593)) (lf 3195219)) (node (node (lf 160531650773029) (lf 1157555955514064908) (lf 160531650773029) (lf 160531650773029)) (node (lf 128106595131529) (lf 115458251046926) (lf 128106595131529) (lf 128106595131529)) (node (lf 132507191861423) (lf 130857453863016) (lf 132507191861423) (lf 132507191861423)) (lf 6346391609265000529936)) (node (node (lf 61026049810471) (lf 1157552658992398378) (lf 61026049810471) (lf 61026049810471)) (node (lf 16174948553) (lf 135250265948186) (lf 16174948553) (lf 16174948553)) (lf 2056315) (lf 7600896313666168111132))) (node (node (node (lf 1207006483456327693) (lf 9371873825534146887724) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 16711622837) (lf 7453367386077380771848) (lf 16711622837) (lf 16711622837)) (node (lf 8191345281055680184474) (lf 9076843010646034153510) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3260709)) (node (node (lf 1253513) (lf 9298140911126400680014) (lf 1253513) (lf 1253513)) (node (lf 2105529) (lf 127552744914956) (lf 2105529) (lf 2105529)) (node (lf 16040927463) (lf 137452107808836) (lf 16040927463) (lf 16040927463)) (lf 3211625)) (node (node (lf 126455515512999) (lf 17248141326) (lf 126455515512999) (lf 126455515512999)) (node (lf 119860593524939) (lf 9076536759274302636058) (lf 119860593524939) (lf 119860593524939)) (lf 132507192074417) (lf 8855220860888101011472)) (node (node (lf 8781505959783715618958) (lf 1157540566511796298) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 119311307530437) (lf 7748398213060121411620) (lf 119311307530437) (lf 119311307530437)) (lf 139654822838458) (lf 7379454321087469649950))) (node (node (node (lf 43433863667727) (lf 9371873826633658515502) (lf 43433863667727) (lf 43433863667727)) (node (lf 16845856923) (lf 8781596009781667708936) (lf 16845856923) (lf 16845856923)) (node (lf 14832803997) (lf 7748524317148222898218) (lf 14832803997) (lf 14832803997)) (lf 3391789)) (node (node (lf 14698127515) (lf 9372063014101892137072) (lf 14698127515) (lf 14698127515)) (node (lf 125358554284229) (lf 7231862345302922264590) (lf 125358554284229) (lf 125358554284229)) (node (lf 1621361844068098120) (lf 9224416980828165046342) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3375481)) (node (node (lf 101716168319113) (lf 1157562553523453978) (lf 101716168319113) (lf 101716168319113)) (node (lf 61028197556239) (lf 93468823470106) (lf 61028197556239) (lf 61028197556239)) (lf 1135043461982748884) (lf 6862891440528599253016)) (node (node (lf 11879653521) (lf 16375881844) (lf 11879653521) (lf 11879653521)) (node (lf 135804250415315) (lf 7748524313849688014884) (lf 135804250415315) (lf 135804250415315)) (lf 140204578824383) (lf 9371783745845017919518)))) (node (node (node (node (lf 1188989885655154697) (lf 9150422822457658785832) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 12685058213) (lf 6125012661583527231496) (lf 12685058213) (lf 12685058213)) (node (lf 14564384969) (lf 134151425392676) (lf 14564384969) (lf 14564384969)) (lf 3383707)) (node (node (lf 7674566190327676371080) (lf 9371864826031473524794) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 8523341879) (lf 7748326142271943819276) (lf 8523341879) (lf 8523341879)) (node (lf 17114587295) (lf 127554758180906) (lf 17114587295) (lf 17114587295)) (lf 3293511)) (node (node (lf 10551960982613844549646) (lf 1157509776025010188) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 99135754527527676485861384) (lf 107761669537806) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1007659) (lf 9224444004624952574026) (lf 1007659) (lf 1007659)) (lf 6862873421732043227152)) (node (node (lf 103915460059301) (lf 1157555957258895398) (lf 103915460059301) (lf 103915460059301)) (node (lf 7583965263) (lf 111061009776666) (lf 7583965263) (lf 7583965263)) (lf 66528440393833) (lf 9150341751067296202780))) (node (node (node (lf 1400975) (lf 8043564137036567134252) (lf 1400975) (lf 1400975)) (node (lf 8120639543) (lf 91268592222216) (lf 8120639543) (lf 8120639543)) (node (lf 121510733439179) (lf 107763280150566) (lf 121510733439179) (lf 121510733439179)) (lf 3473689)) (node (node (lf 14429905049) (lf 9371873840927309676616) (lf 14429905049) (lf 14429905049)) (node (lf 96718788214909369626001440) (lf 7748515293456293724172) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 2105553) (lf 9076707919149887209540) (lf 2105553) (lf 2105553)) (lf 3424597)) (node (node (lf 125906229469349) (lf 725164211931660302) (lf 125906229469349) (lf 125906229469349)) (node (lf 7969930299079227113608) (lf 127552879132686) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 140203773255855) (lf 9224471042715391262824) (lf 140203773255855) (lf 140203773255855)) (lf 8043492064049366286352)) (node (node (lf 131403519221931) (lf 1157533969039278148) (lf 131403519221931) (lf 131403519221931)) (node (lf 5839167571) (lf 9224443978236673507354) (lf 5839167571) (lf 5839167571)) (lf 8389615707) (lf 9297996768450533867548))) (node (node (node (lf 13758505101) (lf 9372080991117006307372) (lf 13758505101) (lf 13758505101)) (node (lf 1531963) (lf 9224254817156718952456) (lf 1531963) (lf 1531963)) (node (lf 6241820749) (lf 137450094542886) (lf 6241820749) (lf 6241820749)) (lf 3211559)) (node (node (lf 32437673631771) (lf 9372062995410194464846) (lf 32437673631771) (lf 32437673631771)) (node (lf 9445588753034933305504) (lf 137448349712396) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16577847527) (lf 7748542346939895201862) (lf 16577847527) (lf 16577847527)) (lf 3285391)) (node (node (lf 22542605918217) (lf 1157562552718147598) (lf 22542605918217) (lf 22542605918217)) (node (lf 51132458639373) (lf 7305658335394219212826) (lf 51132458639373) (lf 51132458639373)) (lf 2007157) (lf 8043618164838932889616)) (node (node (lf 7583703087) (lf 1157555959674814538) (lf 7583703087) (lf 7583703087)) (node (lf 134704470319301) (lf 9002776810074652622884) (lf 134704470319301) (lf 134704470319301)) (lf 114852675792889672658288700) (lf 7379481342685233922078))) (node (node (node (lf 10671497359) (lf 9371765743541136310324) (lf 10671497359) (lf 10671497359)) (node (lf 4094074925) (lf 130851011411976) (lf 4094074925) (lf 4094074925)) (node (lf 6376087639) (lf 9002902914162754109482) (lf 6376087639) (lf 6376087639)) (lf 3359031)) (node (node (lf 120409073901723) (lf 2105377) (lf 120409073901723) (lf 120409073901723)) (node (lf 179226167279687) (lf 8560027918612425900046) (lf 179226167279687) (lf 179226167279687)) (node (lf 136904835915977) (lf 9224444002425929318470) (lf 136904835915977) (lf 136904835915977)) (lf 3473785)) (node (node (lf 8560118009301034123428) (lf 891802896977936420) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 114912858300615) (lf 9224137733462011756570) (lf 114912858300615) (lf 114912858300615)) (lf 1135041811574325428) (lf 6862900447727854010392)) (node (node (lf 12483739828) (lf 1157562559160598638) (lf 12483739828) (lf 12483739828)) (node (lf 14967038163) (lf 9224263839749136498724) (lf 14967038163) (lf 14967038163)) (lf 9445881518900173848766) (lf 8043708244528061857822)))) (node (node (node (node (lf 110512261177481) (lf 9371846801737359360040) (lf 110512261177481) (lf 110512261177481)) (node (lf 1396180759832100919) (lf 8559982879317617229832) (lf 1396180759832100919) (lf 1396180759832100919)) (node (lf 16711885013) (lf 9224443983734231646244) (lf 16711885013) (lf 16711885013)) (lf 3326217)) (node (node (lf 679963) (lf 8043735281518988918842) (lf 679963) (lf 679963)) (node (lf 12819325103) (lf 9002704739286475030540) (lf 12819325103) (lf 12819325103)) (node (lf 106390194915959185433296928) (lf 134151828045866) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3490121)) (node (node (lf 270365) (lf 882782501436162060) (lf 270365) (lf 270365)) (node (lf 110514274869385) (lf 108861181181966) (lf 110514274869385) (lf 110514274869385)) (node (lf 7584210991) (lf 8781695129655400267858) (lf 7584210991) (lf 7584210991)) (lf 6198808649475800924176)) (node (node (lf 6936768500368374268044) (lf 1157562554328760358) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7583965257) (lf 8781596019677272358938) (lf 7583965257) (lf 7583965257)) (lf 113643749955258445950812216) (lf 6715398554930970476572))) (node (node (node (lf 1663147) (lf 9371765739143089799212) (lf 1663147) (lf 1663147)) (node (lf 8120639529) (lf 7453250292487068925960) (lf 8120639529) (lf 8120639529)) (node (lf 122610245066955) (lf 111061815083046) (lf 122610245066955) (lf 122610245066955)) (lf 3391773)) (node (node (lf 117659959279768) (lf 9372081006510169096264) (lf 117659959279768) (lf 117659959279768)) (node (lf 1564833) (lf 8781541968785162420236) (lf 1564833) (lf 1564833)) (node (lf 1884388) (lf 8781596042767016542276) (lf 1884388) (lf 1884388)) (lf 3375457)) (node (node (lf 125356406538405) (lf 882794047180668942) (lf 125356406538405) (lf 125356406538405)) (node (lf 8560262142083443753096) (lf 9224443971639603740686) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1144046262788145326) (lf 137455463252086) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 7822194185559232315408)) (node (node (lf 131403384971431) (lf 1157536168196784198) (lf 131403384971431) (lf 131403384971431)) (node (lf 14363033811) (lf 7453232293481722200100) (lf 14363033811) (lf 14363033811)) (lf 8523833403) (lf 8043708243428550230044))) (node (node (node (lf 95118293082253) (lf 8855274920576303972398) (lf 95118293082253) (lf 95118293082253)) (node (lf 12685107371) (lf 8781541966586139164680) (lf 12685107371) (lf 12685107371)) (node (lf 6241755165) (lf 7748515309948968140842) (lf 6241755165) (lf 6241755165)) (lf 3326247)) (node (node (lf 50031738724379) (lf 9150566962934502342742) (lf 50031738724379) (lf 50031738724379)) (node (lf 178126521434181) (lf 6272586617472006963214) (lf 178126521434181) (lf 178126521434181)) (node (lf 16577781927) (lf 9002920943954426413126) (lf 16577781927) (lf 16577781927)) (lf 3457393)) (node (node (lf 89464347826477860678582280) (lf 1157532866709061658) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 112713566560397) (lf 8781397861293667696666) (lf 112713566560397) (lf 112713566560397)) (lf 1675407239156768820) (lf 7600977371862391160848)) (node (node (lf 7583703081) (lf 1157552661676752978) (lf 7583703081) (lf 7583703081)) (node (lf 16443482325) (lf 7453367401470543560740) (lf 16443482325) (lf 16443482325)) (lf 1153060609606779068) (lf 9371729702649489375262))) (node (node (node (lf 13892837519) (lf 9372080995515052818484) (lf 13892837519) (lf 13892837519)) (node (lf 8389107741) (lf 9076870015751124008968) (lf 8389107741) (lf 8389107741)) (node (lf 8523604047) (lf 8560199070791429079082) (lf 8523604047) (lf 8523604047)) (lf 3473729)) (node (node (lf 33537051025421) (lf 765686712101060616) (lf 33537051025421) (lf 33537051025421)) (node (lf 117661570236615) (lf 7453232281387094294542) (lf 117661570236615) (lf 117661570236615)) (node (lf 128108474212521) (lf 8781596046065551425610) (lf 128108474212521) (lf 128108474212521)) (lf 3219847)) (node (node (lf 8560118009301034107016) (lf 17248321572) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 131405532717255) (lf 107762474844186) (lf 131405532717255) (lf 131405532717255)) (lf 1684415537923154006) (lf 9371765728147973521432)) (node (node (lf 1482805) (lf 7748263089678137262088) (lf 1482805) (lf 1482805)) (node (lf 14967038151) (lf 8781559996377811468324) (lf 14967038151) (lf 14967038151)) (lf 1056889) (lf 9150566932148176764958)))) (node (node (node (node (lf 109962438246537) (lf 9371909852132142661672) (lf 109962438246537) (lf 109962438246537)) (node (lf 1564855) (lf 7231862342004387381256) (lf 1564855) (lf 1564855)) (node (lf 1794139) (lf 7453250308979743342630) (lf 1794139) (lf 1794139)) (lf 3244303)) (node (node (lf 14295670941) (lf 9298140900131284402234) (lf 14295670941) (lf 14295670941)) (node (lf 12819292319) (lf 9002749775282748817420) (lf 12819292319) (lf 12819292319)) (node (lf 2105567) (lf 9076897056040585953322) (lf 2105567) (lf 2105567)) (lf 3244363)) (node (node (lf 1319069) (lf 945844441829752844) (lf 1319069) (lf 1319069)) (node (lf 128106595147913) (lf 111060204470286) (lf 128106595147913) (lf 128106595147913)) (node (lf 69826438094895) (lf 137453047332946) (lf 69826438094895) (lf 69826438094895)) (lf 7600761199080276983824)) (node (node (lf 846771849111306380) (lf 1157533967294447658) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14027448521) (lf 9076843004048964386842) (lf 14027448521) (lf 14027448521)) (lf 9445854497302812360888) (lf 8043564128240474112028))) (node (node (node (lf 42333143965709) (lf 9371864818334892130348) (lf 42333143965709) (lf 42333143965709)) (node (lf 12416639129) (lf 8781415865796572561416) (lf 12416639129) (lf 12416639129)) (node (lf 120410684874907) (lf 9224281855247157641254) (lf 120410684874907) (lf 120410684874907)) (lf 3408159)) (node (node (lf 1261038684137005064) (lf 9372026965513663807564) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 1548449) (lf 8560235083095773691916) (lf 1548449) (lf 1548449)) (node (lf 16443547845) (lf 9224416979728653418564) (lf 16443547845) (lf 16443547845)) (lf 3490145)) (node (node (lf 161631833489447) (lf 909815644944941070) (lf 161631833489447) (lf 161631833489447)) (node (lf 1486237360290627659) (lf 7748371185964799000602) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 13577380161132323012656) (lf 7379481334988652527632)) (node (node (lf 7010555477762724118670) (lf 1126008769299300422) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 64327135158341) (lf 9224119724561060380708) (lf 64327135158341) (lf 64327135158341)) (lf 140204578660539) (lf 9298140883638609985564))) (node (node (node (lf 1171471) (lf 8855337970971087274030) (lf 1171471) (lf 1171471)) (node (lf 16845889723) (lf 111059801817096) (lf 16845889723) (lf 16845889723)) (node (lf 16980353243) (lf 9002893906963499352106) (lf 16980353243) (lf 16980353243)) (lf 3162411)) (node (node (lf 6107389979) (lf 9372081014206750490710) (lf 6107389979) (lf 6107389979)) (node (lf 125908377215173) (lf 84671925010446) (lf 125908377215173) (lf 125908377215173)) (node (lf 66528037642313) (lf 115462009143366) (lf 66528037642313) (lf 66528037642313)) (lf 3277173)) (node (node (lf 92919941079177) (lf 10805788698) (lf 92919941079177) (lf 92919941079177)) (node (lf 990906280989720716) (lf 7231889373497756303386) (lf 990906280989720716) (lf 990906280989720716)) (lf 136905641205941) (lf 9371873810140984098832)) (node (node (lf 11879702673) (lf 1157555961688080488) (lf 11879702673) (lf 11879702673)) (node (lf 65426915254343) (lf 8781532974780047196196) (lf 65426915254343) (lf 65426915254343)) (lf 115457138711704186634616894) (lf 8043618172535514284062))) (node (node (node (lf 26939175854089) (lf 9371873831031705026614) (lf 26939175854089) (lf 26939175854089)) (node (lf 16980091067) (lf 7305550241306580729868) (lf 16980091067) (lf 16980091067)) (node (lf 14967070927) (lf 9076707904856236048426) (lf 14967070927) (lf 14967070927)) (lf 3178821)) (node (node (lf 85837127663781805736280076) (lf 1157540562082611208) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1646665) (lf 7453250295785603809294) (lf 1646665) (lf 1646665)) (node (lf 9150666052579048063176) (lf 127556905664586) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3506557)) (node (node (lf 102816082665643) (lf 1157533967026012198) (lf 102816082665643) (lf 102816082665643)) (node (lf 131405532684431) (lf 9224254827052323602458) (lf 131405532684431) (lf 131405532684431)) (lf 136905775440055) (lf 9372080980121890029592)) (node (node (lf 1515701) (lf 6272532570977943535624) (lf 1515701) (lf 1515701)) (node (lf 8120901719) (lf 115459727441956) (lf 8120901719) (lf 8120901719)) (lf 2105593) (lf 9372080983420424912926))))) (node (node (node (node (node (lf 40134926016521) (lf 7379535391378320605224) (lf 40134926016521) (lf 40134926016521)) (node (lf 16443154597) (lf 8559928836122088685576) (lf 16443154597) (lf 16443154597)) (node (lf 5973286937) (lf 9003056033251550101540) (lf 5973286937) (lf 5973286937)) (lf 3482023)) (node (node (lf 97316511015049) (lf 8043681238323460374586) (lf 97316511015049) (lf 97316511015049)) (node (lf 4228341815) (lf 6272586616372495335436) (lf 4228341815) (lf 4228341815)) (node (lf 14967038111) (lf 9002956957358282653738) (lf 14967038111) (lf 14967038111)) (lf 3211591)) (node (node (lf 52228882915343) (lf 1157559253780561928) (lf 52228882915343) (lf 52228882915343)) (node (lf 57729259970569) (lf 7305793436785970806798) (lf 57729259970569) (lf 57729259970569)) (node (lf 909387) (lf 130855440597066) (lf 909387) (lf 909387)) (lf 5756068777307456864272)) (node (node (lf 24741897609229) (lf 1157552658723962918) (lf 24741897609229) (lf 24741897609229)) (node (lf 8781650092566125265038) (lf 8781541976481743814682) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1117028512710705334) (lf 8043492070646436053020))) (node (node (node (lf 1400973) (lf 6862972516317008347180) (lf 1400973) (lf 1400973)) (node (lf 12819292327) (lf 8781388844198808289288) (lf 12819292327) (lf 12819292327)) (node (lf 50033349713947) (lf 9076563787469136674854) (lf 50033349713947) (lf 50033349713947)) (lf 3375385)) (node (node (lf 14228553884) (lf 9371864833728054919240) (lf 14228553884) (lf 14228553884)) (node (lf 516145) (lf 93467883945996) (lf 516145) (lf 516145)) (node (lf 1777873) (lf 111063828348996) (lf 1777873) (lf 1777873)) (lf 3277139)) (node (node (lf 160532187643941) (lf 1157559254048997388) (lf 160532187643941) (lf 160532187643941)) (node (lf 128107132035209) (lf 8781596013080202592270) (lf 128107132035209) (lf 128107132035209)) (node (lf 140203773452495) (lf 134155988795496) (lf 140203773452495) (lf 140203773452495)) (lf 6862900443329807499280)) (node (node (lf 61026049810447) (lf 11408850977) (lf 61026049810447) (lf 61026049810447)) (node (lf 14027399313) (lf 137449289236506) (lf 14027399313) (lf 14027399313)) (lf 8523849851) (lf 8043618171436002656284))) (node (node (node (lf 1207006484530069517) (lf 8855392013067104190508) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 12416524441) (lf 7748515291257270468616) (lf 12416524441) (lf 12416524441)) (node (lf 9224371956933029675162) (lf 130853024677926) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3309861)) (node (node (lf 12416393353) (lf 9371927887421373104206) (lf 12416393353) (lf 12416393353)) (node (lf 1450145) (lf 130851279847436) (lf 1450145) (lf 1450145)) (node (lf 16577798375) (lf 9224444001326417690692) (lf 16577798375) (lf 16577798375)) (lf 3260777)) (node (node (lf 126456052383911) (lf 1157555955648282638) (lf 126456052383911) (lf 126456052383911)) (node (lf 1679437) (lf 9224110711864247484442) (lf 1679437) (lf 1679437)) (lf 132507191877809) (lf 9371729694952907980816)) (node (node (lf 8781505959233624260750) (lf 1157552661139882058) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14564368595) (lf 8560054952304818077732) (lf 14564368595) (lf 14564368595)) (lf 68727732084829) (lf 9150341752166807830558))) (node (node (node (lf 1215997190170869775) (lf 8855419035764380090414) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 9224227824150619963546) (lf 127552476479496) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16980353229) (lf 8560181056392919564330) (lf 16980353229) (lf 16980353229)) (lf 3391797)) (node (node (lf 120409073885339) (lf 9372081028500401651824) (lf 120409073885339) (lf 120409073885339)) (node (lf 125358554316997) (lf 7305649321597894688782) (lf 125358554316997) (lf 125358554316997)) (node (lf 1621361844068098088) (lf 130855172161606) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3408249)) (node (node (lf 128104984289417) (lf 765702107411333156) (lf 128104984289417) (lf 128104984289417)) (node (lf 52232104501263) (lf 8781415875692177211418) (lf 52232104501263) (lf 52232104501263)) (lf 1135043461982748852) (lf 8043483061248158040088)) (node (node (lf 16174686377) (lf 17248977012) (lf 16174686377) (lf 16174686377)) (node (lf 14564384979) (lf 8560181053094384680996) (lf 14564384979) (lf 14564384979)) (lf 9445881521099734106334) (lf 7600959365160463040542)))) (node (node (node (node (lf 1188989886728896521) (lf 7600959370658021179432) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 16443154597) (lf 6272586614173472079880) (lf 16443154597) (lf 16443154597)) (node (lf 16711885015) (lf 135250937036836) (lf 16711885015) (lf 16711885015)) (lf 3178761)) (node (node (lf 7674638256168252850316) (lf 8043708259921224646714) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 4228243487) (lf 8559982881516640485388) (lf 4228243487) (lf 4228243487)) (node (lf 778329) (lf 8781695107665167712298) (lf 778329) (lf 778329)) (lf 3342663)) (node (node (lf 14966579343) (lf 747686058225090572) (lf 14966579343) (lf 14966579343)) (node (lf 114912455614661) (lf 8781532962685419290638) (lf 114912455614661) (lf 114912455614661)) (node (lf 614443) (lf 9076897073632771997770) (lf 614443) (lf 614443)) (lf 7600743184681767469072)) (node (node (lf 95119232770189) (lf 1157559255793827878) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465169) (lf 9224281848650087874586) (lf 5436465169) (lf 5436465169)) (lf 66528440393817) (lf 6420241642551826022428))) (node (node (node (lf 1663119) (lf 8855220876281263800364) (lf 1663119) (lf 1663119)) (node (lf 3825639449) (lf 8781397851398063046664) (lf 3825639449) (lf 3825639449)) (node (lf 138003542139091) (lf 8781532975879558823974) (lf 138003542139091) (lf 138003542139091)) (lf 3490073)) (node (node (lf 14429905055) (lf 9298239987019668127816) (lf 14429905055) (lf 14429905055)) (node (lf 1564861) (lf 107761535320076) (lf 1564861) (lf 1564861)) (node (lf 1712289) (lf 9224281871739832057924) (lf 1712289) (lf 1712289)) (lf 3473749)) (node (node (lf 125906229502117) (lf 1157509776159227918) (lf 125906229502117) (lf 125906229502117)) (node (lf 8560226109437932765320) (lf 130851414065166) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1144046262788341966) (lf 9224480049914646020200) (lf 1144046262788341966) (lf 1144046262788341966)) (lf 6420241635954756255760)) (node (node (lf 131403519221903) (lf 909834885526011972) (lf 131403519221903) (lf 131403519221903)) (node (lf 6107603027) (lf 9224480007033692536858) (lf 6107603027) (lf 6107603027)) (lf 8389615675) (lf 9371783744745506291740))) (node (node (node (lf 11611119757) (lf 7600896323561772761134) (lf 11611119757) (lf 11611119757)) (node (lf 67624059232283) (lf 7453376393276635529224) (lf 67624059232283) (lf 67624059232283)) (node (lf 8389369941) (lf 9224443984833743274022) (lf 8389369941) (lf 8389369941)) (lf 3227943)) (node (node (lf 50029859676187) (lf 9372081009808703979598) (lf 50029859676187) (lf 50029859676187)) (node (lf 1613893) (lf 9224443970540092112908) (lf 1613893) (lf 1613893)) (node (lf 16040911047) (lf 8560199086184591867974) (lf 16040911047) (lf 16040911047)) (lf 3375473)) (node (node (lf 57727112241189) (lf 738678859909857306) (lf 57727112241189) (lf 57727112241189)) (node (lf 12249052440094493409292) (lf 7748380193164053757978) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 68727597867093) (lf 7527172381168909221904)) (node (node (lf 3288702993) (lf 1157559258209747018) (lf 3288702993) (lf 3288702993)) (node (lf 14295916741) (lf 9076563786369625047076) (lf 14295916741) (lf 14295916741)) (lf 14020102025499227422780) (lf 7600842271570151194654))) (node (node (node (lf 11745239183) (lf 8043618184630142189620) (lf 11745239183) (lf 11745239183)) (node (lf 4094074909) (lf 134149546344456) (lf 4094074909) (lf 4094074909)) (node (lf 6376087583) (lf 9076689890457726533674) (lf 6376087583) (lf 6376087583)) (lf 3350935)) (node (node (lf 14698373275) (lf 725156514947497992) (lf 14698373275) (lf 14698373275)) (node (lf 179226167328839) (lf 90169483231246) (lf 179226167328839) (lf 179226167328839)) (node (lf 128108608430249) (lf 9224480031222948347974) (lf 128108608430249) (lf 128108608430249)) (lf 3506553)) (node (node (lf 8560081976655523119240) (lf 1157533966891794468) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 131405666967755) (lf 7305793443383040573466) (lf 131405666967755) (lf 131405666967755)) (lf 9298276040562678857908) (lf 7600770210677578252312)) (node (node (lf 1491124) (lf 5239505895649074839560) (lf 1491124) (lf 1491124)) (node (lf 135804116164807) (lf 7748542328248197529636) (lf 135804116164807) (lf 135804116164807)) (lf 2105473) (lf 8855364983772758523934)))) (node (node (node (node (lf 110512261243017) (lf 9371864816135868874792) (lf 110512261243017) (lf 110512261243017)) (node (lf 12416639143) (lf 84671522357256) (lf 12416639143) (lf 12416639143)) (node (lf 14564368537) (lf 9224471005331995918372) (lf 14564368537) (lf 14564368537)) (lf 3178765)) (node (node (lf 12147990681) (lf 9150548933142830039098) (lf 12147990681) (lf 12147990681)) (node (lf 12819325087) (lf 9076491715581447454732) (lf 12819325087) (lf 12819325087)) (node (lf 1827037) (lf 135251339690026) (lf 1827037) (lf 1827037)) (lf 3539273)) (node (node (lf 270361) (lf 1157532865769537548) (lf 270361) (lf 270361)) (node (lf 128107132035271) (lf 8781541969884674048014) (lf 128107132035271) (lf 128107132035271)) (node (lf 69826572574799) (lf 9224416987425234813010) (lf 69826572574799) (lf 69826572574799)) (lf 6420169578360718196752)) (node (node (lf 846773498580123812) (lf 882798996258062378) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 5436416017) (lf 127553684439066) (lf 5436416017) (lf 5436416017)) (lf 113643749955258445145505848) (lf 6862972507520915324956))) (node (node (node (lf 909820593553129612) (lf 8043618180232095678508) (lf 909820593553129612) (lf 909820593553129612)) (node (lf 8120639513) (lf 7748398197666958622728) (lf 8120639513) (lf 8120639513)) (node (lf 138003676356819) (lf 8781559997477323096102) (lf 138003676356819) (lf 138003676356819)) (lf 3440925)) (node (node (lf 14362787992) (lf 9298086866831360507980) (lf 14362787992) (lf 14362787992)) (node (lf 2105535) (lf 7748542315054057996300) (lf 2105535) (lf 2105535)) (node (lf 16443580645) (lf 9224317900536851087428) (lf 16443580645) (lf 16443580645)) (lf 3408225)) (node (node (lf 125356406571173) (lf 1157532865903755278) (lf 125356406571173) (lf 125356406571173)) (node (lf 1663051) (lf 6125057707475405668378) (lf 1663051) (lf 1663051)) (node (lf 1144045712428351662) (lf 9224480056511715786868) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 8043555114444149587984)) (node (node (lf 131404458746027) (lf 1157552660871446598) (lf 131404458746027) (lf 131404458746027)) (node (lf 14631469267) (lf 7748380198661611896868) (lf 14631469267) (lf 14631469267)) (lf 69827243499579) (lf 8043744272225569259548))) (node (node (node (lf 112710479126669) (lf 9297996778346138517550) (lf 112710479126669) (lf 112710479126669)) (node (lf 16845873339) (lf 9224263824355973709832) (lf 16845873339) (lf 16845873339)) (node (lf 8389369885) (lf 8560172049193664806954) (lf 8389369885) (lf 8389369885)) (lf 3457321)) (node (node (lf 3959676955) (lf 9372026971011221946454) (lf 3959676955) (lf 3959676955)) (node (lf 178126521466949) (lf 7231817309306648477710) (lf 178126521466949) (lf 178126521466949)) (node (lf 15503777959) (lf 9076707920249398837318) (lf 15503777959) (lf 15503777959)) (lf 3482023)) (node (node (lf 89464347826477860678565896) (lf 1157536165243994138) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 990906280989769924) (lf 9002758790178584969242) (lf 990906280989769924) (lf 990906280989769924)) (lf 1675405039931916340) (lf 8043699229632225706000)) (node (node (lf 7583703057) (lf 17248698450) (lf 7583703057) (lf 7583703057)) (node (lf 16443416773) (lf 7748515306650433257508) (lf 16443416773) (lf 16443416773)) (lf 1153060609204125884) (lf 9371765731446508404766))) (node (node (node (lf 9346855575561) (lf 8043618185729653817398) (lf 9346855575561) (lf 9346855575561)) (node (lf 12685107381) (lf 9224470989938833129480) (lf 12685107381) (lf 12685107381)) (node (lf 6375989279) (lf 111062083518506) (lf 6375989279) (lf 6375989279)) (lf 3506497)) (node (node (lf 51129237069837) (lf 1157532865501102088) (lf 51129237069837) (lf 51129237069837)) (node (lf 126457663258823) (lf 91268994875406) (lf 126457663258823) (lf 126457663258823)) (node (lf 136905372803241) (lf 9002956974950468698186) (lf 136905372803241) (lf 136905372803241)) (lf 3391869)) (node (node (lf 1400875) (lf 765703206922960934) (lf 1400875) (lf 1400875)) (node (lf 131406606491851) (lf 8781532969282489057306) (lf 131406606491851) (lf 131406606491851)) (lf 1684412239320891446) (lf 8043618169236979400728)) (node (node (lf 1387172460931514421) (lf 8559919828922833928200) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 16577716439) (lf 9002920925262728740900) (lf 16577716439) (lf 16577716439)) (lf 1056881) (lf 9298140884738121613342)))) (node (node (node (node (lf 109962438312073) (lf 9298239969427482083368) (lf 109962438312073) (lf 109962438312073)) (node (lf 16577454263) (lf 7305649318299359805448) (lf 16577454263) (lf 16577454263)) (node (lf 67626206978075) (lf 7748398214159633039398) (lf 67626206978075) (lf 67626206978075)) (lf 3293455)) (node (node (lf 12080873624) (lf 9371927876426256826426) (lf 12080873624) (lf 12080873624)) (node (lf 17114325175) (lf 7231871351402665394188) (lf 17114325175) (lf 17114325175)) (node (lf 1826977) (lf 9224480015829785559082) (lf 1826977) (lf 1826977)) (lf 3293515)) (node (node (lf 1319065) (lf 1157540562351046668) (lf 1319065) (lf 1319065)) (node (lf 128107132035269) (lf 8781559984283183562766) (lf 128107132035269) (lf 128107132035269)) (node (lf 140203907735783) (lf 9224444009022999085138) (lf 140203907735783) (lf 140203907735783)) (lf 8043483056850111528976)) (node (node (lf 846773498580074636) (lf 909820594022334506) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16174948559) (lf 9224416956638909235226) (lf 16174948559) (lf 16174948559)) (lf 9445854497302812229816) (lf 8855220867485170778140))) (node (node (node (lf 42334217707533) (lf 7822347323339725979692) (lf 42334217707533) (lf 42334217707533)) (node (lf 16711622839) (lf 9002776794681489833992) (lf 16711622839) (lf 16711622839)) (node (lf 138003407855771) (lf 115459861659686) (lf 138003407855771) (lf 138003407855771)) (lf 3178789)) (node (node (lf 1261056277933719577) (lf 9372062994310682837068) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 2105533) (lf 115458116829196) (lf 2105533) (lf 2105533)) (node (lf 16443547813) (lf 130855037943876) (lf 16443547813) (lf 16443547813)) (lf 3514795)) (node (node (lf 161631833538599) (lf 1157536164438687758) (lf 161631833538599) (lf 161631833538599)) (node (lf 13893214411) (lf 8560027925209495666714) (lf 13893214411) (lf 13893214411)) (lf 111225898279995991730552880) (lf 7527055287578597376016)) (node (node (lf 8781505959783715651750) (lf 945866977925742625) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12544200349672429731908) (lf 7231889378995314442276) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 139654890217690) (lf 9371927859933582409756))) (node (node (node (lf 25840603766799) (lf 9371846805035894243374) (lf 25840603766799) (lf 25840603766799)) (node (lf 138001528610987) (lf 8781559980984648679432) (lf 138001528610987) (lf 138001528610987)) (node (lf 14832853149) (lf 9076680883258471776298) (lf 14832853149) (lf 14832853149)) (lf 3195179)) (node (node (lf 10671595675) (lf 9372026973210245202010) (lf 10671595675) (lf 10671595675)) (node (lf 125908377247941) (lf 8781343811501069385742) (lf 125908377247941) (lf 125908377247941)) (node (lf 66528037642281) (lf 9224317901636362715206) (lf 66528037642281) (lf 66528037642281)) (lf 3211639)) (node (node (lf 128104447402149) (lf 17248239642) (lf 128104447402149) (lf 128104447402149)) (node (lf 1695823) (lf 7305676349792728727578) (lf 1695823) (lf 1695823)) (lf 136905641074869) (lf 9372026932528314974224)) (node (node (lf 11879686313) (lf 1157559260223012968) (lf 11879686313) (lf 11879686313)) (node (lf 65426781003847) (lf 9002893903664964468772) (lf 65426781003847) (lf 65426781003847)) (lf 115457138711704186097745982) (lf 8855274911780210950174))) (node (node (node (lf 44531361898505) (lf 9371900852629469298742) (lf 44531361898505) (lf 44531361898505)) (node (lf 12685058221) (lf 7748272099076415275020) (lf 12685058221) (lf 12685058221)) (node (lf 17114587355) (lf 9224281857446180896810) (lf 17114587355) (lf 17114587355)) (lf 3195205)) (node (node (lf 10478164998020239958028) (lf 1157552656710696968) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 48933166964805) (lf 7748398200965493506062) (lf 48933166964805) (lf 48933166964805)) (node (lf 9150666052579048063144) (lf 8781695125257353756746) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3359103)) (node (node (lf 11745468587) (lf 909818394999078950) (lf 11745468587) (lf 11745468587)) (node (lf 8781650092566125297862) (lf 7453376403172240179226) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 136905775308983) (lf 6346391615862070296604)) (node (node (lf 12685058213) (lf 7231763262812585050120) (lf 12685058213) (lf 12685058213)) (node (lf 5973385289) (lf 9002956954059747770404) (lf 5973385289) (lf 5973385289)) (lf 2105585) (lf 9371720700947792756776))))))
set_option maxRecDepth 524288 in
private def p21242 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x220c26e8055106a17bc0e885410da61814315820f0eea08dc08b8405017d01562fc85ff110217f4441808510f213742fd888505920afc02a855110da276c16d8197832e009c0cf42db8bfe17f4097812b0a05015602a89e6841f015416d85f90bfa220c2fd888513ce154404d886c80ab0b6c2fc85ff110217f4441808510f213741ca85fb110a17bc2a6820f096e159c02a883503a209cc2a086d10c061bdc2e88457013a1e8a02ac20f096e17f42fd85ff010a13f42b384cb0a06153416d85f905920b1415f8d8b025600040cf8dab007217e42ff88810bfa220c042887909ba10141ca85ef046e16643748605069e045c31187a300aa1d240eb8082869f17e42ff88810bfa220c042887909ba10142fd88850bde36ba16dc5fb0bf222142fe888310fe153c16d820f8bf217fc440808510f217f444184dd13b502162568085000212a42b2833309b615bc16785f90bfe2204107887b072217ec44284530bde0b2c16487d700720d3c35086030da215040eb8749100b008c04845658aca1f5e2fc820f10f6021400084ad05960b243eb456f8bf2083c43d8085000212b416582c90ade1f5e0498dbd0e9115be0428001095212b419685658bf2021400084ad05960b2401280230d6a02444a287d70e92018443e82f10171083e25684a31afa17ec2fc88850bfa220c43f854f0bfe2204107880509be276c16dc9e7096e1592107c085000217f42fd84ad09520b241628db113ce36ec26d833502ea0b6416d820f0add36ee6d889e7095a128c4ed84f50aca0b646dd835c8acb17f42fd85649b7712b425182d91b6700a41ab4db18bf217f444185fb110a12b4251854f10fe35f616c835700520d72042c9030bf217fc44085fd1106021426f88051b6236cc00b80150eea1d2408b8409073235f443d8dbb1b7b17e425182cb05920afc491803d007e1e8c41a81010062066a6bec5f90bfe22042fe8883010a137c40280150e92005c3ba8db31b6212b425182cb057e36f41ae835b05b20b6c4918d7d106a00ec3d18dbf806604026bec5f90bfe22042fe888309be20142fd82c9057e067c6be812b0add36f62fc85ff11020e642fe88830812045c6ddc0391367020c29dc6230c0a18ac06040858bf217f444185ff110217ec44285ef1206276c18e83251b62021436986050dd236cc29d887f0a9e10042cc453b8bf217f444189031b66276c18e8325136626e417e83bb0a760ff46dcc2ed1b6f0b546dac67d0d0936ce11a8237100a005c3ba453b9206276c18e83250bf217fc4408db1010a1b4c30286e90c5623b42fe88830bf622142f785990aa221b40608daa810b17e42ff88810bde12b4251849d0a8214ec1c8838d0732144443d887d0e920d7404283869b6307540eb8805002a1d224e2c42b138936be13a84570b3217443738dad8df21bda6d5c09b0ee91aae2a78401089e16641e086ab0dcd36a63418d59025136866b5813c8d03191c324c6b30d011806324860105ad13be27784b49afb17ec2fc88850bfa220c43f854f0bfe220426e887909be201400b8da11afa0292305c60b0c61369e2e886fb0c0a19a40fb4da581aa16c44b24da39352248c0c389749b4300c41658da1005a1ad26d0c9270162031401689490bf212b416582c9120e024403b87489b3f09940f94d9d9352278c0d2898a9a9312fc6a44d9b844a160a6ccc4cf05f5365e09d8d61801e192c307c6f30c1d195632a8d6105d9365613185c09b27117c07281009b0b0a5c07481108897112c2368d849b17077c095816a9b0b361407f4a9f893a17e46c546ff9546068c54f46b5856e127408845dd892a177437f86b48ed7018c030876a9b2307640cd454b8bfe0e942a549139226245c16647738bfe152a3b7c76f00be1dca3f3c67105591f363f3806300c21f323f3c7e700be216a6c7c16b02ea132c0a44d8d825605d26c5c531070d362630586c09b0f18143744d85892a18d437c86b68ccb1be433246ab8df21aaa35ec6090d7a125237fc7010dfd360e20c85a092d725ac4b482cc9b0312e41724d7f84ba086c0f944fb89f6168a6bec1df04fe04ac0ca4d7b81fe07e431b86eb0cd135e626584b49aef119c2eb4d758416056c09a4d738a8a14ca406c205013d202e14a82668c3b01ac30e8688900f133c25a46e1899a12d2367c64f0c3b1b8430e46a38bc213342c44675899e132460245b98bee14fc15686d50dae19d22dac3cf076d16be36787010d4516b62fd85f90b5a16bc2da85b911c116ce2ff85fd101a201c26e880a8b5b17ec2fc85b3113e16b445245b38b66169c44e4d719aba0baa6b7c6b30d19359e6b3895e9adb04ec0938d6b8c7e192a6b4c0c50141359e2fd85f90b82098c4d48d670a1e272a6b3c0950bf617e42df843b13ad180630086829acb180432a4d638caa0bbc6b0c6010d1d186e37a861a9abf0fc405c4d5d8d1a1acc3294d5b898a13f234ec6e10d3927664b0809513b1356630086489aaf02544af4d558c7e1972354c6b30d51354e01f89228d4f1b343534d51829e049a6a7c1a9027d353618082ea9a970f342b2463f8de618fa30bc6f30c2d35262fe85fb040e159a34fc6b30d3d351e1f882fa9a8b0bbc6a1c6870d3519f6379867c9a8317f42fd82090acd1a1e37a86868cc31b843304d3f87e20ee269ec6f50c9934ee2ff85f9036a14c269cc2f10655) (ReplayFast.packedGroup 6 0x3f446b83fd0d6e18f42fd88e708ae045402885ef00f20a941168055015203143fd8473092a043403f807b11e101e637385f90bfe01e443985fd11ca03f446b83fd00fa19c42fd88e704ea04542f782ad021616542b9805501521fec14481eb114501f62ff85f90556074c0e78821109617e42fe85ff11ca17bc08580c500fa166207ec5f90bfe01e443986e70ce217ec4738275022a01442fe88e50bde12b416582c9015602b43fd8055045a0a2c156810b018a026c04988d10ebe10040e981cf0b322084425807d89b620d203cc6710c7a18a42fd85f90bfe239c13a811500a217f447285ef095a0b2c164823101fa1dec07f848f07fa235c05580ad0ff6015414582ad021a0174047875f00fa17fc2fc82a700f2043405587fa80fb17e42ff85fd11ca03fc20288b107fa235c247862901fa1dec11886710c7a17ec4738275022a01442f780ab015a1fec02a828b055a04340e9807d1042005c47840ff8bf217f42ff88e5046217ec47385510bde1b9c2cc862901fa1dec35b80ff09b617e42fe85ff11ca08c42fd88e70aa207d413a8457022a03cc02885ef095a128c24e82cb05920b1406280930ebe00f4139856511621d241cb8175092a048c05381f910da19a41e786050c6e1bec07d85cd0192108c31d4565895a12a419a82d9014d03fe26d85f90bfa17fc47282310bf6239c2a8827508ae014416482c50dd2031409188f102ea054c41040fd8462045420480be80a317ec2fc85ff11ce17f4472803901fa1dec08b8409046e21c42fd85f90bfe239c2fe88e501fe21cc2a8805108a6279a1c9c5fd0bf2135431040ff8aca17e42fe85ff11ca03f43bd82370812045c01c85fb11ce081443f80230d56030c314862b0c06181431a862301fe1f04027804900a2212c3af805b039e0e4c04146ab8bfe17e425682cb05920b14000817501222084001875e8acb17e42fe85ff11ca03f43bd823709b6082401280290d56159446846ab8bf617e42ff88e70bfa23942f784a3093a153c3558963139e0eac213844511bd15962fe85ff0bf221fc47280fd0ef608dc2048117007217ec473809d0aca1f0232bc62d0dae195a3ffc1170ffd21fe2fd85f90bfe239c22b844f0f820274468487b8bfa17ec6a548798dd618aa438c7c108ae159607f8565017d19ce33982ac8f470b2c01187a28c77169422388de8c6717fc2fc84ad153e14d2306c11713651826468809d10e50f0e25d84fc81fb00e42ff85f90bf6239c2fe88e5095a128c1658023004a00a443886b50f821fec08a845701fe18dc30286ad021603f443d805508a602b41ab88d7059e0f5c1fe83c311a1042e2fd85f90bfe239c2fe88e50a9e1544468809b10e503f62fd85f90bfe239c13a8457022a17bc251849d051621e407e86330c721834304863b0dfa042c2e6846f0b4a112446f48798bf217fc251849d10f121f6380866c90f717e42ff82cb0d6a1fec251849d12c621e606788df1ace1122438c5fb0bf217fc47385fd11ca0144229809911a2153c4f3486d8bfe17e425684a305960b2415f8359068200bc019833f11be023c08086b511961d7c3e087fb00c2033c497483d8d7e18ba37cc4e10df11dd64db89c706c22772310c2290b0503fe13a80fe810b188404289ad060a26c23a4c5ff0bf21d2426e87748e9317fc2fc8749116120d616482c51b190d3e26f834e902f128c16582bf1b7e028240ac62b0dd61ae2402c0c50ef91ffe061856501fd1b7e37a86de80e70b2c0a480b100e61ffa401c2cb05f602cc03a87ff81be1ad23ebc4ad05960b2417b801b009201c4047445388a608243d9c22103dd114e2a6805b0bfa17ec2fc85ef05920b146a482091a82065c25b816d13b6262c4ba814f1046209440187ff08a609b41188da68f47009435a4779818a02da310c085060e18823bac4e310411d6625f81348e93137c40a46f9800e23fa37bc5fb0bf217f447485ff11ce12b42548335116a137400288fe8d4317f42fd85f911d215cc46e46818bf617e425682cb05920afc049819f0ec2354c4264621860626da2b7c2290b09074619282e2812f1a04093405b83a2016c1398039000215bc4f384b71a81016e13986a1059618841108197004a008c02d86b50162025c0f7462192061a844ba85f905920b1437b42738d4217e425182cb05920afc0cf883d1b4618843ac82db04e61eca37bc16b1316053440b46218d4217e415f82c9033e20f46d184ad059600b404745cb829a261a1a7c00311fd074635081970d4217e42fe88bf0bfe22f425182cb05920b1415f883d13b6137426f88a7102e05d400080150eb20b6c3d981d11b4609ce018810083a317fc2fc88bd0eb20e642fd88c1107a23b413981d10bde00e42b78083004e00a40128621069e180c37b85ca80b712b416582c9100a016a374c1151af51b4e20480c28d4317e4350820510e11b4625d85ff0bfa132c0af84fe8d4317f42fc88bf0bf623042a88d4913cd181e2fd85f91b29174634081248adf17f42fc88bf0bf623042a8854f10e222e404e809b0f661de408a845704ea03fc20482370186159631a86f90c51140e30386d4869f16942fc85fb1182128c24e82bf056e099c224888d0b6222ea0cbc2c9057e065a16dc0f3030a00ec02d8922841f140c2598500810b23ec47b830111fd01562fc85ff1102021443c83950bfa)) (q (ReplayFast.packedGroup 6 0x1df40ae87610232015c0ea80010bde0b2415b85930b22030c317862b0d7e1bac36c8623010214f428881c510d606a44c54157807a230203cc5f90bf61d8408c804d00ae075400081230bfa23a402885ef00f2144429f86d50db61b5c33d862d0cb6041c412801706921df2083c23502ad01e6024804d063a01e40ae80c5003101e64ee89430bf617e416482b700f2261a026c00100920ba42fd85f90bfa23a402885ef05920adc45a839509ba101418586950d7e1b6402c8943009a1d8400e81d702ba14fc4c380c18a2201e60d48604809b012402c85fb0bf222d416584ad0592023c041807909820132041c049095a127404182f505f200a42678384809b0134171407980a217ec2fc85fd11d213740fc84a9094626c41ec807911a5020e1f8804880f317ec2fc82d1009a230202cc5ff0bfa13241e1404980b20b2415b85f90bf612b4165804901221d8424e83870c06070c4678031022201e43fe40598bf217ec25682c905960124048876101820aac04184cb00b20afc69d81951b462132041c0830bf217ec25682c9059601240488761055612e42ff85fd058a041c0b584c509fd03062fc85fb095a0b24165804901221d842ff84a9093a0adc06083330da2041c2628633037a14bc0aac0350701030602c85f90bf612b416482cb009202443b085fd11d2014445a84dd0182250c47f80771241030604184c10bf217ec25682c90596012404887610bfe17f436880c0810701642fc85fb095a0b24165804901221d842ff85fd09520cb404188b5010a1b4425d80c19ab6041a041c4ad0bf617e4251835d0d02230202cc5fb0bf21e8c3fe85f90bf612b416482cb009202443b0849d00520e0403c88ce809317ec2fc85fd11d20144000804909ba137c45a882503aa005c00a877d0ec2045c11b8409073226cc2fc85fb00a217f4474804909ba22d426f8825002a1d8400b81d5000201640ae81070a2201441cc85fb0bf217f4474877d081208dc08b85ef018618bc35f86d90a79016601c80510bf217ec2fe88e90092137445a84df104a00543b08399002e1df42048237022e12b425484db0656075400082cb0946127415f80c30c561bac311808100b2028440b81010702037c1cb88ce80b300e42fd85f90596128c16482bf05b2230401e803f0f8621340808031032901262fd85f90bfa23a4060848f01820754186832500ae17e42fd80490ec2046400080590d7e189404181610db619ec32d862f0bfa23a40aa8825002e1b4c3be416180a217bc2a04155807217ec2fc84ad09460b2415f815702460d740cf88c1007e213202cc5f90bf601243b080c1061a015c0ea80010bfa23a402885ef0cb21b6429f8511020e04e40b08825046a0552024c0c1000217ec2fc85fd11d20b2c25682c9011e005400988250efa08d42fc85fb009a23042fe88e9081200e4024804b0f86213422a835480af00042fd85f90bfa23a402882cb095a0b24249849107320e443b088c1011e0054009805900ae00e4412877d109a1f0c11a835584e21ffa186c0c103aa01442fd85f90bde0b2c25684a9093a0b244a1832b136e0c341b3853f07320e341c88761119e2304047835507010d9e00085fb0bf21b5436b88050c5a23ac2fd85f90bfa23a41a4c2370da5075602885fb0bf207540eb8825002a1d82060c5fb0bf20304402430d8bf617e4256849d0a220da41c388ce820f12b424e82c9056e1822060c5fd0bfe02ec060820f02c21882060c5fb0bf217f447485ef046e22d42028001022e030431786bf0dde165c2b88051072a18c433d869706161b0416584ad093a0adc4a1830d092a041c1b387fd119e04440198380820f250c2fd85f9095a12a424e847708e611bc08388cf11ba23844ad8381087a0fea186c0510bf617e445a8395000217f44748405022e08dc06086310cf61a5c18680bb059612b4164801b011e013401488c10692271a310c01b095a0b24165808f0bfe17ec2fc849d056e00a40138381037a21ac29a8d9c8c130e1c0e286028c0b071443546038bf617e4467805110d6146c2fd85f9119e17fc435853500c6251a2ccc11701810d3e3b0834f104915464e3844512b6153e21388e0891f08d411b882508a7005c3be41f9895a128c2298d41096612f46d981f8880312dc26384b4872f01843fe42ab80a217ec2fc84ad09520b2416281750666209437c88b4854b0fc40594289897a21ea139c6fd0d7e18e2118c4c9066907e625684a3096a12f41ae410b82161efc3d780db0f15042e08587e5019e227a0e7c20903e1043606d896480ab015402d410b81aa03343fc40ff897a12d203fc5f900fe1e8207ec4cf0a5d01fe2fd85f910d621a46d2885880fb03544b240558bf20b2415f89230336015439080410e71015601e803f0f25014615f805109460b2c2fc85ff00aa1f0403e8453020212b4019835a80fb279c2fc85ff00aa1f042fd88e70bfa23942a785510c1101ee015810080f301844a240558bf217fc02882bf059201540cf884b094612b403c835b006a368a03cc05500a217fc2fc82c9057e016c0cf884b0082248a02ac12300aa180c33385fb0bf217fc47382750bfa239403c820510e501e62a8823103f101562fc85ff022a17f4472862900aa1dec2048237017d015602885f90bfe12b416582c900aa1d7c062809280ab17e42fe85ff11ca) (q (ReplayFast.packedGroup 6 0x23040cd884d1246010403d87c2802f128c009802b057e0b2c0118101095a0b2400b802d005e014c04984ad09460d6c02a405389720c941ad82e2809b195409e401780a6004c02e85fb0bf217f44748051059612b425484a3057e008c01581010f86045402684dd09be22d44128333002a00040ea80170ec21df41cc8237081214ec040404d8bf617e4251801300460afc165802b020200b41648921134a015c1e780a7040a25cc0ca804c80af004c01789c70056256c2fd85f9094612744ea84450a9d014e16780130bf617e42fe88e900a217bc16584a3093a0afc1748053116a0e5426e8405061223ac34886930dd61b5c35c86af00462484015802f12b604044e387c301ee125421088e1088a0eac1e783bf11a5014e18a82c5059217e42fd85fd11d2014402b84df104a05cc0298073840a1eca02bc013062a014c2fd85f9059612b425182c9057e08140118093124200ac3b081010f8615940ab4053802617ec2fc85fd11d2014416482c5057e05d441284df12e6008c0168921032a2694026c1871099004e00989448093174416a4013809217ec2fc85fd059612b424e82c9056e0134029831d01221d8402b8013022202ac05488850b0a1a844848077004a24a2009c01300920134029831d06260b2c2fc85fb095a0b24048876109460adc3fe805f00c221ac4678073038a06f41ba83571182009c34040738bf617e43fe804d009212b416482cb00a60c74048876100c2233c1788059844202e202bc013058a0b24024804d00a60c742fc85fb0efa12b416580910ec20c4c02b8079000620940b5813900ee17f44748409046e046424e82b7044202fc44280b10c4e18ac08887010dd60324336863704260a8c14380f9114a03843e140578bf617e42fe88e90efa102411b8049009a014c18e8051095a0b2416580910ec20e640eb81190992136c17485ef093a0adc1d583f11a8e02fc46e80b30c4e18bc08887010d7e1ac436c83e10a7e11b428888e1087a0e12029c04d0bf617e42fe88e900a2014c26f882500a2004c16482c502ea01242fc85fb002a1d840ea8057000217f447480170efa102411b85ef0232030c31786bf0db214f4288816d09ae0b2c24e82b70442052405881c300620442029c04d002617ec2fc82c9058a25cc029877d018a23fc0ba80590b962092029c5fb0bf217f4474840900a5016600981f913be01242fd85f90bfa23a416482c509ae0e4c11089e1028e163c0ba845300a70164000805700a5016600985fb0bf217f44748051059612b416482c5012205d41a740538bf617e42fe88e9046e23ac02885ef11fe030c0ea862f0d7e1b642a0404d80920ba42fd85f90bfa23a402888b5072a1374202804d06161a4c36b862d00a623ac02c877d046e030a02cc5f90bf601442fe88e9116a13740268053018a23fa029c5fd0bfe012426484fd09720be40fc84a909460fc403c83d9018a1f5c050404d8bf617e445a8013009207e42fe88e900a217fc16584ad0952128c16482c5000202443b0811903ae01dc00280070efa20940ba84c905f20bdc27e83f1015602b425c87fd110a0f64116828b11a6013448b8927077a247a026c0510bf617e42fe88e909ba0e5400984ad0946127415f82b7004a065c0148027109a0e1422285110b7e16e413382691149004e02485fb0bf217f44748051059612b4251849d0592004c0488761009a014c45a805909ba250c03b892101060094014855113a9014e03980bb009a01240fc85fb0bf217f447485ff05fa014c26484bb062613fc0a58107129224dc00886150cde1a0c16a8553040a21d2083c1070bf617e402684ad05920b2c00980910ec20adc03b89230f46009c3fe81bd00be21aa029c10700e617ec2fc804d095a0b24165801301221d842fe88e900a212a4162833502e6130441281350266137c04d894305ce01dc0298920820f01cc2fd85f9009a014425682c90596004c04887610732046402481f90bfa23a42f784a9093a0adc368833502c20bc446e83fd046a044406f80e9015203ac3e188a50b0a2384135810700ee112a11ac4c10da201cc2fd85f9009a12b416482cb002602443b081f90bfa23a402887fd017208a4083807700be21ac0a08825026a04cc26f809b1242014c17341618da2012426b80730bf217ec25682c90596004c048876103f217f447488cf05f602ac1fc87fd00c2041e4a489430b1a252a039c5fb0bf2013425682c90596004c04887610092127415b877d000a000c45a8825020e135c0af86f7046a0bc43018141016201cc0b04235895a0b241658091093a0adc059880302c304443d180a100620b6402a41078bf217ec25682c90596004c0488761023217f44748409046e02fc31786bf0db20134001882500a20e640eb85ef058a05cc26d8540809b004c024804d09760134060c4c9096901e647b81f9120e17ec2fc84a9094623f41ec83bd11a501360fc89070bf617e42fe88e900a20b2416288ff09be1634412890902e60fe42b74013824617ec2fc85fd11d20144000804d03aa01e400a8013104a1df426f8235020e045c2048657018501e6026805703aa00040fc85fb0bf217f447480510bde0b2415b8761023201e426f8825002e05743be8161131e08dc20480c3129218bc35f86d9018214f20b0c5f90bf601342fe88e900a201e426f8825002e) (ReplayFast.packedGroup 6 0x17e42ff852f093a14c40dc8154872f013c2ff85fd095a12a416482c502d60cb42804393840a0824261438785920b14096816c85bb12b425482dd06550e164ce89a5060226621b3c58d0aed055e2ff815706ce138c26f88a886cf17fc2fe88c909c222aa1b2c15102790d6e2fd85f9087616fa1acc2ef0aee1a2c1abc6cd0dc5055e2ff85fd02ad0d5622085be850f17f414385b2869f0d3c4c84349857e0adc6b38266861b0d2418689ba869f25f41ef898486930d941b489b4866308140f8432f840a07ba189c64d0dea1904094430d86c62732185c30b138a2562185c429084a255a0e6c5ff0bf20732184cd71027d0bc669e867e85b7142c4e342ab813602d2143c4df111501ae08685ff0bfa01ac2d585b31142138c444406b8bfe17f42fd806a821b17f42fc80510e92043427088b284d317f42fc805111b6137c40e41f9844a07ca0f0c22103e505e612681f282af206440d84dd101d04362fe85f90e92208a03fcd63027d01f61ed82ee80d7238c40f84e3115d004e2db85b10025016e02a88c70b56231202ac5fb0bf2223c44985a91121013e2ff85fb0bf20b2c25684a3093a0b2415f82b700b626a4184805d02ae070c02785c10b7e07846c2810d00520d0c1a0808f0202066c02a81f902ae278a027c287009e00cc4e5404f85920c2402e82b700b6055c0e189a9059612b4251849d057e099c027810d0052023c080807d070e0cfc1a184d700aa278c13481a706260c2402d89a902ae1274256805d009e043403e838709ae00a416482b703860cfc1a182bf04ce0b2c04784a302020154134898b13c6069c1af81f3042201ac6a7407d89460afc16580290202017416484ad011e0adc13381c30bfe17ec155834113c6069c03e807f03a21d043cd884f02f200ec49542ab89460afc165810100ba0b24256808f056e1ad40e185ff00aa278c0fcc1a703a207e43a082db0f3507e628b874500c21f4a0e8c82f0a2e20aa086c2871395013e184805d00b60b2415f804f03a20c2a027c30d057e016c15b826705960c2402e86b50592055c0e189a90bf6128c027802902020aac03f82f100fa07e44318861021a213a178c5fb13da084c178407d80fe17fc03e851710cd0aae18682bf00b60adc1338157061226a40d385ad13d9013e15f805b056e099c164830900ba055c0e182871352273401b804f05550c3602d84a3093a0b2415f844903a300a40cd41578612017402d89a90bf617e416584ad09460b2415f82b709a207440ab852b005200cc19f8343011e04042df819b04ce0154134898b03460c34189c79705b61cea186c30900b626a4268805d03a200a42fd8157067e14ac01983430bf216fc16482bf03360adc13382cb095a023c251810100aa09a44c581a306be07cc108813f00d7194c359861f00d201ac18680db0b6e2592186c2db0f3909a6165805d0d6a09a40d1882d0f92209c06d895e84d317ec4ca826912a505e60bc85ab10c504362d5810c84d3094c13485a910710c2e256849d03a20e12184c287128a00bc4e542ab92ae274c12984a3093a11242fd82ab0bb6274426a8981034a0bc642985a910ad0aae2fc805100fe146c44942a386020b4a143c05b0a1e26a2135c15d026509a641b85ab109101f603e82358a3a146c028407d8bfe01fc28b88550f3e16dc03e421392c2094c4f6417d8e7e1d54032872a80b717e42fd8d95059600b40188027059212b404780350bfe17e4251849d0892016c26783810a6a05fc1ad817d1396128c15f82cb0202248c4af89eb08561cdc3ab80410e3d05f60168031006a009c02d85ff0bf212b424e84cf070214d40bf894509460d6c22482cb0592023c4e584a3057e0b2c080895f13d610ac0be87b505b621020bec3631371016e01a84a30062127422482cb005a1ad415f802702020b24256808f0bf20adc1c2805b12ae274c49f89cd02fa06040e2810b09aa176c4e8417d8bfe17e40be8213130206a43a287410a2e1d1a109c5f909ae13544da89d106d2176c3ae417d8bfe17e4109806100c61f4c28b87d480b700d42518031093a1124165802d0d6a009c16484ad011e0adc02d817d06ca0d8c4b089ed137610ac26b81c5046a1cb40328742846b018403187d082fb17e416482b7128e24bc4a68361085624ec26b84d3038a252c2ed80510a3621a202dc035093a00b42568385094600c422482cb0d6a0afc01381010592023c2fd85f900b62584492894713da10ac46287b5118e1d6c3f685ab0076017c447884102fa218202dc035094600c424e844900b627aa109c1f900be1e6c067886083f317fc2fc87f10fde14643e7405b804e00d401881f9085610944ac85b5085624342fd84ad09460d644aa834b00b616a445b41f98bfe17ec2fc88c3118a231c28c85ab10c2060444741e18bf617e42e080ef0b7d075610280a683a312b424e8157099e0e020e6c85b115a146445441618f9a1d420abc5ff0bf20b2415b85350a5e13440de40c3822a08cc061410783c2023a07cc47f0bd903de10e81f3052e02c2070c32f094e0cc2054c3a308b612c2049c5f70a7d02461d3808e8107073429e407b84ea173a03cc4b903a1015e2068483073a12c2029c3d1076d005e11b8409092a205405f4013802600b400b80230025005e25184ad002e014c1ac802f0025014e00985fb0bf20b2c25182c9057e)))) (q (q (ReplayFast.packedGroup 6 0x54409d421387760b9a0e8c89d019a1ef2009c013139617e40e885fb0cde17020e8c50b13d5073611080b0825b009413340859b0e11b2009c0850026143409640138026275a096c9eb06aa355a042c0351351013e0a6804c802704b40278d47002600bc042412d825a0d0c1dc41c387a20ed2096c3f100260d6c15f82b7025a08840f981bf8066099a096c0130bfe12b40df802f0a3902161ad804f095a127416482bf056e114c0198d470386044413381f103e619c411080ad0cee04b404283970052023c00c84f50035021616482b708a6070c0968387095212b41958453003e00a404281d1042504b622984ad095212ec096832b003e02140e682128cef0afc1e783b7014200a42204671876a026c059466f84ca359a336c15d003d19a61eb82e48ccf053c09d465b829e04946b5813a8cb33594365464d82520de610881f503dd06fe02785ff0bf20b2415b81bf037a0de429745758b1a15d2311c43d1a7d14666d482d28a2f35bc1754455835204ea1c2c3bd07610d266d68454858b3684092428789c21a3a109c9dd1356013c2ff81450c9a359c1a4881104260a1a11ac15d0289020604082370812188c43c859883a30afc00982c9032a12a4256832b0bfe17e40e683850a2e0b140c3823503a220ca162c2c9058a0afc15b897312d60c044b7451785920b1415f82b71242246c1808912846b08d42ff85f91086146442241cd8bfe17e40e6823510ba145c42f40558602015232bcdb505d5015602a82ea8c9b24144ee8151131918f611f83888c77023c04681e5003d0a060808281014909ee232827b020118e622c844889cf163427346378442050a318c5ef0c060a7c31884048c6b0f6c319c3bb076918c624b83c28c5f10fc1dc448b89160442315c27f03b20b32313c4cf05ed17be2e285c108ba17ba2d7c91f123a0b321b5c36b0b5e024a312c58d09d515562c685548c4307fc2c946138996184a30fc0c5014918661818a148c2b0f7c176439f873e0bda309c15f0289184610381ee8c1312cc17b4607864a3602302c3f11a8e0be41ce82f907720c6c2f346038b86170414f80f88bfb17142df827d080917be141840487bb08fc1c142ff85fe0f7417645ed87760b5a2f5c3cb076d17a626284b48ac7158c26145e7885e10dc25845df8b86101415783c28baf0f241db45d58c7e16e22e9c3cf0769174637f8a7a8b9f025459c45cd812a2cea2e5c4b7096916e60a681248b670d8417745ad834604fa2d1c4c50b4312e425a459f86020bb22a4c5490a011676062801e8b370c141764597860e284a2cac15d0261155e2c685568b27095c0f84591883602922c7c20d026d011e03b80468aef0c0c176456f841215022b2c39f03ce1dca2a8c1530249153e04a8b82865f084419745498d7a1c0a2a0c26503e114fe18a801a8a7b09340fa81f08a7707d4094446f86c60bba08bc4e30a0611ba00bc117002d14ae3b5876e8a3b013c54f438580260e12061c4030185020e2fb808280f717cc03d44fb8bfa13ea28dc5f50b2d03ee08a80fa8a0317c42ef44ff8bea165205fc117017d02f608b80bc89fb17cc2e644e38bee14f2270c66f0c29137e359861889bb1acc30944a38dd61ab224ac6cd0db9124e37a86c489231bd4308448f8de61b0a237c6bb092911b635c849488ab1adc24a42ad8cee0ab2229c5ff009e17e42974081823202020cbc505032d03e62fc80f8889717f46c141078242041a048c1210121110608e8d928857046c6c244298482362a212c5fb1aed0236090808c811f04840474101823a0402210c5ff0a9110162fd85d687c317f42d143c38bf217b21c4c5fd0b410e0e2fe859e86ff17f42ce434f8bfa166a088c11b02210c362fc85ea861717e42f442dd8bf2179a16dc5fb0ba90b2e2fd85d285130d7c2994269855a12546c48678838f0ab433d8678838b133c1be82fa8383053c09e41b38a16143463b41978a1232620abc1a9034e306a0aac38909360e0a086c1c10566071a009c157005a004c02784b5097612e41cb8155056e0b240e282cb0946127415f8031022203140138197016204040c181eb013d02e617580518d0e1902009c9b9021a004c02881570c0e2652028c035002602e40d984ad02aa12741bf81570bfa17e425684a9130e26444c085db06c20144466858d09ba263c4568289065506ce0aa8013131a055e0f0804f044206040a440b98786055c254849d07f6013c1658221029202e40d986b504c207ca0abc4a9093a0fec00982c9058a261c4c8834f0bb6055c134858d02da35244c741578b4a17f42fd85f90946127446c88db0b5616a444b88d504c2111a009c0130c0e27aa009c035002501ae6db82ea80ab36d4169401393720efc09c815700aa07c41c38031095a055424e837f0b4a0efc251844900260edc186877505ba01ac16d4055806201520abc4ad02aa12741bf85a5077e128c130844900aa0edc1dc82dd07b6055c18683e105b700b44a3415782720bbc34686b30ca60b6c0ab814b070e04f402dc21103dd01560aa84a30b4a1274224830b00aa0c3402d83e186c200b449f405b82aa276202ac49d095a05541bf85fb0bf2231c2d388c480270154009805a821b013c2fe85f91b3501ae086851700d5016e2fd85f900b50f0e0aa89e2877f013c25a43558bf617e41aa41b9877a0b520aac04f095a) (ReplayFast.packedGroup 6 0x214c43b80b50002000c36288088213075c339401783ae102411b8275002e0424339401788ae0e6400b40c381aa024c08f8777023a1e9c090874d02361f7404284ab0586044c15e84a5049e030c119822b045e202443b886f09ee085444c810b073211e40e98405070613ec0e88571110e115c20382be83a7047c3bb811d0f4e046c3ee81130a9a157c2ad889503a21144201834881ab024c08d87dd023a0af425784a5058e17dc2f885f31132042c0e884210ee6147c25840c381260a9c12781d3023e1ddc08e87a702421d3408d87dd010a044c15e84a5055a1f9c41e8dad01aa202400180c3112a094420281d100f7115c03d40d581260a9c12781d3010a0352153c11b0fba0474148828b0216085443b424f823a024c3d3811b0fba0af4252826f04ea21bc12781d081ab047c3bb811d0f4e04843a6811b0fba12ac08982ad0fce20f46d680d5110e13ec1288895080602fa06ac83d080e0352128c54d0ab2074422b84fc83a704843a681d303ae202427b8898849f156c20242158956127c16182b50af60e2437d83dc81b712bc16385230841035600285988127034404940b5893e0ad420086fa8127046c08e80d70f0d021624f811b056a047c2d28387061602142bd8579016902161c384a5057a169416d811b023a024c04280db01aa16c43c440858b4a127c15a830b0ae20c34090811d06b608540428251019e1c641cc838f0f5214843d24085849e102411b84a5057a169416d82a90be6108c20f81210226047425782c7010a1af426d86ef0ee613fc2e48269054e033c38c81d70f510a9e090811b0e4e075c3ef42158b4a093c24f82b5061a14441858571054e08521adc11b023a1f8406787aa8553046c08e835a854f048408e8251019e0a3c38c87970732148c3d442518242046c3938399071e1f7c29087d8849f046c08e811f0eca033c3b64215854e0aa4211841f0236044c08e84af058e102404286bd09b61b643b984e30fbe033c3d440938b4a127c15a8387061a144425282bd05b6048425782c7023e024c3b9851b049e1d343bb889b113208dc20481d70732085430580be849f048408d8113049e09442d580cd0fea1fdc39684730fe5146e0908113023a047c3d387bd0f761c7c3b387b9049e0944239c5f3046e075c1cc81c7042b1b6c27140938b4a127c15a8387061615c418684a5057a0b6c08d811d09b616a412782510b6e024c3dd80cd0fe9024e2d585710242044c08e85f5046e102428d86e50dda1bc443e8503038e171c0428093019a11dc239871f0f6a1edc10a81cb0a5a16043ca40938a22048408d872d0126072c3f985230fa1171e28881210236171c066872d01260e3c3f985210fd9171e2888121023a1c7c049838f0f7214843da45b7894a0af42d282db023604742db87bd0b8e10044f245b7819a115c3fb45ab8236047408f8771019a1d9a042c5f5046e1024042851a8b531444090811b0226047408f87dd0e9a22743d38777113617cc22b82370812146c37686ef0a06024c44c8521111e11dc1c786bc89ef12bc16384f70ee50e1e08d811d0216129415e85a505b60e1c2d4811b0fba047406587a6870f046c08e85b70b560e1a2d4c11b023a16a41adc35b0fc51bfe12a81f0824b061c0924115822a046402146fd88be040237dc5fb07851be6122855f07c11bde6cc80a90c4d1bd617c839d05f51bce24986408dd7098419842318932126c17d823105e91a4614981370d221d6219cc2d306720baa10fc25d043e07ca374c4c70b411b9e10387588dc70f6c05946dd9ad60492152c11b023e0a92339c0bf10f219ca36bc2410472051a36ac3070b1a0b542a584ea8da70c7417b41078032007c1d38106833b07bc13b81f28333066415d819c8da30b0415c8239033604c2366c01f003210341d383968d8f0da46a6409383ae0e6404946c58476076c0a081728d871b0c0f98297852e0444360c3ed0d811b0e14e80af02221b0624083b88d7f104c20582f88d7706440c982cc8d5f0a7c24285810785152e32486c8873f152c1cf8772844f089c0a4466d8cda090c11e86af026919b600c80910cd912361658405092e11741e185c485430a8424681108d73117416d4133826605122b2c4d10ac904ce25981328c27057c25d813302fe184a35bc47f0b7a0c2a35ac489053e0c2a054c47b01510d261a484fc8d6701dc007427f82ba04cc13f81348d6309ac0ae86af8966051a356c30305a51aae26b81488d4311f424183b88d2f10ec1dc469586ae1b1a054c40d01510c461a98311072d1a4e149869184761a360ef827905991a06090811f0d01073608d811f03991a060ae80188cf7047408f880c8cf3098c22345d58baa192a33bc11d023e0282338c30109d20bac337cd6f0d91159629885370aca051232cc0bb042202da315cd3d0d0e0bb42b9813c8c0b15fc1ee45ff881e0e222fdc4c50b9517e61f983b489f7092427d45e7890a0a7c2c0830a8bbb177401e80410e6117763c8803f0e3514760a884eb0cb204f2277c4f509dd12c62e584048857121c21544ad88360f82254c43b076d127622d8461076d004e009862a88a7004c30243bf8026179a054c0130151015e0098056872f004c25842cd80260b321c3c1d10fed0d6e06787ac812f025c16a435586be0baa164c15d028d0afe23c82910bb9004e00983be856f)) (q (ReplayFast.packedGroup 6 0x1c06090811f0032006c020c14b05fa013201fc11b023e1c1201ec12102361c0401e803f00821c94032872e807f048408d811d0e2e0194389403d8236047401f8061007a1dfa380c719007a1c0238cc121023a1ccc020871c8e0b08940584703860a14762c6851c8e03046c08e879b00be1e12338c1a30cb519ae04a89828bff02544b84553816614561d980a088ff0da417741618242046c0b0441f834604ea0b0c7cd02c21cf4032872882c3048408d816085330a64133441783f607ba208c3d7097a15aa159c1f305660a5407b8637018a363a1e1c3011b710e2623f83b885970b2c202842f08c60eda145c3890bfe0a2a1d4c14703b6052207cc3c301f212141dc43918822105c1da429d881e107a116c40d1a7108ae14e80b681bf037c08841f781c609ea047c3a9011d03c6103822a815f07ac1dc83b7013a02bc0784083829e0c0402a867105d601ac1c886850d1e18fc2478d65024e13ac09e813b04da08b42a981f70cd6140c28a8082844f06ec11346fb89ba192400882d501761be61dd80a4820f031408342298452051a349c09f014a119408041b783de07c409a8693026d022e0a68d6c8043022c0b38327004106b60db81ac8bf30fb41dc421b8436050a2c8c2250b110aae2fc83f3044a0aac06a446b842e07bc10c8243016107fe0ff81f08267056409941e988d60402047c1e9011d04ce0c581ab026508ae11581f0815302a417242e78b2215aa054c2e701520eda378c47d072d0ce618083388bef316c0d48c18809f0c0c02740818bee02022ccc57b0b3116c619b85b0844713541114233858208ca214c4d108510c36264830c84df134c13746ef806600d45a446ed83ea02920a2c1b509a20512372c50f19a106b60d682cc873f079c1cf46dd8bce159236dc2f102151b6618381530d651b4e0a782c48da30dd46cc46bd97ee143c5e6440783ea101a35bc50919cd1ab6180814f00991aae59a850716411a862868c688d231a4466c850f18e11a46286850b18c51a063408ced0a1231c2340c50d0a0a31aa339cbfb0a0a2fd22d8c5b10cdb142c5d646698d9213aa32bc48505b91876283850f190918360f2816c8c170a6c6ba82cc8b33166463b46059852141461145f597de142c60045f38be631cc2858c8a8be714342878cfa8be314342848d308b9331fc2828c78836716dc0d98c988b8f171c28585071a61171e68585051a0d16de286850f1a1516c62838505171d163e329813c853706342c741d98d0209fc11a815d04d6051c09a81d905361b5c16645ab85320f0a2d4c3f9038916662848d068b032cb425b8b308a5b14b4094437b99c212dc674437186f60dc41cb457b8a0e09ce2878c9280f709cc03d455b8ac2170227ec14f034a13f2256c4ad097a12e469345598ab615622bccc41096e31222afcc8d096e32522adc4bb097e349a2accc0d096e300a251ccfd09762fca1e0c4a30781146e28d8d128a8733f425b8d088a5b137c323452595361304557452397b612f46064521897a2aba03ec35f00f9147e5cb84b71745146e25b8d1a8a0317842e244ff829e049227ec6dd0ccd04260f2810889f70064048801e89ef12fc54d40db836a036a279c61d05d5138e0b9813088f30c0c23c44b18a1a3042256ccc1096e32e2164cc590a1232fa111c223059112360b2820b026111e632b86ac88e70c0c17543558d0e0d52229c50919051146673850918d110ae2468602885306d40a4442388fa18e2210c4b31ae5107e12283e0812f0c1c0a98096880f052c093440380a20bb2200c2fd0b390f361ce820e87430a4c1d0439989660e621d0c2950d550e661f186bf07690e3e1c78b1f0a122bf21c7c5070a1e2c0a1c3c11f023a027a1c0c5430746083a1adc3f30b0d0d263508380863706d40a2431189e6161a186c31b07d20be216dc14f0c490afe58e850f16010ab61f383c707690aa605681ee854f0b546da861485230c0c6dc428f84c607c2145c415076909c622c839684df0fe417c4269875a0b52128cb330a162c7208ccb010a1a2cca040c1190101093e264845284670574336422b897e1a4210ac30f0621075e11d86d0810b0e640424171897a19a20b7c171058205ba05ac2990169074e20a86f883a3135c17d41cb89921b4a0e3c4d705f105d612584ac8257103c302411785321ada089c62b09d5042e18382d482130e84047410586d206a403f40f5818a1de421580b081b71354114814881ab08940f740c383b60a6c0a081bc816b16f423f830c81270fbc1dc408583ae138a040c1d70732045a00bc3cd076d000e08d811d01e2257400b80dd0005005e001811b023a005c0698780802f0364001c11b023a024c3ee80031132005c148828f0216036c4294017823a024c3d3811b0fba12bc1638003113210843b9801703a209d422b8511023e1ddc061889b081208dc06a81210e9a02140898081021611e428087030e0a1af40e3838f0396223c2928852810312bc163842102421d3408d87dd0226036c2908853111e072c23b838f04d1005e15e84a50bf61012001c11f01261ddc061889b081208dc06a811d0f4e04843a6811b0fba0b0c08982bd094a0b1c0eb8399002e07442028081021209bc13880f510de20dc30685610002000c404812b085235e40ba4081823e1ddc090874d02361f7408e8291020a0a3c145810b0102) (q (ReplayFast.packedGroup 6 0xee4161806d090208aa24fc49f0602186224fc597170511b6062844d803e00641d3832a881310ec2da40eb877203ac161435b89660d6a1fecda1024d08de6b7864905da02fe1ed863305a901561b180548103194c3258d6f09ba192424782eb05da003c00882d305aa13ac274847108121134040408582a60c1409386410d0e124424982ed05d6004400784e909d60ff411b80bf0a260214281862c80bf0fc402f444787e60fc466b444585020282221c1b50dba10a202fc05f077110c60f5855a81db03b436182aa871b079c11d80cc86d70e341b5442384ba171414f81f287f71904343846e81e303c430843c185e62d021dfc46107670e8c08d424b8836092c1c1439997d231a40c38ab2872f06a40d28b04870f09dc14a80cc80d30da40d48068870b133c6a34371873a046a1a4cc4302a62eea19dc3b30ad90cb624383fa845708ac088431f97fa02545a042f39522061c5b240fb878211b203dc07b01f502a61e780a8815f10fc6cf80af0a8108c623e823083a3135c0e886f508fa046a172c0c5020e012e025801881db0aac1f981f901da0ee2166c3bb07b60f0a163c4c91a8e34fc1f8811f061a11f415a86f50862046a161c0c501650af61cd831f05c50ad61da842307710a9615c82410d2503be23786850d1619f435382d706760e12072c0c501de07c40f980af01ca03ac2a940ef8056031407180ef01ea02bc04f40a981520ed2138cd63027506de0a886d48007000c0db40f1800603c2054c003015106b600181ac849f000c305421580060dc20e6c0030ded067e00186ba832b000c366417d80061a32090c0030429004e0018012823f000c127411d80060efa02bc00300ad046e0018396819b000c166405f800612cc17d847d0dea0ed41cc8270809f08441ed836680870c3c1a8860905c500fe001831507e20bd417c84b3007e0b9469f849d07360f14378403f89660bcc171403d8992168201dc1870a7500261b18516800f032c021400584c607ca001c00305fa1c4c48081cd007600c40028951007a0024003403d839a00ec018800512a2000400182c3058e19ec01e400980060734152870512f60c0c4bc40058a7e0004001803f054a001c00281cd05860b1c0b58173099212ec25a4007800600ec018849f0242046c08e84a5023e001c00487070e12033c06687110cf21c3201fc003007600c424f812102360474252811f007e013c00380090e0e1c2406780cd0e221c34131844700be19ec4b6405f80060c0c02f404f858e07341618001009e19ec0b5404f800a000a01fc003029a0b1c0e682c30002048c01ec16b000b046c08e811f007a00143b180cb0ed100f6090811b023a0652001c03b004e0b1c0e682c30006000433d816b007a048408d811d007e013c0be891912f625b403b814d032b1c54065872282fb013c16182bd058e0ad4152817d012a16ba0bec03f000601dc08d811f01620844152804f0cf607340be866b02c305340b0417d854a17fa0b0cd610279013e001803f0cf6073401d80310236047c4a8890b129e01dc0a680b1001e084426e858e807f00ec018803f0a2a24b201fc515007a24e4152817c800700f4255849f0236047c00188f9007e02cc1fd870509dd000e08f811b01620a9401d8031093e129401a8445032a000a01ec11f023600f4027405f8cf61c144b4404f809e07344c4404f8236047c371819f0002110c17484ab095e0bb4026868f029a359409f8161009e017c19687050e35017e090811b0ea6017c3f4404f8a2a013c4a04161833e145401f82e90956127c1fd804f09560ba424f803f07f60bb43478d65027e06840cf8515000200ec2578705065a058401a8348833f00fc174819f0956127c08d811f070d067e08d811f0dc60bb4342867d0076009c0cf44ef89560484257811f0e260064277832a833f0ba425582bd095e1294163865511de19ec382819f065a0d742ee4655839a1c1433b86550e02243a33bc70112f11956169803b069600d44e4453f807600c44ae4515805a00ea221c03f05d212ac24f811b023e0eac1c3c3fb01650d060a6812684a7195409f403b8076000c08d811f032a02c20bec095128100ee221802f0075013e33d87051262013c49a403b8076094c1a08443054a10ec0be8387087a0ad415e843b04ce07cc108851511e619ec3828967009e265a28ac50d13d10e1e12983410076110c152843b087a0ad415e826703e60844380817c84a70d0401d81cd088610ec21e82b5057a099c16381bd126625dc4a8899304a61454090811b10a21f6c02f874a82fb05f44cd4341823e046c371419583d60e1a0bec50d137900f610880b08077110c01482c7057a00ec33d819480770b1c15a81cd037a110c0198341068600ec4a08095125900ee01d891d012a242a01dc1210236047401e817d0a7e20a401d87988a7f017c03187ea8887073420e84ab093e046c252811f0e2e11142218d9f0a8200ac108822501660fec1ed86a90cee1c641dd841d09560484252811f0a1e26841d886a51a7a19ec104813d12ce0f640a6853f11e51c6e33d89708e33143c4bb46a99382267c4bf893d0b5a194c35483b1077619da38bc11b023a047c2a947138242047c00d45dd824204742ee87b10e9e00ec41d4705823a047c1e780a08d9f0d8c2378d430679145608e811f0a2901a603486cf0275) (ReplayFast.packedGroup 6 0x2a9a038c0c500ea2b1400f806f00320bf4278807109f60aec05183db01d61292051c0c505da1a1433e82d501ca0eec1db86fd014101c606284b3005a00ac038806d154e129429980b107b62b1c10881a504a5025e0ba83e10492113203ac075059e136c261809703ee27e204bc0751592054418380970ca6192c6b78649091e042c0dc84eb07762afc2c683b5017e2b2c1f78ab2812f01d416784db09860cbc1b240758a9a13dc01d807513f2025c0fa856d154202e455c802f1502028c15b81a3006a2a9a051c30702a6194c32584dd0c92123c008810b09d602ec1dd858b014615a4142803303d102e603a89f9012e07d4287850b154e0a3c5664083810602e203ac0750412187a03ac3d5075a2acc25b82cf097e158c0f781f1052612cc35f856d077e046c06283f501660bec0748074877f0c641d7c59d0cd6086430643ad8a9a00ec18083ad157e0efc1ed83b507760b5433f8687075d0efe2a6803b06020efc201c3bb1b710efe1d68abf080607d4145c3b7096e07c41df828a8807100c27b812702960eb455f83b505d212dc16783e708d9100e2a6803b0602100a1d6c54d00760c0427b856d1542053c1d683c305da0eec342863f018a1bb409343ad8ada2a841d6854d007613dc28fc14f0a370c04256c67b05a90ebe2a6803b0b3e0f6c0e142af829e169c33d80e78d1e02fa04bc4f70a9a00ec18380970a9a13dc01d83d30c820eec1578abf0922054c00084bf096e004405d8095075e2a442b6820902de07c405180e710010abe27b83d30c8212440a9801101761a920eec5211591024602f8ab280df007c00c806f03ba024212bc2af0576095c2a442cb85960a0c2c940e38412038a1bdc5e70d6a0bea16bc2ad08d907de062809d840a02940f881f7013d019e56284bb153500ee01d857f0af2009c2af403b80760dec2bc8066807715642c0803b0a8612b41a5803906c611e42c182d70a1e0cf42af841d0062147c06e842701a6036428d86c3076e16ec04e863b03d61e0216bc03b0a8615642c08363095a1a6c34c86870cfa0bbc16b83db077616aa081c1030ac915e601d850f0a85156601d8543005a143c2af40678abe16e404a80310a3d00ee01d80350abd00ee2ac80670b0600bc2c080330a3e025428d856d018a1b0c2bc80b1042216b4014864b0afe16ec31f803a8b7707c406280a504f6027a2dcc05f0a35019e2ac802f0b0200a4019857f0a3e16ec003c18700ee16e40d186410c8e186c26f800700cd16ee2b685788b570ed41d6851a8b4f35946ac86788b0729bc25b8a668aff2b2425b8ac48adb08842b6428b876a07bc2b4823f0afe0a2a14ec4b301aa089414e456d896605222b3cb3319d60d8c685423b847609040f7423d847a090c0f7455d860e1aca2abcbe9097633822aac3cf07a2130a14ec5e10d461b8414e85828a9307cc2e181f1050608e406645138c1203340fe821903dd139e0b380cc86ef0ddc08d448b8a1a143c65741a7834e16ac57841a78bee068c0d38c2e88eb10b408d44158ace15b420a863c889f054418386fa887b0c140a881138926044a1ebc14d07f901d603a848a82d729fc0c38aea8283076c0a0816a83a3116435f81d087a7054c093429d8aba0a72077c3bd01dd0ace10e82b285cf0f4c173434982460d220ddc4d10375038e1eb80e2873b10f42da42bd89720af2116c39d04591046104841083ff09540ff43ff86fa189a1dfc27d0b750e5620983be844f1344113424f8266093a146c3670aae163427385550aea13ac1ca844f051a0ffc177851308ea169c2a44287860a0544143859a8c7707bc04d80b0803700bc00d80290c7502361d3808c8d77143c61e45ab961e069457c458995e6069457d4585877a0f0a295c11d07710a5624285aa80270a54009445b88b611ec08d41d38a561c3c38480650e1502d611281f907e602d40f783b9076a16142c484c703a51ae626984b48d53026c05b46a584120f44052468d88760d120cfc0cd033e058e0b1813084bf097c066467b8d06356433f8d3d0cf304f433bc379024d19ae062801a83cf079c0b64655845602ca319c14d029e28e21a4c633069228ba319c14d029e29a2316cbc5179a0ef45df45bb8b761ae230cc221029118466a2833c8b5f0d4408d4587829e0ff22c2c1f30b0e161426680b4829307bc0a481f280870db402143a9877a36e21c3c0ad013d05261d481490dae0e1a1d0c27709ae0e841d485ae8c1712e405446098402164a2ffc3eb0bbb0f2408d41378982081409b81ee8b5f1b5c0664597897a02a219dc5bb0675163e07c85be8ad712cc2b540bf860202fc2cf457d87b61de22b2c0c50161000e10280028ab710341da455387b6174a232c46102350f6623283d88aa308240f7453f840a035229dca5d0a2f143c51d41bb8376159414f8148882f0c0430a4217842e105a23ec3b9076a0bec37a847d08b21afc08d4515941e2d7c1828b62883310641c1417d897635e209bc293026e04d411d817c8a070d8c17544ed830a1232225c23f0afa112a071c4bd0ada07c4053827d01c607a2225c4ed089506f60ed816b056206f20b9c1db037a0ac40b944ef83d6180a0f6c21d04b607b214dc29b026a04dc0ef80cc81730c1405c8550801701dc00540818602194c6b786c7010112be1f98696850f0a1c00844ab96fe00a454544a5818a))))) (q (q (q (ReplayFast.packedGroup 6 0x36520eec1dd16a510062858bae86670c8419943f584220fbe2b28779003e103419643e985fa007e1d7801e83bb07741f0401f8aca1de4243801e86670f3c2da83b507ce0fb422484a1093a117c1708d690665080e108820283bb07745a083e917190a7e14f800487d30f4c002829f172d07762d081dc87cb053c54743e3838228520eec1dd07c30f545c64185830a060a1eac50b174d0c5e1a582a283bb07745ba429f8422098c0f8820383ea161a02ac34b00a907761ea83171682077426184b483bb2e341df84b504c607c401381f50472158427784310406170c14f81ad019a10740c181e3030a14cc094835f0c8e1a7c0ee43bf87a62e3218bc3d5062e2dd45d28b8d0b960f4c1df8ba3170a0f7c077802d15b90efe5a98b8d16820f4c108826303e207d41eb83fd142e052c18e859c862f2dd45a98b93171a0f541df8b410b960f4c25a82110596098c14785c3005a009c0fa841d171a2e1456e809706c60d2c1eb83fd0c22285c0a583db062d0f660a5859c87ab2e3400283d38a1e2d921cfc39f03dd0efe08f8b92876707d41eb422989aa08a209bc13706610a6e14d8614851b049c32086450d0e124c36f849505190eb61ef83050b360a6e337862483db08140f6829a87470da40d482708743059c20040898112059c00c439f83ea35421c9c3df0b090e160dc854b0c490c9e18180e4855704f41bc8340850b12cc00140b587720ed405a822505561a8c14243178b3a0ed41dc8459064e0c5c08d84810585050e31286f3024d004e0ae86b10026050a1bbc4cb0c3100861f382a70a26031401040518aee01441a04375896602a2178c6db06c90ade08582f1056d0dc61f8847c86470a7437042cd87720b341db42f986460be21b7c0b507710db613181f886d730840188b5286bb0e6c232435b80ee05346cb43538d4231c219ac9f914960d2c52e432f9ac604f2142c6c10c7107a614281e886570d141b7837680af174c1e7805705c10c861f885d282af00bc01a81570b110c5e209855a862b10b42eb42b1879202ac08d82b107710c3e1d1832a8617102c2ee404380860f8c1b685ff01560eda021c3eb07c60bbc02180ab06890bee55f818717f9028624b849b0932120c01480a0852b17f414a85de85f30c8408d42e385de0f24346837105c50b6606082d885ef13242e542ef86a616ba16cc3ef05290ac623d848306890a9e08d811d0bf109de06286a483a3135c1da81d10771011e0608095008e00cc5d380350a1a090e0198b64839b02545be419b89f20e7a060c0470182048601a80fd9a3a143464140c186ea0e12055c43508e9028608d835d08f60d12046c6df092616342ba84e50bb214e407e406d812a2dca023c375099e0bbc0238345087210cc17b86d1081a046c1878317072612d2023c2f9068e0bbc1ba8033099e00bc17b82fb07ea0fa416c8029006a07341d182b1024211a423383350b9616fc0508243099e0bdc17d80ad01560fa419a85c30bca136c26782f7011a0bf46a381f50a220ba412682770742066c06680c10392151410284210342011c65982d30d0635640368c1f146e0d045e2406d854e2afa023c30b062a0cbc28c806d0a5a04a4321866102f62be40238a30865f18b40bd866309be19241ad82d3143a011c5724315862a0cbc316435b953a0ef454c432f8af20ef45ed431580da061c01d83bd18b10c2e185809507810c2e3e58735108e20fc23b806106d50be61ba84cf00520bdc368840d07460c5415882f9023611a46b442f9892e0d72177c59305dd0b6617b82fb07ea0eca158c4cf05ee0b6415842ef80521b4401982a90d250ac626782f7074611841ae42a797fa061c28c419b9b22066c0f1853282b305640ad80cc80d301dc034412b825608fc20c82f880f7115c03d4241848207ca124c25d03e607c414f8241886217ba0f2c3df08dd0776033834b067906ae25985310a66122418541638316058a048c23b09cd01d60d5807184aa0332033c09100ce149403a8070834b35646b2814f02a719dc0e0409f818a027a074c1530da902460748a910122025455f409181be0ba404840718ada2a82036c06d0ada01c4550416987a601442cd40e5877a0a9a06fc56d012f2a8404b8ab2817f0314349409781be025c0e086531ade192407280bf01ca037c04b81c10ca20d5c3298d6f024607742a684db098616d41e783b507b60bbc176836705fa2b2c17083e508b60d4455c83630a1e2a040168aa681cb2afc06f80970b0e02540728a9081d70b2c2df4097812e037e5508ac5097201c45574097954201d4108814f01be07bc0fa81270c8234f409d8097151200c401585d0812f07bc0fa81270c8a125432086df09261a1c5548915122207742a684db012a2ab404282ad13e6025c3bc835b07b60a3455840df829e2acc0f981ef04ee07d409386411a7a04ec06f8a91012a2afc04285b5079e27e42208d6881bf00c40158aa703462a0204fc4b301d501b656284b9155d007e062866b003e0794036816d0562090406f809e81d7029404f86bf07b101c60388abf012a2a44074c03100662a9c2878ab881cb00c455381f50a82028e2868acc80e30244051807113f1028e03a8067029a028c1dd83b507b615dc05cc5a70d1d028e181807500ce0534256407180ea2b14038816902ce031407b8513019a2b34100850d0dfe) (ReplayFast.packedGroup 6 0xfa422185e914c610ec3618697095217ac12480eb0816178c0e3832b02360cfc289863b07020b040a084208887182412b843b0d861a5c25485eb0846040407c82950b890fa62fd825707a212a212bca370a1229920b5c035012a095c221816b095e0e6617d8b2307320c8c59342fb83460bec55e8187065905ae2218257012a002c09c83e905d204e40648449164605ac1fa86d288930ba422482fb85f619c2224c139157a061c189c609018a0fbc349821103ea0c4c2d6444384ae025420d844280fb133403e4443801604e422183e98d2e12a41ed83bb07d236e2221c0c9191232040a78301012e18240628c8708731a4c0fa814284af095c20dc22501ea07e21cac1a3065b03540fc81f5049a04a46aa817a82af1de42b281570659095e1078257012a002c0648395096a142417d8d1906ab182406280f70d26144c0fa816702521674037864105fa0d542104395898a0ca62848d1884af02540058329096a172c20d8c83087603ac12486970952178c12b840b077602440e3801d05fa0e54035835f0d19106e641843b01d6092407c4329812a03242628097190610ec183c2cb0846163a107c43b0d2e033e2f5842300410076067801c82af0ca4253801b003a106c067c08f041d002e04a800a812f182410480be8017025c0678157099e13240178029006a0fac1838399029e1154325863f0ca61374064812703ea14242c98693154a02ec062800b146d0fae68a850919010e6657f816b09f90c1e5608c8508322c9a0abccdd019f10ec69f809708760edc1e8815708760ee41db840b077600d42598139019e31ac63684cd0bd210b46378c6718a203a41878a32819f055c21d83b9076e102c1dd8029006a00bc1cc8307099a0fac1958347085a033c5898a7d160e180427f442d87d610ec1dc83b7081612cc17185e30bf90c1e1838ce2819f068c21d802f0052055c1cc80c90d8600d409c84d907d618242fe81010a52033a1f5c43b076e1274231868d0a4e16fa187c5eb003e0c3c1954399876e0ee421184c7098a03e458b8ab50b7e118c003802114a9055e21d83b9076e00a4211802f01921b0c28880a102ae131c16cc0f90b8a09ec14ac63b03d60e1a067c199019d055e09c802f0a2203b426c40a1887634fa04bc0a105b2025a050c0a102ad024e25486970876024c1f5829482af025c0ab82d98a1200d4641415786e200d4014813902ae142463383990cb5033e1cc878f105a033c3e44097812e33740238d18812f025c050c5cb0876168434b84a9085a011c0508093052b0a5423185c305b216fa216c02f162a00d46348029006a0e64214c43b0827068c16585c3049a05ec32f865d1a7a18fc32685ac812f025c02383711a31025e2098cdd005e00a401a8097060f2c5c55a841918d5025e25a84a90d2e102c01a8029005e10ec16f83bb0272025c214814f02722bec583818700920bf4183801f140110a620c8c6885bf0b7c1e4832a8833061c33844138826336c25a85550951104e02383711a29101e0a7830502d20de402643e39716133c5d643d987b22eac2688b5887a70f4c26984cd170d0f4e5d584cf17110ece5b784cf16ed0dee1bd8b5509ae2e1a18dc2110af906161d9831b00aa06140ee8b8d07a6098c0028211005a10d41f081e1169e2d345aa8ad3099a0d8c5ac83df06b216340e78b5687c32d442688b9887a70c6c0ee8b8d0a0e143c1e943d989aa13345aa43d3969213445b343b38636077426b8b5286370ecc02a818503ba2e345a0843506360a7c1e9431b97222e645c184cd173a0f7c18d8263000a00b41088adb03ca0d8c347832f00fe35940a5814d03420f8c17281828767077426783b317190efe13181ce848b1ecc203863680ab0f840ee84b3171a0efc209824500aa0f64268842887b32e340ee83bf048a104c02a84b307b210b42cb850716ed01561d984d106f600b40138ad300aa2a12122c413171a07740c283bf051e07d400282110b0e0912209c185172d0e0e13181e0848b2cfc25983831676104c1224383899e0e0a1ecc4d508510dee26884cf16990c6e2878b62848b02a459c418583ba132c2628185086a2d520c2c1dd098e061418d8b8d09961314264824506f613142d8437b898a131c5c6841908721314264837b171a13142838b9507be098c00281f1042207d401683d715be28641b1832507b20cba21cc4c7098a2e3420c84c509920dec1318b8d086a2ddc5ca83df03e200b41048adf01de2ea221ac50717190dee5c68507170d091659b8b45167a2cec5a1824507be16cc3478d6506f506160ee84c5171a06142d8442981522d2a0c2c1dd098a132c5c681850a0e2d5220cc507175506165c681dd098a0c6c20c84c9170a141c1318005051e00b410881f50d862b7c1eb8a19030a0fee1ed82c2830b0d8c03f83fb034206140944419898a0e0e2838b4286f7001401682111a9e2b4218dcb8d03ba131420c42458a162d1a0e3c38307ba09140f7419b88860c6c21481b5038e066c1bd8530886310bc2f5428b84120f44145442d85960a3c277800483bb18640ee43f9897a1b8203ecd3d0d0e178409e813b04220684351807d0a6d0ece2838ba0862308441d941dd83ba0f82137c22507f209bc18886b88833141c2878b6683bb07745c6836d07a502d61f980b4882700b40138ad100aa2a0a206c5e10596)) (q (ReplayFast.packedGroup 6 0xf0c57681a30d860ee41db840b07b60ba409c830f0c76288c108830304a5024e1dc83b707b60eec1e185091809012602180c9009217ec21d83b70d860b2c2e1827b08760edc14a83b88093010c21d842301921b0c1db83b901da0b6201dc0430812001c024803b17a501260508042807700ec03d8007008610ec09c8ae717ce024c0d183b9076e0eec20582b7061e287a01dc043000e00ec26d80490126155c2f44093800e01ec2848bea80f7001c03cc0351791012606082f70125010e003803b009200cc59e4007805e00a4019803b000e01e403d80970086102456b404388760cdc0d180e315120ee41db811b07b6010c20584ab0d1a0ac41af82bd07ca09c2071c43b030e10641dc83b70816142407183c902361a34158832b057a2e62071c43b16e62ddc2fd8412812f2a3456c8b7108322e442d18509172901ee03c8007007601ec21d83b9076e054c1f383f307da03ac17140798066025c0bb8079000e00ec1e08b9315ba10ec1dc83db076e0eec1e18b970876104c28485fb1741025e003803516c901ee01a8b6080f300cc003803b00f201ec21d8d3f170901ee5c080c102d501e6101803501422d8201dc029006600ec0a08b4080d315041888d9e807700bc01980690076050453c8257006a01e42d181a680d300cc01d8161028229e412b8a89006a01a403cca8f05e619c2034c1a300d20bcc1964069952e0f7c03489f1029a15dc6ae841e80d32a5c04b80c5152a03dc07283a10a2500ee0198035007605841748141075604e403c8069030e01ec56d814f09fa1b4c0718adf04222b8419183ef15c60eb44fd407b830e04e420c8291142a1824062801f0d260bf40fa850902522e6432083230d0e18545ce406980f200ec0b082e9028204e456a8b6301c6053c5b4807b05362dac1918b6700d2040c507407b85fa007c28a4079807605840a086e90b4604140de814102c200ec37485a3020a061c09c810d0b4a068c07186090522055c303807908c21094080819910621e3c13a807a8523061c0a685d5083d055e2848a1880370c94062807906a2006a082c2e907562b545b58b6707be0e8c082814b029a08440ab8a0e807700d4019829102c2050401d8add030e0ba409c81a308322dcc196829d093e0d6c50a429d973a025c00f8b9b05fa039201dc14115ba136c148818702c205040d18b75065a2e942848ba10bd200ec1aa8327142d0a46019814116c9095e01a8a86840700d45af4161828200cc0b08b85008e05aa0dec50915bd069e2848a9282d714245d04161806a090a0a9c03516b905061d5804882070da40d4830909e6084408140f99782011c5e54049812a001c5fe40178c8e194c0a94007805200bc003400b8c8e194c1554007806a005c024800701f2002c53d8095081229fa005c09500161024592400b801602540c382e902722c2c584865b08761a5c25481a707b6102c203830f13fd03e657c809508122bfa003c00b05d20504003809501be0b4a003c14101f2005c20c8187012a001c25e850902c210a414e8d1482c303ac68940078282005c07c84190016001c04a816b030e0ba406484b502c21b8407683ea82d710241604161827213640de8312828303e400b8049155e002c17481390832001c5248095196210ec25483c7061e142465d40f982d603e404a8409154903e60b58017001602540b080f901da106c14e814081f3320c075c4bd087609240758697095203e420582de82c3002c00b816b012a032425a81610dc203b420d814082c30ba409c84d9040606f43198c8119120b0403b8305080e05841a0800e840704e426c81bd1902182406283ef04061a4a0dec597085905ae00b804900160ba409c8c57029e025462a843b07720edc1ed840b080e0e8c518830f18b5046e1a884610235005e024809502d606f458685a30dd2095c21d8017060d095e2848b26837b2be43058afe82d702540b581bd052212e42d1825705a702a455f4257800e083c12b429183460124064829113e62ab421d86c30d2e12a430485eb020218ec1c381f501150a460c38007148e10ec16941bd82d60254024800b037a12e42d18141041f1a5c25483c507da0b8a0a0ca37029a05020dec13918aa28c4551843b0d2e12a40a6806900a60f1c2f580ed08460fb462d81c7054e0cac289835d0bd20e040de842082d702540b5820f00f2181c2d1846106a2046c194420f80920a441078aac8523061c28482910bf610a46594291841e32d208dc43b002e1a5c08d830a82d70254024816b097202a4641416b841e315208dc4850bf9012601a811b02d6002c04a82fb00920a445918aff14fe13fc1cc8641087a2ca2024ca0513fa281c4f784a9029e0c040c383bb00910bee005816b0236025419f814d068a0a4417d832302810d160a68291068a001c20f808115790d16181814d19122a94640855d01020d94203834189ba15cc334433f812a0b0421d869709520f6c1dd83c3147227dc0c382d380a6104a160ca6113ea106451b411b82d6002c04a82c102360b4c0768a0485a70a4459242c1801605ac04a80c902360b0407689f5146e061c1ca411b8016032408d82c1829a0c0c2d3868f0d060bac16a82d306be0eec1a383450866182422284410176029c00881f5092219041a042918d2e12a41ed83bb0521050655280691909046e0b580950192) (q (ReplayFast.packedGroup 6 0x660328021000e000400c807b0102020e21885e9049213141568513054e06bc2a283730a650206284806914bd01ee51a806981a2002e0a6800a80cb0004016801d01c90086032811f000200b4010801d01b901960108051800200b407f40418a0e339a00cc01900010086003801d004100960e284470b5233e2010ccf3023e334200cc0c501ee144c0b38087003100760038009812a0612000c009000e00040c2854103ea367c108858719fa143c0038001030a00c42a081f51b3e08442c38c8c8013002400e80070002061401882be803b001c0008185015e099401880210a1e00742d18c83039e18240288c9518b2325c1ef80ee80430004010850f000e00040c284c50a82367c132803118d20bdc2f785e1025601a451d8025012500860038185003b00c42cc4009800e2c740038001030a367c108854103ea00c40348c770b5a192c31f8129030e2ae40448a5c800300240008007029a025c15f4009803a032436184310012000401080411411008606486c30042282202bc51f0c6a167a004c001003a001c004805707e20ed40648d3f086e195404d8371099e0a3c1c740579622053404b807a8013000400e80070012280c5008371099e141c5054009803a0324027800880a7014c0e1828b039e082419d400981d6032400e86c30002001c09c8b13029e007c05a8565058609dc17e8b1b04220f6c58c86250d2a0d9a000c001003a001c04c806500ae053404b80090a1e02046464009860a0022040c363029a025c3058c59029a02e42394065800e0074000809900ae053406481390d86035c0b7809700ca0f3c1da83db080e33f2032c14d05d2038403281a3083e194c6b78ca7060611cc3e280611b2d01960a68c5318ea0c0c04080830f8a019433340d7829a025c305814d18ee107c3298ca701a30c0c11b405781ae29741b1843101921b0c304851704c60a7c01389f702020ab415380d1017a29241cd805681af29741b1850f08620324361860901ae17ec2f482490a2e0a3c1318005012e009c0fe80510296040406682ad054e02f42a283dd0799035e06486c305d205542838a3d016a03561478263000a13bc01380cb83d202f204cc001003a001c09c80d502de0264065850701ae03241b88d3f07e2133c21b83b50caa026c147827281af035404c80d90195025e14780970009032e66880d3029a0324361805f07e2357c05483b504220eec09e86530c92032c67f82f11951032e02f83f101520ed405983bb013614241478c53021631d204cc0d501ae02640698a51053e143c519409981ae035406481390206141c53483490d8602d415683f11abe29d41da81c3016618f453980990b1a1e3406587c68207141c52a40d78192293c361837107e2133c1da80b314be026c284828f1469035606a80d7058e03660a680d90c9618fc09381f5051e03fe2878c6881b3053409d813d034608440028c6881af0b1c66840d5858e294a069c4cf06e10346064834b01a2107406c80d300760ee41db829704f60f9c1f6878306ba1e12000c01d08620324361800101aa0102068c34b0c220cf41ed8699076a19f42f640bd81ae1e1406887d8808304e41618041003e0fb417c404185d204e4161856505ae0f6c00f82110081002600480168003000400e80c90d86098c002821d08620b0c062851307da06540ed81df03050006000801d0192013e69f83f1018a005421b822a802b0fc416140018002007407581390b6a10c421b82f9003d0006003801d01d6013c06486c30002001c09c80c5003e1594161821d05ae00dc11682110a26052c061801500720ff40e482c503a609b411780bd0c5219942878188809f03246318ccf0d86068c333865106ae02d413b85650586335c0278cd481eb178412081f081d7007406ac0c90d86008621880c501ee0084161407f882215440b8844b01fd01462f08501007b170422e8404803b0254592801d007a001c04a8cf30192143c028836d00fd014626380f50bc2168c028826301d612d2028cc55044a03542c8821f03ea0f6c1fb80510222159451b40f586da32140d481f9044a03540fa808b01ea28da00ec03d000e0254679801d0a1e01fc131800503e208440fa85871a2501fe09c8c81002e35bc28182fd060a007c51b4017829e005a00ec03d000e02546798363019203741318005004e07c4108803b03ea040c2d185fb0bde0f5c1fe82a1029600740d08183020e298a00ec30900fe04fc17e83db0ca602cc34f824b067a007419a410383e2180c141821d039e10aa06bc0d701961e92075c1f1096e17ba01ec095007a009c072c00701c733cc06ec50f1905022606280f70112144a021c80719fd00f604a8b25012a010c66e803d157e344c20c829f190503062298d1880f7143c57d4049835a060a021c043000e0254679860900f603042618049100e098c00284b503e2134c31840c180f61324186826f038e024c2878c8314c6098c002814d03e2025e10881f507f9024e18e81cb0cd6042400e407b839e098c024c0c9006d010e04a8cdc8077032420e80dd01b2034c2e285c3054207a43c04007805200bc01d800700662d0201dc0430812001c03d803b0092024c021843b077214245ee83b7081603243618bd905d204e40768be100a60c3c31d8bdf143a084438140938192010c21d800707720edc04983db0776) (ReplayFast.packedGroup 6 0xc407c40ff86c20da457440b1981614245e4409b87b6100a028c2210f6600cc36180b1013612a411087b303e606740fe805104cd03e604a843481df15b405440d3812a034a075c07917e503a60a883ac80f301e45dc40e580620c7a03cc00700f200d42588bd080f3143403c40df806a2ec206ec0dd01ca305206ec50d0a0a2f2a069c0311681028604a8b8c812f0fcc1b7405f8a1630fc00b8d1c807f142c2838d1e804b141c68c4001800200bc000802b007e0dc426483f1076a0ee402f8024807f0fc41dc83b500be000401f80a1012d009619980250c7102860158000812f18e4087809680bf0004016800107e2071405080d301ba037c008805f0a122fd206fc3f1014203740698001038a07442848c3681bb0fc405081d101a63074008805f1785034e02f850f07e200040e280d30022141c5e540d387e2074400081c50a0e308a068c50d0d7502ce2db80470be1021e329836480eb30d42838c4680c3021c339404f8a1e1434688402181a231d2000c05f0001005606e85c90a123432000c3210002005401080d3008e14142868b02804300540108001009e034c582404f808e142459a4015809e0054000804700c203b460940618a0a03a2027c0e9002a0004174804f01a6143407c404f8002011c03a804f01d2001c2b880df027206a42ed83f11a7e034c059810d07221f541a180ab10ca0bd403083a70e8d03a600a8001009e001c0238c1501a603962848bd080eb188c361404f802a00040508019177a034c2868bb0802b01d406980150a1a00040238021002a013c2848d2a809f013c0108001008e10642848029159d013e00c80210002011c2848c4e802b000401980210032013c0728001002a011c0748505191d03a63618001008e14141f88d3f1abe02cc1da821107220eec1a182f101560bd418c8a3c81cb00040238604802b011c6488c9b18520fc41cb83b500660eec36182b7002a290a06fc65707120b72027c0210002013c069c0350001013e023804f0a1a141462d404f98c21424663402181420006069802100022fd45ea804f013314145fd404f80420fc40e88bb5058e2fc41da83bb15d206a415b8a21015e013a000c3f103a200841638001186e004468680dd00620262000c3f103a2008406f80010a0a2c8206fc02101be02bc01885050a1231fa06fc3f103a203b401086c301be30ec008809681bf1b0c6af821107e20ed41dd81d10042037c07282b505ea0bf416a867f1a7a14146a78c3c81cb008416383f103a2037c1da83bb002230cc027801107e2008451481c301d230e206fcc2b0022141465740dd8a1a1722000caf500022ba206cc50f18b10086010805f80be000a06bc18f0d2502362858cc48043034c010808d002202bc361850701ae00441f883711abe0ed433a821107760bc400a8a2681af0c845ee40d18a16324204cc6c30666025a046c08d01a6026405a8337017300c4199409981a6026405ac50f0a0e142c64d4099866e00c4361809787e234fc1da8639002a0092049c50b193d023619b82c68113142c6084083866e020a043c5070a163052041c50b0d5501f62858d348043006401080d307e201f436180b3076a026c14780818a1e308203ec43f0c5e09946cf86af0b8900861b884cf004101ee287850b185101d6264837080cb135c0cd4057878a0b7a029c2470549014603982b2807306c403a402588f608c2008c123002100862858507189d006626b8618802f2ff4008c007004a02bc000802105d201441578011002e143c02b8080802f0abc0a780b50072061c00b86d30a1e137c108811503de06740fa8085003210c41e781011ad2297200cc1ef03ea32b44d78a4500a61de40418caa802300840128051055e000401682e9134e004400c80578046037c0544019805a008c551401180a2053c00380af016a000401680190072005c6b784dd00ae18240298431020200441e783b5014e35a41ed81f5080e28fc47a828d148100460a7813918be3174008807b146100460a78407060a14741ed865900210146003801900a2143c67e4051800200b400c8c8c804b009401080650002001c0288cf5010e019400c800719e2053c000802d18e626fc4e184ff030e1904369807d042233e40f7843d03ea2964104877919ee020e1ed828c80a30194003808900010086010808300a200041b884cf005a15ea03dc0c500f6007a041c021004b143c000802d00ca320a010c0650002001c0108083005a024c0128001000e3344046818701a6008c55d408d8da608440f783f10d520ed2012c0650002001c6668cf5004a00040e283db07fe0bf41be8065000e008c55b84ff030e1904369808d0422154467b409398e6318c0698c788107008403280070002020c0c280af011314240168c72810f008c55b4083805a0324041850918e602d463e40838a1231cc63183f1076a0eec69f842f00be02a41e882ad18a631ec295821501d20bd418c8a348043019400380190002333c678802d00be31d428480208103008c55540098062002203dc2fd087101960008043800e025401581848043010c667401d8a0e29b200cc001005600040168019097202a400c801d000e12e42f4861d18e6142467a4019800200b400c8065000e00040108507010632fa010cc53010614246544019800200b400c80650002143c28380831925)))) (q (q (ReplayFast.packedGroup 6 0x179401e40238662000c10281ef0a82097425d803700460934017804b00b218246898211164a068c2d686530c9e113c3308a6302f602fc276819e80b3006c659404b8662098c641403780460cc413180e28047008c13183308047026403382050c120cc400181ef0a820974108804b006e008c017809d0b3202b40e240378a1e00dc0238102806f03c409184a31a1200dc1de82f0809708140f78211000612ec2a080f1003632340438059147500de102853b006e067c246823d02ca012a043c087089e02c204cc2050a82054400184bb040a150403380f1012a2e5c5d1830107520f7c29f8ba480cf019c00d82c9008e0362033c067003600bc06c40678a7e006c00180d9006608143048067005202fa033c01b1942330c1ef820503de0844198825d0c12036401982c9097612cc09c80670a260644098814b02e60e34144832e80cf12ec00d8693012a02ec5bd8b7314220f7c14340438696019a01ec03d0b89006e00d8011008602a42608039081200b4082409186be14e4299405f8dca31a2021c01b026e017c021801680ff2fe42878bce80bf006c0088098807f33442858cea8037006c01f81b2803700a400d839d01520c541e783b509660edc23d803f088a0e4405582ef06860b8405683a5033a07cc14c852f019500fe00d80a9006212e401a8332803704dc01f8035003500fe02f803f00fe017c01f801b00be142c018809080bf017c679805f00ff006c03ec0310141017e03f850b1a3a142c2d180a700be006c076802d1a52039c0a782e9027201f42b383df07ea0cba076c0ff01ce03b207fc03101a903b603e8d3301d229c202fc0ed00bd03be2858cde81db006c288850b006202541f181dc81cf133401880fe8123025404840e5875e0fba00dc1370036320c0d980950485006e00d81b3014e00bc28681191a52106401480a2803706cc053801b0a1a29c40148acd052200bc08c40df812a2e5a06ac095173d02d601481b2816302545b140a780722ff404a802b1681027e0238c84813304dc01c405f80c2017a04bc337020902460c280b4810708cc00a4061822a005202cc001013d00e601c8aee80770cdc2138058807300ec0308039002a005c5db40618076005403080eb0106143c5d84083866e0022030c061008200ea030c03b000e002202cc0310309010600381048077050407280398002005401d8bb3008200e45e08001000e143c5f14039807201040188005004e0f3c21883b5015a1112020c01500f200ec0008bed008214345e04041813200e201dc03b066e0054075403b812e041401c801501d6022401d83f9081900ee01c80970b460d8c1678c0f180600141ba8211096a148c2c6855306b100e60008be900720054020803b000e037a01dcbdb020a00ec5f940458586031404881948077010408d803106c61b0c1318027008a11e4512803b07f61842028cd6501cd01060a08035011100e600a80258a1e03aa00ac039002a0104110805117ca0094267814880a300540208221000218642688beb0a122f0401a800500c1010600a810a80730eac0838025802a025c00c8be5012a2cec00a809717d602c42848bc0802b041c0128039015e005402085090255010600a8039006602c4581850715f900e608380150072020c01a811e8073041c00a8039008204342838b2e808300943618160807300541c18b00802b041c0128039015e00cc00a4039804a03b4020803902ee1662020c03902ee054a01cc0250d860104000815702aa029c02880d502ce03bc02c83db044206740f98377007219046ac868701ce11bc67f40ef9952142c66340d5804a01043618157000205540538051044201640f9819d07b611fc342863f007300e4405824480a301441c1837704421ecc02c8c8f03ea0f6c0b4856514790146000836900a20b3c06a83770f6601640fa83db08fe1a1431f81270296141c16b811080a30da406a80ef0a0e314a020c107008100e6110846b00720912020c02500a20004020416786ee0cca028c0250002059c0288cd30a0a33620b3c025015e1b0c0008cd102c312a4110863a82af0094028c03500a1054e0288024821b142458f40938a1633ba00ac0b100290096083810d0182043401a8024809f013c04940b9812a02e45b3850d17590436083810c8127024c63e410d82a616640868153806a00c404a80a6807300e40f94151812a2e12073c68301cd02260448bf2828312c45e44105820a2f2209fcc590a1a3312051c0a3154d04f637c82d48107020c3558505163d047e08f8b030257143459a411f8a12141458240f38d061a3c180826905d9036606c8ca681872d942868ba6813712a404d8696814f06140ee8b8d086a134433640a5818614ca022c34b153500361dd80a7014a03cc05d804505a2003208dc031006a0612065c197019500960128cf2803b007452e4115805a041c0178598822331d40b48a34821f1664086c03302070254081410b812e041e2688618820b143c5f94103974214245b240b5886a2eb201fc03f19f6141467a4015816a005207fc09503b903e6647850d1a55032e2f88c92817314142848b6c816309840f04097812e302a04cc60b0171025e07c80b1013200b401a80ff004e0ba40aa800500620154361828f04c6025c06584ee8133141c081809881f3302c5fe80b101f2040e01a80b081f3) (ReplayFast.packedGroup 6 0x1ee0268021099a00d401880a1002202542004021809a000c2678511004201ec03884cf009a0084288807b011a144403e80310a1602541f1408d8a22133c0268021006a01ee03d805f8d42017a03dc07b00221434348809500660f8a03dc0031782000c287850d17c6001c5f64021809a000c00484d107be008418084171b721a141dd863f091e01fc03d809701d501fe6a8814f03ea13ac2c5856a80f701e40264071802201c2010c4c5009a008401884c501bd008603d8021016201ec010850d01a901ee0018011000e2f1c2878bf0804300cc010850f004214346824079800601c6016803880db013400184d100f10166286805880bf000c5e0801118e10136026800909a2025402f806d00e22e345a483bf0a162d6a038c031183a15bc03d406d812a143c068856f1719017e026809509a2017c0198b4a80bf013404a851100be00cc1bd405f809a0254262851100be00cc1f0405f809a03cc6ac84e100be025400484cf098a1344259802f005200cc0788039150a2b4c36c8125041228340a582e708d9017e026809509a21bba00fc38b069a03ea004c009003e01362688c3e8093117c140401f8012012400f84d11859007e26884cd009a017c00f8031012a2d6200fc4d1098a13341de8393003d017e268809500622d5a026c4d1009a30942878095187200cc5ab404d899a131426883bd009a007e62283df1b720bf41818a2b050a007a026c4cd09a214441c98c270a1e025461d803307b101262688009099e30c2004c4cf0a22000c0048049009a2f4c0088ca30a1a31440188095076501360048049000601345ef80111992143462e809500622de2026c009098a0124001804d17b2004465e850d18ae00c4036404d80120124001804d007200ac2e7404d80121334008804d1996143462f80350a1632b2026c14f0022134426280090092000c074829b05fa013400f8a4c809b0bf400484d1098a000c286804d003e28c2026c2fd000613142688035003e142c522404980062f5c0088cb70a1a31540018bd7002232dc285803519490026001804900122ffc0088d210a1a321c01a850b19ed002602484cf19d2000c26784cd098a1344026805f182e001c00486bc80bf017c00180111a6e0f7c356840704220fbc53b405f8006301c0088d2c809b01342858d01012a00cc5cd404d8006017c285804d029e03aa026c4170d0a18fc1ef8301000601340758211073d017e2868c9d006a142c687404980be01241de8071029e146c0a784cf099a1314268808d00fe143426784cd0a2202646378031012a0f4a04cc3bd0006133c26684c509a206dc1c282fd0132039451940998062024e01a80a080ff053c00883bd000633bc0db838505fa01fa046c01101260ef40a78011000606dc1c282fd0a1601fe0728a5680e3000c267803900e200ac2e64071800600e426684d106020ea41ef8071066e00b403f4071800603aa024c4c50006017c26784cd09a201c4046809902de03840758011029e012401a809f013a348a04fc3010b1a204c1a7837f02ea103c11f80b68093053c1808cf900920de40a140998602000c04c8cf917de16340a784eb02861b2406281f50c9204f204cc003000e02646918035013b14346444099800600bc01c814f0602189436486cb1ade35942cf831b038102362678cdc80e3000c00b80ef0006005c18080711ade192419c4071866e000c364850b0bea0b6c691405f80be1314689405f8006133c262805f17ce0044672850d18ce00c42a7405f80061314266805f18120044697850b1a0602540198b9c80bf131426684cf09a20c9c02f8011011a01c452d83bd07be36e404a8033093d02361de83df1b720bf400180e4810f03d4370405f8006017a038c50b14d5017e04a8b41005600e2028c4c1041d012e0598086809333e467b8cf10e06296201ec1ff04c600f425a81f103f604bc024403d84c607fc01e8529051e060c0fd818b006f00dc0664023885607ca001c331040a07bc149800300461bac0b1805f00e1008e01180b503ee000e0258331040a07bc00184b300460144375802704aa1a4c05683b9006a089408b82b5030214dc2e34051866208140f78293000612ec0118139011a0144096408d8046000c198820503de0a4c09c84bb03ae023413380330365023615d827909c501ae1a5847880a70234653404b8096009c102804b0dd6008c02984bb03e207bc12d82550d2608f406680350316058c09886c5071a08940d585c680a7012c37581ed0416014c09a405f8572031c06b848c8097012c02f4067803604fa02fc01b004604fa025c04b004603f2025c04b0046017c02380330171017e025805f00ce008c03580878a1a33aa035c53f00ce03c4011850d1a6629c41938d3480cf012c02f802306a603c464a8067064e28ea033c53f192d017e01481f680b3027c632405185760ae4106819309c5012e0d980238046012c0148697040a0aa404e404b8046000400d8003040a0cc430484bb051e07bc12e82110096017c06c80670a1e323402880590a2d019e000805f03de084409184a300a2016429d405180a20d9202cc219033d012e011833104ba08140f7828f000612ec25980af0c1210c4000812300361a4c08081d70722075406683bb00be166406c804b191a143c251404b86020b34035811d0b7a0d7c2a3852e806f)) (q (ReplayFast.packedGroup 6 0x241bb8004801700bc0be8014800b000400280ca8013002400784510032000400480050015003e00080090016011c00f81071835002e00080cb008e0d4a004c009191a0004005800d80ae03f2005c00b1842000c0a0801b055e04fa005c10701950026004807300c100260008005803e3082000c0050002002c040800b18690016012800180120004010800b00ea01cc000c0170002002c61f8177012a0daa000c017001630d4004803100aa0004009801700162ee403a8c3104c60014147802d010e009c0fa823915ee1b0c1b183bf0c1210c40d680370202060c0ef81e3055a021415381c718820f3405e400b8012000c0088105000601c2004c5c70366002c01f8009003a005c30980db00c9002600680030b8e002c01f800f0012000404a8cf2801f00c40d9400d8006171c0d9800b007e000428580591a39002e005801d001a014c2e381b3002e1304113824e801b06cc006802d04a1003602e81b30b8e002c0098303003a005c01381b509a200a42858ab900ee003434280390296057c0078cfd09ba1b240114039836605142e3400d802e004c30786170cfa0b54102800c80530ba40098d0b0ace01ac566401d986a142c626400b803a002c128401d805a06ca005c0130036014c1818003011205340058473003a022c09d81f50df6194a005c013000602246b7800a803b004c181800301120534031800f09ba002a009c01d0082010c0268c35000600a401c805b14ba004c00d8053007a33cc157803119fa1b0c02780c5004e0b0c07b804907da0f2c022404f84aa08040f84049818a0edc0248d68807b010c020804d186a000c00e85c7007a013a021c01d0026142c0218d1d012a00c41ea4043803a0104026850b189a006c0298a7100b60ba400180290ace094401c85c700260abc0188d290d8617a406282c3004e15941ed83ed00860844367832f083a052c2f5819480b70074020803f00b6007402085c70026142c0268c350006000402c8cf280b7007402085c7002600fc000804d189a347400180598062013e04a800980aa00240ee404d8026005c020801d0b8e06d43098145037605640c682550305010601a8012807b00c4009402385d60244274401f8006001a00ec013006a007c0098021003e008c009801f005200f4020815b028a0072020c013003e184c014803d026601040268183031a00740dd80cc809b004c0da801c8083096412f403d826605740a28027010600f42598235028e06c40bf8181019a165414182290c0500f6013808302ba04cc135827f02fe086c0664029805a004a011c00300e9007e009801f004600b400a8074804701c4009401f802601c4009801f04c607cc0f88239005a0efc30481ad006e060c0ef82e4803f004c00b8a2c8027004c00f80030022010200fc1b3019600bc00f80590046013c26280c90052031436185e9058615942f3803d09ea13c40378530807b19ac2ce808f0212029200fc059000200f40098003003e037434082af0099007e02c8001007a007c009800300b6286c51982af1471016e02c803d002600cc01786c3059e0004001813905ae0b0c2b2823b02da079c0ed83af0bce08b429a405981fa06cc02bc095009f00cc061403d80ce004a00fc013036600a428681b3005e2ccc0d180030282028c0c3801f0b5a192c327863f0cc204a429e817a803f000c0a080a3030e068c10883790252190c330817902f5004e00f803d0026032c268802f002a013c2b681d8809f004c011ca3b0a1a29c2009c01f020e007c02b804f002a057410b82230dce35fc31080230ada04d40f5801280af00bc01e404f94761424536404d81f214142848c90807b007c012c1070b31007e610850f186a009404a801f184214340268c3f185a00f4626404d803e013461f8c21009e1434626404f89521a5c1ed83bb087628b41e180cf188101360238c30807b10ec1078057076d007e00f8c2080772d2404a8c1e803f14246234017805a0052004c0090036007c268801700570254012c03316a5007e00f84d1002e002426784cd096600946188c3518962bdc1ef850b06c60794626850f0d121a2c610869d0d4e00ec19e83b1068e084a012c01709a202540158b52804300f4103828e803f04dc004401789a230fc00d8009802e002465940178012013400f8021002e0044630848b012a00cc5be4017809a002400f8003002e143c5df40218012007c286850b18a602540198b5c803f00c40268079003e002402680110399007e018850b0125005e004804d000601b45ea4009809a131401080170022002468b850d190200d42858cf08013005c02684cd099e0084004801f004a004402c81a5009d016666f850b1999013e3658683029e0c0418b82d509d633e41dd862b0c8201fa00fc035099a133c004804d0042005c01280110a22013c00f850d083200bc595401f8602053c644801f1aa2044c320401f9346269c2a681f5003e194c02d81c0803f0c046b786490b3e0bfc17582a305aa11c400f404f8022016466f402580220094561850d0a162a9401a8ab6804b00440908011004e17ca00bc021009a00940018016804b01340018021007200bc2fa40218042013400184cd09a2013c0128bcf0006034a012c0030049013e010804d00121334262807b009e12cc00881cf0aa2082420a829304fa06fa027c011009d) (q (ReplayFast.packedGroup 3 0x2c0098009000a14340008c4d185a0c0c00a809b187d0056005802b0001004600580050a1a000400d8c4d081200ac61f400f8002000c00381408017041c0098009000a142400085f1003e311c007800b1a4a0c14008809b05910046028802f0029003e08780c08013001428480010096007c00486b70032311a004c001000a012c00f8047020e30c2002c001000a011c007800900be306a004c00f002200240338c20801300440078009000a1314000801f0b423062008c0130606003c0048005098a172c0088c21192a000c0a0814d00d203f433d81b88023004c181800f0002026c00f80330075003e1bb8008800b) (ReplayFast.packedGroup 1 0x8035000200140018007001a00140018001000e0024009800f002201a409f40058022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21242 : (runProg 6 (evenMask 217) (s21242,get4 s21242 0) p21242).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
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
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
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
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h53 h54 h69 h74 h75 h89 h118 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u57 := (R u53 (R u49 Z2499 49) 53)
  have u117 := (R u53 Z2681 53)
  have good : Claims4 f s21242 := ⟨⟨⟨⟨⟨⟨Z141,Z5347,Z141,Z141⟩,⟨(R u89 (R u74 Z1339 74) 89),Z6739,(R u89 (R u74 Z1339 74) 89),(R u89 (R u74 Z1339 74) 89)⟩,⟨(R u48 Z2254 48),Z7551,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3328⟩,⟨⟨Z378,Z5704,Z378,Z378⟩,⟨(R u96 Z1557 96),(R (R Z6896 u54 54) u118 118),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2431 112),Z7667,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3639⟩,⟨⟨Z721,(R (R Z6010 u54 54) u118 118),Z721,Z721⟩,⟨Z1821,(R (R Z7113 u54 54) u118 118),Z1821,Z1821⟩,⟨Z2679,Z7805,Z2679,Z2679⟩,Z3881⟩,⟨⟨(R u69 Z1082 69),Z6420,(R u69 Z1082 69),(R u69 Z1082 69)⟩,⟨Z2025,Z7454,Z2025,Z2025⟩,Z3044,Z5062⟩⟩,⟨⟨⟨(R Z193 u66 66),Z5414,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u89 (R u75 Z1400 75) 89),Z6798,(R u89 (R u75 Z1400 75) 89),(R u89 (R u75 Z1400 75) 89)⟩,⟨Z2310,(R (R Z7573 u54 54) u118 118),Z2310,Z2310⟩,Z3393⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z5747,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u96 Z1608 96),(R (R Z6966 u54 54) u118 118),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2478 112),(R (R Z7736 u54 54) u118 118),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3672⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6080,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1857,Z7151,Z1857,Z1857⟩,⟨Z2821,Z7831,Z2821,Z2821⟩,Z4767⟩,⟨⟨Z1148,Z6466,Z1148,Z1148⟩,⟨(R u112 Z2065 112),(R (R Z7479 u54 54) u118 118),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3103,Z5114⟩⟩,⟨⟨⟨Z267,Z5483,Z267,Z267⟩,⟨(R u96 Z1450 96),Z6827,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2341,(R (R Z7618 u54 54) u118 118),Z2341,Z2341⟩,Z3489⟩,⟨⟨(R Z590 u11 11),Z5816,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u96 Z1652 96),Z7018,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2558 113),(R (R Z7760 u54 54) u118 118),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3764⟩,⟨⟨Z967,Z6142,Z967,Z967⟩,⟨(R u69 Z1906 69),(R (R Z7406 u54 54) u118 118),(R u69 Z1906 69),(R u69 Z1906 69)⟩,(R Z2866 u54 54),Z4818⟩,⟨⟨Z1197,Z6602,Z1197,Z1197⟩,⟨(R Z2159 u10 10),Z7503,(R Z2159 u10 10),(R Z2159 u10 10)⟩,(R (R Z3153 u117 117) u121 121),Z5189⟩⟩,⟨⟨⟨Z309,Z5561,Z309,Z309⟩,⟨(R u89 Z1509 89),Z6863,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨(R u112 Z2385 112),Z7651,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3521⟩,⟨⟨Z647,Z5868,Z647,Z647⟩,⟨(R (R Z1760 u66 66) u97 97),Z7079,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨Z2647,(R (R Z7782 u54 54) u118 118),Z2647,Z2647⟩,Z3854⟩,⟨⟨Z1025,Z6336,Z1025,Z1025⟩,⟨Z1989,Z7427,Z1989,Z1989⟩,Z2990,Z4903⟩,⟨⟨(R u96 Z1241 96),Z6668,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2211 u11 11),Z7529,(R Z2211 u11 11),(R Z2211 u11 11)⟩,Z3248,Z5265⟩⟩⟩,⟨⟨⟨⟨Z161,Z5368,Z161,Z161⟩,⟨(R u89 (R u74 Z1343 74) 89),(R (R Z6743 u54 54) u118 118),(R u89 (R u74 Z1343 74) 89),(R u89 (R u74 Z1343 74) 89)⟩,⟨(R u48 Z2261 48),Z7555,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3337⟩,⟨⟨Z391,Z5713,Z391,Z391⟩,⟨(R u32 Z1575 32),Z6936,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2435 112),Z7671,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3645⟩,⟨⟨Z740,Z6024,Z740,Z740⟩,⟨Z1839,Z7130,Z1839,Z1839⟩,⟨(R u53 (R u49 Z2694 49) 53),(R (R Z7809 u54 54) u118 118),(R u53 (R u49 Z2694 49) 53),(R u53 (R u49 Z2694 49) 53)⟩,Z4734⟩,⟨⟨(R Z1119 u54 54),(R (R Z6430 u54 54) u118 118),(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z2029,Z7459,Z2029,Z2029⟩,(R Z3051 u121 121),Z5071⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),Z5422,(R u69 (R u65 Z227 65) 69),(R u69 (R u65 Z227 65) 69)⟩,⟨(R u75 Z1406 75),Z6810,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2314,Z7577,Z2314,Z2314⟩,Z3433⟩,⟨⟨(R u75 Z544 75),Z5764,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u32 Z1631 32),Z6992,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2482 112),Z7744,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3704⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z6096,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1864,Z7156,Z1864,Z1864⟩,⟨Z2831,(R (R Z7836 u54 54) u118 118),Z2831,Z2831⟩,Z4774⟩,⟨⟨Z1167,(R (R Z6476 u54 54) u118 118),Z1167,Z1167⟩,⟨(R u112 Z2076 112),Z7483,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3108,Z5144⟩⟩,⟨⟨⟨(R u69 Z275 69),Z5501,(R u69 Z275 69),(R u69 Z275 69)⟩,⟨(R u96 Z1457 96),Z6842,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2345,(R (R Z7624 u54 54) u118 118),Z2345,Z2345⟩,Z3496⟩,⟨⟨Z618,Z5832,Z618,Z618⟩,⟨(R u96 Z1656 96),(R (R Z7028 u54 54) u118 118),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u113 Z2604 113),Z7767,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3799⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z6160,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨Z1929,Z7411,Z1929,Z1929⟩,(R Z2890 u118 118),Z4848⟩,⟨⟨Z1201,(R (R Z6610 u54 54) u118 118),Z1201,Z1201⟩,⟨Z2167,(R (R Z7507 u54 54) u118 118),Z2167,Z2167⟩,Z3165,Z5208⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z5580,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1521 32),Z6870,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2389 112),(R (R Z7655 u54 54) u118 118),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3566⟩,⟨⟨(R u69 Z658 69),Z5872,(R u69 Z658 69),(R u69 Z658 69)⟩,⟨Z1765,Z7087,Z1765,Z1765⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z7788 u54 54) u118 118),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3860⟩,⟨⟨Z1035,Z6362,Z1035,Z1035⟩,⟨Z1996,Z7431,Z1996,Z1996⟩,(R Z2995 u121 121),Z4921⟩,⟨⟨(R u96 Z1247 96),(R (R Z6686 u54 54) u118 118),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u75 Z2224 75),(R (R Z7534 u54 54) u118 118),(R u75 Z2224 75),(R u75 Z2224 75)⟩,Z3260,Z5271⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5378,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1360,Z6783,Z1360,Z1360⟩,⟨(R u112 Z2275 112),(R (R Z7560 u54 54) u118 118),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3352⟩,⟨⟨Z404,Z5730,Z404,Z404⟩,⟨(R u32 Z1582 32),(R (R Z6941 u54 54) u118 118),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2462 48),Z7677,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3654⟩,⟨⟨Z774,Z6061,Z774,Z774⟩,⟨Z1846,Z7137,Z1846,Z1846⟩,⟨Z2787,Z7817,Z2787,Z2787⟩,Z4746⟩,⟨⟨Z1133,Z6444,Z1133,Z1133⟩,⟨(R u48 Z2044 48),Z7468,(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3066,Z5092⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),Z5429,(R u69 (R u65 Z237 65) 69),(R u69 (R u65 Z237 65) 69)⟩,⟨(R u32 Z1426 32),Z6819,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2328,(R (R Z7600 u54 54) u118 118),Z2328,Z2328⟩,Z3439⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z5785,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u96 Z1644 96),Z6999,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2487 112),Z7748,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3716⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z6114,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1868,(R (R Z7164 u54 54) u118 118),Z1868,Z1868⟩,⟨(R Z2835 u117 117),(R (R Z7845 u54 54) u118 118),(R Z2835 u117 117),(R Z2835 u117 117)⟩,Z4803⟩,⟨⟨Z1185,Z6548,Z1185,Z1185⟩,⟨(R (R Z2104 u33 33) u57 57),Z7489,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,Z3115,Z5148⟩⟩,⟨⟨⟨(R u69 Z282 69),Z5536,(R u69 Z282 69),(R u69 Z282 69)⟩,⟨Z1482,Z6850,Z1482,Z1482⟩,⟨(R u48 Z2361 48),Z7643,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3503⟩,⟨⟨(R u9 Z624 9),Z5849,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨Z1723,Z7068,Z1723,Z1723⟩,⟨(R u113 Z2614 113),(R (R Z7771 u54 54) u118 118),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3827⟩,⟨⟨Z999,Z6298,Z999,Z999⟩,⟨Z1951,Z7417,Z1951,Z1951⟩,Z2959,Z4860⟩,⟨⟨(R u32 Z1216 32),Z6624,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u74 Z2172 74),Z7511,(R u74 Z2172 74),(R u74 Z2172 74)⟩,(R Z3184 u54 54),Z5230⟩⟩,⟨⟨⟨(R u69 Z330 69),Z5624,(R u69 Z330 69),(R u69 Z330 69)⟩,⟨(R u32 Z1533 32),(R (R Z6877 u54 54) u118 118),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2406 48),Z7659,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3615⟩,⟨⟨(R Z667 u73 73),Z5956,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨Z1796,Z7097,Z1796,Z1796⟩,⟨Z2666,Z7797,Z2666,Z2666⟩,Z3864⟩,⟨⟨Z1039,Z6374,Z1039,Z1039⟩,⟨Z2010,Z7446,Z2010,Z2010⟩,Z2999,Z4932⟩,⟨⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z6716,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R u75 Z2230 75),Z7540,(R u75 Z2230 75),(R u75 Z2230 75)⟩,(R u48 (R u32 Z3274 32) 48),Z5291⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5393,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u89 (R u75 Z1389 75) 89),Z6789,(R u89 (R u75 Z1389 75) 89),(R u89 (R u75 Z1389 75) 89)⟩,⟨(R u112 Z2285 112),Z7568,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3378⟩,⟨⟨(R u74 Z498 74),Z5743,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1602 96),Z6949,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2473 112),(R (R Z7681 u54 54) u118 118),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3661⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z6066,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1851,Z7142,Z1851,Z1851⟩,⟨Z2796,(R (R Z7823 u54 54) u118 118),Z2796,Z2796⟩,Z4757⟩,⟨⟨(R Z1144 u118 118),Z6456,(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨(R u48 Z2050 48),Z7475,(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3078,Z5106⟩⟩,⟨⟨⟨Z247,Z5462,Z247,Z247⟩,⟨(R u96 Z1440 96),Z6823,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2335,Z7609,Z2335,Z2335⟩,Z3456⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z5801,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u96 Z1648 96),(R (R Z7011 u54 54) u118 118),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u113 Z2551 113),(R (R Z7754 u54 54) u118 118),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3760⟩,⟨⟨Z936,Z6134,Z936,Z936⟩,⟨(R u53 Z1874 53),Z7401,(R u53 Z1874 53),(R u53 Z1874 53)⟩,Z2840,Z4812⟩,⟨⟨Z1190,(R (R Z6584 u54 54) u118 118),Z1190,Z1190⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R Z7496 u54 54) u118 118),(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,(R u53 Z3125 53),Z5183⟩⟩,⟨⟨⟨Z289,Z5541,Z289,Z289⟩,⟨Z1501,Z6856,Z1501,Z1501⟩,⟨(R u112 Z2375 112),(R (R Z7647 u54 54) u118 118),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3514⟩,⟨⟨(R u9 Z631 9),Z5860,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨Z1749,Z7075,Z1749,Z1749⟩,⟨Z2626,Z7775,Z2626,Z2626⟩,Z3831⟩,⟨⟨Z1016,Z6324,Z1016,Z1016⟩,⟨Z1972,Z7421,Z1972,Z1972⟩,Z2984,Z4875⟩,⟨⟨(R u96 Z1229 96),Z6640,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2183,Z7525,Z2183,Z2183⟩,Z3211,Z5260⟩⟩,⟨⟨⟨Z356,Z5671,Z356,Z356⟩,⟨(R u96 Z1547 96),Z6886,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2411 48),Z7663,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3619⟩,⟨⟨(R Z692 u10 10),Z5994,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R (R Z1815 u67 67) u97 97),Z7108,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨Z2673,Z7801,Z2673,Z2673⟩,Z3875⟩,⟨⟨Z1044,Z6410,Z1044,Z1044⟩,⟨Z2019,Z7450,Z2019,Z2019⟩,Z3031,Z5028⟩,⟨⟨(R Z1333 u10 10),(R (R Z6726 u54 54) u118 118),(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u75 Z2235 75),Z7544,(R u75 Z2235 75),(R u75 Z2235 75)⟩,(R u112 (R u96 Z3300 96) 112),Z5306⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,Z5351,Z158,Z158⟩,⟨(R u89 Z1340 89),Z6740,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R u48 Z2255 48),(R (R Z7552 u54 54) u118 118),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3331⟩,⟨⟨Z379,Z5706,Z379,Z379⟩,⟨(R u96 Z1558 96),Z6932,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2432 112),(R (R Z7668 u54 54) u118 118),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3641⟩,⟨⟨Z724,(R (R Z6012 u54 54) u118 118),Z724,Z724⟩,⟨Z1822,Z7114,Z1822,Z1822⟩,⟨Z2680,Z7806,Z2680,Z2680⟩,Z3885⟩,⟨⟨(R (R Z1090 u81 81) u117 117),Z6422,(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨Z2026,Z7455,Z2026,Z2026⟩,(R Z3047 u121 121),Z5064⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z5416,(R u69 (R u65 Z221 65) 69),(R u69 (R u65 Z221 65) 69)⟩,⟨(R u89 Z1401 89),Z6800,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2311,Z7574,Z2311,Z2311⟩,Z3394⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z5749,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u32 Z1627 32),Z6972,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2479 112),Z7740,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3680⟩,⟨⟨Z883,(R (R Z6084 u54 54) u118 118),Z883,Z883⟩,⟨Z1859,Z7152,Z1859,Z1859⟩,⟨Z2822,Z7832,Z2822,Z2822⟩,Z4768⟩,⟨⟨Z1160,Z6467,Z1160,Z1160⟩,⟨(R u112 Z2067 112),(R (R Z7480 u54 54) u118 118),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3104,Z5137⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z5484,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u96 Z1451 96),Z6828,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2342,Z7619,Z2342,Z2342⟩,Z3491⟩,⟨⟨(R Z591 u10 10),Z5828,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1653 96),Z7021,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R Z2574 u118 118),(R (R Z7761 u54 54) u118 118),(R Z2574 u118 118),(R Z2574 u118 118)⟩,Z3793⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z6148,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R u69 Z1912 69),Z7407,(R u69 Z1912 69),(R u69 Z1912 69)⟩,Z2872,Z4821⟩,⟨⟨Z1198,Z6603,Z1198,Z1198⟩,⟨(R Z2162 u10 10),Z7504,(R Z2162 u10 10),(R Z2162 u10 10)⟩,(R (R Z3156 u117 117) u121 121),Z5192⟩⟩,⟨⟨⟨Z310,Z5564,Z310,Z310⟩,⟨(R u89 Z1510 89),(R (R Z6864 u54 54) u118 118),(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R u112 Z2386 112),Z7652,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3524⟩,⟨⟨(R u69 Z652 69),Z5869,(R u69 Z652 69),(R u69 Z652 69)⟩,⟨(R (R Z1761 u66 66) u97 97),Z7080,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨Z2648,Z7783,Z2648,Z2648⟩,Z3855⟩,⟨⟨Z1027,Z6340,Z1027,Z1027⟩,⟨Z1990,Z7428,Z1990,Z1990⟩,Z2992,Z4905⟩,⟨⟨(R u96 Z1242 96),(R (R Z6676 u54 54) u118 118),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2217,Z7531,Z2217,Z2217⟩,Z3251,Z5266⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z5369,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u74 Z1347 74),Z6744,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u112 Z2269 112),(R (R Z7557 u54 54) u118 118),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3339⟩,⟨⟨Z398,Z5714,Z398,Z398⟩,⟨(R u32 Z1578 32),Z6937,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2436 112),Z7672,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3647⟩,⟨⟨(R Z747 u11 11),Z6042,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨Z1843,Z7131,Z1843,Z1843⟩,⟨(R u53 (R u49 Z2698 49) 53),(R (R Z7811 u54 54) u118 118),(R u53 (R u49 Z2698 49) 53),(R u53 (R u49 Z2698 49) 53)⟩,Z4737⟩,⟨⟨Z1122,(R (R Z6432 u54 54) u118 118),Z1122,Z1122⟩,⟨(R u48 Z2032 48),Z7460,(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3052,Z5072⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),Z5423,(R u69 (R u65 Z231 65) 69),(R u69 (R u65 Z231 65) 69)⟩,⟨(R u32 Z1419 32),Z6812,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2315,Z7589,Z2315,Z2315⟩,Z3434⟩,⟨⟨(R u75 Z545 75),Z5765,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u32 Z1636 32),Z6993,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2483 112),Z7745,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3708⟩,⟨⟨Z920,Z6100,Z920,Z920⟩,⟨Z1865,Z7157,Z1865,Z1865⟩,⟨Z2832,Z7839,Z2832,Z2832⟩,Z4775⟩,⟨⟨Z1175,Z6480,Z1175,Z1175⟩,⟨Z2083,Z7484,Z2083,Z2083⟩,Z3109,Z5145⟩⟩,⟨⟨⟨(R u69 Z276 69),Z5505,(R u69 Z276 69),(R u69 Z276 69)⟩,⟨(R u96 Z1458 96),(R (R Z6843 u54 54) u118 118),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2352 48),(R (R Z7625 u54 54) u118 118),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3498⟩,⟨⟨(R u9 Z619 9),Z5834,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u96 Z1657 96),(R (R Z7029 u54 54) u118 118),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u113 Z2605 113),Z7768,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3800⟩,⟨⟨Z989,Z6164,Z989,Z989⟩,⟨Z1931,Z7413,Z1931,Z1931⟩,(R Z2892 u118 118),Z4853⟩,⟨⟨(R u32 Z1209 32),(R (R Z6612 u54 54) u118 118),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u74 Z2169 74),Z7508,(R u74 Z2169 74),(R u74 Z2169 74)⟩,(R Z3180 u54 54),Z5215⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z5586,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1522 32),Z6873,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2390 112),Z7656,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3568⟩,⟨⟨(R u69 Z659 69),Z5930,(R u69 Z659 69),(R u69 Z659 69)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z7088,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z7790 u54 54) u118 118),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3861⟩,⟨⟨Z1036,Z6364,Z1036,Z1036⟩,⟨Z2002,Z7432,Z2002,Z2002⟩,(R Z2996 u121 121),Z4923⟩,⟨⟨(R u89 Z1281 89),(R (R Z6688 u54 54) u118 118),(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2226,Z7535,Z2226,Z2226⟩,Z3261,Z5277⟩⟩⟩,⟨⟨⟨⟨Z185,Z5379,Z185,Z185⟩,⟨(R (R Z1381 u11 11) u25 25),Z6784,(R (R Z1381 u11 11) u25 25),(R (R Z1381 u11 11) u25 25)⟩,⟨(R u112 Z2279 112),Z7562,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3357⟩,⟨⟨Z405,Z5731,Z405,Z405⟩,⟨(R u96 Z1599 96),Z6942,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2465 48),(R (R Z7678 u54 54) u118 118),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3656⟩,⟨⟨Z777,Z6062,Z777,Z777⟩,⟨Z1847,Z7139,Z1847,Z1847⟩,⟨(R u53 Z2790 53),(R (R Z7818 u54 54) u118 118),(R u53 Z2790 53),(R u53 Z2790 53)⟩,Z4751⟩,⟨⟨Z1138,Z6446,Z1138,Z1138⟩,⟨(R u48 Z2045 48),(R (R Z7469 u54 54) u118 118),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3067,Z5101⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),Z5430,(R u69 (R u65 Z238 65) 69),(R u69 (R u65 Z238 65) 69)⟩,⟨(R u32 Z1430 32),Z6820,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2329,Z7606,Z2329,Z2329⟩,Z3451⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z5787,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u96 Z1645 96),(R (R Z7004 u54 54) u118 118),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 Z2506 113),(R (R Z7749 u54 54) u118 118),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3756⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z6118,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨Z1869,(R (R Z7166 u54 54) u118 118),Z1869,Z1869⟩,⟨(R Z2836 u117 117),(R (R Z7847 u54 54) u118 118),(R Z2836 u117 117),(R Z2836 u117 117)⟩,Z4805⟩,⟨⟨Z1186,(R (R Z6552 u54 54) u118 118),Z1186,Z1186⟩,⟨Z2110,Z7492,Z2110,Z2110⟩,(R u53 Z3119 53),Z5164⟩⟩,⟨⟨⟨(R u69 Z283 69),Z5537,(R u69 Z283 69),(R u69 Z283 69)⟩,⟨Z1486,(R (R Z6851 u54 54) u118 118),Z1486,Z1486⟩,⟨(R u48 Z2362 48),Z7644,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3505⟩,⟨⟨(R u9 Z625 9),Z5852,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z7069,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2615 113),Z7772,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3828⟩,⟨⟨Z1005,Z6300,Z1005,Z1005⟩,⟨Z1955,(R (R Z7418 u54 54) u118 118),Z1955,Z1955⟩,Z2962,Z4862⟩,⟨⟨(R u32 Z1218 32),Z6628,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u74 Z2178 74),Z7522,(R u74 Z2178 74),(R u74 Z2178 74)⟩,(R Z3206 u118 118),Z5231⟩⟩,⟨⟨⟨(R u69 Z340 69),Z5649,(R u69 Z340 69),(R u69 Z340 69)⟩,⟨(R u32 Z1534 32),Z6878,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2408 48),Z7660,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3616⟩,⟨⟨Z671,Z5982,Z671,Z671⟩,⟨Z1797,Z7098,Z1797,Z1797⟩,⟨Z2668,(R (R Z7798 u54 54) u118 118),Z2668,Z2668⟩,Z3866⟩,⟨⟨Z1040,Z6380,Z1040,Z1040⟩,⟨Z2013,Z7447,Z2013,Z2013⟩,Z3009,Z4971⟩,⟨⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z6721,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R u75 Z2231 75),(R (R Z7541 u54 54) u118 118),(R u75 Z2231 75),(R u75 Z2231 75)⟩,(R u48 (R u32 Z3280 32) 48),Z5303⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5394,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u89 Z1397 89),Z6794,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u112 Z2287 112),Z7569,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3384⟩,⟨⟨(R u74 Z501 74),Z5744,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1603 96),(R (R Z6954 u54 54) u118 118),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2474 112),Z7684,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3663⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6068,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1852,Z7143,Z1852,Z1852⟩,⟨Z2797,(R (R Z7824 u54 54) u118 118),Z2797,Z2797⟩,Z4758⟩,⟨⟨(R Z1145 u118 118),Z6458,(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨(R u112 Z2058 112),Z7476,(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3099,Z5107⟩⟩,⟨⟨⟨Z261,Z5464,Z261,Z261⟩,⟨(R u96 Z1444 96),(R (R Z6824 u54 54) u118 118),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2338,Z7610,Z2338,Z2338⟩,Z3460⟩,⟨⟨Z565,Z5810,Z565,Z565⟩,⟨(R u96 Z1649 96),Z7012,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u113 Z2552 113),Z7755,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3761⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z6136,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u53 Z1879 53),Z7402,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R Z2862 u54 54),Z4815⟩,⟨⟨Z1192,Z6588,Z1192,Z1192⟩,⟨Z2136,Z7497,Z2136,Z2136⟩,Z3141,Z5184⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5543,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u89 Z1503 89),Z6857,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u112 Z2376 112),Z7648,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3515⟩,⟨⟨Z634,Z5861,Z634,Z634⟩,⟨Z1750,Z7076,Z1750,Z1750⟩,⟨Z2628,Z7776,Z2628,Z2628⟩,Z3832⟩,⟨⟨Z1017,Z6328,Z1017,Z1017⟩,⟨(R Z1974 u118 118),Z7422,(R Z1974 u118 118),(R Z1974 u118 118)⟩,Z2985,Z4878⟩,⟨⟨(R u96 Z1232 96),(R (R Z6656 u54 54) u118 118),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2189,(R (R Z7526 u54 54) u118 118),Z2189,Z2189⟩,Z3222,Z5262⟩⟩,⟨⟨⟨Z357,Z5679,Z357,Z357⟩,⟨(R u96 Z1548 96),Z6891,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2428 112),Z7664,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3620⟩,⟨⟨(R Z694 u10 10),Z5996,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R (R Z1817 u67 67) u97 97),Z7109,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨Z2674,Z7802,Z2674,Z2674⟩,Z3876⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z6414,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z2021,Z7451,Z2021,Z2021⟩,Z3032,Z5053⟩,⟨⟨(R u89 Z1335 89),Z6733,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2236,Z7545,Z2236,Z2236⟩,(R u112 (R u96 Z3306 96) 112),Z5309⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z5362,Z159,Z159⟩,⟨(R u89 (R u74 Z1341 74) 89),Z6741,(R u89 (R u74 Z1341 74) 89),(R u89 (R u74 Z1341 74) 89)⟩,⟨(R u48 Z2259 48),Z7553,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3333⟩,⟨⟨Z380,Z5707,Z380,Z380⟩,⟨(R u96 Z1561 96),Z6933,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2433 112),Z7669,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3642⟩,⟨⟨Z738,Z6016,Z738,Z738⟩,⟨Z1828,Z7117,Z1828,Z1828⟩,⟨(R u53 (R u49 Z2692 49) 53),Z7807,(R u53 (R u49 Z2692 49) 53),(R u53 (R u49 Z2692 49) 53)⟩,Z3886⟩,⟨⟨Z1095,Z6424,Z1095,Z1095⟩,⟨Z2027,(R (R Z7456 u54 54) u118 118),Z2027,Z2027⟩,(R Z3048 u121 121),Z5065⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z5417,(R u69 (R u65 Z225 65) 69),(R u69 (R u65 Z225 65) 69)⟩,⟨(R u89 (R u75 Z1402 75) 89),(R (R Z6801 u54 54) u118 118),(R u89 (R u75 Z1402 75) 89),(R u89 (R u75 Z1402 75) 89)⟩,⟨Z2312,Z7575,Z2312,Z2312⟩,Z3397⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z5752,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u32 Z1628 32),Z6975,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2480 112),Z7741,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3699⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z6088,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1860,(R (R Z7153 u54 54) u118 118),Z1860,Z1860⟩,⟨Z2823,(R (R Z7833 u54 54) u118 118),Z2823,Z2823⟩,Z4769⟩,⟨⟨Z1161,Z6472,Z1161,Z1161⟩,⟨(R u112 Z2073 112),(R (R Z7481 u54 54) u118 118),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3105,Z5140⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z5487,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u96 Z1452 96),Z6840,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2343,Z7621,Z2343,Z2343⟩,Z3493⟩,⟨⟨(R u75 (R u74 Z593 74) 75),Z5830,(R u75 (R u74 Z593 74) 75),(R u75 (R u74 Z593 74) 75)⟩,⟨(R u96 Z1654 96),(R (R Z7022 u54 54) u118 118),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u113 Z2602 113),(R (R Z7762 u54 54) u118 118),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3794⟩,⟨⟨(R (R Z985 u67 67) u81 81),(R (R Z6152 u54 54) u118 118),(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨(R (R Z1918 u97 97) u117 117),Z7409,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,Z2873,Z4822⟩,⟨⟨Z1199,Z6604,Z1199,Z1199⟩,⟨Z2164,Z7505,Z2164,Z2164⟩,(R (R Z3157 u117 117) u121 121),Z5198⟩⟩,⟨⟨⟨Z320,Z5565,Z320,Z320⟩,⟨(R u89 Z1511 89),Z6865,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R u112 Z2387 112),Z7653,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3528⟩,⟨⟨(R u69 Z653 69),Z5870,(R u69 Z653 69),(R u69 Z653 69)⟩,⟨(R (R Z1762 u66 66) u97 97),Z7085,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R (R Z2649 u50 50) u51 51),Z7786,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3858⟩,⟨⟨Z1029,Z6348,Z1029,Z1029⟩,⟨Z1993,(R (R Z7429 u54 54) u118 118),Z1993,Z1993⟩,(R Z2993 u121 121),Z4910⟩,⟨⟨(R u96 Z1244 96),(R (R Z6678 u54 54) u118 118),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2218,Z7532,Z2218,Z2218⟩,Z3252,Z5267⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z5370,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R u74 Z1350 74),Z6780,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u112 Z2273 112),(R (R Z7558 u54 54) u118 118),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3341⟩,⟨⟨Z401,Z5724,Z401,Z401⟩,⟨(R u32 Z1579 32),Z6939,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2437 112),(R (R Z7673 u54 54) u118 118),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3649⟩,⟨⟨(R Z749 u11 11),Z6044,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1844,(R (R Z7132 u54 54) u118 118),Z1844,Z1844⟩,⟨(R u53 (R u49 Z2699 49) 53),Z7814,(R u53 (R u49 Z2699 49) 53),(R u53 (R u49 Z2699 49) 53)⟩,Z4740⟩,⟨⟨Z1126,Z6436,Z1126,Z1126⟩,⟨(R u48 Z2038 48),(R (R Z7463 u54 54) u118 118),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3054,Z5085⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),Z5426,(R u69 (R u65 Z232 65) 69),(R u69 (R u65 Z232 65) 69)⟩,⟨(R u32 Z1420 32),(R (R Z6813 u54 54) u118 118),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2326,(R (R Z7592 u54 54) u118 118),Z2326,Z2326⟩,Z3436⟩,⟨⟨(R u75 Z548 75),Z5767,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u32 Z1642 32),Z6994,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2484 112),Z7746,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3710⟩,⟨⟨Z924,Z6110,Z924,Z924⟩,⟨Z1866,(R (R Z7158 u54 54) u118 118),Z1866,Z1866⟩,⟨Z2833,Z7841,Z2833,Z2833⟩,Z4779⟩,⟨⟨Z1178,Z6536,Z1178,Z1178⟩,⟨(R u9 Z2087 9),Z7485,(R u9 Z2087 9),(R u9 Z2087 9)⟩,(R u53 Z3113 53),Z5146⟩⟩,⟨⟨⟨(R u69 Z277 69),Z5508,(R u69 Z277 69),(R u69 Z277 69)⟩,⟨Z1466,Z6847,Z1466,Z1466⟩,⟨(R u48 Z2359 48),(R (R Z7626 u54 54) u118 118),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3500⟩,⟨⟨Z621,Z5836,Z621,Z621⟩,⟨(R u96 Z1658 96),(R (R Z7030 u54 54) u118 118),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u113 Z2612 113),Z7769,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3823⟩,⟨⟨Z992,Z6168,Z992,Z992⟩,⟨Z1942,Z7414,Z1942,Z1942⟩,Z2946,Z4854⟩,⟨⟨(R u32 Z1210 32),Z6616,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2170,Z7509,Z2170,Z2170⟩,Z3181,Z5225⟩⟩,⟨⟨⟨(R u69 Z328 69),Z5597,(R u69 Z328 69),(R u69 Z328 69)⟩,⟨(R u32 Z1530 32),(R (R Z6874 u54 54) u118 118),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2402 48),Z7657,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3572⟩,⟨⟨Z660,(R (R Z5934 u54 54) u118 118),Z660,Z660⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z7089,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z2662,Z7793,Z2662,Z2662⟩,Z3862⟩,⟨⟨Z1037,Z6366,Z1037,Z1037⟩,⟨Z2004,Z7433,Z2004,Z2004⟩,(R Z2997 u121 121),Z4926⟩,⟨⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z6700,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u75 Z2228 75),Z7538,(R u75 Z2228 75),(R u75 Z2228 75)⟩,Z3262,Z5287⟩⟩⟩,⟨⟨⟨⟨Z186,Z5381,Z186,Z186⟩,⟨(R (R Z1383 u11 11) u25 25),Z6787,(R (R Z1383 u11 11) u25 25),(R (R Z1383 u11 11) u25 25)⟩,⟨(R u112 Z2280 112),Z7563,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3359⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z5733,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u96 Z1600 96),Z6943,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2471 48),(R (R Z7679 u54 54) u118 118),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3658⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6063,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1848,(R (R Z7140 u54 54) u118 118),Z1848,Z1848⟩,⟨(R u53 Z2791 53),Z7819,(R u53 Z2791 53),(R u53 Z2791 53)⟩,Z4752⟩,⟨⟨Z1142,Z6448,Z1142,Z1142⟩,⟨(R u48 Z2047 48),Z7470,(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3075,Z5103⟩⟩,⟨⟨⟨(R u69 (R u65 Z239 65) 69),Z5453,(R u69 (R u65 Z239 65) 69),(R u69 (R u65 Z239 65) 69)⟩,⟨(R u32 Z1431 32),Z6821,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2332,(R (R Z7607 u54 54) u118 118),Z2332,Z2332⟩,Z3452⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z5788,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u96 Z1646 96),Z7005,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117) u121 121),Z7750,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117) u121 121),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117) u121 121)⟩,Z3758⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z6130,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨Z1870,Z7169,Z1870,Z1870⟩,⟨(R Z2837 u117 117),(R (R Z7848 u54 54) u118 118),(R Z2837 u117 117),(R Z2837 u117 117)⟩,Z4806⟩,⟨⟨Z1187,Z6572,Z1187,Z1187⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),Z7493,(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,(R u53 Z3120 53),Z5167⟩⟩,⟨⟨⟨Z287,Z5538,Z287,Z287⟩,⟨(R u89 Z1497 89),Z6852,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u48 Z2363 48),Z7645,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3506⟩,⟨⟨Z628,Z5854,Z628,Z628⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z7070,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2616 113),Z7773,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3829⟩,⟨⟨Z1014,Z6312,Z1014,Z1014⟩,⟨Z1957,Z7419,Z1957,Z1957⟩,(R (R Z2968 u50 50) u57 57),Z4868⟩,⟨⟨(R u32 Z1219 32),Z6632,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u74 Z2181 74),Z7523,(R u74 Z2181 74),(R u74 Z2181 74)⟩,(R Z3208 u118 118),Z5234⟩⟩,⟨⟨⟨(R u69 Z341 69),Z5652,(R u69 Z341 69),(R u69 Z341 69)⟩,⟨(R u32 Z1535 32),Z6879,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2409 48),Z7661,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3617⟩,⟨⟨Z679,Z5983,Z679,Z679⟩,⟨(R (R Z1813 u67 67) u97 97),Z7099,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨Z2670,Z7799,Z2670,Z2670⟩,Z3868⟩,⟨⟨Z1041,(R (R Z6384 u54 54) u118 118),Z1041,Z1041⟩,⟨Z2015,(R (R Z7448 u54 54) u118 118),Z2015,Z2015⟩,(R (R Z3020 u51 51) u57 57),Z5001⟩,⟨⟨Z1307,Z6724,Z1307,Z1307⟩,⟨(R u75 Z2233 75),Z7542,(R u75 Z2233 75),(R u75 Z2233 75)⟩,(R u48 (R u32 Z3283 32) 48),Z5304⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z5407,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u89 (R u75 Z1398 75) 89),Z6796,(R u89 (R u75 Z1398 75) 89),(R u89 (R u75 Z1398 75) 89)⟩,⟨Z2295,Z7570,Z2295,Z2295⟩,Z3385⟩,⟨⟨(R u74 Z504 74),Z5745,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1604 96),Z6956,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2475 112),Z7685,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3665⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6074,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1854,(R (R Z7147 u54 54) u118 118),Z1854,Z1854⟩,⟨Z2807,(R (R Z7826 u54 54) u118 118),Z2807,Z2807⟩,Z4760⟩,⟨⟨(R Z1146 u118 118),Z6460,(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨(R u112 Z2061 112),Z7477,(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3100,Z5110⟩⟩,⟨⟨⟨Z262,Z5480,Z262,Z262⟩,⟨(R u96 Z1445 96),Z6825,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2339,Z7611,Z2339,Z2339⟩,Z3462⟩,⟨⟨(R (R Z586 u10 10) u11 11),Z5813,(R (R Z586 u10 10) u11 11),(R (R Z586 u10 10) u11 11)⟩,⟨(R u96 Z1650 96),Z7016,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u113 Z2556 113),Z7758,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3762⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z6138,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1893 u5 5) u33 33),Z7404,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,(R Z2864 u54 54),Z4816⟩,⟨⟨Z1195,Z6598,Z1195,Z1195⟩,⟨Z2144,Z7500,Z2144,Z2144⟩,Z3147,Z5185⟩⟩,⟨⟨⟨Z300,Z5547,Z300,Z300⟩,⟨(R u89 Z1505 89),(R (R Z6858 u54 54) u118 118),(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u112 Z2377 112),Z7649,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3517⟩,⟨⟨(R u9 Z637 9),Z5862,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨Z1752,(R (R Z7077 u54 54) u118 118),Z1752,Z1752⟩,⟨Z2645,(R (R Z7777 u54 54) u118 118),Z2645,Z2645⟩,Z3847⟩,⟨⟨Z1018,(R (R Z6330 u54 54) u118 118),Z1018,Z1018⟩,⟨(R Z1976 u118 118),Z7424,(R Z1976 u118 118),(R Z1976 u118 118)⟩,Z2987,Z4882⟩,⟨⟨(R u96 Z1235 96),Z6660,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2197,Z7527,Z2197,Z2197⟩,Z3234,Z5263⟩⟩,⟨⟨⟨Z359,Z5686,Z359,Z359⟩,⟨(R u96 Z1549 96),Z6892,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2429 112),Z7665,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3632⟩,⟨⟨Z695,Z6004,Z695,Z695⟩,⟨Z1818,Z7110,Z1818,Z1818⟩,⟨Z2675,(R (R Z7803 u54 54) u118 118),Z2675,Z2675⟩,Z3878⟩,⟨⟨Z1070,Z6416,Z1070,Z1070⟩,⟨Z2022,Z7452,Z2022,Z2022⟩,Z3034,Z5056⟩,⟨⟨(R u89 (R u74 Z1336 74) 89),Z6736,(R u89 (R u74 Z1336 74) 89),(R u89 (R u74 Z1336 74) 89)⟩,⟨(R u48 Z2248 48),(R (R Z7547 u54 54) u118 118),(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R u112 (R u96 Z3309 96) 112),Z5312⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z160,Z5363,Z160,Z160⟩,⟨(R u89 Z1342 89),Z6742,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R u48 Z2260 48),Z7554,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3335⟩,⟨⟨Z385,Z5712,Z385,Z385⟩,⟨(R u32 Z1573 32),Z6934,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2434 112),Z7670,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3644⟩,⟨⟨Z739,Z6020,Z739,Z739⟩,⟨Z1834,Z7128,Z1834,Z1834⟩,⟨(R u53 (R u49 Z2693 49) 53),(R (R Z7808 u54 54) u118 118),(R u53 (R u49 Z2693 49) 53),(R u53 (R u49 Z2693 49) 53)⟩,Z4733⟩,⟨⟨Z1101,Z6428,Z1101,Z1101⟩,⟨Z2028,Z7457,Z2028,Z2028⟩,(R Z3049 u121 121),Z5068⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),Z5420,(R u69 (R u65 Z226 65) 69),(R u69 (R u65 Z226 65) 69)⟩,⟨(R u75 Z1403 75),Z6802,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨Z2313,Z7576,Z2313,Z2313⟩,Z3432⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z5760,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u32 Z1629 32),(R (R Z6977 u54 54) u118 118),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2481 112),(R (R Z7743 u54 54) u118 118),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3703⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z6092,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1863,Z7154,Z1863,Z1863⟩,⟨Z2830,(R (R Z7834 u54 54) u118 118),Z2830,Z2830⟩,Z4773⟩,⟨⟨Z1164,(R (R Z6473 u54 54) u118 118),Z1164,Z1164⟩,⟨(R u112 Z2074 112),(R (R Z7482 u54 54) u118 118),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R u53 Z3107 53),Z5143⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5490,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u96 Z1456 96),Z6841,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2344,(R (R Z7623 u54 54) u118 118),Z2344,Z2344⟩,Z3495⟩,⟨⟨(R u74 Z605 74),Z5831,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u96 Z1655 96),(R (R Z7027 u54 54) u118 118),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2603 113),Z7765,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3797⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z6156,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨Z1924,Z7410,Z1924,Z1924⟩,Z2876,Z4825⟩,⟨⟨Z1200,Z6608,Z1200,Z1200⟩,⟨(R u74 Z2166 74),Z7506,(R u74 Z2166 74),(R u74 Z2166 74)⟩,Z3164,Z5205⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z5577,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨Z1516,(R (R Z6869 u54 54) u118 118),Z1516,Z1516⟩,⟨(R u112 Z2388 112),Z7654,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3564⟩,⟨⟨Z654,Z5871,Z654,Z654⟩,⟨(R (R Z1763 u66 66) u97 97),Z7086,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z7787 u54 54) u118 118),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3859⟩,⟨⟨Z1034,Z6354,Z1034,Z1034⟩,⟨Z1995,Z7430,Z1995,Z1995⟩,(R Z2994 u121 121),Z4916⟩,⟨⟨(R u96 Z1245 96),(R (R Z6680 u54 54) u118 118),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u75 Z2219 75),Z7533,(R u75 Z2219 75),(R u75 Z2219 75)⟩,Z3258,Z5269⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z5374,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u74 Z1353 74),Z6781,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u112 Z2274 112),(R (R Z7559 u54 54) u118 118),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3351⟩,⟨⟨Z403,Z5727,Z403,Z403⟩,⟨(R u32 Z1580 32),Z6940,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2457 48),Z7674,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3651⟩,⟨⟨(R u75 Z768 75),Z6050,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨Z1845,Z7133,Z1845,Z1845⟩,⟨(R u53 (R u49 Z2700 49) 53),Z7815,(R u53 (R u49 Z2700 49) 53),(R u53 (R u49 Z2700 49) 53)⟩,Z4743⟩,⟨⟨Z1127,Z6440,Z1127,Z1127⟩,⟨(R u48 Z2039 48),Z7467,(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3055,Z5088⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),Z5427,(R u69 (R u65 Z233 65) 69),(R u69 (R u65 Z233 65) 69)⟩,⟨(R u32 Z1425 32),Z6814,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2327,Z7593,Z2327,Z2327⟩,Z3437⟩,⟨⟨(R u75 Z557 75),Z5784,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u96 Z1643 96),(R (R Z6996 u54 54) u118 118),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2485 112),Z7747,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3712⟩,⟨⟨Z927,Z6112,Z927,Z927⟩,⟨Z1867,(R (R Z7163 u54 54) u118 118),Z1867,Z1867⟩,⟨(R Z2834 u117 117),Z7842,(R Z2834 u117 117),(R Z2834 u117 117)⟩,Z4799⟩,⟨⟨Z1184,Z6539,Z1184,Z1184⟩,⟨(R u9 Z2090 9),Z7488,(R u9 Z2090 9),(R u9 Z2090 9)⟩,(R u53 Z3114 53),Z5147⟩⟩,⟨⟨⟨(R u69 Z281 69),Z5534,(R u69 Z281 69),(R u69 Z281 69)⟩,⟨Z1476,Z6848,Z1476,Z1476⟩,⟨(R u48 Z2360 48),Z7629,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3501⟩,⟨⟨Z622,Z5837,Z622,Z622⟩,⟨Z1712,Z7033,Z1712,Z1712⟩,⟨(R u113 Z2613 113),Z7770,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3826⟩,⟨⟨Z993,Z6294,Z993,Z993⟩,⟨(R Z1950 u54 54),Z7416,(R Z1950 u54 54),(R Z1950 u54 54)⟩,Z2958,Z4859⟩,⟨⟨(R u32 Z1215 32),Z6620,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u74 Z2171 74),Z7510,(R u74 Z2171 74),(R u74 Z2171 74)⟩,(R Z3182 u54 54),Z5227⟩⟩,⟨⟨⟨(R u69 Z329 69),Z5603,(R u69 Z329 69),(R u69 Z329 69)⟩,⟨(R u32 Z1531 32),(R (R Z6875 u54 54) u118 118),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2405 48),Z7658,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3613⟩,⟨⟨(R u69 Z664 69),Z5954,(R u69 Z664 69),(R u69 Z664 69)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z7090 u54 54) u118 118),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨Z2664,Z7796,Z2664,Z2664⟩,Z3863⟩,⟨⟨Z1038,Z6368,Z1038,Z1038⟩,⟨Z2006,Z7444,Z2006,Z2006⟩,Z2998,Z4929⟩,⟨⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z6713,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨Z2229,Z7539,Z2229,Z2229⟩,Z3264,Z5288⟩⟩⟩,⟨⟨⟨⟨Z187,Z5389,Z187,Z187⟩,⟨(R u89 Z1388 89),(R (R Z6788 u54 54) u118 118),(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u112 Z2281 112),Z7565,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3372⟩,⟨⟨(R u74 Z497 74),Z5740,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1601 96),Z6944,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2472 112),(R (R Z7680 u54 54) u118 118),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3660⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6064,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1850,Z7141,Z1850,Z1850⟩,⟨Z2795,Z7822,Z2795,Z2795⟩,Z4754⟩,⟨⟨(R Z1143 u118 118),Z6454,(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨(R u48 Z2048 48),(R (R Z7474 u54 54) u118 118),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3077,Z5104⟩⟩,⟨⟨⟨(R u69 Z244 69),Z5459,(R u69 Z244 69),(R u69 Z244 69)⟩,⟨(R u32 Z1432 32),Z6822,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2333,Z7608,Z2333,Z2333⟩,Z3454⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z5794,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u96 Z1647 96),Z7009,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u113 Z2550 113),Z7753,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3759⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z6132,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨Z1871,Z7398,Z1871,Z1871⟩,⟨(R Z2839 u117 117),Z7852,(R Z2839 u117 117),(R Z2839 u117 117)⟩,Z4808⟩,⟨⟨Z1189,Z6580,Z1189,Z1189⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),Z7494,(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,Z3121,Z5178⟩⟩,⟨⟨⟨Z288,Z5540,Z288,Z288⟩,⟨(R u89 Z1499 89),Z6855,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u48 Z2364 48),Z7646,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3512⟩,⟨⟨(R u9 Z630 9),Z5859,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z7072,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2617 113),Z7774,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3830⟩,⟨⟨Z1015,Z6320,Z1015,Z1015⟩,⟨(R Z1971 u118 118),Z7420,(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R (R Z2970 u50 50) u57 57),Z4871⟩,⟨⟨(R u32 Z1221 32),(R (R Z6636 u54 54) u118 118),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u74 Z2182 74),Z7524,(R u74 Z2182 74),(R u74 Z2182 74)⟩,(R Z3210 u118 118),Z5257⟩⟩,⟨⟨⟨Z354,Z5658,Z354,Z354⟩,⟨(R u96 Z1546 96),Z6882,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2410 48),(R (R Z7662 u54 54) u118 118),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3618⟩,⟨⟨Z680,Z5992,Z680,Z680⟩,⟨(R (R Z1814 u67 67) u97 97),(R (R Z7102 u54 54) u118 118),(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨Z2672,Z7800,Z2672,Z2672⟩,Z3874⟩,⟨⟨Z1042,Z6402,Z1042,Z1042⟩,⟨Z2017,Z7449,Z2017,Z2017⟩,(R (R Z3023 u51 51) u57 57),Z5007⟩,⟨⟨(R (R Z1330 u10 10) u25 25),Z6725,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨(R u75 Z2234 75),Z7543,(R u75 Z2234 75),(R u75 Z2234 75)⟩,(R u48 (R u32 Z3284 32) 48),Z5305⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z5413,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u89 Z1399 89),Z6797,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2305,Z7571,Z2305,Z2305⟩,Z3388⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z5746,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u96 Z1605 96),Z6961,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2476 112),Z7687,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3668⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6076,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1856,Z7148,Z1856,Z1856⟩,⟨Z2818,Z7829,Z2818,Z2818⟩,Z4763⟩,⟨⟨(R Z1147 u118 118),Z6462,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u112 Z2064 112),Z7478,(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3101,Z5111⟩⟩,⟨⟨⟨Z263,Z5481,Z263,Z263⟩,⟨(R u96 Z1446 96),Z6826,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2340,(R (R Z7613 u54 54) u118 118),Z2340,Z2340⟩,Z3488⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z5815,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R u96 Z1651 96),(R (R Z7017 u54 54) u118 118),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u113 Z2557 113),(R (R Z7759 u54 54) u118 118),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3763⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z6140,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u69 Z1901 69),Z7405,(R u69 Z1901 69),(R u69 Z1901 69)⟩,Z2865,Z4817⟩,⟨⟨Z1196,Z6601,Z1196,Z1196⟩,⟨(R Z2158 u10 10),Z7502,(R Z2158 u10 10),(R Z2158 u10 10)⟩,(R (R Z3152 u117 117) u121 121),Z5186⟩⟩,⟨⟨⟨Z308,Z5550,Z308,Z308⟩,⟨Z1507,Z6859,Z1507,Z1507⟩,⟨(R u112 Z2378 112),Z7650,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3519⟩,⟨⟨(R u69 Z646 69),Z5865,(R u69 Z646 69),(R u69 Z646 69)⟩,⟨Z1755,Z7078,Z1755,Z1755⟩,⟨Z2646,Z7781,Z2646,Z2646⟩,Z3852⟩,⟨⟨Z1019,(R (R Z6332 u54 54) u118 118),Z1019,Z1019⟩,⟨Z1977,Z7425,Z1977,Z1977⟩,Z2988,Z4900⟩,⟨⟨(R u96 Z1238 96),Z6664,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2203,Z7528,Z2203,Z2203⟩,Z3235,Z5264⟩⟩,⟨⟨⟨Z360,Z5692,Z360,Z360⟩,⟨(R u96 Z1556 96),Z6894,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2430 112),Z7666,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3633⟩,⟨⟨(R Z697 u10 10),Z6008,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1820,Z7111,Z1820,Z1820⟩,⟨Z2676,Z7804,Z2676,Z2676⟩,Z3880⟩,⟨⟨(R u69 Z1071 69),Z6418,(R u69 Z1071 69),(R u69 Z1071 69)⟩,⟨Z2024,Z7453,Z2024,Z2024⟩,Z3035,Z5058⟩,⟨⟨(R u89 Z1338 89),Z6738,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u48 Z2253 48),Z7549,(R u48 Z2253 48),(R u48 Z2253 48)⟩,(R u112 (R u96 Z3310 96) 112),Z5326⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21242 ok21242)
