import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s12413 : Store4 := (node (node (node (node (node (lf 57349) (lf 16980091053) (lf 3195139) (lf 57349)) (node (lf 96216999387275) (lf 130305886871749) (lf 3449251) (lf 96216999387275)) (node (lf 810742502202318980) (lf 8120901717) (lf 107761535320076) (lf 810742502202318980)) (node (lf 102816619585683) (lf 16443547813) (lf 1720402) (lf 102816619585683))) (node (node (lf 13221568645) (lf 1613893) (lf 3277083) (lf 13221568645)) (node (lf 936845489248256136) (lf 14027448525) (lf 9298140884738121613342) (lf 936845489248256136)) (node (lf 12416524425) (lf 8255135819) (lf 82472901722126) (lf 12416524425)) (node (lf 134702591025317) (lf 1639378441399271468) (lf 107762206408726) (lf 134702591025317))) (node (node (lf 900803498022609028) (lf 1753294) (lf 3547567) (lf 900803498022609028)) (node (lf 963870386419851410) (lf 1089990970954121427) (lf 134149546344456) (lf 963870386419851410)) (node (lf 12684992677) (lf 14832853197) (lf 134149948997646) (lf 12684992677)) (node (lf 12819292311) (lf 2007157) (lf 115459727441956) (lf 12819292311))) (node (node (lf 1155085) (lf 1053962173398221003) (lf 3342675) (lf 1155085)) (node (lf 1302559) (lf 1098999269854716114) (lf 78074720927756) (lf 1302559)) (node (lf 7583703057) (lf 1585318752055656528) (lf 134151425392676) (lf 7583703057)) (node (lf 12685107379) (lf 136905573990584) (lf 7748542345840383574084) (lf 12685107379)))) (node (node (node (lf 1204357) (lf 12819292335) (lf 3318163) (lf 1204357)) (node (lf 113811198828687) (lf 130305886871693) (lf 3277179) (lf 113811198828687)) (node (lf 1026919682631049348) (lf 14564384921) (lf 129751768203276) (lf 1026919682631049348)) (node (lf 1089973376486105234) (lf 7583899689) (lf 1998964) (lf 1089973376486105234))) (node (node (lf 882795696314450053) (lf 1459212463588810756) (lf 3522845) (lf 882795696314450053)) (node (lf 14161436819) (lf 14027432137) (lf 8707493781512778776584) (lf 14161436819)) (node (lf 15772016813) (lf 122610245066955) (lf 7231925395697705566222) (lf 15772016813)) (node (lf 1098979476296319140) (lf 9298226494919463764140) (lf 9224317875248083648534) (lf 1098979476296319140))) (node (node (lf 1138699) (lf 14564270277) (lf 3293509) (lf 1138699)) (node (lf 3959676957) (lf 1089990970954113170) (lf 9002686722688942260232) (lf 3959676957)) (node (lf 15906349229) (lf 16980353237) (lf 107762206408726) (lf 15906349229)) (node (lf 8120639541) (lf 139104664576213) (lf 7748515314347014651954) (lf 8120639541))) (node (node (lf 80999653353768227677749252) (lf 1053962173398212746) (lf 3473761) (lf 80999653353768227677749252)) (node (lf 122058542669974) (lf 1761367) (lf 1146892) (lf 122058542669974)) (node (lf 16174686383) (lf 1810649) (lf 115460666966066) (lf 16174686383)) (node (lf 16845856947) (lf 9372081034554964132026) (lf 115461874925636) (lf 16845856947)))) (node (node (node (lf 872488965) (lf 17114325167) (lf 3482023) (lf 872488965)) (node (lf 927837191354310794) (lf 8707854107422429315212) (lf 8043618164838932889616) (lf 927837191354310794)) (node (lf 1491112) (lf 16711885001) (lf 115458251046926) (lf 1491112)) (node (lf 33538661834789) (lf 15906726091) (lf 7748371183765775745046) (lf 33538661834789))) (node (node (lf 1122313) (lf 1026937276964864197) (lf 3326245) (lf 1122313)) (node (lf 10256777031044749778950) (lf 14027399313) (lf 6567680476157833232392) (lf 10256777031044749778950)) (node (lf 128655344124076) (lf 999920078253867210) (lf 7748515294555805351950) (lf 128655344124076)) (node (lf 1396149973103861782) (lf 16846332147) (lf 7231925407792333471780) (lf 1396149973103861782))) (node (node (lf 122891) (lf 1663051) (lf 3260747) (lf 122891)) (node (lf 1270046982769180682) (lf 64327135158341) (lf 97865662087176) (lf 1270046982769180682)) (node (lf 8707709976289488437388) (lf 14967070935) (lf 1228822) (lf 8707709976289488437388)) (node (lf 16711622839) (lf 9298262528114529304756) (lf 8707773027779420438578) (lf 16711622839))) (node (node (lf 7526974222789667537028) (lf 59928551710789) (lf 3342701) (lf 7526974222789667537028)) (node (lf 1315079681179164676) (lf 14564384919) (lf 9224047653772882788364) (lf 1315079681179164676)) (node (lf 11879653521) (lf 1925349) (lf 111063828348996) (lf 11879653521)) (node (lf 12685107381) (lf 14020088509751603462204) (lf 137452107808836) (lf 12685107381)))) (node (node (node (lf 4630618117) (lf 1548473) (lf 3244303) (lf 4630618117)) (node (lf 114908697059465) (lf 13893197967) (lf 8043555121041219354652) (lf 114908697059465)) (node (lf 11879653541) (lf 52232909905995) (lf 6567716508253387145230) (lf 11879653541)) (node (lf 134702591025331) (lf 1925323) (lf 97866601611286) (lf 134702591025331))) (node (node (lf 110512261111941) (lf 1026937276964839556) (lf 3326259) (lf 110512261111941)) (node (lf 819742003801809042) (lf 185823505580115) (lf 97865662087176) (lf 819742003801809042)) (node (lf 1417261) (lf 1126021967331868874) (lf 111060204470286) (lf 1417261)) (node (lf 1515703) (lf 1990867) (lf 107763145932836) (lf 1515703))) (node (node (lf 13624254603) (lf 1486237360156401674) (lf 3195219) (lf 13624254603)) (node (lf 1286173) (lf 121510330785989) (lf 134149546344456) (lf 1286173)) (node (lf 1564847) (lf 17114587351) (lf 111061680865316) (lf 1564847)) (node (lf 12416524441) (lf 139654621479094) (lf 115460666966066) (lf 12416524441))) (node (node (lf 81604190059559036492267526) (lf 114912724082885) (lf 3277173) (lf 81604190059559036492267526)) (node (lf 125906229469349) (lf 14430134423) (lf 7453286323483111211020) (lf 125906229469349)) (node (lf 168229171789875) (lf 16443613413) (lf 115462277578826) (lf 168229171789875)) (node (lf 12685058221) (lf 1139548161054572732) (lf 137453047332946) (lf 12685058221))))) (node (node (node (node (lf 90117) (lf 4228309023) (lf 3227907) (lf 90117)) (node (lf 113809185431691) (lf 112713566560397) (lf 3187075) (lf 113809185431691)) (node (lf 1026919682631073957) (lf 5973385241) (lf 9224254819355742208012) (lf 1026919682631073957)) (node (lf 133603213598867) (lf 15369543845) (lf 134154512400466) (lf 133603213598867))) (node (node (lf 11074117765) (lf 46734412161093) (lf 3326235) (lf 11074117765)) (node (lf 936845489248239752) (lf 14027448521) (lf 8043618180232095678508) (lf 936845489248239752)) (node (lf 828759099802157192) (lf 121510733439179) (lf 6567779558648170446862) (lf 828759099802157192)) (node (lf 134702859460773) (lf 9298240007368016167116) (lf 8707773012386257649686) (lf 134702859460773))) (node (node (lf 900812294115631236) (lf 1646665) (lf 3178821) (lf 900812294115631236)) (node (lf 101165338640520) (lf 981902380739747986) (lf 137448081276936) (lf 101165338640520)) (node (lf 11611185293) (lf 16980353243) (lf 137448483930126) (lf 11611185293)) (node (lf 1564855) (lf 66528305913909) (lf 9224317882944665042980) (lf 1564855))) (node (node (lf 24740957921293) (lf 981897982156300426) (lf 3539285) (lf 24740957921293)) (node (lf 2080563215) (lf 1098997070630109380) (lf 90169349013516) (lf 2080563215)) (node (lf 11879702701) (lf 1827037) (lf 137449960325156) (lf 11879702701)) (node (lf 16845873339) (lf 1702428837122097210) (lf 8707773037675025088580) (lf 16845873339)))) (node (node (node (lf 1204363) (lf 12819292319) (lf 3326211) (lf 1204363)) (node (lf 783713206245908618) (lf 8707854109071898132676) (lf 3309947) (lf 783713206245908618)) (node (lf 12282355881) (lf 14564368585) (lf 134149814779916) (lf 12282355881)) (node (lf 1089973376620322962) (lf 8120770601) (lf 2048122) (lf 1089973376620322962))) (node (node (lf 1006706695) (lf 1459212463857246212) (lf 3178789) (lf 1006706695)) (node (lf 115460667523219) (lf 16174948557) (lf 76974940848136) (lf 115460667523219)) (node (lf 12550791307) (lf 138003676356819) (lf 8707664921597154050062) (lf 12550791307)) (node (lf 1098981675319574692) (lf 1657386792527724592) (lf 129752439291926) (lf 1098981675319574692))) (node (node (lf 1006739467) (lf 13490495625) (lf 3342661) (lf 1006739467)) (node (lf 6107160605) (lf 1744981) (lf 6567779555349635563528) (lf 6107160605)) (node (lf 15906218125) (lf 14832803997) (lf 111060741341206) (lf 15906218125)) (node (lf 12416639157) (lf 139104933028053) (lf 107764085456946) (lf 12416639157))) (node (node (lf 112710479126669) (lf 1679437) (lf 3514795) (lf 112710479126669)) (node (lf 122058542669966) (lf 14564384979) (lf 134149814779916) (lf 122058542669966)) (node (lf 11879686313) (lf 1810641) (lf 129754318340146) (lf 11879686313)) (node (lf 1126004373065261234) (lf 9298289549712696230074) (lf 9224317900536851087428) (lf 1126004373065261234)))) (node (node (node (lf 2483101701) (lf 1564861) (lf 3211529) (lf 2483101701)) (node (lf 1187857) (lf 1695823) (lf 7822338300747308433424) (lf 1187857)) (node (lf 1491118) (lf 14564270233) (lf 129751902421006) (lf 1491118)) (node (lf 64324987412517) (lf 1941739) (lf 90170020102166) (lf 64324987412517))) (node (node (lf 79791760605864921497911300) (lf 954875284611965060) (lf 3162419) (lf 79791760605864921497911300)) (node (lf 10256777044239291965446) (lf 1728595) (lf 7231763262812585050120) (lf 10256777044239291965446)) (node (lf 128654538801290) (lf 1126021967399051474) (lf 107761669537806) (lf 128654538801290)) (node (lf 12416639155) (lf 16443662547) (lf 97867541135396) (lf 12416639155))) (node (node (lf 5033287691) (lf 50033081294923) (lf 3293515) (lf 5033287691)) (node (lf 1270064574955225098) (lf 12544308438262711230546) (lf 107761266884616) (lf 1270064574955225098)) (node (lf 1433647) (lf 14967070927) (lf 134150485868566) (lf 1433647)) (node (lf 12416622761) (lf 139654621708502) (lf 111062620389426) (lf 12416622761))) (node (node (lf 7527046280383705464964) (lf 42336231399437) (lf 3285391) (lf 7527046280383705464964)) (node (lf 1315079681447600132) (lf 14967038163) (lf 7453223273088327909388) (lf 1315079681447600132)) (node (lf 16174686377) (lf 1990885) (lf 115461874925636) (lf 16174686377)) (node (lf 12685107373) (lf 139105067245789) (lf 115462277578826) (lf 12685107373)))) (node (node (node (lf 4630814725) (lf 1548465) (lf 3211543) (lf 4630814725)) (node (lf 97316510998665) (lf 14966972559) (lf 7822338307344378200092) (lf 97316510998665)) (node (lf 12416524453) (lf 67626072694859) (lf 7231799294908138962958) (lf 12416524453)) (node (lf 103915996995749) (lf 1941613) (lf 9224173760060007530518) (lf 103915996995749))) (node (node (lf 110512261177481) (lf 14430101705) (lf 3424565) (lf 110512261177481)) (node (lf 963857191877664914) (lf 185823505596499) (lf 107761266884616) (lf 963857191877664914)) (node (lf 59926403915789) (lf 6241820701) (lf 115458251046926) (lf 59926403915789)) (node (lf 12819292339) (lf 1990835) (lf 7748542328248197529636) (lf 12819292339))) (node (node (lf 1171595) (lf 1486237360290619402) (lf 3227987) (lf 1171595)) (node (lf 1279072875734867980) (lf 134705007206611) (lf 137448081276936) (lf 1279072875734867980)) (node (lf 1433743) (lf 14967038111) (lf 115459727441956) (lf 1433743)) (node (lf 16711622825) (lf 139654218825910) (lf 9224317890641246437426) (lf 16711622825))) (node (node (lf 81605370651179753903570950) (lf 130306155323595) (lf 3309941) (lf 81605370651179753903570950)) (node (lf 125905424130181) (lf 1827031) (lf 97865930522636) (lf 125905424130181)) (node (lf 168229171806259) (lf 15906676933) (lf 129755928952906) (lf 168229171806259)) (node (lf 12685058205) (lf 2089087) (lf 12685058205) (lf 12685058205))))) (node (node (node (node (lf 141837671120900) (lf 12819325111) (lf 3260675) (lf 141837671120900)) (node (lf 113811198713999) (lf 130306960629963) (lf 3219847) (lf 113811198713999)) (node (lf 1026915284316102788) (lf 14564384981) (lf 115458116829196) (lf 1026915284316102788)) (node (lf 1089973376620331187) (lf 1099008066820014244) (lf 1933420) (lf 1089973376620331187))) (node (node (lf 13221601413) (lf 1459212463857270853) (lf 3440925) (lf 13221601413)) (node (lf 12013723795) (lf 16174948559) (lf 5239505895649074839560) (lf 12013723795)) (node (lf 12550791341) (lf 138003542139091) (lf 7748371179367729233934) (lf 12550791341)) (node (lf 846777897163571364) (lf 9298240007368016167084) (lf 111060741341206) (lf 846777897163571364))) (node (node (lf 900812294652502148) (lf 4899512329) (lf 3227973) (lf 900812294652502148)) (node (lf 118759605084310) (lf 1089988771796639890) (lf 6567716504954852261896) (lf 118759605084310)) (node (lf 15906218149) (lf 14832853149) (lf 90170020102166) (lf 15906218149)) (node (lf 1499287) (lf 1675405039931916340) (lf 137449960325156) (lf 1499287))) (node (node (lf 42334217707533) (lf 1053955576194228362) (lf 3318163) (lf 42334217707533)) (node (lf 104464276177038) (lf 1098999269653364932) (lf 107761535320076) (lf 104464276177038)) (node (lf 11879702697) (lf 1827033) (lf 107764085456946) (lf 11879702697)) (node (lf 12819325107) (lf 1702429936633724986) (lf 111063828348996) (lf 12819325107)))) (node (node (node (lf 9799024772) (lf 17114325175) (lf 3350935) (lf 9799024772)) (node (lf 927828394321764490) (lf 8707800064226900869260) (lf 3506557) (lf 927828394321764490)) (node (lf 12215238824) (lf 16711885013) (lf 90169483231246) (lf 12215238824)) (node (lf 1482805) (lf 1621361844067827752) (lf 137455329034356) (lf 1482805))) (node (node (lf 1543577607) (lf 117111747322053) (lf 3260709) (lf 1543577607)) (node (lf 1237015) (lf 14027432081) (lf 78074452492296) (lf 1237015)) (node (lf 15772115119) (lf 138003676356811) (lf 97866064740366) (lf 15772115119)) (node (lf 1098981675520925860) (lf 16174940336) (lf 9224434968838395494422) (lf 1098981675520925860))) (node (node (lf 106507) (lf 14564270217) (lf 3162443) (lf 106507)) (node (lf 6107389981) (lf 48933972369477) (lf 7748371176069194350600) (lf 6107389981)) (node (lf 130304007577765) (lf 16980353229) (lf 115458787917846) (lf 130304007577765)) (node (lf 12416639145) (lf 136905641074869) (lf 9224254840246463135794) (lf 12416639145))) (node (node (lf 112711552966797) (lf 44535388921925) (lf 3309929) (lf 112711552966797)) (node (lf 999903581552427150) (lf 14564384979) (lf 7231799293808627335180) (lf 999903581552427150)) (node (lf 11879686289) (lf 1777873) (lf 1458226) (lf 11879686289)) (node (lf 4094074909) (lf 2072701) (lf 129755526299716) (lf 4094074909)))) (node (node (node (lf 4630585349) (lf 1564857) (lf 3244301) (lf 4630585349)) (node (lf 9346855575561) (lf 14027448523) (lf 6346391615862070296604) (lf 9346855575561)) (node (lf 1384489) (lf 1794139) (lf 1163278) (lf 1384489)) (node (lf 11363716799950966136868) (lf 16846250187) (lf 7231925400095752077334) (lf 11363716799950966136868))) (node (node (lf 92918464454789) (lf 1026932878649892996) (lf 3277107) (lf 92918464454789)) (node (lf 118209782161559) (lf 1522266157846528083) (lf 7748272096877392019464) (lf 118209782161559)) (node (lf 128655344107658) (lf 1126021967399051466) (lf 9224254820455253835790) (lf 128655344107658)) (node (lf 12416639155) (lf 16443662515) (lf 9224173767756588924964) (lf 12416639155))) (node (node (lf 614411) (lf 1486237360290627659) (lf 3342667) (lf 614411)) (node (lf 1270064576834273290) (lf 119311307530437) (lf 115457848393736) (lf 1270064576834273290)) (node (lf 1450159) (lf 14967070879) (lf 97867541135396) (lf 1450159)) (node (lf 12416622745) (lf 139654621708470) (lf 9002920932959310135346) (lf 12416622745))) (node (node (lf 7527046286980775231620) (lf 59928551710733) (lf 3457393) (lf 7527046286980775231620)) (node (lf 95119098552453) (lf 14967038163) (lf 7748371178268217606156) (lf 95119098552453)) (node (lf 1466419) (lf 1990891) (lf 1605700) (lf 1466419)) (node (lf 12685107357) (lf 139105067245757) (lf 129756465823826) (lf 12685107357)))) (node (node (node (lf 9463472261) (lf 1515697) (lf 3277079) (lf 9463472261)) (node (lf 792713258540826760) (lf 999913480378728590) (lf 6862963501421172195358) (lf 792713258540826760)) (node (lf 11342749833) (lf 6107586635) (lf 7453160223793056235534) (lf 11342749833)) (node (lf 134702859460787) (lf 68726792233005) (lf 7453367393773962166294) (lf 134702859460787))) (node (node (lf 110512261243017) (lf 1687752) (lf 3506487) (lf 110512261243017)) (node (lf 963870386017198226) (lf 118211795902611) (lf 111059801817096) (lf 963870386017198226)) (node (lf 11879686309) (lf 8389369885) (lf 129751902421006) (lf 11879686309)) (node (lf 12282388631) (lf 16846315731) (lf 111061680865316) (lf 12282388631))) (node (node (lf 13624270987) (lf 120410416455883) (lf 3277139) (lf 13624270987)) (node (lf 14765236364) (lf 134704470319301) (lf 7231763265011608305676) (lf 14765236364)) (node (lf 12819226767) (lf 17114587343) (lf 129753378816036) (lf 12819226767)) (node (lf 1531963) (lf 1693419988130136120) (lf 129754318340146) (lf 1531963))) (node (node (lf 81605370723237347941498886) (lf 114912724082829) (lf 3252619) (lf 81605370723237347941498886)) (node (lf 125906229502117) (lf 1761431) (lf 7453367388276404027404) (lf 125906229502117)) (node (lf 100617462112403) (lf 15906676901) (lf 1654858) (lf 100617462112403)) (node (lf 16980091061) (lf 140204511576254) (lf 16980091061) (lf 16980091061))))) (node (node (node (node (lf 1138821) (lf 12819325103) (lf 3293443) (lf 1138821)) (node (lf 113811198697611) (lf 121509793849485) (lf 3244411) (lf 113811198697611)) (node (lf 1026919682362613892) (lf 14564384969) (lf 9224317869750525509644) (lf 1026919682362613892)) (node (lf 1089971177462849682) (lf 991305) (lf 134156257230956) (lf 1089971177462849682))) (node (node (lf 13221798021) (lf 1459208065542299652) (lf 3490077) (lf 13221798021)) (node (lf 14161207443) (lf 14027448465) (lf 76974940848136) (lf 14161207443)) (node (lf 11745468555) (lf 138003542139083) (lf 90169483231246) (lf 11745468555)) (node (lf 1098981675520925874) (lf 8855504637150434525356) (lf 115458787917846) (lf 1098981675520925874))) (node (node (lf 900812294652559497) (lf 14027399365) (lf 3260741) (lf 900812294652559497)) (node (lf 118759605084296) (lf 1089990970819895442) (lf 8707538817509052563464) (lf 118759605084296)) (node (lf 12684992653) (lf 14832804045) (lf 97866601611286) (lf 12684992653)) (node (lf 3825655861) (lf 1675407238955171892) (lf 7453367409167124955186) (lf 3825655861))) (node (node (lf 42334217805837) (lf 1053962173263995018) (lf 3440993) (lf 42334217805837)) (node (lf 122056462221454) (lf 1098999269854716100) (lf 115458116829196) (lf 122056462221454)) (node (lf 11879702673) (lf 1827025) (lf 111062620389426) (lf 11879702673)) (node (lf 16845889723) (lf 9372081034555501002938) (lf 9224281871739832057924) (lf 16845889723)))) (node (node (node (lf 1089541) (lf 12819226783) (lf 3449251) (lf 1089541)) (node (lf 927837190414786698) (lf 8707854109071898132620) (lf 7822122127965194256400) (lf 927837190414786698)) (node (lf 1425576) (lf 14564368537) (lf 111060204470286) (lf 1425576)) (node (lf 31339638579237) (lf 16846266603) (lf 6567779563046216957974) (lf 31339638579237))) (node (node (lf 1543626759) (lf 125907840344261) (lf 3309861) (lf 1543626759)) (node (lf 30238650327047) (lf 16174948553) (lf 5534662808028219293704) (lf 30238650327047)) (node (lf 102266259734666) (lf 138003407855819) (lf 7453367389375915655182) (lf 102266259734666)) (node (lf 1499191) (lf 2007283) (lf 134150485868566) (lf 1499191))) (node (node (lf 5033271307) (lf 972891882211803272) (lf 3244363) (lf 5033271307)) (node (lf 6107389983) (lf 51132995625029) (lf 7231925392399170682888) (lf 6107389983)) (node (lf 130304812884133) (lf 14832738461) (lf 129752439291926) (lf 130304812884133)) (node (lf 12416639129) (lf 139104664461525) (lf 7748542335944778924082) (lf 12416639129))) (node (node (lf 6346382602072256233604) (lf 51132458688581) (lf 3178861) (lf 6346382602072256233604)) (node (lf 1315075283132653572) (lf 1777879) (lf 8707538819708075819020) (lf 1315075283132653572)) (node (lf 16174686381) (lf 122060556402896) (lf 134152364916786) (lf 16174686381)) (node (lf 8389107741) (lf 68727732084845) (lf 134153572876356) (lf 8389107741)))) (node (node (node (lf 2483134469) (lf 1564849) (lf 3211535) (lf 2483134469)) (node (lf 79724190736521) (lf 14966972619) (lf 6862963500321660567580) (lf 79724190736521)) (node (lf 2751766537) (lf 51133398278219) (lf 134149948997646) (lf 2751766537)) (node (lf 101716973740197) (lf 2056427) (lf 8707664925995200561174) (lf 101716973740197))) (node (node (lf 110510650499205) (lf 1026937276696404100) (lf 3309875) (lf 110510650499205)) (node (lf 118209782210711) (lf 185823237144659) (lf 82472499068936) (lf 118209782210711)) (node (lf 128655344124042) (lf 1126020867820241098) (lf 8707773007988211138574) (lf 128655344124042)) (node (lf 12416639127) (lf 2056435) (lf 7453367401470543560740) (lf 12416639127))) (node (node (lf 1155211) (lf 1486230763086635018) (lf 3162451) (lf 1155211)) (node (lf 1270064576834289674) (lf 134704738771155) (lf 129751499767816) (lf 1270064576834289674)) (node (lf 11879702671) (lf 14967038159) (lf 107763145932836) (lf 11879702671)) (node (lf 16711622837) (lf 136355683942582) (lf 9224281861844227407922) (lf 16711622837))) (node (node (lf 1171471) (lf 59928551661581) (lf 3178869) (lf 1171471)) (node (lf 125905692598437) (lf 1761491) (lf 90169349013516) (lf 125905692598437)) (node (lf 168228903354419) (lf 16242262244) (lf 137452107808836) (lf 168228903354419)) (node (lf 16980091067) (lf 1139548161054703804) (lf 134154512400466) (lf 16980091067)))) (node (node (node (lf 11074084997) (lf 104466222612656) (lf 3244315) (lf 11074084997)) (node (lf 936845489248256140) (lf 7583965201) (lf 8043555122140730982430) (lf 936845489248256140)) (node (lf 11879653513) (lf 8255135827) (lf 8707538820807587446798) (lf 11879653513)) (node (lf 134702322573477) (lf 1639371844329504812) (lf 7748515298953851863062) (lf 134702322573477))) (node (node (lf 756688309946753156) (lf 1753288) (lf 3350935) (lf 756688309946753156)) (node (lf 963870386419859607) (lf 133605092909203) (lf 1114120) (lf 963870386419859607)) (node (lf 15906250925) (lf 14832853205) (lf 9224434964440348983310) (lf 15906250925)) (node (lf 1499315) (lf 16309182643) (lf 9224281854147646013476) (lf 1499315))) (node (node (lf 1663115) (lf 129207314800843) (lf 3293523) (lf 1663115)) (node (lf 14765490333) (lf 990910679573217476) (lf 7453124193896525578252) (lf 14765490333)) (node (lf 12819226767) (lf 14966972575) (lf 1343524) (lf 12819226767)) (node (lf 8254873651) (lf 16712114361) (lf 134152364916786) (lf 8254873651))) (node (node (lf 81605370723245044522893318) (lf 121509793849541) (lf 3424633) (lf 81605370723245044522893318)) (node (lf 125905692565637) (lf 5973401685) (lf 7748515293456293724172) (lf 125905692565637)) (node (lf 102816485367955) (lf 16443547845) (lf 134153975529546) (lf 102816485367955)) (node (lf 12684992669) (lf 3162371) (lf 12684992669) (lf 12684992669))))))
set_option maxRecDepth 524288 in
private def p12413 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x110602f839908820a4234ac35106de0c1c18286308c7f18fc1ab8631060a0dba220c02707061104133869506160d4c19f844e8df30e6414886170def08f4120864386a2190a37ac14506fa0ea21adc35b041d1bbe01181430d561bac37781088de7054c09946f1826a04cc08281090dda07c437846ef83e21bba378c2070ddf059410f46ed8212074c08246eb8286008c35581d302111ba604a8032855f0abc1d646e5803e047437246e7868e0dba372c10503f2041a369c37d0726050410d8135000e04240fe86d28523017c132428d85220dac1464651803e1942371c47b004601d408082ad023a0282370c35d07f91b660ec80b887e31b641f84663865e198a0f9c13703e604ca321c3070c851b7e30f82ba8dbb0e4c1bb414982921b6e0f181348daf043c36b813688ff09fc23f46af80be0e6435786d9821e1b5e09982050dab073436a40ed826e1b5409940b7841602dc1ad80ec8d630e6435846d582d607cc10f43a582b6022a1a6c3a5074e07f41a683f8854b0a940b483ac8da70ea4368c3a505570aac1d646cf86ae0dba366c32f04cd1b2e0cf818483a307441f041db83b60f82364c35b016e082c074469785021a5a363c2fd0481120e02b8133040e04d220dc341068e0b1a0d5c07500e205b4050407f805e105c20d807f090602ca0d4c1ab043206a209fc133021e044c09f81cd043d1b1618a861688cb006c2328228893f0474088449d877a187224ac3b70c39033624a849f019a1272361c02702091b0617c82c88d7f015c03946bd80b604ca35dc31d057110c6218825b80aa096a35cc01b044d1ade16882288d6b017c13346b380a21972358c05f02691abe02f81368d5b0164141826488f3015423c46ab8286008c08246a9803e047402246a5803e1a92353c01b04551a9608e81048d47006c2fe46a186f20dda32bc13901dd111e32b8446856b19e415a414b8726052c02b81328d3f0df41bb469d8526095234dc11d021d1a661c880590512099234bc39104c91a560138234841f083c0754693807a0764063417d82fa0402242c15309091a46121823e86130c24063468f835e0442346c2cb058106ce08d81b302211a2e0fe81a68cfb00bc339465f83f2058c10f42578cfa111421882570526197c1204689861e0312147c347051d1a1e152823c8d0b0914305468388620962340c19f030d19fe18a82b88cfb0894121823f0cbf0ba432f467b856e19e612182e9047d19de150829c8ceb02a40c546738806197421884768ce310d4202466f849608fa329c653045519b6113847788ee095a192c32506560dba335c37f046919a616e8667858a199600482388cc70ef416446618886089a32fc2b708b6115c218844304ae11dc112465d8ca6089a32dc241047e0a4c12185fd04ad1966010824b046d0fa6123823c87cf0fa41ba83e68caf183c15d4655832605da329c4430009194608e81008c9f00ac203464d880e10dc0bb43a187da0e8223ac1a1023611d2208c383082118e615680a08c570464087460b84e218aa242c1af0225120e174847d8526090223cc31d047a08fc14982e904b6187c1b0447784860a4c11e43f387620fcc1f544738c1603ca22fc01701dd11061c182388823009c08443ab8762117a1b0c31d057507b61d5841106c106560f68194887f008431c4429888210a2205c43f081510e621f8438884710fc211446988e611e2210c4730841105623e8414882712142094467890611da1b0c46906c10ffe2338360800b0ffc002440b88160012200c401000918c6013863088f7008c23d464780ae191a30bc05f0c2d192e1a7828a879f01441e74649835e05ea048c05b01210fc602d83f08c8f0e4c0a58134880b1014002460382b6044a251c09500f91226239848888330154190825a8197032c25143cf81c600bc03f80050c0610621e4c3c9079e0dda322c16d013d190e154834106dd18b6158809e816b02d40e7862c8c830dec11c463f860e0d5c227c2a306dd0346002844f01a118f602c82628c5b0c24062446b846608dc1bd828e87e3056c09b409182b6024219ec33d0c5a11ac1f8448d8042092c11a446b891a109e23584268c770ebc1bb46398496011231bc24b008118d602f800c8c67016c0064631870608da317c05d001918b60f780da88eb0e04083446588ca03c2208c41108e9007600e800c8c570054113462980b20032232c42f08931194224445d800a117423984048c4f0d741b7462583f6037a2dfc3530b7e0cfc1a082388b7f0a8c23fc24906dd103e207847e8837121420d44818b860c742df441f88fa107a21dc057001910960ac8136832b036c0ca8425090210ea311c3b706ed188612c861f8862116a30ec39706ed186e1cc83768c3311f420c4617873209a230ac39703d204da243c45b08fa121a23dc057028601ba22fc38106ed10261dd8376878f117c1e3840908f511be241846e883b11cc20e46058c0a096a201c4030009113e301841e880f00142048406882f121420b443188fa113a206c40d0861184e01282830471184622184568bf700142fd80f28c1f11cc22e460d857605ec22f8465086d182e219842b890610aa304c19302f110d623984348c0f0964302c005089e180e23e84028c03006c07745fd8bfa089a229c46508a517fe13882588bfb1134221c483088517ee215848307fd) (ReplayFast.packedGroup 6 0xcb4193827c836b06d42af41fb8df2167c19e41b58566006c1cd8221070a15f405680ab0ebe14541b98371001600bc143818d0df20cf40da8743037e056414b83df03f51ace01786b2874304e41d047658842035a03fc15300fd198622b8479089a090c330467d80a619f21c5c2690716099a383c70704551d7e14c86f88ea71be42cf86ae8cf71184225867a8e0f1c1c15c46f7805e1c7a370c3d7041b0834370468785de08fa310c2ef0ea5165634382990ded0d162ca80a90689159e2b380a90af117fe02a831d0bfd115e02a84568b2b165405385c88a8f1d7c05485468ac309c431045478ebe029c2a341ff880e07fa2adc7570a1d071e3b2837d06f215820cac1c70329152e2bc80a70a9515162a280a70ab51d962ae83810b0d1d8e2bf83790af5188602a831d0c421aee16886ba89e7006c00c84f28ec3006427146e381c6002c20280d1084207740698137062a1b8a2c1c5830702156a3afc54d014a15a23aec35f01d10e2609d83888aaf005c2ab475b84ee013432e467f84d6118433f82668a2f1d5c28b4759809619722b9c57301521592379c09300dd1b8e134859f82a60a4c1e7428786e2002c143805101c60a4c20185fb04d2107c09c8315026a077406b447b803615521a2c0a50b3d0a7e23d81670286002400582ad0dc6127c23e81a683ff064c0ff428780a20dc400585fb0de60f3a0ffc42f086e07fa03ac00900160a1c14f834500e91d5e0058710830306040f087328e6306e4089471186e20fc60ad83f10c050736206843903fd03ce0878113039a048a036c2d101e501ae004800b04ca01b415380a10356086c0354683838a04420ffc00b06e21c42036c009001601cc03881ff00d9185618e805508b9010e39880428187030c01f439f802612ea1c4c39f071203ba222c1bf07ad0c4e3418444836b18540df837306e207a40ac8185026a06d432f406d81be01b4189406b81be01ac189c345053d030e06180c50626010a0a3c37306e2051c392434f80de01cc1a780de88ef112422984770d7119ee33d822882ff002c0bf475585f208fa13ec05904fa0dbc14a82648e6f09c4339463986e60dc40f2818b041204da1eac1e103f204d21c5c29704f90ab6037863900e907ee1fe83d483af075c1f041ad83f607e4156821b03f607e4050806e8353006c1c5417f83520dc40bf81d3026a07e40d6447d83f207c4358425b88fa096a156c075055a01ba13ec27d0e6d1d36102874c8e9f0dcc3a74753849a08fa3a8c36b029e0a923a7c2eb06160b1236cc1b70db204423a6c20702251d2e3a5821e86c70d8c1b282e68e9706e409081108e93073c062473980ae1ce23a3c21107f91d0605487408e8b103421c82b68e870dcc0df81850d4f044c088820702ca1cea233c193056d0e2e215844308ce03c4114838b0789115e18e8258878f10bc1cec437056f1d0c07840f38326006c15b83c708ae10ac22180f3073a1a9a3a1c1150d1e05da3a0c1bf030d0d1e19f834704cd1cfe39e846106c11cf602a840a8de704e43794691867e0dba172c44b05c9181e18e80550c0d0b96348822885c70b941b482e28e77078410f43fb83ba054c09b43e582f60f940d783fb07b51b1614986c48e73051c36d4737850e0dba383c3150e0d1cd613286f78dee09a2383c26b04cd117622e82b8827f0e4c09f46a9823a1aa2371c1430dc516fe02c85be8daf0474383447f848e11fa19ec6d7022507be0f7833c86730a8419c469785021a5a395c159021d1abe35781128c570554315466986fe19a238ec3930e551c561c8871c8e270e0438a408d80ba0232360c0a70d8106d61da81b48d9701643894149872e05221d2c05b07491ad61da86ca8d270e6435a41db8622076a33ac3130d250efe1df86748e670444089811b02321bba398c1d901891b6e1cb86da86730dac1b682a3046a08cc1bf82e0866f0ce41b183368e5f0714089472d85fa08fa395c14502610f1e0c983c7056d0a7e02c826683db0ee417b82c882c3058414f81ec8dbf0e4402c828904cd1b3636f82588d5b04e409a43eb872e0faa2dfc283004a1ab413385bf04690cbe0058395065e1b3416083470e530c2c1b74611847a090412182e90c211c9e3938560886310c422d472785a2155a392c1e10312002c09a46ff8e361bfa391c30f018d1c860ad810e85230e64148416d82da028a38fc05108151c7614082668e3708fc15182408e3307e40d246a1875e1a8238bc02104651c560cf83b507a11c4e14182628e2303cc0bc813903ba04d2387c2f70481121e15c848707c51a5e34b835304cd0ec61d883790c3906d60da81990309117e09d845e811b0a64046404782421c140234085854e02120e9c1d303960442286c31f05750ffe01f804505621912137c0e30a1909b6136826f07fd0c2e1858305047d1c3619b833506a60bcc120470b87b60f5417783e0829f0d8c1b5829c829b053c0a6821e8c230adc30882288d0f017414c8264860f0abc34383ac854b08f41208307049d05a60b482a5055e08f20e0c1c102251c261c181068e0f007c3548705839e0442381c0570e03050c09a46a9807e18b435446ff849e08fa24fc6510396127a37ec135026e050409e86ef82b2087a241c143090518c60a2837d074d120e099813509061bba042c167010a027a186c311061a18c237dc1f70269)) (q (ReplayFast.packedGroup 6 0xddc035801b0012002c2878051005e038c2018401000a01fc30c842b022a180409c813b026604d40a981dd030601e4068839b09f106ae03681aa817f0aec2c0406d800602fc1bb83b9017e08ac036806b003602c415c85f30ea614ea15cc53b04cf09c4035801b0cf902fe1cc857d017e01ac00d82f7036902fe1cc806d0be608ac036806b0036000c02a82b904ce00bc21b8375017e14ec0ef86490c050cbe14c8240845701b4001822b06ee0ee42c0422b80da01ac1cc83970a9609c402a8267086e122c02a83750036000c2c5832103be08ac0bc83e30c120b2c0c683ed07a21622059c051005e038c059840480db0aec03642e5879e1b1406b406d85ca0b4403643138dee112a172c22700060ddc1d782b3011215fa15dc227057501b6035801b032601b43a282e905c90aee1cc857c84ab014401780e30eca1012113c31d04e201ac00d83130526095422684510886183c113867905750c4e11e824104860ba422386b8844b1b841e941ab8aa202942b6408987760222059c41d016501ae035855e832b0d2c0d5406b80d60652044c089015501ae001800906261d7c25f80150a2a01441cc802b048a1d6c32e826b00d613a20ffc36b06ce0aa41998262832b0024001855f062607fc2be832f03fe157c2be831d0bfe1134221827108a2183c11282cf086a10842b0800900060c4c23c82430c16089c260801905f6130c25c81df03290cbe138800300120c742b085ff089a1144221846f0c1e0894165835f0d0a13020e6c1af0399065602a831d032a0cba1afc19f0e260e84084433b82860422197c17b0c1a10dc17484530d3a090203ec61900f90c4e372869b023a1a94088810702c60824181c1d3043d0afe15f837685ff09c402a866c85fb0aa415240af81ae02bc0bd42fb872e0eaa106c3d707a6083412041ff8b0207fc2af80a7000615442be827100aa060425f82d38dca01c434d429f83460422058c00b07e1022604480b084fb0e5413e40b181621b1a03ac0750e5e0224363835f041d096e1a382c083ff000c0e3c3b90c3506d613880550cb502fe30e85f8800702fc00180a50aa102fe05f856c81131b1c03a80890e5d02fe0e380bf036a07fa05fc0bf038e07fc2b0837306e2161434f855e838f02fc0e3801b03fe0e2c12d41c7817e000c0e3827105a6198400a801902ea0dc4005855f07020a7a0cac0d5032a05e2169c2d30a8907fe00181fe85a70e042a980a70b0502c6058872e817f15f416980bf00e90b4e001855083ff1604053855080eb071417e80750e5907360ee817a836b006c0e640bf836a0dc400586f9067a0a5c10740b1838a0bf43968297041e01d60888675017d000e058837d0b0a01d400180a900aa07fc1c0837100160b4c00c829e85a701d4138800305ee196a14fc4bf09d2050c3808651093e07c40d34289803213d20c0c01503010a1e11f81db07ad0606122802d0cb901d600180b1030201dc1c08371050e006400a857d0152002c27484bf067a050c03a86510c4a0a7a143c0e300a200bc1b8800b080201fc07b813302a60f3c129c2930e1d02c6058855e83ff005401687368007000c2c040b1800602c40548580816302c42b641fb881a10e423340b18162006c0c0802f00a207fa058c0b103f61d5c29641fb8162006c017805101c6101c200842f03f60a1c12984de850f07ec05882890ba507ee00d81fa84b7096c2c240b181620602133c27108ed02c61338051003600bc002842b0802038c058876304a7094c09c82d284a7014400d802f080a10840718371001604d409981dd02a6035c1e782530cf902c600d8051005e100c30c800508561004071837100161b8c058828705a703bc08a807e850f04e4031813302a601e203fc111021e06bc03f42678512014400d802f000a10ac38f847105f615f4058c051003600bc202841d01c6000c1b8828704ce1b8c0c880b106760b4c06d842908c50bee00d827707121d6a058c2ff060602c215cc0550e6d0a6e17d829b04810ad6120871b06e60a5c1974289803609c433e426f848611e2001c003078a0df42af41818eae1452001c26f0a2e006c001861105260602137c3c504b70de42c4422b862608aa0c0c31d08621aea03dc31d00f5034e18e80550127102c03dc46108aa0d84174825a8007000c1be83c480070ad400d80030b7901c60aa83fa800706d428a81b50032006c0c082210aba138c13783790e4e000c000800900161b7c34c8289062a0a4c15c845908b6105c20f807b01a6024c06c8070856b0ad42ad857c839b0b4433d81930399156e0da851487e7078c1f94517830219fc1bc8584856b0ad40fd818105a21d8a26fc5d506f217420fdc371001607ea1e2c1810b090e1e1c383c4809b013426f43fb82b21d2a133c371001600bc02880e3080a194c210826b04ce099418a829301ae0fec1e742b58dee19ea112c2b5044906d61b8800b0b2906060c0859f036a15842ad41b58b3e06d41c085168b3f0604028859f0afa1bce13882568b3f06040da80e300a200bc168838106e2002c2bf8271063a115c33984510032108427580d703ba1c020c0c75f0a2a02b40da82b3070202ac0c0802f0cfe167c00c84e883030dc400581810e0119fe16885888b3f01441b8800b0dee19fc32941b5836a157a1cdc0d90de506d600d81b5071709c4330427d8716) (q (ReplayFast.packedGroup 6 0x240058233047a08fc18582bd05be0d1c0a7422f85e2000c117823d047e0a841ab82eb083d0bc60ba80ab000608bc004823d047e0ce41ab82f1083f0dbc13f83a10ced0f8e11e835706720a72186c02b0619096e12d870e873b0014203842b07390c8e2f783790bd9000e0018574861b004c0c9837100160f8c1864269833a1cca132c23d06e2002c12082690c860992163c2c702690c0e191836e84ef09dc3ac418b8606062a1a8c3510181058e0b18167069d0fc6010866f04960ce41f8823c86730ce41f443f787b20f6a0c0c04f04e606020b7c39102dd0fb61bd841e877f0e4c3184377803608a21a5c02507d9023e0f0808e867f0ee419f434186820fda158c2b100760d2a0b4c169021d060e0c1800c86a716bc2f780370bed0c9e1a98327052a0dba197c1930276182400b847284f3110413c827f0d2a18fc30b41c3865e06fc1df419d838606e410f41998332067410f42b580120fc411f425b80be0e641dc82f706ee0ad411284810646096a240c2f7052e076c11f447782720032238c0130c9d11be2a9854d05a21522233c5690ade0b442b2446384f20dba1dfc303077d116e14a83e8860707c43a6820b0605111617982d906dd096613886a304b1105e20581aa876b12d425780370961084600a84be81bf02841b580de833f067c00c8015094d067e25d801109c905f622d8211077606cc0be83fd01120d940df844507c20e040cf8417076905f60f4821103660eec22d817d033618ac10f417d830a0624085817c88b708440d981250cbe0eec22cc1bf030905f6004817c860b09041f48304889f038417480c0867f0024164c2f7059209f616282410e360d4c19f872880b3016413e43f786a60a841b743f186ae0fc21eec20502121b5408340bf84e202fa157c373055e0b221ecc2410e36189a1e1c24b04790d561a9829c858f07ac103813284030fdc10086fa84c70b64161823b04c50b0e119823100120dcc163426385820b0c1b98664847309841318371000e08e20fbc1f7043d079e0f3821e86030d5407541c9860207221d4c1f1040e087a182c613060a1b2a187c2a70145076e188844e83930f0c0e483dc81cf039c07540c78176030418780c6824308fc0898111001a00e437f83650622076c3a383d8823f047c090821e87470d5c11a82a107e10bfe0c581870e9a07c410f42af84820d4c38d82c50e9e1a420b7c28106f6190411880070492091c17f871506de0d0c1d183a902de0aba0e7c31b0d99031e0e780c688af092c3aa445586fe18ea229c3830d85111e1de82c0883f0a041c883a287f30f3c24280b287af0c8412a43af875e100a0edc3b707ad00ce0ed8032861b1824009867083b7104c20041d7861a076c0eb841e876b0ed434042e1837e082e08881650225028e0b880a281cf082c05e80e683fb07f41fc42df85be19ac17043d580ae050c097414786e2015c1ea8146886306f4088422b80a208aa214c429063a0c7c2f344298bd60c842f0442789020c8418f85ba884b0e6402f81e50849107e0138708883b017c1cc86fc882f002408443a787261bd20a8c05f073204ca047c141033604d41b88375021200240c4408b81161d74047413782a20e4c09b40e5814a03921a8c2f1018e02e21a4c3a7074608041a483f8860b0cfc182835106dd1036027827304b10fee1b0861f08ad0fc611b8235060a1b9a1f6c28304690ebe30c84a287370b441cd43958a7a012c28442b5856a198a1c5c21d0dad060e1be8182866700642ab432f87721d0217fc3910d2d07fe0108636815b0ecc3344037806e005400c800f015a0344006805703fe12ac02b805b0d36055436b86a90c4203120ffc037001e0344006805700bb006c3b04037806e15f417f838b0b0a0e5c1db80d1015a01740ee81ff04ce191c34f8333005e185439f82d105d20cbc28543338a8207ec29342ff81a202b42be805d03ba07fc1d7833305fe0e2c29f433381a202b402e81dd03fe0ebc1338543005e1854168858c865f08fc139833283ff0a6c02d815b0e42057c006812f01d205ac07a83a5015f00d4079408d80b60fc202ec31d00aa02ba01bc75301a2088415980ad0a2a18bc1c4805d05320cbc14d815f072a08f417780e903fe093c01b808c81b7109c06d43e383ba1ab42fd43c580ae120a1d7c31d00aa077c057c07b084610e4057873c8757007c08343a180b61c421cdc46108961c1a1c4c05d0b290d7e372811d0d4a04f41af415f8386057c089435f8e56087a199c2430d65034615980d085ff1bdc03d40d180d6000c06883bb06ee0e4c2c240d181a2006c09c83330aaa000c0c140d185fe0e4c00183770776034217fc13906b2000c1dd861b00d60bfc2bd807b037e180c37b851286b304e4199434b82e20282199c06b0bb90bfe2b580a50a9d0b9601782bb80a6101a0fdc01b05a207ec33d42b9852e0902133c3930d4108ae07180d683070e4c0c14227887201ea0d6c1ad034d06ae168867a8307002400581450de104e60ba80d180ea02aa05fc27309dd02c61a6810881130d641fe407f838a06fc055406d8896115417f406b80da01ac054856c80d701b403580bf016202242a3851104ce159c00d800b00a200bc07184030802001403f841f085604543008139026604d40a981dd05c902260d5800300da02fc11380d101120dda068c0b10006) (ReplayFast.packedGroup 6 0x5c2db40538a5e01ac29b40418b3a01ac2d1401d8386014c052801d008207b40cf4041803a0bdc05283bd00a6003c1288621040e010411f871b04820c94144814f046a01740b282e707ee0f341e583dd07cd0076052801d03da094417b870f03af1c6c15740bb8972004c2aa409f89d2004425f40418176014c0078251049608cc16a804104ee02ec04f821d02e21a2421f401d877a015c00e861c814b0bdc12881d70482081c029817f00860a4c16983b9056608842b980a50aed088600d847b014a158a0ebc25102fe0ee417b80530442075c12980a4844308442bb417f877205fa02ec33300ba139200ac2210036005426542218b62004c267420d84aa137400884b283af08442b24053838608bc02940e784821c6c14e835506c6111a029c25105ee0ee4387823f0e360a4c12180e707b60f4c0dc831107c202b402981d708320294226852908860984114820d0a55075e17b823f07720944387871b01ce0f4c18883db03720f84056853504c2099c29f405385ee0ee4128870f0e36039c1e9823f06220f6c0dc83e1015a00ec12182930492014c0eb82470b9a166c2da802f0441091e029825100860ee417b823f04861c3c149824905660c8420c8605089a00bc22183450b1e09841bb8597041b0b2c0a7824683af0bdc1dc82510e1e0a4c05282f707721c3c38d80e707a608fc18883db03720f84056826706aa0b04165857705ee08fc12183b90492098411483130b590296190841903be114421a848907c900ee17b871b047e081c169803b015a0294127403b85ee1c6c11f870f07720bdc106829d06aa075c01d42af8dfe0d9414e422f840e125205dc0a708ae02ea110c40b0c0a112c18a868d06ed05f60df817c82cf006411740d98442119a01dc3b90075032e06c80ca82cb0bdc0b340e582ca03920b1c21b02c50a8e040835e8543000c31c4299805e166210bc217096200bc2624217805600b428c4119842e09f408c428f803615c213ac5dd0762177a132c053009613f2063c003092902ee1de86c105f20cac16280bb018e1c8c10a8300846f140413e84d2846309d430341f3806e16aa026c05500a20132082c09704ca097a04cc01b073d025e14b832d0c2d00ee17a8363058100d60af8721020a180c0ad805b038a039404580f3006a00ec04b80990c6608c4147823682ff02b40bf82f70e1e1c6c0e8814f0c4d048e19c812283d707ac097411f82b2047a00ec003003904fe0168092820b0e4c0ad805b0c06052c0f98105027d0a46015805301250a160c9801305bd02be1d2815b00b61c840b880af001909f602b801c84c7064c17283c6814b0ee41b48365066a02920f6c0ad05ee0ee40bf823f0e3609040e8832503da098c11a426180d6010a12ec0210cde092c1d1823c815b0bdc056424985f21b04053827c817b02e41ad80bc82fb044c1dd817d0e1507a60f4840883170eec0df818a815b0a14056817f06820902123c3b307621c34160404387720b22020c0430081039e1ae829c8177039c05d41d187a607441ed417983be05e211ac2a30c4d08b61c88348842708b410942318012000c11a41678772059a116c2d5049208dc3a78230842708b422d826104260a5c12e422d84720dc41ba866705aa0b6411f824705720dba0f6c3b9054207b41608003045a0ad2144c325088d06560ca8504850b0b741d982c084770084006423984720bcc1758265052a08ec2228213058508e61f482f305d6099422282130471098622d821304c1065629d809509a900960ca80250c510a0e011862884ff000c15f427b884a087a13bc2a7078508ce010824b04ee196411b823308d60dcc20d4277848e1c5c15083e8846f0024001823684cb09fc231425f85220c9c349425d84c60dba12ac019002a129210bc01b0511084e194830284130a1413d836e8197033406480ca826f006401582768233006c00a84cc820b08241028217042604dc09740678232046c10f4065803e0412031c063091e019424d406380c6019c24941a986a6177a078c0f103d213ea078c0f1035214241b983710d3e006c27b40f181e206a6284837b0a0103c6078850906f2142a0b3c3d907a503c60b3819301e2195421981a905a2081c28240f181e2045434740f184aa0b2c078425584aa097c078c16704ba064c078842d08d20e1a12fc2d109cd09760c980f1085e112435b84650a0a0b2c12ac00306e60bdc162416786e60dc4284869f09ed02060018045803e003201fc007008a00fc04081670c59081e00182f7055d062e0c5818683ef081c0fb40e5842e0392117c2450dd108062c882550a4907a60df820b00060dcc17f81d3030d0656001800900160a0c309834b03d218f4246830b048e0a6414b819506dd07a600185bf04be0c12052c2d705da0b02001c003070602942af417f84920bac11f40e582e2022a071c2490d0d0296178858100060dec005837f06e20dcc1c1817f067a056411781e904020bc41d080e5014a054c1a382650526156c2a885850b1616241e780e307de0c7c00984a1097e097412582bc868f0cdc001837f06f615f42a885850b1614542c4831d07de038c250433983b21c12186c30d0bb60c842e7430d863a0c7c2eb42f1815208be117856c83d307a422c42df80560e72117c003045e0dfc2c483a10a2a014415e824b061a12fa15ec00306e2)))) (q (q (ReplayFast.packedGroup 6 0x142c0857500ea00dc2a840018002002c014802100da00c40128043002e004c254404380da00c40128043005614241ca86af0df202542018153052601f2021c06d09ae00c61c8837b050205bc1f683c9045900a600580290043008412e80030c6900a60148017002600c2014c02900620e640288025050a11542854031804a12aa014c04b027600a4015809508e2100c2178437082a18640778069022a044408781af02a605ec0648078805300a41cc84548053136c26c81df065d00560fa82ac8017031c00580430a5a00c4014801b002a014400d805305d2011c01584d0808f102c23083610ba500a6296804700521be414a86af012e0e5c0304029812e1abc107863500aa1abc0aa81590c6a1b6410f87390051015600e8598808f1abc0aa809700be12541c2814900e601ba021c00b0a5a010c02c801b0176015410b8051081601ec2e9400b808e002c002800908ed011e2af8001008e01660718104808f000431a86f90d5e0164023802880b31abc0aa805f0e7201cc02c4047810a011c038407f803a1532038c3b70c4212540388327070a078c1fa83ea808f1abc0aa815900be025c0a4821f008e0934037c20904bd01863108071064e0fcc1b740398c0601fc01c405b80b6056c045830f0146020c048403980c200e40ad86af0036016c03780f2813303a4048403980c2056c357801b00710186030805b02b6180c390873103760394076821f06ea07840c481f9025d0006000857c810f0e5c0f4408386ce03a2039c2ef018e0674090406d82d205cc183401180560042030c1bd0c0501560e2872f0d06082c09180bc8023012c008403587221a82019c1af089d004600883ae800301540008251006a00cc009807500620c741488093005a1482019c25102ea006c25f400180aa01d4000803100c200cc01685508067004c203840b012619cc217843708da19ec18b831904e2088c15b82cd022e00cc0b0838d0392103c136406180ea0004030802d0b41000602a8000805f12b401784b680030184000803108f201ec121803104a20c740ba801b0e8a01d40c9806d006e09642638267099101b612881750036134a030c03100c209440ba801b01310186205807a80bb00ac15d4039811a1c840ad805b072e0704079821b02d607aa018c0050b010066027831b04e6006433c81ce8037006c01080310c66000c12e40318062006e01c801b0ba500e600d80390bca00dc03a85a48073006c00285f28037006c01c824b000a0fc411f823d000608ec0438083022602d40ff40318042092c00280308073001400d8021049600c61f1823e803700c402e801b00da0b4c1c0837d00c1006e02e801b00da034431987210c0602bc01c86c9047d01b6018804280bb172c018c01b006200ee1d082d28063006c002829b02be01d40748139015d006e00d803f006200ec00d805d05a60e04030c5dd0ac2177a02ec03b0b9500fe1be82d2807b0df40a281088077006c018869b023a04440d782d30102089c0bb818d024e1942018c01b05a61a6c08e81110102188403a803100c21d2401f40318006001413e8504803700c4002803d061a00ec02a804300ea006c291858f005e11ec049401b80ea015400d8093053214b2021c0050bb100f6018803b0086017418e8005027201542e281df08f201ec211843901ae05ec07081af022200f405c806c80bb00dc18e80050272015400d81fb00ea01cc0ef847900f6090c211843904b2017406a80d702f205ec0c8818f040607bc0d88487087a0b3c06d4073863a09f4278826f00b9010e002853b000a04e402184270b86077c03a81190401010e03a801b000a010c0ef83d70a99010e002813900aa16a4017867304e609f4283403b800a00c421480430b9601d403d84230a6617c40ef822b0b4100c6018807300ea00ec036c5b3006e164a01dc5b9006301cc018801b00ea00ec2968599005e1bdc30a806d05a209d201dc01b00ea07ec01b80d1000a06a41cb827d0d4202fc01d81b505d20fea018c0730a66172c052807500aa00c424a85a1005e0e7411881930645029600b80318062031c11b4073800a170400285d900ea0014021801b00e601b429d86f70b4d01ce002801b00ea00ec1d8853b0b4e098c2fb4043800a17a201dc1f30be9001600282f7047e081c387829b0772127411283110076010c17b823f0e1e0ee4103849d044a0c4405682d30dfd010e00282f7047e0a6c38783b9040e127411281db0622010c054800b00760ee41ef82db05820d0c1e881a50e3207c40ad812e8077074401d83e080df055c072810e8033006402e406b80460cea02ec2730bfa1032002c25b000900ee10a83fc800b05fc02e803b0009017602e82f701cd017617d800480a7075c1204005800a014c0bf800480a708e41098041847e090414b847e800b0cfc002401d801e1d4a002c0050c6a000c0e34005803a156400e806b00ba010c02680a70006007417b83b90e1e08fc38d86dd0526090c1aa804100a60f3c160802f0dee054c16580050896043c2158377022a13f422f85e280d7007421d80a70b4a10ec00e8559003a0a3c035823f04821c6c149814f0a72014401783cf080e054c217814b021e0a2c08a82b10cae1afa035c00b003a0ba413f839300a602cc1fc81af05260444089823d056204a4039806f0552192a02ec4f309fa) (ReplayFast.packedGroup 6 0x400e8043009e00ec04b86e501350026018806080030e8400e801b001a03ec08883830016000c00b871b016e0ba4000872b006e06bc1b880ff026a0774011800f0702005400981b900ea1b6c00480b30b490026004802909a5006e00e8007005a049c01c8159006e04ac02b83a1070618ac00a8003003600cc037801700020d9c01780eb001100e608d81d3020100be269802b000a034c2f44009808e19cc015802f038a012a000c0050742007400080f90d06002201bc37306e2007431581b300d2087a019c383000a006c04e8751002e03741b380eb066200fc25e83830ae20e0c00d875101ba0e04002806f05c60df414680330072040408d810b0096169401b85788073063407c8111035e19340158538806713e406c8062805b015c00e83a107060dcc1b8862b002a000c398869b021e044c0cf811501ee03e40d7813103ba081410f8069000a000401684bd005610142008435082605ec27c80390b8d00b61b98371003a18ac3988113021e03dc0988205043e01a4002838100f60e8407c800103ba06bc02b83830d36067c00a8003005212ec02386730e5e019a014c0050056017421b817b005210a404985c88053011c02c4015802a00760028028802b0124001862b003a01441b883a101020114019804d0286008c0168015058d0146024805100460032028c04900a20a8c001804d02b6010439080f5025e180c10281c500b50146001811b0dd61c84026401d8092000c1cb801d042a046c02286ab01120134047815b021a06dc045816d06ce0a9c04c4045843218ac024800307420204026814300460ab406f834e8017002c022404f801609f2025c00b06a101060058632801b002c006400380820e6404280050712000c29d4041856600a41cc83890006145201ac393010d004609e801080671bf4042401d8c560e5c03e400b80ea002a009c62b04d1002e002800a80230504134400b815602a401a802880070104002805f0732002c08d86fd0096000c1e28089002600441088077011a1cd4357829700661d34092810b01d60034038863b00ce0074027826b0d260c5403f805108b9019e03b802b005d013e108804f003b0074237405981b2013e028865280170234315804f0282002a027c00300be0e64163847d020501061cc80030c45004e2208279008100461cc8003078a017c04487350d5e0a4c0a984bb00221392001c62b0006020c08d82190017067408840038742013c00180050001000e009805f01020e0c2698005011a004c1c185cb00be02041c1800300a200ac02f83990e6a1abc141800d0526054c0cf801d0022101427f84ed0016140a027c08d00be0e6423e804e802700141be83810026161c1c083a10a82017c040805909b2091409b40598702000c141850a8027016402f80810742000c1cc87350d5e0a0c26a8505002614ea02cc05f0102084404680030732003407f80fb07361ac4088843903ba06bc0bd856c80a7130427581810aa500fe06580cd092e033c24c402d80a60f12010c05900d50006000807500420026033853b042200fc00083810a82002416881ab087201b4024805f082e01e401683b480f3147c379851c80db00040018371001a03ec07f852d0222073409a406780020e0c29940218c5600840a0865080870474218403f800200d60d980790085002601f80a30a8200141d8800900da000423a80670e9a024200bc751054a0a741b286cf0dfd002629d80a50a86000401184e1001214b401f8001004e02940518541004601d401a8017003200dc28e406d80da00041c9804b01420efa052c0a307621502004c009031500fe01f8000814700041be80a3000e18ac04ac145072604d40998087012a07da051c0a300020f0403680a48143028433b835706ca1bfa052c37d028a0e4c05840a3871e00041be8622802f001400b853081430bf411e4017841a14d4259852f0a360c6c00b813e808b0114000409b8062069a04bc11d0755025608d81d3020501560d980910c560152048c62b0e3a1b4c377408f82b61af2038c0b901820c240ea8070811b18ac02f808f036609ea044c11d01020a8c00f81070062072c0ad810c809718ac0a2837d02a21ac404381f70236040c0d0804a810f0df40a286d1074d02160468000810718ac03d841c80fb1bf403dc1e303cd018606183ff00c2191203cc1bf0d4e1ad2033c02708ea053422984110346019a035c057004601aa039c6ed0d1501c60ec810280d701ac37581ac80df006c0cf406983360504392405380b2000c1b8801f0286015c0a3870300a60d3c099819701360ea2030c36d01890166011814300ae023c030837100060a84099805302c60162030c057011e050c011806b0dd61aac1a78171043e07941ea815d055a02841b5862480b3065c10f405583ca1cea029c06b0286015c1b88373020204cc0858186809f03f4163404b869a0eb4155836b03fa0e9a023c27104e603c200bc25104ca005a01ec0070079010e0d9817c807300ac0b34033800a0d62018c38b000100a601c8000804b021c0144001804a0004014c1bf0222044c17081e907760564096818503a606643858089050d0096043800080430674088811f0225005e02784dc800300042af400b884210d4005401382a60a4c00840018ada000428a400b8c1e077c18f850d02f600cc06b40018002)) (q (ReplayFast.packedGroup 2 0x1c006800900ae027c25f84e9005608c42c24015800615f2005c00109290026003800d00ae0104000801d023a01940058008801f001c000801d0c56051401a80730079001e0028007003a00043158095000615f400e80270aea16042c2801d003e008c00a827104ae0b4403a805305f613a400c858a8017) (q (ReplayFast.packedGroup 1 0x16003804080070014001800b066e00342fc85f3000200740048021000a18ac04e8007064200940098011021207c42ec819503be1242006c515002a) (ReplayFast.packedGroup 0 0x18007000200740098011053d000e003801d000a000c02a800f0305)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12413 : (runProg 5 (evenMask 217) (s12413,get4 s12413 0) p12413).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z6217 := (m.poolC false [9, 54] [15] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 54] [63] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  intro h9 h10 h50 h51 h55 h57 h67 h74 h77 h85 h116 h119
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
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
  have u16 := (R (R (R (R Z6217 u10 10) u55 55) u74 74) u119 119)
  have u80 := (R (R (R (R Z6218 u10 10) u55 55) u74 74) u119 119)
  have u64 := (R (R (R (R Z6219 u10 10) u55 55) u74 74) u119 119)
  have u128 := (R (R (R (R Z6220 u10 10) u55 55) u74 74) u119 119)
  have u13 := (R (R (R (R (R Z7198 u10 10) u55 55) u74 74) u77 77) u119 119)
  have u52 := (R (R (R (R (R Z7279 u10 10) u55 55) u74 74) u116 116) u119 119)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u59 := (R u52 (R u51 (R u49 Z2577 49) 51) 52)
  have u35 := (R u52 (R u51 (R u49 Z2578 49) 51) 52)
  have u19 := (R u52 (R u51 (R u49 Z2579 49) 51) 52)
  have u83 := (R (R (R (R (R Z7223 u10 10) u19 19) u55 55) u74 74) u119 119)
  have u99 := (R (R (R (R (R Z7261 u10 10) u35 35) u55 55) u74 74) u119 119)
  have u123 := (R (R (R (R (R Z7288 u10 10) u55 55) u59 59) u74 74) u119 119)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s12413 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u96 Z1560 96),Z3319,(R u1 Z3 1)⟩,⟨Z329,Z1956,Z3861,Z329⟩,⟨(R Z930 u81 81),(R u48 Z2254 48),(R (R Z6997 u55 55) u119 119),(R Z930 u81 81)⟩,⟨Z1292,(R u113 Z2557 113),(R (R (R (R Z7274 u10 10) u55 55) u74 74) u119 119),Z1292⟩⟩,⟨⟨(R u65 Z65 65),Z1712,Z3446,(R u65 Z65 65)⟩,⟨(R Z404 u80 80),(R u112 Z2058 112),Z5305,(R Z404 u80 80)⟩,⟨(R u83 Z1023 83),(R u13 Z2315 13),(R (R Z7064 u55 55) u119 119),(R u83 Z1023 83)⟩,⟨Z1348,(R (R Z2759 u50 50) u53 53),(R (R Z7358 u55 55) u119 119),Z1348⟩⟩,⟨⟨(R Z189 u67 67),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),Z3620,(R Z189 u67 67)⟩,⟨(R Z564 u67 67),(R Z2130 u97 97),(R (R Z6761 u10 10) u74 74),(R Z564 u67 67)⟩,⟨(R u85 Z1126 85),(R u112 Z2376 112),(R (R Z7167 u55 55) u119 119),(R u85 Z1126 85)⟩,⟨(R u83 Z1403 83),Z2946,(R (R Z7548 u55 55) u119 119),(R u83 Z1403 83)⟩⟩,⟨⟨Z247,(R Z1918 u97 97),Z3706,Z247⟩,⟨Z724,(R Z2185 u74 74),(R (R Z6897 u55 55) u119 119),Z724⟩,⟨(R u32 Z1221 32),(R (R u48 (R Z2471 u16 16) 48) u64 64),(R (R Z7212 u10 10) u74 74),(R u32 Z1221 32)⟩,⟨(R u85 Z1497 85),(R (R Z3104 u116 116) u128 128),Z7741,(R u85 Z1497 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u96 Z1603 96),Z3326,(R u65 Z21 65)⟩,⟨Z346,Z1960,Z3870,Z346⟩,⟨(R Z934 u81 81),(R u112 Z2275 112),(R (R Z7027 u55 55) u119 119),(R Z934 u81 81)⟩,⟨(R Z1305 u81 81),(R u52 Z2647 52),(R (R (R (R Z7287 u10 10) u55 55) u74 74) u119 119),(R Z1305 u81 81)⟩⟩,⟨⟨(R Z87 u74 74),(R (R Z1736 u33 33) u50 50),Z3458,(R Z87 u74 74)⟩,⟨(R u65 Z452 65),(R u112 Z2067 112),Z6726,(R u65 Z452 65)⟩,⟨(R u85 Z1072 85),Z2332,Z7118,(R u85 Z1072 85)⟩,⟨(R Z1357 u74 74),Z2785,Z7382,(R Z1357 u74 74)⟩⟩,⟨⟨Z194,(R u99 Z1846 99),Z3639,Z194⟩,⟨(R u13 Z621 13),(R Z2135 u97 97),Z6776,(R u13 Z621 13)⟩,⟨(R u85 Z1130 85),(R u112 Z2386 112),(R (R Z7178 u10 10) u74 74),(R u85 Z1130 85)⟩,⟨(R u32 Z1426 32),Z2978,Z7690,(R u32 Z1426 32)⟩⟩,⟨⟨Z268,(R Z1923 u97 97),Z3761,Z268⟩,⟨(R (R Z773 u77 77) u80 80),Z2189,(R (R (R (R Z6913 u10 10) u55 55) u74 74) u119 119),(R (R Z773 u77 77) u80 80)⟩,⟨(R u96 Z1236 96),(R u112 Z2477 112),(R (R Z7241 u10 10) u74 74),(R u96 Z1236 96)⟩,⟨(R u85 Z1510 85),Z3155,(R (R Z7750 u55 55) u119 119),(R u85 Z1510 85)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u96 Z1607 96),Z3335,(R u1 Z36 1)⟩,⟨(R Z352 u67 67),Z1975,Z4854,(R Z352 u67 67)⟩,⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R u112 Z2285 112),(R (R Z7046 u10 10) u74 74),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,⟨Z1312,(R u113 Z2713 113),Z7313,Z1312⟩⟩,⟨⟨Z141,(R Z1759 u97 97),Z3496,Z141⟩,⟨(R Z534 u9 9),(R u112 Z2074 112),Z6737,(R Z534 u9 9)⟩,⟨(R u85 (R Z1090 u81 81) 85),(R Z2343 u77 77),Z7130,(R u85 (R Z1090 u81 81) 85)⟩,⟨(R (R Z1385 u19 19) u59 59),(R u113 Z2924 113),Z7512,(R (R Z1385 u19 19) u59 59)⟩⟩,⟨⟨(R u13 (R u1 Z205 1) 13),Z1871,Z3666,(R u13 (R u1 Z205 1) 13)⟩,⟨(R u13 (R Z639 u9 9) 13),Z2144,(R (R Z6835 u55 55) u119 119),(R u13 (R Z639 u9 9) 13)⟩,⟨Z1147,(R u112 Z2428 112),(R (R (R (R Z7184 u10 10) u55 55) u74 74) u119 119),Z1147⟩,⟨(R u96 Z1446 96),Z2997,Z7707,(R u96 Z1446 96)⟩⟩,⟨⟨Z295,Z1930,Z3817,Z295⟩,⟨(R (R Z907 u17 17) u50 50),(R u99 Z2224 99),Z6931,(R (R Z907 u17 17) u50 50)⟩,⟨(R u96 Z1244 96),(R u113 Z2507 113),(R (R Z7249 u10 10) u74 74),(R u96 Z1244 96)⟩,⟨(R u96 Z1546 96),(R Z3184 u64 64),(R (R Z7765 u55 55) u119 119),(R u96 Z1546 96)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u96 Z1648 96),Z3385,(R u1 Z42 1)⟩,⟨Z386,(R u99 Z2016 99),Z5097,Z386⟩,⟨(R u83 Z1016 83),Z2306,Z7057,(R u83 Z1016 83)⟩,⟨Z1337,(R u113 (R u85 Z2726 85) 113),(R (R Z7349 u55 55) u119 119),Z1337⟩⟩,⟨⟨Z183,(R Z1763 u97 97),Z3561,Z183⟩,⟨(R Z559 u67 67),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z6753 u10 10) u74 74),(R Z559 u67 67)⟩,⟨Z1095,(R Z2347 u77 77),(R (R Z7148 u55 55) u119 119),Z1095⟩,⟨(R u123 (R u83 Z1395 83) 123),(R u123 (R u113 Z2933 113) 123),(R (R Z7527 u55 55) u119 119),(R u123 (R u83 Z1395 83) 123)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1896 u33 33) u53 53),Z3699,(R u65 Z227 65)⟩,⟨Z671,Z2167,(R (R Z6878 u55 55) u119 119),Z671⟩,⟨(R u85 (R u83 Z1185 83) 85),(R u112 Z2433 112),(R (R Z7207 u10 10) u74 74),(R u85 (R u83 Z1185 83) 85)⟩,⟨(R u96 Z1456 96),(R u123 (R Z3050 u115 115) 123),(R (R Z7714 u55 55) u119 119),(R u96 Z1456 96)⟩⟩,⟨⟨Z321,Z1951,Z3847,Z321⟩,⟨Z924,(R u99 Z2230 99),Z6984,Z924⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R u113 Z2553 113),(R (R Z7265 u10 10) u74 74),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u96 Z1556 96),(R Z3207 u128 128),(R (R Z7829 u55 55) u119 119),(R u96 Z1556 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z4 1),(R u32 Z1578 32),Z3321,(R u1 Z4 1)⟩,⟨Z330,Z1957,Z3866,Z330⟩,⟨(R Z931 u81 81),(R u48 Z2255 48),Z7000,(R Z931 u81 81)⟩,⟨Z1299,(R u113 Z2558 113),(R (R Z7275 u10 10) u74 74),Z1299⟩⟩,⟨⟨(R u65 Z67 65),Z1723,Z3449,(R u65 Z67 65)⟩,⟨(R Z405 u80 80),(R u112 Z2061 112),Z5459,(R Z405 u80 80)⟩,⟨(R Z1041 u116 116),Z2326,Z7084,(R Z1041 u116 116)⟩,⟨Z1351,Z2781,Z7372,Z1351⟩⟩,⟨⟨(R Z190 u67 67),Z1818,Z3632,(R Z190 u67 67)⟩,⟨(R (R Z612 u74 74) u80 80),(R Z2131 u97 97),(R (R Z6763 u10 10) u74 74),(R (R Z612 u74 74) u80 80)⟩,⟨(R u85 Z1127 85),(R u112 Z2377 112),(R (R Z7169 u55 55) u119 119),(R u85 Z1127 85)⟩,⟨(R u123 (R u83 Z1404 83) 123),Z2962,Z7551,(R u123 (R u83 Z1404 83) 123)⟩⟩,⟨⟨Z261,(R Z1919 u97 97),Z3715,Z261⟩,⟨(R u13 Z735 13),(R Z2186 u74 74),(R (R Z6903 u10 10) u74 74),(R u13 Z735 13)⟩,⟨(R u96 Z1229 96),(R u112 Z2472 112),(R (R Z7214 u10 10) u74 74),(R u96 Z1229 96)⟩,⟨(R u85 Z1501 85),(R (R Z3130 u53 53) u57 57),Z7743,(R u85 Z1501 85)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u96 Z1604 96),Z3327,(R u65 Z28 65)⟩,⟨(R Z347 u67 67),Z1971,Z3871,(R Z347 u67 67)⟩,⟨(R u83 Z967 83),(R u112 Z2279 112),(R (R Z7031 u55 55) u119 119),(R u83 Z967 83)⟩,⟨(R Z1306 u81 81),(R u52 Z2648 52),(R (R (R (R Z7289 u10 10) u55 55) u74 74) u119 119),(R Z1306 u81 81)⟩⟩,⟨⟨(R u1 Z89 1),(R (R Z1737 u33 33) u50 50),Z3488,(R u1 Z89 1)⟩,⟨(R (R Z455 u74 74) u77 77),(R u112 Z2070 112),(R (R Z6727 u55 55) u119 119),(R (R Z455 u74 74) u77 77)⟩,⟨(R u85 Z1082 85),Z2333,Z7123,(R u85 Z1082 85)⟩,⟨(R Z1358 u74 74),(R (R Z2864 u55 55) u64 64),(R (R Z7388 u55 55) u119 119),(R Z1358 u74 74)⟩⟩,⟨⟨(R u1 Z195 1),(R u99 Z1848 99),Z3641,(R u1 Z195 1)⟩,⟨(R u13 Z622 13),Z2136,Z6795,(R u13 Z622 13)⟩,⟨(R u85 Z1131 85),(R u112 Z2387 112),(R (R Z7180 u10 10) u74 74),(R u85 Z1131 85)⟩,⟨(R u96 Z1440 96),Z2984,(R (R Z7693 u55 55) u119 119),(R u96 Z1440 96)⟩⟩,⟨⟨Z288,Z1924,Z3763,Z288⟩,⟨(R (R Z774 u77 77) u80 80),(R u99 Z2217 99),(R (R Z6914 u10 10) u74 74),(R (R Z774 u77 77) u80 80)⟩,⟨(R u96 Z1238 96),(R u112 Z2478 112),(R (R Z7243 u10 10) u74 74),(R u96 Z1238 96)⟩,⟨(R Z1515 u77 77),Z3156,Z7753,(R Z1515 u77 77)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u96 Z1643 96),Z3352,(R u1 Z38 1)⟩,⟨Z353,Z1977,Z4869,Z353⟩,⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R u112 Z2286 112),(R (R Z7048 u10 10) u74 74),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,⟨Z1316,(R u113 (R u85 Z2714 85) 113),(R (R Z7316 u55 55) u119 119),Z1316⟩⟩,⟨⟨Z164,(R Z1760 u97 97),Z3553,Z164⟩,⟨(R Z538 u9 9),Z2083,Z6738,(R Z538 u9 9)⟩,⟨(R u85 (R Z1091 u81 81) 85),(R Z2344 u77 77),(R (R Z7133 u55 55) u119 119),(R u85 (R Z1091 u81 81) 85)⟩,⟨(R u83 Z1388 83),(R u113 Z2927 113),(R (R Z7518 u55 55) u119 119),(R u83 Z1388 83)⟩⟩,⟨⟨(R u1 Z207 1),Z1873,Z3668,(R u1 Z207 1)⟩,⟨(R u13 (R Z640 u9 9) 13),(R Z2159 u10 10),(R (R Z6844 u55 55) u119 119),(R u13 (R Z640 u9 9) 13)⟩,⟨Z1148,(R u112 Z2429 112),(R (R Z7185 u10 10) u74 74),Z1148⟩,⟨(R u96 Z1450 96),(R u123 (R Z3046 u115 115) 123),(R (R Z7708 u55 55) u119 119),(R u96 Z1450 96)⟩⟩,⟨⟨Z296,Z1931,Z3823,Z296⟩,⟨(R (R Z908 u17 17) u50 50),(R u99 Z2226 99),Z6951,(R (R Z908 u17 17) u50 50)⟩,⟨(R u96 Z1245 96),(R u113 Z2508 113),(R (R Z7250 u10 10) u74 74),(R u96 Z1245 96)⟩,⟨(R u96 Z1547 96),Z3190,(R (R Z7799 u55 55) u119 119),(R u96 Z1547 96)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u96 Z1649 96),Z3424,(R u1 Z45 1)⟩,⟨Z391,(R u99 Z2021 99),Z5158,Z391⟩,⟨(R u83 Z1017 83),Z2312,Z7058,(R u83 Z1017 83)⟩,⟨Z1338,Z2734,Z7352,Z1338⟩⟩,⟨⟨Z186,(R u99 Z1796 99),Z3566,Z186⟩,⟨(R Z560 u67 67),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z6754 u10 10) u74 74),(R Z560 u67 67)⟩,⟨Z1114,(R u48 Z2361 48),(R (R Z7154 u55 55) u119 119),Z1114⟩,⟨(R u83 Z1397 83),(R u123 (R u113 Z2934 113) 123),Z7539,(R u83 Z1397 83)⟩⟩,⟨⟨(R u85 (R u65 Z232 65) 85),(R (R Z1897 u33 33) u53 53),Z3701,(R u85 (R u65 Z232 65) 85)⟩,⟨(R (R Z697 u10 10) u16 16),Z2168,(R (R Z6880 u55 55) u119 119),(R (R Z697 u10 10) u16 16)⟩,⟨(R u85 (R u83 Z1186 83) 85),(R u112 Z2434 112),(R (R Z7208 u10 10) u74 74),(R u85 (R u83 Z1186 83) 85)⟩,⟨(R u96 Z1457 96),(R u123 (R Z3051 u115 115) 123),Z7717,(R u96 Z1457 96)⟩⟩,⟨⟨Z322,Z1953,Z3848,Z322⟩,⟨Z925,(R u123 (R u99 Z2232 99) 123),(R (R Z6988 u55 55) u119 119),Z925⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R u113 Z2554 113),(R (R Z7267 u10 10) u74 74),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u96 Z1557 96),Z3211,(R u96 Z1557 96),(R u96 Z1557 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R u96 Z1599 96),Z3323,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z336,Z1958,Z3868,Z336⟩,⟨(R Z932 u81 81),(R u112 Z2269 112),(R (R Z7018 u55 55) u119 119),(R Z932 u81 81)⟩,⟨(R Z1302 u81 81),(R Z2574 u116 116),(R (R (R (R Z7283 u10 10) u55 55) u74 74) u119 119),(R Z1302 u81 81)⟩⟩,⟨⟨(R u65 Z68 65),(R (R Z1733 u33 33) u50 50),Z3454,(R u65 Z68 65)⟩,⟨(R u65 Z446 65),(R u112 Z2064 112),Z6713,(R u65 Z446 65)⟩,⟨(R u85 Z1070 85),Z2327,Z7088,(R u85 Z1070 85)⟩,⟨(R Z1354 u74 74),Z2782,(R (R Z7373 u55 55) u119 119),(R Z1354 u74 74)⟩⟩,⟨⟨(R Z191 u67 67),(R u52 Z1834 52),Z3635,(R Z191 u67 67)⟩,⟨(R (R Z614 u74 74) u80 80),(R Z2133 u97 97),Z6768,(R (R Z614 u74 74) u80 80)⟩,⟨(R u85 Z1128 85),(R u112 Z2378 112),(R (R Z7174 u10 10) u74 74),(R u85 Z1128 85)⟩,⟨(R u123 (R u83 Z1406 83) 123),(R (R Z2970 u50 50) u57 57),(R (R Z7563 u55 55) u119 119),(R u123 (R u83 Z1406 83) 123)⟩⟩,⟨⟨Z263,(R Z1920 u97 97),Z3756,Z263⟩,⟨(R (R Z771 u77 77) u80 80),(R Z2187 u74 74),(R (R Z6907 u10 10) u74 74),(R (R Z771 u77 77) u80 80)⟩,⟨(R u96 Z1232 96),(R u112 Z2473 112),(R (R Z7238 u10 10) u74 74),(R u96 Z1232 96)⟩,⟨(R u85 Z1503 85),(R (R Z3131 u53 53) u57 57),(R (R Z7744 u55 55) u119 119),(R u85 Z1503 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),(R u96 Z1605 96),Z3328,(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97)⟩,⟨(R Z348 u67 67),Z1973,Z3878,(R Z348 u67 67)⟩,⟨(R (R u83 (R Z984 u81 81) 83) u115 115),(R u112 Z2280 112),(R (R Z7039 u10 10) u74 74),(R (R u83 (R Z984 u81 81) 83) u115 115)⟩,⟨Z1307,(R u52 (R Z2654 u50 50) 52),(R (R Z7291 u10 10) u74 74),Z1307⟩⟩,⟨⟨(R u1 Z90 1),Z1749,Z3493,(R u1 Z90 1)⟩,⟨Z512,(R u112 Z2071 112),(R (R Z6731 u10 10) u74 74),Z512⟩,⟨(R u85 Z1083 85),Z2335,(R (R Z7124 u55 55) u119 119),(R u85 Z1083 85)⟩,⟨(R Z1359 u74 74),(R (R (R Z2891 u116 116) u119 119) u128 128),Z7391,(R Z1359 u74 74)⟩⟩,⟨⟨(R u13 (R u1 Z199 1) 13),(R u99 Z1853 99),Z3661,(R u13 (R u1 Z199 1) 13)⟩,⟨(R u13 Z628 13),Z2138,Z6799,(R u13 Z628 13)⟩,⟨Z1134,(R u112 Z2388 112),(R (R Z7181 u10 10) u74 74),Z1134⟩,⟨(R u96 Z1444 96),Z2988,Z7696,(R u96 Z1444 96)⟩⟩,⟨⟨Z293,Z1925,Z3799,Z293⟩,⟨(R Z775 u80 80),(R u123 Z2218 123),Z6922,(R Z775 u80 80)⟩,⟨(R u96 Z1241 96),(R u112 Z2481 112),(R (R (R (R Z7244 u10 10) u55 55) u74 74) u119 119),(R u96 Z1241 96)⟩,⟨(R u32 Z1531 32),Z3158,(R (R Z7759 u55 55) u119 119),(R u32 Z1531 32)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u96 Z1644 96),Z3375,(R u1 Z39 1)⟩,⟨Z354,(R u99 Z2004 99),Z5058,Z354⟩,⟨Z989,Z2295,(R (R (R (R Z7049 u10 10) u55 55) u74 74) u119 119),Z989⟩,⟨(R Z1333 u10 10),(R u113 Z2724 113),Z7343,(R Z1333 u10 10)⟩⟩,⟨⟨Z179,(R Z1761 u97 97),Z3559,Z179⟩,⟨Z548,(R (R Z2105 u9 9) u33 33),Z6741,Z548⟩,⟨(R u85 (R Z1093 u81 81) 85),(R Z2345 u77 77),Z7136,(R u85 (R Z1093 u81 81) 85)⟩,⟨(R u123 Z1390 123),(R u113 Z2928 113),Z7521,(R u123 Z1390 123)⟩⟩,⟨⟨(R u13 (R u1 Z212 1) 13),(R (R Z1892 u33 33) u53 53),Z3670,(R u13 (R u1 Z212 1) 13)⟩,⟨(R u13 (R Z643 u9 9) 13),Z2164,(R (R Z6865 u55 55) u119 119),(R u13 (R Z643 u9 9) 13)⟩,⟨(R u85 (R u83 Z1175 83) 85),(R u112 Z2431 112),(R (R Z7204 u10 10) u74 74),(R u85 (R u83 Z1175 83) 85)⟩,⟨(R u96 Z1451 96),(R u123 (R Z3047 u115 115) 123),Z7709,(R u96 Z1451 96)⟩⟩,⟨⟨Z298,Z1934,Z3829,Z298⟩,⟨Z921,(R u123 Z2227 123),Z6952,Z921⟩,⟨Z1254,(R u113 Z2515 113),(R (R (R (R Z7253 u10 10) u55 55) u74 74) u119 119),Z1254⟩,⟨(R u96 Z1548 96),Z3191,(R (R Z7823 u55 55) u119 119),(R u96 Z1548 96)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u96 Z1652 96),Z3427,(R u65 Z62 65)⟩,⟨(R Z400 u80 80),(R Z2027 u119 119),Z5211,(R Z400 u80 80)⟩,⟨(R u83 Z1018 83),(R u13 Z2313 13),Z7060,(R u83 Z1018 83)⟩,⟨Z1340,Z2754,Z7354,Z1340⟩⟩,⟨⟨Z187,(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),Z3578,Z187⟩,⟨(R Z562 u67 67),Z2113,(R (R Z6756 u10 10) u74 74),(R Z562 u67 67)⟩,⟨(R u85 Z1122 85),(R u48 Z2364 48),(R (R Z7163 u55 55) u119 119),(R u85 Z1122 85)⟩,⟨(R u83 Z1400 83),(R u113 Z2936 113),(R (R Z7542 u55 55) u119 119),(R u83 Z1400 83)⟩⟩,⟨⟨(R u65 Z233 65),Z1899,Z3703,(R u65 Z233 65)⟩,⟨(R (R (R Z719 u74 74) u77 77) u80 80),Z2170,Z6891,(R (R (R Z719 u74 74) u77 77) u80 80)⟩,⟨(R u85 Z1188 85),(R u112 Z2435 112),(R (R Z7210 u10 10) u74 74),(R u85 Z1188 85)⟩,⟨Z1466,(R (R Z3075 u59 59) u64 64),(R (R Z7723 u55 55) u119 119),Z1466⟩⟩,⟨⟨Z323,Z1954,Z3854,Z323⟩,⟨Z927,(R u123 (R u99 Z2235 99) 123),Z6993,Z927⟩,⟨Z1283,(R u113 Z2555 113),(R (R (R (R Z7268 u10 10) u55 55) u74 74) u119 119),Z1283⟩,⟨(R u96 Z1558 96),(R (R Z3261 u119 119) u128 128),(R u96 Z1558 96),(R u96 Z1558 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u96 Z1600 96),Z3325,(R u65 Z20 65)⟩,⟨Z342,Z1959,Z3869,Z342⟩,⟨(R Z933 u81 81),(R u112 Z2273 112),Z7021,(R Z933 u81 81)⟩,⟨(R Z1304 u81 81),(R u52 (R u51 Z2636 51) 52),(R (R Z7284 u10 10) u74 74),(R Z1304 u81 81)⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1735 u33 33) u50 50),Z3456,(R u65 Z71 65)⟩,⟨(R u65 Z447 65),(R u112 Z2065 112),(R (R Z6714 u10 10) u74 74),(R u65 Z447 65)⟩,⟨(R u85 Z1071 85),Z2329,(R (R Z7091 u55 55) u119 119),(R u85 Z1071 85)⟩,⟨(R Z1356 u74 74),Z2783,(R (R Z7379 u55 55) u119 119),(R Z1356 u74 74)⟩⟩,⟨⟨(R Z192 u67 67),(R u99 Z1845 99),Z3637,(R Z192 u67 67)⟩,⟨(R (R Z617 u74 74) u80 80),(R Z2134 u97 97),Z6774,(R (R Z617 u74 74) u80 80)⟩,⟨(R u85 Z1129 85),(R u112 Z2385 112),(R (R Z7177 u10 10) u74 74),(R u85 Z1129 85)⟩,⟨(R u32 Z1414 32),(R (R Z2971 u50 50) u57 57),Z7689,(R u32 Z1414 32)⟩⟩,⟨⟨Z267,(R Z1922 u97 97),Z3760,Z267⟩,⟨(R (R Z772 u77 77) u80 80),(R Z2188 u74 74),(R (R Z6910 u10 10) u74 74),(R (R Z772 u77 77) u80 80)⟩,⟨(R u96 Z1235 96),(R u112 Z2474 112),(R (R Z7240 u10 10) u74 74),(R u96 Z1235 96)⟩,⟨(R u85 Z1507 85),Z3154,Z7747,(R u85 Z1507 85)⟩⟩⟩,⟨⟨⟨Z35,(R u96 Z1606 96),Z3333,Z35⟩,⟨(R Z349 u67 67),Z1974,Z4761,(R Z349 u67 67)⟩,⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R u112 Z2281 112),(R (R Z7045 u10 10) u74 74),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,⟨Z1309,(R u113 Z2712 113),Z7309,Z1309⟩⟩,⟨⟨(R u1 Z99 1),Z1750,Z3495,(R u1 Z99 1)⟩,⟨Z529,(R u112 Z2073 112),Z6732,Z529⟩,⟨(R u85 (R Z1089 u81 81) 85),Z2338,Z7129,(R u85 (R Z1089 u81 81) 85)⟩,⟨Z1360,(R u123 (R u113 Z2921 113) 123),(R (R Z7392 u55 55) u119 119),Z1360⟩⟩,⟨⟨(R u1 Z201 1),(R Z1870 u116 116),Z3665,(R u1 Z201 1)⟩,⟨(R u13 Z634 13),Z2141,Z6829,(R u13 Z634 13)⟩,⟨Z1139,(R u112 Z2389 112),(R (R Z7183 u10 10) u74 74),Z1139⟩,⟨(R u96 Z1445 96),Z2989,Z7705,(R u96 Z1445 96)⟩⟩,⟨⟨Z294,Z1929,Z3810,Z294⟩,⟨(R (R Z906 u17 17) u50 50),(R u123 (R u99 Z2223 99) 123),Z6927,(R (R Z906 u17 17) u50 50)⟩,⟨(R u96 Z1242 96),(R (R u112 (R Z2487 u80 80) 112) u128 128),(R (R Z7245 u10 10) u74 74),(R u96 Z1242 96)⟩,⟨(R u32 Z1535 32),Z3163,(R (R Z7763 u55 55) u119 119),(R u32 Z1535 32)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u96 Z1645 96),Z3384,(R u1 Z41 1)⟩,⟨Z380,(R u99 Z2014 99),Z5091,Z380⟩,⟨(R u52 Z1005 52),Z2300,(R (R Z7050 u10 10) u74 74),(R u52 Z1005 52)⟩,⟨Z1335,(R u113 (R u85 Z2725 85) 113),Z7348,Z1335⟩⟩,⟨⟨Z180,(R Z1762 u97 97),Z3560,Z180⟩,⟨Z557,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z6748 u10 10) u74 74),Z557⟩,⟨(R u85 (R Z1094 u81 81) 85),(R Z2346 u77 77),Z7147,(R u85 (R Z1094 u81 81) 85)⟩,⟨(R u83 Z1394 83),(R u123 (R u113 Z2930 113) 123),Z7523,(R u83 Z1394 83)⟩⟩,⟨⟨(R u85 (R u65 Z226 65) 85),(R (R Z1894 u33 33) u53 53),Z3697,(R u85 (R u65 Z226 65) 85)⟩,⟨(R u13 (R Z644 u9 9) 13),Z2165,(R (R Z6874 u55 55) u119 119),(R u13 (R Z644 u9 9) 13)⟩,⟨(R u83 Z1180 83),(R u112 Z2432 112),(R (R Z7205 u10 10) u74 74),(R u83 Z1180 83)⟩,⟨(R u96 Z1452 96),(R u123 (R Z3049 u115 115) 123),Z7711,(R u96 Z1452 96)⟩⟩,⟨⟨Z300,Z1943,Z3842,Z300⟩,⟨Z922,(R u123 (R u99 Z2229 99) 123),(R (R Z6955 u55 55) u119 119),Z922⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R Z7256 u10 10) u74 74),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u96 Z1549 96),(R Z3206 u128 128),(R (R Z7827 u55 55) u119 119),(R u96 Z1549 96)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R u96 (R Z1658 u80 80) 96) u128 128),Z3445,(R u65 Z64 65)⟩,⟨(R Z403 u80 80),(R u48 Z2050 48),Z5217,(R Z403 u80 80)⟩,⟨(R u83 Z1021 83),(R u13 Z2314 13),Z7063,(R u83 Z1021 83)⟩,⟨Z1342,(R (R Z2757 u50 50) u53 53),Z7355,Z1342⟩⟩,⟨⟨(R Z188 u67 67),(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),Z3613,(R Z188 u67 67)⟩,⟨(R Z563 u67 67),Z2125,(R (R (R (R Z6760 u10 10) u55 55) u74 74) u119 119),(R Z563 u67 67)⟩,⟨(R u85 Z1125 85),(R u112 Z2375 112),Z7166,(R u85 Z1125 85)⟩,⟨(R u123 (R u83 Z1401 83) 123),(R u113 Z2939 113),Z7545,(R u123 (R u83 Z1401 83) 123)⟩⟩,⟨⟨(R u85 (R u65 Z239 65) 85),Z1911,Z3704,(R u85 (R u65 Z239 65) 85)⟩,⟨(R (R (R Z720 u74 74) u77 77) u80 80),(R Z2184 u74 74),Z6893,(R (R (R Z720 u74 74) u77 77) u80 80)⟩,⟨(R u83 Z1191 83),(R u112 Z2436 112),(R (R (R (R Z7211 u10 10) u55 55) u74 74) u119 119),(R u83 Z1191 83)⟩,⟨(R u13 Z1485 13),(R u123 Z3082 123),(R (R Z7727 u55 55) u119 119),(R u13 Z1485 13)⟩⟩,⟨⟨Z326,Z1955,Z3860,Z326⟩,⟨Z928,(R u48 Z2243 48),Z6994,Z928⟩,⟨Z1286,(R u113 Z2556 113),(R (R Z7269 u10 10) u74 74),Z1286⟩,⟨(R u96 Z1559 96),Z3317,(R u96 Z1559 96),(R u96 Z1559 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12413 ok12413)
