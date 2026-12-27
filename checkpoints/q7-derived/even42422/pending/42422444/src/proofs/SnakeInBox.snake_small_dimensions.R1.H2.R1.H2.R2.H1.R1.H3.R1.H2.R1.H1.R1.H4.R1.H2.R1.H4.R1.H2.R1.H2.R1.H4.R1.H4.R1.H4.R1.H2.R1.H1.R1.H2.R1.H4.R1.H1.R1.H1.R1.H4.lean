import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s26758 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 1157536164975558678) (lf 2113540) (lf 2113540)) (node (lf 1482805) (lf 135249326342156) (lf 1482805) (lf 1482805)) (node (lf 64327135158293) (lf 115459727441956) (lf 64327135158293) (lf 64327135158293)) (lf 1056893)) (node (node (lf 114910844559501) (lf 630578721870413832) (lf 114910844559501) (lf 114910844559501)) (node (lf 16711622825) (lf 6051207677487115059220) (lf 16711622825) (lf 16711622825)) (node (lf 67626341195859) (lf 945849387484594218) (lf 67626341195859) (lf 67626341195859)) (lf 3162419)) (node (node (lf 1302559) (lf 9002749773083725561864) (lf 1302559) (lf 1302559)) (node (lf 12819325087) (lf 134150351650836) (lf 12819325087) (lf 12819325087)) (node (lf 2105567) (lf 1108000970610720842) (lf 2105567) (lf 2105567)) (lf 3228021)) (node (node (lf 26941055082509) (lf 6567707499954620760076) (lf 26941055082509) (lf 26941055082509)) (node (lf 128657491869899) (lf 1107975678621679642) (lf 128657491869899) (lf 128657491869899)) (lf 139104664461525) (lf 9297969756748374245422))) (node (node (node (lf 1368215) (lf 11141128300) (lf 1368215) (lf 1368215)) (node (lf 134702322573477) (lf 9002686725987477143566) (lf 134702322573477) (lf 134702322573477)) (node (lf 134704738771141) (lf 11409866794) (lf 134704738771141) (lf 134704738771141)) (lf 3350935)) (node (node (lf 47830836387863) (lf 1107963582785634312) (lf 47830836387863) (lf 47830836387863)) (node (lf 94902964506261946789871642) (lf 747687708029386772) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 122610245001371) (lf 107764085456946) (lf 122610245001371) (lf 122610245001371)) (lf 3547567)) (node (node (lf 1315075283132653572) (lf 9002776794681489833992) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 1548465) (lf 7453223278585886048278) (lf 1548465) (lf 1548465)) (node (lf 2056427) (lf 1098993765584830546) (lf 2056427) (lf 2056427)) (lf 3309947)) (node (node (lf 846771849111306380) (lf 9002704739286475030540) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 121509793800333) (lf 7231925402294775332890) (lf 121509793800333) (lf 121509793800333)) (lf 13872528070710125068344) (lf 9371846811632964010042))) (node (node (node (lf 110512261177481) (lf 17248583748) (lf 110512261177481) (lf 110512261177481)) (node (lf 34638307680279) (lf 7748398200965493506062) (lf 34638307680279) (lf 34638307680279)) (node (lf 135804250415255) (lf 13557350474) (lf 135804250415255) (lf 135804250415255)) (lf 3178773)) (node (node (lf 84628054252200188107210760) (lf 5682272789415183171592) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 7010609527555859234970) (lf 1098969578476568596) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 14832853205) (lf 11946262578) (lf 14832853205) (lf 14832853205)) (lf 3260747)) (node (node (lf 1384489) (lf 1107993269600026632) (lf 1384489) (lf 1384489)) (node (lf 116561924391109) (lf 9002776802378071228438) (lf 116561924391109) (lf 116561924391109)) (lf 139654084772046) (lf 7379535382582227583000)) (node (node (lf 1450033) (lf 91268861231116) (lf 1450033) (lf 1450033)) (node (lf 999913480378728590) (lf 135250265866266) (lf 999913480378728590) (lf 999913480378728590)) (lf 140204713140467) (lf 9372081013107238862932))) (node (node (node (lf 43432789811215) (lf 17249026170) (lf 43432789811215) (lf 43432789811215)) (node (lf 3825655861) (lf 909805197302775822) (lf 3825655861) (lf 3825655861)) (node (lf 8120901705) (lf 801734199408476202) (lf 8120901705) (lf 8120901705)) (lf 3178789)) (node (node (lf 12550660251) (lf 7231817306008113594376) (lf 12550660251) (lf 12550660251)) (node (lf 12685058221) (lf 9224173758960495902740) (lf 12685058221) (lf 12685058221)) (node (lf 6375989279) (lf 9002956971651933814852) (lf 6375989279) (lf 6375989279)) (lf 3408225)) (node (node (lf 163830319906859) (lf 1098953083654602760) (lf 163830319906859) (lf 163830319906859)) (node (lf 114362699776136) (lf 9002920917566147346454) (lf 114362699776136) (lf 114362699776136)) (lf 16577880243) (lf 9372080988917983051816)) (node (node (lf 16174686381) (lf 107761535320076) (lf 16174686381) (lf 16174686381)) (node (lf 16174948553) (lf 93469494558756) (lf 16174948553) (lf 16174948553)) (lf 1153060609606975708) (lf 738667307118895116)))) (node (node (node (node (lf 4630585349) (lf 141303754178582) (lf 4630585349) (lf 4630585349)) (node (lf 29140480991253) (lf 6567707501054132387854) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327135043605) (lf 11006738468) (lf 64327135043605) (lf 64327135043605)) (lf 2105597)) (node (node (lf 1220629) (lf 5460875831733246869512) (lf 1220629) (lf 1220629)) (node (lf 33539064487963) (lf 82473304375316) (lf 33539064487963) (lf 33539064487963)) (node (lf 67626072694811) (lf 11409391658) (lf 67626072694811) (lf 67626072694811)) (lf 3309875)) (node (node (lf 86441664369572614550798358) (lf 801732002264268808) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 17114325175) (lf 1125981278891245588) (lf 17114325175) (lf 17114325175)) (node (lf 1777873) (lf 16510435402) (lf 1777873) (lf 1777873)) (lf 3252619)) (node (node (lf 90673421238059478307651596) (lf 9002677717688710758412) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 59928551710789) (lf 882796796765044762) (lf 59928551710789) (lf 59928551710789)) (lf 9298276040563618513076) (lf 9372026952319524274228))) (node (node (node (lf 40133852274697) (lf 945849388893880362) (lf 40133852274697) (lf 40133852274697)) (node (lf 134702591025301) (lf 693632415188598798) (lf 134702591025301) (lf 134702591025301)) (node (lf 121510330671253) (lf 882803394640117810) (lf 121510330671253) (lf 121510330671253)) (lf 3547567)) (node (node (lf 1252047977422454807) (lf 6051198663690790535176) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 138001394393267) (lf 7453223277486374420500) (lf 138001394393267) (lf 138001394393267)) (node (lf 138003407790235) (lf 9224254840246463135794) (lf 138003407790235) (lf 138003407790235)) (lf 3260741)) (node (node (lf 125905692598437) (lf 7453286321284087955464) (lf 125905692598437) (lf 125905692598437)) (node (lf 2105521) (lf 1107975678353244182) (lf 2105521) (lf 2105521)) (node (lf 16846250155) (lf 1126035160866701394) (lf 16846250155) (lf 16846250155)) (lf 3359103)) (node (node (lf 34637770743823) (lf 7453223273088327909388) (lf 34637770743823) (lf 34637770743823)) (node (lf 990904631520952460) (lf 9002812833374113513498) (lf 990904631520952460) (lf 990904631520952460)) (lf 136905775554745) (lf 9298140900131284402234))) (node (node (node (lf 42334217707533) (lf 141303754555460) (lf 42334217707533) (lf 42334217707533)) (node (lf 135802102669479) (lf 1107978976351305742) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108007568621101266) (lf 1098993768940339282) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3211543)) (node (node (lf 119307280490633) (lf 6567716504954852261896) (lf 119307280490633) (lf 119307280490633)) (node (lf 9224218816401005428890) (lf 7453250299084138692628) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14832804045) (lf 1098976173398786098) (lf 14832804045) (lf 14832804045)) (lf 3457359)) (node (node (lf 97318121824421) (lf 909801898767892488) (lf 97318121824421) (lf 97318121824421)) (node (lf 647241) (lf 7748434234160559046678) (lf 647241) (lf 647241)) (lf 139653681889454) (lf 7896017198347805163550)) (node (node (lf 3288703017) (lf 7453250294686092181516) (lf 3288703017) (lf 3288703017)) (node (lf 5436448841) (lf 1126035157108604954) (lf 5436448841) (lf 5436448841)) (lf 140204578660539) (lf 9372063014101892137072))) (node (node (node (lf 1216014783430656015) (lf 5239505895649074839560) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 3825639465) (lf 945833994321805326) (lf 3825639465) (lf 3825639465)) (node (lf 16711885015) (lf 7453367404769078444074) (lf 16711885015) (lf 16711885015)) (lf 3424553)) (node (node (lf 119859250970779) (lf 693629116653715464) (lf 119859250970779) (lf 119859250970779)) (node (lf 16980091053) (lf 9002893894868871446548) (lf 16980091053) (lf 16980091053)) (node (lf 14967070879) (lf 134153572876356) (lf 14967070879) (lf 14967070879)) (lf 3539297)) (node (node (lf 102266259734699) (lf 9224470989938833129480) (lf 102266259734699) (lf 102266259734699)) (node (lf 1663051) (lf 16510009366) (lf 1663051) (lf 1663051)) (lf 9224480056519836713138) (lf 9371765739143089799212)) (node (node (lf 1466419) (lf 7748542315054057996300) (lf 1466419) (lf 1466419)) (node (lf 185823237144659) (lf 9224137738959569895460) (lf 185823237144659) (lf 185823237144659)) (lf 2089087) (lf 1157559254048997388)))) (node (node (node (node (lf 2483200005) (lf 1157559254988521498) (lf 2483200005) (lf 2483200005)) (node (lf 64324987297813) (lf 9002677718788222386190) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704738771155) (lf 1098968476817391652) (lf 134704738771155) (lf 134704738771155)) (lf 3187075)) (node (node (lf 1243039680132456452) (lf 6272532570977943535624) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 67624193450035) (lf 9224047658170929299476) (lf 67624193450035) (lf 67624193450035)) (node (lf 138003542139091) (lf 1098971775352274986) (lf 138003542139091) (lf 138003542139091)) (lf 3522871)) (node (node (lf 999903581552459918) (lf 91268592795656) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 9371806279240076607646) (lf 84672461881366) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1925349) (lf 1126010965705195594) (lf 1925349) (lf 1925349)) (lf 3449251)) (node (node (lf 103915460059301) (lf 6567716507153875517452) (lf 103915460059301) (lf 103915460059301)) (node (lf 59928551661581) (lf 91269800755226) (lf 59928551661581) (lf 59928551661581)) (lf 9298276040562678857908) (lf 9371900852629469298742))) (node (node (node (lf 9740205143287027277828) (lf 1157562554597195818) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 6936804533563976614036) (lf 7748371179367729233934) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9003002018649834406036) (lf 909834888009039940) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3244301)) (node (node (lf 12282175639) (lf 7231790284410349322248) (lf 12282175639) (lf 12282175639)) (node (lf 105015911276699) (lf 1107975678219026452) (lf 105015911276699) (lf 105015911276699)) (node (lf 9224362949183415074970) (lf 9002920932959310135346) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3293511)) (node (node (lf 125355869667493) (lf 9002812823478508863496) (lf 125355869667493) (lf 125355869667493)) (node (lf 46734412128261) (lf 11141300246) (lf 46734412128261) (lf 46734412128261)) (node (lf 62129722466349) (lf 16510779508) (lf 62129722466349) (lf 62129722466349)) (lf 9297969740255699828752)) (node (node (lf 11879702695) (lf 9002749775282748817420) (lf 11879702695) (lf 11879702695)) (node (lf 5302214671) (lf 111061009776666) (lf 5302214671) (lf 5302214671)) (lf 2056315) (lf 9371900864724097204300))) (node (node (node (lf 1207006484530044932) (lf 141303754604618) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 135802505322675) (lf 801718806245687310) (lf 135802505322675) (lf 135802505322675)) (node (lf 1108007568621101206) (lf 2015398) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 3424537)) (node (node (lf 972878684850667668) (lf 82472499068936) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 8389107771) (lf 1107978976753958932) (lf 8389107771) (lf 8389107771)) (node (lf 1810637) (lf 9224471013028577312818) (lf 1810637) (lf 1810637)) (lf 3277139)) (node (node (lf 101716168319113) (lf 945830695786921992) (lf 101716168319113) (lf 101716168319113)) (node (lf 1646665) (lf 1107983374934753302) (lf 1646665) (lf 1646665)) (lf 16174948529) (lf 9298077834343338311710)) (node (node (lf 7583703081) (lf 9002776796880513089548) (lf 7583703081) (lf 7583703081)) (node (lf 7583965201) (lf 945847192219435044) (lf 7583965201) (lf 7583965201)) (lf 9372081034554964132026) (lf 91268592967688))) (node (node (node (lf 113811198713999) (lf 6051162634893771505672) (lf 113811198713999) (lf 113811198713999)) (node (lf 12416639157) (lf 134149948997646) (lf 12416639157) (lf 12416639157)) (node (lf 14564368537) (lf 1107993271881728042) (lf 14564368537) (lf 14564368537)) (lf 3244331)) (node (node (lf 14832328845) (lf 747687707224080392) (lf 14832328845) (lf 14832328845)) (node (lf 4228341791) (lf 111060607123476) (lf 4228341791) (lf 4228341791)) (node (lf 17114587343) (lf 135253084438596) (lf 17114587343) (lf 17114587343)) (lf 3342701)) (node (node (lf 128655344124075) (lf 7231763265011608305676) (lf 128655344124075) (lf 128655344124075)) (node (lf 181425459019851) (lf 1108019658819010582) (lf 181425459019851) (lf 181425459019851)) (lf 66528305913909) (lf 9371783753541599313964)) (node (node (lf 168229171806259) (lf 115458116829196) (lf 168229171806259) (lf 168229171806259)) (node (lf 119861130461395) (lf 107763145932836) (lf 119861130461395) (lf 119861130461395)) (lf 17114816735) (lf 1157536164438687758)))) (node (node (node (node (lf 1237129) (lf 1359905) (lf 1237129) (lf 1237129)) (node (lf 134702591025331) (lf 6272568603073497448462) (lf 134702591025331) (lf 134702591025331)) (node (lf 121510330785941) (lf 9224471005331995918372) (lf 121510330785941) (lf 121510330785941)) (lf 3285391)) (node (node (lf 14295670933) (lf 7748272096877392019464) (lf 14295670933) (lf 14295670933)) (node (lf 32439015923739) (lf 693635713723482132) (lf 32439015923739) (lf 32439015923739)) (node (lf 122610245066955) (lf 9224471008630530801706) (lf 122610245066955) (lf 122610245066955)) (lf 3408193)) (node (node (lf 270353) (lf 7453250292487068925960) (lf 270353) (lf 270353)) (node (lf 1564857) (lf 747687708163604502) (lf 1564857) (lf 1564857)) (node (lf 16443547845) (lf 14093746258) (lf 16443547845) (lf 16443547845)) (lf 3187075)) (node (node (lf 103915460010125) (lf 6272586616372495335436) (lf 103915460010125) (lf 103915460010125)) (node (lf 121509793849541) (lf 93468823470106) (lf 121509793849541) (lf 121509793849541)) (lf 1144050661371822262) (lf 7527172404258653405242))) (node (node (node (lf 13490069641) (lf 945853786940391474) (lf 13490069641) (lf 13490069641)) (node (lf 9002857884217955877012) (lf 1107975677816373262) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5839151127) (lf 1098986072358944836) (lf 5839151127) (lf 5839151127)) (lf 3244303)) (node (node (lf 963870386419859607) (lf 666607518889443336) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 102816351084699) (lf 882796796362391572) (lf 102816351084699) (lf 102816351084699)) (node (lf 8389369947) (lf 945853785531105330) (lf 8389369947) (lf 8389369947)) (lf 3539273)) (node (node (lf 11745435815) (lf 7748515291257270468616) (lf 11745435815) (lf 11745435815)) (node (lf 117111747322053) (lf 7453250300183650320406) (lf 117111747322053) (lf 117111747322053)) (node (lf 1639378441399271468) (lf 1126034055449444460) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 9372080975723843518480)) (node (node (lf 12819226795) (lf 801732002532704268) (lf 12819226795) (lf 12819226795)) (node (lf 14027448463) (lf 134150754304026) (lf 14027448463) (lf 14027448463)) (lf 69827243499579) (lf 9372081008709192351820))) (node (node (node (lf 13758734477) (lf 1157559258746617938) (lf 13758734477) (lf 13758734477)) (node (lf 135801968320663) (lf 9002893891570336563214) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973401625) (lf 7231925411090868355114) (lf 5973401625) (lf 5973401625)) (lf 3277083)) (node (node (lf 155035032076315) (lf 6051225685288554807304) (lf 155035032076315) (lf 155035032076315)) (node (lf 12685107381) (lf 97866467393556) (lf 12685107381) (lf 12685107381)) (node (lf 6376087583) (lf 909834884116725828) (lf 6376087583) (lf 6376087583)) (lf 3424597)) (node (node (lf 828759099802157192) (lf 9127690248) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 114912455598217) (lf 9002893895968383074326) (lf 114912455598217) (lf 114912455598217)) (lf 16443662547) (lf 9372080983420424912926)) (node (node (lf 11879702673) (lf 97865930522636) (lf 11879702673) (lf 11879702673)) (node (lf 14027448465) (lf 135251071631396) (lf 14027448465) (lf 14027448465)) (lf 68727732084845) (lf 909801896485855240))) (node (node (node (lf 9346855575561) (lf 7231754255613330292744) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416622761) (lf 135249460559886) (lf 12416622761) (lf 12416622761)) (node (lf 9150562459341049888920) (lf 9002920928561263624234) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 3391789)) (node (node (lf 120956615032972) (lf 7453223270889304653832) (lf 120956615032972) (lf 120956615032972)) (node (lf 8523341871) (lf 945837292856688660) (lf 8523341871) (lf 8523341871)) (node (lf 106390194915959185433296928) (lf 1126035159927177284) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3457393)) (node (node (lf 24741897609229) (lf 1107963583054069772) (lf 24741897609229) (lf 24741897609229)) (node (lf 1053962173398221003) (lf 7231862351899992031258) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 139104664576213) (lf 9298140892434703007788)) (node (node (lf 102266796671155) (lf 134149814779916) (lf 102266796671155) (lf 102266796671155)) (node (lf 1744981) (lf 909817291930681380) (lf 1744981) (lf 1744981)) (lf 140204310257855) (lf 135249460731918))))) (node (node (node (node (node (lf 872488965) (lf 10066599958) (lf 872488965) (lf 872488965)) (node (lf 31339638579237) (lf 1125976880844734476) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327403610181) (lf 945846088949710884) (lf 64327403610181) (lf 64327403610181)) (lf 1056889)) (node (node (lf 936845489248256140) (lf 9002641686692668473352) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 16711622809) (lf 747680011447877652) (lf 16711622809) (lf 16711622809)) (node (lf 67626341195851) (lf 9002956957358282653738) (lf 67626341195851) (lf 67626341195851)) (lf 3195187)) (node (node (lf 17044242358287) (lf 1107975677413720072) (lf 17044242358287) (lf 17044242358287)) (node (lf 17114325179) (lf 16509992980) (lf 17114325179) (lf 17114325179)) (node (lf 1810649) (lf 9224317903835385970762) (lf 1810649) (lf 1810649)) (lf 3277173)) (node (node (lf 33538124849165) (lf 7231790286609372577804) (lf 33538124849165) (lf 33538124849165)) (node (lf 1679437) (lf 9224110711864247484442) (lf 1679437) (lf 1679437)) (lf 139104664330421) (lf 9371765743541136310324))) (node (node (node (lf 91269532598408) (lf 141303620092020) (lf 91269532598408) (lf 91269532598408)) (node (lf 134702322573461) (lf 1107967981234864142) (lf 134702322573461) (lf 134702322573461)) (node (lf 119311307415701) (lf 93469629317162) (lf 119311307415701) (lf 119311307415701)) (lf 3416479)) (node (node (lf 47832447000599) (lf 9224011622776840503304) (lf 47832447000599) (lf 47832447000599)) (node (lf 94905178124558541550665754) (lf 6272631656766815633428) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138003407855819) (lf 882803390747803698) (lf 138003407855819) (lf 138003407855819)) (lf 3178821)) (node (node (lf 1315079681179164676) (lf 1107978975948652552) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 2105533) (lf 90170020102166) (lf 2105533) (lf 2105533)) (node (lf 1925323) (lf 1126015363751706706) (lf 1925323) (lf 1925323)) (lf 3342715)) (node (node (lf 846773498580074636) (lf 747687707492515852) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 990906280989769924) (lf 7748434236359582302234) (lf 990906280989769924) (lf 990906280989769924)) (lf 1693423836756377656) (lf 9371864826031473524794))) (node (node (node (lf 110512261243017) (lf 107760797450308) (lf 110512261243017) (lf 110512261243017)) (node (lf 1396149973103861782) (lf 93468018163726) (lf 1396149973103861782) (lf 1396149973103861782)) (node (lf 135804653068499) (lf 1126010968658100298) (lf 135804653068499) (lf 135804653068499)) (lf 3277077)) (node (node (lf 84628054252200188107194376) (lf 6051207670890045292552) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 9224227824150620029098) (lf 135251071500308) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14832853197) (lf 134152364916786) (lf 14832853197) (lf 14832853197)) (lf 3293515)) (node (node (lf 31338833158153) (lf 9224254817156718952456) (lf 31338833158153) (lf 31338833158153)) (node (lf 125358017413317) (lf 1107978976888176662) (lf 125358017413317) (lf 125358017413317)) (lf 139654084772014) (lf 9371864807339775852568)) (node (node (lf 3288719405) (lf 135251071434764) (lf 3288719405) (lf 3288719405)) (node (lf 1712209) (lf 1125984577426128922) (lf 1712209) (lf 1712209)) (lf 139105067032763) (lf 9372026971011221946454))) (node (node (node (lf 43433863553039) (lf 141303619682412) (lf 43433863553039) (lf 43433863553039)) (node (lf 3825655849) (lf 9002920913168100835342) (lf 3825655849) (lf 3825655849)) (node (lf 8120901657) (lf 9002812842170206535722) (lf 8120901657) (lf 8120901657)) (lf 3227941)) (node (node (lf 14698143899) (lf 7453178234893030866952) (lf 14698143899) (lf 14698143899)) (node (lf 1548469) (lf 7453367392674450538516) (lf 1548469) (lf 1548469)) (node (lf 14967070935) (lf 1108000970208067652) (lf 14967070935) (lf 14967070935)) (lf 3440993)) (node (node (lf 163831125213227) (lf 135249057906696) (lf 163831125213227) (lf 163831125213227)) (node (lf 118760746287240) (lf 1107996569074483222) (lf 118760746287240) (lf 118760746287240)) (lf 16846315731) (lf 7822230229749414133804)) (node (node (lf 11879653521) (lf 9002893890470824935436) (lf 11879653521) (lf 11879653521)) (node (lf 14027399313) (lf 765702103854563364) (lf 14027399313) (lf 14027399313)) (lf 1153060609606975676) (lf 738667313360044044)))) (node (node (node (node (lf 1409392645) (lf 1157518573057687578) (lf 1409392645) (lf 1409392645)) (node (lf 64324987412517) (lf 7453151216593801478158) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762974726248130400632852) (lf 134151425392676) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2105593)) (node (node (lf 46730922074117) (lf 5534662808028219293704) (lf 46730922074117) (lf 46730922074117)) (node (lf 67624059232283) (lf 675621315213967380) (lf 67624059232283) (lf 67624059232283)) (node (lf 67626072629275) (lf 134151828045866) (lf 67626072629275) (lf 67626072629275)) (lf 3326259)) (node (node (lf 855771350710796430) (lf 882796795557085192) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12819226783) (lf 1108019658684792852) (lf 12819226783) (lf 12819226783)) (node (lf 2105561) (lf 137452510462026) (lf 2105561) (lf 2105561)) (lf 3375481)) (node (node (lf 90673421238059478307602444) (lf 1107966881589002252) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 42336231399437) (lf 909818394529316890) (lf 42336231399437) (lf 42336231399437)) (lf 9298276040563618382004) (lf 9372080995515052818484))) (node (node (node (lf 40134926016521) (lf 11408850977) (lf 40134926016521) (lf 40134926016521)) (node (lf 103915996881045) (lf 6272631653468280750094) (lf 103915996881045) (lf 103915996881045)) (node (lf 134704470204565) (lf 11946737714) (lf 134704470204565) (lf 134704470204565)) (lf 3178761)) (node (node (lf 1252047979033067543) (lf 747678911130927112) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 103916399583387) (lf 7748371182666264117268) (lf 103916399583387) (lf 103916399583387)) (node (lf 9224371956933029675210) (lf 7748542335944778924082) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3293509)) (node (node (lf 125906229469349) (lf 7748434226463977652232) (lf 125906229469349) (lf 125906229469349)) (node (lf 1153025970829459632) (lf 9224110709665224228886) (lf 1153025970829459632) (lf 1153025970829459632)) (node (lf 15772246187) (lf 16375513196) (lf 15772246187) (lf 15772246187)) (lf 3383707)) (node (node (lf 1360121175547961358) (lf 7748371178268217606156) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 990906280989720716) (lf 9224173762259030786074) (lf 990906280989720716) (lf 990906280989720716)) (lf 136905775325369) (lf 9371864833728054919240))) (node (node (node (lf 1206988890464952324) (lf 1126007667640188996) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 135802102669463) (lf 9224137726864941989902) (lf 135802102669463) (lf 135802102669463)) (node (lf 999917878962176150) (lf 1126015366704611410) (lf 999917878962176150) (lf 999917878962176150)) (lf 3277079)) (node (node (lf 119309428007061) (lf 7231799291609604079624) (lf 119309428007061) (lf 119309428007061)) (node (lf 9224227823600260169882) (lf 93468420816916) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16980353237) (lf 135251876479026) (lf 16980353237) (lf 16980353237)) (lf 3162451)) (node (node (lf 101716168335525) (lf 9002920909869565952008) (lf 101716168335525) (lf 101716168335525)) (node (lf 712777) (lf 97866601611286) (lf 712777) (lf 712777)) (lf 1974385) (lf 9297969747952281223198)) (node (node (lf 3288702993) (lf 7748398199865981878284) (lf 3288702993) (lf 3288702993)) (node (lf 5436448785) (lf 765703207124287524) (lf 5436448785) (lf 5436448785)) (lf 9372081034555501134042) (lf 9372081028500401651824))) (node (node (node (lf 1216014783430770703) (lf 5460866824533992112136) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 8120639541) (lf 9002956941965119864846) (lf 8120639541) (lf 8120639541)) (node (lf 14564384921) (lf 7748515309948968140842) (lf 14564384921) (lf 14564384921)) (lf 3457321)) (node (node (lf 10403094669) (lf 9002704737087451774984) (lf 10403094669) (lf 10403094669)) (node (lf 2072765) (lf 1107993270405333012) (lf 2072765) (lf 2072765)) (node (lf 14967038159) (lf 16510386244) (lf 14967038159) (lf 14967038159)) (lf 3178861)) (node (node (lf 1053944579064430763) (lf 1126035155900645384) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 50033081294923) (lf 137449020801046) (lf 50033081294923) (lf 50033081294923)) (lf 2007157) (lf 7527109346167288709164)) (node (node (lf 32439284441139) (lf 111060070252556) (lf 32439284441139) (lf 32439284441139)) (node (lf 185823505580115) (lf 7231925407792333471780) (lf 185823505580115) (lf 185823505580115)) (lf 1720445434923302974) (lf 1157507577135939598)))) (node (node (node (node (lf 4630683653) (lf 1157562553523453978) (lf 4630683653) (lf 4630683653)) (node (lf 93091568025198314593222676) (lf 1107966881723219982) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 119311307530389) (lf 135250936954916) (lf 119311307530389) (lf 119311307530389)) (lf 3195139)) (node (node (lf 12147957909) (lf 6567680476157833232392) (lf 12147957909) (lf 12147957909)) (node (lf 34638576050203) (lf 747682210471165972) (lf 34638576050203) (lf 34638576050203)) (node (lf 121510733439131) (lf 135251339608106) (lf 121510733439131) (lf 121510733439131)) (lf 3359035)) (node (node (lf 999903581552427150) (lf 135251071401992) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 499761) (lf 693636813235109910) (lf 499761) (lf 499761)) (node (lf 1990885) (lf 1108019662308671562) (lf 1990885) (lf 1990885)) (lf 3473785)) (node (node (lf 95119232770189) (lf 9002686724887965515788) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344237589254090412032012) (lf 135251071549466) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 136905775308983) (lf 9372026953419035902006))) (node (node (node (lf 9740205152083120300036) (lf 909824986230177825) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 9002857885867424759972) (lf 90169483231246) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9003002018649834291348) (lf 945863685028069444) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3293453)) (node (node (lf 14429659287) (lf 7453151213295266594824) (lf 14429659287) (lf 14429659287)) (node (lf 138001528610995) (lf 9224110708565712601108) (lf 138001528610995) (lf 138001528610995)) (node (lf 9224371956382669815962) (lf 1107996570953531442) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3342663)) (node (node (lf 125356406538405) (lf 1107983373995229192) (lf 125356406538405) (lf 125356406538405)) (node (lf 1459208065542299652) (lf 91269532319766) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 68726792233005) (lf 137455329034356) (lf 68726792233005) (lf 68726792233005)) (lf 9371765723749927010320)) (node (node (lf 11879702671) (lf 1107975677682155532) (lf 11879702671) (lf 11879702671)) (node (lf 12322848423588720623630) (lf 909811794372542490) (lf 12322848423588720623630) (lf 12322848423588720623630)) (lf 69827377979483) (lf 9298239989218691383372))) (node (node (node (lf 11611021453) (lf 17248698450) (lf 11611021453) (lf 11611021453)) (node (lf 135801968418983) (lf 9002812826777043746830) (lf 135801968418983) (lf 135801968418983)) (node (lf 1108007568553951382) (lf 16778575994) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3490073)) (node (node (lf 972878684850667656) (lf 675614718144200712) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4094074925) (lf 7231925398996240449556) (lf 4094074925) (lf 4094074925)) (node (lf 2072797) (lf 1126035158719217714) (lf 2072797) (lf 2072797)) (lf 3293523)) (node (node (lf 6789194545579406164104) (lf 9002956938666584981512) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 5973286981) (lf 9224173760060007530518) (lf 5973286981) (lf 5973286981)) (lf 140753663295664) (lf 9371864810638310735902)) (node (node (lf 7583703057) (lf 1107978976217088012) (lf 7583703057) (lf 7583703057)) (node (lf 14027448525) (lf 11141414948) (lf 14027448525) (lf 14027448525)) (lf 9298289549712696230074) (lf 765686712101060616))) (node (node (node (lf 11745353871) (lf 747674513084350472) (lf 11745353871) (lf 11745353871)) (node (lf 12416639145) (lf 16509943822) (lf 12416639145) (lf 12416639145)) (node (lf 16711885001) (lf 9224254835848416624682) (lf 16711885001) (lf 16711885001)) (lf 3260715)) (node (node (lf 12684796045) (lf 6272631650169745866760) (lf 12684796045) (lf 12684796045)) (node (lf 4228309039) (lf 909808495837659156) (lf 4228309039) (lf 4228309039)) (node (lf 14966972575) (lf 1126007667170312260) (lf 14966972575) (lf 14966972575)) (lf 3285391)) (node (node (lf 1417261) (lf 78074720927756) (lf 1417261) (lf 1417261)) (node (lf 120410416455883) (lf 747687708432039962) (lf 120410416455883) (lf 120410416455883)) (lf 68727329169461) (lf 9371864818334892130348)) (node (node (lf 102816619602099) (lf 945832894810177548) (lf 102816619602099) (lf 102816619602099)) (node (lf 133055269994707) (lf 1107993271479074852) (lf 133055269994707) (lf 133055269994707)) (lf 17114816703) (lf 17248141326)))) (node (node (node (node (lf 1368201) (lf 1360001) (lf 1368201) (lf 1368201)) (node (lf 103915996995749) (lf 7453160223793056235534) (lf 103915996995749) (lf 103915996995749)) (node (lf 134704470319301) (lf 1126035157779693604) (lf 134704470319301) (lf 134704470319301)) (lf 3293443)) (node (node (lf 116560313385109) (lf 78074452492296) (lf 116560313385109) (lf 116560313385109)) (node (lf 67623924949035) (lf 9002704743684521541652) (lf 67623924949035) (lf 67623924949035)) (node (lf 138003676356819) (lf 1126035158182346794) (lf 138003676356819) (lf 138003676356819)) (lf 3440961)) (node (node (lf 1351717) (lf 7748398197666958622728) (lf 1351717) (lf 1351717)) (node (lf 1564849) (lf 6272631657866327261206) (lf 1564849) (lf 1564849)) (node (lf 16443547813) (lf 134154512400466) (lf 16443547813) (lf 16443547813)) (lf 3219847)) (node (node (lf 846773498580123812) (lf 7231817308207136849932) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 112713566560397) (lf 765696606296424474) (lf 112713566560397) (lf 112713566560397)) (lf 1117028513516011702) (lf 8043681238323460374586))) (node (node (node (lf 11342651529) (lf 17248436274) (lf 11342651529) (lf 11342651529)) (node (lf 9002857885867424645268) (lf 11141234702) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12617996333166656897046) (lf 135253084913732) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 3293455)) (node (node (lf 1253401) (lf 9002677715489687502856) (lf 1253401) (lf 1253401)) (node (lf 138001260109995) (lf 945847191145693204) (lf 138001260109995) (lf 138001260109995)) (node (lf 6241820749) (lf 9002956961756329164850) (lf 6241820749) (lf 6241820749)) (lf 3162443)) (node (node (lf 12282306727) (lf 107761266884616) (lf 12282306727) (lf 12282306727)) (node (lf 125907840344261) (lf 7748398205363540017174) (lf 125907840344261) (lf 125907840344261)) (node (lf 16174932143) (lf 137455463252076) (lf 16174932143) (lf 16174932143)) (lf 6862900447727854010392)) (node (node (lf 11745452175) (lf 882796795825520652) (lf 11745452175) (lf 11745452175)) (node (lf 14966972619) (lf 16510042138) (lf 14966972619) (lf 14966972619)) (lf 1702429936701104186) (lf 9372026966613175435342))) (node (node (node (lf 112161729937549) (lf 2105452) (lf 112161729937549) (lf 112161729937549)) (node (lf 7010591510958326464662) (lf 1107993270002679822) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973385289) (lf 7453286339975785627690) (lf 5973385289) (lf 5973385289)) (lf 3293467)) (node (node (lf 155037179559963) (lf 747682209665859592) (lf 155037179559963) (lf 155037179559963)) (node (lf 12685107373) (lf 801722104780570644) (lf 12685107373) (lf 12685107373)) (node (lf 8523604055) (lf 9002920942854914785348) (lf 8523604055) (lf 8523604055)) (lf 3424599)) (node (node (lf 1400875) (lf 134149546344456) (lf 1400875) (lf 1400875)) (node (lf 119310502109321) (lf 9224254824853300346902) (lf 119310502109321) (lf 119310502109321)) (lf 16443662515) (lf 9371765736944066543656)) (node (node (lf 16174686383) (lf 801717706734059532) (lf 16174686383) (lf 16174686383)) (node (lf 14027432137) (lf 7231889378995314442276) (lf 14027432137) (lf 14027432137)) (lf 68727732019261) (lf 909801900177178632))) (node (node (node (lf 82209907429036952849055752) (lf 7453115184498247565320) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12416622745) (lf 1125977980356362254) (lf 12416622745) (lf 12416622745)) (node (lf 1794139) (lf 1107996570416660522) (lf 1794139) (lf 1794139)) (lf 3408175)) (node (node (lf 120958896783508) (lf 7748371176069194350600) (lf 120958896783508) (lf 120958896783508)) (node (lf 8523341855) (lf 9002956945263654748180) (lf 8523341855) (lf 8523341855)) (node (lf 1827037) (lf 115462277578826) (lf 1827037) (lf 1827037)) (lf 3482023)) (node (node (lf 59926403964965) (lf 6051198665889813790732) (lf 59926403964965) (lf 59926403964965)) (node (lf 119860593524939) (lf 7748371185964799000602) (lf 119860593524939) (lf 119860593524939)) (lf 134706483601589) (lf 9372026947921477763116)) (node (node (lf 133053122248883) (lf 16509927436) (lf 133053122248883) (lf 133053122248883)) (node (lf 48933972369477) (lf 9002920925262728740900) (lf 48933972369477) (lf 48933972369477)) (lf 9445881521099733975230) (lf 17248190484))))) (node (node (node (node (node (lf 1409359877) (lf 17248206870) (lf 1409359877) (lf 1409359877)) (node (lf 33538661834789) (lf 1108019658147921932) (lf 33538661834789) (lf 33538661834789)) (node (lf 51132995510293) (lf 1108000968060583972) (lf 51132995510293) (lf 51132995510293)) (lf 1056881)) (node (node (lf 936845489248256136) (lf 1107962483273990152) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 9150418326558640242840) (lf 6567716511551922028564) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 67626072694859) (lf 1108000968463237162) (lf 67626072694859) (lf 67626072694859)) (lf 3227955)) (node (node (lf 34636696870927) (lf 9224110701968642834440) (lf 34636696870927) (lf 34636696870927)) (node (lf 12819292335) (lf 137448886583316) (lf 12819292335) (lf 12819292335)) (node (lf 1810641) (lf 13556875338) (lf 1810641) (lf 1810641)) (lf 3309941)) (node (node (lf 59926403915789) (lf 81373255860236) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535388921925) (lf 765703206453198874) (lf 44535388921925) (lf 44535388921925)) (lf 134705544077493) (lf 9371864822732938641460))) (node (node (node (lf 1122313) (lf 17248993446) (lf 1122313) (lf 1122313)) (node (lf 101716973625493) (lf 6567734522651896659982) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704738771093) (lf 135251340083242) (lf 134704738771093) (lf 134704738771093)) (lf 3449251)) (node (node (lf 47832447049751) (lf 5534689829625983565832) (lf 47832447049751) (lf 47832447049751)) (node (lf 103916399648939) (lf 6567779561946705330196) (lf 103916399648939) (lf 103916399648939)) (node (lf 120410684874907) (lf 9002893911361545863218) (lf 120410684874907) (lf 120410684874907)) (lf 3195205)) (node (node (lf 1315079681447600132) (lf 9224137723566407106568) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 1515697) (lf 738672809508896790) (lf 1515697) (lf 1515697)) (node (lf 1925291) (lf 1108019662845542482) (lf 1925291) (lf 1925291)) (lf 3391869)) (node (node (lf 1433647) (lf 6272631652368769122316) (lf 1433647) (lf 1433647)) (node (lf 936861435992506508) (lf 97866870046746) (lf 936861435992506508) (lf 936861435992506508)) (lf 13872528070710125068344) (lf 9298086856935755857978))) (node (node (node (lf 900812294652559497) (lf 141300398391364) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 101717107957927) (lf 765690009226657806) (lf 101717107957927) (lf 101717107957927)) (node (lf 122609976631447) (lf 14094221394) (lf 122609976631447) (lf 122609976631447)) (lf 3293461)) (node (node (lf 119307280507029) (lf 747680010642571272) (lf 119307280507029) (lf 119307280507029)) (node (lf 9224227824150620029082) (lf 6567806583544469602324) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16980353243) (lf 16510238770) (lf 16980353243) (lf 16980353243)) (lf 3342667)) (node (node (lf 1333096279248805896) (lf 7748542312855034740744) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 125358554284229) (lf 7231925400095752077334) (lf 125358554284229) (lf 125358554284229)) (lf 131957100495022) (lf 9372026936926361485336)) (node (node (lf 3288719401) (lf 6567806579146423091212) (lf 3288719401) (lf 3288719401)) (node (lf 5436465229) (lf 1108019659087446042) (lf 5436465229) (lf 5436465229)) (lf 140204578857179) (lf 9372081014206750490710))) (node (node (node (lf 1215997190170869775) (lf 17248993388) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 3825655833) (lf 1107996568537612302) (lf 3825655833) (lf 3825655833)) (node (lf 14564384981) (lf 1107983376276930602) (lf 14564384981) (lf 14564384981)) (lf 3309861)) (node (node (lf 14698373275) (lf 7748326140072920563720) (lf 14698373275) (lf 14698373275)) (node (lf 16980091061) (lf 107762072190996) (lf 16980091061) (lf 16980091061)) (node (lf 14967070927) (lf 9224317900536851087428) (lf 14967070927) (lf 14967070927)) (lf 3473761)) (node (node (lf 163831125229611) (lf 1125974681821478920) (lf 163831125229611) (lf 163831125229611)) (node (lf 118761216090248) (lf 10067214358) (lf 118761216090248) (lf 118761216090248)) (lf 16846315699) (lf 9150395803058917769260)) (node (node (lf 16174686377) (lf 1107993269868462092) (lf 16174686377) (lf 16174686377)) (node (lf 1728595) (lf 9002776810074652622884) (lf 1728595) (lf 1728595)) (lf 1153060609606779068) (lf 17248124940)))) (node (node (node (node (lf 2483134469) (lf 1157522971104264218) (lf 2483134469) (lf 2483134469)) (node (lf 64324987412501) (lf 81373390077966) (lf 64324987412501) (lf 64324987412501)) (node (lf 102762974726248130400518164) (lf 16510124068) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 2105585)) (node (node (lf 1243022086067363844) (lf 5682236760618164142088) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 34638576115755) (lf 9002686729286012026900) (lf 34638576115755) (lf 34638576115755)) (node (lf 104576584825608357357961242) (lf 16510173226) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3391797)) (node (node (lf 999886538786652302) (lf 945847190340386824) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 17114325167) (lf 9224470996535902896148) (lf 17114325167) (lf 17114325167)) (node (lf 2105553) (lf 1098989367538319434) (lf 2105553) (lf 2105553)) (lf 3408249)) (node (node (lf 97318390292645) (lf 6051207673089068548108) (lf 97318390292645) (lf 97318390292645)) (node (lf 59928551710733) (lf 945847191548346394) (lf 59928551710733) (lf 59928551710733)) (lf 9150688575524852891828) (lf 9371846809433940754486))) (node (node (node (lf 40134926082057) (lf 17248370730) (lf 40134926082057) (lf 40134926082057)) (node (lf 134702859460773) (lf 7231862345302922264590) (lf 134702859460773) (lf 134702859460773)) (node (lf 9003002018649834406084) (lf 97867675828274) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3211529)) (node (node (lf 1252047979033116695) (lf 6272559592575707807752) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 138001394393259) (lf 90169885884436) (lf 138001394393259) (lf 138001394393259)) (node (lf 9224371956933029675162) (lf 111062620389426) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3342661)) (node (node (lf 125906229502117) (lf 97865662087176) (lf 125906229502117) (lf 125906229502117)) (node (lf 1613893) (lf 801732003203792918) (lf 1613893) (lf 1613893)) (node (lf 68727060930637) (lf 2015340) (lf 68727060930637) (lf 68727060930637)) (lf 3473791)) (node (node (lf 97318524510375) (lf 90169349013516) (lf 97318524510375) (lf 97318524510375)) (node (lf 1695823) (lf 107762474844186) (lf 1695823) (lf 1695823)) (lf 1153058410315055288) (lf 9372026963314640552008))) (node (node (node (lf 1207006482650996740) (lf 17248632906) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 105015642841255) (lf 7231925395697705566222) (lf 105015642841255) (lf 105015642841255)) (node (lf 9076798002144061571222) (lf 1359980) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3375385)) (node (node (lf 828746454143238280) (lf 7453160220494521352200) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4094124085) (lf 765693307761541140) (lf 4094124085) (lf 4094124085)) (node (lf 1810645) (lf 1125997771565662258) (lf 1810645) (lf 1810645)) (lf 3195219)) (node (node (lf 92919941079177) (lf 1107996568134959112) (lf 92919941079177) (lf 92919941079177)) (node (lf 712783) (lf 801723204292198422) (lf 712783) (lf 712783)) (lf 1657395039200477232) (lf 7379535385880762466334)) (node (node (lf 7583703085) (lf 93467883945996) (lf 7583703085) (lf 7583703085)) (node (lf 7583965257) (lf 801732004143317028) (lf 7583965257) (lf 7583965257)) (lf 9372081034555501134010) (lf 9372081032898448162936))) (node (node (node (lf 11745239183) (lf 5534653800828964536328) (lf 11745239183) (lf 11745239183)) (node (lf 8120639529) (lf 1108000966584188942) (lf 8120639529) (lf 8120639529)) (node (lf 14564368585) (lf 107763548586026) (lf 14564368585) (lf 14564368585)) (lf 3522857)) (node (node (lf 14832328853) (lf 1107970179855499272) (lf 14832328853) (lf 14832328853)) (node (lf 4228341815) (lf 9224254823753788719124) (lf 4228341815) (lf 4228341815)) (node (lf 17114587351) (lf 137452107808836) (lf 17114587351) (lf 17114587351)) (lf 3244397)) (node (node (lf 128654538801323) (lf 6051171644292049518604) (lf 128654538801323) (lf 128654538801323)) (node (lf 181424653697099) (lf 1098960780235997206) (lf 181424653697099) (lf 181424653697099)) (lf 68727597867093) (lf 8043618180232095678508)) (node (node (lf 168228903354419) (lf 909804097791148044) (lf 168228903354419) (lf 168228903354419)) (node (lf 185823505596499) (lf 97867541135396) (lf 185823505596499) (lf 185823505596499)) (lf 17114816759) (lf 801718802353233934)))) (node (node (node (node (lf 4630814725) (lf 909817289648668705) (lf 4630814725) (lf 4630814725)) (node (lf 101716973740197) (lf 5682272792713718054926) (lf 101716973740197) (lf 101716973740197)) (node (lf 121510330785989) (lf 1125990074984267812) (lf 121510330785989) (lf 121510330785989)) (lf 3227907)) (node (node (lf 14295441557) (lf 7231763262812585050120) (lf 14295441557) (lf 14295441557)) (node (lf 67624193450027) (lf 7231817312605183361044) (lf 67624193450027) (lf 67624193450027)) (node (lf 138003542139083) (lf 1125993373519151146) (lf 138003542139083) (lf 138003542139083)) (lf 3350935)) (node (node (lf 270367) (lf 6567806576947399835656) (lf 270367) (lf 270367)) (node (lf 96718788214909369626001440) (lf 9002704744784033169430) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1990891) (lf 9224471026222716846154) (lf 1990891) (lf 1990891)) (lf 3506553)) (node (node (lf 103915460059277) (lf 6051225687487578062860) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912724082885) (lf 1125991176643493914) (lf 114912724082885) (lf 114912724082885)) (lf 140204310192311) (lf 9372062982216054931510))) (node (node (node (lf 9740205152083657170948) (lf 909824989921361970) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 9002857885867424759956) (lf 738668411462385678) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1761367) (lf 13154697284) (lf 1761367) (lf 1761367)) (lf 3326221)) (node (node (lf 14429708439) (lf 7748299118475156291592) (lf 14429708439) (lf 14429708439)) (node (lf 105015911211163) (lf 765703206050545684) (lf 105015911211163) (lf 105015911211163)) (node (lf 6241869909) (lf 9224281861844227407922) (lf 6241869909) (lf 6241869909)) (lf 3424585)) (node (node (lf 125356406571173) (lf 9224173752363426136072) (lf 125356406571173) (lf 125356406571173)) (node (lf 1459212463588810756) (lf 135251071516694) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 1639378441600868396) (lf 16779231354) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 9298122862643030704144)) (node (node (lf 105015105904807) (lf 9224110704167666089996) (lf 105015105904807) (lf 105015105904807)) (node (lf 14027448523) (lf 115459056353306) (lf 14027448523) (lf 14027448523)) (lf 69827377979451) (lf 9372026965513663807564))) (node (node (node (lf 13758505101) (lf 115455969345569) (lf 13758505101) (lf 13758505101)) (node (lf 135801968418967) (lf 107761669537806) (lf 135801968418967) (lf 135801968418967)) (node (lf 5973401685) (lf 16510140524) (lf 5973401685) (lf 5973401685)) (lf 3195163)) (node (node (lf 972878684850651272) (lf 9002686722688942260232) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 8389107765) (lf 7453286327881157722132) (lf 8389107765) (lf 8389107765)) (node (lf 6376087639) (lf 7748542345840383574084) (lf 6376087639) (lf 6376087639)) (lf 3342675)) (node (node (lf 828759099802173604) (lf 1108000966181535752) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 4899512329) (lf 107762206408726) (lf 4899512329) (lf 4899512329)) (lf 16577896691) (lf 8043744273325080887326)) (node (node (lf 11879702701) (lf 7453286323483111211020) (lf 11879702701) (lf 11879702701)) (node (lf 14027448521) (lf 91270471843876) (lf 14027448521) (lf 14027448521)) (lf 9372076526007534436538) (lf 801715503818350600))) (node (node (node (lf 13892968591) (lf 6272523563778688778248) (lf 13892968591) (lf 13892968591)) (node (lf 12416639129) (lf 137448483930126) (lf 12416639129) (lf 12416639129)) (node (lf 14564270233) (lf 7748542331546732412970) (lf 14564270233) (lf 14564270233)) (lf 3309867)) (node (node (lf 14832279693) (lf 6567779555349635563528) (lf 14832279693) (lf 14832279693)) (node (lf 8523341879) (lf 9002920916466635718676) (lf 8523341879) (lf 8523341879)) (node (lf 17114587295) (lf 1108019661906018372) (lf 17114587295) (lf 17114587295)) (lf 3408241)) (node (node (lf 26941055131685) (lf 639588120148426764) (lf 26941055131685) (lf 26941055131685)) (node (lf 129207314784459) (lf 6272631660065350516762) (lf 129207314784459) (lf 129207314784459)) (lf 1675405039931916340) (lf 9150539918246993887276)) (node (node (lf 133603213615283) (lf 9002956940865608237068) (lf 133603213615283) (lf 133603213615283)) (node (lf 133055538430163) (lf 9224254832549881741348) (lf 133055538430163) (lf 133055538430163)) (lf 17114783967) (lf 1157559254183215118)))) (node (node (node (node (lf 1237135) (lf 2105510) (lf 1237135) (lf 1237135)) (node (lf 103915996995733) (lf 82472901722126) (lf 103915996995733) (lf 103915996995733)) (node (lf 117112149942421) (lf 801734203300790314) (lf 117112149942421) (lf 117112149942421)) (lf 3318163)) (node (node (lf 1237015) (lf 639585921125171208) (lf 1237015) (lf 1237015)) (node (lf 67623924949019) (lf 1107970180660805652) (lf 67623924949019) (lf 67623924949019)) (node (lf 122610245066907) (lf 7453367409167124955186) (lf 122610245066907) (lf 122610245066907)) (lf 3473729)) (node (node (lf 29140078370853) (lf 93467615510536) (lf 29140078370853) (lf 29140078370853)) (node (lf 2105535) (lf 6567779563046216957974) (lf 2105535) (lf 2105535)) (node (lf 15369543845) (lf 16510500946) (lf 15369543845) (lf 15369543845)) (lf 3244411)) (node (node (lf 792728653582860428) (lf 84671790792716) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 121509793849485) (lf 9002776804577094483994) (lf 121509793849485) (lf 121509793849485)) (lf 1144050661371592886) (lf 8855337977568157040698))) (node (node (node (lf 13490135177) (lf 1125997771565187105) (lf 13490135177) (lf 13490135177)) (node (lf 1499191) (lf 7231889366900686536718) (lf 1499191) (lf 1499191)) (node (lf 135804250415315) (lf 1126007670123216964) (lf 135804250415315) (lf 135804250415315)) (lf 3408145)) (node (node (lf 13745439023113) (lf 1107966881320566792) (lf 13745439023113) (lf 13745439023113)) (node (lf 138001260109979) (lf 11141283860) (lf 138001260109979) (lf 138001260109979)) (node (lf 8389369941) (lf 1108000969000108082) (lf 8389369941) (lf 8389369941)) (lf 3195211)) (node (node (lf 12282355879) (lf 882780301003620360) (lf 12282355879) (lf 12282355879)) (node (lf 125908377247941) (lf 93468555034646) (lf 125908377247941) (lf 125908377247941)) (lf 17114685615) (lf 9297969744653746339864)) (node (node (lf 12819226791) (lf 945847190608822284) (lf 12819226791) (lf 12819226791)) (node (lf 122609439694991) (lf 137449289236506) (lf 122609439694991) (lf 122609439694991)) (lf 1702428837122097210) (lf 9372081009808703979598))) (node (node (node (lf 1171471) (lf 17248977012) (lf 1171471) (lf 1171471)) (node (lf 9076653869361651925142) (lf 9224254820455253835790) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120901717) (lf 7748434245155675324458) (lf 8120901717) (lf 8120901717)) (lf 3326235)) (node (node (lf 155037179789339) (lf 6272586614173472079880) (lf 155037179789339) (lf 155037179789339)) (node (lf 1548475) (lf 9002812830075578630164) (lf 1548475) (lf 1548475)) (node (lf 6376054815) (lf 115461874925636) (lf 6376054815) (lf 6376054815)) (lf 3391835)) (node (node (lf 32438747504683) (lf 16509894664) (lf 32438747504683) (lf 32438747504683)) (node (lf 118761216090308) (lf 111060741341206) (lf 118761216090308) (lf 118761216090308)) (lf 16846348531) (lf 9371864816135868874792)) (node (node (lf 11879686313) (lf 9002812825677532119052) (lf 11879686313) (lf 11879686313)) (node (lf 16174948557) (lf 7453250307880231714852) (lf 16174948557) (lf 16174948557)) (lf 114852675792889672658288700) (lf 17248092168))) (node (node (node (lf 97316511015053) (lf 7748263089678137262088) (lf 97316511015053) (lf 97316511015053)) (node (lf 16711622837) (lf 1108019658282139662) (lf 16711622837) (lf 16711622837)) (node (lf 51133398278171) (lf 9224281857446180896810) (lf 51133398278171) (lf 51133398278171)) (lf 3457327)) (node (node (lf 120958896783500) (lf 90169080578056) (lf 120958896783500) (lf 120958896783500)) (node (lf 12819325111) (lf 9224317874148572020756) (lf 12819325111) (lf 12819325111)) (node (lf 1827033) (lf 945866979670638666) (lf 1827033) (lf 1827033)) (lf 3539313)) (node (node (lf 59927477723179) (lf 747678911399362572) (lf 59927477723179) (lf 59927477723179)) (node (lf 128656686547147) (lf 90170288537626) (lf 128656686547147) (lf 128656686547147)) (lf 136905641205941) (lf 9298276000423524368428)) (node (node (lf 133053390684339) (lf 137448349712396) (lf 133053390684339) (lf 133053390684339)) (node (lf 64327135158341) (lf 1107996570014007332) (lf 64327135158341) (lf 64327135158341)) (lf 2105473) (lf 1157509776696098838))))) (node (node (node (node (node (lf 2483101701) (lf 1157559254720086038) (lf 2483101701) (lf 2483101701)) (node (lf 64325524299827) (lf 6051198666989325418510) (lf 64325524299827) (lf 64325524299827)) (node (lf 64327672045589) (lf 9224317882944665042980) (lf 64327672045589) (lf 64327672045589)) (lf 2105599)) (node (node (lf 936845489248239752) (lf 9224002615577585745928) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1531963) (lf 7231799298206673846292) (lf 1531963) (lf 1531963)) (node (lf 50033349713947) (lf 9224317886243199926314) (lf 50033349713947) (lf 50033349713947)) (lf 3277107)) (node (node (lf 52228882882575) (lf 765703205245239304) (lf 52228882882575) (lf 52228882882575)) (node (lf 12819292319) (lf 1098959680724369428) (lf 12819292319) (lf 12819292319)) (node (lf 2105565) (lf 134153975529546) (lf 2105565) (lf 2105565)) (lf 3342709)) (node (node (lf 90671650296583557193433100) (lf 666609717912698892) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 51132458688581) (lf 801732003472228378) (lf 51132458688581) (lf 51132458688581)) (lf 9298276040563618513108) (lf 9298086853637220974644))) (node (node (node (lf 22541666230281) (lf 1157522972178006058) (lf 22541666230281) (lf 22541666230281)) (node (lf 134702591025317) (lf 84671925010446) (lf 134702591025317) (lf 134702591025317)) (node (lf 134705007206597) (lf 1125993376472055850) (lf 134705007206597) (lf 134705007206597)) (lf 3482023)) (node (node (lf 1252030385236410391) (lf 5682263782215928414216) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 103916399648923) (lf 7231862348601457147924) (lf 103916399648923) (lf 103916399648923)) (node (lf 138003407855771) (lf 1107993272418598962) (lf 138003407855771) (lf 138003407855771)) (lf 3227973)) (node (node (lf 99517413531813) (lf 7231925392399170682888) (lf 99517413531813) (lf 99517413531813)) (node (lf 2105529) (lf 9002749780780306956310) (lf 2105529) (lf 2105529)) (node (lf 16846250187) (lf 9224471030620763357266) (lf 16846250187) (lf 16846250187)) (lf 3416479)) (node (node (lf 26941189349391) (lf 7231862344203410636812) (lf 26941189349391) (lf 26941189349391)) (node (lf 990906280989769868) (lf 801725403315453978) (lf 990906280989769868) (lf 990906280989769868)) (lf 136905775554777) (lf 9298122885732774887482))) (node (node (node (lf 1155085) (lf 1157559257807093828) (lf 1155085) (lf 1155085)) (node (lf 135802102669491) (lf 9002776797980024717326) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804116164759) (lf 115459861872722) (lf 135804116164759) (lf 135804116164759)) (lf 3326229)) (node (node (lf 101715094446217) (lf 6272568599774962565128) (lf 101715094446217) (lf 101715094446217)) (node (lf 9224227824150619963546) (lf 7231889370199221420052) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1810651) (lf 137450899849266) (lf 1810651) (lf 1810651)) (lf 3391821)) (node (node (lf 10920724719606218129416) (lf 111059801817096) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 125358554316997) (lf 7453286328980669349910) (lf 125358554316997) (lf 125358554316997)) (lf 139654084542638) (lf 9372080980121890029592)) (node (node (lf 3288719377) (lf 7231889365801174908940) (lf 3288719377) (lf 3288719377)) (node (lf 5436465169) (lf 9224470999834437779482) (lf 5436465169) (lf 5436465169)) (lf 140204578857147) (lf 9372026973210245202010))) (node (node (node (lf 1216014782356914191) (lf 141303754948724) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 8120639543) (lf 115458251046926) (lf 8120639543) (lf 8120639543)) (node (lf 14564384969) (lf 9224173771055123808298) (lf 14564384969) (lf 14564384969)) (lf 3326245)) (node (node (lf 120409073901723) (lf 84671522357256) (lf 120409073901723) (lf 120409073901723)) (node (lf 1548461) (lf 882786898073387028) (lf 1548461) (lf 1548461)) (node (lf 17114587355) (lf 13154222148) (lf 17114587355) (lf 17114587355)) (lf 3514795)) (node (node (lf 102816082665643) (lf 1108019657879486472) (lf 102816082665643) (lf 102816082665643)) (node (lf 972891882211803272) (lf 134150485868566) (lf 972891882211803272) (lf 972891882211803272)) (lf 16309182643) (lf 9297969755648862617644)) (node (node (lf 16174686353) (lf 9224254819355742208012) (lf 16174686353) (lf 16174686353)) (node (lf 50033618231379) (lf 1107978977827700772) (lf 50033618231379) (lf 50033618231379)) (lf 1153060609204125884) (lf 141296640294924)))) (node (node (node (node (lf 4630618117) (lf 17248239642) (lf 4630618117) (lf 4630618117)) (node (lf 64325524299813) (lf 666610817424326670) (lf 64325524299813) (lf 64325524299813)) (node (lf 119311307530437) (lf 137449960325156) (lf 119311307530437) (lf 119311307530437)) (lf 3162371)) (node (node (lf 10182981059645284720644) (lf 6051171642093026263048) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 34638576115739) (lf 1107967981637517332) (lf 34638576115739) (lf 34638576115739)) (node (lf 121510733439179) (lf 137450362978346) (lf 121510733439179) (lf 121510733439179)) (lf 3359031)) (node (node (lf 999903581552459926) (lf 11141185544) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 17114325151) (lf 6051225692985136201750) (lf 17114325151) (lf 17114325151)) (node (lf 1153043565163249872) (lf 135253487091786) (lf 1153043565163249872) (lf 1153043565163249872)) (lf 3424633)) (node (node (lf 97318390292621) (lf 747680010911006732) (lf 97318390292621) (lf 97318390292621)) (node (lf 59928820162629) (lf 11141333018) (lf 59928820162629) (lf 59928820162629)) (lf 9298262528114529304756) (lf 9371864823832450269238))) (node (node (node (lf 9740061028098951421956) (lf 141303754342442) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 134702322458773) (lf 7453223274187839537166) (lf 134702322458773) (lf 134702322458773)) (node (lf 8117540287063797563540) (lf 135251876954162) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3178765)) (node (node (lf 10671562903) (lf 6567707497755597504520) (lf 10671562903) (lf 10671562903)) (node (lf 105015911276715) (lf 738671709997269012) (lf 105015911276715) (lf 105015911276715)) (node (lf 9224371956933029609626) (lf 909824988512075826) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3211591)) (node (node (lf 98967590600869) (lf 801715507710803976) (lf 98967590600869) (lf 98967590600869)) (node (lf 46734412161093) (lf 882796796496609302) (lf 46734412161093) (lf 46734412161093)) (node (lf 68727060930605) (lf 16778215532) (lf 68727060930605) (lf 68727060930605)) (lf 3539327)) (node (node (lf 11879702699) (lf 738667311950757900) (lf 11879702699) (lf 11879702699)) (node (lf 6375989323) (lf 9224254827052323602458) (lf 6375989323) (lf 6375989323)) (lf 1153058410180837560) (lf 9372081006510169096264))) (node (node (node (lf 9887797121270329483268) (lf 141300801044554) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 105015642841239) (lf 97866064740366) (lf 105015642841239) (lf 105015642841239)) (node (lf 1108004270019068054) (lf 16375922804) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3408153)) (node (node (lf 972861642219094152) (lf 7748308125674411048968) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4094124077) (lf 9002776801278559600660) (lf 4094124077) (lf 4094124077)) (node (lf 16980353229) (lf 1108019660698058802) (lf 16980353229) (lf 16980353229)) (lf 3227987)) (node (node (lf 97318121808009) (lf 115457848393736) (lf 97318121808009) (lf 97318121808009)) (node (lf 179226167328840) (lf 9002812831175090257942) (lf 179226167328840) (lf 179226167328840)) (lf 13577380161132188794928) (lf 9297996769550045495326)) (node (node (lf 3288670225) (lf 765688909715030028) (lf 3288670225) (lf 3288670225)) (node (lf 5436416017) (lf 882796797436133412) (lf 5436416017) (lf 5436416017)) (lf 9372081034555501002938) (lf 91268592181256))) (node (node (node (lf 13892722831) (lf 5682227753418909384712) (lf 13892722831) (lf 13892722831)) (node (lf 8120639513) (lf 9530343438) (lf 8120639513) (lf 8120639513)) (node (lf 16711885013) (lf 9002893906963499352106) (lf 16711885013) (lf 16711885013)) (lf 3162411)) (node (node (lf 12684845197) (lf 9224065665972369047560) (lf 12684845197) (lf 12684845197)) (node (lf 4228341807) (lf 7748542319452104507412) (lf 4228341807) (lf 4228341807)) (node (lf 14967038111) (lf 1098986069003436100) (lf 14967038111) (lf 14967038111)) (lf 3309933)) (node (node (lf 128655344107691) (lf 6272532573176966791180) (lf 128655344107691) (lf 128655344107691)) (node (lf 181425459003467) (lf 135249997430806) (lf 181425459003467) (lf 181425459003467)) (lf 68727597867061) (lf 8855274919476792344620)) (node (node (lf 168229171789875) (lf 9002920912068589207564) (lf 168229171789875) (lf 168229171789875)) (node (lf 120410953392339) (lf 7453367401470543560740) (lf 120410953392339) (lf 120410953392339)) (lf 140204578889919) (lf 801718807654973454)))) (node (node (node (node (lf 1171593) (lf 17248321572) (lf 1171593) (lf 1171593)) (node (lf 101716973740181) (lf 6051207674188580175886) (lf 101716973740181) (lf 101716973740181)) (node (lf 134705007206611) (lf 1108019659758534692) (lf 134705007206611) (lf 134705007206611)) (lf 3260675)) (node (node (lf 117110136316053) (lf 7453124191697502322696) (lf 117110136316053) (lf 117110136316053)) (node (lf 67624193450011) (lf 84672327663636) (lf 67624193450011) (lf 67624193450011)) (node (lf 121510733373595) (lf 1108019660161187882) (lf 121510733373595) (lf 121510733373595)) (lf 3375425)) (node (node (lf 270361) (lf 7231889363602151653384) (lf 270361) (lf 270361)) (node (lf 1564861) (lf 9224065673668950442006) (lf 1564861) (lf 1564861)) (node (lf 16242262244) (lf 1126035160329830474) (lf 16242262244) (lf 16242262244)) (lf 3539321)) (node (node (lf 97318390243469) (lf 747682209934295052) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724082829) (lf 7231889373497756303386) (lf 114912724082829) (lf 114912724082829)) (lf 1144050661371822294) (lf 9372080996614564446262))) (node (node (node (lf 10268844169) (lf 945853783786012705) (lf 10268844169) (lf 10268844169)) (node (lf 9002839869819446395028) (lf 9002749776382260445198) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5973401683) (lf 107763280478276) (lf 5973401683) (lf 5973401683)) (lf 3211535)) (node (node (lf 118209782210711) (lf 81372987424776) (lf 118209782210711) (lf 118209782210711)) (node (lf 138001528610987) (lf 801732003069575188) (lf 138001528610987) (lf 138001528610987)) (node (lf 6241869901) (lf 115460666966066) (lf 6241869901) (lf 6241869901)) (lf 3457353)) (node (node (lf 100617059377319) (lf 7453367386077380771848) (lf 100617059377319) (lf 100617059377319)) (node (lf 1459212463857246212) (lf 6567806584643981230102) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 1639371844329504812) (lf 135256305729644) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 9372026932528314974224)) (node (node (lf 11745452199) (lf 765703205513674764) (lf 11745452199) (lf 11745452199)) (node (lf 114912858300559) (lf 10335649818) (lf 114912858300559) (lf 114912858300559)) (lf 68727731871803) (lf 9372062994310682837068))) (node (node (node (lf 112711552868493) (lf 115457378844754) (lf 112711552868493) (lf 112711552868493)) (node (lf 135802505322663) (lf 882783599538503694) (lf 135802505322663) (lf 135802505322663)) (node (lf 8120901719) (lf 135256306139252) (lf 8120901719) (lf 8120901719)) (lf 3244315)) (node (node (lf 1269787) (lf 9224047651573859532808) (lf 1269787) (lf 1269787)) (node (lf 8389107757) (lf 7748434233061047418900) (lf 8389107757) (lf 8389107757)) (node (lf 6376087631) (lf 111063828348996) (lf 6376087631) (lf 6376087631)) (lf 3391829)) (node (node (lf 828759099802173576) (lf 9224317867551502254088) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 12101460473106039078920) (lf 882787997585014806) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 16846332147) (lf 9372026940224896368670)) (node (node (lf 11879702697) (lf 7748434228663000907788) (lf 11879702697) (lf 11879702697)) (node (lf 16174948559) (lf 1098969579550310436) (lf 16174948559) (lf 16174948559)) (lf 2072701) (lf 801715509120090120))) (node (node (node (lf 927837191354318991) (lf 6567671468958578475016) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 16711622839) (lf 1098956382189486094) (lf 16711622839) (lf 16711622839)) (node (lf 16711884953) (lf 111062083518506) (lf 16711884953) (lf 16711884953)) (lf 3326251)) (node (node (lf 14832607373) (lf 7231862342004387381256) (lf 14832607373) (lf 14832607373)) (node (lf 4228243487) (lf 115458653700116) (lf 4228243487) (lf 4228243487)) (node (lf 761937) (lf 9224471022924181962820) (lf 761937) (lf 761937)) (lf 3441009)) (node (node (lf 33538124898341) (lf 9002650696090946486284) (lf 33538124898341) (lf 33538124898341)) (node (lf 129207314800843) (lf 6567779565245240213530) (lf 129207314800843) (lf 129207314800843)) (lf 1675407238955171892) (lf 9298113870836938735660)) (node (node (lf 133603213631667) (lf 9396125708) (lf 133603213631667) (lf 133603213631667)) (node (lf 133055538446547) (lf 111061680865316) (lf 133055538446547) (lf 133055538446547)) (lf 17114783935) (lf 135249459945486)))) (node (node (node (node (lf 1368207) (lf 11140956193) (lf 1368207) (lf 1368207)) (node (lf 99517816152213) (lf 675618016679084046) (lf 99517816152213) (lf 99517816152213)) (node (lf 134704470319253) (lf 882798996593606698) (lf 134704470319253) (lf 134704470319253)) (lf 3326211)) (node (node (lf 30238650343447) (lf 9002650693891923230728) (lf 30238650343447) (lf 30238650343447)) (node (lf 67623924883483) (lf 9224065672569438814228) (lf 67623924883483) (lf 67623924883483)) (node (lf 138003676356811) (lf 7748515314347014651954) (lf 138003676356811) (lf 138003676356811)) (lf 3522881)) (node (node (lf 1315079681447624741) (lf 765686710691774472) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1548473) (lf 7231862349700968775702) (lf 1548473) (lf 1548473)) (node (lf 134155788124324) (lf 137453047332946) (lf 134155788124324) (lf 134155788124324)) (lf 3277179)) (node (node (lf 846773498580123788) (lf 693631315676971020) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 114912724033677) (lf 1107978977156612122) (lf 114912724033677) (lf 114912724033677)) (lf 1144050111280234678) (lf 9298059835337991585850))) (node (node (node (lf 13490266249) (lf 1157562555134066738) (lf 13490266249) (lf 13490266249)) (node (lf 31339772796951) (lf 7453250295785603809294) (lf 31339772796951) (lf 31339772796951)) (node (lf 119311441748119) (lf 945866983562952778) (lf 119311441748119) (lf 119311441748119)) (lf 3440913)) (node (node (lf 84628054252200188107210772) (lf 9224038644374604775432) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 138001260044443) (lf 91269398102036) (lf 138001260044443) (lf 138001260044443)) (node (lf 8389369933) (lf 9224317890641246437426) (lf 8389369933) (lf 8389369933)) (lf 3244363)) (node (node (lf 100067236446375) (lf 9002893888271801679880) (lf 100067236446375) (lf 100067236446375)) (node (lf 1026937276964864197) (lf 765694407273168918) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 17114456239) (lf 9371765728147973521432)) (node (node (lf 7010555477762724118670) (lf 11141218316) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 13893197967) (lf 1098962979259252762) (lf 13893197967) (lf 13893197967)) (lf 1702429936633724986) (lf 9372026969911710318676))) (node (node (node (lf 25840603766799) (lf 2105590) (lf 25840603766799) (lf 25840603766799)) (node (lf 9076653869361651826838) (lf 111060204470286) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973385241) (lf 97867943788586) (lf 5973385241) (lf 5973385241)) (lf 3359007)) (node (node (lf 1270064576834289691) (lf 6567734519353361776648) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 16980091067) (lf 1107983374800535572) (lf 16980091067) (lf 16980091067)) (node (lf 8523604047) (lf 945863681135755332) (lf 8523604047) (lf 8523604047)) (lf 3318163)) (node (node (lf 1342104577880981547) (lf 137448081276936) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 972891882211803272) (lf 909809595349286934) (lf 972891882211803272) (lf 972891882211803272)) (lf 16577880275) (lf 9372026945722454507560)) (node (node (lf 11879686289) (lf 7453367388276404027404) (lf 11879686289) (lf 11879686289)) (node (lf 14027432081) (lf 7748398213060121411620) (lf 14027432081) (lf 14027432081)) (lf 114852675792886373586534460) (lf 1157559253780561928))) (node (node (node (lf 114908697059469) (lf 76974940848136) (lf 114908697059469) (lf 114908697059469)) (node (lf 12416524441) (lf 9224470993237368012814) (lf 12416524441) (lf 12416524441)) (node (lf 52232909905995) (lf 115460130095146) (lf 52232909905995) (lf 52232909905995)) (lf 3522863)) (node (node (lf 120958896734348) (lf 738665112927502344) (lf 120958896734348) (lf 120958896734348)) (node (lf 12819325103) (lf 9932996628) (lf 12819325103) (lf 12819325103)) (node (lf 1827025) (lf 9002956974950468698186) (lf 1827025) (lf 1827025)) (lf 3178869)) (node (node (lf 59926403964941) (lf 6272559594774731063308) (lf 59926403964941) (lf 59926403964941)) (node (lf 128657491853515) (lf 738675008532152346) (lf 128657491853515) (lf 128657491853515)) (lf 136905641074869) (lf 9372080991117006307372)) (node (node (lf 133053390700723) (lf 1098955282677858316) (lf 133053390700723) (lf 133053390700723)) (node (lf 46734814781461) (lf 9224281854147646013476) (lf 46734814781461) (lf 46734814781461)) (lf 1056895) (lf 738672804677034006))))))
set_option maxRecDepth 524288 in
private def p26758 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcdc10986a30d1a184431186cb0e1a0fa422b85a48af715644298607045e1fec2bd833b0f620ffc42045918c16181c3db86090f720c9c191856b0ade15b43c2875b0f61162e31386f888bb16941ab87130df61ada0a9c5910a26162a0a3c01f06520c9c00b81568083183430586090c0e17f428585070f2e1e4c3ca80410f1a0f34230845d02a638c439f811704de051c3b481cd0a5e153c37b86250ca21ad437a80c30d720d5a37ac6f5008e181c718873f00821e342868329004a00a404387328deb181c306879300821e341e6860b0f2a18243cb81470ed214bc2fe81cd0a9e1bd4311867902a6218c2b7878305ae117419383230316046c3adc0990475051e303860d0f2618243cb81471c691ae619680890865051e02c8e2d0c0e182c3ca86090f2e1e3c2b787831c621cfc137860d0f2601043c68461079a1434283832906460eac0d1832d0236049c1ab875b0d7207440a3866d8c5219b23c7c6070c161e54718873f04de054c306879300821e3423083cd0c121e5c2fe850d0a0e218c2d2852d0e261e3c31386b71c5a0d5c3c8832d075538b63038e310e7e01043c68025005238b43994e3188ba025470f48458a5e216a3c8c0470c0e18343c9860b0f2a01043c68461079a17f413785a50e1e189408b863f00a61ccc0e9807a82a7181c30687930c121e5c286850710b614bc29687690f1e054c303860d0f2618243cb885b0a5a1e3c297876908ba10ac02c866b8a0e0c8c07f445d8c0e182c3ca80410c121e5c3c8856d08ba0d1428c885c88bb181c3c885070a1a181c30487970c1a1e4c020878d08ba1e3c1d5885b0a5e01643b4445d8a5a0cbc422433b8a320d1a020c041004a01be286850b06c901b6036806f0a8d046600483328083181c30687930c121e5c286850710b614bc29687690f1e04640208e3702a701641d541198c0e18343c986090f2e14bc3b4860b0f2a142c193826d04de09ac71c875b0e7e1e0c0a9802101a501063ee86070c161e543c8845d0c121e5c2b685fd0b4a1c4c313866b0e1e189431f860d0f26216c296878f0a5e1da4286850706520c8c02081190756068c19d811b10ba051c2c881270eb5046602380570e6604647184e3984da09bc3ad80430e7d01060e881d30eb601043994e378c0e18343c986090f2e0ce471ac78f1c6714b442d4e3187a201ea717c7270e4938b6286832900ae021a715c40b0dae1c32714c015066e389e356866702491aae36f86aa9c4b156428b4e238a2a14443058609045e1622710c56703fd387e285832701a2006406a4e1d8aca0af40ff4d558a36156c6aa4e1b87da1b4600086d10de6185a315c7190c5535161088d449c3312141f54e178a4a150270ac60d0c0e14442a04e1385e6098418a415383ba049c0a94e11862a168c6f6869a9be314043038df09c1f0c7428081109c1b15840ff4e0b81d203ea370c4f90dc21032700c4c71c0138260eb813702ad381e215809a9c0b14740994e0383aa067a700c4e50a1d37fe23684309bef0f542728dff1bee143c1b9846d068d37663068dd88aa718342a94dff8982130c1a34dfd8d320c526fdc4fd06c937e60cc81349bef0f541e04df586e60f026f9c3f107e6158c2574df18782148c2a14def8ac207f26f1c29b03e11ba631486e885eb0bd46f14ded8c4a1c3a6f5c7270cf137a6268805901f91b8637086d78e4e1b5a6f3c48b0c31379627e83c09bc70984394c3150bd61a5c39587288cab1954324c71b0c9137861f58ddf81be1b3c32bc7090cad377614e8c589bb70a7c39d4dd987c2154a6ebc2b702e1375628e81349ba70b6c0fe4dd181a6142c1954dcf8aba145a6e6c4cf0bcd372e2f985429b93069409f4dc785fa0b026e2c225029604ca6e1c6f30ce5354e1b68d5302c5370623a80d29b7f0c040854dbd86de36ee35f86ce9b73037c2de865b1b6f1b7c3904db58a52145a6d1c55d1b4536ce29585169b6314746d7c5250a2d36b638486389b5714ac1c04da98aca3682349c72b0d25369e29183809b4b149415d81709b4714746d0c5210a2d367e2af8d949b3b18341ee81e10aa5366e2f6859e9b3317b429085409b2f365c29a45eb8bfe17aa6cbc6050a9a0c5437c86fb0d3936166c286ba9b2b10741fa4d938abe0fda30cc0df0cb218646c8c6c106e1363e39386f49b1b1b3c38ec7090e39362e28d85169b13158428b46d38ac207ea30ec3eb0da615dc30e87048dd71c643754d878cde361630886eb0a71360e11781348c971bcc32546b18dbe1ac26aecd5d06e136066be81648c2b18540004d7f9ab6195a310c6210ced35f633a861b8002187430d4d7b86e235e66a981648c6f1c6c31b4d778ac6145a357c6af0e361b3235fc7090d7d35d600a81248ccf18843334d7387360d1a6b8c6610cdd35be6a586ca9adb002c0284d478002351c09246418e3219023f3c6df0da5012602487e69ad71bcc3684d6987da07c436986df0d11359e34086618e3219826b2c20b03dd18be38c862e9ac7182c304841f0b0d358637986869abf0dbc6aec0010d7e356e38486149ab300e40424d57802a04826aac60b0c1208842c44d538cea354636f86c29a9f0e241b74d4d8d76352e38c86a29a93048c0008d478cc21c643074d45802204926a1c71b0d5d19c638486709a83165c12a844a9a7f183430381b70a8534f61e681d10a99) (q (ReplayFast.packedGroup 6 0x11c30487cb02b6064c3bd82d70396061c03d86790e4e18f2082c60d0c0e14346f8854681830154306850d06520c9c0a38157027237c402a86070c1a151c306860706520c7409c8e17037d0156346805500de0b4202ac6070c1a1cdc3af81cf0d1a1d1401380550c161f241378463022e011c30487cb0bfa142c2838501064e0c8c18e80170032006c02281130eae041403d863f0c4a194438780c10142027c3e180410b42112c12d856d0ade1efc3c483ef03e6382a082c6070c1a1434285850107960f1c0c587bb07820e6c1ae40558c0e182c30687c90d1a1d141378463008e18243e583230112015418982d70ef603ac6f4805303161cdc1e5839280ab0224303860b0c1a1f24346874504de118c02386090f96041427b84bf0316016402a877b0e6e072c1c9c3930052009c3d686110ebd0e4e08b80c300f61944388863e820b1a34082835f802e007c286850b06520c9c0ab836505a104161af86070c1a1a343a2850d0a16141c280831d02261d5c082839301421f0c1e0844b08a21eec2af84d90bba0fbc20e87c70746062c1b5884f0fe20a8403080530e6d177630486070c1a1f2c30587c90f7e15b4075881102061fd226cc50d0a0e097c6b1851907450e4e04486070c1618343e4868d0e8a09bc23181170c121f2c2fe85070a02200405f86910c9e15ac31187250bba16c407584af0ffa122c3e341058c0e1834280835f063a044c3ab80890c161f24346874504de118c08b85fd0d6a0e4c3e180a10fd602fc32886250d3603ac02c80550ffa1dec39b810503960c521c9c6070c1a1404044860b0f921a343a2826f08c617f4285844b07ca0e4c2b5841f0b4238ac3df43938a02142c303860d0d1a1d1418e81130eae1144225855f0112182c3e48463022e18243e585fd0a1a1a4404f804107260fd46d38df1027a008c01285db0ade136235ac6070c1a140418e81130eae1a343a2825f0d2202843e183930a460dfa348c6070c1618343e486090f96201c270c56d0ade1efc26cc0990f110e4e303860d0a020c7408987570c121f2c30587c90a16112c1f784a50f7e15b440887f50206201a1afc0890c0e182c30687c90d1a1d141378463022e011c2fe850d0a16140404e8019003a02fc32786510c46189436386e301d6383c3ab869109f2136427087c70f760f041b9836903160e4c196835f05e21eb2348c6070c1a143419480850e6e142c28083c7079e0f2c3dd87ad03160f041cd835e8d1b025434646298e2e090c31486908d1f1cac34740958c12181c30687cb0c161f2470f809501261efc2b686b48d1b0ca41938323063a1a346e846b58c0e182c05880b30b3a219a346c60d0c0e142c19380d1015e005c3ab88050fe6040c075880e8cbf201c30686070a16140442c844b08721f0a2edc26f0b42030c38a86e70ca516961b28344815f142c2808327063a02bc0698017022516462af83f486771cac32f42a18c1a182430382a106761f2a2a7c60b0c12156c111858886cf146c099425f84d6097c0498531031618342868329064e0d9c0ac81570272388c28d801f0a2e37c42aa837d10ca21241c4885086cf143428583671c660b42049c60b0c12025404981528a631824303850d0a160d7c17887ae84bf182c3038327063a006c00c85310a26153c30586090c0e142c2808327063a088c0fd815304be107c2bdc44b0b2d153e12d8599104914c600d85310aaa2092298c60b0c12162404c858688af18243038501063a044c3ac860b0f9a17f4286850b06ba1fcc42088050f5e041c1a984f90b4a37b4371433b8a621dfa150c60d0c0e0a82015c02b0fb90bc63ee835510810b4630686070e8a1d7c3d6802d0fb90a8629685330ef509ae215833a84630fbc074418b8af6181c3fd8e1f0e8608c4402818b017a005c3ee4231804220720c5c6070c121ee41918329031609ac0cd857b0462182c3db854f0eba115c40782b90f460b4470f874308c607a4136815b0bfa140418e81130ea6164417885a505421a4c385445781ae115a2bdc18b04d60c8c19481a301d6115e40e8607101e140418e8021003e201408787f302061d4a118c6071076062c40b832706461fec11884568a9f062c19483270a5f056400d815488af08243c2426b8c0e18243dc860d04d61ed20c5c6070c121ee430687b5031609ae42287728317115c0c9826b1aaa062c41d882d0c0e0c8c18e886105860a6c3d1418b84d6062c2bd812d1b4109ae0c5812d0c0e18243dc885d10b6176443085210bb6145a109c6070c1a150a0c5c60b0c0e1edc0c586090f721e14099856f0a3621720c5c457008e046c303860b0f6e18243dc860d0f6a17f430887ab08c20f340c58773024e04a43c283430ade0b5413585a50e1a188c3468213011221740e6c60b0c12142c283858902a61564217418b839a14bc16b818b0a9e363c33c46a3803a0212313c5251a7d1846286850b007e0d9222bc60b0c0e1edc30487b90c1a1ed442d852f0ee6115c28d812d10ba15bc3c2445786460ca4303860d0f6a18243dc885b0a5e1dcc0cf845710ba17644308db50bb7157442f445786460ca4303860d0f6a18243dc885b0a5e1dcc0cf85250a2e15ac30386090f72216c3f2811b0c161edc28383230aae1564430857b0bb61e140a98457085603fa22bc3f904d6214c2fe850b0a0e10bc4208089001e) (ReplayFast.packedGroup 6 0x18d22f2c6df0cb5178e36f86448bc31b7c31945df8df61b222eec6fb0cf9176e38886da8b731c4436c45b58e4e1b722d7c6f30e0516b637986588b4b1bcc32145a18e121bb22c3c7090c61160638d862c8af71c6437f44f98dca13e22bcc6e309f10c5634e83148003183c000454f8c3e00022a6c6130001042608a810886c7149c1b140af89ca02ba298c6091b9913de3028d3c89c318242f344d98c1616ba25fc60b0b5912f630385fa88c318242f2445d8c12178a22cc6090bc1115e1738de8889b051418a869b0e2219a2224c5d70ba5101e18a84f90dd21a7a151c31505461a4c34b44058d2e0c521e8cdc30d0d0f3e2cc82590af50c9e30586070a16140419343cd8b7e0f2e6db86c2878f185c000402b8c12181c015406980f201a21c9c47b06fd0d8e3048607095215742e543618416047a1afc62710390d5e36f863a864f15846a0859884b7040c12d42d5894a0e02168c6090c0e128c2e5426d8de61c7a12fc7230b7d096e24487548463122c1b841d38b7e36341f641cd8cee16fc34a872282ab16e42db8028828f1db42da87788253040c03580011ab618e2083c5790b02145a041c1df010500ee01d80d2817f0d842848362815f0f4c6fa40a387b6130c287409f8c0a1532037c56107ed018627d84ff074d014e23384eb07aa143a01fc2d50c02070c2998e1305a200fa020c459014202fa01fc601097a15cc2ef4037800235fc06c402d8ab2107c1fa402b8aba1732014c0290c12181c286850b06520c9c00b801f003a1f741b2815701a61ebc3b0802d0e8d00a601486090c0e182c3e680270bfa140418e803f0f5e0f34230802b004a0064089875910ba1fcc402810700821d1c01b803b0e721d840e9826d00a5010608a86090c0e182c3e68461004e0f3401485fd0a16141c13785a30e1e1c4c38a87110df61b9c37186b70ca613e41ab80c3080e0cb404484330f8100ae30486070a1a14043f9802b109a0f041d887bc8057181c304850d0652021439c803f0f5e1fcc3ee802b05e201e428e834307361f9201fc06f004e181c30480410e720f440e9860b0f9a17f401f803d0ec21d1c136846300a7153437c86fb0e26168a020c50d06523562014c3230082141c07d80530ad61824303860b0f9a009c2fe8501064e0c7470f8747022e09bc01480250036006400b81130eb2028c3d783cd00c21fec402832d0142027c0e68457015e1f143cb840504b61f040f98230814700a400c86090c0e1434285850106ba051c22580a28053181c304850d0a1600a41b287ae8053181c30480411c3e1d1c298832d0c161f34137856b004e17f4286832900c21fec01480bd0e721a8c4024061879a118422e40538082182430385110a3604a412f81550efe182430385070646014c02c80fb0e7201840c3c4a506fd05563038609030e16143c5851b06520c9c1c9801b02aa0d7a1c9c6090c0e0ca4193815906bf0d7c3b041878c12181c0c387c086bf047440b425f808219aa0c3c6090c0e182c3e680411c3e1d1c13781170a3215ac013850d0a160d743d782f1079a006400b87fb1082101422b41298a320104057c6090c0e142c283842f0f821fec42083ff10a5028e429880508721f1203dc42b0689010630486070a1a142c020851906ba1ebc03d82f0808302bc0518607014a04a4305850b0a02153c6b1857b008102be05186090c0e02942868329015d04a630486070a1a0ca42ac855b0aaa0104057c01d0032021412f40418a02142c22486090c0e0c9c18e80408147182c304835f0252153c0c381530b0e08bc2ac85550c12181c2858501064e0c7422483930083010412e87590f2e02bc05143938c12181c2868329003a0064041825f80561ce20c3c35f04be1434283818686bf016412f40618c12181c2868501063a00ac00c80170782044c3de875900c21fca015c6090c0e14342858329064e05641b2876100561eba189c17b102d029628d8d8280831824303850b0a020c9c18e844d04ba1f1402080a51011051e28c814685af155428b40a38f8a1d1c051880885a338bc34c42a18a32145a094c3290646146c0d14095812a04a414e829f104d04a64188299107d0256405881305362032049c29d1ad1015614f8162809318343038540804f181c305860d0f920c8c02a850701fe0224150804901261d1408b8027004a17f423185da8093009c150801b1045009e1508055004e01243f44027804e0154191850701fe1824305850d012a061c0a940958646015428380ff0132009c286850b075614642d240498c0e1834286832900aa021c39b82a10fbe01e43fa835f0a160c9c04a40278c0e1834286832900aa021c39b82a10a0e0c8c07f850b064e097c3ef80490ebe009c3a28095812a034a024c32300aa141c303860d01fe097c15087e90a1a0ca404387370fbe01e43fa812900910a8619180550a0e181c30680ff0c121f2c30584e10f9104a62838055064603fc12f87e903160ca443181a3072204a44238347083a007432f40498316015430686070ef60a8402441cf8a3a0d1a0e5c51d0689061e21583aa828f182c304841b0ab2161a060c7110ca101b634d831480ab181c306805500da1434194808500f7006c40e40558c1a181c060801b06520c7400b8737004a015401f87ad079e0c9c0aa807b037e041203dc11b0c0e18343468745022e))) (q (q (ReplayFast.packedGroup 6 0xff45a24027804e1ce211bc0270935028e01380a280a7009c02941f5804e37da0afc0271c010556013850e828f009c195410585920c5c165402b84720c7c11b4027820a009c29385b1005501d634a8334804f1e240138861053620ec3db856110bd009e42d87890f6e145430686070a860694430810500ea057c33786730dd609b401385390b7a01261c18392804f0c4c1af8329064601d40fa819f020a1edc28a860d0c0e150c19388610a1a142c18e85d90c120b0c02480270b66051c1ae87ab0f3a14b43cc4049820a1edc28a835f0c1a181c2a1832700920efc430850d0a1602bc1cd835d00360bc40aa879a80eb0c4c0b9807486270d7c194832303360c4c0fac7b70a2a18343038543034a041402483bf06be2184191831d02be19bc33986eb04da07d41c180af0a72176430482c30ee216cc3b646098c121eda0fac7b70a2a04141af88610c1a0c8c18e837f08f616f42ec81f5058618262ad885c83eb1dac3b74075820a1edc28a835f0c1a181c2a1832700ea04e40984147820a1edc28a835f0c1a181c2a1832700ea143428581470686006c1b24147820a1edc28a8049077e0d7c43080750c120ca4191831d015e0e6c0cf8147026a07d416147b7820a01d43dac5230a2d1ec619b87af8d561c123d6c7e70e09191e32383ea8f57006c17847a38ace0fda3d0c17f02c118b61fe862c831714a415f816e804f009c0c547978ace07f2299c71d0ce2058c29985bc8c170a7c0b24105820a1e22280c41d068d0416082801f103904160ad860b0c0e14342808329063a0f040828049037e04f428a859910bd1e4e2ae8da0812b14a43bc40758a22183430385430a8201d404a850d0a22183430385410a020f0232ac48707d5141e00a8332879f0ff419a4095812a144c288860d0c0e141c2a1835f064e0f3c41745078a2218343038543012a144c288815b064e217c1e7c60b0c0e142c28083ce86270c4c42d42d182de0dfc143809388f616f2014c4890125009e013852d0051084e08180df0caa02b204ace15077e1fcc28385110f26061c16885130a1a142c1948323063a01741af82c704260c9c3cb819b0a3a04b41ae81fd00360bc404a47978a1a0ca402d801b0109084e28882128a0f14443c981870646141c07e47939c2a0efc28685131c2a0dcc1fb87930a22183430586070a1614041af84511be2166409e832686af0d5c03547938a221e4c024476b8a5a1daa3cac39b06f902561af809506460c74161860d0c121e743cf8e330f311e4e288860d0a1a1e4c010835f064e37c23c9c51106be1834303801f064e150a3c8c19302611e3e00a83368f1b35e41b6478b800635f21b1c69b066505560aa86090c0e1e842d9879e864f18343038329063a06fc1df854080570d7c191831d10c20b4442f832700560d8c160478986be20b2168c56305a11e16081806a8f07389c19941cd839a05923bfc26d0ce51dee24283ec8ef30afc0b84773857205c23b4c4850db503e607c80fd05c6026a3b0c4c1095d1d7e173819e8ebb158c25383f48bcf179c362475b9512001446846f787120cdc1b783f90ded1d666be81628eaf01443aac5870c291d4e10f81fc8e8f129c36e474587ae154a3a1c1dd033d1cfe1e385ad01b51ce617081d506551be62ea85cd098a1be239bc521037a372a2c1c5570b06174a38ccd7d02c1079628e871903ca0d0c399c3dd0aa51cae1fe8ac08e4f0e341c489ba8b17159410d858a8e4b0ec4533471f86aa239a38dc6bf06dd1c6628e8dd903ca07840984227844e0d9a38bc47b07d5020e1ef80828e2b19d434486388e27004c204870a8e2305fc027470f801223c2386c6ab066d1c2e1c483368e1307c4381cd61078d1bfe37f8009000a2a9a37fc8f7002622a237dc5d50b960b7c27046f985ca138237bc47b07e91bd60b183d103dd1bce23d83f50ddb0fe4374c695066d1b9e009854e8dcb10641fa46e38a32106c1a3449b8922126c28746df80222ae236ec56307ed1b6e6de83ec8db31a5419946cb800a0f1a19fc351067d1b261b88dbb07d51b1e12e813e8d8714841504659890e196235ccdbb06e10d5e1ab86748d6f1b441f445d18bce1ab22e7c5d10a2a173a35ac00d02491a8e003861a8bbf11ec1b844f98bbe13e2350c38307f20d1a34fc47b07d91a760bd86528d3735341b64699802a001c4854697841607b234acd4b00011a4e23d836e8d2305ec0924449850e1122346c38307f2073a0a6c14d025d1a2e30d868903d91a1e2a786c506d9162e15481fc813f162c04f467f844e052c1b3467d88ee026a33cc22b026919de14381628af715ec340466b87420d1a334c3070225197e002861a82330e2408c465d80f2013a32dc8c300122c7a32cc3711b76185a329c615000219c4330865182c60494309c2870c25191e3f386648c8b0ba4270463f8412004431f464380f2000c30a8587009d18fe0f6863d9ace049231dc6a70b4214e2150c557054118e614c863583de058c1008173026917762908626862b06ac2ee83148c6705fc1c685388c63159415e81fc8c5b0fa46b783368c4f155c6c54625871a0db2311c10101d1187e2a4847b075a0dc230bc48707d9184e10081fc807709fc01d4041822e01022d1c6030b45030e08b80c28c231a8433f454f8d2a153a307c6950d1517f634a865c8bf71a5432345e78d2a) (ReplayFast.packedGroup 6 0x4fa744c1b7027d2176429800906aa2172743c5d90b79198e09285390b42198a72cc5131cb13a1618280269d071c0c0f74e8185321d6273fc43906aa1abe35783830db11abe1bf837d08f60eb41f686af069d39f614c8db49c470bf40a34397872e388a24dc49b00b539ee14c81ee8b670e046c685b29cf313ec27e84328b9717b42e54e778d5a0cd2086c4e9021939ce1f98e7307ed39d618581129cb707640424a119cb628441048a529ce713042194e7183e239be0a08e6d847a04fa735c141027d39a621e81549ccf131422c4e65836e1f1a731c3551135398600483550db1397e0b982870ee1397607a842c9cb7082c1088a088af715ec2bb47c382e61f0a72cc5ed0b31395e289859b0b3211ac276844a9cab1aa46b588529ca710e470d4e518c1e359a727c54f1c91393623d8e1f8bda387a725c25303f53926009834b8daa1ab41f4834b0669391e14387969c8b1304264837e9c87176414e85bc9c83153c36a86169c7f121c1b84e3d8176026a71dc3b5072e0df221fc43f07e51a7e1d6869f0701181e25183130c0e0e0271cc6610d02359271bc4871abd1b4636888649bd70ae40fe41899bd60622385c70b07121c6e38d86a69c6b0a6c6da4e33853238c63818d649b6b05ec6b88db49c5f05bc716c2f1058938ae11e8d9a9c3f144c2888e1f06fd389e2db85768f6f06543db4e23873a055270fc39d08d9385e27e84ac9c2b168435346b788721ada709c38306fd063e0c781af02d9384636883ea85a314ac16842f58bfe0bd2137c11704dd1b7628d86dc9b9700346e5465d80061972165c021059501ee28c807a9aab14946aa43138a4e0c4a6cdc55d1b3514b62ae852c8f7f06dc3df47538ace1d4a187c52b06fd077e23781de82230c3c088431d85060c72420c3031081383e29581709c1714741a14e0985d2132c23047b78a521eda259c1b7148d12c625984fb09611b5e2b0825503f5193e0eb8305026e06fa206c0c3081a1b5c3274e018bda17526fbc53f0b9d37d61df8da69be30efc1c045db82e605ba137c26f08c63842037c56103fe1654037443b8af2176c21d4ded880a1a3c1214de984a615840fd856104a614842f685991b3609f423485170afa13623eec5ed0b321f746cd4ddf83aa068a6ecc4c701f53746263849a854f0a9c0fe4dcd854a07f26e5c1790241370e271844a81ab09ec04b847101a936fe29285449b6f131c07e457f8a560df20efc27d0afe1362043c1df010d1086210842702a936d60bd81629b4314940dd81709ae335c4092435786ae05926c7c4f50912377a6c6c37f07a60e02280c51d0a01362e1e385a501211f3600487cc8edb0ae410f81f903fa1454289877302de04cc0ea830503221db2409c4c303960f6c4094d8385aa12946bfc51507ed35e60fe827103fd35be1cd837a9acf08240928d6383de05cc143816e88db149c37d437786ee0dcc23646dd85fa04d43d583668c0f0f4c2b182c90ac61b7430383f49ab712146acc3eb1b1a16f23bcc52903761de26aac1b70a8935062ec861c9a7f176420482110aed34f631e81ee969308240f74aa78abe145a3c1c0150f05219e2ad81fa89eb12241f641a1898e03fa0cec19d06420682229c3b10d0d113e22984fd089d11161398e08822313d408940b78ace02dc0ff8dbf060204442228866816f159c18380b70222219e27483f690cb12241f54863898e12b2430c1970332051a42fc3e910bb35bc19a485b8a4e373a42cc523077e0df2429c43907d121460c9816e909f0c3c27a8110909b13142304849829609ec097484782de05c40c8818d036a051a402c193100914ee1eb853b02da06342a948458a360b5a402c16d02de0bc4402484189ce172425e483f8a5620ee186830302e120c6239846f039520be295830505fa05c2416c51d0a561fd409a813102de0b64404482785be05ba412c52b104711b41be481d8a82205e2a481db0aa5204e271815508ce11940e5446d8a3a073c1bf834308da1394260881187aa0552051c4e30145203e1c58332900b064c3c887f1100a04d2406c5d90aed1b2624286c8900f05bc0b68131026a1fd416c8806900b0b64402480b8a4a05b2404c52b0ee205b4403c2ff100b075c0a3480189a203fa3fec38300991fee26680fe8feb04d413c81308fe7054409947f183261e4413c81348fd7119422845fd8bfa1b123f4c35519411f962648154875304c41708132874b0ea428283a48fbf16642cf87dd88d213623e6c35506650a0614081588f970f6404247bd890a1ef23e4c4e509d60fda3e3c17105b605b23e2c1ad03c205b23e1c1b702d91f06292816e8f7f14942a440a388ce028a3dec3711b760fb23ddc529036e1de23dbc2ad02dd1eae139876e8f3b05c43b7816c816f0c1c05b879b89de044a3c4c525036e1e243cc83010042044a3ccc5250c191e2627984f50a911dc6295816e8edf077416d81468edb09cc0a3476b88120cd239cc56707e518360db81708c1313bc086460788ca16ce27581548a5b17b42cb450f8aca07f2286c38906d9142e18084e901ce043a24dc2e701f50d7e13b84d886bb11a425f432b888e0ca62af83f2864f13b4184859509790c8e295817102da0b6c0ef81a2863b11dc26c431389460dfa178c16d05fe05ba165c50309f61144225855f098e13341fa42c9898613241fa42399692)) (q (ReplayFast.packedGroup 6 0xffc35b4de19b3a007c00d84391bc23e541aa8ecd1dce22da6f0c4391f2e226a6cecd9d0872035c6f08c21053239340098009157a243c00b8a3b02063b6c62985270d9a3c1c1f68c4f08f637c2366c6cd0d9e1b5432486570c1e02b47cc81ee9c9b367421c80d70d6e3e6c70d83ff07fa314c23d8abd189e149c6f8c37f08ae02926f0cd9d0a5637c40078013001226fc55e890f100a21447ae8017050e313c51d83fd02063cf46f08c511c9a314a6f8cd9d189a37c4487801714763da47af8c5307fa3d646274df186aa3afc72a8eff157a313c7ae89be9b3b367414c843917a600547cd8e1b18a611ec29380371be228ea6cecbd3184231443c78c4f0aaa36cc7288abd1dce367451d4ee78a5600547af8ee71ac50cc608183308bfb00240098959128e22dc6de8f5d12b50cc614c84870bfa0cc46f04fad8a9214ee29d8542835f06bc0a34fab85b60b027cec529036e3e742f6854307ae3ea63e285529f4f06dc7074f398a363ce45f04ee78a9a19241fc8103006e08040f58ee69f4b3ce46454f6f948635f45374e519ca23dba773cee701353e8e5218f69191d00de08180369b3b14440dd83bf02da36fc6ce857e9f4311ec7a04eb587623ad26b1c61b1ac53e7e14387989f3b17b43df4f9b8912386a7ccc1eb01b1176e14385db1a8d3e5e1aa8f949c7b080471e4f959c363d2c36c478f87fa1e3a7c9c3fd1ebd1e3e295878e9f23034c28180fc9e771b543568f3a9edb0eec6d3478f802a082c7b686d50d5a1e3a79ec29d09123cf27c7c1ef1d8e16f27b7c0130daa1ab47b7485f802a217a7c6c45706fd3d162938f449dcb149c7724f8b88ca166a7c4c133026a052c4304f87989a0e444df45ff8bfe18042dd4f858a460b5a7c1c00f0a9d3e062aa8dae9e9f358413681ef1e9e16f27afc54f0dd21b541c18f5f07d53dfe00489029efb19e46e281469ef70e2c4e04f798206037a6b1cd470d12358a7bbc20b1ed93dd614e8c949ee7121414d8d7a9887121c6214f7187220cca7b7c3ff07d63d2c19b4d778a4235da7b6c6670c1e04947b5ce5f03dd3d8e0818f63078d35f66be8f369ed3122414e8f4182063d041e34f678a4631027b2c00f0c353d8e32580ac9e9711ec7a54679832219e21bdc50509fe0f6c256837a8c730f1c30d86389ec32f642aa8bd69ebf11ec1874f538d9e3d4c36a4f5d83260292782c00f1e093d6e0c981349c13122c1b746358cea1a2431a45898b1a38242c4480d841a20327acc5290c4d18e66b086750c713d5e29288049eab133c1d54f538ce2183c31c4f4f8bae3d3a7a8c299053a2fa27a7c2010b1d3d361d683830afd3d2e1c1830e9e9308d4097435782060a641ab4f4782f605822fec36f0bfa037a38dc71b066d3d16254837e9e870ba42e64f418b5a037a79fc305037d3cf60818de09e773cec19b478f8f1e3cee02483ea9e73040c14c80369e6f05ec1324f3587223cce0c286429a9f121c6a74f3188020faa797c01308121ba26dec3891b793cb61d88d5c9e570c04087462d887218b23a2c1e10e893ca61068e828c2f185c1a683709a57339c28c8d2a9e4f10e430b43d182f60a6413283d11ac904a61d881289e4b341c28c8cd69e472c8c28d8b669e430a6c0b24f1f97ee146c68345b99812146c695440b8b72102a6dec4871b7a19561fe86549e3b08340f74f1b82fe058a78ccd1b0a36300276ec0111db93c5e00681791a8d3c5666f85191a413c4e0c28d469e23346c28c8cdc9e1f0e642364f0d838a1132785c6d510a53c261088cc89c9f0ffc7274f0787fa214a782c3910dd13c0e0c28d449e030b9c0b745318a36144c28884a903160afc1bf81910a613bfe1c886d89de30ffc7784efd87fe0ff45834efb87fe0ff45804ef983c2154a77bcc090a3a339a38bc6e90a9e0e0c36a871706fd3bd65198ed98a3a29524c4cbe10a3a31b237eced9181519b6104898889ef1004429414589ee051433686fc959f082c1048ace9de7308c0c289b69de30ff45674e4987fe3922777c1dd0345019e31b80669ddb0a647414e7b841a39ea376c3830dd93bae0ab812e9dd300540098aa09dcf02ec0534ee589520e02771c5130b4e165a73ec2091cf9394600885110cce3942770c3bf1b4206ec1c085c90a913b7e6398baf053232a271ac011041238d276ec2111a8d1a4600882090d21359e0088d669db70a746c74ed98a3a33a276bcb010a322b9276ac1511da708940974ed1875a0d3a132c29902c5030e05480ad04ca030a34fc69f069d3b3e220852c9d9b0d5447e460d850e1832765c4231d893b26106808e9d8f183c3914ec586b60d02761c00506aa1daa760c4391c8139561aa83fd1ca93afe1aa83ff1cab395419a4ebd8812348275dc2bb02dd38462438e109d7310047084eb7890e357275ac4390cb13ace14f87589d630d544a745318a62174a757c007002222c240bc5110bda205c6cc442f88ca10ba6e6c5131b993ab627d850308953aae02d84d101f53aa627287609ab717646ad4ea783c2079c02d4ea58a26144415781ff060a05c2751c2a505c205ba750c2e1033508ce17182329d3f09f426c4e9d82f6351a74dc3890db138c614d8e309d330b6471047af8f5e34fa74bc245027d3a5635485d90b5e15da749c3bb09793a4623284329d1f0dfc1be84e509593a36129813e9a8312146a04e8b8362) (ReplayFast.packedGroup 6 0x2de07380b7017119360fe8d79004d0cee2b28e1d0d9a37aa084c64d06760422810c5ed0a42150a24ac527092918462f586110355209e22e82e9104d407e18684bca03b10541a384151f6f144c1fa46e18ab2107c1f9445b88b60cbc37041e783ce3eda26ac019022111de2bc899516ea05fc5bf443b87ce135421d43df850611dc069403d807a3702043c3df010d312e2af844307ed16f616c82ff028d0fae6b08d6b04da07bc1f585730b79048e09183350402312a80dcee5012a12a415f8df6a0330df40fa837ea02f148c1cd882288eb103c23a846b0a260d1279ec41b1e792dc6004800f10e12046239881096a32d44594820b16e140561f7858ea0270a7414c89248fd31fa44964bc985320a6c5e4453582f614d2808c015002231c420e8ad08e3305e4006871897532abc0bf897a892b12541bf4a9b953608245d44f099e1208241088cc29e132c041058ad89dfb2b9c77e8af8977f2efc1048f08977f2b6c1058b0687670f141b583b2973b05e44e0499f99460e2c6574999977e05ec5ce45798af206140bc8b9a8af3267c0bd8998881713541f38455081615e2807c321064a08d2066c27b0199403620e8e6481cf02e4223825501ce1e8a161c2dd058513a627484ef0f45402e15c81fe9e030aac78041cd853e0732804cd0d04162fe2803d00511ea240410688a891c7238c4a4891911f2252c1e88928a00b40144988211115d40161058209117538062ae85211c013aa61f98ea907ed400e18f8279188540061d887bc9ccb39941f943e187aa0f846cc4fff8d5e12540aa4e558abe0e046c683f7077639a2706c0091ca9095612a8e0c810f015c0434ffd8a320b5a7fdc54f0d660d3a71bc3b106d938461008dd48d4338dc3508e109ff312141b74ff78abe1ed27fac5231b11023605e86cb0b4a02327f9c567083e088c2c74ff182f2190a7f7c17b0eb1357e2428d5e9fdb122c7a04feb87160dbc7c186c49fd311ec7294fe7875a06946bd473f82061cfa034c0690c293f9628c87b4867f0fe419f4fe3836e202a7f0c17902c13f7e0068d469fbb159415d81fe9f9f0e0c70540339f9e00ca7edc0031fb305e43ac4fd78016037432b86149fab0a1c7434fd39aca001c3814fd186d6386a2efcd510bbd3f3e2c0854c9f9b0f042a245cb8aba172a314c6ab0f99108e211842902a9168e31485a29f97032c04d4fc983ba055a7e3c303058d3f160a582151f473e8c099467d88de19f27d1c51303f51c6e1c5871a8603159c1808fa29f8738143b781349d33094c74c8d4e9f831174270849109963b9a7dfc4511ce53ef609d812e86bb12fc1ae846f07e53eee09f801b02b111c622e884d082e1182235c46b08e20fca04bc471012d3ee62b085991576392e2348e9e96ef1584725450f853e0a6c5bb42a98552143a7dbc1d90a8d3ed628e813089a7134c2704fb3832605a27d8c18d1f5f053c098475f83ba1d7a751c0991dcd3a1617180fe9c470b8c3fd4417882e3ce26d2c2711c451b3613886cd1d0a36926e6c5111d4637327d2c247042e07ea625c3f90135310e04d84cd01f903462ad81fc812f025c06841b98a5217520d7c1b9035d30fe29287c50a852e5629582af036a05c25c6ce911dcd2e2e5c58c4b171a122c61f4b8b972a12242428b8a972b310c5ca4ee78ace0fd270bce451dcd3126295816c987308541238f9881730cac22382550dae006406a80b895771584129859e8863130470b84308e571cac6198c3908022ae2395cc490e562aea624c40907fe31227d1c30703fd3e6e0c8821b02de144409a472f82921cba7ccc56703f53e5e26980fc9edf133407d472f831a3dbc28881308c2318443974f958ac236ba7b7c18d035a05b27afc55b044207ec36e81fc9e7b15641f985191cc93ce62ac83f4811f02f4002808e9e4f14b41af8d9a9dcf11942d945cb8a42172a766c4c108ca138c0aa4e659cca0d1275fc67d0b193aee1c5836e8147028c1cc8053070139961a380a307e9217e1fe885e984f0a746134e51868a0d0c23287e49b5b0e6c1a140699b5a01a2726c3fd1e750d9e11783668e2f0ff438b4e3d9b1a38ee26883aa89b7146c64542f589b60bd21bdc3d506f537c60098ebe8c0f149c30348139026073a6cec51919cd358e2928e649a9f157c72546cd8a523aea357c5231c7517f623d80e8815702ac71e81ec866317f46b180091a9e1abc00d801f128e2474198889a8bfb358c6a786cd0d5e0024007801b0bfa21fa6b1cd4f0d5e3b046b1801f14bd358e76086cd0d5e10e4081854d0d6e19241fc83ff07fa02a45788d07017608bc04d4d4f8d5e310479386cf0d7e353c62646cd8d9a37c436686af08723b045fb801f14be3da47b18d0b006e0a640f58c770a52358a366c6af18822f4c00a8ec08d5f367400d8ecd1b3a393400f80090d5e10e444d891d02060a6476d86cd12be3c1c2938e509d9b3674726801f0012004c00786af087214ac00d887f113622dc42881031eba0a1c4ad86cd1e0d39367668d9d003e1abc08d861b0d6e0ff472687150a363e945384ecd8a56367400d86af08721adc7ca83fd06aa39464ad884512b939366468a431f46322c79c885a8d5f36746f88d9d0d5e0a6400f815b006e3dbc51946af9b3a1abc6f8c0150012378600d88fc8d5f367421c801b003e378448e8fa306aa149c3574de19bc2)))) (q (q (ReplayFast.packedGroup 6 0x94c7dc40978802025a058c42b0161127e24f8ffe9f9708947e54fc38a3a3f0a26dc4db17c1417e25280a29cab158c72a4b71802a2dc236ec22f0db930fe00a8334835b06b461f4f9b854a3e6a2e1c2df0b85063e292818e8f13007c3c44f7d8e5e3df2151c01502f6199433a8d57024a058c0b08269038a082c10782ef05453b368298ecc89df167c2cc8ead20a613bc2348154a0bb14ac3ca4d5f9ad61b2a4bac38d1abd19b6336817902f625d282dc4eb09da15225d4c179030a29124c3c32101f5180e14c8d8087af0f5c2a4426f8c0609ba26bc01508a512d656b84010812327a1d9c4d7076510ee25a843a89f30f6c03d83a4896f2ea40bc817b130d0ece1d984b709f1102e25a840aa0b305fc32e457b8af607ba31ec20b030a3594006863c8ca3159c36286210d7619840bd8650a0af159c2cf4fc78bda3f1a82ac4e308a2140c257464d85721dcc326816ea06f153c35986c5206e0d2a318c2570492051a2c1c4a70eba18c415e85210b0519b64b6817f1469191e0f4866d041a082c4bd40978c8e3512022c04504f6025a0a7c14710c2053c0974ee9856e051a36fcee90dbe2f3a22dc62500060e3403c86bb0c5e1c42091c4ff0a46116a046c005011900d6004862b0cc2352c01a80bb0245173e0b785cf099e19127e7c3511f9d01ce15f809501d201cc1854b1d8c5e01423cdc185071a1972185c30b0f3512ee5938b1d041a2a0222dc3bb10390f261e484bb08b52b5e56b8add07fa2b4a555caab15f6082c56b466d936219b44ee49c9939227b40bd89a88b87170c426505389fe14242255051872a055219cc5270f2a36b46b983d50671413e20d8f388c770e440c2863b066d413628e821f0f5607ea3a7c5d90e9d37466e8805aa02b15642e19014a097082404850498a2214542c6440d88be1032823c41d039541162b1900ca0870d54004834f06e210d423d833507f20fc2820c3451e7f144c1f94d99893a312a214c429013501c61ec80708daf088c36b442d899a10b208bc117022a10e42a686490151219e111886683b714846cc854903b63cfa81ec21f1bdd40ee10f86d6a07317dc12b87de9caf088c5bb4617890e35443f386169bcf040c6f343df87be002400a88fc87bf16f4004895d119e0f7c496431d863a395a467c21f16ed0f7e2de800907be233c76980eb2079233e010800911a122c66e2903891170084464478d804223421efc3df003e002444d43df911600242de83df1da624b410f90408e9f040c3a743cb86de0f2c74343df919e3b4c81d83df0ad63b4c45885bd0012251c1d883890a1a2574360855f1ac209b4821895f0a4217b43c682870532175425388e68f1b1e340f881a5047a260c3ef504385363a1c24580eb11cd40ee2de80f50012257407386af093205542098e68919f00244ac488b8012253a1efced3116216f400483df111640ec05290430042233c8228f5f125541162de8009208a03ac472504582e6040c14c82650cea03662f280d8a08716f481d8ed3004203ac7af8009125a0024468903d8662239a445c3df0012222c00f889ea0733e24115814691173b4c2de80090042007c7af888b1132224c075833111190f7e2de80090042007c1ef9039113d0f7e2de83df207a40ec28d841f0ab21632820cfc50ea63e6417e903f90c23ef281ec5bd045e40ee004895a87bf16f40108ed3116200241ef8201043e08bc49888d501d623ac081829901b2195c34281ee87bf0f7c04d841f12b540e628d822f083e15642c683df01351bd614d86f49da70024007887e9163002400788b110fd260e0a58249027d22c62de80091162260c0c9872f1eba3ecc0b685110a2a371409a8f7d1b4a0c0c3ef895c9307002448e48b1801222c40c9891c916300242de891d0e5e06d4079814702723b4a2dec013001222da186c30d0026003c004886a861b0c34458800313050c36005800510f1097612e8317046904de09b830d1f8a06c40a382db0b7a04e409741f9967604a463a4137861a3f140d88147043607f41868fc50362051c10d8513207204dc0fc50399f8a06c40a3821b02653f161228fc49bcb14246f2406780f2019c2a65037869e0f9c1b84f9785ba03947cb4da585b2369241dc18d1076051a7d1c1d7064a0c6c294879c9f17087c7d140ab8c96358405547ab85fa04d43d58132884311bc7c542a18a4e0a8219cc52708420ce424f837e837f0c5c19081bea06b0e440bf85388ed7004c3b5402783fa009c0ff4e698abe0fd41f9848f1cd1028e20e8d950a2a144c1bf80a3068910fe209843e9b1f040c21c8d8e9b0712941cd8395073210742078155050613ce27784f31b050a0e07482dd1001028e19c83f507e2145405140b18ab614642c6807b013607ec14180b10079396e1c887cc80e301c472d402784e2383c3b8882f004d093e12782af03f140ce33c8133026a07740a350318492095c430502f8bda14846cc881d0aa21cca0abc27f02ad031606280f8846708cc04d502d87f21d7205ac0b501d140a60b7816d056a0aac814502b872206143c14f0f89523d142f68f0ea047144c252902307ed40a60d68146a04f10743ae5025883e1d72811c5130a22129470b83f49cab128c1fa40af89ca02bc1a0834707aa144c1e083f3091e014a70ec52d08de3c9a164c7a31c2e3b9a073c52301730dfc2af82c91ca9) (q (ReplayFast.packedGroup 6 0x434623d8d94a19f2eec5c78de9174943360108b8ea197084404746b582f21ad274dce9b1759432621c9000a18f0ec4862c4851ab93a6e5be8015171e2ec400d871f1d362eda1a4c3890691430e1aa9036a183094c74c8e21217b006c85e82c6a17f0e2c22950bd86320c6c17f81591d191f0e10587c31a8d124624886e484ef088c20f8276953f1a4454f43cd879a0dc23bfc1630efe3a1a85dc0110c3542e672490b78cce183c6b3454b8a96408285ac00d0c3542a62af841d1b2a0fcc22190a8a167139c1af50b1831e37347528146a09b11ec2e54fdd8d560a8a366c6cd1fb940f621c877a832b00540ca471d8ace1bda380c71d0e0139461c48e368cef05ec1c480150ced391e1008e468d9b159415d86cd03f919de328867706de0fe423d8ee69b8308bc03d8dc11c0d1ca614d8fd28a17414c2858e50808708bc03d80431c0d081e1038728a0671584826903c849f087c1279032a15f087c3d550578f461ce482b84e70bda1d82856c355187d42ae83586aca153131c25747ab9f321eac3cb50a78a362012852c2250fe510462088e68882f124420b435986b60d62851c5ed0a5a11bc1af4255857209527aac37f1b1a3d523f2c3d30fc910be1f7842e9af70ec46bd50a189ce167a84fcef90a850b0e16180e8986305e4006875897672ecc618509b82f605e44ed4ba3890a122c5d14f7588f635725cdd09b213a3dd45cd509d85360a645e1509b98c2333414f8ba6a1330ec47fd4d9187d636426ddcdbb1c311dd61058774a12f11ac067435f8b2e0d7c2cf49f393e6061a734c55f1cd212641fa4d7f9afe061a84ac52306f215be1da856e877b0a740f740539e7e10740298340876f0edc1de4f3f883a3cfc1a35093841a3c3a80ec48f203942462bf81f5061d3b162078ec4a11f148c1be837f076a3772846ccb50bb232ba820c41d2081130e26184c907e10c0603b801d0602043a845c2871c1e2e5a844c567004d421e2078ddca10b403c841c2e1033d0a0e1cd905f050527ce28a83f49397272c4f981791805272e0bf89cb13553b36756839b0f2a0dfc0298ecd068142060298dac8edf159c3b78026901305547228e688edf41a415282af0ede202283fcb95028d198e0c282110cc50e860aa836507413ede20a8fb70cd50e8620a83a08cd71054335507d828e06bc2a8854486b30d640aa42eb85d6138219cc519067141461cc905086931b14356836d06920cca0cac6c503291876200820d0c39044608884eea0f3157c806506182f615843294a2b872228aa77ec00b001a000c45446cb9dfa1b2a80fc21f0da53cc609883a920f13bfe2b081ff03f63f1c74f85989dbf07fc16c81fa939706140bd89ca84cb05fc1324ddd8932418240eceff10392e5e76f8b97053e0a6c5d04b979bba2e5a77fd01f097a151418d87329dfb35ac7984ebd954200344be4ba99dfa2ea466f840119dd2ea61ff8ebc934f05fc0bc8c1091ef003c77f487990f2003400188f690f3269c003887894572dc4199466d8cda25bc5d48a2aa0f7082478b50799c06067c0f085449c5305240a58146845b05240a5851b1f1208b40a34677866e38a435382010ce219dc3cb40d18446034283bc39f00b541ce4e889b102f627fa5d9cc3d090a30ca5afcbb316be32bc1988cfc8f93144c3e44dbf8a22150c6df84f1097941b60f085429f83080411e8f989d4702643fd4e238f8e150a3cec01b07bd09de28983f503fa170c13b42e58aca14842e942a99f820b9415440b1844602c213ccf95036e144c28882531d1a1b4c0ff8279055e1e72695c21d054d193677387971d46388a2dcd0231fe902b608184390159168e10586f4880711ec14f8f4086a7153c1fe834a84cf15d417682670b45045620183530669036e08a80da89af41b4682864d14de0ec42dc8d2b002a135c2a790731a3241d681b832f069541ce8368d050c9a29bc1d885b91a5600542a786ad0d8a1acc626904320e1135e8368d050c9a29bc2dc84d71a5541b6626906d20e3006c4ac506da0da3132837c51107fe3cea836d06d0d5a1acc2dc8d2b002a144c28883551cc20cd41c183f906fa0eb41a7843507e6346421c802116c941b62dc8d2b20d700542a7464d803e31322c9c5130a223a9432642778ace0fcc7cc815304ee164c1ae4ddf8a26005437bc6150a9e1afc0cac6ad0ded020e0ca87c080af015c04142e985d2377a834c27304f23e62285c4670895021e6fa8859077e36840dd850b1016021c03b4f8f83263f8a795c51304ea09ec0fd4e258a363892070c077003a038479547c78a2205b43e381e11df21abc0d146fb8a26144437d4d8b8a32205c2848f268afb15f42cc43bd877a05523bec20d18151dde00288f08eeb0a742ec848b1f1d1d960028d8a8ec70bac22e4571873621622b7c3bb02a915b62b6856f0eea15cc3be456f8ae215bc3bb456d8ece1d942b68762a0cf001c006887687430e841a044d385d6134a37ac17b0de9419600388ca8d731ae47985063830a3f7a06ac28708f63802047c6cb0b4a023a066c51d01aa03341128dc10689418624781549fff07540ec8eaa9e1f0a6c2ec857a8c2307f43d586d28afb15f472542f985f2184222ac55d1e1d10ee22a843a9d7f109475f44b58ad612d2039c4a700e518ee006863a84e3157c2cd425d84e20972033c00300cd20ee0c8883a9f73) (ReplayFast.packedGroup 6 0xb8615c8deb1af20b8289dcdd1061d2a0654088c28eef1ddc55051398a3236ca89bc52b226b129405c5117883a2dc405180af0932417488b424b8496051a2e7c5cf0aae06e2899c1a31c1e0c6c16251318006357280dd01b05d144be1d8912d8a9e44ae35986c50d5a410a894c29d1ef11fae77387eb0f45188e14f825f8a9e097a035c62300d5385e70b83f6a24f004c7275125888e364a7cfcf9f1205357e6af84f680d3000c0344d91890a3642891c38d00161a1a77ec38d1dfa1a1a890c0051565447e1fc9092a23b0a6c3c5c78b1e35446e28c855920192036200880ca233306c14f8b80962f091c58b51178afe03e423a90509d8b3b1484744118a461abc05c84111bb944566ee9019882639a21a1c2470da509de80c83428447088c13b4219848e08647cc5113836e2922080c06702023572888c2ab02d1443e117875e885b10b404d510d82f2058a885c54f0c36000436286750c5e018a865ce7b1551203e007880e9e3b0a6c78e4f7b802a003c4d1486f801221ba5ebc7271ef52c5e10c81fa95830a6c14c8b16909f2b041048bd68bfb003c2fe471b801e1c6a183c4092195042e427810b060e167a084c1090ebd44261fc8074a05b40b45d85107894a0b22882c69d1a1d440e76e8ad4a20311ec3bf50ff84120ef287ec29f1b0143ee104829d1d052a060028a80a1f3001449d421389160a7c10950f79526004c5c443d987b2374271cce39000a002c43b4e39915e000c4c04aa59c7222bc0038aa49c73004471c50f592fa000c45550f3863e034a438c8711dfa001c008886a97af08345eb4ac19542082c5605065979e00344dd4a95a0ca196a470c5bd11c2001454a4aed8b7a249c0028ad2928716f44a1800515d92a1e2de88cb000a2a1a878c5bd122e001456350ef8b7a242c0028ab88dff3abc37f50e997ea001c4a1499b90de000c4cd4beba1d2000c4e3496d9da6242c00189ba91eb25b400a800911e925b65f58007124d1c3e34c870e912b25b44478015112925b60038009145922264b6888f002222224b6c007000a281a434c96d000e0034434496d911e000c4b650ed918a000c4c750eb9212002461449e793ce250c007888693cf000c00489e690df2384007886e93cb27944a0800f11092796001800913c943a643a800f122d262e4c58885001622f24c5c003000a262a873c8db0006265a872cc3b001e270a7bfcf7f17e51c3e3878bcea08b14748224fc982663f2409a50e38a3a33aa870c19318851d7e099875f026942461c48362a0fb03ac74847118402023a031c625071a1e840318710a02b157c80a501d8a3a35da708c6890cea0a6c0b181ef02e63842801c6f718993ffe14d86358c3618d27f9cc2914531bdc61643c58a4a41f21d9c3c5076512d619684b485bf103c514427784ee0b7a26fd09106850be626f82f89457011c51549cb82b6272a308c3211ffd07462b08610828b07440a24fa584fe400a141c4a5050510be260842e8087010c1b34d7f894a35fa5b8c399203921e65b888789d4714ac16444dd84ee3fca084c2e31d4502862b08fa480831374050810900812c760078b1c8b9f14a42e75039863240e286fc48b1ab90b8611d82e10f81437637b8bd4a1b7149486cc5930a2d428e37b8c229fdb159c34e4493892613347734f438b462afa75dc29f1fd938e600288f4805f02f40174ba3801a1da256bc61b174522ce15f86ce8de700446ae461f8022001c45944b595ae12d41ff8cba8bfb153c362838b0de63aea2c1c20b1c710b960c283910ead040608085fc80e70afc25380730e8d06860d080e8857b14842f6861f1c0102d6290855d0bda3d0c2e64073816a01ca154c4a70b060af415482e4a02b428c1f94223805a1b8413b80d104464052810c6f715fd11be237859687af14842f683d7204112462b184909e4f3ab437d4d8b8a421e4c7fe8f271bca362a6ebc1af1bae051a2e6c5ed0aba148470084c58b9a131427050d79aa238fa869c4871e59433e1c6836ea19b0ffc1fe8af4a183005c043501b9e8a01640c541f583ea36b2043c01d010d0ba604a818b05d2406a85bc8410a85425620080908b67149c3c98d9b1cb211a424f837f073a16ca438cefd10e200144bd5061934a000c4794f9f800626ca1f3c3e701b9261e4c380849d5f005475745db87fe42dc79d44ed8c361a2410585db1ac911b6276846c9dc30a645a441db8bda076a71cce3902493a6e2938ee09acf082c6a34ba38cca1a246b34a978416418a514c33d082a4252512c1bb101521360068d5c85bf3fcc01680d105be21323b4c1790ca51b3e5c78e9b0d9e2eec5be82790a4a3ff43b44a1582e63f8a477c2fd02b3056409f488d8f8a36fa3b4cba500362ee44738f9f1fa51b3e74d8b8f17622eec8668b7d219e2e6444688ef142a2ef414d8485087240043bd87690d9e14cc00f8a28942b2c5c2428a150036230250ac0071aba007c1d88a1491df2ef45da8bb70b4638d45dc90d3152d22365d88b99219e2df48668bbb171e43041f28b11111a2eac5d184391ca61ef400383b111be005c512488d80362ec4588801f087241844779001111941865d880071ca612148308bc2a1832e948678bbb171e43045da50d582823a32867cb7d1d362e3c8678b9921aa001c5db817b1a8e082c3618bb8a1ab006c47350d38a3241e254dc20b1535))) (q (q (ReplayFast.packedGroup 6 0x42b2032cc6f19223cd44e8403d81b2008401e806d176a00845cc83c70002358433080650a3201ec2158071068d01ee28c868303de0a6c3618a9e80cb0f1c6b0807b00ca082c39486971a8e08f40bd8579178616cc5e040658c2a19c41e38b15133210e435b8d4702c60fe4032407b9536351c0bd89991532357c58940719ae60e0c436406d918223a446e88e50a9e10e40bd86d507d2351c3ac83c707f20a04032c1eb015500f601080d90d02019403d842b0a3235cc1a3839901f200f418f80fc80cb0cb4044806d0c3619d40328e3305323cdc01b8b6c80cb153431b861b0d12322c10586971a8e352411e81730282148c09f81a500e2273403c818500ca040c59f4071873601c402d406d878e192c30d86890cea103423e81030d6e10e40568241047e045c054836108be082c7198d650186351c6a487d30512030403646818c3619d401087650d0231fc79b8af90d8643ec5d546818c361a2433a868105323cdc54581ef1ed208243618b088ecb186c3448675004222f43b28c7f1c663cdc69047658eca0a6479b8bbf03dd1d96567868b1a8e352411e817302821d941cd805b118e144409f807180e21e52463cd731b5a13346ff4765959e25fc3b284011922061483948bd8c361a2433a840d08fa401421c81ef1c360a1c14c901308f63804491486d8af2190c4ce46838412148c16b8a9c8d03146434082090a460b5c56846818c361a241de86811f0a326a340c5271b9e3232322cc9910b6325a23ec91b1e6e2542206c8c71e6e234a1b0c3c70c96040c72986b7087211f420680a88503082480288bd023f148c7fe40d9a102001c44d9081000e0054010886d0d9e0d8406c8879152a24dc08183b1128214940db8d63031e2a9c0b88631050e04fc30c82810916396487440d9a102001c01088d1023e420443686cf06c2040c7fd8007001a03640818ffb2236220c4a580f5036e3f8c1d881710c8a0a1c4b38619209a42a21b0c86d0d9e42040038015023e00841b08a95126e3ad449c436180420d847c68fe286c3001c46a88d10a4a001c76d81b71fc6358c0c7817102e60a1c6b286830d0219243308361028204fc11e8631015a255276dc87d1d6a21ea46ac95311aa3ad44a5486da102047c295886d222e181c43c81b71fc6358c3578171058a20fc84f486da102001c08f88e7000e0054010886d10f22a5449c810308723b6c4a090e90f6e063c31885b290db14ac003800d004221b421585191ffa35cc442486d90da45dc8b4486d8a5621b40db83d907361abc0b8830f1f523e7485b51778a56040c06cc1b702e20a1c6b280d90d1145a644183d91f3a259a3e1c5250f853fee288851520193b5e2958ed69f1b10ac28c8457068d3d3621c83ed08f63e32453c3551cc23d347fd474984160ef208fc0212102004400388711d5e229c2928789036e3f8c6b1818f02e205cc14387491e7a22ec8028d650d02198408f915b028245da3a4c8890022001c45281031d5e21c445a84391db622fc361802b200a1d247668ead089d3b5e0db8d630a2e383c16287c7107e150a57dcae922d22bea69ec173050e34f2586caf522f62c3476b8d76a303254c1aa8ce0a2ff0ec4861517d92be0d54676517b876208c28bcc47b01cd45de318813ea2eb1b447f15173969242ec3444d7187f2412a3cdce7d02f235c2036c1c900d9179e31285e70f3545ae20e8d950a260d1a067c475019d420630d905d8d121994738c525036e3f8c0b88173050e39c40904fef8022149456b45e384120044200880d0e0a178c0484e178ab2385c79c441b8a32106c6b946d180b20c3a1f3c6150cae12241f386d09aff0e6c25290231afe3edc8408d6e9f4f0a6c7f74863836e3f8c707817322d51396295917287cf0f9c70d43d98a560e6c82e84e506fe061c057911707b2421a272c52b073613941bf80e51f4d1396295839b20ba0dfc2728862a2e7061c02c8fe2a2e3082c7b54e3b8a5612946c68e3b030d45be29581870f120a0a8b6c29b186145ae14385829ed7186c6a386891ed545a61988a8ca2cf21941f384f484ef3ccc1c18276a2cb1b0c75650538f3a1bda756c5ed0a4215740108d8b0a2e3ab482986fb102e37946e1516384163a728b0c747094e1d746bb80f108ca1bec2f885ed08a1065679b86210329457e0bd80eb1e1145768358e4c8fbb15743ee42df9aee128c16f8e54806701e40194f4b84163c5a71ec527095238f47a24e5f9cbe3d2a83dcb4f0e2e2d124efc4010ec90cbe0d28068809b0fe404d80bb009a0cbc01842e5801a0b924e4c9df1392355a501cb0920f6280a545c2991e6e2a2c0f7515b8022001c45e515984da16ea8abccd90d222b8a2c6c41f0b194556634911b1591454e03e8eaa90f70034003887aa29b00548a6487d801a001c43e48b58022001c45a515188722da28a7c17b0a7145360038938a29700845a65149800e3906720834d1d6d451e00a8007126d3c2678481249fb70b741634e7d8536443265fc38b1cc1277e4ef8fdb126d2eae57e8d231cfa32fa54fcbc3153e2eaa8a2c17b1e6e0154669497f896e2b340c2897ea28741441be4a8b84122a2a8a0c355128d44fe38f83329edf3dbc773513d834a01aa764c4011d913d2e002807901ba3d2c026512187060e6c3218994a17f2a8c00288f28957131c2554deb801e42fa6bcd1211209) (ReplayFast.packedGroup 6 0x22e2147c93d067222020fcc0c30532005479b867303f20a24102c519040a0e6c6b98dad06f610ac2138281930e126a102c519000e0034438887d110e10ac2448f4f0aaa22120fcc007002a0a8449d40c38532001c008800d002a030c10283d103f224f2102c93f110622ec7fd839b0f2a1074057837e8187081414c8007002a030c1408289a29a43a46c7823085030a640fcc007001a148c0fc4205800e030c003800d002a081449e423180422a52102c527053207e64408961073635941bf868908f607ae2f280dc81870f444ad40a9800e247201bc037144e00dc06c80a91486030c0f586150ce23cdc08c8a611d02180c0e1854f0d8a29ec245823105f2188a0f5ca430c2a19c479b889d14d2452453040c39c6629c2054c03701b2030c0548a4303f2290c0f583c7000218546b086711e6e22741aa8f3714f60ef487f80550512283a0fcc6150ce23cdc79e8a5683d7128c8278a550c2a19c479b889d05023982054c0c3006e036405481eb0a9e0f1c30a86d50b5a19c479b8a690532459c53d41eb83d618543388f3714d20cc40108a1e83d718543388f370d86295a054ca41015214647c28a48818700dc0fc829903d63f4c06141f981b200dc52141eb913e036e1e8889c818718543388f3714ed02a651e8331007b008450c403781b200f4367854f0c3619d434480a9006e036c79b80c303d60ec46ae847b005a44ac77088b883d7030c30d86751e6e1a24000894906aa04646888e8121f60ef41448af2823315ac0fc40c38c3619d479b854f0d8a030c08c83b11aba45ec23d904f19e5046633a8f371e7a3362061c61b0cea3cdc06183b11aba11ec8278ce681b7153c35686c501b607ac63b917b124a0d5408c8c9483d731dc1d8912b1aee377c48f40db8a9e1b1405d80db22f63cf463940db98fa43ec8aa40bb8d8631b201bc0d9007a1b3c05480bb01b6186c33a8f370532153c35681eb0762357434390d3070a11f442a885706aa42b401b843b213107ae0108b5e81b7153c36281eb01b645ec8698d1e81b707ac30d86751e6e33f430d86751e6e0a641e385ad0d12153c39186d503de07c41028d110912182c27a80db0b7e069c17a41eb8c3619d479b81eb21a61b0c66f41eb8c3619d479b80c38d86336205dc6cf0176153c35680c321a6246c1aa81191901030e3678c750662008459c40bb8a9e1b1406181eb22f602ea0f5cc7518fa062614e83e68187153c36280c307621b0c71f8c6a81871b0c63440a9807a1b3c30d86750a9e1b1406c80a9018638cc79b818903f207ac719861b0d1219d4000894b1a2a0d5487d83bd00aa2bd4144c11d006907e626b8d768313186c33a80c31e6e38cc2a786c5031234340f5d17b1a6506267198ce91c66186c33a8f370ac634341d88d5d08f60f1c2d2854f0d8a36541fa8d711619030e645820b1a92050430d86890d2e08f463b813f004206940948b3c815300f4367861b0d12153c36280d901520cb40618e33053206248c08cff213245ec0f884351a4e38ac69241898d9e38cc19890d300422d82061c61b0d12153c35686d5105603041058d650d2e351c6a4828f0512072413180c318ea246c41483551bfa203c08c8188818719541e783551231030663c8c8322fe2482054c03d0d9e153c36280d9015238cc06080c319fe45ec69340c3a1a60a6471983e71a29030630d86891c660a640f785210cea3cdc0608f151b9e3492060d0d3201102ee8698c868153186c34480a904161a5c6a4823d0042050409f81a503f2434c63b40a998f2434c641403d807a02a405d80c30ab215ac2a786ad03d60d845de829b0eb205ec0604361a27e0a061c1831283d70004330855903d60d8414d875902f60a021b0cbaf22362a7a0f5c4a3209e2eb2061c0bb015200f406c80c30a9e0f1c3568d6103d6359414d8607177907ae4758e61215a0e0c1fc8313178e45b44d08bc50d5e39a2061c0c3175a0b7c0f58729177907ae5e3829b13321d62061c8eb0416351c0bd88e8817702a406c8b98815300f430d8675015238cc79b80bb03d6030c1aa861b0cea3cdc14c8e330d12000429181ef1d02135c104811d154e00d458541eb8c3619d479b81eb0ab20a062918d9d0a2d07ae30d86751e6e38cc29184d7154e34da05dc61b0cea3cdc71980bb01871564060c52309ae145a05dc61b0cea3cdc719852309ae2a9c4b340a9878e16b42a786ad007a036448e80a9215a39841fc8383062602ec79c847b191e00848948b3c817724747308383062602ea054c0a90c0e02ee01083c70b5a186c34480bb04160ef464740bb8c0e2d0464c912922f2325a054cc6d00e315647f2403d80e22ed4038803d11ce00845d685231cfe2c42024c0491ca501c601e80d90c36000433a8689004201c40548e3305323cdc4a880c106aa39841c180c303de0824291837f1d02135c23d811d1f0a3d0405d40c39c66346a060cce11e2a02ae7c28ce28153246c6358b3b1cc20e0c291837f00f711ec39f40718042186c3448675000201c471982991e6e07bc104807b01520cc41aa80ab1d02135c08e8f85017700d454740ab86aa0824719800115f600d408e8e8081532d5c30d8689053207bc10083c70c96040c21c86b701520fe405d809b15cd01ee30d868903de0824101867500f60cc4206407b86c2232a038c02118da0cc459e406d87fa)) (q (ReplayFast.packedGroup 6 0x2d0a17cc5271c3e373a144c20b0952149c1748f550b963c4c4e9408d806e3d141c18055011a33bc7308960811b00dc02a808d1e8a0e0c254828902f6153c6a386ad041203ac57487cd20090a261c185271eaa172c0bd80010c5e281432e8966811b12a42d8808d024a325c70f8644824b3d141ce8ee509521edc04a82bf09c237da046cf4507060ba4144892080ab00dc02a916f20be181c6bf8125041602348b18a030f361ca4440408d8416417c17c891f159a00840468b3e86531d8c2ec876685f3082c6bf8f130a4644d44e94125a0be35fc8b781250c0e0dea092cacf13a23c4c648405580aa0be401b812505d6082c53a86f514dd0bae53b8a7f0dea45b450880eb12ed04960ad852709523d141cc839b0cda29c410585831e2e0bac14385d30aba25e202ac2f9006e015430d866506520dec1058729024a05ec697437b8c361a2433a837b1a720a6c73e8b4913fe03ac583437b82f61d6414d8d328653186c3328f4507060e6c7f88329041604940bd845514010ca67a2839b08aa281217cc03700aa0be4194833990c631fa17cc33905f2218c64442f9867200dc02a82f906f603ac1ec8c8f0bc62b2a1bdc20b1e26218c4e6436189423db219cc03700aa0ca6351905d19150be629384a91e8a0e641cd82e905f2291c522896f0c7a0bac14385d30aba292217ccf4507360e0c77283ad0512082c17c89cf062b01a43458d49034a39ba17ccf4507060e6c799845513a50a264e88f331921015602a8289051d0a4e44e85a311450a3e30d86650d120a3c1058d65024a0a6c0bd8964851f25a47d38960851301547a2839b0512082c78b8d4702f62202144c45512cd015602a8289123645c44a94289851203ac1ec88ad1242247c2f189248513186c10781f904163dac48f420f8002186c33081f904163dac092818510e907e682e892082332494276896880ab3d141cd82e91242247c54b8874806f00dc02a80071259036e245829f0efd02b688a80b88153396c70a903480ab00dc5d28037149e036c01b80ad00aa153c3628f3d041e153c36280a9023232841188cac815324a449383b10a1a24ba02ac0ad015200dc30d867503f2015466041f98946039c662405582f6015466340db806e036c52740df869a386a06dc0db006e07e406f80ac84630ec41aa909081bf153c4968cad0762037a102ccb1195601b464e41f9815a036c05480370a9e186c36286650cea330c0fc8205195e45ec666420f998e45ec656420582f6451402a8d4521522b820fcccc10cea05ec7a38163034a0a1c66282bd195904860108b4681b702a401b812114a61fb43f780010c2a198433880db1981048601b8121198107160108b4a824300dc05481c503f224b40bd815b0a9e186c3ac86ad0de2199433a829f0c0e2e5c668883d1cc2048485641f9838a02a401b8cc10c3619d40bd805505be331a025c0010c5e01e40bc804a824305ec74e8f47071e0484134820f0ae6069c0d48d96838b02a401b80ad0fde1fb44498a530d46199433a8a5101b705ec74e816302c20484134820f0526071418a40ad815200dc65b8cc1078e192c30d86750cca05ec7a38121034a0504010813f047a02b45a540a9806e2e940548037149d02a601b80a901b6317a06fc6ad0d8a1acc8218ca081b700dc2a786c5195a45ec6628f9d198d036634a83ce815302a401b8c5e8187008459b40a9815200dc66285551f3a3b5a054c0c3006e0364054854f0d5a036c65188a7215a10d41fc83f30abe331206dc3c70b5a153c39186ad0a56181c06d80df114e42b421a83f907e20fcc23d855f19a6183474340df8c0e14ac0108ca7168a02e408181b708f6422c06f40db994a229c856843507f20ca466740d98152445c30383d90c360f1c00086650b5a18bc06c8adb1992276c72f8d4481b3186c332860707b2330c06c8981142a351206cc665030a3c22061c03701b2030c65c854f015214ac06d8e4d1945030e01b80a90186153c00081f9193e0d5479a89d7031e32f40db8d630c6239ac01a41f98daa00dc29580db1c9a3f8c0108f4d1689036e2958ca5114e10e4010907a8187030c34a80da8187329456980c3193d036e25a90ac81b300dc6608037015207e465b854f0daa036406d41f987360c3c010847b0e7e2d2a06dc52b1fc600847a6899081b300043178079030a012a061c3c70b4a10041088090815324c405489271f2624ac2958933004202e40db88c908f605c41438f40815302a44959117142a40146a340a98a9e1b542958fe300423d34464403781b200dc00380c30152222444a889103f2225c06d889f2236227444c8f370c2e19d20fcc299112a21a40038011001a22741e88f37113e19cc14483390409030e01b800711cd02a601b801501b2030c054829903f20a3c79e8eaf228e00b41d8847b0c32040c118428f800e0054147914d228e008475a88ca851f001c15083b1051e146414c817b1e6e354c33a83831aa20d1c71f842b11690a86003894683f3001c00a893b03f2001c00888e307620a842af896707a2258a150c95907a23cdc45d86750bbe36520fcc00703f2238c147c9511d6a008446941f987a23cdc47189530cea0ec486b40c3800e004400680150152030c0fc828910f210444a04289a236106c43541f981860a640038011001a00540fc828f051214644408d730856) (ReplayFast.packedGroup 6 0x1ab408c811f19b2252485683ff15e6012c07589ec823f05ec3ac8287004234247008fe916b904662ab86f10ad612a47a2852707061ed426b80c182f6453c2248758808300c401e8041006d02ee67e8fa71a05010630d80410d121b0c68285191f0a34ec8b6829b14022d240758afe808305ec3ac829b0d86342c08f8d34806300f40189081008231fc1d88d5d090a323a020c04112361b0c63582311901010630a86bf0a9e0ec41b69075017500c602a8037007a420463f854f0a46035c48e8031191a3ff416b8c6d20de27340758aca8063148c0188c6d1ffa323201ec041007a00dc53880c1023238c453a411982b6082c6a3866d00424582060c7c3148502362e584cb0df501060208037011a00dc01e804101820ec40358d5d0d0e11ec1c181190762153c674912b12b504668b58b0080d7082430d854d1aba351c344863708f607bc143815d00d503060208037011a420464540418182186c344803d008200dc08c820b1aca1a5c6a48287053608f40a0813f0042342c3a384a7061603a208cc0411a0d0306020805480db1ebc76140558c3619943448e7118ed00f601b8055007a299c538820b02b60f1c6a385a502f619b40759095141d01961e38d6b090a1dec1a68d5c807b00dc020805500ca00f43e18a40807b00dc02a804100ca01b43e1803c80db00dc02a804100ca297c036820b1a921a2c7e98e53028208f4143847b090a04fc3cc8a4b1c02444a036c7c31121019652f8a6b148e12cc82e80950fce008453f903d1441015602a803700da0ec4032854f0d8a0db467490751a3501b601b804100aa01b40608cd706a633ea060c54f0d5a336c67f894b215a433402580eb13dd01b603683b100ca42040608c6e80db0464105861b1a8e352434586890392098c6b282ed059e060403687c318e901b6036812483031f0c63441258fb61f642264119a10231e202ac055008200dc30d86890232082c6b28d47053605ec0468d0b1d5a343a08cc0550c36010401b81191a0e0ec46ae81251a3612146994125830219948af4119865a04641d88d5d024a34cc242916d13e904962a786c50c2a161c30d8675024a018c0c0cead1a6d04967568a048233186c33a89ef1cfa345479287931a25015602a8037011a010463b87c300a902361d880658c361a246b2828704161a2c11e8d490282153431b8d5d08f644f409f4055806e01540208065011a0ec430d905d1906431464c408d98f23fbc0758af480cb1eec7568c9680ab00dc02080552102320c63c8c9913a20ec4242884c80ab049402a8d0d192227fc1d8832f0129015602a8f330c360e3482e8c7880ab42044e84041806e0154020860700ca023408c818303020a4a0c1ca5d0b46295a0c0d0ab00d1046608c8a7c811b019404684e5149204662919134811b01940468119041612940c18355030225bc8158a448307224489b88a0823328f489b8a5a811b291c89b8a7c80cb019404681190c0e153c14786ad00d104663038cf71f4e33ba046c20b094a186c6a4868b0d12050411e8d65027e008414380e909e639d2034c355094a42b428383f9070627ca032c06900ca023427281190306148c1aa8187226a0e0c28386a90b5e324c0758d3f15a1060e3038523226a326a08cc523226a248a046c6070232148c046818683030c3c7bb838305110466105811922e220ac43a87d31fbe3524345861b0302060c13186891aca0a442264119924a14ac08c406580d2129403284e518e2157c6c983f501e241f2032c20b00ca218c18a83ad1b4d01a603481f909ca148c89a8c9683f304940fc89d1226e28120fccf3503f102361c18e6080d331bc89b8cf48083015401b804100d202341758a5514ce0ff403688a305363594307834a811b01a47a283830a4e0234105820f22ba22641aa906b05131ab4283420f89523c5c4b882f914b502367a28383113e398452c4069a10229044488a4700da28f2020c055011a0104034861b0d12359414d8ced06a6347a034c055008201a4107833900db0d54105806d07fa383442f86ad0d5210dc30785af1aca099c34b420f86a645c448d406990c631b2032d171122d0106020808d00aa00dc06b854f0c361ab4344806519d20a3c85680691a4e0a6c0f78b4901d62aaa034c3ff0a4639fc07580211519019630d867500ca01a4291820f1a4e39f44fa420f806239fc010899280d3220c8b6896880cb33dc73e89e28083015401b804100ca083c6414065806e01540208065006e015403483550512148c17490ad01d63bc2174c6a50d52350c6b5869f087200845a04289806e083e0db880b0da20394707406998de41743f3806907da11ec8ba406988720a22032c953124224fc29585db01d622ea020c0412102320a020c06503f100c61aa8079006600042a78e61028618ac3598e49070600c41be83ad00ce01a41a782f7008107e68408c90824b186c0fc4065841e019409283830afe0c3c1d6847b05d20d5479a905d0d6200841a7843913250ba6729828980422d62092cf3313c618a482e408d80aa00dc2548f4507060234092828905f2082c6a3817b01d62ea43748cf08513082c78b8d4702f627da092c4a905120ba409282f919250ba67a283831dca0eb429382e904160dec7308315862a271a1bdc9170e2e246a144cf45070612a4144812505f23214638862d0042))))) (q (q (q (ReplayFast.packedGroup 6 0x2532034c007001a3d1422a839b1109012e003800d0f7621fc1ec8946807b220444388750b46220a018c031149e00f4018803700960ec4034892d00e644b46514073807a00c4025892d04623282034c3b1125a01a465190c3197101a61188c9f194e01a465484851ca6045a034c7bb18b205ec0108b451ca603543ac404b806200dc02580690ab201046564069806232b401e8031194224b465b8523004239fc5a5404b807a00c401b804b018601a46588c9d195e01cc65a908d00da2b540908c5b015203ac4ea41218a4a32cc28f8aa680e720d441980d70b6201cc3ae8c5b07f23f7485640698a46181c25280b905aa061c1d683bb194e0d5403486a51a860d3c21a8ccf19a6332c1f8806d0fca104c56f40c3806e00c401e804b018605746588c9d19563834090415d9942148c0108cb7030205746648e0d169905760ae8b4f047201b42ec863b150a03ac4c8415d9c1a37c40ae89dd01d62b720c0ccd11c1a2d4a08bc0211689030e06b85b10f76030c6588833106a327465782051fba316a061c7bb0b62035c7728f45075a0e0c08b83550a0e1a943558d43069e030c21c8837107232ec65c82a318b9030e061914b0a0e1a9c2d0867102f63d1c3c18537004206942a58b50822f12a465384d30b95012e4948523009644d4499404b8a4624bc498892712560ff402589350bb218ec43b81170a463f8c0db86d102e211ec1438d5880971f543eb80d70b62406c7a2891507061c34151403d807a3cf4025803d00621b0c65b8183004201945a9404b807a1464018804b02333e14656404b8062331201ec03102320ec401e81f9030200dc025803103f2083c0ce4181806e2454497817b030107e608c803d00620ec401b8fe302e606040ce804b81d6012a0ceccc31dba2b620c0c931126a24bc2ec8edd115e03ac43b838d1b0a189201ec03d006200dc3ae8415094e35dc37d85ed198904660188037007a046410481f904c606040ce8289195d067682f8d7f0056067484d8276851305ec1448d7f01d6440a144c17b033a0a2482f8cac851300ac8818277894a148c6d3837f0776360c1cc905107e21164234856c8303332465890231afe148c0c0426398ce318c62d8c610bb2129482f8d7f0a460dfc56289c50706198a107cc5f02f63302104c03722de32b20fcc037126224a449a905f1afe45bc0159005033a21dc4978185065104663038cac807b00c465b8119007a00c40108b4b03070ec421c87bd198d047e21c87bc823300c401e83691d5a3312025ccc10bce276201ec031198200c465b804b007a00c408c8cad0062148c08f81c4830309dc4ee411f823e317c0bd806b0a9e351c2b98f0a82bb0124799411f98c633440bd806b0eb216dc72941198a4a3f8c6b18827004232b40db83d90646068c0ee81ad027e0c9c6618cc7169627642ec843900f21cd2025c03d006224c44958929126a1764291804b022f2454445806b8a9e394c378847b1c26453a025c523126a3f8c0db8d6307b205c40d18287035a17a48ac83c6807b00c401b8cad08aa3312018c04b006200f4035811714aa156437b8a6e822f226c5338a5501570d5481b8e61069a3f42035c03d1e7a012c018803d0d86299c02ac06514e9012e01e8055006e00c40258a5e80ab0154018803d006e01ac0558a5e8183008450d40ab815615ac53a916d01823e1426b89731c6a03ac50640c194f225e471a80eb142502ee0a08dc8815712a47a28383113629bc52a8a730f9a172c35385d70b42453a035c03114be00f428c80311f0a29ca02ac055006200f45218a5f14ce14ac03582d714aa226c0db905d00420d543e386b1143a355421c8ed080d7296c45087f90fee008482e835514461ac435587e70872217428383ed069e0fec1d94055806200f453985190aaa1ed47c08a3e806300f401b803100aa02ac79e83b10ab2357423d802d00d6408457240ab81560ec42ac861b000219046ae847b005a3ce41fc905d20962b1c37b8acc81570ec47ba904e80ab00f4018803700aa3cf4025861b0cca1a240558d0b02b60a6c8b68759169207bc0bd811d139203ac57940ab8c3619942a786ad1e7a012c3ae902507f2455c8a08c3e80ab00f401880550ab2010401b404b8ab2010681187b4806300dc01e8031008202ac02583b10d0e0e0c03580bb076201ac060829b0eb205ec4e580eb15f103064ab8d230462339205dc26b15fa0a6c3ac817b15f102ae01b803d006201042ab804b076215ac2a786871aba1b1435686c30156148405d895110ae215466f8355070a42b4205909881771434788851681570ec4035404b8156153c1d88d5d090a11fc34383830daa15ac03590750096212c05d802116b5012e28c826b0096008454840ab876201ac36183b10d0e153c83a8d5d08fe1bc436a856b015602ec0108b54817710e408b885307924262055c6050c0214d4421404b8872214c19f9098808300c401e80370082012c2a7861b0cca030434480bb000202ac68f829b03de2d243ac817b023a25440928af8815715ac78880aa81831ab40608cd519fa251472d869113d203ac57740c18aae1bc42548f450a4e0e0c0608d188097012c08c811e824b0d5401a411f9a160a6c3ac817b1a090466025856b0232148c26b8f8519e2258c73f802116dd04660bd8759053600842918ced16d639fc4af404b8a9e) (q (ReplayFast.packedGroup 6 0x6040188117015e01243678f5102420ec40b190a91819058e6bc8de71501048647c8bfd000a42a45544037830200c408b80af005e012401b80f101d63cf422c802b019e04841d8861b1aba1a2423d81630abe312c0d3d03902260b0a0b1cc1b182e2ac478e8be6806f06040188117015e0124367861b0a9e0f1c34486c50b5a069c7968453006e45ec23d838302c630648b58e7b1565069e30d868917ba2ff479e90a921962fea0c0c031022e00bc0db818f0a4a358c0b8818103f206dc0d34181806206dc292802f02e20a1c02481171ac63cf40c781a701d6186c34481ef0efa2ab2090c8f917fe2c845fc8aa917f602f42ec820d0e7900be0108049030202bc08b832d00620814103802f076221c48308f9f20f23bdc4d6845b11f900be10383b10c36153430a8d5d0cea1a242c086bf08f6048471b838322d608246f1829b1e4208f40f78759034a04fc0a08f3d005d08264d2803d17c5081e47c8bff13522fe488e8bdc840b02bc02481b70a4a3c047f1817103460a1c3e281ad03ba3554278813f078208f428283d300a621c438441a7858a0c644774181815e1b3c0188117009208140d38f3d0301081643890a91f3d069e01881b70c36153c34486c502420a740f8823d1ac63f8c777813e824326d45ff803d182902be024852302420e6c357879506fe421c057412180420124090852320be0b540c383bb05060e64089831701fd04860248117024200c403881810a4621c420e8b7101f2107405180af08ea12648a141818c3615341e386890b0216b40b1818116fe2e0c46c89950a1e1e2a0c0cf511d02180c0f881ef034a08f409f8141005e10747d2823308ea00ea017c4b70c8e12ec8038079005d058e3448be917ca2c6c5ba83bd225208345f3847b1b3e2a8a090d16f036e358c8998fe2822f0084018832d00920b7c36185631aee048408b91610d9e2fdc1d8816311fa262459180050532040c55690d10c31058e6ae8c0d08f617b47db86fa824300c416f8bf700420484438841d204e124407c80fd08ea43ca090c3b10ac6357423d8d9518123bf44d641179f3a3032024c181004200c408b8205009204841078183000a08241d8820716561ffc58d87bd090a0a6c7b98371079a069c36086c51ac218840f881ef02c60b4c17a420980622ffc5908aa917ba0a6c104420f806206dc292802102e2060c1438005041e0ec411c8ffd040e2cac6c88b26840f0ec421c87bd1d6a081c6bc42399836047c594420f8a4a06dc0b8828700422ffc5908aa90413363c103c0eb0d9d081608b8121009200c41cd85230f2a0dfc1dd84c7095a07e647e80eb000a2ab2090c1810092045c090803100422fdc1d890c51656067621c9001181d060e48288f92192230a090c0310736148c1bf847b0042394c59141178092045c01891651819045e018852107361abc0618f45092a13f4140842300420d0476684730a5a3032024c0490062045c00189ac822f00c447e40498092045c090818180623002090c3b100624314607411780623004024803107620da408b812122ca06044d9845b1205060601891651825048630a86bf065a26945f3803d1dee1e4a08bc3690f76434c3674049806204845fb80310c3619d434481170092301c5ef829b1396058a024c0310c361a2408b86150b0e148c0c08be1004201241358ffd03f1012630d86750d121c8402489b50fc626343f089b1135e0a6c6f18e530bb205940f78241047e12042dd81a7040d012630a85870c3619d41e38523009223fc60a8c1100f20a6c1f5847b0ffa0dfa024c5231e360a6c4828b2b009241620c0c0310c361a2408b87050a4606041e38d6b0c361a2433a802103063ff44d98c1b120644746094183830625ec4c684f71361060e0c18ab311524474557418383060a6c0f78163041a269a0c1cb2b09ee30620c0c0310a462a8c5f48be71ffa2f944068be2822f06dc6b18fe31c1e068c14381dd022d048601886c302423ab45fe41218062186c30a86890b0e04840c188fb17be26ac0ce8299030106764d58bdf11f61e2c60141838c2a161c29086c317c2060c010819d1e8a11540fcc3831366304c82c8902833b236423b8b0f22420e4c72941838c361a2429086c301ae0a640f781f1047a00840c18e1b08f60dfc6c08399034a03f409f8321063e14ba0c1c4350872366c5a8418196f63d141c189cb0cb9057610689de824306dc6b18fe31c1e068c1438fa3022f39b40f840c38a4e127c1bf838107760e5a018c01b006102a67838cc280e70ec42a7907508a500f61d88624806f1b8c1c18e36806300dc018803d00bf21a40758888807b00c401b803d154a03ac833403d806200dc01e887901d63aba01ec037007a00c400380111e7a01cc1d880a901d60084802802b01e2458445f88bb117211642d185d90f0e22b43c481b7031e1d2c3c0805f0f961cc2054c007001a21fa039c0731afe02a2039c87120be21ea01ec03d006201a600380151275012e3c9895c807b00f4018804b007a00c401b802100d203ac0038011116a22fc86488a480d300dc018836922ca01ca025c369000e003443e888522ca221c80084390f1900f60188037009601a401e887b015303ac30f403d8062001c008800d006e148c01e8ffd110a01ce075915a807b00f40759005117222b437a88be80d3001c36180691d5a) (ReplayFast.packedGroup 6 0x3a9a060c03100561e5c16f80a702b63e641268fda814f00ac01880a704f2039c06081ad003631b4644891d002a08c2060c02b0062029c13c80e71bd231dc1d88f3d04a638841438d4f0ace3ee46448c8b191e17a42ec85bb0e42354485d837121a22b2a053c02b014e01ac64640a7805600c40108181014e03045a181c98042159c0db8525022e415439c8ea90ec2139c3df41178f46416c3f540c1814e06040158031004202ec5a140a7830200ac0188567014e1b3c06084350e721e8c754847b0ec2139c3df8c7b20223cb2060cc8d036e03042b385250a2e42c44fd81171a59029e0c0802b0062159c3da80bb03ee081421a87390f462e7c64d83f908f6040c2a78f410a9a1c1c143828b052e19247108797047a08042c280a71a92351c64b81c904de15d2102c02b0062060405d81f702c62e7a0fbc007003624720c0c02b0d9a32320b2cf3d1c95058e2b38f63047a3e647108edf04020b1c6a482ff1cd5047e00d894c822f00347898fc11ec5039e1298e211d32353c2b380410f6a3f1c2be8aba818341a474b40bb8ede07dc744407b8c3619d403d823d1f32388410082871a9202ec0b2407b9ec610d403d87a28117353c129820101ce3882018c0c10062005401581170ac2094c5bb81ff04020a1c045827918fd045e68e80c1823e03040108a1c8183030408f8031002a10e40b1854f0daa0d243bd8a7a8183047c08b80c1023e00c408b802b14ca006c44b8df11c1a282c72b8a62823f00c400a8073006200ac08f8181022e342208fc117023e00ac0d6c27918ed047e08b8c7b023e06b468b802b013a10e4227878900d61b3c258825a823f1b340154117805600c408f8205002a045c68e42058056047c63f82791a3907de0db8e0f1ac62e54291824503ee051c44687b4823f00c40158205002a0d4c08f80151c9e00845448b671cae060a08fc523002a153c36a8f07023e15842ad801b1cfe259a08fc11f0f6908160158205040e008459e4207804209e45b4420582c600c400a802b040a148c7298489003639fc103806b1239081e5cc827911d9081621c8c8f04f2229c00d896a83f3005434e4181802a045a0b1c03100561b346f48c8d0aca36a408f80150d3a00846f48b6e823f00542a7869d0daa3c1c26b41178ac2094c08b406b836e14943b94031806201ac003801b127501ae015806b04a6158401882790da607fc1008287011631b2067c00700362502035c03119d5015675a8b68806300c400d8007129e001c44d8007001a00ac02a80211bd201ac15083b111a210e43de895e80d715846f4827904a6058c81c81ff1dbe0b1c01f887e80ab001c4ae403180aa00ac018806b0ac2094c36981ff04020a1c63f8db51a3101ae02a8d1c806300ac13c81b70a4a1b3401887730d9e29b436682790a9e1b14680917b1a51015601580cf00d6047c6f4818100aa297a0c0c02b0ac2094c08b802b1bd2008463b83b1167a10e43de8c8e823f29cc0678c8d00d600ac0c0811e835b00845b1411f9a120ec40c1811f1a6901ae035802b02c6148c2b0825303f63ee42f4820103fe0a1c6f4808b00422cf464484391e26323c4e681d307360e4a035c02b191a058c0c0852300d6060e0108b6880d734c469a8d2d0bb201aa0c0c5650d3a34b20b1c55b1fc9045e36981ff0402039e143808a819f00ac13c802b036e149436680310ee61b3c01086cd0a9e1b548a884f51a69024e74681411a91022e6c08d49034a435201fc523073600de072837e806300ac0db852502e20abc7f18d6307b2068c3e281ad1d263552015c03117da00c45198031005600dc00d808a806f00c401b811701ce058c00d80cf03f206040c1829b102a23e45fe861b0a9e0d542af8e610eb2360434487210d5a0cd40f881ef07f200fc04983f483072f7489788f283032ffc897890481cf00ac0738181003608220c0c0310a46058c0738187070644d408b802b0306008400d81811cc2240a0c0c52317b60a6c0c041838062148c0b180e7226a00dc60d40e78062148c0b1802b0306081400d80e710f21bfc24c86af1cd2104c404420580363dfa0c1c031022e058c01b802b030600845be85231ea2185400d80e7030211ec7a08be11656230c59285331cc1045e0158117040a081c00d86cf041321e407586fe840f045c018802b040e2fbc1d8803717ea0a7424580210c32040c58f42078f3a081608b803102c600ac00d8bf117ee07e61d8819d8a9e44ac47e41838062303208bc1b702c600dc0158e0f1ac6060c08b82c48307139471d4181963e2fcc89a80b91f422de20b1c0cf0f3a00c4600803102c6033c01b80210036060c0ce8181164106761aa843921322fda0c0d0c7165505ae0108b2882c700c4067802118022c8c00d81218a4639fc47e411786320c6c4178fba819f00c40158bf0815f06dc0b5408d8bda158c04683f4806f00ac067879d005600dc01880af019e2fdc1d8854f22563782067c03117e102be3038037803600dc018802b01162fc46008bf722fe23f2024c29901b900de00d802b006200dc7a283830092022e1ef8bf08093153c3568bf10f9a23f201bc02b00622fc46008b7d06620084591402f97ee30040ce8b228057006c01081810062045c0178049006e02bc07880eb1e7a033c22c8d79217e2ab4015800511fe240480385d91e1e022c39e40af806e))) (q (q (ReplayFast.packedGroup 6 0x83420483370d5a17ec048438f8a3a3d6c3f8808304690e0628a851310090dee6b9840f1afe2dc41cd83b71ade421c03f8dd086db004c37b435f841a1024787432f9d621b62159c5bd056624da182c51d060909062b28240860b37547028fc9063e1d0a159c5bd000a2b8a120c2b30a4209020f1c1931f36078c28885931d4a05b40fd8611065d078e7cd8193100a1fc43c8851502d23aac0f18147055e3ecc18281fe80cf040c033435b8e463a1a1a7c8311d3d0d2610a87f2868f121436543458a3a1d7c171833f8ff620041a3433d8ace17f20f3c3b903cd0a9e10d82a6856f0adc6254339800a21fa197c215028d079e0d981e700ed05a62c982b91f361fc48058fb302d20c140a342f184a20bc2194cdd91edd0c9e7738e790fd50c8e02d80ef00fa051a18ac42f08de10ca185cb8d0f450bfe071807685f321848a9814685ef051c4308fae85eb09442fb87de85e30ac40ff42ed881215da02bc347068a0d6c828404580ae0112174cb711d0a1d7a147c3ff1b763fe2064cf1b02fe0e4414740b38a3602cc17440c7825a031a01fc0c90a0600fa174c41f045e0d9c2ac8ebf0076026a139c6af0159093e892832b056e1d820ebc55f0bf902ce20f822f0dc202cc04d418d843e07ec3b6867905d2093c1754169831a04c40eb816883f73d6c0c98dcd0a22144c09782f102da07ec139814f08890bae7c88c4285d308947d2813285bf064415587c0818f0c7c06390e11da90b4e0d7819c859f0c4407485f909550ade27e84e3216506760b8819d02d90a8e210842c847f14940d785f7047e1d142a142a1843e37bc80f82511fb50a5e1aa891c85270e241e54291845637e2147cb1d0cdd09062f982408517087c0e8428987120e2c4fb428390c204c213cc3f91e0909de33c8fb1214a051a137c55d0a520adc2f7824084c7193c3ee425b8bda15741eb85491bca0f04275835e848313142ea4237887a08dc1dc83e1205e0d0211fc1af0a9108ee280851d08ae04d2107cb711ff6083a11cc46706c908ce20e90411e7e37cc1cf8dfa841f0e6c0298794840f416c228420588a2130a0fbc52b035e427c62441dd9d96057a0e4c29b1e35055e021815682b335443f3836f0d1a38620abc0a506ce05640ee8156835b20c426c419d831a0ad40a341818706208a0b5c32d17ad00ce001803282cb266c196886e82c73dec832415b8aaa2c5a0acc22f1c0d04865e88117803e00aa085cea3211211ec7ea405f80be3e52083c6090215020e155808281fb2dcc1988b1881cf11ec24388b31c01033e2e8865c817717d409140a787621b22049c56121b1022e23d8e8680f7148c2af851700f639a42848395211d01ee207833d211d01c61dd8daa80d708341de40698a52375a02fc0a1216100fe20980f8806f1e4c29084a31caa023408385ca806300ac5e9402f820636e2015c02b006228ca015c02b00be00c413c8be100be00ac053802b00d2017c018802f005600dc02f801b04a615840ff803f050e00c460488fd0f1626b2017cde9004200ba034c037006200ac034806b00f609e4038407b81162f9a035c06b17c101a6015803702b601a402f807184a6353c74c80e700f501a60158567006201045fb802b006200dc6068d4f04a6388479e8fb90bd20a1c00d856705520ec46078c09181623f41e685d908f616ec6ca87210cbe2ab201bc031006e28e401b803117e600c401b816b006200dc01580690126033c07e80710c0e02ec5f3407180e22f7207ec093019e0da40388be6819f01ac5f340938126033c3ce80fd0c0e2fda07ec09d17fa148c5c08c1b223243f47a081a508f6045a067c79d0762153c00d80ce81271e7400d856701260ec42a780cfa256240a049c04117f901a6018803700d2301201bc069006200dc5188a2d00362254018802b04f2039c51785610dee28d201bc03117e200ac0188069006e0ec400d83df033a300201bc0a700362fdc29185b911f60d5400d82530ac207fc1ef86d9070600da034c0310056017c0108069145a285c00d888f1c1a217451b83ff1cae281a034cbf100d2006c1ef80730125029e12985611dbe07fc13c8de92179024e00d83df02422fda034cde904a6008458f8b2b00361b4c32d88c304020d548638b211fea3c8c5b283fd1d2a0f3a02fcc0d006300ac01880a704a638840498279050e353c100801b00d2290c537805f1b69024e034802b014e37a413c803101ce094c7108d4f0402006c74c807b058e22540de80928183159c02040a780d229ca045c6cd00d602ec038c6cd039101a6015803100e2030400d80a700d2022a060c02b006201c46a78253014e056c74c80e700f6006c045800d0022001c45b80eb10fd01ee71085671f8e415c0b2859880e301ec015803100e2029c0608567008244147f683b119e2153c895801b12c501ee015803100e2029c03d80070036257203dc56700823cf42b38d091a5a34c41d8817b0ca23b741b890d1160501c60c1802b0062029c03880cf0d9e01ec00a8cea819f181c06784350f4611ec0608bbb1e820a7c69a40cf8c0e2eec0ad8163018300540674071814e00ac01880710d9e006c4ae800700f501c600d802b0062159c16f80a702b601c47108edf058e0c6418d81bd02b101c6015803105be03041718245049a01c42918147047606c420e873916e20c9c07e85430736) (ReplayFast.packedGroup 6 0xc5c13742d58a4a0b520b4c38102d1138e7de811689c314c406344dd9f1e045a26cc0d110ce1b7408b44cf803e00ac5bb8253026d02ae00480aa81cf0da40734045802e006402244cb9ae60e6c7228e8e8993214407580f31c5913162768c4e88ef14ac23b8f54898721146274461a092054c313846089771eb440644b792ce3cf44a044b59fee3092259cff7172512ae8b98ac2877b0a741de44a9801a153a021c0431b810c960f28542833f0c9418f819f0fe9106639785290831129e0028a908947064488844338bb205fc6c381c88817156c86d40d587ca0da42198bb3082a0354729840a88671de406ac415179e30dc51d83b1187610cc60f817b218a35743ac80d5187910ce51d8c3b076210541b490c51aba039c61e441582c603ac36f440b803a2cba1fec019165d0d6e28f8d7685e70bcc6f642d187f2313c39584090eba07bc60f829b18790b1616280c70a56145c20582d4858b14ac16240c786b6031c28e852b05a233aa1adc0c70a560d6c30382c486b7031c00d84330a36046c1ad83fd19862ee419880211e450ff6063801b06b6031c00d83df06a50d6e68c894f06aa23dc7c789f085a33e7413840c785a2105428d8c4f189a31145c7835b18a6031c55e80131f250d6e1fe85130a56122443285d91ab21b54143829d1f06009c42889d885a32e3c62684a10c0e105428d8c4f0a56314405c847b05a22af40fd80ad137e30ac007829d0a9e0d6a168c5d908121b9c7978f050e460e0c4df819305a112863038c52882b147461a40c78a3a30d428d8c4f0c0e14ac2508c51018e1052250c019188a0d4c1e4c009121d0e5e75283c883f714ac1cb819303f638ba1dec0a5026a313c1008e871d8e0ef224fc01109d9126e2af8e648923003c1a941a19a3a0d4c69840ff8042007c0d0811309f603fa098c14902610d261d8834888df007423744818f26314223fd0f5086e11fa048c01301210dc66288467171d023679e8a3b07620dc46bb8c510a3a0234018847b0de50dc679e8a3b07620da42b18abd204e10747fd8d95208a11ec36783710d7a18dc628825b065606943c28b3088ff002c439447d822e2ada23bc5c30f810bd62b082f484cf1324267858e83db07bc13381ec88e70d4c627446f802e2312236c273184908c6004823084f709ec0694467894e10ea0f1c1e303f7087c0fd424b8b2e166c41f824a88cb01ec62b445f9de605ec5ce445b803a28ea22ac5d90f510ffe1ff8074868704b41a1886085e315841784349802e28ea034c7b7031e01a217bc349054e0bda228ca67003600ac28e8a550056146c538851d07fa0084228422184422ddc539422188b600ac5398137843608842b08fb9026e07fa228c89b14aa299c42e8a1c83d7112406b844508aa28ec0f58523058a041400d82d714e2117c44d8a7314ea01ec14e85d9017e114405c8e670f3d07ae0f58a5e88bf112452741eb8892293c06b844908be122c14e845505ae29c474381eb0e41117e2228a7488ab00ac51d44498ace28ec015845508be3e647108edf14e611247dc83031c51117e51d845b84a629ca22aca3b08a73d7c015445186aa295216bca3b0036146c2ac844501663cf42288a7305ae02fc84b8a0d149e295450e8a75144e226c2928e63017a0a74082874088a3008451d4137826e0c0c7148e8c889f417c6bf82e8889b351401844499a9e3a347af81371f7111162228a3b0ac6181c52f905314dd111651d802b1db235da1f6c51b07d910ee290808d154d09fe14c8c26818b104c062427b84f609fc0994437804a001487a43618a1213fc828882284e30b141b0827088671cbc7cd8fc520fd0b1608b81b71fc6358c16a8e0f107e20ec7e282c4885f021c357818f0736021489d442d9c523f147c5821f207e0baa131c02b085a08b412d81b104c6008421742638056052c131442f8aba10b411685ed085e0c7c12485cd1b36166416082cb08d213842e584a71b8510be2f6855d0fba21840978da50df108b628d867f045a0a0a216c31b037a1cdc1eb8552878b17dc16a421d854a08743cb425d9f8a097216ac117036e14ec3df425d829619fc4c18dc5027e097409941f7832220ec0fb4271822e3f8c0db8fad107e20ec4c184bc848f0b246ee83c50b56091c13842ad9aca135a0c3c2d5030e0ed407683aa818f3a6c1568095018e008c7d681671daa06ba063ce9b081617246d98dab0a7e312401180c71075102e2e385c50b82102a0c2cc2d030a26e2215c8730032263a213c90f083f0064598441b80263ca220cc847055a3ba2206c20b0819105605a816e82470d642f88122881b368469e8a2482b3384424281588817383c6fb8daa87f71e4c28d808c87db128c2b183f71caa119422884fb08d90fae7349019083205546ee8c4a87d3155489c43e78236004475e43e1965e006448543c5887a2022056c5611fea009c1528ea50a4a028405683b5078908662928aa7043242c21e0c41107810f6633a866502f244343098d74879f034426e8f9700590f3600b85bc87970e6c762419b83363a846e943c99e56051a1e0c5231bea0efc42c86af09322072139c52304e50ede29087931ffa023480a83ef046d0ece22c8e670dc90e7629590a6847f0c6411f422782a2089a1cbc52b05ba21421cac7b105d902567a28ee509520afc04a853f0b9d01c624c80708123)) (q (ReplayFast.packedGroup 6 0x30d42fe89bf03c6086428f4039804e3cf462780390ace31446d790db0a3a1b3c5e9803f157a365410e805f1b6d00fe0138c4100223b742a781730d8a28943668a3b22f6314a01ccc5100723cf462780271882157c6158daf157a31346ca841d07e600fc28e8c5317a61dd41058b8f20c603ac4df403f846e023201ccc51007230ac79e8c4f0a4a127c5e940398abe36c2013c039004e020c01c8c35007e009c01c808708f612940359089050e019c6278abd18a22e3c7eb8411137d019e0488027010e129403585671b66031c8608031007e00e43038c5317222a4c0388066812300e40358027010e12942b38db3018e430401f832d0dbe181c62980930c36024462a4093807200fc1968027010e129403585671b66031c36f9089050e11ec3038c53147602dc7a0861b16660246390810a80d700e46158027010e1294196803f0072181c629852b00d6313c7128abd0dbe2f4c87d8b8e80d700fc01c8abd004e021c25280390c0e314c00980910bb22e44381806a812308342048027010e129401c860718a615ec1768287053a1c1c3b88da10966199c0b980c70899021e01f8039004e181c629852b1d460dfc70b80b90706313c62a8c2f15861764204820d00260e52041c07b18a101c63808d3e80cf00e4013860718a614ac883810b172100fe0138039007e02b4628403f804e02442528039007e021c51d8083012601c41c1857f211e0eb41da80c507d62cd44e18b9300ce244a049c0270122129423d803f0072020c029896d0c0e314c61b8b891852153c0b7829d0e463a1c6274071807200fc0138091094a01c473088da80e300e4041803f010e009c04884a508f628ec029896d0c0e314c295861b00e21c841f58aa70a120ed4063908f00620f742a085e90b7e0a74616890906aa033a048c03f004e020c02980390a560dfc05c838300e3030c61d403f8072020c01380930a5600fc00c80530c0e314c038908f012a0ed46c683dd08f602445538541018e17a40b1812308ae1dc2091c28704bd02561f5820502a9024e029852b030d00fe0298187007d020e041809180723142041c273004f009c01c8c4480af140c1fa83f708263a42022ca6f03d6289a013c027007300e404a827080730b1408b4027808a1b346298039054a0ae414380570556009c00a832d0a5631446c4851f02b606bc71185e90c362e3c39084890b7d00e60418044804f011461a805707ca00e4048802705722e3a013c6cd0a56009c3b88e0f0a26075417381a301d6132a048c6cd18a6122406b803900ae0aac1f2852b01060a1c152809101260e6c0c790b11d1e0e5c10b842881271b34629852b18a243040508a3b035e388c2f485bf0e421c8c2f286a309523de421540919b123142041c02700d31584628402f8bb200bc598403980ae0aac01c852b00d236cc6c4855b13862b0c627821120c63152034c3e70a32313c0008661137e2af47818c4c80731b341f2852b0f2a0e6c18790c103ea14642c9842f1ba210c401c834080af01142958c511b12024c063404598560114034852b0706209461a8f87100a0c3c03480c7092e15fc041824a808b01a40488c35008a015a048c09100d214ac00c812304962012091c0690a56048c627851b100e05cc4df800f0ead048e24889be812301a406180911da611cc2958844812301a42958805073a138462781fb01222af2061ce611225015e8608a3b105a05cc2958823070614744028b31003226fc321890e808b01a4295882307320d84416851d013a314486080bb03ee008c02b835902a201143f940698556048c0348c350a560612034c2ab00d203ac06189bf055601a409184150c361994295815302e6355c7b5820309da313c0008d4b0dde051426b8f8118a1051672d88f70722051429b40c3855601a409184150a56030a091c52b02450aae860803080d314ac03481238246003427682ab189d01a6034837d0a56058c061c4ed02de313a034c32d06e62e3c29580150662153c7b58f3b04020fe4034842706aa26fc47b8c4c80d3026c0c48c530186032c034437d808e048c61a43738a561b7c0c28ad71571092e270839d0a3a314c0fd8c4f186a2cc47838c4d09762af2041c3730a56020c06380e510a1020e62883e5008e43042b780310882048c04185a70a3d020e0c785130a5614b412580831d1d048e1f2852b0236045c860837d000e00444df87950d5e0e6c1dd84750682113c24a8123018620444898ecf004511d62118abc889f0e6c1bf84c71d1e0d641f4c0eb11550df6295811b022e0df41f48ffd13850fa6295811b022e13121bec52b0236045c860839b09be146426242ab8a56046c08b82299ffa31420b7cc3507d231420a9c16f055605b40d78c4d065a1e3c627818501d608a423b815305ca270a0a9c5a902a609e44df4185a1722af2067c9b9030a24241c880cf14550dc68738487121a000c4de40a3802e028c1c48c4c814728ec1d88e370d7a18dc0518a3b06d200642908b311c4a096c1b881a50f09028e62280a3189a2e3c2908dbd0985028e51d8e370d8a3e0c62289bf224e03ac55e405396e2028c7fd841d20be126407c847520a2014c1be40c58a0603120fdc0eb03f50ffe00983fe878b408c227437b841e0dea0cec4a303390e0629283c484e3148c1384241862e0902169c52505a50bd618c82f484df) (ReplayFast.packedGroup 6 0x1cbc112822b028e06d404b8021003614941c080b1012a145a058c05f043e08bc1128039083215a204bc0390042025c02f8f7d0a22144c28e851b0072017c3978d6305aa06dc0a38171130621041fb8057040d025e01c805f0036008418b8319012e0b4c17540ad856e0554209846b087a19f423c409780723f8c02f81270a4a00e40da817105fa04fa04ac511033a05b409682ea8123182408683f680d71474806405f822e00e601c802718820d240588095012e105401c809100d6009c62090c51aba314c23d85570ef20afc0dc84d501d100e604a8097012201ac0138c41007228ec01883b100be244c00390c518a602ac36180d480bf024404a8525004e310401c8a3b076201ac7fe870f218a35740738c528073025404b805f012201ac2b58039004e31040568bcd0a4a1de46d081bb18a600741438485163210e40e98d6917b23d842f4823d0b3e166482d8469089502b604b805f0122009c620801d0a4a1de46d081bb18a60a1c0568101118a001c091809722e602e2080c48501ae10e43bd81d30daa17a4307854916920eb442680c6815b12144848b2d000e394a04ac09500d6146c04b8091004e31047ab80ad14760b7c1d882d3044e25b40a88153004e31041d880970072242c0809131057e2eca0a9c0271882024404a806b0a363d5c0568a3b0762025c16f82d3044e37ac0a8c96d1376430c43940ad80d6146c7ab8525012a025c048802718821de40dd8c53033a1214113801d12da394c091898e812b01ac28d8f5700d6055c04a809780d602b404b8f5918a502b604b8c53012201ac0138c410d9e1b0c0568a3b0062434c75a841f0d3102b604b8c53004e02b43674145802e1c3a056c06b0d8602440138c41002e1c3c7204097812e02c403580ad0a363d5c7c090e481631494114806a815b02b403580270d9e14940588091004e310400b80191476042e75a8b3081631c3c7fe8912815b01ac0128097000e000c00280ad0e1e14947fe8bd8815b01ac28d80ad1eae25f2056c06b1eba055c4b640978122009c032c0651881017e0358f5f00d6156c86d805f0122009c085405f80be01ac7af80671869017e0f4806b01623d7c02f8017012e02b43bb40978122009c0358f5f012e042e3678e411881025e205806a80bf01ac7af8a3b0062025c006801100bd025e013809118821b340a8409180723112035c039188a01ac5e98091189e025c0138c41171e30d406fcdbd1899025e0488c4f004e310428e809701be000c3508b9112ea029c5c940df804a14747ab80271882265c4e086a101be10dc0c689b881bf121c4e186170f261c847218c52812f14747ab89bf0a3a02446278039004e310404b800b1d721a845c987931715025e28e8091004e310404b86a1171d025e28e8f57012200e40138c41012e28ec00b801d12220dc4876838d08721b6a04bc51d0122313c0138c41012e31446268abd171e0a2c3c982770cf2121c6158c53047e0ef204bc02718820ec428e8f570072439c23f891312220dc471f818d0f261b044848c5304da390a048c091028a000c06f8c4f00d6042c28e8097004e3104292880702e60644169815302b628ec00b890e82b70e3428e803d0d761bac29c85d90902314a0a9cabf214a24420a2c0df00d60244085851d004e31040a28a3b0762185486286bf18a600f43c98c5482a3431c6294145803a048e0138c410ef2314c2428e5312ea2cca085c027188200c400b877911e2314c00e8003090a394c58c40df8122313c2488c34812f0244023806b189e002c04b83531869025e04480950062005c478801d1abe2c6204ac51d012902460358c4f004e310406f80911346449c4dd851d1382270c04b80a78f26314a04bc401090a17646a0861d040207444dc4091989e037c200806b004e310404b80910326062c6298a25014e28ea048c027188200c45e78a250ef202441478c52812f313c06f8401011201ac0138c41012e00c45ea8da10ef20a1c6ad8c52812f05a41c7406b80d60034008809701bf035c06340cf87d221ca063c0831579017e02f8c50818726e4075847c812f01ac008800d189e046c01386cf012e314c013811b0d9e310430b8c510d121d24615805f957a017c4df4097804e31040358c4f012e196471f843508721b046b080c318a201ac0038015004e36846c583e08187001c14382bb1aca030a04bc529004e31041d683b1147606ec2a485ed18a101ae08d8027188201ac72086ce80d7025c19d82bf031614a462780b500d5031655c80eb137502e654180eb131d025e0138c4118a6121406f80271882313c62980c50172121408d8eb70d9e431c51d8a25081a05cc0638097019d031e5968593018d033e08d80cf08b6009c620810b04aa30b42f389b8821731542f389c2819f03ac23e8ac30ac20b82063cf951669031605c80271882314c23790c71475030e5968019121102e60138c4118a6121472940ad800e004445580b11211025616f833e8127111c1958e1d049d02460138c41071205ac0c98bd4810f0e2c34d880e80cf00540334083937e03ac5c74071871200fe00b8910807331442af8039007e009c8018c4080d713b46174039807230d201fc039186a149401f8039004e31040098009001e00540338c51121e26fc0518abd03261322033c70f002e00c201fc5670072009c6208c511b5e)))) (q (q (q (ReplayFast.packedGroup 6 0x313c6298c350222176462641118c0e314c14d820f004e07a4075810506aa02fc3cf410f8782313a080c51d06f5035e0868071189e035c5e9820b1e2e31340bd83d11dba031a06bc071189e310406b8101186a3144487855f014617f46299003189a0a6c00982930916031a080c51d1aee314c0388c4f01f331442af90791cca2af488f8c4c81af01c408680cd188203e401381010c361a24087811101ae056c61a8cbf018d056e6278089041a0b4404741118a9e044461a8e6106d644aa088cb8f0c2a195c024410f8a3a38440884101988203e4080851d000600146bb8c531c2235440638c531c120e0c2808abc8203002461a40f997a6313c003820b1fa6351c0868e33053605ec3678c5308ce3152066c10116ba056c06680f907be043c2a7861b0e461a243038b6b0536378c3ac8e831b0217fc4018b6502fa09840e182f2819b033407cc16b02b6008a066c10f02b6009c08b80f902da181c28e83c511ae2b0406684a70c6905b63038b5a81f32d54087811702b6009c28e83c51ffe1d6c066cb71083a08ec10780cd01f105ae00f8b3082d3146c3da416782a635da0adc01b1661054e01b83ec824712846204101966204045b283891cc2006c46841019662043c5aa81010a3a006c5b490790f261d6c7ff8b6a821f009c59e4101822e2cc2074c22f0b1902f600b88f0816301c405980950042006462080bd1e7a43bc28d8027016230a47ff8c1e81633cf4877810e812b3d7c058403f8cee00fa038c09500e2088c0748f5f022e2af42ac812281d301c47af810100e203a42ac8f3d022e04b65e7869d186d040603882231e7a3d7c08b86de80e303a404a85591e7a01c428d80b3020235dc00d8129025a054687c8ae4825b3cf404a80e900e2040428d85591aee04a46508f3d012a03a403881010a3615646bb81291ffe33b2094c01b07be04a437b801b07be3ffc69741298dee3302080cf3d186a02542ac81010247004c801410180e202cc55e407180e202540748f3d022e105408081171e7a043c614861b0cca3cf40919025186e1a4455c412398a63e9c61b410f8ab2400a080c11717a503a60868117004e308405980951e7a009c00d90f1003e185435f8a4318da39446444095804e31dc62081171ebe146c6bb8d0b195a3cf40598c410a36006c1598ffe80e302540808095004e01c400f8c2080e30254038801f171d01c604a801f1e7a30d407480950ab2400c0048071021e11ec01683cc821f146c088836f0d8216b414f80dc8203007c62040bd8bba314a04ac0e9004e025405e8c21004e146c79e8d770036114c05990f105ae185435f810122f62e62080c5591e7a009c63986f7192902f62ac809101d2146c0138c41147e2ec459c8d770206006c2298105016631f448c909718b62b2414e80bd0e750256074851b1e7a02540f482d7020231045d88299003602cc1598634820307a428d85591e7a009c05981011aee006c08788e10c6a2e5c37b909c821f0ec428d8f3d053218e44a18de7150d040605983b11e7a043c14c812316620d5c6f381a518a6040456180131875048e28d8f2d09160442087c5591e7a2e2487b86f71721025607480951762043c7af8b86821f3cf400d845305ae2e9c5d0823111bd02562ac809101d2146c0138095188235dc00d8453020a02cc494909705ae2d1c65a8ad5017a040c6ed409581d2146c2ac8f3d021e35dc00d845301662bb416b86151e5a1afc245809519520db4666410f81d202cc7af85591e7a30a455b836d185903a679e86cf01d200c4015810f024628ec62081290dbe00541118c2882530ec479e81270252437c0d28c5302023142093cb2d165e19dc5994123853200ac0188f3d147631041d881230dbe2cc4016810308f61862091c299078e3a047968d6102f6122c15681119aee314a087c0e9005604360138c2081d3007c05886cf0ab23cf4074810d028a4374620410d8ab20054086802721463102086c0150ab231045148559032a3132074cf3d01d22f3a080c4171aee0f5c2f688170f92055421e8ee281d33cf405886cf01d205146148e8102f630da074c027183d039e38e8bd481ab13a408740b19e7a088c08b86df1882045c79e8c350e3a313204acae122f6282201cc4491499009e01c80270f31017e12681fe804f009c02f8039004202540b3825d0161025606a8027012a00e402f872f026a1fd416c8147055e08d206ac03900be19fc058c05f007214947f1883b05a900ce3218fcf006502be62584432141025e27f85091f7d009e01c801b015e0f7c2a786c5012e007c0138a731a1213741448e36815f025c871805e812f00e402f872f1ac606dc1c08983028d025601c84dd0072007c01c805f012a025c01380af0162146c052867f06ce3df420c81b5056a067428a80210b123afc25f813b02220b3a058c03900be02bc05886791b8a0b4a05cc3a70846073a058c097012a02bc05c805f007214440588191036e0b4c16a87bb063212f46df84ff1df102e602f80d50a3a02e206ac03900be1cbc01386791efa371431881b500420ad4137819d059e145408840b98072017c39785110a26008405881910c620c74151809a8163017c01c812f029640a2057c039004200e402f8095015e0c7c0a58c4304ea3a22057c039003600e402f809505d60b740c886790a2202ba04ac03900be) (ReplayFast.packedGroup 6 0x58a094c6b51c8e4432081c46b01a5033616d84e280bf0ac402f40bd84a6353c09b811681273d941ec4081804e38dc6a88e111849001e0038c2a809f07640408fcc808b024c628403d803a00b6003802d0f3a001c0f48117007a007c027802d017a03ac022855f00d603340138c6d175a0a64081827319ae0ec430c8de708f60fec67640bd8abe04a479e851d0036399415b8517081e40e41d08f89073e403c1a780bc8253006c074c3df02a1035e7148282817b382c1f180bd05c618c205ec5990a7a260c430805a80e31044038402d817a00b40038117007a013c2af8f3d0036147473283f9019a186c70890790abe40e46bb8f89160a1c444af402d817a00b4003804f007a045c08d80d70c0e33b414d8fff1d06146c37e8273041a2b9206bc02d19ce02f406b804f0abe00f40038117019a335c1d880711aba33a423d83f507f60fe467690931d762b940758bac81af00b4003801f14aa001c08b803d003e111405e804f0abe3cf428e8e6514e20fe481c8f89040229d47878a6e817b035c0168007009e045c08d80cd004e31b44c48071003641e4645891d017a2b2a06bc02d000e045c01e801f004e006c06b8c6c805b013c2af8007007a007c01680e90203009c63b86f7191100b60278007007a007c01680e98202022e00d855f0d5e01041398e690dda0a02016c04f0abe001c00f802d14de1bdc52f402d809e157c01e854f0c2a1ab432b80710116341c0169141066a1dac1fc8af107ea03ac23d80491761022e2a7804f0abe001c37b83b1225641c2027c08b000e045c00d804f004e05ac646408b800e045c00d804f004e1444289851b0a3a3234675895d1a5a34c42a786f71cc21c8c68483832046054c1bf8bc9011634d2027c95d000e0f7c08b8005009e0d4467590471605013e00383df022e013c79e85590a3619fc575835d01d1013e00383df009e33ac003901d022d013e00383df022e00f400f8129009e14045814129807a07a401380bf18e233c467a8aeb19f20a6c07580f50bb2041422c879e809f035c1cf8b030a3a19ac075841d046608e40e5403d809e27ec01e8007022e013c00d81290ac60f7c4f28003131614041c18027096e25ac4b18433124505360cf8fb51c0a0ea48418e0306361b1a094c007022e00f402789e500d6262a027c007003600f40038117009e147483c8107820e0ce44c241078016000c45b404f807a001c08b8027061a013c28d910e809f00f400383df004e2fac02789e719ce24ec88e89e0809f013c0038167022d013e01e800707be009c5f581171aee119c0b282990a22007c12d83fb088a069423d8d7b19ad00f6094861b0cea041c013804f19ce00f463681c90c0e33b201ec129007a335c027c03d020e001c08b851d0c3619d40138d7702b6013c0e48265004e342c1e28bbc809f009c00381170a3a31dc7fb8c8c807b04a430a86bf0c36041c0038117004e0f940a6851d1aee056c01e804f02db007c521415b99123844697414d804e0f946368ce7009f185435f80010c5e186c3778675039205fc1c6910b1e361e8413286250c66013c1b7828d075e12e40e381ab091a16d433d410f804e157c0874129829a041c013812918ee075c6464129829a186c33a81070252144c2fe8d0503920994782902d1a1504a60a680011a96041c016815b0abe04a44a38e5b1a0904a60f48007022e35dc094416b9aee3ffc69a414d820e0534016861b0cea05ac4ac81c90c0e257a0b5c0011a96396c1aa802d02b6157c30a865703d2009c19a8e6107f20e0c1fa831308f612945cd80dd176d056e6968e5b12b905360838007003600046a58027052e3dc464441118036248c72d8c92821f39844914107820e009c4e64107800e045c087901d020e2782087c1070c36278400381171c2227f2083c0011a96041c087835513fa158c4fb83330dee0e0c18989ea821f001c00d887e820f186c3448007022e0a6c0f78759040205cc0a6810706aa21fa083c0011a96041c4fb8333071227aa083c32d000e045c30d8689053607bc100875902e6053405f800703d2045c14d85b1019a009c7ff801f13f6144c8118973020e04144ce81030e99040624782cb099a0fc206bc027078a0e6c1078b711c160a041f183d51ba235ba05ec027041a023c1fc849b191900b600d800781ae001c080810d06d200b401889a317aa048c88e80bc805b1284013845f021a0a6c61889c11c6a168c4be8c4f1e7a00b40b184a51d02265a080c10d000e035c080816718a504062918e25189e3144553851d189a30d44df8f870865001e06b800704e63142003c007002e035c3038c53020200c4088815b0536043c8b986df1e7a3d0c232415b804e0f2c60f41118062181c0138015021e2ad48b9827f170a408c25a410f8c0e314c14d8e8309561044427410181ae181c6298101021a0a6c087851b189e106c55e410f9ffe004c55e410181ae405c61a400781ae043c0038023020204446278c350c0e314c0868abd06be3132088c6070781001e011810f01ae181c6298027000e2f2c550857107822f3c5ea835f189d001e48780d7000e15c406b4007800e181c01383c11bea216462784a5070639840ad8c1e821f035c013846d01ae243c07a80230222181c087860718a60a6c7e9827317b1056e5e78e331711044630380b308b2043410786070166)) (q (ReplayFast.packedGroup 6 0x25b438e8039805601444dc4033806600d60158c508067005c015803310b201ec3578273070639a41fc803521de00ac00e8695005a0cdc61440358abe00cc6fa848f082209cc03d86af1cd20c542fb83f91fee21641c184a50932148c00b802b048e00d437f802b0d2a0cdc61a4035802e0be41a180408067005c0158033003a02c40168035185600e461c803f074201fc83b82f510c100fe0158033003a00b401a8c2b0a3a074410d8c390abe01ac6cc80af04a20be201ac01d005a00ac620855f002e00fc8778ff3007e00d401980b1002e00ac61c88610082051c17c81b300fa0c8c07883a307a60bfc18540418642086c775403f806a00cc0158c41016200742af8017004e03ac07a803f054230e410f80d50bda162c05f80ad03ce051a01ac03300563104058801d0abe005c013803501d600fc12082a0807f00b40158c2d185243ac37b4035803a00b40158c410abe005c8778ff3062e0bc419440338066157c79e801d000e0adc01c8017006a0e8201cc43d081e1ce201ac55f004e0ee403f839f00b6066c0d981e100ee0c04070854701c601ba003c02b000d00ce019801d00e2119c00b80eb0abe011c0158027189e314c01a8bcb18462ad4483806d183d00d60158c41006a082401c802b18822afc5508677018900e601580011a9604b4015836d1d86244201ac02d0056030c616836d185100ce00b802b0e1e00cc00b855f003a00e4367802b188230d4015801d005a01c4627855f01ce00fc33b812706aa0c1c40f88210a9e1b6455f8001078e194c356912b070e0e141b580350b5a05dc0ba8115075e050c1ad840718a60a5406e4039805a00ac47a8c2914523102019c02b004e307c2af81008057007c02e813b0072017c010803300e200ac02e9031009e0104171812e8073017c0198273004201c42af802b00ba40c415b82570072013c01380f501e6371c71485cd025e12bc04c83f480bb00ac02f8021006601c42af801b00ba018c0a58149207203cc0a3406380be0084016803300e2013c2af802b0036017403580f504e602bc0138039012204fc0de81b11162144413187e9020a0ecc257809707ea0f7c884405d80be00840198071005a013c2af802b207200e40578027012201740a58e290fba218408282e31baa2bb43f480011a96018c22c8097066a022c1fc84af07e9018e07b803280bb00cc01c805f004201c42af804f00ba0b8c11a827d0b360b2c07d405d827e069402f855f0042425c0198071005a013c01590390072009c0488e05025e2bb40b9819910c23eac30d8285016a19d42d5847102c239cc04b82cb0116054a01cc05f004200cc038855f009e03ac01c83f3003e00ac077903900c601042cd842103be38147394041849240c47a44039803e01741f784350056204c02f80210066006c027855f01d602f401687e915da01046608cad012a426401c40bd80360084016804f12590256010802d009e08c45274063805603bc714405d80be3664010803300e2119c2af804f004e007c0d34033803e017c010802d009e00cc0888051198100ce01580331aee1474010802d009e3282019c021005a013c0198ca10066017402f8021005a013c2af806313b633345288151001e2e9c020810f195e267c1aa83b106c5018e02f8021005a0144088405d80be0084016804f012a047a019c021005a013c013805d0066317a02ec021005a013c6604033809e00ac02e805f0a3a41e405e8141004200b400d8e390222017c010802b0a3a3fdc016804f0002185431786710d7e293c0bf803300c624a205ec0271f6a42147024097805a009c5a28ba1172e00e46548ca30e9e329204ac027138a0144630405f809e00840168cc480bb15640b480b0809f159c05e802100be0934122805d0182025408b82a7003e006c09e813b028e124c08180cd01ca07cc07f886105063ed4288809706160e8c24e805b1d4e013a072c0bd0042017408b805f0ace04f4122801b02060334249824d054e051c09d80c1012a1e5c3d584e31c0a14440f090b7061503363a9821f215e026c28880e50826081c3d1405d822e017400f844880bb017422981670042017c12682450f2e05bc7e180bd064e21040b580cd028d05be00d82dd085905ae0b3879700be0934013832103620b1c271852120d9059e10d821f0651017e2b3801f1f323b7c0158215043e059402f832882cb007c0158e291d16051a0adc0271846307c02889b6823f009c05e8021005a3162088c9d9017a26fa087cc2d003624ba028c00f0eaa043c0bf8391001e0142087c10f08f604447f5811e821f09e477383f50b22056c1c88019021d056e013802d18c9047e0138c77094a2e62088c15b0042056c088811f02ca02f469a4165805a0444663411f805a056c08f80bd1982158c0078f050dee0fe472a8cac823f158c0ad800f0a9e1ab408f86070bfa343a08fc563001e3c1437b8e5b07f2395408f415b989a04446298563001e3c1437b83f91caa31020a9c02718c21bdc62d4111801e054c14f811102fe0e4478d86750bc20142088cc4d004204420a9c11100420432088c027005a044462f802d02a3003c759817f19810446088802718420a7c0238c4d02fe0e4478d86750cde17843758d6d206a176462783cf1579044605e8f650cea044414f8f1b1a59044600780011a96009c08841379ebe) (ReplayFast.packedGroup 6 0x1e4c6158c5302b210cc6208f67030100b601b801b00462f4c08689bf005a1ad433290b517a500b601b801b18a2008c100802d189e146413585551f0a13e413383a6805b00dc00d810d004626fc628820b005a30aa01bc0370042001c01c804314e600dc08b851d00460104013804503ca1d7c115821f1c521cdc2b487b5005e013c27f84fd00c20d94705404f800e045c28e8023008201140f287370ad21ed4013810901da073c0e583db0171011608b851d004e381410f814c8087007c01b4039804600dc08b8041003e00e2020c51d004e443a01cc0370042001c0208023006e045c28e8dc5035a00e4013850b0b3a17dc08b8dc500860592020c037022e147401180270082010e115875e808300dc08b851d0072096402082570cd2008c46780270c6238a40988109039e0f6c2688457074e216c161837706ea3cc2020c037022e147401180270212072a01fc007149e29d45338a4302b2297a01cc037022e13f427f83651c1602ec0118060806f00dc5e9851d007200dc011802718a2043401e885b1856314c14d8305040207bc3428671137e07246264039988200dc01a8c51021a00f46158bd30a3a00e201ecc5120662f4a01cc159014d00de6288023137e043401b80390a4630ac7fe8f4b189d00e601b800d188230ac61887190a9e0a1c14d81a50d8a0af46294037821a00b62b08ba2804703ac0168117171e008c6208037022e00d45e99149121d00de00c802d022e00d400b8a3b00463104075810b171d00d60038c448047001c1cd802d022e03ac2b886af0a4631443ca837f017607742118023068203d40af88111d9e12b2016c51d006e1e4c01b9033005a055c627851d052203ac629845d202e001c0138105188212c45c5803500722e14611829d08a900e6003829b02b21ea42ec8c46806b001c5c584b1004e00d460e4037805a314201ac027020a00f43d485d9185900b6075801f004200b45399017005f34240038bbb00aa3472016c51d0522371406b80210086095c0de90390bee04fc28a83248057308408b8acb119e3232009cf5f189d001e015802700823084016802b000e00d40098c53006e31040468c34802700b40158c35006a157c009817b005e0044006802b1e7a313c0638abd053e44046ca402f8056009c6108041006a157c009869d002600ac0178f3d189e01040bd8c2b1ace004a017c02d005630d2016c02b005e004c0138c51184231342af802d03f230aa016c01302f600ac0168e350c7e111c7158c52805f00ac626802b002600540138051005e308461580339afa031a017c5670056004c00a80270d3a3082009c02b005e2af401f8007008a00ac01c8c410182148c51d803300262e3c6288607016e314c1648403166100fe015804e807300ac0038031147600fc1b480b1189e00bc61a8c4d00722af2022c03f005630d4022802b005e2af40038031005628ec62080b1189e00e46264045808a00d2027c03f1869011601f802b186a00ac00380310066148c89a803718a600f44228c4f005e2af4015841b185500fe00380310a3a013c2b38e6507f200ac01787ab157a08040f4803f18823cf451d803505ea011405b83b1189a2cc40479123121e0bdc08840458056147462087ab0ace399401a879318a63cf415b840f043600cc0038a3b004e011477f823d0ec2364c21a8b8f04262cc2022c02b0ace3cf4022404f800e00c40158f3d189e00fc6208c2b0a3a00cc04680f918a500fe00380310a3a00bc013901705d100be0038031005600bc01f8c41041e014a01fc02b000e00c4017904518a614041c1851d20f242bc51d8081185500f614d829f170d00be01a802b189a00ac0598c4f0066001c013803d016e1d4c857901f050e0bf4288802f188200fc0278c5304b63f9c0ed404f805602cc6278293186900fe01580b3189e001c01e80b70ea6407c17e90af0a2200bc620855f056e044c61c847b1b2610ec37280570b2a314c1d981550bb2122c24183c3007e03ac6958727074a051c3a887b90382154417d85eb0f66027c396403f80562e3a017c2870056001c51d802704e600dc89a83eb00ba314c16383b5064206fc017854508f61ccc1bc403d8abe00ac0598c4f004e00f4016832b088e449421f84c1007e31042918273006e44d42b7805d18a6041413f83b30bb21e9c1a687a4807f00ac61a8369005a449423d832b07f200ac05980890e161c6c004804f0032033a01ec02b185500e67288d4d0e2500ce015810c800f00ac626802700563084015803f17a600ac01c8f3d189e00cc013845f000e31040918df5094a11ec03d877f053e2e4a003c027005600cc22f80391e7a313c01f8369000e1b3c01e80db18a500f601c802b076e3142003c039006600f400e8006807b00ac79e8c4f0552314c2ec89bf0c661bc43338621025100e60158c3500a200cc01e80390ace017c015803f028a1a744d1403f807a00fa02fc02b02b50176015899700a22e22027c02b18a2157c02240418056313201fc017007d00e60158039185100fe01a8027006600fc28e9079068900fe015803f188221640198df5091e0eac1ee84a508f60efc29181230a8215142f481a50056056c0e68b8e807f00cc015803f185a270419e8c36807f00ac019803f1852009c0158c1f006626ec485872712da18543c586bf050e1a4c326403f8056))) (q (q (ReplayFast.packedGroup 6 0x11ec2f686c30f26362c00c8f268013000455e8035224e30d42919017073600645e9837f166200447f440038cea19946e586b5221a3f8413482cd05de3c32000c0070012000400683df022e00540068003001d003600180230051000e001800d001200040138023003a278449d8c6d053200aa00ec0090002045c1ef801d005a0da4019402d800e0074004894f003a002400083df00063904198802111990076004800107be000c08b811b004e0d540168e41003a186c06c8f1f0e2a31da00ec003005a0d54004800107be045c08d80271cc2186c30a80d90706195c00e84db0312323442d8c8e805b001c004800107be003430d8e61070600b41448cfa805b001c004800107be185432b802718fe00760018001022e1c5402485110725000e00380090002000c1ef800d022e00bc0198355003a27c447b8d18803b000408b800900060f7c006802f006600b41a986150a9a153c2c38581069600e400e80070006002400083df022e003401780330a9e0d2c2a685810c2a161c0168a73034200dc4fd403994be27ac683803780f208bc026401d8002045c004801d00060f7c006802f006639841c1835306aa009c291884513f2322c5dc88f71e8a135c7ff8d328067001c4ae894f128e0d4c291884512b500be003802d0002002400183df005e00cc4a78073113500ce003835501561c94043402f800e0034001800910fe02ac4f8402d803e0002001c01d001a0024000802700462eb4675893b18da278400186150d7e00ac143829b19da38f47008cd719ce11ec867402b8006045c08d878b1dee18d200ec023003a00a66508001022e008c4678cea803b001c004800107be045c007801589b2233c0d0400f801e001c004800d00461fa46628b4b125a32dc4ec8e0d1cc223dc661838b09ae0462006c00100420032007c02100010036079800d0002003c08b801501d638a400480270046007433e8f89025e144c0b9819710c210b40198fcb01960a141608c8d07f208f40168028803b000408b80270046080410f82250582059411e801c802b0004006800f0a1203ac08b831906360054100821f005614440958553037a150c184813e802b000408b801f0636003428480eb0aa6005428a8513026604d402c8139000e140c39b85451d1e379200ac00d0a120c6c0008553002a14440de8543005e0c0c0fe4033800e18c418e8421013500be00380eb001a140c000800f003e19f4284831b0aa600542888451007205cc0048085207200bc02d8383006e00cc1ef854f1c9a0cba01cc007000200242698027004640e439b8c8d005e3a3c1c18457006e15b41fc802d19d500de004802319d639844b34015801a000400f800f01d640e43da802f14e5003e2818117045a08bc21283170cfa1182006c0eb0012000408b80270046003407980151c52003c26c822f014a026c0b983f9027604e42ee8105006e32340168032806f001c2fb855509de0c42019c02319d500b61ef802d0e3e01d2016ce810a9e1fa473b400f8002045c075800d01e600540a581490046003c100821f025600ae0158007001200041ef8027004600b43f48cb701b2330a016c02d167a3bb4588402d800e00b45da88e71c1a2ee2016c00706623bb463f402b800e000408b8027004633ac66e8bad16aa328463686310fba10e47a984f519d90056000811701d60034079802700460d9c0078201043e005409f823d1b8e007600e8029800e33ac66e8bad16aa32842e68439005233b200ec007001200041ef83c70d1635ac5a580a9196d00560008117004600341b3800f044a03cc09e8001037a0592007c0071cba026a006c0070012000408b80270046034c13d803b0cfe212413a8173027e0c740d28c8d02c219d430d83df19d5002600d8001806a008c61a800100122f4c1728c4c801300040118c35001e0d4c627851b18a23e1462080ab1fd6243c24280a318a500060118c35001a30ac01a80010112002462880c71c820d4c7b384c28013022400480c7121e0cc420f4001821a00346158001137e001c620802301d61b3c01e870f028a019c51d8c331d6a0ff2000c035137e008c0448015186a008c0338000802b0a64063400181d602240008015006603f200ac353189e135c7c28b9306622cd2000c09d0032007451d80310c3600043ac8d811d061a240bb81750352080c08e81f104861a3c09287d10f9e1012006c089004600b406888670dba00346288027188200ac36b8287006e30d401c8015010600f672080348073001c620812100622c640a28ec1010500de2b08047026e00dc7b283d917a500de7ec8bce805b009c0448023005631442b0802d008e00dc0b180390ed22f3a01cc007006e00b40138089005631442b080390126048201cc02d0046011c01b816308e500de0168047004600346278c4118a240ec61a803505122cc4007862c805b008c61a800d006a313c620808901be031a006cc51004630d4006802d0072313c1e480368073219c06886dd17a500de1a98034805b00d400680230d3200dc086400d821a005c006802d0062008c61a803518a2005401bcff50ac20d4c0fc84d6805b3d7c10f8c5101420bd44df80f3029d003600b8023001a00c410f8c3518a237bc14380c918990036006817900d2194a011c0370036008c016811b0a3a055c6278c51006a043401e89bf189a) (ReplayFast.packedGroup 4 0x147480b885b020e003c7ff854f0c360f1c5828d330e0e1a242d28d5f0802083476481ed08c615d2007c4cf15b2330c6af81c4801b002c08b802700022c0c003912719d6405c1a2400b803e045c08d8007004e00040058221141a29cc8938a551dea1e4c01f400b8016045c003800300022bc46848005224e133c30d8cd7195a384428e87931a15002e08b8007000600040058b03099e2b640558ae50a3a05643c98b0480170ec408b80070006001489390c70d0e0e0c00581830013045c01080088017000c00280070a9e1b548938d5f10a60fe40e78ced0bba33a2004cb551b462daa003c00700022bdc01a8d1d099e32dc08b8003000a009c63f861b0012337428e8e110f26347a004c0070006000457b80351a3a00142a786ad022e046c7618e611a363c647c28cfb07123462001c0070006002400d894e80130024001895d099e24b4013891d000222dc08b912712761474025895f02b23ffc4a39017020d002600d8003921e005c48780271842000455e8035224e30d440d881918a200244df800b0c36000c018851d0f26314c7ff80651fea30aa004ca3b004e30840008abd006a449c61a8c51001231041d8800d002200c428e879318a612140ac86b9002630aa006c0071476002462083b100022af401a9127186a31448638d5d18a6)) (q (ReplayFast.packedGroup 3 0x10041068f291c4e3ae2005c793191e3e1463b90c702d900260038003000200246288abd224e001461a861b001630ac0068c4f0d86314c6268e351c222f4a006c0090006001c6288001157a449c61a800b02ba30aa005c0050ac2313434e8bd30a3a3d7c7fa8793189e31041a38c528013000c0128001022e002c291800d099e211400780e90012004c650400980060094000800f01d2045c0058523001a211408d80070022004c5728ce91dee357c20090930011004e2a7800700023bec1a54011800e000c0128001001e03a4006800b022e216c7ff917d160a0ffc676400f822e002c291800d108a001c00180250002) (ReplayFast.packedGroup 1 0x6009c0008007001204346468acb022e133c00291270236317c2a789890e0e1e4c647800b1916))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26758 : (runProg 6 (evenMask 217) (s26758,get4 s26758 0) p26758).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1.H4 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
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
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 24] [15] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [63] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 58] [15] 0 0 (by decide))
  have Z6163 := (m.poolC false [6, 58] [63] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6269 := (m.poolC false [10, 51] [15] 0 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 53] [63] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 53] [63] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 60] [63] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6635 := (m.poolC false [40, 53] [63] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h5 h9 h35 h50 h51 h57 h67 h78 h99 h116 h118 h119
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u14 := (R u78 Z671 78)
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
  have u52 := (R u51 (R u49 (R u35 Z2578 35) 49) 51)
  have u55 := (R u51 (R u49 (R u35 Z2587 35) 49) 51)
  have u59 := (R u51 (R u49 (R u35 Z2589 35) 49) 51)
  have u19 := (R u51 (R u49 (R u35 Z2591 35) 49) 51)
  have u80 := (R u112 (R u96 (R u78 Z819 78) 96) 112)
  have good : Claims4 f s26758 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z6264,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z1307,(R (R Z7029 u59 59) u118 118),Z1307,Z1307⟩,⟨Z2146,(R (R Z7546 u52 52) u116 116),Z2146,Z2146⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z395,(R Z6726 u118 118),Z395,Z395⟩,⟨(R u96 Z1457 96),Z7174,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2307,(R Z7668 u118 118),Z2307,Z2307⟩,Z3553⟩,⟨⟨Z724,Z6803,Z724,Z724⟩,⟨(R u96 Z1601 96),(R (R Z7280 u52 52) u116 116),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2475 112),(R Z7801 u59 59),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3845⟩,⟨⟨Z1107,Z6906,Z1107,Z1107⟩,⟨(R (R Z1923 u69 69) u97 97),(R Z7409 u59 59),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,Z2989,Z5519⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),(R (R Z6431 u19 19) u118 118),(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,⟨Z1342,Z7065,Z1342,Z1342⟩,⟨Z2176,(R (R (R Z7572 u19 19) u52 52) u116 116),Z2176,Z2176⟩,Z3328⟩,⟨⟨Z519,(R Z6746 u59 59),Z519,Z519⟩,⟨Z1487,(R Z7202 u19 19),Z1487,Z1487⟩,⟨Z2336,(R (R Z7691 u52 52) u116 116),Z2336,Z2336⟩,Z3620⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z6826,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R u96 Z1649 96),Z7312,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u119 (R u113 Z2718 113) 119),(R Z7824 u118 118),(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩,Z3871⟩,⟨⟨(R Z1146 u118 118),Z6943,(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨Z1968,Z7434,Z1968,Z1968⟩,(R Z3075 u59 59),Z5716⟩⟩,⟨⟨⟨Z186,(R (R Z6548 u52 52) u116 116),Z186,Z186⟩,⟨Z1372,Z7111,Z1372,Z1372⟩,⟨Z2225,(R (R (R Z7606 u19 19) u52 52) u116 116),Z2225,Z2225⟩,Z3412⟩,⟨⟨Z590,Z6764,Z590,Z590⟩,⟨Z1513,(R Z7224 u19 19),Z1513,Z1513⟩,⟨(R u112 Z2375 112),(R (R (R Z7718 u52 52) u116 116) u118 118),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3666⟩,⟨⟨Z989,(R Z6846 u59 59),Z989,Z989⟩,⟨(R (R Z1760 u66 66) u97 97),Z7340,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,(R u119 (R Z2834 u115 115) 119),Z5002⟩,⟨⟨Z1201,(R (R Z6966 u19 19) u118 118),Z1201,Z1201⟩,⟨(R Z2025 u99 99),(R (R Z7481 u59 59) u118 118),(R Z2025 u99 99),(R Z2025 u99 99)⟩,Z3132,Z5852⟩⟩,⟨⟨⟨Z309,(R (R Z6672 u52 52) u116 116),Z309,Z309⟩,⟨(R u32 Z1414 32),(R Z7147 u118 118),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2259 48),(R Z7638 u118 118),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3488⟩,⟨⟨(R u78 Z647 78),Z6783,(R u78 Z647 78),(R u78 Z647 78)⟩,⟨(R u96 Z1556 96),Z7247,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2410 48),Z7751,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3759⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),(R Z6875 u118 118),(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R (R Z1867 u99 99) u116 116),Z7374,(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,(R u113 Z2934 113),Z5417⟩,⟨⟨(R u96 Z1242 96),(R (R Z6995 u52 52) u116 116),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2073 112),(R (R Z7506 u52 52) u116 116),(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R Z3205 u118 118),Z6045⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z6288 u59 59),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1315,Z7042,Z1315,Z1315⟩,⟨Z2156,(R (R (R Z7552 u52 52) u116 116) u118 118),Z2156,Z2156⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z459,Z6731,Z459,Z459⟩,⟨Z1472,(R (R Z7182 u52 52) u116 116),Z1472,Z1472⟩,⟨Z2314,(R (R (R Z7673 u52 52) u116 116) u118 118),Z2314,Z2314⟩,Z3560⟩,⟨⟨Z747,(R Z6807 u19 19),Z747,Z747⟩,⟨(R u96 Z1605 96),(R Z7286 u118 118),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2481 112),(R (R (R Z7806 u52 52) u59 59) u116 116),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3854⟩,⟨⟨Z1119,Z6914,Z1119,Z1119⟩,⟨Z1930,(R Z7413 u19 19),Z1930,Z1930⟩,Z2994,Z5649⟩⟩,⟨⟨⟨Z159,Z6467,Z159,Z159⟩,⟨Z1349,(R Z7077 u118 118),Z1349,Z1349⟩,⟨Z2180,(R Z7578 u19 19),Z2180,Z2180⟩,Z3339⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z6750,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1499,Z7207,Z1499,Z1499⟩,⟨Z2341,Z7696,Z2341,Z2341⟩,Z3637⟩,⟨⟨Z922,Z6831,Z922,Z922⟩,⟨(R u96 Z1656 96),(R Z7318 u59 59),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u113 Z2725 113),(R Z7832 u59 59),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3880⟩,⟨⟨Z1162,Z6951,Z1162,Z1162⟩,⟨(R Z1975 u118 118),Z7441,(R Z1975 u118 118),(R Z1975 u118 118)⟩,Z3082,Z5745⟩⟩,⟨⟨⟨Z263,(R Z6564 u59 59),Z263,Z263⟩,⟨Z1395,(R Z7116 u59 59),Z1395,Z1395⟩,⟨(R Z2236 u99 99),(R Z7615 u19 19),(R Z2236 u99 99),(R Z2236 u99 99)⟩,Z3424⟩,⟨⟨Z606,Z6768,Z606,Z606⟩,⟨Z1517,Z7230,Z1517,Z1517⟩,⟨(R u112 Z2385 112),(R Z7724 u118 118),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3684⟩,⟨⟨Z1016,(R Z6858 u118 118),Z1016,Z1016⟩,⟨(R u51 (R u35 Z1771 35) 51),Z7346,(R u51 (R u35 Z1771 35) 51),(R u51 (R u35 Z1771 35) 51)⟩,(R u119 (R Z2839 u115 115) 119),Z5241⟩,⟨⟨(R u32 Z1212 32),Z6974,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2041 48),(R Z7488 u59 59),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3147,Z5870⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z6713,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1424 32),(R Z7153 u118 118),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2274 112),Z7644,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3510⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R Z6788 u118 118),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1560 96),Z7254,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2431 112),(R (R Z7756 u52 52) u116 116),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3764⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z6882,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨Z1871,(R (R (R Z7386 u52 52) u59 59) u116 116),Z1871,Z1871⟩,Z2942,Z5453⟩,⟨⟨Z1254,Z7009,Z1254,Z1254⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z7511,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3211,Z6092⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z6340,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1327,Z7050,Z1327,Z1327⟩,⟨Z2165,(R Z7558 u118 118),Z2165,Z2165⟩,Z3318⟩,⟨⟨(R (R Z484 u9 9) u14 14),Z6736,(R (R Z484 u9 9) u14 14),(R (R Z484 u9 9) u14 14)⟩,⟨Z1479,Z7187,Z1479,Z1479⟩,⟨Z2327,(R Z7679 u118 118),Z2327,Z2327⟩,Z3579⟩,⟨⟨(R Z774 u80 80),(R (R Z6813 u19 19) u118 118),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1624,(R (R Z7301 u52 52) u116 116),Z1624,Z1624⟩,⟨(R u113 Z2507 113),(R Z7811 u118 118),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3861⟩,⟨⟨Z1126,Z6921,Z1126,Z1126⟩,⟨Z1943,(R (R Z7418 u19 19) u118 118),Z1943,Z1943⟩,Z2998,Z5692⟩⟩,⟨⟨⟨(R Z163 u3 3),Z6492,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨Z1354,Z7088,Z1354,Z1354⟩,⟨Z2185,(R Z7589 u19 19),Z2185,Z2185⟩,Z3375⟩,⟨⟨(R u67 Z546 67),Z6754,(R u67 Z546 67),(R u67 Z546 67)⟩,⟨Z1504,(R Z7213 u59 59),Z1504,Z1504⟩,⟨Z2346,Z7709,Z2346,Z2346⟩,Z3649⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z6836,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨Z1730,(R (R (R Z7326 u19 19) u52 52) u116 116),Z1730,Z1730⟩,⟨Z2750,(R (R (R Z7840 u52 52) u59 59) u116 116),Z2750,Z2750⟩,Z4836⟩,⟨⟨(R u119 Z1181 119),Z6956,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u35 Z1990 35),(R (R Z7462 u52 52) u116 116),(R u35 Z1990 35),(R u35 Z1990 35)⟩,Z3105,Z5801⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u14 14),(R Z6624 u59 59),(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,⟨Z1399,(R Z7123 u118 118),Z1399,Z1399⟩,⟨(R Z2240 u99 99),(R (R (R (R Z7621 u19 19) u52 52) u59 59) u116 116),(R Z2240 u99 99),(R Z2240 u99 99)⟩,Z3434⟩,⟨⟨(R Z614 u80 80),(R (R Z6773 u52 52) u116 116),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u32 Z1523 32),(R Z7236 u59 59),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 (R u78 Z2389 78) 112),Z7731,(R u112 (R u78 Z2389 78) 112),(R u112 (R u78 Z2389 78) 112)⟩,Z3703⟩,⟨⟨Z1029,(R Z6864 u118 118),Z1029,Z1029⟩,⟨Z1818,(R Z7351 u59 59),Z1818,Z1818⟩,(R u119 Z2876 119),Z5283⟩,⟨⟨(R u32 Z1219 32),Z6979,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2050 48),(R Z7494 u19 19),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3155,(R Z5979 u19 19)⟩⟩,⟨⟨⟨Z336,Z6717,Z336,Z336⟩,⟨(R u96 Z1440 96),(R (R Z7160 u52 52) u116 116),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2281 112),(R Z7650 u59 59),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3521⟩,⟨⟨(R u78 Z706 78),(R Z6793 u19 19),(R u78 Z706 78),(R u78 Z706 78)⟩,⟨(R u32 Z1575 32),(R (R Z7266 u52 52) u116 116),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2435 112),(R (R Z7761 u59 59) u118 118),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3817⟩,⟨⟨(R (R Z1094 u69 69) u81 81),Z6891,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z7395 u59 59),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,Z2962,Z5463⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R Z7016 u52 52) u116 116),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R (R Z2131 u73 73) u97 97),(R (R Z7525 u52 52) u116 116),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,(R u119 Z3251 119),Z6140⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),(R (R (R Z6425 u19 19) u52 52) u116 116),(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,⟨Z1337,Z7056,Z1337,Z1337⟩,⟨Z2169,Z7565,Z2169,Z2169⟩,Z3324⟩,⟨⟨(R u78 Z504 78),Z6741,(R u78 Z504 78),(R u78 Z504 78)⟩,⟨Z1483,(R Z7197 u118 118),Z1483,Z1483⟩,⟨Z2332,Z7686,Z2332,Z2332⟩,Z3615⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z6821,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1644 96),(R Z7307 u19 19),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u113 Z2556 113),(R (R (R Z7818 u52 52) u116 116) u118 118),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3866⟩,⟨⟨Z1138,Z6934,Z1138,Z1138⟩,⟨Z1955,(R (R Z7428 u52 52) u116 116),Z1955,Z1955⟩,(R Z3047 u115 115),Z5708⟩⟩,⟨⟨⟨(R u67 Z174 67),Z6507,(R u67 Z174 67),(R u67 Z174 67)⟩,⟨Z1358,(R Z7093 u59 59),Z1358,Z1358⟩,⟨(R u35 Z2204 35),(R Z7594 u19 19),(R u35 Z2204 35),(R u35 Z2204 35)⟩,Z3385⟩,⟨⟨(R Z561 u73 73),(R Z6759 u118 118),(R Z561 u73 73),(R Z561 u73 73)⟩,⟨Z1509,(R Z7217 u19 19),Z1509,Z1509⟩,⟨(R u48 Z2351 48),(R Z7713 u118 118),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3660⟩,⟨⟨(R u67 Z968 67),Z6841,(R u67 Z968 67),(R u67 Z968 67)⟩,⟨Z1749,Z7335,Z1749,Z1749⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7847 u118 118),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z4903⟩,⟨⟨(R u119 Z1189 119),(R Z6960 u19 19),(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨(R u119 Z2013 119),(R (R Z7476 u52 52) u116 116),(R u119 Z2013 119),(R u119 Z2013 119)⟩,Z3121,Z5816⟩⟩,⟨⟨⟨(R u78 Z293 78),Z6644,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1406,Z7134,Z1406,Z1406⟩,⟨(R u48 Z2249 48),Z7633,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3446⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u14 14),Z6779,(R (R (R Z639 u5 5) u9 9) u14 14),(R (R (R Z639 u5 5) u9 9) u14 14)⟩,⟨(R u96 Z1546 96),(R (R Z7242 u52 52) u116 116),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2405 48),(R Z7743 u118 118),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3710⟩,⟨⟨(R Z1041 u116 116),(R (R (R Z6869 u52 52) u116 116) u118 118),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1857,Z7359,Z1857,Z1857⟩,(R u113 Z2927 113),Z5312⟩,⟨⟨(R u96 Z1235 96),(R (R Z6986 u52 52) u116 116),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2065 112),(R (R Z7499 u19 19) u59 59),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3163,Z5997⟩⟩,⟨⟨⟨Z354,Z6721,Z354,Z354⟩,⟨(R u96 Z1450 96),(R (R Z7165 u59 59) u118 118),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2292,Z7664,Z2292,Z2292⟩,Z3528⟩,⟨⟨(R (R u78 Z719 78) u80 80),Z6798,(R (R u78 Z719 78) u80 80),(R (R u78 Z719 78) u80 80)⟩,⟨(R u32 Z1581 32),(R Z7273 u118 118),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2471 48),(R Z7768 u59 59),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3829⟩,⟨⟨Z1101,(R Z6899 u59 59),Z1101,Z1101⟩,⟨(R Z1918 u97 97),Z7401,(R Z1918 u97 97),(R Z1918 u97 97)⟩,Z2978,Z5501⟩,⟨⟨(R (R Z1301 u73 73) u81 81),(R (R Z7024 u52 52) u116 116),(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z2136,(R Z7541 u118 118),Z2136,Z2136⟩,Z3256,(R Z6163 u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),(R (R Z6269 u52 52) u116 116),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1309,(R Z7030 u118 118),Z1309,Z1309⟩,⟨Z2150,(R Z7547 u118 118),Z2150,Z2150⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R Z403 u80 80),Z6728,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u96 Z1458 96),(R Z7175 u19 19),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2309,Z7670,Z2309,Z2309⟩,Z3555⟩,⟨⟨Z735,(R Z6804 u59 59),Z735,Z735⟩,⟨(R u96 Z1602 96),(R (R (R Z7281 u52 52) u59 59) u116 116),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2477 112),Z7802,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3847⟩,⟨⟨Z1112,Z6907,Z1112,Z1112⟩,⟨Z1924,Z7410,Z1924,Z1924⟩,Z2991,Z5597⟩⟩,⟨⟨⟨(R (R u67 Z139 67) u99 99),(R Z6440 u19 19),(R (R u67 Z139 67) u99 99),(R (R u67 Z139 67) u99 99)⟩,⟨Z1343,(R Z7066 u59 59),Z1343,Z1343⟩,⟨Z2177,(R (R Z7573 u19 19) u118 118),Z2177,Z2177⟩,Z3331⟩,⟨⟨Z522,Z6747,Z522,Z522⟩,⟨Z1489,Z7203,Z1489,Z1489⟩,⟨Z2338,(R Z7692 u118 118),Z2338,Z2338⟩,Z3632⟩,⟨⟨(R (R Z907 u17 17) u50 50),(R Z6827 u59 59),(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R u96 Z1651 96),(R (R Z7314 u52 52) u116 116),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u119 (R u113 Z2719 113) 119),(R Z7826 u118 118),(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩,Z3872⟩,⟨⟨(R Z1147 u118 118),(R Z6946 u19 19),(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R Z1971 u118 118),Z7437,(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R (R Z3077 u52 52) u59 59),Z5724⟩⟩,⟨⟨⟨Z187,(R Z6551 u118 118),Z187,Z187⟩,⟨(R (R Z1385 u19 19) u59 59),(R (R Z7112 u52 52) u116 116),(R (R Z1385 u19 19) u59 59),(R (R Z1385 u19 19) u59 59)⟩,⟨Z2227,(R Z7611 u19 19),Z2227,Z2227⟩,Z3417⟩,⟨⟨Z591,Z6765,Z591,Z591⟩,⟨Z1514,(R (R Z7225 u19 19) u59 59),Z1514,Z1514⟩,⟨(R u112 Z2376 112),(R (R Z7720 u52 52) u116 116),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3668⟩,⟨⟨Z1003,Z6847,Z1003,Z1003⟩,⟨(R (R Z1761 u66 66) u97 97),(R Z7341 u59 59),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,(R u119 (R Z2835 u115 115) 119),Z5028⟩,⟨⟨(R u32 Z1203 32),(R (R Z6969 u19 19) u59 59),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2030,(R Z7482 u118 118),Z2030,Z2030⟩,Z3141,Z5859⟩⟩,⟨⟨⟨Z310,(R Z6680 u118 118),Z310,Z310⟩,⟨(R u32 Z1418 32),Z7149,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2261 48),Z7640,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3491⟩,⟨⟨(R u78 Z648 78),Z6785,(R u78 Z648 78),(R u78 Z648 78)⟩,⟨(R u96 (R u78 Z1557 78) 96),Z7249,(R u96 (R u78 Z1557 78) 96),(R u96 (R u78 Z1557 78) 96)⟩,⟨(R u112 Z2428 112),(R Z7752 u59 59),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3760⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R Z6876 u59 59) u118 118),(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R (R Z1868 u99 99) u116 116),(R Z7375 u59 59),(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,(R u113 Z2936 113),Z5436⟩,⟨⟨(R u96 Z1244 96),Z6998,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2074 112),(R Z7507 u118 118),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R Z3206 u118 118),Z6047⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z6304,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1316,Z7045,Z1316,Z1316⟩,⟨Z2159,(R (R Z7554 u52 52) u116 116),Z2159,Z2159⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z474,Z6732,Z474,Z474⟩,⟨Z1476,(R Z7183 u118 118),Z1476,Z1476⟩,⟨Z2315,(R (R Z7675 u52 52) u116 116),Z2315,Z2315⟩,Z3561⟩,⟨⟨(R Z771 u80 80),(R Z6808 u19 19),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u96 Z1606 96),(R Z7290 u59 59),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2482 112),(R (R Z7807 u52 52) u116 116),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3858⟩,⟨⟨Z1121,(R Z6915 u59 59),Z1121,Z1121⟩,⟨Z1931,(R Z7415 u19 19),Z1931,Z1931⟩,Z2995,Z5652⟩⟩,⟨⟨⟨Z160,(R (R Z6469 u52 52) u116 116),Z160,Z160⟩,⟨Z1350,Z7083,Z1350,Z1350⟩,⟨Z2182,(R (R (R Z7582 u19 19) u52 52) u116 116),Z2182,Z2182⟩,Z3351⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R Z6751 u19 19),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1500,Z7208,Z1500,Z1500⟩,⟨Z2342,Z7705,Z2342,Z2342⟩,Z3639⟩,⟨⟨Z924,Z6832,Z924,Z924⟩,⟨(R u96 (R Z1658 u80 80) 96),Z7319,(R u96 (R Z1658 u80 80) 96),(R u96 (R Z1658 u80 80) 96)⟩,⟨(R u113 Z2726 113),(R (R (R Z7834 u52 52) u116 116) u118 118),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3881⟩,⟨⟨(R (R Z1173 u19 19) u55 55),Z6952,(R (R Z1173 u19 19) u55 55),(R (R Z1173 u19 19) u55 55)⟩,⟨(R Z1976 u118 118),Z7443,(R Z1976 u118 118),(R Z1976 u118 118)⟩,Z3088,Z5760⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u14 14),Z6567,(R (R Z268 u5 5) u14 14),(R (R Z268 u5 5) u14 14)⟩,⟨Z1396,Z7117,Z1396,Z1396⟩,⟨(R Z2237 u99 99),(R Z7617 u19 19),(R Z2237 u99 99),(R Z2237 u99 99)⟩,Z3427⟩,⟨⟨Z607,Z6769,Z607,Z607⟩,⟨Z1518,(R (R Z7232 u52 52) u116 116),Z1518,Z1518⟩,⟨(R u112 Z2386 112),(R (R Z7725 u59 59) u118 118),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3697⟩,⟨⟨Z1017,Z6860,Z1017,Z1017⟩,⟨(R u51 (R u35 Z1773 35) 51),(R (R Z7347 u52 52) u116 116),(R u51 (R u35 Z1773 35) 51),(R u51 (R u35 Z1773 35) 51)⟩,Z2840,Z5245⟩,⟨⟨(R u32 Z1215 32),Z6975,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2045 48),(R Z7489 u19 19),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3152,Z5871⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z6714,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1426 32),Z7155,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2275 112),Z7645,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3512⟩,⟨⟨(R u78 Z702 78),Z6790,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u96 (R u78 Z1561 78) 96),(R Z7255 u59 59),(R u96 (R u78 Z1561 78) 96),(R u96 (R u78 Z1561 78) 96)⟩,⟨(R u112 Z2432 112),(R (R (R Z7757 u52 52) u59 59) u116 116),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3810⟩,⟨⟨(R Z1090 u81 81),(R Z6883 u59 59),(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1873,(R (R Z7387 u52 52) u116 116),Z1873,Z1873⟩,Z2946,Z5455⟩,⟨⟨Z1255,(R (R Z7010 u52 52) u116 116),Z1255,Z1255⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z7512,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,(R (R Z3236 u55 55) u59 59),Z6108⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z6348,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1333,(R Z7051 u59 59),Z1333,Z1333⟩,⟨Z2166,(R (R Z7559 u59 59) u118 118),Z2166,Z2166⟩,Z3319⟩,⟨⟨(R u78 Z497 78),Z6737,(R u78 Z497 78),(R u78 Z497 78)⟩,⟨Z1480,(R Z7189 u19 19),Z1480,Z1480⟩,⟨Z2328,(R (R Z7680 u59 59) u118 118),Z2328,Z2328⟩,Z3589⟩,⟨⟨(R Z775 u80 80),(R (R Z6816 u19 19) u59 59),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u32 Z1633 32),(R Z7302 u118 118),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u113 Z2508 113),(R Z7815 u59 59),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3862⟩,⟨⟨Z1127,Z6929,Z1127,Z1127⟩,⟨Z1946,(R (R Z7421 u19 19) u59 59),Z1946,Z1946⟩,Z3035,Z5704⟩⟩,⟨⟨⟨(R Z164 u3 3),Z6501,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨Z1355,(R (R Z7089 u52 52) u116 116),Z1355,Z1355⟩,⟨Z2188,(R Z7590 u19 19),Z2188,Z2188⟩,Z3378⟩,⟨⟨(R u67 Z547 67),Z6756,(R u67 Z547 67),(R u67 Z547 67)⟩,⟨Z1505,Z7214,Z1505,Z1505⟩,⟨Z2347,(R Z7710 u59 59),Z2347,Z2347⟩,Z3651⟩,⟨⟨(R (R Z933 u66 66) u81 81),(R Z6837 u59 59),(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R (R Z1735 u33 33) u50 50),(R (R Z7327 u19 19) u118 118),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨Z2754,(R (R Z7841 u52 52) u116 116),Z2754,Z2754⟩,Z4848⟩,⟨⟨(R u119 Z1184 119),(R Z6957 u59 59),(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R Z2001 u55 55),(R Z7463 u118 118),(R Z2001 u55 55),(R Z2001 u55 55)⟩,Z3108,Z5812⟩⟩,⟨⟨⟨(R u78 Z287 78),(R (R Z6632 u52 52) u116 116),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1401,Z7125,Z1401,Z1401⟩,⟨(R Z2241 u99 99),(R (R (R Z7622 u19 19) u52 52) u116 116),(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3437⟩,⟨⟨(R Z616 u80 80),(R Z6774 u118 118),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u32 Z1530 32),Z7238,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 (R u78 Z2390 78) 112),(R Z7732 u59 59),(R u112 (R u78 Z2390 78) 112),(R u112 (R u78 Z2390 78) 112)⟩,Z3704⟩,⟨⟨Z1036,Z6866,Z1036,Z1036⟩,⟨(R u35 Z1820 35),Z7352,(R u35 Z1820 35),(R u35 Z1820 35)⟩,(R (R Z2892 u116 116) u118 118),Z5284⟩,⟨⟨(R u32 Z1221 32),(R Z6980 u59 59),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2058 112),(R (R (R Z7495 u19 19) u52 52) u116 116),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3156,Z5983⟩⟩,⟨⟨⟨(R u67 Z343 67),(R Z6718 u19 19),(R u67 Z343 67),(R u67 Z343 67)⟩,⟨(R u96 Z1444 96),(R (R (R Z7161 u52 52) u59 59) u116 116),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2285 112),Z7651,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3522⟩,⟨⟨(R u78 Z714 78),Z6794,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u32 Z1577 32),(R Z7267 u118 118),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2436 112),(R Z7762 u118 118),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3823⟩,⟨⟨Z1095,(R (R Z6895 u52 52) u116 116),Z1095,Z1095⟩,⟨Z1899,(R Z7398 u19 19),Z1899,Z1899⟩,Z2965,Z5480⟩,⟨⟨Z1281,(R Z7017 u118 118),Z1281,Z1281⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z7529 u59 59),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,(R u119 Z3252 119),(R (R Z6148 u52 52) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),(R (R (R Z6427 u19 19) u52 52) u116 116),(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,⟨Z1338,Z7060,Z1338,Z1338⟩,⟨Z2170,(R Z7566 u59 59),Z2170,Z2170⟩,Z3325⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R (R Z6742 u52 52) u116 116),(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨Z1484,Z7199,Z1484,Z1484⟩,⟨Z2333,(R Z7687 u59 59),Z2333,Z2333⟩,Z3616⟩,⟨⟨Z883,Z6822,Z883,Z883⟩,⟨(R u96 Z1645 96),Z7308,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 Z2557 113),(R (R Z7820 u52 52) u116 116),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3868⟩,⟨⟨(R Z1143 u118 118),Z6936,(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨Z1957,(R Z7429 u118 118),Z1957,Z1957⟩,(R Z3049 u115 115),Z5712⟩⟩,⟨⟨⟨(R u67 Z175 67),(R (R Z6512 u52 52) u116 116),(R u67 Z175 67),(R u67 Z175 67)⟩,⟨Z1359,(R (R (R Z7101 u19 19) u52 52) u116 116),Z1359,Z1359⟩,⟨(R Z2212 u59 59),(R (R Z7595 u19 19) u59 59),(R Z2212 u59 59),(R Z2212 u59 59)⟩,Z3388⟩,⟨⟨Z565,Z6761,Z565,Z565⟩,⟨Z1510,(R Z7220 u19 19),Z1510,Z1510⟩,⟨(R u48 Z2359 48),Z7715,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3661⟩,⟨⟨(R u67 Z970 67),(R (R Z6842 u52 52) u116 116),(R u67 Z970 67),(R u67 Z970 67)⟩,⟨Z1750,Z7336,Z1750,Z1750⟩,⟨(R u119 Z2823 119),(R (R Z7848 u59 59) u118 118),(R u119 Z2823 119),(R u119 Z2823 119)⟩,Z4926⟩,⟨⟨(R u119 Z1190 119),(R Z6961 u19 19),(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨(R u119 Z2017 119),(R (R (R Z7477 u52 52) u59 59) u116 116),(R u119 Z2017 119),(R u119 Z2017 119)⟩,(R (R Z3127 u53 53) u57 57),Z5834⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R (R (R Z6656 u52 52) u116 116) u118 118),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1407,(R Z7135 u59 59),Z1407,Z1407⟩,⟨(R u48 Z2253 48),Z7635,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3447⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u14 14),(R Z6780 u19 19),(R (R (R Z640 u5 5) u9 9) u14 14),(R (R (R Z640 u5 5) u9 9) u14 14)⟩,⟨(R u96 Z1547 96),(R Z7243 u118 118),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2407 48),Z7745,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3719⟩,⟨⟨Z1042,(R (R Z6871 u52 52) u116 116),Z1042,Z1042⟩,⟨Z1859,Z7361,Z1859,Z1859⟩,(R u113 Z2928 113),Z5362⟩,⟨⟨(R u96 Z1236 96),(R Z6987 u118 118),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2067 112),Z7502,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3167,Z5999⟩⟩,⟨⟨⟨Z379,Z6723,Z379,Z379⟩,⟨(R u96 Z1451 96),(R Z7166 u118 118),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2295,(R Z7665 u59 59),Z2295,Z2295⟩,Z3538⟩,⟨⟨(R (R u78 Z720 78) u80 80),Z6799,(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨(R u32 Z1582 32),Z7275,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2472 112),(R (R Z7797 u52 52) u116 116),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3830⟩,⟨⟨Z1102,Z6903,Z1102,Z1102⟩,⟨(R (R Z1919 u69 69) u97 97),Z7404,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,Z2982,Z5505⟩,⟨⟨(R (R Z1304 u73 73) u81 81),(R (R (R Z7025 u52 52) u59 59) u116 116),(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨Z2138,Z7543,Z2138,Z2138⟩,Z3260,(R (R Z6212 u52 52) u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),(R (R Z6272 u52 52) u116 116),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1312,(R Z7034 u59 59),Z1312,Z1312⟩,⟨Z2154,(R Z7550 u59 59),Z2154,Z2154⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R Z404 u80 80),(R Z6729 u59 59),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1463,Z7177,Z1463,Z1463⟩,⟨Z2312,(R Z7671 u59 59),Z2312,Z2312⟩,Z3557⟩,⟨⟨Z738,Z6805,Z738,Z738⟩,⟨(R u96 Z1603 96),(R (R Z7282 u52 52) u116 116),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2478 112),(R (R (R Z7803 u52 52) u116 116) u118 118),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3848⟩,⟨⟨Z1114,(R (R Z6911 u52 52) u116 116),Z1114,Z1114⟩,⟨Z1925,(R Z7411 u19 19),Z1925,Z1925⟩,Z2992,Z5624⟩⟩,⟨⟨⟨Z141,(R (R Z6444 u19 19) u59 59),Z141,Z141⟩,⟨Z1347,Z7071,Z1347,Z1347⟩,⟨Z2178,(R (R Z7576 u19 19) u59 59),Z2178,Z2178⟩,Z3333⟩,⟨⟨Z531,Z6748,Z531,Z531⟩,⟨Z1497,Z7204,Z1497,Z1497⟩,⟨Z2339,Z7694,Z2339,Z2339⟩,Z3633⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z6828,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R u96 Z1652 96),(R Z7315 u118 118),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u119 (R u113 Z2720 113) 119),(R Z7830 u59 59),(R u119 (R u113 Z2720 113) 119),(R u119 (R u113 Z2720 113) 119)⟩,Z3874⟩,⟨⟨Z1148,Z6947,Z1148,Z1148⟩,⟨(R Z1973 u118 118),(R (R Z7438 u52 52) u116 116),(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R Z3078 u52 52),Z5730⟩⟩,⟨⟨⟨(R Z193 u66 66),(R Z6552 u118 118),(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1388,(R Z7113 u118 118),Z1388,Z1388⟩,⟨Z2228,(R (R (R Z7612 u19 19) u52 52) u116 116),Z2228,Z2228⟩,Z3418⟩,⟨⟨Z595,(R Z6766 u19 19),Z595,Z595⟩,⟨Z1515,Z7227,Z1515,Z1515⟩,⟨(R u112 Z2377 112),(R (R (R Z7721 u52 52) u59 59) u116 116),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3670⟩,⟨⟨(R (R Z1014 u19 19) u52 52),Z6856,(R (R Z1014 u19 19) u52 52),(R (R Z1014 u19 19) u52 52)⟩,⟨(R (R Z1762 u66 66) u97 97),Z7343,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,(R u119 (R Z2836 u115 115) 119),Z5053⟩,⟨⟨(R u32 Z1206 32),Z6971,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2032 48),(R Z7486 u59 59),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3143,Z5862⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),(R (R Z6684 u59 59) u118 118),(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u32 Z1419 32),(R Z7150 u59 59),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2269 112),(R Z7641 u59 59),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3495⟩,⟨⟨(R u78 Z654 78),Z6786,(R u78 Z654 78),(R u78 Z654 78)⟩,⟨(R u96 Z1558 96),(R (R Z7251 u52 52) u116 116),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2429 112),Z7753,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3761⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),(R Z6877 u118 118),(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R (R Z1869 u99 99) u116 116),(R (R (R Z7383 u52 52) u116 116) u118 118),(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,(R u113 Z2937 113),Z5440⟩,⟨⟨(R u96 Z1245 96),(R Z6999 u59 59),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2083,Z7509,Z2083,Z2083⟩,(R Z3208 u118 118),(R (R Z6080 u52 52) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z6308,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1317,(R (R Z7047 u52 52) u116 116),Z1317,Z1317⟩,⟨Z2162,(R (R (R Z7555 u52 52) u59 59) u116 116),Z2162,Z2162⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R (R Z480 u9 9) u14 14),Z6733,(R (R Z480 u9 9) u14 14),(R (R Z480 u9 9) u14 14)⟩,⟨Z1477,Z7185,Z1477,Z1477⟩,⟨Z2318,(R (R (R Z7676 u52 52) u59 59) u116 116),Z2318,Z2318⟩,Z3564⟩,⟨⟨(R Z772 u80 80),(R Z6811 u19 19),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u96 Z1607 96),Z7291,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2484 112),(R Z7809 u118 118),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3859⟩,⟨⟨Z1122,Z6918,Z1122,Z1122⟩,⟨Z1934,(R Z7416 u19 19),Z1934,Z1934⟩,Z2996,Z5671⟩⟩,⟨⟨⟨Z161,(R (R Z6472 u52 52) u116 116),Z161,Z161⟩,⟨Z1351,Z7085,Z1351,Z1351⟩,⟨Z2183,(R (R Z7583 u19 19) u118 118),Z2183,Z2183⟩,Z3352⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z6752,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1501,(R (R Z7209 u52 52) u116 116),Z1501,Z1501⟩,⟨Z2344,(R (R Z7706 u52 52) u116 116),Z2344,Z2344⟩,Z3641⟩,⟨⟨Z927,(R (R Z6833 u52 52) u116 116),Z927,Z927⟩,⟨Z1712,(R Z7321 u19 19),Z1712,Z1712⟩,⟨Z2748,(R (R (R (R Z7835 u52 52) u59 59) u116 116) u118 118),Z2748,Z2748⟩,Z3884⟩,⟨⟨Z1175,(R (R Z6953 u52 52) u116 116),Z1175,Z1175⟩,⟨Z1977,(R (R Z7447 u52 52) u116 116),Z1977,Z1977⟩,(R Z3103 u116 116),Z5785⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),(R (R Z6608 u52 52) u116 116),(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,⟨Z1397,Z7118,Z1397,Z1397⟩,⟨Z2238,(R (R (R (R Z7618 u19 19) u52 52) u116 116) u118 118),Z2238,Z2238⟩,Z3432⟩,⟨⟨(R Z612 u80 80),Z6771,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u32 Z1520 32),(R Z7233 u118 118),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 (R u78 Z2387 78) 112),(R Z7726 u118 118),(R u112 (R u78 Z2387 78) 112),(R u112 (R u78 Z2387 78) 112)⟩,Z3699⟩,⟨⟨Z1018,(R Z6861 u59 59),Z1018,Z1018⟩,⟨(R u51 (R u35 Z1782 35) 51),(R Z7348 u118 118),(R u51 (R u35 Z1782 35) 51),(R u51 (R u35 Z1782 35) 51)⟩,(R (R Z2865 u52 52) u55 55),Z5258⟩,⟨⟨(R u32 Z1216 32),(R (R Z6976 u52 52) u116 116),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2047 48),(R Z7490 u19 19),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3153,Z5872⟩⟩,⟨⟨⟨(R u67 Z332 67),Z6715,(R u67 Z332 67),(R u67 Z332 67)⟩,⟨(R u32 Z1431 32),(R Z7156 u59 59),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2279 112),(R (R Z7646 u52 52) u116 116),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3515⟩,⟨⟨(R u78 Z704 78),(R Z6791 u59 59),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u32 Z1573 32),Z7256,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2433 112),(R (R Z7758 u52 52) u116 116),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3813⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z6887,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z7389 u118 118),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,Z2958,Z5459⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z7011 u118 118),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z7516 u52 52) u116 116),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,(R u119 Z3248 119),Z6125⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z6369,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1335,Z7053,Z1335,Z1335⟩,⟨Z2167,(R Z7560 u118 118),Z2167,Z2167⟩,Z3321⟩,⟨⟨(R u78 Z498 78),Z6738,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1481,Z7192,Z1481,Z1481⟩,⟨Z2329,(R Z7681 u118 118),Z2329,Z2329⟩,Z3613⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6818,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1642 32),Z7304,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u113 Z2515 113),Z7816,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3863⟩,⟨⟨Z1129,Z6932,Z1129,Z1129⟩,⟨Z1951,(R Z7422 u19 19),Z1951,Z1951⟩,Z3044,Z5706⟩⟩,⟨⟨⟨(R Z165 u3 3),Z6503,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨Z1356,(R Z7090 u118 118),Z1356,Z1356⟩,⟨Z2189,(R (R (R Z7591 u19 19) u52 52) u116 116),Z2189,Z2189⟩,Z3380⟩,⟨⟨(R u67 Z556 67),Z6757,(R u67 Z556 67),(R u67 Z556 67)⟩,⟨Z1506,(R Z7215 u19 19),Z1506,Z1506⟩,⟨(R u48 Z2349 48),Z7711,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3654⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z6838,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R (R Z1736 u33 33) u50 50),(R (R Z7330 u19 19) u59 59),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R (R Z2756 u50 50) u53 53),(R (R (R Z7842 u52 52) u59 59) u116 116),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,Z4892⟩,⟨⟨Z1185,Z6958,Z1185,Z1185⟩,⟨(R u119 Z2006 119),(R (R Z7468 u52 52) u116 116),(R u119 Z2006 119),(R u119 Z2006 119)⟩,Z3109,Z5813⟩⟩,⟨⟨⟨(R u78 Z288 78),(R Z6633 u118 118),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1402,(R (R Z7131 u52 52) u116 116),Z1402,Z1402⟩,⟨(R u48 Z2243 48),(R (R (R Z7625 u19 19) u59 59) u118 118),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3443⟩,⟨⟨(R Z617 u80 80),Z6776,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u32 Z1532 32),Z7240,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2402 48),Z7741,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3706⟩,⟨⟨(R Z1037 u116 116),(R Z6867 u59 59),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u35 Z1822 35),(R (R Z7356 u52 52) u116 116),(R u35 Z1822 35),(R u35 Z1822 35)⟩,(R u113 Z2921 113),Z5298⟩,⟨⟨(R u96 Z1229 96),Z6984,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2061 112),(R (R Z7496 u19 19) u118 118),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3157,Z5985⟩⟩,⟨⟨⟨(R u67 Z345 67),Z6719,(R u67 Z345 67),(R u67 Z345 67)⟩,⟨(R u96 Z1445 96),(R (R Z7162 u52 52) u116 116),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2286 112),Z7660,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3524⟩,⟨⟨(R u78 Z715 78),Z6795,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u32 Z1579 32),Z7269,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2437 112),(R Z7766 u59 59),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3827⟩,⟨⟨Z1096,(R Z6896 u118 118),Z1096,Z1096⟩,⟨Z1905,Z7399,Z1905,Z1905⟩,(R (R Z2970 u50 50) u57 57),Z5491⟩,⟨⟨Z1287,Z7019,Z1287,Z1287⟩,⟨(R (R Z2134 u73 73) u97 97),Z7530,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,(R u119 Z3254 119),Z6160⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),(R (R (R Z6428 u19 19) u52 52) u116 116),(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,⟨Z1339,(R (R Z7062 u52 52) u116 116),Z1339,Z1339⟩,⟨Z2171,(R Z7567 u19 19),Z2171,Z2171⟩,Z3326⟩,⟨⟨Z512,(R Z6743 u118 118),Z512,Z512⟩,⟨Z1485,(R Z7200 u59 59),Z1485,Z1485⟩,⟨Z2334,Z7689,Z2334,Z2334⟩,Z3617⟩,⟨⟨Z894,(R (R Z6823 u52 52) u116 116),Z894,Z894⟩,⟨(R u96 Z1647 96),Z7309,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u113 Z2558 113),(R (R (R Z7821 u52 52) u59 59) u116 116),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3869⟩,⟨⟨(R Z1144 u118 118),(R (R Z6940 u52 52) u116 116),(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨Z1959,Z7431,Z1959,Z1959⟩,(R Z3050 u115 115),Z5713⟩⟩,⟨⟨⟨(R u67 Z176 67),Z6529,(R u67 Z176 67),(R u67 Z176 67)⟩,⟨Z1360,Z7108,Z1360,Z1360⟩,⟨Z2218,(R Z7596 u19 19),Z2218,Z2218⟩,Z3393⟩,⟨⟨Z567,(R Z6762 u59 59),Z567,Z567⟩,⟨Z1511,(R (R (R Z7221 u19 19) u52 52) u116 116),Z1511,Z1511⟩,⟨(R u48 Z2360 48),(R Z7716 u59 59),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3663⟩,⟨⟨(R u67 Z979 67),(R Z6843 u118 118),(R u67 Z979 67),(R u67 Z979 67)⟩,⟨Z1755,(R (R Z7337 u52 52) u116 116),Z1755,Z1755⟩,(R u119 Z2828 119),Z4989⟩,⟨⟨(R u119 Z1192 119),(R Z6964 u19 19),(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z2018,(R (R Z7478 u52 52) u116 116),Z2018,Z2018⟩,(R (R Z3130 u53 53) u57 57),Z5837⟩⟩,⟨⟨⟨Z300,(R (R Z6664 u52 52) u116 116),Z300,Z300⟩,⟨Z1409,Z7136,Z1409,Z1409⟩,⟨(R u48 Z2254 48),Z7636,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3449⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u14 14),Z6781,(R (R (R Z643 u5 5) u9 9) u14 14),(R (R (R Z643 u5 5) u9 9) u14 14)⟩,⟨(R u96 (R u78 Z1548 78) 96),Z7245,(R u96 (R u78 Z1548 78) 96),(R u96 (R u78 Z1548 78) 96)⟩,⟨(R u48 Z2408 48),(R (R Z7748 u52 52) u116 116),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3735⟩,⟨⟨Z1044,(R (R (R Z6872 u52 52) u59 59) u116 116),Z1044,Z1044⟩,⟨(R (R Z1865 u99 99) u116 116),(R (R Z7371 u52 52) u116 116),(R (R Z1865 u99 99) u116 116),(R (R Z1865 u99 99) u116 116)⟩,(R u113 Z2930 113),Z5389⟩,⟨⟨(R u96 Z1238 96),Z6989,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2070 112),Z7504,(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3181,(R (R Z6008 u52 52) u116 116)⟩⟩,⟨⟨⟨Z382,Z6724,Z382,Z382⟩,⟨(R u96 Z1452 96),(R Z7170 u59 59),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2302,Z7666,Z2302,Z2302⟩,Z3540⟩,⟨⟨(R (R u78 Z721 78) u80 80),(R (R Z6800 u52 52) u116 116),(R (R u78 Z721 78) u80 80),(R (R u78 Z721 78) u80 80)⟩,⟨(R u96 Z1599 96),Z7277,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2473 112),(R Z7798 u118 118),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3832⟩,⟨⟨Z1104,(R Z6904 u19 19),Z1104,Z1104⟩,⟨(R (R Z1920 u69 69) u97 97),(R (R Z7405 u52 52) u116 116),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,Z2987,Z5506⟩,⟨⟨(R (R Z1305 u73 73) u81 81),(R (R Z7026 u52 52) u116 116),(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨Z2144,(R Z7544 u59 59),Z2144,Z2144⟩,Z3264,Z6236⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z6284,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1314,Z7039,Z1314,Z1314⟩,⟨Z2155,Z7551,Z2155,Z2155⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R Z405 u80 80),Z6730,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1466,Z7178,Z1466,Z1466⟩,⟨Z2313,Z7672,Z2313,Z2313⟩,Z3559⟩,⟨⟨Z742,(R Z6806 u19 19),Z742,Z742⟩,⟨(R u96 Z1604 96),(R Z7284 u118 118),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2479 112),(R (R Z7805 u52 52) u116 116),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3849⟩,⟨⟨Z1116,(R Z6912 u118 118),Z1116,Z1116⟩,⟨Z1929,(R Z7412 u19 19),Z1929,Z1929⟩,Z2993,Z5630⟩⟩,⟨⟨⟨Z158,Z6452,Z158,Z158⟩,⟨Z1348,(R (R Z7076 u52 52) u116 116),Z1348,Z1348⟩,⟨Z2179,(R Z7577 u19 19),Z2179,Z2179⟩,Z3335⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z6749,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨Z1498,Z7205,Z1498,Z1498⟩,⟨Z2340,(R Z7695 u59 59),Z2340,Z2340⟩,Z3635⟩,⟨⟨Z920,Z6829,Z920,Z920⟩,⟨(R u96 Z1654 96),Z7317,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u113 Z2724 113),Z7831,(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3875⟩,⟨⟨Z1151,Z6949,Z1151,Z1151⟩,⟨(R Z1974 u118 118),(R Z7439 u118 118),(R Z1974 u118 118),(R Z1974 u118 118)⟩,Z3081,Z5741⟩⟩,⟨⟨⟨Z247,Z6560,Z247,Z247⟩,⟨Z1390,Z7115,Z1390,Z1390⟩,⟨Z2231,(R (R Z7613 u19 19) u118 118),Z2231,Z2231⟩,Z3420⟩,⟨⟨Z605,Z6767,Z605,Z605⟩,⟨Z1516,Z7228,Z1516,Z1516⟩,⟨(R u112 (R u78 Z2378 78) 112),(R (R Z7722 u52 52) u116 116),(R u112 (R u78 Z2378 78) 112),(R u112 (R u78 Z2378 78) 112)⟩,Z3672⟩,⟨⟨(R Z1015 u52 52),(R (R Z6857 u52 52) u116 116),(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R (R Z1763 u66 66) u97 97),Z7345,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,(R u119 (R Z2838 u115 115) 119),Z5056⟩,⟨⟨(R u32 Z1209 32),Z6972,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2039 48),Z7487,(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3144,Z5865⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),(R Z6704 u59 59),(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u32 Z1420 32),(R (R Z7152 u52 52) u116 116),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2273 112),Z7642,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3496⟩,⟨⟨Z660,(R (R Z6787 u52 52) u116 116),Z660,Z660⟩,⟨(R u96 (R u78 Z1559 78) 96),(R Z7252 u118 118),(R u96 (R u78 Z1559 78) 96),(R u96 (R u78 Z1559 78) 96)⟩,⟨(R u112 Z2430 112),(R (R (R Z7754 u52 52) u116 116) u118 118),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3763⟩,⟨⟨Z1070,(R Z6881 u59 59),Z1070,Z1070⟩,⟨(R Z1870 u116 116),(R (R Z7385 u52 52) u116 116),(R Z1870 u116 116),(R Z1870 u116 116)⟩,(R u113 Z2939 113),Z5441⟩,⟨⟨(R u96 Z1247 96),Z7000,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2084,(R Z7510 u59 59),Z2084,Z2084⟩,(R Z3210 u118 118),(R Z6084 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z6328 u52 52) u116 116),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1325,(R Z7048 u118 118),Z1325,Z1325⟩,⟨Z2164,(R (R Z7556 u52 52) u116 116),Z2164,Z2164⟩,Z3317⟩,⟨⟨(R Z483 u9 9),Z6734,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨Z1478,(R Z7186 u59 59),Z1478,Z1478⟩,⟨Z2326,(R (R Z7677 u52 52) u116 116),Z2326,Z2326⟩,Z3572⟩,⟨⟨(R Z773 u80 80),(R (R (R Z6812 u19 19) u52 52) u116 116),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u96 Z1608 96),Z7293,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 (R Z2487 u80 80) 112),(R (R Z7810 u59 59) u118 118),(R u112 (R Z2487 u80 80) 112),(R u112 (R Z2487 u80 80) 112)⟩,Z3860⟩,⟨⟨Z1124,(R Z6919 u19 19),Z1124,Z1124⟩,⟨Z1936,(R (R (R Z7417 u19 19) u52 52) u116 116),Z1936,Z1936⟩,Z2997,Z5679⟩⟩,⟨⟨⟨(R Z162 u3 3),(R Z6488 u59 59),(R Z162 u3 3),(R Z162 u3 3)⟩,⟨Z1353,Z7087,Z1353,Z1353⟩,⟨Z2184,(R (R Z7586 u19 19) u59 59),Z2184,Z2184⟩,Z3372⟩,⟨⟨(R u67 Z543 67),Z6753,(R u67 Z543 67),(R u67 Z543 67)⟩,⟨Z1503,(R Z7210 u118 118),Z1503,Z1503⟩,⟨Z2345,(R Z7707 u118 118),Z2345,Z2345⟩,Z3644⟩,⟨⟨(R (R Z930 u66 66) u81 81),(R Z6834 u118 118),(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1723,(R Z7322 u19 19),Z1723,Z1723⟩,⟨Z2749,(R (R (R Z7836 u52 52) u116 116) u118 118),Z2749,Z2749⟩,Z3886⟩,⟨⟨(R u119 Z1178 119),(R Z6954 u118 118),(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨(R u35 Z1988 35),Z7452,(R u35 Z1988 35),(R u35 Z1988 35)⟩,(R Z3104 u116 116),Z5788⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z6612 u118 118),(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1398,(R (R Z7122 u52 52) u116 116),Z1398,Z1398⟩,⟨(R Z2239 u99 99),(R (R (R Z7620 u19 19) u52 52) u116 116),(R Z2239 u99 99),(R Z2239 u99 99)⟩,Z3433⟩,⟨⟨(R Z613 u80 80),Z6772,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u32 Z1521 32),Z7235,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2388 112),(R Z7730 u59 59),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3701⟩,⟨⟨Z1027,(R (R Z6863 u52 52) u116 116),Z1027,Z1027⟩,⟨(R u35 (R (R Z1787 u3 3) u33 33) 35),Z7350,(R u35 (R (R Z1787 u3 3) u33 33) 35),(R u35 (R (R Z1787 u3 3) u33 33) 35)⟩,(R Z2866 u52 52),Z5266⟩,⟨⟨(R u32 Z1218 32),(R Z6977 u118 118),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2048 48),(R Z7491 u19 19),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3154,(R Z5977 u19 19)⟩⟩,⟨⟨⟨(R u67 Z333 67),Z6716,(R u67 Z333 67),(R u67 Z333 67)⟩,⟨(R u32 Z1432 32),(R (R (R Z7158 u52 52) u116 116) u118 118),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2280 112),Z7649,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3517⟩,⟨⟨(R u78 Z705 78),Z6792,(R u78 Z705 78),(R u78 Z705 78)⟩,⟨(R u32 Z1574 32),Z7265,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2434 112),(R Z7760 u118 118),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3816⟩,⟨⟨(R (R Z1093 u69 69) u81 81),Z6889,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R Z7390 u59 59) u118 118),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,Z2959,Z5460⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z7013,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2110,Z7523,Z2110,Z2110⟩,Z3250,Z6127⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),(R (R Z6380 u52 52) u116 116),(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,⟨Z1336,Z7054,Z1336,Z1336⟩,⟨Z2168,(R Z7564 u59 59),Z2168,Z2168⟩,Z3323⟩,⟨⟨Z501,Z6740,Z501,Z501⟩,⟨Z1482,(R (R Z7196 u52 52) u116 116),Z1482,Z1482⟩,⟨Z2330,(R Z7685 u59 59),Z2330,Z2330⟩,Z3614⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6819,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1643 96),Z7306,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R Z7817 u59 59),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩,Z3864⟩,⟨⟨Z1133,(R Z6933 u19 19),Z1133,Z1133⟩,⟨Z1954,Z7424,Z1954,Z1954⟩,(R Z3046 u115 115),Z5707⟩⟩,⟨⟨⟨(R u67 Z172 67),Z6505,(R u67 Z172 67),(R u67 Z172 67)⟩,⟨Z1357,Z7092,Z1357,Z1357⟩,⟨(R u35 Z2191 35),(R (R Z7592 u19 19) u118 118),(R u35 Z2191 35),(R u35 Z2191 35)⟩,Z3384⟩,⟨⟨Z557,(R (R Z6758 u52 52) u116 116),Z557,Z557⟩,⟨Z1507,(R Z7216 u19 19),Z1507,Z1507⟩,⟨(R u48 Z2350 48),(R (R Z7712 u52 52) u116 116),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3656⟩,⟨⟨Z967,Z6840,Z967,Z967⟩,⟨(R (R Z1737 u33 33) u50 50),Z7332,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R Z7846 u59 59) u118 118),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z4900⟩,⟨⟨(R u119 Z1187 119),(R Z6959 u19 19),(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨Z2007,(R (R (R Z7474 u52 52) u116 116) u118 118),Z2007,Z2007⟩,Z3115,Z5815⟩⟩,⟨⟨⟨Z289,(R Z6635 u118 118),Z289,Z289⟩,⟨Z1404,(R Z7132 u118 118),Z1404,Z1404⟩,⟨(R u48 Z2248 48),(R (R Z7630 u19 19) u59 59),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3445⟩,⟨⟨Z618,Z6778,Z618,Z618⟩,⟨(R u32 Z1534 32),Z7241,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2403 48),(R (R Z7742 u52 52) u116 116),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3708⟩,⟨⟨(R Z1040 u116 116),Z6868,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R Z1844 u52 52),(R Z7357 u118 118),(R Z1844 u52 52),(R Z1844 u52 52)⟩,(R u113 Z2924 113),Z5309⟩,⟨⟨(R u96 Z1232 96),Z6985,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2064 112),(R Z7498 u19 19),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3158,Z5987⟩⟩,⟨⟨⟨(R Z350 u69 69),Z6720,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u96 Z1446 96),(R Z7164 u118 118),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2287 112),(R (R Z7661 u52 52) u116 116),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3525⟩,⟨⟨(R u78 Z717 78),Z6796,(R u78 Z717 78),(R u78 Z717 78)⟩,⟨(R u32 Z1580 32),(R (R Z7272 u52 52) u116 116),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2462 48),Z7767,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3828⟩,⟨⟨Z1100,Z6898,Z1100,Z1100⟩,⟨Z1911,Z7400,Z1911,Z1911⟩,(R (R Z2971 u50 50) u57 57),Z5492⟩,⟨⟨Z1293,(R (R (R Z7022 u52 52) u116 116) u118 118),Z1293,Z1293⟩,⟨(R (R Z2135 u73 73) u97 97),(R (R Z7540 u52 52) u116 116),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,(R u119 Z3255 119),(R Z6161 u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),(R (R Z6429 u19 19) u118 118),(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨Z1341,(R Z7063 u118 118),Z1341,Z1341⟩,⟨Z2172,(R Z7568 u19 19),Z2172,Z2172⟩,Z3327⟩,⟨⟨Z518,Z6745,Z518,Z518⟩,⟨Z1486,Z7201,Z1486,Z1486⟩,⟨Z2335,Z7690,Z2335,Z2335⟩,Z3619⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R Z6824 u118 118),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1648 96),Z7310,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R (R Z2574 u116 116) u118 118),(R (R Z7822 u52 52) u116 116),(R (R Z2574 u116 116) u118 118),(R (R Z2574 u116 116) u118 118)⟩,Z3870⟩,⟨⟨(R Z1145 u118 118),(R Z6941 u118 118),(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨Z1963,(R Z7432 u59 59),Z1963,Z1963⟩,(R Z3051 u115 115),Z5715⟩⟩,⟨⟨⟨(R u67 Z177 67),Z6532,(R u67 Z177 67),(R u67 Z177 67)⟩,⟨Z1363,Z7110,Z1363,Z1363⟩,⟨Z2219,(R Z7605 u19 19),Z2219,Z2219⟩,Z3394⟩,⟨⟨Z588,Z6763,Z588,Z588⟩,⟨Z1512,(R (R Z7222 u19 19) u118 118),Z1512,Z1512⟩,⟨(R u48 Z2362 48),Z7717,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3665⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z6845,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R Z1759 u97 97),(R Z7338 u118 118),(R Z1759 u97 97),(R Z1759 u97 97)⟩,(R u119 Z2833 119),Z5001⟩,⟨⟨Z1195,(R (R (R Z6965 u19 19) u52 52) u116 116),Z1195,Z1195⟩,⟨(R u119 Z2019 119),(R Z7480 u118 118),(R u119 Z2019 119),(R u119 Z2019 119)⟩,(R (R Z3131 u53 53) u57 57),Z5849⟩⟩,⟨⟨⟨Z308,(R (R (R Z6668 u52 52) u59 59) u116 116),Z308,Z308⟩,⟨Z1411,(R (R Z7146 u52 52) u116 116),Z1411,Z1411⟩,⟨(R u48 Z2255 48),(R (R Z7637 u52 52) u116 116),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3460⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z6782,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1549 96),(R Z7246 u59 59),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2409 48),(R Z7749 u118 118),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3756⟩,⟨⟨(R (R Z1064 u17 17) u53 53),(R (R Z6873 u52 52) u116 116),(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R Z1866 u99 99),(R Z7372 u118 118),(R Z1866 u99 99),(R Z1866 u99 99)⟩,(R u113 Z2933 113),Z5414⟩,⟨⟨(R u96 Z1241 96),Z6993,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2071 112),Z7505,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3184,Z6020⟩⟩,⟨⟨⟨Z383,(R (R Z6725 u52 52) u116 116),Z383,Z383⟩,⟨(R u96 Z1456 96),Z7171,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2306,(R (R Z7667 u52 52) u116 116),Z2306,Z2306⟩,Z3543⟩,⟨⟨(R (R u78 Z723 78) u80 80),(R Z6801 u118 118),(R (R u78 Z723 78) u80 80),(R (R u78 Z723 78) u80 80)⟩,⟨(R u96 Z1600 96),(R (R (R Z7278 u52 52) u116 116) u118 118),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2474 112),Z7800,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3842⟩,⟨⟨Z1105,Z6905,Z1105,Z1105⟩,⟨(R (R Z1922 u69 69) u97 97),(R Z7406 u118 118),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,Z2988,Z5508⟩,⟨⟨(R (R Z1306 u73 73) u81 81),(R Z7028 u118 118),(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨Z2145,Z7545,Z2145,Z2145⟩,(R u48 (R u32 Z3274 32) 48),Z6237⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26758 ok26758)
