import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s39329 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 3285391) (lf 108863060230186) (lf 2113540)) (node (lf 161631833538599) (lf 7896134284241535614992) (lf 161631833538599) (lf 161631833538599)) (node (lf 516145) (lf 1107974028146950152) (lf 516145) (lf 516145)) (node (lf 8523604055) (lf 9529622542) (lf 8523604055) (lf 8523604055))) (node (node (lf 112711552835723) (lf 3244331) (lf 945866979670638666) (lf 112711552835723)) (node (lf 103915460059301) (lf 7379517368183718068248) (lf 103915460059301) (lf 103915460059301)) (node (lf 59928551710733) (lf 945844442500841494) (lf 59928551710733) (lf 59928551710733)) (node (lf 136355549855944) (lf 945847186716147732) (lf 136355549855944) (lf 136355549855944))) (node (node (lf 10182981046451145187332) (lf 3211631) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 133053390700724) (lf 6863008536317934354460) (lf 133053390700724) (lf 133053390700724)) (node (lf 981902380739748034) (lf 1071965573770756166) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 1990867) (lf 8781415873493153955862) (lf 1990867) (lf 1990867))) (node (node (lf 51129237069837) (lf 981891931754414110) (lf 51129237069837) (lf 51129237069837)) (node (lf 67624193450027) (lf 9150512888952648220702) (lf 67624193450027) (lf 67624193450027)) (node (lf 14564368585) (lf 9002920909869565952008) (lf 14564368585) (lf 14564368585)) (node (lf 140204713140459) (lf 7453232293481722200100) (lf 140204713140459) (lf 140204713140459)))) (node (node (node (lf 1122313) (lf 3293453) (lf 8781596028473365381162) (lf 1122313)) (node (lf 10920724719606218129416) (lf 7526983234382605828120) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 2105529) (lf 1157540562351046668) (lf 2105529) (lf 2105529)) (node (lf 778329) (lf 9224110705267177717774) (lf 778329) (lf 778329))) (node (node (lf 1171471) (lf 3350935) (lf 9224471046013926146158) (lf 1171471)) (node (lf 61026049810447) (lf 7822320290746845429784) (lf 61026049810447) (lf 61026049810447)) (node (lf 43435743043599) (lf 11007172644) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727060930605) (lf 15972810772) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 117658348617879) (lf 3309943) (lf 117658348617879) (lf 117658348617879)) (node (lf 31339772698647) (lf 8043735265026314502172) (lf 31339772698647) (lf 31339772698647)) (node (lf 134155184283858) (lf 8781280757807751200776) (lf 134155184283858) (lf 134155184283858)) (node (lf 1117027414004367540) (lf 909809595349286934) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 52231030431771) (lf 981891933633462330) (lf 52231030431771) (lf 52231030431771)) (node (lf 16845856939) (lf 9150485872852442087464) (lf 16845856939) (lf 16845856939)) (node (lf 67626072629275) (lf 693631310173995020) (lf 67626072629275) (lf 67626072629275)) (node (lf 68727732019293) (lf 130852890460196) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 110510650499205) (lf 3293463) (lf 130855440597066) (lf 110510650499205)) (node (lf 6789194545579406164104) (lf 7600815246673852039192) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1035941177416278210) (lf 88520216379406) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 1777873) (lf 9076743918260092289038) (lf 1777873) (lf 1777873))) (node (node (lf 927828394321764490) (lf 3244363) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 131403384971407) (lf 9150548914451132366872) (lf 131403384971407) (lf 131403384971407)) (node (lf 131406606491847) (lf 1107976778603741222) (lf 131406606491847) (lf 131406606491847)) (node (lf 140203907735783) (lf 1126015363751493652) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 972865490711134344) (lf 3391869) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 16577454263) (lf 6862963501421172195358) (lf 16577454263) (lf 16577454263)) (node (lf 119311441748167) (lf 84671522357256) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204310421719) (lf 7748371185964799000602) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 8191210140627843104918) (lf 9371630615761105649680) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12685107373) (lf 9371873826633658515502) (lf 12685107373) (lf 12685107373)) (node (lf 9224371956933029675210) (lf 693631315676971020) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 69826975227999) (lf 9224317882944665042980) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 11476885643) (lf 3473693) (lf 135256305746036) (lf 11476885643)) (node (lf 1053944579064422538) (lf 7379481339386699038744) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 181424653697099) (lf 2105364) (lf 181424653697099) (lf 181424653697099)) (node (lf 1958119) (lf 10334978068) (lf 1958119) (lf 1958119))) (node (node (lf 114908697059469) (lf 3424597) (lf 114908697059469) (lf 114908697059469)) (node (lf 3288670225) (lf 8855148809891132719132) (lf 3288670225) (lf 3288670225)) (node (lf 14027448521) (lf 14094180434) (lf 14027448521) (lf 14027448521)) (node (lf 9372022478413690945710) (lf 738672809508896790) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 102814874558603) (lf 878300893584719896) (lf 102814874558603) (lf 102814874558603)) (node (lf 3825541145) (lf 7600896314765679738910) (lf 3825541145) (lf 3825541145)) (node (lf 9076770979996205891734) (lf 7748398197666958622728) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 13872528070710125068344) (lf 134150754304026) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 2751766533) (lf 6420241635954756255760) (lf 2751766533) (lf 2751766533)) (node (lf 8523341879) (lf 10805583892) (lf 8523341879) (lf 8523341879)) (node (lf 8389369885) (lf 135249326424076) (lf 8389369885) (lf 8389369885)) (node (lf 2105473) (lf 134151559610406) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 13020250244) (lf 3350935) (lf 130853293113386) (lf 13020250244)) (node (lf 100067236446375) (lf 6420169582758764707864) (lf 100067236446375) (lf 100067236446375)) (node (lf 466993) (lf 76974471151628) (lf 466993) (lf 466993)) (node (lf 8523603999) (lf 7305586271203111387150) (lf 8523603999) (lf 8523603999))) (node (node (lf 95118293082253) (lf 3391789) (lf 9003083075740035301450) (lf 95118293082253)) (node (lf 103915460010125) (lf 7896026202248525037592) (lf 103915460010125) (lf 103915460010125)) (node (lf 121509793849485) (lf 1125988427595989014) (lf 121509793849485) (lf 121509793849485)) (node (lf 136355549610152) (lf 11408850964) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 30238650343447) (lf 3309935) (lf 30238650343447) (lf 30238650343447)) (node (lf 1482805) (lf 7600896313666168111132) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 1071967772794011722) (lf 1744981) (lf 1744981)) (node (lf 68727597867061) (lf 111060741341206) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 103914386186381) (lf 927848737165393964) (lf 103914386186381) (lf 103914386186381)) (node (lf 11585104751533025091610) (lf 8043744273325080887326) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14564270233) (lf 8781596009781667708936) (lf 14564270233) (lf 14564270233)) (node (lf 140204578660539) (lf 9224119724561060380708) (lf 140204578660539) (lf 140204578660539)))) (node (node (node (lf 22541666164741) (lf 3293455) (lf 9224443987032766529578) (lf 22541666164741)) (node (lf 11342766245) (lf 8043492068447412797464) (lf 11342766245) (lf 11342766245)) (node (lf 1663171) (lf 1107974028415385612) (lf 1663171) (lf 1663171)) (node (lf 1056861) (lf 765690009226657806) (lf 1056861) (lf 1056861))) (node (node (lf 43433863667727) (lf 3473729) (lf 43433863667727) (lf 43433863667727)) (node (lf 91277957943849737030778894) (lf 9150485864056349065240) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 100949364644900102929465414) (lf 909817293339967524) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13429788193594314162220) (lf 909835981346619412) (lf 13429788193594314162220) (lf 13429788193594314162220))) (node (node (lf 1253401) (lf 3424633) (lf 1253401) (lf 1253401)) (node (lf 65425170161703) (lf 9298140883638609985564) (lf 65425170161703) (lf 65425170161703)) (node (lf 65426915254355) (lf 7748272096877392019464) (lf 65426915254355) (lf 65426915254355)) (node (lf 69827109511223) (lf 8781596017478249103382) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 86441664369572614550765582) (lf 1117005970372755534) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1548349) (lf 9371729710346070769708) (lf 1548349) (lf 1548349)) (node (lf 138003542139091) (lf 9395404812) (lf 138003542139091) (lf 138003542139091)) (node (lf 114852675792889672658288700) (lf 7453376408669798318116) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 756688309946753156) (lf 3424537) (lf 14093746258) (lf 756688309946753156)) (node (lf 163830319906859) (lf 8855193843688383250456) (lf 163830319906859) (lf 163830319906859)) (node (lf 44535120453641) (lf 1125988427059118094) (lf 44535120453641) (lf 44535120453641)) (node (lf 9445732885817342951584) (lf 9003083042754686468110) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 1187857) (lf 3375437) (lf 1187857) (lf 1187857)) (node (lf 131404458745999) (lf 6198817663272125448220) (lf 131404458745999) (lf 131404458745999)) (node (lf 8781650092566125297862) (lf 909820594022334506) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203773485263) (lf 1099009158747635732) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1269787) (lf 3506557) (lf 1269787) (lf 1269787)) (node (lf 105015642742935) (lf 7379481342685233922078) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804250415255) (lf 7305649318299359805448) (lf 135804250415255) (lf 135804250415255)) (node (lf 9372063017957968363734) (lf 91269800181786) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 270367) (lf 6862891436130552741904) (lf 270367) (lf 270367)) (node (lf 12685058205) (lf 9371873829932193398836) (lf 12685058205) (lf 12685058205)) (node (lf 9224362949183415074970) (lf 9076536751577721241612) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 115457138711701987074490430) (lf 9224443983734231646244) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 1155085) (lf 3522847) (lf 8781560015069509140550) (lf 1155085)) (node (lf 59926672416811) (lf 7895990173451506008088) (lf 59926672416811) (lf 59926672416811)) (node (lf 129206509478091) (lf 115459526115348) (lf 129206509478091) (lf 129206509478091)) (node (lf 16577847527) (lf 11006148628) (lf 16577847527) (lf 16577847527))) (node (node (lf 114908697043081) (lf 3359067) (lf 114908697043081) (lf 114908697043081)) (node (lf 11879702673) (lf 6862945485923151052828) (lf 11879702673) (lf 11879702673)) (node (lf 16174948557) (lf 1056876) (lf 16174948557) (lf 16174948557)) (node (lf 16175194321) (lf 9224110709665224228886) (lf 16175194321) (lf 16175194321))) (node (node (lf 120409073901723) (lf 927848735823216664) (lf 120409073901723) (lf 120409073901723)) (node (lf 12416639145) (lf 8855274911780210950174) (lf 12416639145) (lf 12416639145)) (node (lf 5973401685) (lf 111059801817096) (lf 5973401685) (lf 5973401685)) (node (lf 16712114393) (lf 7748524308352129875994) (lf 16712114393) (lf 16712114393))) (node (node (lf 95119098552453) (lf 7379481334988652527632) (lf 95119098552453) (lf 95119098552453)) (node (lf 12819325111) (lf 88519813005320) (lf 12819325111) (lf 12819325111)) (node (lf 14832853149) (lf 7748542315054057996300) (lf 14832853149) (lf 14832853149)) (node (lf 1056881) (lf 7748524314949199642662) (lf 1056881) (lf 1056881))))) (node (node (node (node (lf 2483101701) (lf 3514795) (lf 7453376411968333201450) (lf 2483101701)) (node (lf 126456052433063) (lf 8043483061248158040088) (lf 126456052433063) (lf 126456052433063)) (node (lf 1564849) (lf 1157515273583230988) (lf 1564849) (lf 1564849)) (node (lf 14967070879) (lf 6125057700878335901710) (lf 14967070879) (lf 14967070879))) (node (node (lf 112710479093893) (lf 3359023) (lf 9224480033421971603530) (lf 112710479093893)) (node (lf 846773498580123788) (lf 9371765728147973521432) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 990906280989769868) (lf 10805788698) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16846250187) (lf 93465736462356) (lf 16846250187) (lf 16846250187))) (node (node (lf 1252030385236410391) (lf 3457393) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 16443187381) (lf 8855274910680699322396) (lf 16443187381) (lf 16443187381)) (node (lf 12544200349672429731860) (lf 135250735710316) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 139104664576213) (lf 134150485868566) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 8117414157133615939724) (lf 954870335063883822) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 103916399583387) (lf 9371927861033094037534) (lf 103916399583387) (lf 103916399583387)) (node (lf 51133398278219) (lf 9003083039456151584776) (lf 51133398278219) (lf 51133398278219)) (node (lf 9372081034555501134010) (lf 7748398213060121411620) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 40134926016521) (lf 3490065) (lf 115462009143366) (lf 40134926016521)) (node (lf 12416524455) (lf 9371657641756916432920) (lf 12416524455) (lf 12416524455)) (node (lf 179225630408775) (lf 725164211931660302) (lf 179225630408775) (lf 179225630408775)) (node (lf 1827037) (lf 9530343438) (lf 1827037) (lf 1827037))) (node (node (lf 1216014783430770703) (lf 3162439) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 97318524477583) (lf 7822347312344609701912) (lf 97318524477583) (lf 97318524477583)) (node (lf 131405666967751) (lf 1157518573862993958) (lf 131405666967751) (lf 131405666967751)) (node (lf 69826438094895) (lf 1107994367903711252) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 48929945329673) (lf 3539321) (lf 48929945329673) (lf 48929945329673)) (node (lf 93696104730989123407757334) (lf 6641584558137745408030) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 52232641470487) (lf 1107960283042840584) (lf 52232641470487) (lf 52232641470487)) (node (lf 1684415537923153974) (lf 9076870023447705403414) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 105014032031887) (lf 1117009268907638868) (lf 105014032031887) (lf 105014032031887)) (node (lf 8389107771) (lf 9371765740242601426990) (lf 8389107771) (lf 8389107771)) (node (lf 138003676356819) (lf 1071933684510261260) (lf 138003676356819) (lf 138003676356819)) (node (lf 139104664395965) (lf 9076689887159191650340) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 900812294652559497) (lf 3195163) (lf 137453047332946) (lf 900812294652559497)) (node (lf 102815948431499) (lf 6420241640352802766872) (lf 102815948431499) (lf 102815948431499)) (node (lf 114912455614601) (lf 90168610816020) (lf 114912455614601) (lf 114912455614601)) (node (lf 1990891) (lf 909809593067159572) (lf 1990891) (lf 1990891))) (node (node (lf 44533509398537) (lf 3359055) (lf 44533509398537) (lf 44533509398537)) (node (lf 8781505959783715651726) (lf 6715326497336932417564) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8781650092566125265038) (lf 1071950180607967274) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203773452463) (lf 84672461881366) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 50031738740763) (lf 3441023) (lf 50031738740763) (lf 50031738740763)) (node (lf 9076653869361651826838) (lf 9371729702649489375262) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 118211661586583) (lf 9224110701968642834440) (lf 118211661586583) (lf 118211661586583)) (node (lf 9372063017957162926262) (lf 9224119719063502241818) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1319071) (lf 9371648630159615164432) (lf 1319071) (lf 1319071)) (node (lf 16980091037) (lf 8043708259921224646714) (lf 16980091037) (lf 16980091037)) (node (lf 6241869901) (lf 7748398199865981878284) (lf 6241869901) (lf 6241869901)) (node (lf 140204578824383) (lf 7305676356389798494246) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 42334217805837) (lf 3260711) (lf 9224317901636362715206) (lf 42334217805837)) (node (lf 33538124898317) (lf 9371729699350954491928) (lf 33538124898317) (lf 33538124898317)) (node (lf 8634058124478226456770) (lf 135250735710228) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16577781927) (lf 90167201529876) (lf 16577781927) (lf 16577781927))) (node (node (lf 7674638256168252833928) (lf 3440993) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16174686381) (lf 8043555121041219354652) (lf 16174686381) (lf 16174686381)) (node (lf 16174948497) (lf 16375513121) (lf 16174948497) (lf 16174948497)) (node (lf 16846332147) (lf 7748380190965030502422) (lf 16846332147) (lf 16846332147))) (node (node (lf 981886983952629915) (lf 878288799225069596) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12416622745) (lf 7527172388865490616350) (lf 12416622745) (lf 12416622745)) (node (lf 5973385241) (lf 134149546344456) (lf 5973385241) (lf 5973385241)) (node (lf 69827377979483) (lf 945840591391571994) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 94569275629700) (lf 8043564121643404345360) (lf 94569275629700) (lf 94569275629700)) (node (lf 12819292335) (lf 747686057956655112) (lf 12819292335) (lf 12819292335)) (node (lf 14832738461) (lf 8781596011980690964492) (lf 14832738461) (lf 14832738461)) (node (lf 2105585) (lf 7748542329347709157414) (lf 2105585) (lf 2105585))))) (node (node (node (node (lf 9463472261) (lf 3211529) (lf 8781559999676346351658) (lf 9463472261)) (node (lf 31338833174537) (lf 6641539518842936737816) (lf 31338833174537) (lf 31338833174537)) (node (lf 1548465) (lf 17248124940) (lf 1548465) (lf 1548465)) (node (lf 17114587343) (lf 738668411462385678) (lf 17114587343) (lf 17114587343))) (node (node (lf 7526974222789667537028) (lf 3424565) (lf 9224444009022999085138) (lf 7526974222789667537028)) (node (lf 26941189349415) (lf 8043618169236979400728) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535523139655) (lf 1107974029354909722) (lf 44535523139655) (lf 44535523139655)) (node (lf 8389533805) (lf 13288128532) (lf 8389533805) (lf 8389533805))) (node (node (lf 118208171548823) (lf 3211639) (lf 118208171548823) (lf 118208171548823)) (node (lf 134702591025317) (lf 8043681221830785957916) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704738771155) (lf 1126035157578367094) (lf 134704738771155) (lf 134704738771155)) (node (lf 136905641074869) (lf 7748524306153106620438) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 34636696870935) (lf 927848737836482614) (lf 34636696870935) (lf 34636696870935)) (node (lf 16845889723) (lf 7379517376979811090472) (lf 16845889723) (lf 16845889723)) (node (lf 67626341195803) (lf 5682236762817187397644) (lf 67626341195803) (lf 67626341195803)) (node (lf 9372076526007534436538) (lf 108862657576996) (lf 9372076526007534436538) (lf 9372076526007534436538)))) (node (node (node (lf 9740205152083120300036) (lf 3326229) (lf 135253218738246) (lf 9740205152083120300036)) (node (lf 101716168319113) (lf 6715371531134182948888) (lf 101716168319113) (lf 101716168319113)) (node (lf 127007486189767) (lf 10805690382) (lf 127007486189767) (lf 127007486189767)) (node (lf 1826977) (lf 137448483930126) (lf 1826977) (lf 1826977))) (node (node (lf 113810124972175) (lf 3293511) (lf 113810124972175) (lf 113810124972175)) (node (lf 96218744414351) (lf 9298086838244058185752) (lf 96218744414351) (lf 96218744414351)) (node (lf 131405532717255) (lf 909818394999078950) (lf 131405532717255) (lf 131405532717255)) (node (lf 1648386740299874350) (lf 1098989367538040852) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 101715094462601) (lf 3244411) (lf 101715094462601) (lf 101715094462601)) (node (lf 101717107859607) (lf 7527028273677414498334) (lf 101717107859607) (lf 101717107859607)) (node (lf 65427317907479) (lf 7748308125674411048968) (lf 65427317907479) (lf 65427317907479)) (node (lf 136905775538391) (lf 9224480004834669281302) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 122606218043535) (lf 5829855753602429288464) (lf 122606218043535) (lf 122606218043535)) (node (lf 4094009373) (lf 7600959373956556062766) (lf 4094009373) (lf 4094009373)) (node (lf 138003407855819) (lf 7453160222693544607756) (lf 138003407855819) (lf 138003407855819)) (node (lf 1153060609204125884) (lf 9076707901557701165092) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 13624254603) (lf 3326235) (lf 16778215532) (lf 13624254603)) (node (lf 837765199746654346) (lf 7895981166252251250712) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 14564270217) (lf 93469293232148) (lf 14564270217) (lf 14564270217)) (node (lf 958573) (lf 1125982378402168852) (lf 958573) (lf 958573))) (node (node (lf 82209907429036952849072136) (lf 3277139) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 3288719401) (lf 7600770212876601507868) (lf 3288719401) (lf 3288719401)) (node (lf 5436465169) (lf 13288874054) (lf 5436465169) (lf 5436465169)) (node (lf 9372026984762366017710) (lf 90170020102166) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1270064576834289691) (lf 963877532305375248) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 3825655833) (lf 7896026205547059920926) (lf 3825655833) (lf 3825655833)) (node (lf 135804116066455) (lf 8781397851398063046664) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528440393785) (lf 111061009776666) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1351717) (lf 7526983229984559317008) (lf 1351717) (lf 1351717)) (node (lf 4228341791) (lf 9150566947541339553850) (lf 4228341791) (lf 4228341791)) (node (lf 8389369941) (lf 115458116829196) (lf 8389369941) (lf 8389369941)) (node (lf 9445881521099734106302) (lf 111061815083046) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 9887797121271134789636) (lf 3424553) (lf 9224444002425929318470) (lf 9887797121271134789636)) (node (lf 90671650296583557193433100) (lf 7600869289869380583448) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8634058124478159274122) (lf 765700457405693974) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16712081609) (lf 1125990074983677972) (lf 16712081609) (lf 16712081609))) (node (node (lf 46730922074117) (lf 3539297) (lf 46730922074117) (lf 46730922074117)) (node (lf 12550856885) (lf 7600842270470639566876) (lf 12550856885) (lf 12550856885)) (node (lf 185823505580115) (lf 16778535034) (lf 185823505580115) (lf 185823505580115)) (node (lf 16577880275) (lf 9224119716864478986262) (lf 16577880275) (lf 16577880275))) (node (node (lf 15944730714125) (lf 878294296917508126) (lf 15944730714125) (lf 15944730714125)) (node (lf 16711622809) (lf 7600977379558972555294) (lf 16711622809) (lf 16711622809)) (node (lf 14564384981) (lf 7748524298456525225992) (lf 14564384981) (lf 14564384981)) (node (lf 1702429936701104218) (lf 9224480007033692536858) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 30239724216359) (lf 8043618164838932889616) (lf 30239724216359) (lf 30239724216359)) (node (lf 17114325167) (lf 909815644542287880) (lf 17114325167) (lf 17114325167)) (node (lf 6376087631) (lf 9076870017950147264524) (lf 6376087631) (lf 6376087631)) (node (lf 3219847) (lf 9224317884044176670758) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 1138821) (lf 3293443) (lf 111062083518506) (lf 1138821)) (node (lf 100617059377319) (lf 8043708236831480463376) (lf 100617059377319) (lf 100617059377319)) (node (lf 499769) (lf 1125988426656464904) (lf 499769) (lf 499769)) (node (lf 6376054815) (lf 1125977980355641358) (lf 6376054815) (lf 6376054815))) (node (node (lf 86321394720901) (lf 3260715) (lf 1071967769371443274) (lf 86321394720901)) (node (lf 95119232770189) (lf 7527091320773662916632) (lf 95119232770189) (lf 95119232770189)) (node (lf 12249052440094493458444) (lf 88520753250326) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 136355549855912) (lf 91266713174036) (lf 136355549855912) (lf 136355549855912))) (node (node (lf 10182981059645284720644) (lf 3244399) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 16241836212) (lf 8043600157037493141532) (lf 16241836212) (lf 16241836212)) (node (lf 1089988771796639938) (lf 1107994370789785670) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 2007157) (lf 9076563778673043652630) (lf 2007157) (lf 2007157))) (node (node (lf 85835946946058649289785356) (lf 927848736896958504) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 67624193450011) (lf 9298086841542593069086) (lf 67624193450011) (lf 67624193450011)) (node (lf 16711885013) (lf 9076707886164538376200) (lf 16711885013) (lf 16711885013)) (node (lf 139105067163835) (lf 7748380198661611896868) (lf 139105067163835) (lf 139105067163835)))) (node (node (node (lf 13745036271621) (lf 3326221) (lf 9076743933653255077930) (lf 13745036271621)) (node (lf 97318121824421) (lf 7600770210677578252312) (lf 97318121824421) (lf 97318121824421)) (node (lf 1450145) (lf 88520082161676) (lf 1450145) (lf 1450145)) (node (lf 778321) (lf 91268994875406) (lf 778321) (lf 778321))) (node (node (lf 25840603766799) (lf 3375425) (lf 9224480053213180903534) (lf 25840603766799)) (node (lf 34637770711055) (lf 7896107267041817853976) (lf 34637770711055) (lf 34637770711055)) (node (lf 61028197556239) (lf 17248321572) (lf 61028197556239) (lf 61028197556239)) (node (lf 62129722466349) (lf 16375513108) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 117659959230615) (lf 3342711) (lf 117659959230615) (lf 117659959230615)) (node (lf 65424767508519) (lf 8043744272225569259548) (lf 65424767508519) (lf 65424767508519)) (node (lf 134155184308437) (lf 9076428662987640897544) (lf 134155184308437) (lf 134155184308437)) (node (lf 1135041812513849524) (lf 9002920917566147346454) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 34636696838159) (lf 1080971125435793466) (lf 34636696838159) (lf 34636696838159)) (node (lf 16845856923) (lf 9298059825442386935848) (lf 16845856923) (lf 16845856923)) (node (lf 104576584825608357357961290) (lf 738667307118788620) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 68727732019261) (lf 134151425392676) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 92919001325701) (lf 3326231) (lf 134153975529546) (lf 92919001325701)) (node (lf 1400875) (lf 7822176175558769311768) (lf 1400875) (lf 1400875)) (node (lf 1035945575462789314) (lf 1071945231530573838) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 2105561) (lf 1071934784022609934) (lf 2105561) (lf 2105561))) (node (node (lf 927837190414786698) (lf 3260747) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 105015105872015) (lf 9371909843336049639448) (lf 105015105872015) (lf 105015105872015)) (node (lf 122609439662223) (lf 1125991177113255974) (lf 122609439662223) (lf 122609439662223)) (node (lf 140203907735759) (lf 130849266565140) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 972878685320454294) (lf 3416479) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 12282290327) (lf 7527046288075924013086) (lf 12282290327) (lf 12282290327)) (node (lf 135804250415315) (lf 8781343808202534502408) (lf 135804250415315) (lf 135804250415315)) (node (lf 140204310323415) (lf 8781388854094412939290) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 8191210140627843104910) (lf 5829873768000938803216) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12685107357) (lf 9371900848231422787630) (lf 12685107357) (lf 12685107357)) (node (lf 8191345281055680184474) (lf 90169349013516) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 115457138711704186634747966) (lf 1071946878650515492) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 13624369291) (lf 3490077) (lf 137455329034356) (lf 13624369291)) (node (lf 1417261) (lf 7527055291976643887128) (lf 1417261) (lf 1417261)) (node (lf 181425459003467) (lf 108862456250388) (lf 181425459003467) (lf 181425459003467)) (node (lf 2023655) (lf 1071941381091704852) (lf 2023655) (lf 2023655))) (node (node (lf 97316511015049) (lf 3359063) (lf 97316511015049) (lf 97316511015049)) (node (lf 7583703057) (lf 9150296715071022415900) (lf 7583703057) (lf 7583703057)) (node (lf 16174948559) (lf 17248698450) (lf 16174948559) (lf 16174948559)) (node (lf 1974385) (lf 8781388851895389683734) (lf 1974385) (lf 1974385))) (node (node (lf 120407060603019) (lf 878301993096364056) (lf 120407060603019) (lf 120407060603019)) (node (lf 8120639529) (lf 7822257243650597011486) (lf 8120639529) (lf 8120639529)) (node (lf 9076798002144061472918) (lf 9076563770976462258184) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712130805) (lf 135250265948186) (lf 16712130805) (lf 16712130805))) (node (node (lf 3020201989) (lf 7527046280379342618640) (lf 3020201989) (lf 3020201989)) (node (lf 4228243487) (lf 137449759055994) (lf 4228243487) (lf 4228243487)) (node (lf 14832853205) (lf 137448349712396) (lf 14832853205) (lf 14832853205)) (node (lf 1056895) (lf 135251071254566) (lf 1056895) (lf 1056895))))) (node (node (node (node (lf 1089541) (lf 3416479) (lf 134151828045866) (lf 1089541)) (node (lf 1035927981531660455) (lf 6862891440528599253016) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 96718788214909369626001440) (lf 141296639574028) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967070935) (lf 84671925010446) (lf 14967070935) (lf 14967070935))) (node (node (lf 112710479126669) (lf 3440941) (lf 9076870052035007725642) (lf 112710479126669)) (node (lf 6936768500368374268044) (lf 8043600154838469885976) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 120960239378634) (lf 738678859909857306) (lf 120960239378634) (lf 120960239378634)) (node (lf 16846282987) (lf 891806189405683732) (lf 16846282987) (lf 16846282987))) (node (node (lf 47830836387863) (lf 3342703) (lf 47830836387863) (lf 47830836387863)) (node (lf 11363464596172608667668) (lf 7822257242551085383708) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 48933972369429) (lf 1107996569813041226) (lf 48933972369429) (lf 48933972369429)) (node (lf 66528305913909) (lf 115458787917846) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 121506572230797) (lf 981891932693938220) (lf 121506572230797) (lf 121506572230797)) (node (lf 12685107371) (lf 8855419026968287068190) (lf 12685107371) (lf 12685107371)) (node (lf 16711884953) (lf 9076743914961557405704) (lf 16711884953) (lf 16711884953)) (node (lf 138005018534075) (lf 93469494558756) (lf 138005018534075) (lf 138005018534075)))) (node (node (node (lf 40134925950981) (lf 3375377) (lf 9224471008630530801706) (lf 40134925950981)) (node (lf 97318121824393) (lf 8855148807692109463576) (lf 97318121824393) (lf 97318121824393)) (node (lf 1728707) (lf 1125988426924900364) (lf 1728707) (lf 1728707)) (node (lf 1056857) (lf 108861181181966) (lf 1056857) (lf 1056857))) (node (node (lf 1215997190170869775) (lf 3506497) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 97318524510375) (lf 9298059816646293913624) (lf 97318524510375) (lf 97318524510375)) (node (lf 100949364644900102929432590) (lf 945846092506480676) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1957999) (lf 108858899480596) (lf 1957999) (lf 1957999))) (node (node (lf 13745439023113) (lf 3449251) (lf 13745439023113) (lf 13745439023113)) (node (lf 65425170161687) (lf 9371927859933582409756) (lf 65425170161687) (lf 65425170161687)) (node (lf 48934106587159) (lf 9224011622776840503304) (lf 48934106587159) (lf 48934106587159)) (node (lf 66528440148023) (lf 1071939182069121046) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 87421577519247) (lf 1144027568137027662) (lf 87421577519247) (lf 87421577519247)) (node (lf 4094124085) (lf 8043618180232095678508) (lf 4094124085) (lf 4094124085)) (node (lf 121510733439131) (lf 891789696731086860) (lf 121510733439131) (lf 121510733439131)) (node (lf 114852675792889672121417788) (lf 7748524313849688014884) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 900803498022609028) (lf 3473689) (lf 130855977467986) (lf 900803498022609028)) (node (lf 163831125213227) (lf 9150341748868272947224) (lf 163831125213227) (lf 163831125213227)) (node (lf 48933166964745) (lf 88520752545812) (lf 48933166964745) (lf 48933166964745)) (node (lf 1925351) (lf 765694402843820052) (lf 1925351) (lf 1925351))) (node (node (lf 9346855575561) (lf 3391821) (lf 9346855575561) (lf 9346855575561)) (node (lf 7010555477762724118670) (lf 6346391615862070296604) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8191291231262545068174) (lf 1157536166317735978) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203773485231) (lf 1108016358136594452) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 32437673631771) (lf 3539325) (lf 32437673631771) (lf 32437673631771)) (node (lf 135802505322663) (lf 7600842271570151194654) (lf 135802505322663) (lf 135802505322663)) (node (lf 122609976631495) (lf 7453223270889304653832) (lf 122609976631495) (lf 122609976631495)) (node (lf 9372063017957968363702) (lf 7453232287984164061210) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 270365) (lf 7379400270195359711248) (lf 270365) (lf 270365)) (node (lf 16980091061) (lf 8043618185729653817398) (lf 16980091061) (lf 16980091061)) (node (lf 9224371956382669815962) (lf 91268860657676) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 140204578889967) (lf 9224471005331995918372) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 24740957921293) (lf 3162407) (lf 9002920943954426413126) (lf 24740957921293)) (node (lf 33538124898341) (lf 8043564126041450856472) (lf 33538124898341) (lf 33538124898341)) (node (lf 120410282221707) (lf 141301337702420) (lf 120410282221707) (lf 120410282221707)) (node (lf 16040911047) (lf 891802890870751252) (lf 16040911047) (lf 16040911047))) (node (node (lf 7674566190327676371080) (lf 3318163) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16174686383) (lf 7379454319987958022172) (lf 16174686383) (lf 16174686383)) (node (lf 14027432081) (lf 2105452) (lf 14027432081) (lf 14027432081)) (node (lf 16175194289) (lf 91269531746326) (lf 16175194289) (lf 16175194289))) (node (node (lf 120409073868939) (lf 954870333587488792) (lf 120409073868939) (lf 120409073868939)) (node (lf 12416639129) (lf 9150422816960100646942) (lf 12416639129) (lf 12416639129)) (node (lf 8120901719) (lf 115457848393736) (lf 8120901719) (lf 8120901719)) (node (lf 16712114361) (lf 891797395863027738) (lf 16712114361) (lf 16712114361))) (node (node (lf 99517145063557) (lf 7527055287578597376016) (lf 99517145063557) (lf 99517145063557)) (node (lf 12819325103) (lf 725162012505718792) (lf 12819325103) (lf 12819325103)) (node (lf 14832804045) (lf 8781559983183671934988) (lf 14832804045) (lf 14832804045)) (node (lf 2105599) (lf 891803992932794406) (lf 2105599) (lf 2105599))))) (node (node (node (node (lf 1409392645) (lf 3547567) (lf 891806191956049962) (lf 1409392645)) (node (lf 1384489) (lf 6198817661073102192664) (lf 1384489) (lf 1384489)) (node (lf 1564833) (lf 747686058225090572) (lf 1564833) (lf 1564833)) (node (lf 14967038159) (lf 6272631653468280750094) (lf 14967038159) (lf 14967038159))) (node (node (lf 112711552835717) (lf 3440943) (lf 1071972167417954386) (lf 112711552835717)) (node (lf 846771849111306380) (lf 7379535382582227583000) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 120960038027404) (lf 891801247240732698) (lf 120960038027404) (lf 120960038027404)) (node (lf 16846250155) (lf 1071950177184858132) (lf 16846250155) (lf 16846250155))) (node (node (lf 1252047977422454807) (lf 3482023) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12685058213) (lf 9150422815860589019164) (lf 12685058213) (lf 12685058213)) (node (lf 102762974726248130400632852) (lf 137449758998636) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104664576181) (lf 135249997512726) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 990895282853224588) (lf 963877534318641198) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 138001394393243) (lf 7527046293573482151976) (lf 138001394393243) (lf 138001394393243)) (node (lf 67626206978075) (lf 9076870015751124008968) (lf 67626206978075) (lf 67626206978075)) (node (lf 9372081034555501002938) (lf 8781415881189735350308) (lf 9372081034555501002938) (lf 9372081034555501002938)))) (node (node (node (lf 40134926082057) (lf 3522833) (lf 13288439878) (lf 40134926082057)) (node (lf 11342766217) (lf 6346436649659320827928) (lf 11342766217) (lf 11342766217)) (node (lf 179226167279687) (lf 738678859104550926) (lf 179226167279687) (lf 179226167279687)) (node (lf 1827033) (lf 130851414065166) (lf 1827033) (lf 1827033))) (node (node (lf 96216999387275) (lf 3211591) (lf 96216999387275) (lf 96216999387275)) (node (lf 131403519221927) (lf 7896134288639582126104) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912858267791) (lf 11141390374) (lf 114912858267791) (lf 114912858267791)) (node (lf 1648386740367253582) (lf 1126008766681628692) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 84628054252200188107210772) (lf 3187075) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12416639143) (lf 6715371534432717832222) (lf 12416639143) (lf 12416639143)) (node (lf 65426781003847) (lf 6272568599774962565128) (lf 65426781003847) (lf 65426781003847)) (node (lf 1684412239320891446) (lf 9224443976037650251798) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 122606218076303) (lf 981902379597906006) (lf 122606218076303) (lf 122606218076303)) (node (lf 4094074925) (lf 8043618181331607306286) (lf 4094074925) (lf 4094074925)) (node (lf 122610245066907) (lf 1107962482066096140) (lf 122610245066907) (lf 122610245066907)) (node (lf 1153060609606975676) (lf 7748542328248197529636) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 9597722763) (lf 3244315) (lf 15972810860) (lf 9597722763)) (node (lf 129205167038635) (lf 7379472332187444281368) (lf 129205167038635) (lf 129205167038635)) (node (lf 14564270279) (lf 141298250317844) (lf 14564270279) (lf 14564270279)) (node (lf 1925315) (lf 945838390622994452) (lf 1925315) (lf 1925315))) (node (node (lf 82208726765350394861289480) (lf 3457359) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 8781505959783715618958) (lf 6862900449926877265948) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8781650092016033906830) (lf 1107978977626996778) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 131407143362735) (lf 8781343815899115896854) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 1270046982769180699) (lf 3473791) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 1515577) (lf 6862999530218191224862) (lf 1515577) (lf 1515577)) (node (lf 135804116164759) (lf 91268592222216) (lf 135804116164759) (lf 135804116164759)) (node (lf 9372058511608756486326) (lf 93468823470106) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1319069) (lf 6346391609265000529936) (lf 1319069) (lf 1319069)) (node (lf 1564735) (lf 8043735281518988918842) (lf 1564735) (lf 1564735)) (node (lf 8389369947) (lf 9076563773175485513740) (lf 8389369947) (lf 8389369947)) (node (lf 140204310388927) (lf 7453250308979743342630) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 9887652997286160605188) (lf 3309863) (lf 1098987168515063878) (lf 9887652997286160605188)) (node (lf 59927477723179) (lf 6715425574329711493144) (lf 59927477723179) (lf 59927477723179)) (node (lf 8043708269824413548682) (lf 141303753916436) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15503777959) (lf 1071946878649925652) (lf 15503777959) (lf 15503777959))) (node (node (lf 15944596496389) (lf 3473761) (lf 15944596496389) (lf 15944596496389)) (node (lf 11879653521) (lf 6715398554930970476572) (lf 11879653521) (lf 11879653521)) (node (lf 1728595) (lf 16375881844) (lf 1728595) (lf 1728595)) (node (lf 16443662547) (lf 747680008763654166) (lf 16443662547) (lf 16443662547))) (node (node (lf 981886983818403978) (lf 878304192388087836) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 16711622837) (lf 7600959365160463040542) (lf 16711622837) (lf 16711622837)) (node (lf 8120901705) (lf 135249057988616) (lf 8120901705) (lf 8120901705)) (node (lf 69827377979451) (lf 1107970178648211482) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 98967322140804) (lf 8855220860888101011472) (lf 98967322140804) (lf 98967322140804)) (node (lf 12819292319) (lf 765700456466169864) (lf 12819292319) (lf 12819292319)) (node (lf 16980353181) (lf 9224317869750525509644) (lf 16980353181) (lf 16980353181)) (node (lf 3162371) (lf 8781559997477323096102) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 11074084997) (lf 3293449) (lf 9002920928561263624234) (lf 11074084997)) (node (lf 89462576903014139050622984) (lf 6715326495137909162008) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1548449) (lf 891801246301208588) (lf 1548449) (lf 1548449)) (node (lf 14966972575) (lf 8781388847497343172622) (lf 14966972575) (lf 14966972575))) (node (node (lf 7527046280383705464964) (lf 3359031) (lf 9224471030620763357266) (lf 7527046280383705464964)) (node (lf 34637770743847) (lf 9297996766251510611992) (lf 34637770743847) (lf 34637770743847)) (node (lf 61028331806735) (lf 747687708901818404) (lf 61028331806735) (lf 61028331806735)) (node (lf 7584194637) (lf 13556596756) (lf 7584194637) (lf 7584194637))) (node (node (lf 118209782161559) (lf 3228023) (lf 118209782161559) (lf 118209782161559)) (node (lf 134702859460773) (lf 8043699236229295472668) (lf 134702859460773) (lf 134702859460773)) (node (lf 134705007206611) (lf 76974940848136) (lf 134705007206611) (lf 134705007206611)) (node (lf 139104664330421) (lf 8781541974282720559126) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 52228882915351) (lf 954870335600754742) (lf 52228882915351) (lf 52228882915351)) (node (lf 105015911211163) (lf 8043618178033072422952) (lf 105015911211163) (lf 105015911211163)) (node (lf 67626072694859) (lf 6051171644292049518604) (lf 67626072694859) (lf 67626072694859)) (node (lf 2072701) (lf 111061680865316) (lf 2072701) (lf 2072701)))) (node (node (node (lf 9740205152083657170948) (lf 3211543) (lf 137452242026566) (lf 9740205152083657170948)) (node (lf 12416524453) (lf 6862945483724127797272) (lf 12416524453) (lf 12416524453)) (node (lf 127008023109831) (lf 891801246435426318) (lf 127008023109831) (lf 127008023109831)) (node (lf 1810649) (lf 909805197302775822) (lf 1810649) (lf 1810649))) (node (node (lf 113811198713999) (lf 3342663) (lf 113811198713999) (lf 113811198713999)) (node (lf 131403384971431) (lf 9371873814539030609944) (lf 131403384971431) (lf 131403384971431)) (node (lf 113813078204559) (lf 945847192018108454) (lf 113813078204559) (lf 113813078204559)) (node (lf 140203907735787) (lf 1107996566926999572) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 119307280507017) (lf 3277179) (lf 119307280507017) (lf 119307280507017)) (node (lf 135802102669479) (lf 7895963155152276619294) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426780905495) (lf 675614718144200712) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204444672215) (lf 6272631660065350516762) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 122608365592727) (lf 6862873421732043227152) (lf 122608365592727) (lf 122608365592727)) (node (lf 8389107757) (lf 8043708253324154880046) (lf 8389107757) (lf 8389107757)) (node (lf 120410684874907) (lf 8781325796003048243212) (lf 120410684874907) (lf 120410684874907)) (node (lf 2089087) (lf 9224281854147646013476) (lf 2089087) (lf 2089087)))) (node (node (node (lf 10403045515) (lf 3375389) (lf 134156391448686) (lf 10403045515)) (node (lf 1053944579064430763) (lf 6641611576436974796824) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 972891882211819656) (lf 141298653020180) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 892965) (lf 738675003700232212) (lf 892965) (lf 892965))) (node (node (lf 82209907429036952849055752) (lf 3293523) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 3288719377) (lf 7822131141761518780444) (lf 3288719377) (lf 3288719377)) (node (lf 5436416017) (lf 13288611910) (lf 5436416017) (lf 5436416017)) (node (lf 8855513644349823500462) (lf 7305649325995941199894) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 87421711769739) (lf 878288798956634136) (lf 87421711769739) (lf 87421711769739)) (node (lf 8120639543) (lf 8043600158137004769310) (lf 8120639543) (lf 8120639543)) (node (lf 9076798002144061571270) (lf 9224119709167897591816) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13872528070710259515480) (lf 115459056353306) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 29140078370853) (lf 7895918111459421437968) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523341883) (lf 9298140900131284402234) (lf 8523341883) (lf 8523341883)) (node (lf 6241820701) (lf 9396125708) (lf 6241820701) (lf 6241820701)) (node (lf 9445881521099733975230) (lf 115459861659686) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 95117487743115) (lf 3457321) (lf 9076897071433748742214) (lf 95117487743115)) (node (lf 90673421238059478307602444) (lf 7896017195049270280216) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1679437) (lf 10805755926) (lf 1679437) (lf 1679437)) (node (lf 16712081577) (lf 765703198936973332) (lf 16712081577) (lf 16712081577))) (node (node (lf 46732801155093) (lf 3424613) (lf 46732801155093) (lf 46732801155093)) (node (lf 16308953269) (lf 8043564128240474112028) (lf 16308953269) (lf 16308953269)) (node (lf 185823505596499) (lf 909835987185123398) (lf 185823505596499) (lf 185823505596499)) (node (lf 2023667) (lf 93468555034646) (lf 2023667) (lf 2023667))) (node (node (lf 33537051025429) (lf 878297595452440606) (lf 33537051025429) (lf 33537051025429)) (node (lf 1531963) (lf 8043699237328807100446) (lf 1531963) (lf 1531963)) (node (lf 14564384969) (lf 9224263824355973709832) (lf 14564384969) (lf 14564384969)) (node (lf 1702429936701104186) (lf 6272640672762163413028) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 1324087980348211239) (lf 7600959357463881646096) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 17114325151) (lf 945844441561317384) (lf 17114325151) (lf 17114325151)) (node (lf 8523604059) (lf 9224443970540092112908) (lf 8523604059) (lf 8523604059)) (node (lf 3227907) (lf 1071947978162143270) (lf 3227907) (lf 3227907)))))) (node (node (node (node (node (lf 1597573) (lf 3318163) (lf 115460130095146) (lf 1597573)) (node (lf 127005875314855) (lf 5829873772398985314328) (lf 127005875314855) (lf 127005875314855)) (node (lf 499761) (lf 725157614727577612) (lf 499761) (lf 499761)) (node (lf 8523604047) (lf 6051207674188580175886) (lf 8523604047) (lf 8523604047))) (node (node (lf 95117487743109) (lf 3309867) (lf 1098989367538319434) (lf 95117487743109)) (node (lf 103915460059277) (lf 7600878297068635340824) (lf 103915460059277) (lf 103915460059277)) (node (lf 12249124504285802504204) (lf 1098966829831716886) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 131956832010408) (lf 1071947978161569812) (lf 131956832010408) (lf 131956832010408))) (node (node (lf 10182981059645553156100) (lf 3260783) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 16241868980) (lf 7379535384781250838556) (lf 16241868980) (lf 16241868980)) (node (lf 1089990970819895490) (lf 1126008769299300422) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 8389599349) (lf 9224137731262988501014) (lf 8389599349) (lf 8389599349))) (node (node (lf 85837127537679366701088780) (lf 954870334661230632) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 67623924883483) (lf 9371873817837565493278) (lf 67623924883483) (lf 67623924883483)) (node (lf 14564368537) (lf 9224281838754483224584) (lf 14564368537) (lf 14564368537)) (node (lf 140204578791643) (lf 747687705345048612) (lf 140204578791643) (lf 140204578791643)))) (node (node (node (lf 22541129293829) (lf 3211535) (lf 9224317886243199926314) (lf 22541129293829)) (node (lf 101716168335525) (lf 7822131139562495524888) (lf 101716168335525) (lf 101716168335525)) (node (lf 9445588753034933305504) (lf 1071945231396356108) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1056863) (lf 747675610717143054) (lf 1056863) (lf 1056863))) (node (node (lf 43432789811215) (lf 3408193) (lf 43432789811215) (lf 43432789811215)) (node (lf 61026049777679) (lf 8043681219631762702360) (lf 61026049777679) (lf 61026049777679)) (node (lf 61028197523471) (lf 891802896977936420) (lf 61028197523471) (lf 61028197523471)) (node (lf 7315497005) (lf 16509747220) (lf 7315497005) (lf 7315497005))) (node (node (lf 963870386419859607) (lf 3375481) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 65424767508503) (lf 8855419025868775440412) (lf 65424767508503) (lf 65424767508503)) (node (lf 1761367) (lf 9224002615577585745928) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 9076707893861119770646) (lf 2023543) (lf 2023543))) (node (node (lf 52228882882575) (lf 954875284275494988) (lf 52228882882575) (lf 52228882882575)) (node (lf 138001260044443) (lf 7896134297435675148328) (lf 138001260044443) (lf 138001260044443)) (node (lf 104576584825608357357961242) (lf 747674506507747340) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727329366109) (lf 135250937036836) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 92919001391241) (lf 3375385) (lf 135253487173706) (lf 92919001391241)) (node (lf 32438747504683) (lf 7895963151853741735960) (lf 32438747504683) (lf 32438747504683)) (node (lf 1035945575865442498) (lf 1098966829294845966) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1777825) (lf 1098956382189486094) (lf 1777825) (lf 1777825))) (node (node (lf 927837191354318991) (lf 3293515) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 131404458746023) (lf 9298140881439586730008) (lf 131404458746023) (lf 131404458746023)) (node (lf 131405532684431) (lf 11409825834) (lf 131405532684431) (lf 131405532684431)) (node (lf 140203907735727) (lf 135247849947156) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 7969822190145161576584) (lf 3441021) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 16577388711) (lf 8043555122140730982430) (lf 16577388711) (lf 16577388711)) (node (lf 119311441748119) (lf 6125057697579801018376) (lf 119311441748119) (lf 119311441748119)) (node (lf 140204310323383) (lf 9076536759274302636058) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 8191210140627843072142) (lf 6420169578360718196752) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 16980091067) (lf 8043744282121173909550) (lf 16980091067) (lf 16980091067)) (node (lf 9224371956933029675162) (lf 7453223273088327909388) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 115457138711704186634616894) (lf 1107975676206350372) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 13624500363) (lf 3359007) (lf 137455463252086) (lf 13624500363)) (node (lf 26941055131685) (lf 7600842268271616311320) (lf 26941055131685) (lf 26941055131685)) (node (lf 181425459019851) (lf 111061479538708) (lf 181425459019851) (lf 181425459019851)) (node (lf 1892551) (lf 747687700647411732) (lf 1892551) (lf 1892551))) (node (node (lf 114908697059465) (lf 3424599) (lf 114908697059465) (lf 114908697059465)) (node (lf 11879702701) (lf 9297870667660967264284) (lf 11879702701) (lf 11879702701)) (node (lf 14027448465) (lf 884769) (lf 14027448465) (lf 14027448465)) (node (lf 13577380161132323012656) (lf 9002749780780306956310) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 120409073885339) (lf 900827138058944536) (lf 120409073885339) (lf 120409073885339)) (node (lf 8120639513) (lf 7896044219945569435678) (lf 8120639513) (lf 8120639513)) (node (lf 9076798001593970114710) (lf 9224137723566407106568) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130777) (lf 137449289236506) (lf 16712130777) (lf 16712130777))) (node (node (lf 3557072901) (lf 7600833256674315042832) (lf 3557072901) (lf 3557072901)) (node (lf 8523341871) (lf 725156514947497992) (lf 8523341871) (lf 8523341871)) (node (lf 14832853197) (lf 7453376395475658784780) (lf 14832853197) (lf 14832853197)) (node (lf 1056893) (lf 137450094542886) (lf 1056893) (lf 1056893))))) (node (node (node (node (lf 872488965) (lf 3449251) (lf 135251339690026) (lf 872488965)) (node (lf 126455515512999) (lf 7379400274593406222360) (lf 126455515512999) (lf 126455515512999)) (node (lf 1564861) (lf 725164211797442572) (lf 1564861) (lf 1564861)) (node (lf 14967070927) (lf 8781343811501069385742) (lf 14967070927) (lf 14967070927))) (node (node (lf 112711552868493) (lf 3457325) (lf 9076897073632771997770) (lf 112711552868493)) (node (lf 846773498580123812) (lf 9150404799263056248856) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 990906280989769868) (lf 747686059164614682) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16040943819) (lf 909820588183601172) (lf 16040943819) (lf 16040943819))) (node (node (lf 47832447000599) (lf 3375473) (lf 47832447000599) (lf 47832447000599)) (node (lf 93091568025198314593222676) (lf 7896044218846057807900) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 51132995624981) (lf 1108000967859552338) (lf 51132995624981) (lf 51132995624981)) (node (lf 68727329169461) (lf 10067214358) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 121508719730843) (lf 878301994572759086) (lf 121508719730843) (lf 121508719730843)) (node (lf 12685107355) (lf 9150566932148176764958) (lf 12685107355) (lf 12685107355)) (node (lf 9150562459341049888920) (lf 1071931485487726600) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 138004481663163) (lf 7305676355290286866468) (lf 138004481663163) (lf 138004481663163)))) (node (node (node (lf 22541666230281) (lf 3440913) (lf 9224480015829785559082) (lf 22541666230281)) (node (lf 11879653543) (lf 9150296712871999160344) (lf 11879653543) (lf 11879653543)) (node (lf 1630279) (lf 88520215658510) (lf 1630279) (lf 1630279)) (node (lf 729121) (lf 111060204470286) (lf 729121) (lf 729121))) (node (node (lf 1216014782356914191) (lf 3522881) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 97318524510351) (lf 9371846792941266337816) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912858300615) (lf 1071946882073083940) (lf 114912858300615) (lf 114912858300615)) (node (lf 69826572574799) (lf 1071965570347876372) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 31337759301641) (lf 3473785) (lf 31337759301641) (lf 31337759301641)) (node (lf 65424633159703) (lf 6346436652957855711262) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106488855) (lf 9126969352) (lf 48934106488855) (lf 48934106488855)) (node (lf 69826975031351) (lf 1107967979624955926) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 105014032031895) (lf 963886881576763476) (lf 105014032031895) (lf 105014032031895)) (node (lf 4094124077) (lf 9298140892434703007788) (lf 4094124077) (lf 4094124077)) (node (lf 121510733373595) (lf 909804095509004300) (lf 121510733373595) (lf 121510733373595)) (node (lf 114852675792886373586534460) (lf 891802893421166628) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 900812294115631236) (lf 3490073) (lf 134154512400466) (lf 900812294115631236)) (node (lf 163831125229611) (lf 9297915701458217795608) (lf 163831125229611) (lf 163831125229611)) (node (lf 1477229061658451976) (lf 88521021014036) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 1990887) (lf 10066509844) (lf 1990887) (lf 1990887))) (node (node (lf 26939175854089) (lf 3457357) (lf 26939175854089) (lf 26939175854089)) (node (lf 8781505959783715651750) (lf 6420178592157042720796) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8781587041621250719886) (lf 945849391041364010) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 131407411798191) (lf 1126030756914511892) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 50029859676187) (lf 3359103) (lf 50029859676187) (lf 50029859676187)) (node (lf 135802505322647) (lf 8043564129339985739806) (lf 135802505322647) (lf 135802505322647)) (node (lf 122609976631447) (lf 7748371176069194350600) (lf 122609976631447) (lf 122609976631447)) (node (lf 9372063017957968232630) (lf 7748380193164053757978) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 270361) (lf 7600761199080276983824) (lf 270361) (lf 270361)) (node (lf 12684992669) (lf 8043681238323460374586) (lf 12684992669) (lf 12684992669)) (node (lf 1810525) (lf 93467883945996) (lf 1810525) (lf 1810525)) (node (lf 140204578889919) (lf 9224480012531250675748) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 42333143965709) (lf 3211559) (lf 9076707920249398837318) (lf 42333143965709)) (node (lf 24741897609229) (lf 9150368770466037219352) (lf 24741897609229) (lf 24741897609229)) (node (lf 120410416439435) (lf 17247862804) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040911015) (lf 909817289648668692) (lf 16040911015) (lf 16040911015))) (node (node (lf 7674638256168252850316) (lf 3375457) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11879686313) (lf 8043537106642709839900) (lf 11879686313) (lf 11879686313)) (node (lf 16174948553) (lf 15973228654) (lf 16174948553) (lf 16174948553)) (node (lf 1153054011731607728) (lf 7305658333195195957270) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 837756402579759242) (lf 963877532842246168) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 16711622839) (lf 9297996769550045495326) (lf 16711622839) (lf 16711622839)) (node (lf 5973401625) (lf 9127690248) (lf 5973401625) (lf 5973401625)) (node (lf 9445854497302812229816) (lf 8781541976481743814682) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 99517413499013) (lf 7600842263873569800208) (lf 99517413499013) (lf 99517413499013)) (node (lf 12819325087) (lf 725164211529007112) (lf 12819325087) (lf 12819325087)) (node (lf 16980353237) (lf 9076707888363561631756) (lf 16980353237) (lf 16980353237)) (node (lf 2105597) (lf 8781541983078813581350) (lf 2105597) (lf 2105597))))) (node (node (node (node (lf 2483134469) (lf 3383707) (lf 9002902914162754109482) (lf 2483134469)) (node (lf 22542605918217) (lf 6346391613663047041048) (lf 22542605918217) (lf 22542605918217)) (node (lf 2105535) (lf 765700456734605324) (lf 2105535) (lf 2105535)) (node (lf 17114587351) (lf 90169483231246) (lf 17114587351) (lf 17114587351))) (node (node (lf 112711552966797) (lf 3522863) (lf 1108000964973789266) (lf 112711552966797)) (node (lf 846773498580074636) (lf 7600896311467144855576) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 120960239378572) (lf 945844442769276954) (lf 120960239378572) (lf 120960239378572)) (node (lf 15772246187) (lf 1107978974740693012) (lf 15772246187) (lf 15772246187))) (node (node (lf 1252047979033067543) (lf 3506545) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 16443220149) (lf 9297996768450533867548) (lf 16443220149) (lf 16443220149)) (node (lf 12544308438262509879316) (lf 1126030759531855982) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 139104933028053) (lf 137449020801046) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1302559) (lf 981891932828155950) (lf 1302559) (lf 1302559)) (node (lf 12819325099) (lf 7600842277067709333544) (lf 12819325099) (lf 12819325099)) (node (lf 52232909905947) (lf 9076897037348888281096) (lf 52232909905947) (lf 52232909905947)) (node (lf 9372081034554964132026) (lf 9076563786369625047076) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 9740061028098951421956) (lf 3178773) (lf 130855172161606) (lf 9740061028098951421956)) (node (lf 97318121808009) (lf 6420223625954293252120) (lf 97318121808009) (lf 97318121808009)) (node (lf 179226167328839) (lf 747686058359308302) (lf 179226167328839) (lf 179226167328839)) (node (lf 1827025) (lf 134149948997646) (lf 1827025) (lf 1827025))) (node (node (lf 113809185431691) (lf 3227975) (lf 113809185431691) (lf 113809185431691)) (node (lf 131403519221903) (lf 8043708241229526974488) (lf 131403519221903) (lf 131403519221903)) (node (lf 131405666967695) (lf 17248337958) (lf 131405666967695) (lf 131405666967695)) (node (lf 1648386740367253550) (lf 111057922768916) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 84628054252200188107210760) (lf 3195259) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12416639127) (lf 6862945487022662680606) (lf 12416639127) (lf 12416639127)) (node (lf 47834326425623) (lf 82472499068936) (lf 47834326425623) (lf 47834326425623)) (node (lf 1684415537855774774) (lf 9076897045045469675542) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 122608365592731) (lf 1117012567442522202) (lf 122608365592731) (lf 122608365592731)) (node (lf 4094074909) (lf 9297996778346138517550) (lf 4094074909) (lf 4094074909)) (node (lf 122610245001371) (lf 1125976880844013580) (lf 122610245001371) (lf 122610245001371)) (node (lf 9445872513900345000124) (lf 909817291930681380) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 10403029131) (lf 3277083) (lf 16375513196) (lf 10403029131)) (node (lf 102816082649227) (lf 7527046284777389129752) (lf 102816082649227) (lf 102816082649227)) (node (lf 13490512009) (lf 91270269943828) (lf 13490512009) (lf 13490512009)) (node (lf 1990851) (lf 1071939182068416532) (lf 1990851) (lf 1990851))) (node (node (lf 82209907356971112272592904) (lf 3195219) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 8781505959233624260750) (lf 7379409283991684235292) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5436465229) (lf 1125993376136511530) (lf 5436465229) (lf 5436465229)) (node (lf 140203773255855) (lf 6125057705276382412822) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1270064574955225115) (lf 3506559) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 3825655861) (lf 8043591150937750011934) (lf 3825655861) (lf 3825655861)) (node (lf 122609976533143) (lf 7748380183268449107976) (lf 122609976533143) (lf 122609976533143)) (node (lf 2039929) (lf 9076563780872066908186) (lf 2039929) (lf 2039929))) (node (node (lf 1319065) (lf 6862900443329807499280) (lf 1319065) (lf 1319065)) (node (lf 4228341815) (lf 8043744288718243676218) (lf 4228341815) (lf 4228341815)) (node (lf 6241869853) (lf 108861046964236) (lf 6241869853) (lf 6241869853)) (node (lf 140204310257855) (lf 9224137740059081523238) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 9887797112474236461060) (lf 3326247) (lf 1126008766681940038) (lf 9887797112474236461060)) (node (lf 59926403964941) (lf 7379508360984463310872) (lf 59926403964941) (lf 59926403964941)) (node (lf 8634004080183119200394) (lf 137449758998548) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175128777) (lf 1098968476816801812) (lf 16175128777) (lf 16175128777))) (node (node (lf 29139004497941) (lf 3490145) (lf 29139004497941) (lf 29139004497941)) (node (lf 16174686377) (lf 6862972507520915324956) (lf 16174686377) (lf 16174686377)) (node (lf 50033618231379) (lf 16375619700) (lf 50033618231379) (lf 50033618231379)) (node (lf 2007283) (lf 8781397859094644441110) (lf 2007283) (lf 2007283))) (node (node (lf 981886983952621706) (lf 954870333855924252) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 12416524441) (lf 7896107270340352737310) (lf 12416524441) (lf 12416524441)) (node (lf 5973286937) (lf 137448081276936) (lf 5973286937) (lf 5973286937)) (node (lf 68727731871803) (lf 1125984577426128922) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 98967590576260) (lf 9371729694952907980816) (lf 98967590576260) (lf 98967590576260)) (node (lf 17114325175) (lf 10805641224) (lf 17114325175) (lf 17114325175)) (node (lf 1826911) (lf 1071933684510982156) (lf 1826911) (lf 1826911)) (node (lf 3187075) (lf 9224281855247157641254) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 11074117765) (lf 3178765) (lf 9076707904856236048426) (lf 11074117765)) (node (lf 10920688686960707141640) (lf 6862900447727854010392) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 1515697) (lf 909815644810723340) (lf 1515697) (lf 1515697)) (node (lf 17114587295) (lf 9002749776382260445198) (lf 17114587295) (lf 17114587295))) (node (node (lf 7527046286980976582794) (lf 3359035) (lf 1099009158747635820) (lf 7527046286980976582794)) (node (lf 25841409253391) (lf 7527172385566955733016) (lf 25841409253391) (lf 25841409253391)) (node (lf 52232104534087) (lf 765702107411333156) (lf 52232104534087) (lf 52232104534087)) (node (lf 7584194605) (lf 14093533204) (lf 7584194605) (lf 7584194605))) (node (node (lf 118209782210711) (lf 3252619) (lf 118209782210711) (lf 118209782210711)) (node (lf 1098981675520925860) (lf 7896134290838605381660) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 120960776315090) (lf 7453115184498247565320) (lf 120960776315090) (lf 120960776315090)) (node (lf 1135043461982863572) (lf 9002902903167637831702) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 34636696870927) (lf 963877534855512118) (lf 34636696870927) (lf 34636696870927)) (node (lf 138001528610971) (lf 7822320299542938452008) (lf 138001528610971) (lf 138001528610971)) (node (lf 50033349713947) (lf 78074720927756) (lf 50033349713947) (lf 50033349713947)) (node (lf 68727732084845) (lf 115459727441956) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 84122371432581) (lf 3227927) (lf 115462277578826) (lf 84122371432581)) (node (lf 11342749833) (lf 7379454317788934766616) (lf 11342749833) (lf 11342749833)) (node (lf 8486466157489772093634) (lf 909815644944941070) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1810641) (lf 945833994321805326) (lf 1810641) (lf 1810641))) (node (node (lf 113811198828687) (lf 3375433) (lf 113811198828687) (lf 113811198828687)) (node (lf 105015105904783) (lf 7896161310237346398232) (lf 105015105904783) (lf 105015105904783)) (node (lf 122609439694991) (lf 91270270517286) (lf 122609439694991) (lf 122609439694991)) (node (lf 132507192090831) (lf 1126010965704917012) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 119309428007049) (lf 3309947) (lf 119309428007049) (lf 119309428007049)) (node (lf 12819292327) (lf 8043537107742221467678) (lf 12819292327) (lf 12819292327)) (node (lf 103367511432038939215151174) (lf 9076473698983914684424) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140204444672183) (lf 90170288537626) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 7010483411371519295630) (lf 7895891089861657165840) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 8389107741) (lf 9150512897748741242926) (lf 8389107741) (lf 8389107741)) (node (lf 138003407855771) (lf 9076473701182937939980) (lf 138003407855771) (lf 138003407855771)) (node (lf 69827243729007) (lf 8781596025174830497828) (lf 69827243729007) (lf 69827243729007)))) (node (node (node (lf 11476787339) (lf 3391773) (lf 135255903092846) (lf 11476787339)) (node (lf 1053937981860438154) (lf 6715398552731947221016) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1663051) (lf 270356) (lf 1663051) (lf 1663051)) (node (lf 958501) (lf 747682203089190932) (lf 958501) (lf 958501))) (node (node (lf 79724190736521) (lf 3342675) (lf 79724190736521) (lf 79724190736521)) (node (lf 3288703017) (lf 7895918118056491204636) (lf 3288703017) (lf 3288703017)) (node (lf 7583965201) (lf 17248600134) (lf 7583965201) (lf 7583965201)) (node (lf 9372026984762365821102) (lf 7453223278585886048278) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 102815008792731) (lf 878294296514854936) (lf 102815008792731) (lf 102815008792731)) (node (lf 3825639449) (lf 7379535385880762466334) (lf 3825639449) (lf 3825639449)) (node (lf 8191327264458147414166) (lf 93467615510536) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 113643749955258445950812216) (lf 10335649818) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 24741763391493) (lf 8043492064049366286352) (lf 24741763391493) (lf 24741763391493)) (node (lf 4228309039) (lf 9371927876426256826426) (lf 4228309039) (lf 4228309039)) (node (lf 8389369933) (lf 130851279847436) (lf 8389369933) (lf 8389369933)) (node (lf 9445881521099197104318) (lf 11140956198) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 95118293049483) (lf 3506473) (lf 9224471024023693590598) (lf 95118293049483)) (node (lf 97318390292645) (lf 8043591147639215128600) (lf 97318390292645) (lf 97318390292645)) (node (lf 59928820162635) (lf 891801246972297238) (lf 59928820162635) (lf 59928820162635)) (node (lf 16174882985) (lf 11140382740) (lf 16174882985) (lf 16174882985))) (node (node (lf 46731190509573) (lf 3539301) (lf 46731190509573) (lf 46731190509573)) (node (lf 16308986039) (lf 6862999529118679597084) (lf 16308986039) (lf 16308986039)) (node (lf 120410953392339) (lf 945864784204152902) (lf 120410953392339) (lf 120410953392339)) (node (lf 16846315731) (lf 7453250300183650320406) (lf 16846315731) (lf 16846315731))) (node (node (lf 51129237069845) (lf 878304192522305566) (lf 51129237069845) (lf 51129237069845)) (node (lf 67624059232299) (lf 7896134291938117009438) (lf 67624059232299) (lf 67624059232299)) (node (lf 16711885015) (lf 7748542312855034740744) (lf 16711885015) (lf 16711885015)) (node (lf 1702428837122097210) (lf 91270471270436) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 161631296618535) (lf 7896107262643771342864) (lf 161631296618535) (lf 161631296618535)) (node (lf 9371806279240076607646) (lf 88519813726216) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6376087583) (lf 9224479999337111142412) (lf 6376087583) (lf 6376087583)) (node (lf 3252619) (lf 9076870032243798425638) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 1597579) (lf 3326211) (lf 11409391658) (lf 1597579)) (node (lf 127005875364007) (lf 6198808653873847435288) (lf 127005875364007) (lf 127005875364007)) (node (lf 1056829) (lf 88520081440780) (lf 1056829) (lf 1056829)) (node (lf 6375989279) (lf 82472901722126) (lf 6375989279) (lf 6375989279))) (node (node (lf 112709673787525) (lf 3326251) (lf 1107996566927278154) (lf 112709673787525)) (node (lf 97318390243469) (lf 7822239225953552613400) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724082829) (lf 1107974029086474262) (lf 114912724082829) (lf 114912724082829)) (node (lf 136354878521512) (lf 1125991174495322132) (lf 136354878521512) (lf 136354878521512))) (node (node (lf 1237015) (lf 3285391) (lf 1237015) (lf 1237015)) (node (lf 16241868982) (lf 7527109337371195686940) (lf 16241868982) (lf 16241868982)) (node (lf 1089990970954113218) (lf 945866983227408458) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 68727597867093) (lf 108861718052886) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 85837127663781805736230924) (lf 981891932425502760) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 11585104751533025091626) (lf 8043735266125826129950) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 16711885001) (lf 945830695786921992) (lf 16711885001) (lf 16711885001)) (node (lf 140204578791611) (lf 9076545771971115532324) (lf 140204578791611) (lf 140204578791611)))) (node (node (node (lf 40133315338245) (lf 3244303) (lf 9076870034442821681194) (lf 40133315338245)) (node (lf 92919941079177) (lf 7895918115857467949080) (lf 92919941079177) (lf 92919941079177)) (node (lf 1630403) (lf 1098966829160628236) (lf 1630403) (lf 1630403)) (node (lf 761945) (lf 93468018163726) (lf 761945) (lf 761945))) (node (node (lf 43433863553039) (lf 3440961) (lf 43433863553039) (lf 43433863553039)) (node (lf 91277957943850287122137102) (lf 8855337958876459368472) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 61029271330831) (lf 909817295487451172) (lf 61029271330831) (lf 61029271330831)) (node (lf 68726792233005) (lf 16778215444) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 117659959279767) (lf 3408249) (lf 117659959279767) (lf 117659959279767)) (node (lf 34638307581975) (lf 9150566931048665137180) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106587207) (lf 78074452492296) (lf 48934106587207) (lf 48934106587207)) (node (lf 69827109511255) (lf 9224281846451064619030) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 86441664369572614550798358) (lf 963883583041880142) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 9224227824150619963546) (lf 7527055302971760164908) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 121510733439179) (lf 765688905285664780) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727329366077) (lf 137449960325156) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 110512261243017) (lf 3408153) (lf 137452510462026) (lf 110512261243017)) (node (lf 1342104577880981547) (lf 8043537104443686584344) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1646665) (lf 1107974028549603342) (lf 1646665) (lf 1646665)) (node (lf 1712289) (lf 1107963581578444814) (lf 1712289) (lf 1712289))) (node (node (lf 927837191354310794) (lf 3342667) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 131403384938639) (lf 9372062965723380514840) (lf 131403384938639) (lf 131403384938639)) (node (lf 131406606491791) (lf 891806195512819754) (lf 131406606491791) (lf 131406606491791)) (node (lf 132507191861423) (lf 137447141638164) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 972878685320454280) (lf 3473789) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 16577388695) (lf 6862972508620426952734) (lf 16577388695) (lf 16577388695)) (node (lf 119311441649815) (lf 90169080578056) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204310192311) (lf 9224110711864247484442) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1318945) (lf 6641530507245635469328) (lf 1318945) (lf 1318945)) (node (lf 12685058221) (lf 8043618184630142189620) (lf 12685058221) (lf 12685058221)) (node (lf 9224371956933029609626) (lf 7748371178268217606156) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 115457138711704186097745982) (lf 1125990074984267812) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 7453250302387237781643) (lf 3490079) (lf 7748542346939895201862) (lf 7453250302387237781643)) (node (lf 26941055131661) (lf 7822203197156533583896) (lf 26941055131661) (lf 26941055131661)) (node (lf 120410416455883) (lf 141300800765972) (lf 120410416455883) (lf 120410416455883)) (node (lf 1892519) (lf 765702099425329172) (lf 1892519) (lf 1892519))) (node (node (lf 97316510998665) (lf 3539287) (lf 97316510998665) (lf 97316510998665)) (node (lf 11879702697) (lf 9371657643955939688476) (lf 11879702697) (lf 11879702697)) (node (lf 14027432137) (lf 1319020) (lf 14027432137) (lf 14027432137)) (node (lf 13577380161132188794928) (lf 9076536757075279380502) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 102815008776331) (lf 918841536568459288) (lf 102815008776331) (lf 102815008776331)) (node (lf 12416639157) (lf 8043618172535514284062) (lf 12416639157) (lf 12416639157)) (node (lf 1777753) (lf 108860778528776) (lf 1777753) (lf 1777753)) (node (lf 16712130745) (lf 7453376403172240179226) (lf 16712130745) (lf 16712130745))) (node (node (lf 99517413531813) (lf 8043555114444149587984) (lf 99517413531813) (lf 99517413531813)) (node (lf 8523341855) (lf 725157614459142152) (lf 8523341855) (lf 8523341855)) (node (lf 16980353243) (lf 891789699281633292) (lf 16980353243) (lf 16980353243)) (node (lf 1056889) (lf 7453376409769309945894) (lf 1056889) (lf 1056889))))) (node (node (node (node (lf 1409359877) (lf 3482023) (lf 137450362978346) (lf 1409359877)) (node (lf 126456052383911) (lf 7600761203478323494936) (lf 126456052383911) (lf 126456052383911)) (node (lf 1564857) (lf 738678858970333196) (lf 1564857) (lf 1564857)) (node (lf 17114587355) (lf 9002704740385986658318) (lf 17114587355) (lf 17114587355))) (node (node (lf 95118293049477) (lf 3506477) (lf 9224471026222716846154) (lf 95118293049477)) (node (lf 792728653582860428) (lf 9297978751853001097240) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114362968260748) (lf 765700457674129434) (lf 114362968260748) (lf 114362968260748)) (node (lf 16040943787) (lf 945849385739436052) (lf 16040943787) (lf 16040943787))) (node (node (lf 47832447049751) (lf 3408241) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416622757) (lf 8043618171436002656284) (lf 12416622757) (lf 12416622757)) (node (lf 64327135158293) (lf 134151224066156) (lf 64327135158293) (lf 64327135158293)) (node (lf 7852433461) (lf 130851950936086) (lf 7852433461) (lf 7852433461))) (node (node (lf 990895282853224602) (lf 927848737299611694) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 16845873339) (lf 9298140884738121613342) (lf 16845873339) (lf 16845873339)) (node (lf 1794139) (lf 1107960283043561480) (lf 1794139) (lf 1794139)) (node (lf 9372081034555501134042) (lf 7453250307880231714852) (lf 9372081034555501134042) (lf 9372081034555501134042)))) (node (node (node (lf 40133852274697) (lf 3457297) (lf 111063962566726) (lf 40133852274697)) (node (lf 101716168335497) (lf 9297870665461944008728) (lf 101716168335497) (lf 101716168335497)) (node (lf 47834058006599) (lf 725162012908371982) (lf 47834058006599) (lf 47834058006599)) (node (lf 106390194915959185433296928) (lf 115458251046926) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 1216014783430656015) (lf 3547567) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 131403519221931) (lf 7600977376260437671960) (lf 131403519221931) (lf 131403519221931)) (node (lf 114912858300559) (lf 765703206922960934) (lf 114912858300559) (lf 114912858300559)) (node (lf 69826572574767) (lf 1098987168514752532) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 31337759285257) (lf 3506553) (lf 31337759285257) (lf 31337759285257)) (node (lf 11437512784544570728470) (lf 6420223629252828135454) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 65427317907539) (lf 1071931485487005704) (lf 65427317907539) (lf 65427317907539)) (node (lf 1684415537923154006) (lf 9003083047152732979222) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 122606218076311) (lf 981901280086278228) (lf 122606218076311) (lf 122606218076311)) (node (lf 4094124061) (lf 7600878309163263246382) (lf 4094124061) (lf 4094124061)) (node (lf 122610245066955) (lf 945832893064839180) (lf 122610245066955) (lf 122610245066955)) (node (lf 139105067245757) (lf 8781541981979301953572) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 900812294652502148) (lf 3522841) (lf 135254024044626) (lf 900812294652502148)) (node (lf 102816082665643) (lf 9371702677753190219800) (lf 102816082665643) (lf 102816082665643)) (node (lf 14027399367) (lf 90170758299668) (lf 14027399367) (lf 14027399367)) (node (lf 1892547) (lf 891795194289242132) (lf 1892547) (lf 1892547))) (node (node (lf 44531361898505) (lf 3490125) (lf 44531361898505) (lf 44531361898505)) (node (lf 8781442908838841073806) (lf 6641539521041959993372) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8781650092566125297806) (lf 93469293772842) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140203773452495) (lf 1126035154961088532) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 50031738724379) (lf 3383707) (lf 50031738724379) (lf 50031738724379)) (node (lf 135801968320663) (lf 8855220868584682405918) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116164807) (lf 9076536749378697986056) (lf 135804116164807) (lf 135804116164807)) (node (lf 9150697582724241866934) (lf 747682207786909722) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 270353) (lf 8043483056850111528976) (lf 270353) (lf 270353)) (node (lf 16980091053) (lf 8043699252721969889338) (lf 16980091053) (lf 16980091053)) (node (lf 6241869909) (lf 7305676342096147333132) (lf 6241869909) (lf 6241869909)) (node (lf 140204578824415) (lf 93469628776486) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 42334217707533) (lf 3227943) (lf 9224281872839343685702) (lf 42334217707533)) (node (lf 59926403964965) (lf 9297942723055982067736) (lf 59926403964965) (lf 59926403964965)) (node (lf 129207314768011) (lf 130852689133588) (lf 129207314768011) (lf 129207314768011)) (node (lf 16577781959) (lf 945846087204503572) (lf 16577781959) (lf 16577781959))) (node (node (lf 7674638256168252850312) (lf 3408225) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 11879686289) (lf 6862963500321660567580) (lf 11879686289) (lf 11879686289)) (node (lf 14027399313) (lf 17248927854) (lf 14027399313) (lf 14027399313)) (node (lf 16577896691) (lf 7453232285785140805654) (lf 16577896691) (lf 16577896691))) (node (node (lf 981871590655615114) (lf 981891931351760920) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 12416622761) (lf 9371783745845017919518) (lf 12416622761) (lf 12416622761)) (node (lf 8120901717) (lf 130851011411976) (lf 8120901717) (lf 8120901717)) (node (lf 2056315) (lf 9224263834251578359834) (lf 2056315) (lf 2056315))) (node (node (lf 98967590600869) (lf 7895990169053459496976) (lf 98967590600869) (lf 98967590600869)) (node (lf 17114325179) (lf 738678858701897736) (lf 17114325179) (lf 17114325179)) (node (lf 14832803997) (lf 9224281840953506480140) (lf 14832803997) (lf 14832803997)) (node (lf 2105593) (lf 9076689888258703278118) (lf 2105593) (lf 2105593))))) (node (node (node (node (lf 2483200005) (lf 3178761) (lf 7748542331546732412970) (lf 2483200005)) (node (lf 26940786663433) (lf 6420178589958019465240) (lf 26940786663433) (lf 26940786663433)) (node (lf 1548473) (lf 10805673996) (lf 1548473) (lf 1548473)) (node (lf 14967038111) (lf 7453223274187839537166) (lf 14967038111) (lf 14967038111))) (node (node (lf 6346382602072256233604) (lf 3391797) (lf 9003083080138081812562) (lf 6346382602072256233604)) (node (lf 1433647) (lf 7896044216647034552344) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 1098966830100152346) (lf 1695823) (lf 1695823)) (node (lf 1126030764498567338) (lf 1125993373518610452) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 1252047979033116695) (lf 3539313) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 16443154597) (lf 9371783744745506291740) (lf 16443154597) (lf 16443154597)) (node (lf 12544308438262711230484) (lf 1108019657409740916) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 139104933028021) (lf 7453376400973216923670) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 17044242358287) (lf 981891933230809140) (lf 17044242358287) (lf 17044242358287)) (node (lf 12819325083) (lf 7379508369780556333096) (lf 12819325083) (lf 12819325083)) (node (lf 52232909840411) (lf 9224479997138087886856) (lf 52232909840411) (lf 52232909840411)) (node (lf 9298289549712696230074) (lf 9224137738959569895460) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 9740205143287027277828) (lf 3277077) (lf 134153707094086) (lf 9740205143287027277828)) (node (lf 11879653541) (lf 6641584554839210524696) (lf 11879653541) (lf 11879653541)) (node (lf 118211393167559) (lf 765700456868823054) (lf 118211393167559) (lf 118211393167559)) (node (lf 2105567) (lf 135249460641806) (lf 2105567) (lf 2105567))) (node (node (lf 96217938927759) (lf 3260743) (lf 96217938927759) (lf 96217938927759)) (node (lf 105015105904807) (lf 9150512885654113337368) (lf 105015105904807) (lf 105015105904807)) (node (lf 122609439695047) (lf 891803996489564198) (lf 122609439695047) (lf 122609439695047)) (node (lf 1648379043718479918) (lf 1071967769371164692) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 84628054252200188107194376) (lf 3219847) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 16577405111) (lf 7379454321087469649950) (lf 16577405111) (lf 16577405111)) (node (lf 65426781003799) (lf 7453160220494521352200) (lf 65426781003799) (lf 65426781003799)) (node (lf 140204444672243) (lf 9224470997635414523926) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 105014031999119) (lf 5756068777307456864272) (lf 105014031999119) (lf 105014031999119)) (node (lf 8389107765) (lf 9371783754641110941742) (lf 8389107765) (lf 8389107765)) (node (lf 138003676356763) (lf 82472767504396) (lf 138003676356763) (lf 138003676356763)) (node (lf 1153060609606779068) (lf 8781559996377811468324) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 11476770955) (lf 3293467) (lf 16509747308) (lf 11476770955)) (node (lf 129205167055019) (lf 7600833261072361553944) (lf 129205167055019) (lf 129205167055019)) (node (lf 14027399305) (lf 141298384551956) (lf 14027399305) (lf 14027399305)) (node (lf 133056612319426) (lf 1107967979624251412) (lf 133056612319426) (lf 133056612319426))) (node (node (lf 82209907429036952849072140) (lf 3227987) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 3288719405) (lf 7526983236581629083676) (lf 3288719405) (lf 3288719405)) (node (lf 5436465225) (lf 13288128545) (lf 5436465225) (lf 5436465225)) (node (lf 9372026984762366017742) (lf 6272631657866327261206) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1270064576834273307) (lf 3539327) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 3825655849) (lf 6863008537417445982238) (lf 3825655849) (lf 3825655849)) (node (lf 135804653068439) (lf 747672312182259720) (lf 135804653068439) (lf 135804653068439)) (node (lf 66528440393817) (lf 108861986488346) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1319057) (lf 7379409277394614468624) (lf 1319057) (lf 1319057)) (node (lf 4228341807) (lf 8855419042361449857082) (lf 4228341807) (lf 4228341807)) (node (lf 6241820749) (lf 111060070252556) (lf 6241820749) (lf 6241820749)) (node (lf 9445881521099734106334) (lf 108862791794726) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 9887797121270329483268) (lf 3375401) (lf 9076870049835984470086) (lf 9887797121270329483268)) (node (lf 59926403915789) (lf 7527082313574408159256) (lf 59926403915789) (lf 59926403915789)) (node (lf 8634058123378647646346) (lf 738678859641421846) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 15503794345) (lf 1107975676205760532) (lf 15503794345) (lf 15503794345))) (node (node (lf 46731190542357) (lf 3514795) (lf 46731190542357) (lf 46731190542357)) (node (lf 16174686353) (lf 7527055294175667142684) (lf 16174686353) (lf 16174686353)) (node (lf 185823237144659) (lf 17248977012) (lf 185823237144659) (lf 185823237144659)) (node (lf 16846348531) (lf 9076545764274534137878) (lf 16846348531) (lf 16846348531))) (node (node (lf 1286173) (lf 981891931620196380) (lf 1286173) (lf 1286173)) (node (lf 16711622825) (lf 8043681222930297585694) (lf 16711622825) (lf 16711622825)) (node (lf 8120901657) (lf 7453376393276635529224) (lf 8120901657) (lf 8120901657)) (node (lf 69827243499579) (lf 9076870025646728658970) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1368103) (lf 7896026197850478526480) (lf 1368103) (lf 1368103)) (node (lf 12819226783) (lf 891801246032773128) (lf 12819226783) (lf 12819226783)) (node (lf 6376087639) (lf 9003083041655174840332) (lf 6376087639) (lf 6376087639)) (node (lf 3195139) (lf 9076743931454231822374) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 90169349832837) (lf 3244301) (lf 9224281857446180896810) (lf 90169349832837)) (node (lf 10920724719606218145800) (lf 7379409281792660979736) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1515681) (lf 945844441829752844) (lf 1515681) (lf 1515681)) (node (lf 778333) (lf 9076536752677232869390) (lf 778333) (lf 778333))) (node (node (lf 7527046286980976582788) (lf 3473723) (lf 1108016358136594540) (lf 7527046286980976582788)) (node (lf 61026049810471) (lf 7600959361861928157208) (lf 61026049810471) (lf 61026049810471)) (node (lf 61028197556295) (lf 1157518573728776228) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727060930637) (lf 884756) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 100066162573463) (lf 3277175) (lf 100066162573463) (lf 100066162573463)) (node (lf 1499191) (lf 8043708243428550230044) (lf 1499191) (lf 1499191)) (node (lf 134154915848402) (lf 7748263089678137262088) (lf 134154915848402) (lf 134154915848402)) (node (lf 1135043461982863540) (lf 9224263832052555104278) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 52228882915343) (lf 918841538850160698) (lf 52228882915343) (lf 52228882915343)) (node (lf 12550758555) (lf 7896107275837910876200) (lf 12550758555) (lf 12550758555)) (node (lf 67626072694811) (lf 639588120148426764) (lf 67626072694811) (lf 67626072694811)) (node (lf 68727732084829) (lf 11006738468) (lf 68727732084829) (lf 68727732084829)))) (node (node (node (lf 92918464454789) (lf 3277079) (lf 13556875338) (lf 92918464454789)) (node (lf 11879653513) (lf 7527028270378879615000) (lf 11879653513) (lf 11879653513)) (node (lf 963883583378350274) (lf 945844441963970574) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1810593) (lf 8781596013080202592270) (lf 1810593) (lf 1810593))) (node (node (lf 783713206245908618) (lf 3195211) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 131404458746027) (lf 8043744270026546003992) (lf 131404458746027) (lf 131404458746027)) (node (lf 131405532717199) (lf 1071947981584711718) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507192090799) (lf 1071972167417741332) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 828750302635278472) (lf 3342715) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12819292311) (lf 6420241643651337650206) (lf 12819292311) (lf 12819292311)) (node (lf 103367511432038939215151126) (lf 9224047651573859532808) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905775308983) (lf 7453223280784909303834) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 8191075032088930599054) (lf 8043465042451602014224) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12685107381) (lf 9298086850338686091310) (lf 12685107381) (lf 12685107381)) (node (lf 138003407790235) (lf 84671790792716) (lf 138003407790235) (lf 138003407790235)) (node (lf 69827243728959) (lf 9076743930354720194596) (lf 69827243728959) (lf 69827243728959)))) (node (node (node (lf 13624270987) (lf 3440925) (lf 137454926381166) (lf 13624270987)) (node (lf 1053944578930204810) (lf 6862972505321892069400) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 50033081294923) (lf 1318932) (lf 50033081294923) (lf 50033081294923)) (node (lf 195720855257124) (lf 765696601867108372) (lf 195720855257124) (lf 195720855257124))) (node (node (lf 97316511015053) (lf 3391829) (lf 97316511015053) (lf 97316511015053)) (node (lf 3288702993) (lf 8043492070646436053020) (lf 3288702993) (lf 3288702993)) (node (lf 14027448525) (lf 13557309514) (lf 14027448525) (lf 14027448525)) (node (lf 9372026984762097385646) (lf 7748371183765775745046) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 120407194837147) (lf 878297595049787416) (lf 120407194837147) (lf 120407194837147)) (node (lf 8120639541) (lf 7527109338470707314718) (lf 8120639541) (lf 8120639541)) (node (lf 9076798002144061571222) (lf 7453250292487068925960) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13872528070710259286072) (lf 130852219371546) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 3020234789) (lf 7895963147455695224848) (lf 3020234789) (lf 3020234789)) (node (lf 4228309023) (lf 88520216551438) (lf 4228309023) (lf 4228309023)) (node (lf 6241755165) (lf 134149814779916) (lf 6241755165) (lf 6241755165)) (node (lf 9445881518900173848766) (lf 130853024677926) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 112710479093899) (lf 3195179) (lf 9224480031222948347974) (lf 112710479093899)) (node (lf 97318390292621) (lf 6863008534118911098904) (lf 97318390292621) (lf 97318390292621)) (node (lf 59929625469003) (lf 909815645481811990) (lf 59929625469003) (lf 59929625469003)) (node (lf 16711753897) (lf 909818389160312852) (lf 16711753897) (lf 16711753897))) (node (node (lf 10182836931263069331460) (lf 3178861) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 12483739828) (lf 8043591149838238384156) (lf 12483739828) (lf 12483739828)) (node (lf 8929206034056162730178) (lf 108862456561734) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 2056435) (lf 7748398205363540017174) (lf 2056435) (lf 2056435))) (node (node (lf 33537051025421) (lf 963877533244899358) (lf 33537051025421) (lf 33537051025421)) (node (lf 67624059232283) (lf 8043708244528061857822) (lf 67624059232283) (lf 67624059232283)) (node (lf 14564384921) (lf 909801898767892488) (lf 14564384921) (lf 14564384921)) (node (lf 1702429936633724986) (lf 7305658340891777351716) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 161631833489447) (lf 7600977371862391160848) (lf 161631833489447) (lf 161631833489447)) (node (lf 516153) (lf 1071945231127920648) (lf 516153) (lf 516153)) (node (lf 6376054863) (lf 738668406630416398) (lf 6376054863) (lf 6376054863)) (node (lf 3260675) (lf 9224443984833743274022) (lf 3260675) (lf 3260675)))))))
set_option maxRecDepth 524288 in
private def p39329 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc8414b84a88c4b37ec6f78dfd0a7b1a3421486fb1f850c860cb8321004a4552190c00f001a125c6d6832100ca369a298c02500461fd4007800d054a07f443788710ffa2004413883f0162044c24b84a50a4a36b4214832100ca374c3128dce86433734151c4290d2a11e2129c0250046065c3fa861f02ee03340e780c904a60a5c15282a3014e14f47d68531001e00348a28465075e22fc46187f9100220ec49d811302220c84896914b102a1de44a687e30c021f22298c023039e2324232452b8a6214ac31748c9801e003445f88c30ff2200441d885511913eb6007859d0b423eb402b8e889f8719a432b4fad8192004400580971f5a23fa7d7c7f9117e11827d6c28309523f04745c42b001112a634984a891ff003c74448d18d1a195a464c15902220ebc1c3912d10d7253c44e47f5865a44f229ec177001e00440059151012e14f414186a9801210a47cd453d8a7a10a4801453da2a20022254c3a104c1129e345865684a700940cb9155094e0094011819722560cb418f861f02ee032400780110016125c1299153094612842d081fd10e2200441f81130a4a12a400380572026234422244a9812e3a441418fad1f8a3f0c7e386fb0cde2322129c02504a623fc3fa886a84a7125c29e83bd080e129c0a7858f0022003400781cf019a187c0128023032e44ac444832d063e05dc064800b0952128c22f84a10b3a168435486e30cb207f44388801107e044c2928253000e015c74586f50dfe40aa745c5072042409481189358cc223263e5875284a7025c464828304a619947d786691f61094e86583a1049e094c36d8fc89193232474588d18cd619bc81348c9a01e402489a900c89531754008800d001e073c0668025004644ac4448327065a0c7c0bb81fd092e163c01180cd019e073c064800d0022002c43688710ff2200449a883f022614948a184a91192025c04c847b0d521ab432c877b11a20a0c898864b0c9e11e47dc866f1f5144c689988e3884e1112468c8c92002109c80184790d22403a464c00700ae016480e90110c4b19bc22244a98bf212a44688815119224348ab86e50d5114f625385d50022003400781cf019a187c0128023032e44ac4448327064205dc8a5912d030e205442e886111c6202c40788a5119a44ec012819722aa1fa43158625004a008c0cb912b065a033c064800f001a0044005915710d61fd447f86a922a614f489881128a7b12842ce853c90d721ac0fe515788be120a253c025032e129c8aac0b1104e1ff443781fca2a7454404b900705063e7a8a8c05700b23a32253c025032e129c1d79140887b109c21e51358f96432634586d6894f187c01281972282003400781cf019a0094011912b225a20544a688e3113a0c84193914b065a0e1c86484a7094a07f443688710ff2200446a8935107e1de408987e308162294405885d030e189c2ed9134a19344ac193832d229e1de48648934a29f1f8c30287c8a28345040ac514d8fc61f22896c85b114644b28a5c7e50bc2102c0c388a52293250c42e51478fd21b942058911122622a2444c3b904f22224446880b101e2294430912da25a44ea8a2c15910aa200446184649273235c2d1c91d127114b629a852d0b4618bc474894f11d9450e2ff84a50a6a1284296862f11da2054474894d0b461f243bd5141a192214289fc0570506025a89ec111107e200443881fea2770c84193840aa2731bec32b5137929e238a899d039206e1d8c37d874ea1970c1c37d86ff1d9d426e86c84628c3f187c0128d17853a18a686582488c3f00940118197053a44ac1938321065a0c7c06681cf001e003400883b90c3e061c42e88611016203c452888d081609ec32c829d004a18a4183837b21964482314c6f50df6345a30fc1970046009414e912b063e0cb419083272266044c1dc8011001a073c06686290baa102c452880b111209ec0fe886d0ff2214446a815906f60e1430f85350cb20c1c37a86ff0e02426a30fc5d50c52102c451881511c6176c313861f226b13e429e5133853a0094898c83f100221c40fe512f912e2264405880d114a217c205912d8c52061a895c1fb022244a64389127920e20fa892c0190929448e2cf90fe917323ac45c480990ea13ec40488dca2430a74126511f802644768798001223743844295119832a056288bc809110d4456442880380022014401511388ca43641265111901221d2887c875086a443640488baa217065c0ac80b110a2442649b8824a20f1544093510591661fe445f8464a20743e421a51018cc2195a87fc53321fb10d487dc4fb21f322cc87bc93711a9230648e88c0a1eb1bfc32b4835926620d2879c17902ad43c647588daa1df241c46c50ed842607fa875c29f049143a61528200a1cf05e40098104903b24cc40e50e588c6438e00088c121c324743fd50df8fde1fb418b871ea1bb435c23250db8856195a86cc88521af23ac46250d5893e434e23290d1886a42f445f50cf80a6037406150cd84c60922865c87f21931fe443681fc84ef005c13b848102f201e2863c0190ca643160298008a187196c65150c1a162093285fc885049942f649b88b29103247444050bba166093285cc6530ca2154428350b7853e42d685590b3840242c643f90af926e21b2856c49f086942ae14f824ca1530a7c10050a7893e1192852c6710e95) (ReplayFast.packedGroup 6 0x5dc0cb8023014205143548b390292041c0118025019200440058801063e044441d87f910a221fc45f815906f60c144bc836704c60f1c1248f7b193a327c19e81bd104a1092400c0c900160c1c1bd815910aa200444188c312f20dec007801104c62dc2354c1450a5a019c0bb8197004602843548b39814e36d2354c10700460324007800b0d520c7c088883b0ff2214443f88bf02b20dec1828367062625e4131828704923a0473d46a982920094064800f00160c1c181837b1f5a0c3c0ac88551002220c46186a912f3027c23d84628d530efc1bd8263050e079c1238b2f07d6316a0a2c011028a1aa402c800f1cd9209617282ed165d1aa60a2801100161aa20a2c52d00ce05dc0cb81490142051402c8979001e002c14b8b391cfe0a241438825199525e60838023001e0084005897903ea319c898830692f3003c0088289050e43ec654882586f637ec18241458292041c0138023004a032400780210016025c1448287028a0c7c088883b0ff221440ac837b060a0d9c6308e7d18be2092296c00f1f0616746358f830a5a053c0338177032e25e405382970046032400780110016399c1508e65063e044441d87f910fe22fc7d54e659ce63edc7324979832e05dc033814f0a5a029c7c18023019225e418f811110761fe443f88bf1d7d3eae125846104c611ec04f4ebf80163afc04f847b08c13afe007826305120a1c1258e7b06663a0619e8c5b98b2316c2124979814205240cb817700ce163c0a7852d014e3e0c2ce8fab000e0a5c0838023004a03240078021001625e404f847b1d0239ec7e282089d030a5c1508461117e1fe441d81130a4a141c7408ebf1f6f19b41084fab8192003c008800b012e0264131847b1f56399c7d7c46121b2092a7d5c0c90016026423d8097020e008c012800f004225e418f81111f5e20ea4bcc30706063eb40f3897922553e0e0078f830dfe3a9a7c1c52d052e053c0338197001e00440058f83000e01646658e7f1f023e3c7dd82a11f6e1a2c33686569cff2ce4633c1f503e20d9c1898e7f18ce319419e913496730c1c18183bf061e39fc75e8c6718ca2ce41044ccb8046003c008826321f60c7c088883b0ff221fc7de826305120a1c1258fd31992332c19988249f0714b40a7806702ee065c01180c90022002c04b82631f063eac18f811110761fe443f824b1f153ef61258f8e9f570a5c18383c11f163df41508fa1051a19b4176820a9f0705dc064800b012e098c0a781970292041c0138023004a02840078021028a0c7c088883b0ff221fc1258e889bf70d9c73f8c6718ca209619e8424828b0c1c1818fad03ce0c3c59b8a1318be0512296c00f0a5a16744128c6b8dfe1c047604825829e065c011800f104a0c7c088883b0ff221fc1268e88904b14b42ce912d000e053c2c7806702ee065c0a4810700460324050800f0022002c18383031f5a209404f847b18d6399c1268dfb10fe125c25184a10ff220ec08985250a0e3e0c7de8fab0cda1112635c00f18d544ee2bc85eb0a4531ae181830f060e0efc00581f11f8a093443f87f91076044c29285071d823a046348c6b167144d611184249f8b0c0c1878307077e39ec62c8c5b1d2e2ce61118fc4904b001c2c780270046009400780110042098c040912b1672117c05888250ff221fc5b8c2471ccd2ce659c8a2116e20dbc899c1d5028b16240a2512b861e44ac0f385050a0e284c2bc8fa983aa0512296d12d00b2053c0cb800f195214b437f8ebc9953008c18f811110761fe443f800f049a3a32296d12d00b2001c2ea814f00ce065c0a481070046033c0e780a1001e0044010800b060e0c0c87d91311f023e3c654824d10fe1fe4412883b0162044c24b85f90a4a14b47d48673088944c61df830f1d7a319c632813f073206f421281f105ce285a896c14f02ee065c01180c9001e0044005809704c623fc123887f0ff2209441d80b102220c7c0048427085210ac32a90fb0b3a128481850fba1f63e6a895c3c1050e0c3c7608c6918d63f1287dc30706060f04143830f1d7a319c6328fc5873210927d6c1d107da06f26fdc0b108c237ce4128937117d37c63278008967f43dc43648c988c6222646088d68f9323ac49e461f8162094e19088b480cf094c0128023032e1fd430f800f001a019c6d38b3f0f92232415280a7000e01946da8ded1bd619a44444defa15e22fa6f4c53521f610ca464c00b001a003c0128023032e1fd41298067167e1f240538db5119200226e8c66b0cad373e34a86569b6b11948a288bf06f61fe4183883b063e04423e4c00d001e1fd43e48b3f8df636ca464c4291bad22266f5883f8d1e195a3e4d12b063e0c1c1bd91408a630ef48a542558d1e3f0a033c2530c3e003c00680670b3e16846d38531001a002c12a877988520022312c0b110de0c8648e882684ab3a2c6f440678b1e094c0128023032e1fd430f81f70292041c06681cf0142003c006800b064211742ce80670c4a001c12a82a51b6a1bfc34983a10f32432c18283f506ce0d443a387cb0a0e37c212ac7f5020e003c006801122560c7c44490cb072a0e8412a8251185606f459f4625801a003c01280230fea002c31283a10952432c14b831f225518967458df280cf019c7458dd08643003c0068dcd064214c60328dac864300340128023032e1fd429886251b9a)) (q (ReplayFast.packedGroup 6 0x28dc5038a4f148e29141da81830fc6175442d885d077620544058a4311d223bc29585a50ede1ddc3b88a3b149a0f147d5c7150f6923d605081d1038a184431b8dfb0192059c47a49458fc624a65408a7508062a4a47ac17311c301546d4416783a2059c43182ed07821092431c0971fa5101e0e8810701420084203840f038a18cc0a048518ebe1c3640689288a2b0614288c62f10ba250c477440783a204fa1ddc5cf080d06f6431818280cf041c0138023004a033406781cf0142003c0088149032e019c0de840f082e107c6fd83bb140a284c1b7836906ee286450d8a2d0fce100c0a988510ff220ec089818f09eb17342f485ef14522894203c5f709e9100e1ea84028777107c08380211f550cae3f3830d112e202c452892708160cac3ae41bd80ce065c0a480270046009406680cf001e003400880211f8e06f45028a13143e074c896840d080e063c2f785f10be628945108a2f1cd2079c50a83bb111e44aa241c4e709961344234867d0db102560e985f1012a0642203d12d081a065c0118021001a003c0e780cf019a05240338fc7037a28140e98a19031e17342f485ef0be217cc5148a25144228bc20387e50e1a23d43ba87a9128a251c406880f11c2233428a859d090513d62b484f50c5e14448a9c8ef11bf250c46f48f587a628740a983e907de214450d8a310ff20d543f1883b0816044c45585690c02204640888f50c5d232e1f591531439101e2eb912d07a606f4010800d039e033c0118027032e019c7e38107080e0eac50e815307d20fbc1f58851143628c459c87f9014e20ec08985690c021cb431788ed11de2054405894d11961f1424191558b4245128a9c3d307e20fe450d8a3122831f8c2014fbf9f6214d47df512d832e008c0108011001a033c06680250292019c7e381bd140a074c509912d0792063c2f885f3226228845178a150bbb0eec2ee488f8bae1a8c447488b8c66132a13dc7ed0fde1fc45178a2d145617641dd87070ade1a8428b827b11c224ac445513187920bb40f39130a25b0084008800d001e073c06780cd004a008c0a4819700ce3f1c0de8a13140a002c50c912d228245461e6914383ea39a28a0c1d3031e10942f885f305da28845178a15076e1772467c5670af6161c2c08a27145a28941af870b0bb205122eec5dd0d4e223e13d8485111e23dc467513d8816453489ac8a3225f253c4a6512d801e00443f087eb0fda1fbc5188a2f145a0edc384835f061a225c40588a508160f6c1f0815302223f164288f7b926e20ea73dc7e10fd61fb43f78a31145e28b41f28db5876e0d7c29cc7090a7106f601080230292019c7e38107014207440de81bf07ee1034318861b031e283a6d2ca61014e2a7a628c7290e5a2b02599cfc10b3a3eea201c3ab06aa102c201830a966329c40538aba965f29740538a84965b296c0538a78941f28240538a0e8a730c342058403912e250c45241458fce145c46f880b11de249c31785390eb9019e0cb8149020e008c01280cd039e0284007800d002205143b7806706a6103c20b8dfb0806284c1b783691432286c1da8ec1193e0e9c121830b113244bc40683dd1116285c13c824f1429100e20b840f06a60dc41ba836b1ef62cd45998b31074e0ed4121830b113244bc40683dd11162cbc13c824f1659019e0338197020e008c012800f001a00440108db51f8e284c201912c90a7056446b8531923a214a201c0210046041c6da8197004e0044006800f039e00940a28fc7143e284c03380cd1b4a0f4c20684111cf63f141208c51063a19fc381833d145a286c1ad84030a62289438d8a2e9f8b065c0838db51f8e3f145094e7b8022003400781cf019a008c0128a13004e287c20a840d07a61dbc50c83b50cfe28b41af8531225e0c3451787030e161ed42f68a24880715bc2ed851711be2384405880d124e217c3b08403030d369601080231b6a00940bb80c9001e00440058da51cf639a2898cca31942109273dca1302ee44fc1898e7a9b4b008c0128a130192003c008800b1cd244fc0fa82ed0512369273dc76f02920e9c6d28a1d04460e1473d4da58ede052462d83a7070a28720a2c067032e0524083802700460094050800f001a004401081452262103c6fd91351426368c1128da4a26b107c0838faaa26305140338197020e008c012800f001a00440108db51cce284c896cda304523692895c67d145543ee1cc833d21ef1bfc183413f820e04fa86cc67f14593f4e0fa8da298230bb41e381e7181f304460784249f8f041c7334ec1876a3b027e2c2291cf93ef637b86569f570dd46584f838de2399634986569b6b052405081d1037a05246da814f1cc93dee1d7835306e20dd41b58b3116663b061ea8ebfa25e0c2a740c6730cad39fe1e382ed0849399e0ea813e9ccb104c05081bf07ee18cc308861b1f5229ac0538ab49bf707440de4db5882602840df83ed07ee18cc30d8fa919972a540538a5e99632cdc654c5890281327e59a83751439218e431840b102222aa62bcc5518ae10925d1ca4d22662e8a635ccaf19621092633c00f1d352dc63458dd096732d248998a16828b05dc064800f0022002c0a2897980ae025c1418e688a5b3f2c32c8fc6828b14b40cb8023001e051437d86ff0e023b3c76085370226209627d8801a1ee20ea354c855120e220a0a2c52d00ce) (q (ReplayFast.packedGroup 6 0x15403080631fa6369c6d682630492221440288c5129a119240ac8e1019202840b7816d07de205427090c90c1a2b1c2654815902a1f8c59841838016101c474815b00ce008c06681cf01920284007800d0022060c14b82e710be01540308063181630247e98c071b4e0b2c6d68263084a080c1e0824902e222142c78805118a11940528a1b143a100c50c485f85ce05b4431880d8782318462f842483072384064816f02da218c1e082ed0306302c6038424864b314c627842483070284064809903060c2e27390c90c1a119c2654183839e283c59683b50306217c4068899064a0c2a4a2c3f907d60fc44a24a5d9446028c532494d814a232c50c488d914a102a430c3f907d60fc48ab894490b7043c542481587a6073c5078b2d076a060c42e880b114a102c192c35f1d8109e617383b90306216c42e8861102a202c407894d114a223413c824305960b4410186ab0daa2a0455687e3229a0c9420548e980ce1fd60078e608a570a740fe44839436028c52e4407820e008473341858a02140c37e85c682cf059c05380a51691059e5b980a31771056e0338107004e008c01280cd019e073c050800f001a0044010800b03a2101c0b38353081e37ec0e285f50c22185c30e818502ba056c2418a4f148e291451d87e307b61ddc295836d06ce292c51b872707561de63e285a5a26a102a295ca4f0fc6291451c872d080628dc1b9889c8907073c1b78369128a002431a8633084e116a0c2c1070142074420781c50c3a185c30886310bea108420b81cf0906281c5278a47148a1f8c2ea83bb030a290c42d885d102a202c47488ef0c5e14ac2b585a514961dbc3b88fab1499120e08380a103a2103c0e2861d0c3618446fd835301920dbc1b48483083a103c3bc805500c22a6c6d1477986de1074207817310c6093c11882ca8907073c5988a0f165a2cbc1da83e11d7d059e20381d1020e008c01280a10016059c1fb84830ef2257451a80a71482186c0df815b00111de6241816707f60fdc1f983ed082a10341e9840703a2041c0138023019a033c0e780a1001e003400587f50c3606fc0ad815f0ef22ab45498a6115022a943f187770ea2332c3248da515521ca45624da58b0615f455083bb1545332e2fd87e309c62a9c35787c7121b253440a890d0dc91de627090c90ef2132a3fac48302ce10340e887f50c6206d40c747f58046101c0b383f70022003c0e780cd07da332c1f98b2f07f62cc43f18403165a009c6d28483082a074408380a1001a002c0df815b0fea15ec2c38c51113b1d3475247f596622cbc064867f113a1fd453e84e70e52452a53ecdf114fa1d2a8a5ce771b66079c04d489d8c921d460c58da88907059c1fd83f707e60fb420a83d3080e074403380270046009406681cf001e00342418a3d140e293c51d8a39146a1f8c1d780a70306290442d885d0c36138440a880b113a2294205835b14960e242c387770ee6192452385e71499120e0b383fb07ee0fcc1f68415081a0f4c20381d100ce041c0138023019a073c050800f001a1d448ab914b0c36120c0df514b87f60fdc1f983ed07a6452a8abca0d155a2a4c54087e3075e060c42d885d102a202c44e88a508160d6c55483890ede1ddc3b98aa515561c5c2f387b489070324007800d0016238486484831b51452e0e78b2f1b4a2cc46658a0f0fc60ebc0c1885d10162294205835b1d8319fc3facab7014e29b23a8c16707f60fdc1f983ed082a101c0e88107004e008c06681cf01920284007800d0022002c3a889450c3613843fa81bf0af63b043244945928a2ab23fac1950fe9120e04c867709052b1e2338ac6a193109c00447f58cee19fc108874d004600940078e7d0fea3a92760c8e102e61794563c0991b511d460e78b2f1996283c59683551d81059e20381d1020e009c01180250142003c010800b1bf6071431886330c6a18dc30886170c3618740b3815b02ba2b1c1e484250ea228f45278a47148228ec3bb80a7146a0bac52486ad1d42116c753866b21911d461e48425020e0b9c6d287510cfe0bec865912d845a0d42865cdf10e911d461738ccb16620f24597867f18a22b123a6c74d0c9a1d42562c30721961bd437f87770ee61ed4562512b86a23f1e37d8304958f0c1453ec6550011059e08380a103a2071430e86170c2218dc31885f5080e019c0118025019e073c007800d02ce29f45038a4f148e29143f185d507760614521885b10ba205440588e911de18bc295856b0b4a292c3b787770ee21c6451d8a4d077e1ed253ec00b001a003c0838167014237ec0e881c50c6e39fc0648a779b5223d602a80968a231bdc3a44167820e02840e881c50c3a185c30885f5080e019c0118025019e073c007800d0022002c47a883b02ce28dc5038a4b148e29141da851090771f8c3f38ac68a2317540c1856b0a211fe640988f882cf002c008800d001e032420380a1020e37ec0e881c50c6e059c06780cd004a008c03388f50c3a186c30886350c6206540e7817300aa01840318fd31b4630246d38dad04c60bb421283a9079e124453b8a9b141e29f40c1831f10ba0444405883b114a1fe443f82490496029c1eb8ab706be102a54dc229059529f60e78b2f1662283c1aa840307c2452c54d4a7794fa29e422f8a7691eb041c05081d1038a187430b86110c6e18c42fa81cf11ea) (ReplayFast.packedGroup 6 0x286c1aa86430af6161c2128a27145a0fe4395889c86ab256c3bc8a1b07c2288c2b58a270cfe28b439583551436289c516872b05ce0f240e9842507f222721f0c95b0ef2286c41e87e10fd61fbc3f88a31145a28ac30283e10e521ab4486914c907b256c3bc8a1b05ce0f240e9842507a60fe41f58a31143a181442d867f145a1ca44308a250ade20f444c8a290bd2218a44cc7e30b9e1ddc405c62f10161f12430c3c903a617bc752818f0326015453e485b8792074c173842507f228c44ad87791436289c396867f113920f630287e309ce13b45108a2b0bae1ab4317914d101744bc476427b92b6073c402827b0c6618ec2bd85870b02289c5168a250fce0eec51485398012058c23681bc84f713844ad8515144e19fc51687e709ea28941dd8a29061a105413d9131142913d61e481d30bde063c470819286ab1fac3a68c72861b074c405430b80160084008800f019e0334011802702b6060c09f8107039e028427a81a3034a029418582e7061a159c321857b0b0e160429c87fd06aa281c193435585ce074c41e8a8915822af41aa87e70e16100c1958a970752218241ec10f151a2a1c3f3835f0e160eec0a28a8b0bae205454147fd820e25a4559877910b514e608389610ff90c361738107107a14e4270867f0ad60c341f882030ef20b4c1a880070caa1b54865456b8c2610dc2b5889788561572186c1d3061a2a2456087e708062a5c1e183eb084a1fac3a68ac30e5231ca186c10f151a0c3444b87eb15221d343938c72912f074c21283f907d62a4453f87270bea2a2c405c5e911310c361af87e707520f442058a8f114a1c244058897061914e617381d312d21de45428355119619fc55b87e708062a541e184250fda14e455c48cb87f20fac55d9141152920f6083896114f215ac3feca7b021e29cc3bcc3f1119d15ae2708613086e15742b184d10df2198c36686568617028c08381cf0142201452d84e10ad6159c31d857b0b0e16045348a6d14ce1f9c1af870b0776051453585d714c601fe233848d00fe0c2a2b5c4e1014606940d181cf0cfe29b43f3835f0a2a29a408784830ef215ac3f68a6f0a730edc29c456b83a615ac32447798bd217bc53583bb14cd15ae2b5835f0fce183430c8a6b14e21c9c2fa8a5f140e0bb452883b30816214445345f586be1f9c3bc44f580160084008800f019e0334011802702b6060c09f8107039e02844ad8a1909ea0a5c17388cb119e286c86c818303a6056c01180cd039e003c00887e706be100c2fa8a1d01620f0c41384250ffa1fb441e8a2f02260edc384856b0655233e173820305960b4c1a886610d1e44e22fac35f0fce074c2018a1d078610943f587ed0fe228c45178a2b07c21ca41db86ad0b4a453a27aca1903a6041c0e780a1100a2ce427a85670c7615ec2c38581119e289c5168a25145e1f9c1af870b07760f440a28a29031e175c0b1830b144113d650c8e7b09c2074c28a8a2709ea19fc51687e70be913d628a8a271432286c33f8a2d0fce100c50e84f514130f0c27081d3031e0584474d0c908b5025604a8a208beb17d427a86488beb0d7c3f385f50c1a18645148a310e4e0f944748a07143a1de61d587770ef1281e0e983c307d21092474c3e506be1f9c17682f5142a28ac1d986af22791456270843708b504fe0e9813e864f0fc4101912a837b06142e1418382b6019c0138023004a03340e7800f001a060c1a981bd064e28f459b8aeb06e20de40d18b970a2a2e82193c35306de0dd41bb8a75143e28344748aa8837b060c20e840f06a6056c0338023004a03340e780a1001e003401083271412284c50380a3034628d450781bd075e0ed41dc8a3b146e28cc1b3824f05960b44336820e941f1f9c3f48a4b0cf22922504c41f12f3041c654432783060d4c0ad806700460334007800d0022002c1b7836906ea0ddc1938a091b52032405088f512f2107420b840f059608941464a09839e120c50480a307ba281450c85151459282650b8a0914b629b4474c1a30a2b0ed43f381bc880f029c0528a16864f0dd41b4836f083a103c1a981cf0192028472d8da1044a44fc72e8e5f05960a742418a0914b60c9c1da8ebe8307056c0338107004e008c01280cf039e003c00680210306101c51e8b3715d63ea40d285670b0a162c5ce8ba10bb61f9c28a44078306056c033810700460094064800f001a00848998a130146029451a84071b5121861f58424880f002c0078021020e44cc5098a411cc2138402a8099080e104c20a83eb07e205c451c860d0bca043c324857b148920363788656880f002c47a82e500aa20340b6427985ca0a420c1c15b00ce009c01180cd039e0284007800d0022101c4748183143e283405181a3034a02945308a9f14ee302c6048da3180e09e4206886084f30b9c13c8a0f084a294c14083c10596080c4944a7792ca002c4704a0f84f2304452948e180aa00220c1c8e902b6003c006818311c236a24a6c8b30865238602a839702d922663068648900b201452e432585da0c920c1c18311d20324007800d0022002c44c82ed14ed226653b832583ce0f1c19248638c16192242fcc171832109231bc6370c72109240ac5e508ce1384245480d801e2032402c0a7014a2ce20c1c00b080e23a40ad8067004603340e7800f001a00440c18815052e0fac0b8816d0b1e)))) (q (q (ReplayFast.packedGroup 6 0x24ac4244779914e102a3a8c6610d051c9e0e6813701b61c2e424892b10591b7e4a7889a8dbb23dc426467780be00220c3c3bd030d190e2eb88ec8beb212449588f08bb3203c41745d7929e2192241c1370906061a2e6c937123115be03d80088ad7194438e45398c5e1d8438688f08a2b204c41944f58fe21fbc33382290d05120e42e8943108d10e640789108843006414a441583b20c72203c0630011100e17184dd0dcd0f864a18940877719dc32b43b79026213a1aac1e70d050cae36f864b0db90c9637f83a3060d0c2e37a90de84f7016c0ba41bd801a069627d81918002236448387fe831f19a436b4183874605b20b1c66b11c505860d5816e82b7220446b41459266205a09fc875221a10ca067c55111c5033602d8008812b166c27c407f8fd61864324407d85da079c120406789c223a2012c0270046009406680cf039e028400780110042002c0ad818300ce0d4c210813f00fa284c51e81a3034a02945208a0f09c20254521830b0ace18ec2bd8587148a292c08783bb1472291c1b38a370e1605142eb807f147d0256270895d0842074c2f785810c920c3430c8613148e293c522810f14720db41b38a4b146e1c9c2fa818f147501f609f8353039e02841b7836906ee02540c881a3034a029403e8965150229d455487e7125205840de8aa10ade1c2c19583b7155617cc0b141bd8bde058e20b835a80fb0ddc1b4836f06a6041c0b181bd00fa09ec1f08a8914f62b042b7870b06560ecc52c83250756093c54b432586ee2b041b48a89083a103c16582d1044a1b543a68ac30e523e9213dc57b0ad501f61bb836906de107420b840f06a625a453c8a85156e2ac43f3856f0e16100c1958a95076601f452b41bd8a4a043c1f08a8514e62a342b7870b028a13843f385cd0bae13d403f8a8282c70ddc1b4836f082e041c2c081bd04f615ac4b68a8914f62b043f3840302c62a5a13dc37706d20dbc20b896914f22a1455b87e70806058c54a41bd8b0217bc1bb836906de108420b81d3021e2a144b18a73151a138418686491516186454887270bea058c53f419181420ddc1b4836f083a105c2078353039e256c50c8a1b145a1f9c2018c9f032228942b7870b06560ecc50a807d849e0b2c112828b00fa00220c8c95b031f105c0b1c5ef03a6063c0b0c161001102561b4813f080e120c52e80950146043c5308a690af6145204ac13f080e29741b4848306ee0dbc210841706a6073c50f8a19145a1f9c2018c9f02c628942b7870b06560ecc50a81910af6289c1dd81451452175c0b280948323138428a830d144e0eec5144163880e29742f78581141104fe0e9810706ea0dac0b1813f1732043c5cf857f0281058e1ba81d3020e32c209fc1d312f1019e0c1815b004e008c01280cd019e073c06480a1001e0044010800b00ce04fc5098a3d0146068c0528a35148209ec63083c912ba074c507832514860c2c319863b0af6291408783bb1472291c1f8842505ca058c0e981bd032211b4233809a864b0f2427081d30bde16043248613148a043c51c83f1084a0b940f88e6884f7041c51b827b0fc21fb43f78ba31b6a292a13dca37147a13844ae81d3020e283c13d8a430616159c319857b0b0e2914525810f07760d7c3858a39148e05141f885d90bae293451f83d108ce109426584cf08721b3415986570df60d42185ca4309c20c3428a8a470776291213dca3d0b0228f427081d30bde19243098a45021e28e41f89151084a0b948a140678306074c0ad8067020e009c01180cd019e073c064800f001a0044010800b027e09ec4b28a1f0146068c0d280a514c22a7c173830b07920c94212835507f20fac1f88567155a2a4c540810f154615e42be8aa115521ca444c8aa5082a058e0b18008882b18ec1e4835b83a6063a192c7f1154e1fb45558415064a294c3508c6c86ab0f2417381d3084a0fe41f583f1155a2a4c540810f1546184c1aa8aa90e5214e4550856f11322a941ad830c8a730f240e985ef0c92063c0c984df00aa14e404d43559526074c1aa8aa11cc21d44324835b89c6137c5538a9d06b6294c29cc1e71cd10d6e1d6888e86ab1c643b683278df60c1a185c2e703a629d44a2830b084a1f843f687ef155636d4554430b87860f4455587e5064e24a213dc00b00420044006800f019e0334011802702b6060c09f81d300ce041c0e780c901420c2c1e4827b0346069405283550ace18cc31d86430af6161c2c0835b05ce1ff421283f907d60fc43a683e10ef22a245618a9718a2226455f88150a711de61fc83f10e9a20ec08784f515222a3440a87270a733d8c0b1914a86b7028c08381cf100a257c5348a6d14ce1f9c1dd853914d50d5605281a50346073c050835518c20d6a1f0ca87021e2af21adc2e70792074c083842507f20fac1f8867f10760f842b58abb152a2a1455b872906b62184558856f11322ad42f4860b0c92139c55785d70e5718bc42888f087c30f240e982e7084a0fe41f583f10cfe20ec3fe84e1061a0f8427a8a8915822b0c54b8abd157e15bc628889889eb043c54383bb15150f861e481d30bde063c0c9805502e90d560d280a3020e073c402895f0a2a29a427a8a670ad20d543f087ed0fde29bc53687070bb218bc8a9851686ab13841868a6b07761f9c33f8a6c84f70f240e981cf0142256c13d82e70ef2) (q (ReplayFast.packedGroup 6 0x2b0608a91270ffd2af600788069573016c55bc1ab017d0e761c7830487270e4c1ce47af8de21a2c3cc87970fa21ebc21245f3863208940f9439d873a10921e8c5f307a2064a55ac37b0495249e49383e10f512ac633682b3155f088c1064aad87e60712555c00f10052aa60658076954f125c39a8aa58f761b82551c31f04212a862328a9f8a4a125c4714a9d8b3a110422184970a4a2a6e232888911f123262ce88c911f12a5e163820c952b032c00687fb103e01da549c3430421295e37f8343060d283e1a1832493e71a2c213866b1019256e1e08290929b20444aa4945863e1cca4a1ca1315060a5c49bc37b049924ce18b891c9257109c483491d8dfe0e8c1824913929a1fda486c48108c1241e00e88e091fb1b8447dc58f141d23e62ce84fa91ef128421a48f38e6a13ec3dd858f0f310a2e1e3828a8beb1ac44f941cd839a17d20c2c42b030923ae0318a56915f15c44ad48a58fca2292450c36f1cfd1d863f387608ebf1f9c3af475b8fce1d6a3e2c7e30f891f1e3f187c68f871f8c3e140d3839e034a06ac1cf01a91d763f3875c81b7073c06d40d7839e035a373c7e90dcd04de0e68136826707340994135839a04d23d4c7e50f511eb63f287ac8f571f943d54895915e2252433c8f710cd201e450880690b3228442c48439142210a41cc8a11071208e450882290af23ac42b484191d62102410c8eb1041206e475881a91a7244c46948cd92262332478c92b11e1239649588e490ab241c42a4837920e20da40fc91d103d206649b88188cbf23f432f48f191f6197a317c8f90c5d23be479862e91db23c431748ab91de18ba454c8ed0c5d102e455840a8fe722a420540018fe60002403c80700011fde3fb8000834f07240d340d9839e03620d4c1c903511fb604789448fd71fac49947b58fda1ed246cc1d71285232e0eb890c915b10ac465487583aa21d243dc42910f521a61e088d890b7006c43447f1839e216a201c7e9080501f61b7807c8fdf007489f40f183ae03c2075c1d701d503b60eb80ec88eb10a423a41c583a207120e0c1d103811bb63f886ec8a0710ac28145018856140227fc42b09fd110e2138442887f109c21f4441884e1102282c42b0a09141e215850688e310a42384479885211e20a3c1d5028d05060ea8140828707540a14473885211ca23bc42908ed1ee63f687b88fbf1fac3ef476d8fde1db20dfc1d1037d070e0e881c28fbb1fac3ee47db8fd61f6a3ecc7eb0fb11f5e3f587d68f6f1fb43db47b38fda1eca077c1d701dd046e0ea811a8547019415148a7843e102c4538879925621e23fcc40b0c5e1fe44564a918cb64202547c5f10915228e451840a951b102c45788ac951706ac0604a878cd613144714a8580a6037404d4a83835609ea540c0dd017d284e02d8a1294ff11944a7c88909f5134e299859b21f9133615282a11fa10b56269863509990b3e167841105a922464a7889094fb080c3414a7b80ba0ae4063486380ba218a53cc693118b1bf432b47c98efe1f2446247ff8ffe000253bc2b9042129d602e8a7380160022537c05d018d29b6047819294d7032c0574a6980322382533c59f09f1298e18f8525141929863128200905323ac4144a5f8a7610d252ec59f09f527de5ac80a513ed296e021811e8ff71fec0004a598e3e148a52bc5bb08f1247e483891e9277241c49d4a53853a4332528c435149f42f443f4a4d810a0a52525c58f09f5292621a86b7120622d251dca3b0869291e51b88b4920724744814a458b36290e87184649483167487f4a3f8f7a1dfa51ec5a108c928ee45a8a398f7a28de48e89030d7128d61008a33900621ca518c343024d28be000824d11021fea516c535143528ae45c843492731dfc49c84fa944b06ac0934a238a76286a443c8870efe228449f4a218402287e18f8306943710d4459c001116624dc3fb494d926e253246dc8eb11b613ea50cc7730ee2444a50ac7bd0d71284e0d580c6920324dc4804a0f892e1192506d10f04012826292843493e71ab44f980a5169d27fe240827513d521b649b830710da0c7c10049fb844e07c24f8cbab0ee62eb24f5d09b049525e64f589ff015227624b2c96313ba02a44f84963814a029c5a6496182ce27ea4aec197104f02c400090e1104d256e0e580f706c204da388c7110cad25161e6819292870bbc07649418d6e118486b89089267183c3ef49298c2a156a48cc33f060e0fb408f40ef89e20bdc077491189ce179432446e58fd21b92486c4ef01d91ed638d85ed0f6923a63f683730e2e1db20c9c1d3032523661278278919f0bbc148428b884a0c3c14548cb8df6141a452c3bd0f55046e08d836b10e922762bd861309c2192244dc6730cd60b4a44cc6790cf60132321c62f0c8606a2447c0012236054a2fac3650aee18bc2fa813290f7016423948758afe050a434c0e3046a0132432c29504b104fe09f81fe90c70ae4130486186c6088242ec23d009920c647b883090b70b8c26e80d690a31bbc427c6630cad21362a8812090931bbc32b4445884e1994222483b90762cac58b815115cd20ee41d8b6f029a2f72423c6f3107b109c33286569027204c434483b829e052c5c84833870a092a417c66b0dad205e1d085c4902b0194004480f80ba00220c3c1cd0bc203d40c348058436212c3fec91310f5120e0e684828fc3) (ReplayFast.packedGroup 6 0x1a746508ca31f46125c75f4c0b977219cc045865b0ae60a8432c8ca1194638547d18c0b1d7f32a42204c0b898612cc6054e7f8a4a2b12605cca3194239fc75f857918152ee6045865b0ae63df414f86650d3a125c067844111c63b6422a8525065a2ee46a3469d8d3a1a6c35286b70492445c4854fab8cca11027d4c49f215a2f742324ec18aa2033c22184e11d7f110c55184530b61027e6a3800f1cd1027604f8003013939fe6508ca31cf71bf428285030a8216c272fc7970f220fd43f54e5b8f321e3c1e287b88d13080c3444e1d87961ee26f8c36d0ed936d62588ba1889e11022b9c65b01163e841b1c6611b490a6e10081ff05361cd439985730f8e0d8c5d04da58d161bf486d408b8cb6022a6d1c29704012a9e8578201052e2a9a654c6fd089e114c2d88aa30a0a152c605c51b0c91022e0458f9c97bb163c2928aa28b6316a42d8864895d7005c73e4aa38dfa141a4c4c2310419234e1c78424835f199c654408b91a606bc32d808b13122a8c5758da31f312bae4648f3d1b4a385402d86671db213cc3928aeb092e238c22084470af611542af8d470c2e03040648e69001e04ac3fb8819006d2bae3338bdd0d392a8e4648a0f1e7926260d788d31192196c79e8ca31942022c7d086670d1631846058f9915d6385455182c70b1e08341088369165623ee32c8fa291a7196c0d788d31f32262424f808b11f63b6452f88b511021a94124866717bb0a5c6f88e6891f7196c4698f99131206bc352869b093e42b452490bd052e0a8447d8e149313196c4698f99035e022c7d086670d16262479e859d1545262632d8fa10d16022c33388d31f32328c65081af0486318432c86a517ba3e8c551858f08be2cac20b82310ed60a3410686830d8e2622551c4fb21fa23542508e15058e2a8c5534ca984620ce410748d3835e022c3398c0b11a6167447c88d511ae173444088c108ca1a94654824891a7196c04581af181619cc7348db51db21a9434d8df1052e234a6f8c20d042208cc18f8ac51a8d36d632d84811b86109c0458f3d00aa302c3398ca3194223843528db51102092c124837b052e0a8410682111c2a0da41168349035610946e8c18902d936d600587fa9b4f1a2c87a4a93801e1ffa0d7c65b011614942998537035e36d47cc867311c6125c76c869d052e2a4a605c08b0cce196c6d341af8a6e14cc292865b011611747cc8ed90ce6238c221849709c236d4355845508a606bc79e859d08ca231c88b86a504960dec52b41af98160ce40a38121035606bc2674db58116196c2998f990ce6369e2138fa10d162f726d2c4a305421a726d1c49f08c222fc85e90ac999713a43764cb189c61bb2654c6b1052e2a8c39a4c9f88ca222427c4c738cb23872636c7bb0e69318633382b318a708b41064c5182de074c0c586489833143c27b4c0b8cce083c0918231028d2a6e2ce8a9a972f20a444249a38eda1a0a4a0c19109ed022e0458b6f0cb63e8414f8941172e232479e869d092e128c70a8c09093e3e64332844108aa351c85989a298130c7c19249a3849a0dec4d18ed9065a2ee65628e68972f0a7c29285331f32199447184970d3925065b7808b0cb63e8414f89410d4a1a6c469c24910fe221448090f111a61ada4a0c29f0d4a1a6c1248b9710fd1a762308941118e1a743cad11704911e4e3ca86510f252e5e857890104021cb435a47cf85420922122c011100503e6196820081172dbc32d808b048a14dc196820110e621048788803022a13dc07c8e68848b302432d86610d16091432c86a51db23e8c46486f11e7a1f3c70a83a31347232479e8a830b1e253e4a784628f9f2bac7cc84270cad091632d86610d1614cc605408b981209d432d86610d1613cc3928297053a09145dc808b020e0cb432c86a50d3a32846518e151b863e8c46487cf00a63cf47cc8aa7117e1fdc1d1891d08c6002c00489a306222e5a4cfc8670815022e34586610cb6302413a8bb9048a0a7414b86a51db238546e188c900a61bfc79e865703560e8c05f816d0116267a5dcc29d0a4a14cc5dc8f989813196c3308c09065a2e641968537020e1a2c2798725052e0a7432c8e151f461bc43e78f99154e21fc46a824b11f20dec79e88f300b6248445c884114be045c608c497032a031a3e7c68b1772131422086e10af61f3c2af4c098cb630242998c11049221fc44290af21e2080447c831f064a3cf2608c5330cc21a2c14b829d0cb23b646508ca31c2a3e8c37888fb217a2a9c21a831f092e0c1c18186db071e0e6418886eb084923ee43f88bf11aa092c47c837b11f63cf2604c65b0cc23022605c6591f323e8c213880c98133e64345842717bb19644068fa29773058c2628e14975b247c4794ba3892e434a553d0bd0b9a2a9c21a4ba18ec21c344a84b9f8016201a5cec29d04012e668598248865308643fc432386520c8c3fc48fb950623ec50948d388be13ea255c4ab11a623ba5cbc6eb0b1e2caa1bbc6850d020ddc5c8c57d0ed92dce32d8f7e96df196c7be4b598022354a5a7c37b2241287e1bd8a1e9693004c4014b398dfe1a2c2138dd0966f0a741244b3181ba0132495c52511c6125c23284610b3a12047af892b1bb92cbe10981f0965b40dc47b8e3496570e4c3d74b1790060a5c442824895d71284868846095cf0fc42124ac7a1f213da562c12b001e))) (q (ReplayFast.packedGroup 6 0x1a7424b86590116199447184410a4a115435288c908fe35047b086f110b623744a18dbf04ea003489e4943803a13dc2848317165d216e55e8e6088ff022c13484ab0d3a199424b88e30a4a110422a847f0d4a114c66e86590e4a216c231858f181630244378881049a250c1bd855f0c2e09ea8a0c0c7018244fe17480f0981330241004c0b926638d242dc6590116231c42d8abd12663a8a42dc9331ae111fe134869d0cb2022c7f086a5119211fa352c6a508be092446d8884895709a414f885b011619647f08fd7093e14cc255485b84d2337414f8e23052e022c39284270cca216c89f849711c611042928453181623247a4805b1426031c0d9855e90b709a414f808b19ba388c355885b1aa6231c55e8e7ca27f109c60584608c530a7c314511b853e127c34e44f58d56090c333822909ea14a410781f103e60a5c172836707e20f1c34e82d1084a0a4424b81d103ae014c06050e1893e286a86cc619099133be29b8ac49047208c4634ced8de23f4a66ec4a305421a72595c11f0afe051a4a2c7a907c22232134c08b04d21bf459589450016007432c8ddd04ea14bc55ac37b19ad25160458b2b04d21bf432c894520b62ad418b887f03e60c0c857911a928b25143338b2b1fbd25160458b2b04d21bf421586570cb214bc82d878d0f062ad418b871f154621fc18187550a4a17344a24cd7a22a092a65ac81f0ff514be297905a984309d4009913c965f07cc33f8720965b397c1fa87b90c621f7a595c36304d12b9e2de8aa2954f098c59748e1892e1b823d7c42b11c117ce21580cc8b231ffc42a815488fb0704063426984d211f226bc3c705ca1092191c66b08810a6e3cc87910bce3872139cc21183e1092134c29b011609a413983230116196482d8cdb042608f46b781fd215e2cac7504273811609cc191c00b003a44fc6ee42739fbe08a43338cef03e607c41e38ced1fbe14a410782e506ce2b9a134c29b01161a2c2f987af0cc219641348005101a4362134c08b0cb214cc2168aa7042608f40fe887310de22e486b90f1110227cc21a88f90492093426b849d04c609a413986a506f607d4231858f0b220c5c5968f6119ea33c46b88a8308963c441918ac51d452a9e33085330d1607c40f98263049221fc4428aa721e20c7c47c8317064a3d82595c00f0fed292e378871b0f2d1ebe2f985330536022c32c8cd70f5e08a411b8cb3196a3f8466e82630492221487888f91e92292c5954cdd862e07d266bc6610d16002c002801d101a45023d7c659011614cc0f88263049221fc85e88f719ae336c7f082c71c6917ce345829b011617cc3308b390cb2337466c9037101a001466d8213047608dc0fe887310de435c4408249049a1a941bd84630b1e1eba86cc00b003a44fc6ef45f38d160a6c045845d0486198487090d918c208a427a82c50be6450c005801d2281450e0f981f1061e0f1c37f8279084a195c31f864703a6075c00391428be713d4114880d000e00140f981f10be60f1c13c84250c7e191c0e981d72287122c04c5141a26a44fe13a913da22a092289ac6591bbd44ce2ad8120a1c3022c29490d9a1b23f5a866c4811b950e7637f831307390a6e14d847d88fa412a671c53b213524ae1b885850285234e17886ec88fb022c34586610cb2338c670904d0de22034002831703e60c1411d82370732234a14dc08b052e24ac3b7847d206a14cc86691330cb2416c7af86ff062e23e446488d511ae1a9485e8881049610cc1bd90e1053544ce04586591266416a14dd0bd215e173421a849d053544c648f8870a19b14a47ef4cdb862e07ca294c667219911f604582970d161984866865908fa14cc2948cd719b61bfc8989133062e3a8c7b088f91536232446e849709022af46ef90cf1ae144ce32b8005060a0c0c0fa837b063e098c553887f049544c62998e351c160c5c47c830311aa0c7c5534cdb852e11f4299808b0cb21984866852919ae1a2c392891d07460c94499830f063e38d455388d509f6163c541912b04f5335e32c808b0cc243347f086f112663d2447c88c911ae1a94440824b06f614be18b83048a5314cc045829d09423f84255ca9b08ff24cc7a4447d8cb2022c14b8661219a1a2c495903719ae336c7eb86f1101a0a740028e2b12663d5c2ce91332262118c24b848108fe11f46ea90cf0956359c47c88dd157a3a62255c5290a5e12aa899c8c7222e2ad618b8ab4a26311942ce8f56a25706c41a8511b8426443618f81fea1f31e9c2e987f8a1c30c7c18050db8a6e0cb408b49f38a6610ca495c92b209627cc7e8c659209924ae04582970cca43343928b391fbe0a7471990db10b635bc870892b08c2232424b8f5f0882238c509805b08a63f42870c8c7157a3a8242dc66508aa15cc42d86ed21bf138c22050db884e12045dc8ddca1b327cc868c6591fc14336114820c8b4b16943e34ab583ea0c141318ab4a19714dc84dc32d15893f4e18b83029fa3031c30b855e96572cac75fc23b06330c640f94ca389d62362605c4811b96388c5dcc01d218901de13a80768ae708f422a86848117196c5dc8f990ae6127c34e829f1efa0a5c333820d0466022c6058461118e027c4034c0b893e1a741508e15085612046e180530012002c459d0e311663ea23cac795118d1a8e23086a30d6d2ee6045865b0ae62ee43398c0b0cb2) (q (ReplayFast.packedGroup 6 0x10a427084ca8ebb0d943ae52518c3a0712927c70124a20c1c7d6cfad07da070c2a6924ea4a31c041f991d50386493e3088506a49b1944325924b8422083c181830707d60b9c1b78315084949262c0857908850a1e14382890849491e1fa86150e8e1f7a922d19f11c51ed61e587b4a487017c25d8474a483238c36d832b0d16467254bc66d152d48fe3338684a47b19c47de523b8902118a91cc68d097e11d291bc349042148d629a84f6a46711dc272860d09a148c6113801b0cce14a40f989fb245f083c1f88367061548b63d987b90c62179c3ef8798a4570fec30e81c2a453179c3db522783d60832912c25d000607c2911c25f04c20a0413e82b708494886333822906da083a90fc24f0a51481e141920696f7198c5bd520784ba097c8c79206a43b183c3c487daa4371a541f883e922d548661fc8408a42f1e4c3cc86f10f71485630c83f50fb5484e1f787daa4231a548f782a3241f110447189118c162442903c01d050645948fe920703e9327e2cd8c9ea41b018412f5157a2ae1ea2903c3bf240d482e347825ca4131a548b7825d07d6481e1738424a40b17c40c952038bde064a900c01b047207c28ffc01b047207ca8fec283003a45941b781f4a3f715e42b151f98c2e070a8fbc01b044e47ca8fac66d058e08428f9c1f1078e07ca8f8c2290cce083a8f7c06508e9124e2cd84fa891f124c31e848ea3db18643ee44098c3210228f5c375023d47a63398210a3cf04ac01d4a7f8b3629fa8f2c5b91545478e13083c104b94786119820ca3bf1a3c33686e0922315ec48851dd89461192482c91f120905961e1816506b5476e03286950ce645ac106825d07d247661b491cea3af09848e7825ca3ab0fcc08e86170389474e2518df388ca37cc058516f8d2a45ba8e8c4970192030a8e7c2ed078210928e6c5a10efd472e11486670d0d20e627c883911b9472610682090c960fa413051c7886e132a63bcc7717d62ace0eb81d500362aca8bdc1d103aa45ea8e2c1d103a60e7c0b64ab3844e0122513c1d703a2280615c80be93ef084c223805093df14d487e49df8836108c146402983ae28040e889db015227bc4de810913ee04ac083841f08260d44101820713be238c0148033100e22ec2198c62937b075c0e881d5156626f40528a26a3871c0428151c18ce611027dbc2bb1f6d46fe30b81bea37b045c21a91bb908622ea8dcc579236f184c32451b58cd21f2c3a451b38f120c1a8d8c5b908ed46be37f8304a35b0fb43088169038129361778a4ca3570c5c18051a98dfe0c0a8d3c05301ba0064542809922f30f341ad40eb81e203ac1749178a34b017c3488476a3471cfc6f849458d161984406462d8c4e18ac316877307b625128d0c5530df2140a1afc35f0e121d728cec6152339467e06280c30c2e04741f9805b038146761fa87470fb5466e2c58379028d466617b80f0a32f15ec2c48122a32b1afc37646758dda1edc33a868b232720343dc47138e260f2c32b868b0f6d464637b8fc2a31f015c12e83eb04bd46362f285eb0a09135e118833b041d0c2e18584d699530c2c6544ec186163b02628c30b18a139ee1858e7a8b630c2c2d8439386160e4a488c30b12212276185889c85170c2c145430d86160c32450c30b1141281e1858a068c930c2c3244425861610928c5c58f092e11e28c4d183171d2ede0a68b14976b2ed45db877117650d561aa828ca30f254c37250c3897611e27d7c2750491202e30483e710150446549912702212f3e30483e70ff12dee37b8e6496372c6c5bd814b179d2d1613a8fae96832b2c5a2814f168133de27e85c299d71a4c1d2825e86170c2c8618cea861733ac185865919ed1a9e2d1888104961a9c3be510580321eba5d2c38504992cee2d0910493bf2cec5d280a513bd461602d8a8aa29f1a4c8a7518397b6052c594518180c205d28bfc5510a0d45f62d08385222545ee1a1811e950b0064542517980ba09728bbc195052e031a7e2c19702b23f1408b51758f7a24e28b9c0630b7611da8b8cb9701612d5e5b28b57021a28728b7c06504bd45b604380f0a2d701941305169851a025a8b3c7a70ff14596141801d03e1458e029829093f7006c4fd472f8f7a1cba8b0c00d2229457e24b8a0c8f2b1e54230515d832e02c2443c8870499456e15281fca2b307b4182515787c222aa8a9c05b02da020c05f5151a1ba22128a7c061074a09828a5c39f04c1253e2cd894ea28728cc0ff50b5949e09226dfc00d1005337617c81f492a710e44a94c0b844e0832204c6d50fbd073e0e788ef11da17643f080d9081204da604c00301da03ac179804e9727178c2e34b2f85d61bb252ac2cf05a20b9c10749e387ee070a023c04706ea051a4a1c5810af210f2255c6fd0b7a141223fc269011612ac23f44f5888e1a12255c529052e1a7424f84f5095640c227ac6670452083c18f8529052e12ac27a869d0036127c74c8d6719de0d0c78344ab8a52199c114820f07e20a5c355872519ba13d434e8003003a006c24b844111c6113c229811b09560ac407880c10c2e04742af44ab88ba123c1218d2705a2367407582e504ea12044f18a55005a2e4a23fc269011611fc7e88fdb0de20a7c4a1447f84d2196404584ab0d3a127c23f8fd7206e1bc44a1c31710b70c14181837b063e42d2352c01b047a336a23fc2690956) (ReplayFast.packedGroup 6 0x106c3db81d1038e07542c9859f0b321cac3b887a10fca03440a6879f16ae2d942b688ed11ca14fa068c7e503a2075409281d7038e074c56989c916022c34084835907be15b429f8c8311ce44dc3d183b7114622a406881348e5707440e9877481b3035431f841b0ede1edc0e881d301b21cac3bac151029e1dd4572472b8ede18e420987db0e4a1f740eb81d3114e1cac3cf814d1392137426c8b110d862c22395c72b0ee1245e0eb81d113aa0b8c5b448a783a2074c5b5814d16251e860e881d3176d1e7e0eb81d113aa137426c8b690d862d823b8c1d103a60754505814d14391cae2cc85930c07071c096437f8fe205e409940d98ede18e420980d50fb61c943ee863f08361edc0e881d301b20dfc1c1872b0c062c9c0a58b8c8c07073c39281d7038e074c3f383650aee1d7c492892d12621b7c21c8a8d0ee204b43cf814b0c0e180c0cd89cf163e2c8c19782db0daa1d1c579479f8d56075c0e889dd0e160b6c5c586c516991dc635581d703a21dc40a589dd0e1613645c586c316fd1dc635581d703a6273c38584d9164a1b0c58f472b870a18fc20d876f0f6e07440e9870512ee2ca43cf87a11a1e333c34788508e0b052c2f08b8e839f07440e981d51452052c508412d8fce0d942bb872a81b31aac0eb81d1038e074c0ea8b6713f22f6c5878a9917b21f942f083650aee1d7c496892f08721c2c5eb86c317a2181c26c881081ab18fc20d876f0f6e075c0e881c703a6191c0ea883b0fc638743b88b6713f22f6c5878a990c12178406c812d05be0b8c17082db13e22f5c5cd8bb511a619ec33e86c717b22f345e88577005e136c05288ef039e17640bc80d4825b074c587863f08361dbc3db8bdb0bc20ef40e88b670c120f9c0ea8a9903ae27e43f181c7025a2a3449888a717ae1c145ec8679179a136c2ba87f88e0b18fc20d876f0f6e2f6c0ea8a990aee1c143b048a7838e2a3448b81d70e1627e2096c1d116ce18240ea8a9903ae27e43f181c706c20d945cd8bd90cf62f5c26e867f0dca2f3448a85751021036631f841b0ede1edc0e881d3107638743b88b0f17b617841de8b670c120f9c0ea8a9903ae27e43f18639038e191c21186ab0dda2f5c35782e309ba1ab45da8bd1133e229c26484cf0142344447788a90ff217642eb80d9025a06a2688c56d0aea2f5421b8bcc933f075454c81d713f207445b381c70846104c16682d10142267c5e58203173600b41b08cff81b217643f948a78c7e106c3b787b71c3a1dc432384230d561bb45eb86ad03ae27e417186af0f7a07445b381d3161e2f6c1de860907ce075454c87e3038e104c67f82d303ee229c5cd8203179604241ac88a30dbe0cc2453c2e3005a0d844534cff97a21aac31b81d713f2191c21186ed17ae0b8c0e98b0f077a075454c81d116ce071c050928b0572267c5e5869919fe344465e8a0d02160d1c641499f82120d644cf81a89c3b07440e987770ee646223b8c1d103a61dc45dbcbb716d918de31c864700ba0194267418f868a1bec18186fb068a1a2c3e5926f0cda1d2c192893506e6063c977878f0732182c32b84290856170c108863f056610920c7c66d0d161f2c1a286fb25de0e64937874b0e2e063c10582b3084a18fc70e418f8cda0d1437d87cb0e961a2c977839924de47d433d822d0cae063c21286370852109c32384caa5df0d14193526f871e49bc1e58300a5db0d9c1a852eb8a663062974d2490c914b9e1fc86d105a619c43ef52e585ca0a52971c5e906b54b7e96f8fa2a5c317a48bc52df8a1e39a296ec38d06094b6e1c58304a5b3193c06652d78c16157296ac53102a94b4e1b88585028d4b4615c820ca59f1a3c36d52cd85421ada965c7db128a1f7a964c11d0c2e07028f7c69523dd4b1e17780f0a58b1a3c1608260a587058c4888322a5830d3c8fa4df389460a946f952bf888613844715171a2e20932429ca5d0b3e214a95ec47709be11e295dc09d0bca122a95cc4a3148505860018160a56f0e7c8b752b58c3a1f6a959c3170dea1c8a958c01b101d4abe21488eb0b764ab63288506a5570af41568424a5531c741b98722a54f0c141b383069cb71a4472d51d987d207d48ec81f29677127c59d90aca373137c37e918d0dfa2a8c8dc8504a54b1a3423c52a380324312950c1d703a6106c323863f0846122c04e929d05194a7e16680bea53b075c0e9801d01314a6e114820ea53314dc8ba52978f96063a8b4c1d703a6106c2119168a52b149409052938a6614d46435291888e084c343528f990a1964641528d83ae07440604c93992633f2945c1d703a24a2625d80c0992716ec64952879942196c6734bfd97fa196c5f75285883e106c211841304e616ec606484d83a2075442652838ec61c7a940c6f90cad49fe0eb81d1017d49f63f08778a4f70ef43d452798ec61a1a93bc6f5060549d624b80c08f0f1e1c3ee527381ee13da938c8190fed49be37f838f0f2149b61b5820ea4d70dbc1b3820e99ef178c3058cf6a4d30e34212526780b606ac541926582da498e2f48192a4c31154220525f8092013c27788d8a4bb32e41968c7e85270c0c1df8306851f0a3c20c8292a4b7128450d5259809e01242bd84ef0c911c2e17184dd0dc915961b28577026a1c2c06c45618aca18cc2b052578856109c2148613099619042ad525581460f8c0d45253884e))))) (q (q (q (ReplayFast.packedGroup 6 0xef40e6819b8342067c0cd840b10621b741bf41cd877a178426e82e30aee0d943fc862f033a066428a87f102f2073207ac1cf01aa26840ea8a9903a62c3c0eb89f903a22d9c0688645083e071c20d863f0a7e03d41b0835906ba2e6c5e58bc70cf61e745eb883b09ba18241ff87b90eda19fc8c18725179a17842ba880a87ff075454c81d3161e07445b381c70e061c6438b8bd32306176c2b89156839f03544d081d116ce03440e9841b0c8e18fc21187e90fc61f945f18bd71076460c3c086ed0d82464a07ac0d50c0214fc07a81d51532074c58781d713f207445b380d1038e106c31f8423081622343bc88310dba0d541f08879179a0ffc5cd802d115e2f4c0e787b9230619e42f088a504422f5c0ec84dd0d42036c5d5806905290ffe06a86010a7e03d41ff4601934207445b381d307ce0f7c41d879d179514fe0e980d5161e07445b3841b0c7e0ed41de8bc70f46460a1ffc1d51532074c58781d713f2071c20583550cfe2f321aac6dd106215d439541cf8e061c548c185e10f5103d60eb89f905c20b8c5cd867b17ad035606881d703a2071c0e981cf01aa052c1d7898113ba03d4310862b0c4e15c42b685750aee2e1c5c48b77171a0d541ec883b07fe14fc54682e105c62cf433e8b8a8a7f07441b0867f16790ffe322841f03a2255c4a587c50e4a1db438187150e6d0f663228639083e104c39d8387a5961db21aac1d11302074c1ea83db16b61e7441d40f583a203540a581d713ba26041d781cf01a2107c0e381d308360d5459e802d05c20d841c3883b07fe2e2c3f484dd07b20f545ad879d171a14fc39380db01ea20b45aa870d10f21d844308703082914fe1b082e1005a07440e9841b084601a40358179168204dc14a884b03b21ff443043d986c20b84016840b0a7e20c41ec43ff83ae07444ee81c70c8e108c37686c30c0a2dfc0628b4d09b2258c1eb8bdf19fd0e1e0e7836103ae07440a589dd05c200b41d781c70c8e108c3f183db0a7e2a34205817912ae20c406d862309ba1f1c5c586ab0dd90d560e880d50296075c4ee8981039e03440e381d3083618fc1aa838707fe0d641b2835d16b62e345aa867b171613743ce883b0f3e1c9439f8b890c021f144aa88110e0a1e8e38b87b88f3f07440e9814b13021e7441d81d713ba13741d78645038e23a46f88705171e1e4c3818d190f52251c4a4843910221f04385479d8c8a18e4209873d259637c21c3c0d5029607444c080d103a60e1c1eb83d507b62d345ad883b040618145c58775171e1b14365879d0b2718e420985930fb51e763e586998d32344a362c6390846104c3624775883618fc3db874785be1ee2362c7df0fba0b3437b86930f2d181632384230d8a1bb21c3c0d502960d540eb81d113ba03440e381d30836191c31f8423070e0b6c1718b4d17164654376867d0d561b1c3628b7716fe20ec90b84db0c0a1edc3e3870512990e1e06a814b06aa075c0e889dd075e073c0e3877908161f84418872b16ee0e1c33f8b8c8e6f1ea45c7438781aa052c0e881cf03ae27740e38355075e1de43f0840b10621cac5bb867d1716228c4358a8d129624c420d863f070e1ee43818760870f03541d7814b01a207440e9841b08461c145c788a50f521c243508b551682079c1468243070d1cae01784db0b3304dc1ecc17901b50d560e887e90fce2e2c33d8b8c81ab073c0eb81d1038e074c20d863f15be273c1ec80d516521ee41aa87170e2a2bfc59083ab06ba03ec2b88be10a7e2bb433d8b2505c61de43f08137005e19fc58c453f805a0b8493e813686ab074c06a8b29039e2c9c1b2857703a62c9c3f3863f08361edc3dc86f10e06074456f83d903ae273c4bb81c70c8e108c4a287610dda24c459282e3151a0eb41d58af115fe0b7c3cc864b0d260d5216fc63908261e0442892ca81ab07440e98adf07b2075c4e781cf0c8e1e6c1d880d5164e0d942bb853f0f26166416f82db05c62bc457d8b250d8a234a2ccc79b0f2615dc1b287e50c72071c2098a8d12621d7c39287df0d16164e37f87968a7f074c0e880d10c72104c689853f0fb620ec0e881d315be18243f281d7139e071c2c98b2505c6137454687f912621e943b0459383a2074c56f86090fca075c4e781c70c8e108c37686ab0f8e25444aa89570e1a2a343b082db0f4a2bec40886c709b22c7a29fc7e503a6075c4e780d103a2071c32387250ebe2494498912f151a0b7c16d82e315e22bec59288d30d8a1aac3e1883a821b1bec1838747115903563cd81cf01aa1e4c0688d1303a6075c4e781d1021a2c9434f86a116362bc42108c03005e00b458c867f15d910860eb86470c7e0754197867f224a0122197c1d70836108c0ea8051009608f4210410d83a6075c4e781d50cf619e457680d980a200b460140d58f36191431c841f082603543ef87db0eda1a2c378879681ab0ec43f281d103a62b7c1ec81d7139e073c06881c70c8e108c0ea87250e7a1cec581812502120d6464487cb0dda2c9417188a30dbe0cba068c63903a2074c20981d50ede03543ed87dd0cd2036439b873d0e760494068853f070a073c086814b12ee2c8c581810f0b2504360e881d5024a26045ad8b89021a164e41f8c788a7f07440ea81250c7e106c3b787b716ce2f6c5ea8bcb021e320c3ce8763190903463b7863908261f6c39287dd0c7e) (ReplayFast.packedGroup 6 0x8c56985d50336035c41d85fb10222454497836503ae27545b487610cb2100a06bc07d0ee2035445381d103a6008c56985d50c72071c20980fb01ae1f7c392812c81af066c03e877101aa229c2bb81d103a6008c56985d5038e03ec317851503ae27540cf8b61033a18145a382db014e061c06b419d83a2008c355819b00fa1dc406a88a70aee074c56985d5038e03ec40889150339067e355819b00fa1dc406a88a70aee07440e9802315a617540e380fb102224540c0819d96d2245c3724199876e14542cc417f8fbe1f743a1874102fe1a4432b417f8c72191c264854f1a0d03ee01181d100fa17e45b08181122e17dc5b2877101aa229c2bb836503ae27540e98ad312fa18e420d86470c7e104c07d87df0fba1c943a0875f125e0d545ae843721b21a4442887b90f2d03ee011891703a22da403e877101aa229c2bb836503a62b4c2ea81d713aa25f406886ab02661c2c3d08915121e0ef441883e102fe229438187090d3e1a845a98b5f01f62d020c0c64708461b0c37640d583360744011897d00fa074c0c0819901aa17dc2fd8b6507b220ea0cdc1d1004625f406881d3083618fc3f187e517c620ec3a38b6c8333074401181d312fa01f43b880d10ada15d45b28b5d07b220ec0c38679122e07445b4897d07b206040eb89d50c72106c323863f0846104c0ea867f166a00b41b080db105a20c443c8915043e088437281f703b21aac35786ad168e2d8416684370c6e132434a916f242e11dc14a8c03012601220c3c1d103ae27540e98ad30c8e18fc034806d092a2d7a0c0c1d103ae275426e84db16d219e45ae40d580fa07440e9802315a617540eb89d50ee2071c40888ab0c5e25248a488df0a2a0edc06a8b690cf619e459a8b5d05c20d8439540d580fa07440e9802315a617540eb89d50ee2034420d86470c7e0b8c06a87030f721e84452869f0d422d7c5a080fb16a6061c087c069092903ee0e881d713aa107c20d80d900d2036c016831d03ce2cd206cc6470c7e125206ac1d103a62b4c20d863f24f62db43dc871516c603dc28b402380fa1dc40eb81d1038e074c20d863f029a17f44e480d510761f8c06c8b1109ba008c3db87b9242e1c0c348810f114e1c5438b8b0b15fa173c2b880fb1156319446f859d0a25043e0e9807d029a03642fe81d101aa20ec3f1863f0836008c3dc87030f6e485c348877106ca15dc0eb81d313922c4426e81c70c8e18fc3b0892f102217442458b068047075c0e9807d029a272406c8b1109ba0b8c0e880d510761f8c01185fd0ee203440e387a10f26174c68986a10d3e2bbc583810f114e0d942bb87f910221e9c4978760821f075c0e989c90842300c017802d160a19fc57440f5a30e1f1a06cc1d103a6035441d87e30046075c03e814d139225cc2fe877101a2191c21181d50dda1aac09987c70f421e4c4a8895512ae174c689870d01ea229c33d867901b22ba207ac1d703a627240e383650aee1d8440887a709b22a3458482db0d8e2bd206ac02303ae074c03e814d139225cc2fe80d10c8a107c0e881c70c8e108c06a8b110dda181436086c30d7604cc57a8b09018a06043d082db014613646208c490fca1f2c4a28c470eda311445387570eb2459a06ac1d300fa05344b9877101a2191431c841f03a2104c0ea80f501aa229c3ce83d9160204940848c890f960e1a06ac6ab03ae074c0a689c909ba0b8c3f485fd0ee2071c2bb80d503a625cc2e98133162903d603e814d03a603d457a802303ae27242fe87710c72106c31f84130fbe1f740cc8725114e15dc0cd85d3162a1ee43c0870303021d743a18745124a2c3458085d7021e495207ac02300fa17f40a687710c72074c20d863f0846104c07a87df0fba1c940cc88a70aee066c2e98b150f721e0438181810eba1d0c9738745124a2c340508b010bae043c0d4419b80fa1dc40eb81d3029a272426e85fd0c05066631c84130fbe075c0e9814d1392137417187e912e617f43b881d1038e106c31f81d50f3a0f645808125161a04241ac8c830ada1d8c3dc8c8521f21e8207ac1d703a605344e484dd0fd225cc2fe8771038e1aac36586d10daa2c24052818101ea229c3ce83d916022c34084856d0c8503d62bb80f48303074c4b9841b0c7e174c2e78b1516161c443dc40f583ae074c4e484dd05c61fa40e380d590222454372402383ae074c03e814d139225cc3b880d103a210041f3819d03320f8c1ef883b15ea2c04302879d1622229c26e8565005a008c4018ae910e61dd410181fb0d8a330c36587cb0b2501f60e881d301aa2d9c03e8bd701ea0f9c1f1883b0c0a2eca07ac1d301aa2c3c0e88b671342191c211807d17ae1bb40999183077a178435581d5153203d45ec857706ca073c0eb89f901a2071c0c0883b0c121f1c4aa895710222a3426c82db17a21b1c5d941818c8e108c37681d713f207445b381c70c0a1b0c5d98bd105b6181c26c87f882ff249c3b04133883618fc3db89450f7101f60ea80d5153203d45ec857706ca073c4d081d3161e075c4fc81d116ce071c20d863f08460b8c26e819f23061edc3dc86f1030204cc1da83b902f605fc5e38bab0e4e00840168b9b03ce01f414686671cc906064d081d116ce074c1f382df107504ce0cd84dd05c61fe4205817d030220c436e87f1032e04ca0cdc2e30335067e171857706ca)) (q (ReplayFast.packedGroup 6 0x3422fbc7010a0d176e34592968bb3017c94445d785ca465226bc66309ad175634891b08ba7017451345cf80ba28022e5c6f71269172637b91b48b4b1bd48d545998576477a2cbc39f23011656030914a8ae719942b945938cd636d22bac42b11d50ef634a83bc839b0fbc0e6457187e64b222b6c05d2589159602f928a8a7f19cc47145398cca498228bc3fb256914561fd92508a2719cc22144d9956648c2248c061238910e62be91a2884313c48cc441580c233aa204c3ef2439100634a916a808f162402343ff8e020c1a1f0c70106090f7e2f787ec87b710a46e743d98b1e149428343d78dea3f4a1eac37502850ef6032847687730f3c1dbc5ed0f6d0ed62138e8087630c6c0f743ab86860eac935830287570d0c181830706ff0efc18e435f894a0a94506435d87164aaa1aac5cb0c621722170c66d0566084216fc671069e0842110c6fb068e0c0a10fc6f50e41073e17282ca826b04d419886df108907363c481a18c1e1f720cfc533033b16740d2419b83a20754090419980b211da0c3c7970f261bdc204418183ae074c4f3806d15e105fe0eb81d116fe280c0518bba829f19a442441338df2153c283412d897e4a9207dc4390dcd03d63de873481b7191c31f84290915035e11e81f0804707440e981710046324206ac7630d0103463b1868280fb2b1c21a402383ae07440e980d100fa008c0a8814f1386035457082e309ba035c06d86ab01f620ec1ed80f481f7036c35580d703a601f4011815103ae07440a789c301aa2b8426e87e912e2071c20d863f0266198438589151022174c2e78ae515b61edc3dc87810e21036e0e881d300fa008c0a8814f12e218e420980fb0c96036c09688510fbd04b606d870301f6192c06b81d300fa008c0a881d703a2053c4e180d515c2137417187e903aa281406881c7083618fc41d921707b61edc57285d307621ea44a4894b0cce19944088a8d198634142b6857506c20d6409f40db81f6035c0e9807d004605440eb81d1029e270c06a8ae109ba0b8c3f481d5140a0344322841f083618fc3dc80db15ca20ec2e983b107b604b42bb86630eda2b8a07dc0d703a601f4011815103ae07440a789c301aa2b8426e82e30fd225c40ea8a0501a2191420f841b0c8e18fc07d87b915ca174c1d880db10761e4c1ed8d131a2a1a7c3568ad715b204b42b6857715ba2b8c3b68739091611a432b412d83a207540e98a050c8a071c45487f9225e0d641b287c515a22b8c3928df081b7074c03e802302a207440a7812d159e18fc20d87b915ca0ec42e980d703ae270c06a8ae109ba0b8c3f481d5140a034431c81c70c8e108c20987df0fba04cc37b8797115623bc348869307c217643d5869f0d422b5c5a08491051a01a40f380db005a2b22096c02303a201f40a8814f03a618fc20d87b915ca0ec42e980d703ae270c06a8ae109ba0b8c3f4897103aa281431c81c708260d7409687df0e4a04cc47687f90e1a0f541af8ad10f3a2b8a099c1d303a225c40ea8a050ada15dc56e83d915c504b603e802302a207440e9814f0c7e106c3dc8ae501aa2b8406887930d3103ee06b81d300fa008c0a881d703a2053c4e180d515c2137417187e912e2075450280d1038e1c0c07d8ae50ba60ec43d48949102215c42b6857715b62b74571871907b22b3c41d835d0c5903ee38180d703a601f4011815103ae07440a789c301aa2b8426e87e903aa28140e380fb0e2e1c6c5718adb06ca15dc2e7853881f718fc20d87b701ae074c03e802302a2075c0e8814f1386035457082e30fd2075450280d1038e191c2118413159e0eac1ae80fb1076485c1ed86910d26102c546883112ae1f1c3578acd05a202843f8806909220a4456b806f168103ee0e981d10c7e106c3db86f112e21e0432b40d780fa008c0a881d303a2053c4b88639082617dc2fd85970b2a17e456e883b15b205fc0e9807d0046053c0a881d10bf22b642fd883b12e2106c31f86cf01ae0ec41d58ae5159e1c4c3dc40d7804601f40a8814f03a2074c2fd883b0bf22b6436a8acd07ae1aac0ea8a0512e217dc56e83d915c60d940eb89c301aa2b8426e82e3038e451a06ac07d0046053c0a881d103a6191c21186ed01aa17ec2fc883b0d862b6206ac07d004605440a780d701aa07440e989710c8e108c376813315ca0ec42e987e503ae270c0ea8a0501a2191420f81c71022252443e87a90e0603ec56a802f025a2b8c33d876d00a2300c3e58792825b1c0c0e881d30c8a18fc383852315b503ee38181d103a625c432384230dda04cc57281d713860754502841f083619e433e8ae315921c2401682e110c2105456740d783a207540e98a050aea15dc56a867915c5035601181d100fa05440a781d312e2191c21186ed02662b941d887e50d56075c4e181d5140a03440e3862309b2136c56c8ad503021b1c33c883b159a2b8c1ed82db06ca1692011c07d01a2075c0e881c703a6106c323863f08461dc4011897d15a627540cd80d5114e0d9406b862309ba136426d8b6916c22d7437681810d8e19d4355883b168e1e841f282db077a169206bc07d0ee20354453857706ca066c0e881d300462b4c2ea81d713aa03440e386470846035c41d85fb102218bc4aa8515076e03ec37686ab0f8e1004395819916ba00b433e8b3481f701f43b880d5114e15dc0e381d103a6) (q (ReplayFast.packedGroup 6 0x125423945d38ce20ae42e988a31c39058e25c8162a1f313b446950f583de489c0f850d98b3e0692869c6670a721a7c22a82330c261a1c2be855e971310a43338b88a0df015c9034ff5847a006c0f94fd38cc614e422a8b349f7b017412f4ec1852e14a2740c0051129387696882b9190a475a2e4c7630b9127c602f89f09b9f10a433b4b9b8976238a194c217065113d65cd84f49b6b10840614d198b3a14cc4be4d158cba3c72689c1290249344624f8a4089eb42f4857843109ea07f2554c691155122be34888ae9a1f0cb45ce4cff8cc63ef2675c31f0eaf199c3ab4ccf83e607d41128286990b0d2c1618210981713a46054c838b36127c4f74c518d0e302e17a86ec92ab06444aa414f8d1a053a57dc53322e92a96377928292972a943bf48958cce2bea3d6c68d0dd90a9e3d682a7112a252a5f1c6fb0cc60f6a416c82d04912f863e187e097bf167c8374bdb90e6456a5e3c537178d2f662cf8bd78a6e06925eac21324f12f4e2ce846497a3201c5644bcf832e214a5e6d13101e92f2e30a87d6978f0cb45c34bbb8dea195a5dbc7bd110d2ed614b8ba49767098c66b44f5842613d25d5c53712812e6e37186b6971f28cc8744b8da15e43a25c5ca3317392e26348880c970f166c07a8a0909f52dde095811496db170c0114b6b845207c228ec6ef0a392da60cb815896cf0a841264b658b362d8e40381a5118e2a825b0d0e314792d7e2ce8a4296bb0a7c8894b5b8a4a25025abcabd11b92d5688b8ac896a7166c95c4b4d8b3a3fd25a3c29f15a52d061c29120964318543ee451d8ec62c8438f85ed0a39236e2c788da967b065c594cb290ffd282e18f81248f03065c50587fe8a23194432587630a221e0438f49f993f21d2259ac76301aa1a1c17a8cb09653449c08b4adf8b1e2b7a593c91f01e92c963b1874a95ff18f431a84e70b8a11ca4abcab315fd204e3778b20835345340d4881312ad2c5614f880310e6221458a4b238d223ef2590c7630e412c7e1bd840096370c7c1eb4b19853e2c561248aa703f92c4e14181f496231d8c3a44b0f8d260982586c38515c12c2e3b181f507731c841dc871e9613113c3764b07884a4aac582c39b04b12c0e34890f496031bfc7324affa3ee302c11389fb041e07cc17283f124d6109257ec4c50a712bee294822903e648bc0f84af5865a07fa579d26b06152bc6347920695df0fbc3ef4aed898a0b1c31091f48e0b1a3438248c58d222312574c7550e3d2b963cd92b295c7128c5684ae1a22a42aa56fc47b07792b7688a912095b70a940584ad5853a2572569c26f049125c6131897095a30a844ae4acf8a9e238a566ca3322b5130e26184b30c912b262ce88dd118e2a8447c4ac782ee0412554c5bf08ed2a6643982009157200c4554a49879e1e42514c4f308fd289e1378a10943b037404c4a11854244f2505c85502b128268788920940b0fc416549f1a48612ec2b289f0940712ec2b2921088cf11e42338474940346b453749f98e9e0fd48f6446788ce4704488853e93e3483c23c49e78c76190424591a693bb143c27c48239046118a4eac4a1148527261f681c0934300544cfc0171b5125f625090d292e7149447b497188f62a124b1c497018d255629a88f892a308cc54b489191220a9a4a6c9271b85252613a8078928f09d412548e1832e238249ac61b038124be24b8a08925b1f2c3cc4927802a004c7344917879a097a48ac0131d11243e6ed80131d3d23ae6f180131d4d23a62879234815b442405648e79e7a005c73048e5894a0a944ae48e18a76045a46fc4a50542065c8b848af8b7e11e2455c885166d22a615084a51491211624b8844914f037404b48a59436462c0d248a386760842446c8bb11ba1b0a43ec213009121e629a891290d70e8412f43d587aa0132430c6310c7a132242dc7e50091212e00880171a59211614b90ce907714d421a4831853e44f2416c2631509204629a91032469202e1fb81c08fe348b472f47ed8a6610d23f2ce670286162402647e18af214723e1c6310c7615723e0c097013617c41ad47ab8c1a2e4a3d4c5250a7d1e9e2a884428f4b01642448649095a11d23d1c47908ea182c2f285c48f43074c0eb80968f3f0efc1ff479d8af2148a105c345041518b60e4862c8ef30c741d0836707fd1dd61a383248ee30fc4185475f87f21d2a3aec3e90849122624384888eb312dc2a584448eaf08cc1074747a2f2026a3a1c45100951d061f483eb23d11ce623c92bd236d0ce619c91eb041d1cde31886330a451cae31e86410a451c9e30881be8e2f0dac0a1471581320f3404d470b8a061c2c283471387ee0712385c5e30a45144e2a084530a251c26265860d0c2617da383c34506051c1625c8479258611d2373c34306051b961c290aa8dbb0dec1f0454788a6151c22146d585ca0b4a367c5e30bd611da365c31f06051b162a285028d8710d48c584fa8d830e841f046af80320022356c5b90baa46e423c46a18b1e17da34fc45508851a662ce90e48a430e7c182451f8a4218ec28f467591c210d2321c497052e1b82244c4890c9118de13f82af04b918be14f885a8c5b1f8c5e7462b87d249a2313c6651d81188e02a8c508c4319ac920460580ca4822301c05924fd18060068aa88bfb1a2c8c845fb856e4722075d2c701d517e68ed91e881ab198c06a40d18cc6) (ReplayFast.packedGroup 6 0xe9c2e38022805b098c01685f490fb098c016842308261aac16681d703a202fc2facc37186a05fe616829f049221fc857888503ae07545558831155e2f9c005887c805b108c20986ab059a18e432380a1099e17d40168acf172a008c0bf83a31922337c2ce8ce0972b18e431f85c3123a2e541924acf8cde2b3a016c5f50cde18e432386ab0142133c56784130c721aac32380a1099e259421182cd04c607440e9841b0c7e1704011817f06f60e9c0b78003005a0c7c5de8247199233342cd8cd4977b21fc85790e9196500b62fa89df0df6259413181d703aa0c0c0f38049005a09245d8c88518be2aac5fa4baf8836108c95082908beb191c3558baf11a617d25d7c9650c72191c35580a1099e108c20982cd04c607440ea884d023e0c7c5ca81210a4a2ebc1bd8bb102fe2ef41d18c8721d232e465d859b1985321e43788711102247c1238cd301ea33525dec965177a08044378881048e3324666859d191d2ef665c8cbb0b3a32325d8c6390c7e170c1d185c0975f18e431f8023235e17025cac31f12ca277c13181d703aa07b40f38049005a092443f8885215e435c17c90e9004632e42c791dc8beb104c31c86ab0fbe259432380a1099e108c16689df0c8a107c0e881d506a217d45328b4b17822ebc0848c870e521ef45de8c8919da1db24b2c41f0836108c2098964805b18e432386ab0142133c2118413059a107c20d8cc917e631ac25182a5005917d620f841306a2075c0e884a30bea342c92e8bb092cb0a841528c6a805b075c0ea8a6513da00b45ca417f83ae07444b2817ea2a3127c2518c3a96db454412442518c7218fc128806116d94c662528434a62f14d40d2530d8742300a4f4c6390c8e199433084d082cf075c0e8816693af19bc89c4961897e0b3206dc0230c8a18e40e8841b0c8e104c9864093a22a20ca040c0810126036c004416782ce25844f480a913ad25860eb81d112c14c5631c81d703a2191c05f80c1058e1322989c58f06f6008a988c63903a2074c31f85c30b821e2c0b6530f8c8a18e40e8841b0c8e18fc20986ff0e021704011930d8c460e9a550d0f121ae2a8427d530b8df60c0a984c3ef074d4726112830f23910816326820506054c1e18b821ea60b1c041f691dea60708dc1775301a5da050a3cfc3450f3e1c1a97fc60f0bed082e338820aa5fb17dc93485790c26158a97dc671068a4bd23d9c7b30f7216a42f69268a5f3158c38552f780be031a97ac20f05ce0842979c22b05620832978c7b324524a0c3db47eb8fbe1fac30a85f6a5df0dc48ed52ed8afe161428151c9a392083a974c2f301e14b9e3338210a0e315e42f68648a0cf1a2c6584f6f80aa01642e34f6987e20fac207840d063a1bd418341bf87e6048c0df4f67871e46ba5efcf691ece2f7c8334f699ede41c42d08f689edf16742cd8f6e880f10a420352d585d20caa964c01b03e14b161f4835081db13c407652c380ae0a0c12c52b584fa08d40f851998dea0c5c8cc42ef85de07c294bd2d511ad4a2e1e48192a5130f2490152838a36465293fc0130fed1d761b3875ca4971bd4327924a955f0a7c0fe486785622aba41cc50f1072439a3b8c36710d61dc42544607858a48da205c65506060c141b48a06834f181c2058867034d49f61a7820ea4f71bd418246e78dce0d0c326820ea4df1c045628a93063e20dc181830923210afe2f1860f0c910abe15f82ae9e8f3d1c7d9cfb30b3a167c8234fb3a0a2168481e4f479eca3d6c2cd8f589e7f2ccc7a38f410b363cfa599cb330b42167c7d94ff9867a0d0c0e04ff1a5d213427a6c69500ca0e5415b82608f3b1e749344f4b867a08225a6cb4d1ff23d342d08ff0969b2d342cf859b1e952d365a68f50a4d31c0428247398d9e1ce2597c4e30d8e2cba930c0650d2a097292ac30f066e476a928c31703dd490637d85590cde0d1c3a9523d8aa648c61a38126a3db47b41aa50f5855643d2917c6fb068a19c43a9522587fe4bb41f0521d917e485e4808a14904b209408b491780c2245c0b6520f9fb63f842878e7ca4130cd41b8811ea40f15842af857b088147b62e285e523dd47ae17780890529479e0b691df87e60c1a140c2810626097c3288304a1eb088c87a4935817e24d406151db8e020c0a8e4c64d06051f6637d86ff0fb1468e2f7835aa1eb09f48d1864b21e947161a18208a36f0e7c0308258a36b018400440ed85ee03b28d8c1c1018946ae1ca83a10fb5468e13e82ab244946668ec8304a32b1bcc282519387e20bac21245d7845207bc2eb8528a32304ac007810288ef193432584770a0a141c2f587398af21ce28c5c5e30af2182c324518986ce0db438f50df889e437c3405187a0120a947e75183852e1652535c32114d5460602c8008909319bc42451798be212528b5c66513e1459e0489204966b198c59a4b0780b62c1a667c01d199d2bfe2708afe918b10a44624b0388522c0a642c00f23cd2bc602b8af08d5b1a4435645d380ba174a598c671190929e62158a788e0f1be4383486b8d2621aa31bc0570c6d2aa60318aa8915f018c45745478cca151a34fc6650d3d1fa600c8b308d6b1fa43f186b4a2af02c42c7837b229b06540ba514b8b1e05d28a4c4291029451e21390c4a26f01643825125857619b410651038d2210a491e4b2388522c8a157c2af0849387614b8b0e9147)))) (q (q (ReplayFast.packedGroup 6 0x11ba404c00d100d11be26686cd085246045678423082645ec16586cd085211bc61a8c13101211b400448098852079c235800888df236c0ea86450c720744211841322f60b2c36684290b1e0484004855b08d611bc2368809187e30dc27d88d5215e173439a87bb04020a7c621866b0dc120260f38c1f101230520f3c1d703a2074c0f3897915322e9c0358af69533028c0538b7891b745ec6868cd31982311c5ce88db10e51b368bd858f0c7207440e9863f03aa00a436685c30b82060c192805b00aa0c7c090852517462a6258ec58f16392e8e659842308260b2c5d18c390b1e30bc6668c1500260692617c58f173a21cc86b90f108c6119424b81e709f6307a5d1c58f083e106c2118413185a316c6038b9d10e6435c58ec46308ca125c0f34a999a0e332465c8c3d101320245ce46cd99be3314426802903ae074c323863f17461b3460d848b01391b36617884d0e0210ac8bd81d703a2108c2098a99017e030436682cc95331b4c0e8884d17460754617811f063e163c31c81d70c7e000c02d85c718c62c74062829716922a6258ec84d18c60754380842b0c72075c32384970992119434588c7157a2c745fb4ba38da607440ea8c2f023e0c7c09085250b1e075c622805318ee2e8c0624c77852e08044378881005a312e7d78ce6988b075c0e880bf15b20302369d17b19651b3636686d30cad30be42681d1005245ec2c786470846104c0ea8709059630e46178cb7252a25f2617c84d0b1e075c0e9829d185e3114231847b03ce027460d4c45917e231c8579117173a4484620c31f06f60ffa617c58f0942119450588be97d732dc5deccd522412ebe18f811e81031e84040809896974a544894b1d80920eec57cc1d703aa012a12bc2570cad299631c863f00c245242e349e5842a450a4efc6450c7207440ea9132938f163c0d249c583ae074c0658179138d1e363c6880c937b018c0b6413f83ae0754024804b0426111c09f44a7800a000c31c81d103a618fc335884d137a05bc98884a70b8126f659c85f492cb000c31c81d103a618fc011816d0b8521f661e8c3713fe3102366c63903ae074432384cb0d9a02fa266c1d103aa13320f3c1d703a2079c43e896500e2274c05489e092cb075c0e881d3138a02a44e1487d83a2074c03780a500da2b2a0f3c87d00da079a43ec1d703a6279403889cc805b107c20d84230826217a014c02d005219c44ef8345253500a601489df10fa00a4016841b0846458c98a487d8836108c2138bb9052105ae02d816e805300b432286390836191c211917b0052109c339816b0abe14fc43e84ce82d700b40148673084e277c20d842308261c040b5820d05a20a4400e8965001105ae016822913bd01f625182a1142900a6016917b13be07640b5802918ee30bc63f8c4b18fa3204250800f2526286a014c9df005a45ec0b586450c72158c32384cb1566074c5328af900522fe45f38bfb17d212844de8b1d01ee01f2014caf91696319461684a100512d2e57c812b152643bc4de8ac5188e30fc18f92eb07ae311257cc5350a763432532cbf71876340c6318cfd025614dc4de416b8c8a00b48bd86390ac6277c559826308561c042fb858f02d62fdc6638cfb18c6003c532866d1b4e25945de85f482d7277c322802d22f618e42b185f715f205ac2c78ab316962ebc29d8d0b1802311c63884a1001e290a5d7c02d22f64a3a5a5c645005a45ec31c85630bee163c5a58c2f12fa31fa5a5c9df0c8a00b48bd86390ac6470c2fb86470996163c2848ab3169626f44be8bf9025631925a5cbe724de30b20b5c701085600b44ef8cdb062e49ec102865702d6002257cc41b084600741484a6598764ae468040298052009450d49ed845208224b2c00712c927ae339929a805b00b45d780070836108c330829100aa17d498784a692cb330c32b487d9b4e21f414844cd868e047a0bfc47b13d500be65c8caf197a09a4660402d975e00b4131817f03a20754017812119da149465c8caf197e32dc47b8965216900be0eb81d10c72191c264842308260b34062817f19a231e4266802f053a0a8465f402f8006075c0e881d5049229944f68b4b10fe42f42188435088e00bc085804b17d513362118413059a074c0ea8d01099a318c57c8a6501e62842668ccd119f645446804cd1894212946844c798846104c16686390c8e13240e881d303aa33246688cc718f23164250896515f229945a580f30216286a676c1d103aa047c090831f0a4a2cdc668835f198d2cde59b8cd5a1622e720bfc1d703a218e432384c90846104c16680c502fe30d20b5c16b0f1a17d20bfcc4302fe30da661c639083618fc211868b05223dbc06d4c87988630dc3178c34977b07440e98c6302da05bc1bd858f13d6092c23d8885253a200c0098c1a95b30a5c8af4a0b83a2075485e90af086a08042928a0a83cf07440e98af901462b62016c1d703a2106c2118413052200b40298b95253d00b65de85f50dfe00b44ef8263190e084c0f38b390606334465f8c43063e2cdc14e8c8990fe42bc0fd4c8793be106c2118291003a2ef42fa802d04c6075c0ea8049167233446378c4317fe003c4558cbe8beb18e420d863f082617d25dec41b08460a4402a92a0972b075c0e884c501812b3e20d8423052121f631c863f0b82036a016c41b084621f48b1802c8beb) (q (ReplayFast.packedGroup 6 0x7440ea9295027e008421686450c8e10cc45d91110402059c1dd845b03ae07444fe80a316e90eee1dd846e82cf04fc21988bb0776059c237cabd1859059e322842d0c7213342ad8433117644441008297027e0eec010802d0c8e116c0b38709173e452209fc4cd085a277c21581d103aa4a5409f446b8fde2ff209fc02d1226002c0048057027e2f940098be8827f002c8bd813f19650eee01681d103aa01745d78c4483cf00b424881d703a600340088c0d0fde322a0cdca3303f905ae0eb81d30032026206cc4a317a500be05f82c1099100b601680d903a207548bd819b023e0c7c017805302d633246538cb918ca30f400b8b8a82d7075c0e980d9005200bc04e847b0336014c323863908d619140e8862303aa0484292917b005a107c20d8423082605ac64d8c8d18ae30d400b925b196e21344648cba82d700b40b581e7193a005c62c41e7805a066c235802303a2075408f802f00a605ac0f381fb863e0dec5de41e79866005c616416b83ae074c06c8029005e027423d819b00a6191c31c846b0c8a074431180030046075408f831f024214948bd802d06f605ac42689e9027e079c2378c3313ca2f9a0f3d25b186d05ae0b58c8f033a33320b5cbbd1862232461f402f83a2075408f831f22f600bc016841f0836108c2098c13182a303c603801702d62e2c602416b805e066c8bd8c1301b211ac0e881d5180e079c60d884d0826106c211841f005a303c00b8c1d024214940b5824683cf104c20d8423083e00bc0168c0f002e07440ea811f063e04842928003027e27945f2419b83f603640e8846b22f600bc011837b03aa066c08f8525063e4a840f341fb83f603640e881d308d605bc8bd802f005a00a40eb81d5084e2134004811f02420c7c2928cdf094e304c65d809d08f60eea253c00b03ae074c123809d08f60eec5fd89e519550eee4648c90848f30340ce8c1e83f700bc20f841b0846104c0fd84270012006442f41fb83aa074406c81210a4a047c18f84cd22f600bc235802306f6191431c855b0856002400c81e79836304c60e8c1508de3114602402f81b211ac01186450c72075c0e8863f0846104c0ea81e70242047c0b585f522f6133417e802f251a02fc90c82cd0cc21a2c5ca878f0ab610ac93487110a4500be235802301b2079c0b5917b005e07440ea811f05fa0be426685f50242191431c81d70c7e000c0038af9009211541dd867f0ab61e0c52c926882d707440e9816a805f07440ea811f063e11ac011837b094e0a5c0fd802f21762fc2017c1fb0846104c25382cd052e07540e880d903ce0484292846b00460dec12384cd049a21fc85e802f251a2e5424b8435196d00be355805b005e17d2123c1fb094e0a5c01681d103aa047c18f846b00460dec1238c4f169242fa123c26d042a322412341fb8846104c253829703a2075408f831f005a107c20d8c6b17e6327410a81fb10e62d2462c44a783a207540f3811f063e0484292802d08d6008c20f841b0846104c17c82fd094e31ac5f98c9d042a00348a144a783ae07440628497094e326c5f7800d0c5e286c65684c51949129e011837b091b00541368cd683cf00b406c80290846104c8bd82cb03ce30e40eb8cc519662fd4650829d138d079e61c81d503a203640908423082645ec165863f0c8e01a424680290c72079c26584cf086e129c57c402da2f6191c32281d103a6036423589e102de21f42168023082617d437f80290c72075c31f842303aa048408f84cd05f2156c2158009003a1234366802d059a132405f81e7190d278606c802908d6008c0e881d50006337408f487d93c211ac011841301b217d437f8303063e0884014837b0c72075c0e886470c7e108c0fa8003000a0074366848d059a02fc26789e9109a27dc0f38c3d187e21f42ce8c3093ef307c60e8c29182a28a461149e9998e2fac61d49e188d6008c0e881d505f2047a4bccc6302f2306a366c6611b4d11be250829d2242282c43f40d988de10a423580230c8a18e40e8841b0c7e104c0ea84cd0242047c17e86cd00c60e9c34880d908e227a440685231cb614143ef84b90ab525865a4887281b31b3402c80d88d9b11ac01181d103aa048426684130852191431c81d3083605bc1d3869108f21b3425c855b24d2191431f89450a451b3623580230826106c0e881d302de0e9c34884790852075408f82fd024211bc31c864709a210ec32b446f83ae0744211841300be02fc06084bf22f60b32235c1d703a2108c209917b0d9a11ac02f80bf12c20302235cc3908de1b4c54c917b0d9a13cc42685b90e0216ec209841b074e0c1c18f89e108460b2c21489f716f2002402c846b08da2bdc14e8b9d10de22044bc8a5303cd2bde5f98c15001a2bda5bcc7010b76104c20d85b9074e0c1c18f800b15ef075c0e881d51006244c50d8873040207fc5ce80a9014e2fcc01989b893ef1b4c54c846f22f61b34279884d0b721c042dd841308360e9c183831f13c204fc00581d703aa450c4fb8912959f44545d24a9983a2075494a49e1998e324c61d8d05070a2faa4bcc5b909e64a145d28c2a88df07440ea929508dd236e6df887288df45ec23788db12f2002c2c781a5199925e64bc846e938f032c13689e092f307440ea811f063e002c4bc8b8b187d25e600589c691b7002c2c781a5197511be0e881d5175e) (ReplayFast.packedGroup 6 0x1ac01483a100460744648858f0296305c037c19d076601ba0a5c02d03a232440cb806b0052337c040832f00ae002c0a5806d09423362035c1d703a602740358c1683a3020466f81d103a6060c24883a300aa016c66280290046305c61c819d100e200c4638885163a0a5c62543b382f2317a037c02d0ffe2154037432f83ae074c04e809900ae00a2128cae1053e1fdc1bd886c82a71bdc9178345236501b63c0895d06f63872035c06b00d901c61bd8a2e80df065c0a9931304a101ae0eb81d103a601bc56b806b13b101be0eb81d103a601c403789c281af006c06b42dd8b364392127c5a121c9091e2d087808303017c91c416b80be4a320a6c6630ea5036e2c787808103036c0a68cc5092205ac60b819d01020ef42c784911922067488e8c5e8103324467c863903ae074431f8cdf0b8e16840118081100e1fec463853108ca118c0ab849700e20314127818082d7036c66281d703a61fbc94340db829a18e40eb81d30c7e090c1238c17013a036c7b7826302d62ec412542738b362f5a036c1d703a2074c5a18acb00da274a123c14d033a059e3fd8881049609d4673414d8c7218fc1bd8023048e0f841ff827300063dbc53282dd029a059c1978029063e1c0401686450846305c6508c3919be0c5c62f870b002614944038ac5118e2fd458e8ab314090cbe1bd80230b1e091c13986390c7e3dbc16e814d182e337c00a82fda1c6118c2408ce685bb0dec0118273000629946488cf9070a3312139c6390c7e0dec01181d103a6091c0b685c707fe0c7c6488cf918be0e14662840104e60a5c659820110e62d245558c1702d62fd2139c40107fe1c0410383da84a3065c2c84247804618e40e881d30c7e17144de85c0842f125c52141e794d61fea0e3c017034906760098c5e82fb200c49e417b8576482a016c02d18f505360e881d30299059e0e881d300b605b2017c05d005d05362dd806302dd052e0178423082612a444d8427160104fe21386651cc902060168c9118721e0463d402f826200bc58081d703a2173c016841f082619343318351010104c62138665160100be214802e825f1bfc040c3a1060d00c61d083fe805f18e40eb81d10c8e00bc060402d899a04bc016803117e900b60168081088e2be4001832f10d504be0e881d50242149436980310102111c0eb81d103aa047c18f813118022be40288019042630a40978c70826307440ea811f063e04fc098814b006200b40eb81d3029a11ac5f2414d805a1a3c0408447083e106c211841315f2001400c801b0cc22eec607865d184d052e0e881d5023e0c7c369813f026218e420987db0102111c0eb8c5f02960144109812e8297004c016868f0da600c42488bed18062d243fb880710e642f446e820114ba0a5c5fd884d0cc219d45fb413f83a2075408f831f00620204223813f10e2247c07a8c0315f20064615896118e904fe0e881d5023e0c7c36980310102111c01681d703fe43a41008213052e01445f3805d017d04c636980310102111c0eb81d517fe2be4028801904263094637812f92c207fa018d17b027e32cc018802d09223242018c131109a04bc040802d092218e40eb81d103a618fc0ea8031006626dc4dc814d029626fc40b89ba8263020401684910c72075c0e881d30c7e0754098812f006208640198217136e26e40a6814b137e26ec1d085c5247a46ac4e0860907ce059c65287ef12f1059e3f18081038e112c2248c5f02fa05ec3fc4131842a04be40181d103aa21cc5d781fe814749c401c4081810200b424881d103aa028c0ce884d024214940978131180a30fc6188c2d157a003446e81a514ba163c62483a1004504c60ce8427005a01741288008825f07440ea819d023e0c7c0908525099a2134040802d092204bc64a8c99189a079c55e81a511ba248c2c784f70e66008c284850f0eaa0bf417c8721192d04be051802d010207540e8819d02421494426812f180e31a400681a50b1e167c01183a118e904be051802d092202040e881d5033a047c18f81210a4a21348bd841f0836108c209800f025e09cc6098247100630740d28873040201942cf8297095230aa097c081001e07440ea811f02421334426802d092218e40eb81d30c7e032c0bc89c3136e272c000812f026210dc0a2881d139a00e4039807509aa0b7423d91ef0b86008c4e791ab05f217444e889c5076618b2051c0a302ce336221dc31f2285059e016805703aa074421380090016047c18f81d703a61fbc040917b196627946504081805a075c0e981670fde020400c8bfc82cf059c0ce43bb8426450a0cec0a319b1059e0518167005a074420d842303aa21340908525033a0eec00d843b12ca0a548b7443b805a0e84670802d0922324486c8cf8877700b42488bed17f606942c7859f261a008a128c00303a2075408f8121109a109c01681d7251a02fc21d856512ca0bf412b419d84a200b48a481d503a20484292884d09222fb45fd819d17f1059e005816701020eec1288be5002a2fba1ddcc1b002a3292040c02d03ae074c02b808084a3115457c4167801600b4248863903ae07440e9863f03aa1fbc0b38427109a047c8a480090b86094466e802282cf306c0098c62814707440ea8baf014504fe016800d0022003c0eb81d3180e1fbc62740a3a2f6028c62a813f03a207540078b4a8147))) (q (ReplayFast.packedGroup 6 0x1d8c32580d50d0e0bd41204c1fa3b6307660a83fe9147018c2d786350c62228a60dc5af0c6a18c42fb86131145305e3a7874b07de2c8260ad2f5042249ac4e34c13883a2e44325837705ea1a1a607c05f0b8530362a8814b2385301e04c92e1013530161a28324980712bc23a4c0188aa3572389c61b017a1c4a4aec9cd15060f0e1e18192898313044ae4bff839607242ce929711f12f563318bd497fb14cc27b4bfba3e60a422edc68b0bb61b841758a0483f70c0c0fd830497f30c7c5de4bf78ab2058a103c64d041e07cc106820703e12fd60cb915497e70b0c91b4bf1801617e25f7c11f0a92051a5f6ca13125e28925f5c23703e12fa65f48d2d001a36a25f4c013001e346a5f3c3510446075a5f2cd6b001e3a725d8c4a515a12ebe19991c8974f0c3c185488b8c82222a4f1c61113c617141aa805f017a179423a49e38c22278a056c0cb015a1fda57cc6ff15f12e8e0ca8525024d2e7e02f90c28727014c0d58b9f03ae0e4c6e84b9f80a60ad406f80be972b19bc2a78b798a0e1e1e28188e3257e18342f1924905f91b26328866f11c61d4c30c83ef0d921e1a313c3bf0c4d2dd630684df05f92dc62c3876c961319943438b090d052cd63b186ef0cc627e421b8b3496bb1d8c37788130bda1c7a5a5c0590b852c463318b109687111c6424b1d8562082258bc08b1ad92c1e206841905951ac633486b095f30e8456bc30515ae0c1a57bc1970a6a214a579c6170c364aba578c17502de0f0c9024ae18cd612e42114ad786ce10048b7921b0615270617c82fb1cbd081e10389c0959719cc1074ab3817e26f40634349a46e0d241fb811e953301942e149cf82de273c0b94a8b8db6277c41743df80c212ac2de8415074a0f7c0b9407f91c64afc03f4a6b8b72141231cc5f70c7249a2532c85f249e48f252cc30705fe1944193825e94a70d0c8f44a0b860a4a9c18549fd8dfe0184192862d0a4118761fd861c93ef0bd41b481d68d631f2c34586d886630d5c0fc83308353182405486b1035127a6206841905a1278630684ce93bf0fe43ed49d987d210924e9c0071515008e01183d693a30bdc96a49cf87da071230ec61d038127360b080cc8b1717ac27382fc833b13ac0ce43798b160de43b643878e7615f430a8386939709bc1368de6938f0efc1f581d6938b199c1a189c38dea11ac324865693830fc432341878d2a22bc8a785bf074a061a1bbc64b06ed26fe24f8b5c937b139497449bb8832103412f82590d1e0b4a367c477257a15442b284bb096e140436786229373161c27082fc936f06ac08f49798c2e156a4b2ceed1dee14cc7784961889e0bf24aec4b105f924f600b8e94925b152c17e4917842a00440cd491184da005489e48a189be026a0dfc1bf0385227696f8f9c9137221442b8156912b412482a850f1d3d221e32e876090fb0b94166486d86e2399a222c60d088914fe339853f257e183417e4625800e2dc22c2c0f9032e18920a5c121024e16140a5485fa47a154c0e881690bed213633280cf22fe154420985470c1a1d7495f85ab05f9205e30886170bed1fe61009129022d1f76349868f0fb91eae1cf830687230e4448b47a584fe0aac12c47a1894648742324783870a221a117c22b045e075a3b8c6f70d1624b23aec5030f56141a39cc65b1eb915be213801901ae08f42b7870988aa0132382c65b1e791b4e14e91708d5b443c0fe4675800a195a011c02323311926011924a8c8f008c57942af80460aba322c02320e118fe01191928c73008c39c4477804611da316c0230ee10afe01182be8c57008c8c5462780461d72311c0231fe118160118e808c07008c66745f9804622522fac023160d17560118af08ba3008c83744678046119a261c0230985170e01186ac8913008c24445b180461e922c8c023226d1596011870486bb008c1ae428780460a1a291c0230c5513360119222894f008c92c449180464aaa245c023122111be01191d888d7008c9264463804646e2225c02323ad11260118604884b008c8e744238046484220fc0230bf10c2e011830a8837008c65444138046189a1dec0231cf50ece01185b08727008c1c9432f80462272145c023051501fe011807e864f008c45042fd804619220ebc0230849075686d917701f1074e19286ff07460c7c636879883a30d1c193412d80be04b20cec08d258d05ae02d81b32281059e090814b86d6051a087c49710750206338913880df163c872406d8a6a4382035c49f147900be2cd8462805b128c23040298dea0ed2011c0290c7e191c08780228053191c31f80230916305c2148029005a30e4951806a805b016400587a104c600b46629169005e01ae5fa800f18bd00be0eb81d51566012465982131a2d00b60eb81d30fde328400b8c5e805301640eb81d3250e1fbc00e8cc50f42098c0148c391156200c65988851d820922014cb170c05008e01681d703a602040118691155232440148c39005e305c02c819901324a7423a858f0016328424b806d12ba331432e829d19e62e24659402f805230e40408023155201bc648402980460204016805f0aca05ac8d285d519b2125c2c789ef19c1008e011858f03ae074c040806b187200bc014809d182e067417e8cde8047075c0e9808100d630e40178029013a305c0ce8cc500460dec0b3406b83a23244040802d032e) (q (ReplayFast.packedGroup 6 0x11d42c7806300b247bc82490511bb240147ad8275070a092c442885721e63a72245c47b21ca12e461d85650b222b840319005209238bc8288dd91eb609d41c2824b110a208430085391ad50c8e87284b90cd61a34191847508e201642d785a70882058c2bd854f218613b4545432382c612e4191854b0916162c9345113865a444c07c511d865a2bd4889d1310e69443e1968b3ca1cb19ac58150e184ea22aa86dc6590cb63e8a861c2fd092a182c23850bfa17e00540068d46a17f370c0088d1aa177191c0e750b580061592229c45305f931b63468c6d02c542ce3348516a16309e414882f10db541c614f90b321d521961f883e9082210344324223844608940eb506f8636075a7fbc43906da2dc42214ff18dea0c5c98383d7060a204c3b592c49fdf1bd42358c6106660cf40eb8c3f060a0f143914fe98eda0de42be81229f7b0e540eb4f6f80be060409684bf0bca284c06381b90b891fe60cb829d0ff13bde3468bba84af1c0421391e904ae0c1a778c53311ed3bb67f2859b1fb50ab615682bd0616271c7de49c9902e2722760c29504b5150e67385429d6b0aac1c581d69d03160c8e14e7b8c26030272dc5550c1a238a72bc305060e48941b3840d0639054e3cf84fd245e054c9848dd10399394e03286389197006c00446bb87ea1d22340c54b0a360bf2059cc3f19b1013e001804f009202cc17488ca857f1be428185070cc610ac4288b1103421d8c28c86bb057e115c3404e298dfe0c1c3cb87930d16491a669c40d08320e3c66987930d161faa3d9c7b307963d9a278c0030746247455485bf09e205ca70ed121143e2e726e8c3451f6d218e225839510c534368ce921511c5342e93483e1251205ca528c4a514a22d9a684c00f1a0f14cc28789409a0b128426941c98a6622320aac1c903960552681c58f223d340600c819a995b32b41814897884e225a67ec36f138d33ee022811e9947023465143cf879e4b9267cc371061533ce1b8814699db016c0634ce786d20dbc8ed4ca786d2329a663c411198d3386117820c833710a48c0417f853a066a04bc0970132098c0bf4cdf89460a848894a359652201c45d8435015228d266ec4a514bd252624081790026252266ccf672352335619981d699a71bfc1838797060a0f2c1b381d699a312f417e4543847e075a27fc5190a8613fa667cfa30cb23e7a666c385187133260cb812b1526449c0894cc39986399a663c2f31269331614e8b9795a62e5c8ae4cc386ea49b2660c0130ffd32fe24080130d3132f60088d3499772d544194cb98b3a2772479c5cd21de23ca65bc3ed017d32ce54988372321302e3438c0b0d0129ee34a82a314f646b44314c5198a21a02632ccb318ca388a659d187053a0a847ef4caf8b4e0bf20d0c76316221d3c1fa81a0995b30541834cab8dd61d42654c613238d329e17382030481329617282e90f81328608a9129040132761a781268a7f178c924853e99370c14237930a99331d8c33180d10d0e325e276845a86b3179c3dc413586b204d203fc66300fd0676347819c97cf0da45f340ad801a02b20b5c63502d5053e214814e8f8b0e5c8f3460989ce1f1205cc61b01710f9e30483e696231bbc5884a6b8dfa29aa3d2c0570f49325600d92b485030e2c14049578036255a4ecc36913b1324e2628322972b1be45ca4b758bca2dd22c5c5810b15324633391e08c0f19b430346378d1e18da647c7630dde1c741e58812991b1d3c30a874a80ff160428d86f90a9e01fc5884c8b8686048a5b7c01b229118ae5b78fdc85eb0bd43154c7ba17a31ec21946178ea61d2c3e182f50c2e15f417e4c898cb63ad2643ce151903196c7184c7f8cb63a7a63ec76b03ad31ee8578f7b022a00cc0ff42dd89020b7263cc2cf05d2463c1694c778cd6110a63ac6130c2a1b82638c65b1c5131be00b894c98db184c30a86d698d7138c3704c6598ca38ca634cea1053e3a22632c29f1c4d315606084c718a91cee39d85628b1b1da42c6462984da18a2631c4e10d0925964b28c631fde14d47fb4c638a6e14ec7f44c5f8cba423262dc65b210d316632d8ec498af005c7524c55896a0bf20e1c61107da05a40e14aef8c2a2bba627c7970c1e1e4236fc3eb06150cc636f83dd0661313617481d68c0309d43004c1d8cde153c21e414d868e07442a981cd02991c1e38383450ce230720a6c7010299312e3e593089893182c2b1863b0b8d311e018862d0d813116030839f0b2a282c12f46c9884e0d1c37d81d10cde1b2432b4c4385e602fa1a5c59d25710cee1a5833b03ad30fe188831503ad292e00c9146821b16f4255891d07460c9438d8a4b0f260fd4345810d0fd516161528584987b19bc34a8429250126e62a784b70cde26e42214c3b80be159261ccb67054230de90b887e913720cc1c2889a986b098c06b4c338d2a1742575caeb1ef90676160805d04ba06740614c31873e0bfa617c05301ba24d2616c2e707e2080c1664c2b8ce60832614c6ff07420c12613c5bb00c645cc2398651096e12b42828507139e15e42f782fc8f1704b43c5856c9017030440580c287bf10ac03083df00110f8e7278e570a66394a05cc427085202e426541a987c606a2612c3f303ad1f16020916c87cf0f9c3e244f18792459a17bc4f105ee19843764c238e020d0c60e830285eb18d4320855c81ab) (ReplayFast.packedGroup 6 0x427e8138df92326427a970d29725ab19945814c7998f2097295ac65b1ad94ab632e8d70a55740348878efaa54b197471a52a19aba40245ed8e26a53f005494d529d853a2b4a3c5c69108521e2a94dc26d1155277e03283a110d612a417282d3081a277a0efc8ab03be05fa94bc65b206538f632d8e3ca52b28cc07c52938cba40da5edc215048a2f6a948c0151b991e2e3c58656a4170174160920aa51f0a943d0462d825e015c3164bad8c9a192c8778baca51b0c2c1304a398a660d7a49bca39142a0c7c48583ff222e24da943c76d1be20dcc18145cfa5a229dc25992e90ae2173a942c53303494a06008926ca4e314dc2495067893e288a609cc1320cd314e1588c52a4db290c3d481a4965f08cc64884550a722cbc3424aed99262bb433e8a9697bb286c5ee8a42a4d71ba4265525d868a04ba8c7c6ff0686463c52b474381d21d0a92cc32704b53fbe0088d40908f02141c582588d03164c4238513216a1a047f749c18d261ecc36089c100611f263e48464a49b0bf422784c2a49718b4097492fa15e42f43e5868b03fe07f418f82970b9624bc3705209a4120c72924d1e111ed491e2cd9316982f1bec60b8306a47b149490e48318fee20c485781df155d48e62238de88323064404a4a2186f62882917d1e108c9488e0e88347182d48761a3874ea4330a7c24f84f4a267154c8994b01960204ba27ac90109e9368600b8da0a42b127c2695211842a127c14f85330d591b2610a86c89ee3196c7b85205a4d2470c2c7852521a92b863de8ae0a3cf015c3574a39853e080424f8a3910dd47862c791ce8dbb0c2436e4b018dfe18b40038b008c5b0e843168304a3b314242c792688987130c22151d7888e1fa28e7c5250bed08b6338927d05be08840e8822d19f92c9e59388b696d32da407a40b3a1f602ca19dc6710676075c3af91e8a3931bec1a28cac8f53125c3d451c7987e49ea364ca33155d15662ac86c88ae7129415286ac8adf04a409140ed803608f429c856f0ae61c2405a80eca37308a418b802324a20f8400e88690a511e161319250857f10ac15f88510f0a2c42899c5f7238605341a3923d0b9644ca0a9c34502a60ffa8d9c22713f61b7c10451afa17a42bc219929103fd46ae1ce81d68987130c22051a98e021e1e2a8878722fd469639b8b9288df476c23783e088e31be42384a47a15a127c52351998b524a0a8c9c29d1f5d189636083a10062311c349871b0c4a397a8c7cc150605462e1cf81d087ab002c5b1404b87aa012a896d12d03ad461e27e87e0a2f7039c1158048a2ef15442805173865a28d28b6c1b3018145a63208142a2cf49940ba4e8782563a1a261c54109853bb67768fd8a2c709b4838515f8c321f5a8aac4e30db145460f18b36837f06fc09048899112025289ec26d1a2d44e61f582cca26f114417e4f919f223b5c8bf8f8c82834bb40a05133902e2e4a872c7bd20ad31b66369172a1c30fc41954cd1a55a45ca1dbc3c5076d12be2578cd0837315340dc814a9807018c2dd917308e642e460150b58e0212e263bc5810af6470a0b3c167024d2b1e563817293c3360c0958eba8bd7110c63b864d13c245fa2c1c5e50bd614020c2c2fd0afa160c0c2403f85e613ac043803f01e136063808ad699cf05e444d49b98cde1be44dc89f898db1944282495b85da256a61dc44f00be180417e918d08e511263808448984f00740cd444988922b5a601c4bb184d1126673838b072a10942244bf79e4636040958eb896d324844208b76961f0dcc5c84ae1853e444a4efc28f25ca2c3a23ec80b01e244fc208847c93b70cb45de47f9865a1fe2406c66510191aa61c28ba50d522da24d1c71725de050a410c0f125d2108420e89a29003248407a47db80be300a3d1c29719211de692185e5173d16b63bc8031079627022c8d17f0aa219344714565870a31b22aac1ab00b62a0c0b682ff0792498a29fc5150c2d12e633985030a7e141a245cb7710023062229c665257e114c22144718ce204cc2a7853f0a05119e29a897c8647444488b8e1c837b018c2dd847682c7018c2d6847881df30ec346866b097242d4872832301de11042b28bf70b222b8403187db0cfa1bac41087050a7242fc33588e30a4a058c3038467105e167c0de44679bc638e4807905921c23f920b1c66b11c615542458343159503be2388ae10646439480789df1ea6167c25c853901de01640b18525037903be5708471097214e46ae89df1ea630ec7138efb032e0c8c872900f0b3e13cc34692a50f46119c39387db201a03bc29b8bd7004a276a898d1311e193d7682c865b1f4d1c163828f5c837b35740de8dcca263196c76c4caf9c02003c6934a8b89f620045bb44718b220c8c346866b0972439454592a500c6058c29284710882139c23d84f3187612543189207029e32bc41791299ec242c632c8f5c995f378c71c905904ea2a5429c8d7498db167c49c4bb586f60c1a545c4b90a72058c19185250b1e28165f481a493bf018c2b2482f8b3e20ba23ac49508e920be1c28a5d1272235c3dd8881176a1b82410c1f123e642c23a6c4291775119e25c868d08ea179423390e50cd630ec3d185c5087a183c370882f0dd619e4502874c8fb7439425c866b0d1a1b6c4178c6d13bd122e3ed82cb0dc10c8e191848a8c0316bc657448b89721a34245847121ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x298e36c86e118ea49aa384c7631622298c3a5452b9a5211340c3852b0e110776250829d03b942160088a98a1074574129883a9a2f078c0f08d16a0d31974791501191021f3a7b8c6ff145514ae00a8f711b360e8402b8dd70942167487f84671bc207446db41dd96da11940ee88bf215e14aa7b8c0170dfe118c250859d1d12391686e85728f231f2c37b868b0ee20d661ac8790952311543328a9c8e13113454887089c7b005c74c4709802a172438490531c7a40246cd80571bb938f62ce8011053a09bc5b68497206a14e46b74acda1ae2f4a548c68b0dfe005c413c83d1d311c2606c88bf215e07848ad45c9830e118a226c44d1a51054614e8a43104e054451744f18cc649e2226c44d09e2061c6bf8807118e23743848bd3093e197432d88f91c8a390c29285c88e1335fc2ce92851be913c60c3844d09e2366c0978007063e2e3c32d862d0d9a420a316c59d13a913d625282a509e913c637f88030ae6201c463900309422f4a226c44d09e238f2226c18709e21134808903115221bfc40185730c5a2ce4810462d8fee442415284a317b62b340578d610426032400c870889e33204226862d09e23dc2808c0571b3513c632d86ff100e231c06c88030ae613c27b8c427030e37fc349880d1c77196c32e90848d5f109c3574dff90062214801929d207d18b637f8d870c5a40026cdc6ff249536662b98dc09aff196c71d4aa98cb6420a54cc65b1afd22be14d830483331bfc3669069171e15cc18f8198889b061c694844d10d7196c6ed444d9902201c463844d08c64a7c06c85bf09e313c434cc65d20a916fe240869889e3109c40689450d264022231c65b207d113681790330b3a48ea0ccc12f2021061e0cc8b4b0332303c0c3894d03320d8c0cc86fd030e11342318d9b1c3628845a48dfe88c7066437e8d87089b06640c38a991f1510562528a1a833311347ce8187889a061c2df8aa9115e118c6944187830e303c0cc844d1ee1061e0c38b4b089a34a20c3c44d082a22bc55485bf08c638f422684150b7e22bc55484631bb2113420a8187253e16fc4578aa908c6401220ac199085221ac27884151b3113c60cc886b09e210a420a486b833207dc4358f529c1f19944624091819a02444e6444d879e383c2268f3c9c1f113439c4e0d9eae03bc7af4dc18cb6404a6d0c535237928ae2528a2b0ae513c66d0829d100622145698dc0882b0054136929b100622148758e0d128a197470743cf80c613c20c3c5bf074a453c20a83cf030e0fe43c94e47865a2e3a413c29d104d13c621484f100111136279844c833b12fc0ce818098e731cc70c46d3894a29445d186d2917b3e340778f92889b06647ce844d1c8e10a40cc92e100be29cc37f805f03321a4440388030392288445e52e195f23e2a361d0f1117214cc36148bd885222f28c9c00b1b9d391e22681990d2245ac7cc4e1d801a094226dc6ff04a111360cc8e151c3a06643b784291f3a1bfc57c8f8b089a136a70ec6ff03321a4441e8f98917b3e842fe8fa489b71b347d0444d853a129451088b91052200c3f68435086202bc0588527004e136c22688bd225e0f9c35c83231215361e401857390e6221470e41998ae6303c0cc8d298cb641222b9caf90ae52d1e14e8a21094a20a48ae45738ae606645a3801716963a725a3c05908522d1c4a285c31b3d2d1e5a58e2f20962f6c5a34cff853e4a525a3cd01169634a46b091931b0d2a0632d8f0c83332be40cc4917802e3a22428c6911149210e21492a283332d1c2b9805925c21a440cc85351086005c45248438d2210a4723853500b2072419688432222201c08b82011096065414b8a80833315cc97086910852245c00b92ef0332200c67f84290dfe288482e894513bd06663488429201a3bec331885103314bbe00b80590d22316640381c8922f2d1c2b9805925c21a4421492a3109634b43fb8807042a245c0e48c69125e31628c9c803053a32364428ad2968f15cc9708691085233fc5a341998dee1a4411081d1068e0e3c18e8373191a1d2c3a787890a9212240cc4b478d22464c02c84291c6e2d1c3578d72a32701640e488071a02212a2b9caf90ae504960ca8124a157196c82b499f8cb63a422b9c5732326267c6078dd894432214439829f144242aa4cfd1930ae64b844cf869100be201c0e492e51bc1464e2b99193181e10a4802826d1d3a2d24442865d21d641344a2904aa32715cc970869100be005440381c9100622142148cff23254b96348842919fd464e806826d21d61b3482e509f825201cc06480509c8f33fc7524df58cb6391a2b9c1f710d615ca6cfc65d2099277e32e906090d7019434886ff16060e8443584a913be0f3c36887908ae715cc6cf8e271c5e367400a826d1006221487583631c65374e32d90069b3f367c4d081de9b3f15cc9709291200a16e42fb8525143612941b19008968f004410a817f17b6201c21486cd213e409a2b9d2e10ae62d1c00a865b1b3d2d1e40188850ae610a47138d9d04da43ac32d86cd1c8515ce34884290cb633fc3668b47002a07840f18df50ae6345c2998dd2968f1a442148cff03be10a45a389450cba402a5a3c803110a201c5a3909f91761fb425290089e5b14ec887492f8cd224ba5a3c7f72212201c45d909f11ca12945c782a5086a0c7c0588525032a049c7968b471e05) (ReplayFast.packedGroup 6 0x1e20c1c9cd0bde257208bcafd0a7211541de407991fa01e41f392b5042a10ec1924113893e0a7c5064079872617241f38325063e044c0c18079022e37641dd830c822f044c1f383930306196c192831f10061fdc78688731ef614d45168201022e125c22c40799a520c9418f879504da0c7c40387fb0cb6237440f8e9f1e1a14d45169317158249cc22f80788f2b3bec29a8803145a1fdc43984971ef6080408b8459852e0654676439388b2044a0c1c325123a0d9c02d81ab067e1dbc1c98a6901ba060c61680be88b3196c80386ff04a240cc57e9052861b29a40c1c0dd00320c9448e83670746016c3f4885b08b2115c0d58a8313a60c340c1476f8746247402d81ab24ce0f240c143e787ce212c08983e7002a005c3b78d2908564a8c6d443e7822627cc3ca83e7030e044c4b988b30cb60d8c8294973a00610ac4018873162e4a8c6b48215155e25ca58bc803110a375c13690eb12e52bbe24f8a211172435c85683d908c91e5e37582948bdb084c8eb43e78bda19943ca8a790bda1e5433286fd16f2153c20983e70b921e5c1b1821510062e2c4398efb15ea40323cbcd5d162e35ca20dc6652332106c26147958ede34a22f6c3e7022617b44f98d6720021b241b190348bdb1dbc81843e78b921dbc0899297084e2bf429c84550d3e292c24b83bd0f2a1a4c1f343bd8966199437e84c30a9e0ef42d492830bda1e3c60983768f1f1e3c57787968f2b40148258dd904da0a7c3ca8481209122669438c5090f31bc441e476f8ede226443c4b25856a1ac637586b093cf14cc29a8f129133005c00a800b0dfe061c38281131d3616745928e99159a3a844258da91d3e014c4f380dd14523a9444c8e4d2472012a44cc7cb0cc21bfc11081d1068e0e641c7874b0f8222643b3830b0d612c968a38da890f31bfc382876f0b9216745ed8807250a2b343fb865b11ba2c946008f0d1d3e415c43c88e9125e111c5ea9054980325547954b258e0a1bfc74f905720a632e433183470f962c9482a4bdb8ede1bfc5c5865b167240ca5c5c25114c3196c8294a49957a35b2519c25121151dbe089876f002e28ca3b7c76f14921c142ce811313e6298440388dd17163a244ee900a97171674942900d100e231c2d687f71df6402443c892f088e2f52530c1130e0a27cc6e08b8b14651dbe0898a331492044c382876f13e62e2c530476f93e61bfc382859d100e4a1446e88c713ba16b48068663068e40243b7900a971719945648a9d157a3002530c11313e63702524c113030e27cc8014a358ec60c72519ce8913e701746cd49538cb6363a47ec01718fd20360ca914a87cf20346cf411387ce4374089870507ce23f40898705002e196c4fe8e9091fb0c9418f9150912f1a2c33487cb11fa1dc23c8c68b0dee1f2c52487908b6f163c52143e787ce061c089870503ee254c4f985b702261c144fe8e271c62022c6fa45b78cc21a2c1d18325123a27f437f81d10f961dc42ed829b0b6e251441e8b111116225a4f9c95313e620c471949f382261c144fe8c7092a7044c3828325063e27f45c58dd28f67196c32e909c87cf044c38283e7021b2b9c2de810d07461ecc71443e7830e0f9c6bf47098cc61c223b7c7cb16490f9e519818702261c144fe8325063e0f9c80b8b9d10de220494e908087cf061c0898705064a0c7c20189fd07460f9c8018b9d10e621bc43888b91102247c94e89530ede07447904953867e3c823b7c68b18b6198418f81f70a661fb44f987350e66125c22387bb0eaa1b5c3708687160e27da201c53514690f9e3b7831f07ce2e2c80c43e7894a0a94874835f10e621bc29a8533105222044818bdb253a4b340578a610d72100c4a983e697b73bf40e8901c9467061c6bf818714662aa459c902e9467044c382832513c30c7c5c745ad893e2f4a226c25322b907765198af4822732040ee884b022509de02b8c468333130460e413f8296140a089c44d022616b422681dd06c6061c6b48bdb2081044e089844d03ba0d8c40186fd0ae604fc9504113889a36640c3844d03ba044c13b8e9882271bf421581990cca21344f08f09032e1ffc893811316f1278637e8c6b221e14945bc41138a4a153c4f0811298d734dc53c821502fe3bf20cccd77048a06624d0c68b0f9619a463586b08a57197478841dd889a077462380571342113429581dd198a16b42264cc5825e0c7c0c38b8f12e5275e29d832d237925ce1b190408c4b0dec06d41dd8a5611340c38625002e1bf474d8e8903ba15cc2c788b912e6141a312c44d0a56061c6ff85ad89422f72295c44d085614ac0058015002e275c662800900ae1a4c0a4818703ee0e8409786250b5a48942068dab88220fc47604cc5988e015c6d549d78a56275c0c3844d0dfa213429c8497002e3a247268cc51d3d275e71e852a8c4b10ac4eb45ad8d821a4c37e91330aa22ce428186250b59209e8748def23b914ae22681870a56209c7258ad504ef1fec40f8c4700ae40cc13b8dd49c9714ac37e8d99109a14e434f84970a4a153c0a892aa9b33200c37e8d98904f113437e8e4b0d26209a725c187089a14ac37e8e99109a14e434f84970a4a153c0a88e4b221e3a522c2c4a30b0914ae295902f15ab199453c452b8dfa400c817884d0a723c2424b8ad4889b14ac22690dd802e380259fcb3f15e92b3624f8acd1441)) (q (ReplayFast.packedGroup 6 0x46a403f824703ee164c1238701100615cc38085ef0c8900b635b802d0d36415a56ac6f310992a9e74f86591d45278678886591e19209e82d81998cb2414a0a8c8ab154e05fa03fc24700fe01e40a881991c361bf41288ad51c2505460cc824700fe32a46bf8ca900fe043492782470e0a01e437e84f3085a128c0a889e11dae3e44883858f063e209a6cccdef21d127864f0812e9aff01e42098ee29953091c03f810d0e0a065c3fd832115b6200c0cc80790dfa15cc56a8f9295b7128c56d4199995201fe6bf81330a9e470c38086990bc6153c0d0807f0a3206626bfcd7f1c2a35fc6404d87a54e0c726bfc2471afe361c6c7d0ab1f49361e22e8701109a361c7d08e471db1361e32d90531c8e3c326bfc7010bde35fc6c38f8a9aff196c6c390068bdf109c2f74d378e0215448bf91c3088a2e4a695c52b1db131ce9528c7288a718ec319854108a51a6686d86991f3d33f66c78ac51d8933865628ea699b343d40eb831307160f82668c39f00c2165c1409264998f2ac48d542b383ae0acc6704cc586660cf45588523188f075c189830494f31b0409783a1188e0c5c18a922500ae36aa508c2a123a5275e3478376925b1c041cf852100c21b1c9128d0b0626498c3e246c78e020e7c3d58865244916262c481be814f24342408faf014e01da350c6c71f4d0d8e00e87ae848f091c289836280fb01f415085250d421e82289c665084e08a428989eb041a2e5438091b9175e195c4eb86810d06175c189863e86c719941b18665125a46a4775492d972a3f740838247142243442c9c7010cca3fc428d851916f2164c4964a119c46200c40388c712123f947f18fdf09461ef4016869b0d651a8e00e802286c729e41b18e231fba3f3c6328fdf1006201c50884a31212231c35140ed884e006c0768008848f091c6628413198e3b64663866519a23852663ccc70cb619947188cd1821a1c1459ed0b5183e149418f8b3c998f104c5404cc5848e104c7758f7d048e1994663810d0e0a33146688e23144e3f7a668cffb15c63892663ca791f9d33161238ca98cca36922f5c5510bd526e607789b88343198c0d045db8f96176a585c6ef16151afe31886be994b1bec91142bf857e22b264dc369225931ae1738cc6988b106465246cf8df6326a2c8c6cf0b21179e31885e698734a447c5473b8afa1cea609c2b71d69095e3398256981343ec66c44458c161112597c667165d300633891c897b7178c8c34bd590be44ca58bc5bb19a129f600c917a941b1a5472944ff8df213fa17ac4fd05e9274e2708ca8879b0f348f549a385ce33f205cc4e5017105962f4816492e719c493e407983b201e22edc6690bb5258637989cd16f20e4e2a08392810b1a3c04246c78cba418a35ec65b20b11a0633290de8c8b402c310c659200d17be335883e89830c741e389ba86ef1eac62283f10b29091e12383771efa091c1bb843d8cb63f721bbc45d0e02213433290b508e2307c292831f1a1a12c421e83770e0a3b6459e8e1486ef11c43328c1f1a1a12c47c58665183e0cf485a854b0a2611c4380884d00c2311435f896106ed12c63328c1f0a2611c485a87010c4110f621e8705190242d42928665183e0c7c59e845d0e022134540443d8cca307c85a854b08e21174380884d087a0ddc41e443d8cca307c85a91d50a96144c22e8701089e0bf42d585970c890dde8e084cf09c62c5c1bb407d894601f46208c38848f1174380884d0bde10f43828eeb1fca091c711443d8bde10f424b84b10b6e17da258c5ef087a1174380884d0a4a15042a584370d7a130425885ab12e61afc93480030a12268c604804b0d011af622e866504861af42158bda8d7b17bc21e845d0a96133c2a785410e021994506443d8a7210f435e8faa887b19948e185f7087a16042d985ab12c11afe2d589d324d11af62a585410a4a1174380884d089e0bf4344c5ab24d21424340ceeb1aa649bc73e467d88ba191634b883c8bdf17bc33e87048bcf179c32292688cfb11c43398c1f1a1a42d42a0870117aa188634092870c4210dc33e86c70d1119f621b86730cfa1af41da467d86ee1b62310c6730882188433e83b50d7e0832310c67314fa18825eac673216a152c121845d08562f542678bdb0ce642d42a084710e0228325eac673216a149429c8bd497b71a5c5dd4bd5983e0c7c6118bd51e2a2cf46958ac51c052f5660f831f18460e142d0890519be381c7008ac51a4d24166b78ea1158a3c3a03ec0f5120a01f258bc33d06662c5a506d28721bd17be3398c1f067a0ccc85a91d50a9615042388c230e022834220844f05fa16ac4e69269250e17bc0b8838d225a083431f8682941b19cc60f833d066642d48ea854b0a8211c4611870108ba10dc50684e321be37c458bd23f225a0c5496e4a0d899e0bf463085ab0a46075c0c6817093af1db46f882311595274e2f789ce939b16ac9414247870a091a4b9c0550c62062c2d589ce901f19ac564425d863e43da042c66b084e203c2628c9300ba0b0496780c304ba13b40208085258d25760cb89d6915f1bfc45747959a62292c6d946ad825600d22e4c451087d116688c80c6874b0e94382443b8b1e167438283a315050f9e0e38ea0877b199456443bb8cba3a8a068c4f121f2034203cc3e713fa01e21c9c6650a964932186c29f093e1ab203cc3e7021a) (q (ReplayFast.packedGroup 6 0x1102137ce0f005905063808140805b00b41378e2c851f196481f426f8cca00b413791a91e1109be13780db0a2600b40838b950bd6113a137c02d08263c245ca828f01b619946d284270dfa39940169045065a09bc43988030016008c227d03f0cb2410a147c0db0a2600b47ec426fa1d22e7480c41218a4a332207cc6951079036e06d8e151902036e547828f151e09bc22785a701f2048406d81c508ee3b9c2368d211f2911de0998a8e88db3b9c5fc8f4481b703bc21680db08da3d0c2e488bc81b7360461e8a0d06f6036c7a2446d8e0204cc1288f94824303e42d38a8f089e061c13780ef0e023f247e68c3d04a23e5a07cca8f051e1dfc2d3844f04de2a3c0e280ef085a03e40908ee3087f19948d44121885a2a3c07781c504de113c2d3877f01f2061c39287d703ee1c0421382a50f7a3b642a8917f1a4211dc09082cf00124bb45a8846d0c022f0421f80a509de27d207cc1870e4a1f5c2348f43221e065c29288030ffe17dc43988550b1e03e46878159052e2c7c45e477f889e2a3c0c3826f038a1c043bf85bb00c628348bf81751f2e3ba41bd89da8eff09bc547844f030e03bc7e485a7038a1c047238ee90aa245fc69084770242470c7458f9725da11b40fd8601087e114496941c58e02493c9828af30b7645fc0e245a7951e162e005819b124d11a6196810703ee1c0415287bd21d2444c43785250b4617dc8e1858f0efe0dec1828d8112560b3c538810b16a1113e1378f7d151e42d42a0854b089e1a6417e8601250509be54787010cca0f6c547813304de11a407781f70cca46a43808c6515024a54806854f84a24172234c1f7198d0a3e0998665235203bc38085bb1806018c23492690bee15042a589cf0b16122460592891a164a1c3b58303072e0d42137ca8f1be604cc33291a91c1e09bc59e8a8084df2a3c07787d70e0216ec60184690bee0b3c6328fdf1fca3f3c7f185410a961ef42448fdd051e09bc5d441339c1e19942a781332386169c4dc8c1d1286334a227c4ad089e470259ec0ef167a31947f28f49159e3f3a59ecb3d0e7137ce0058017002a066c6d44bf9a20e0e145fc47d797964bfc3eb4d378b76018c31c4d2f8e021a546c08377187a28341bd80db1ec534863808a8f0d2a0ddc23b9148998f002c66347878e0219cc65683331b02304c20f45c9853a2b3a2d8c0ef08c511de00180cf0c96193423b458985422b3a23bc4770b5e169c2a881bf25da18042d8801f095a172225cc6f30d31033e00185510f0e4afc3d380cf0ca212dc2c885bb0b121802234cc030b7612e41da85050a9611a42c591c099a7113c3004cc7a292066c6d98d1718712ef65b88682951f00b47cd802d08c529f62738a8e8f5f375c00a8f9a8cfb3b7403c8eee8b031c041839225233a43821e5cd2f001e004c690407f8b020c1a016c3cb005a01fc2eac0ed17d116068ea8170879701fc493802c86c70d8c1f48351082e0e9a1d9c7011cad0d8e181829304ef0c7420783a680ff00b41d9809f04ee01fc2ea88fe80ff00b41d98caf08ba002c04f80230b0209dc6bf83cb167229e4698829d00fe0d8c3fa43cb8cd6027c380800b216a32b45d787af0a4a0c7c19e8cd9198e1fd447f8a790b420e147e24277972a00b41d98dff08ba002c04f80230b0235fc6578701079634c413b8a790cfa0a0c3fc87f50a421eac8db830f07e20d423fcc1970b4237ca33ec2770e0219f213bc3cb076609dc0168d3111fe3194016845d0016027c01185811afe32bc380810d0fea065c2b9882915b602ac0128d6e879700b41d98513013d0ece016800b0f5e11741d98d3701da0f2a3a1c6591fb916162fb91a523850f2e1d9802d00161ebc5ca842723ce1c043828aa3122e37c45978aeb065a32a41e58bbd002e0e1475343b3805a002c3d7842723ce0ecc0768701005a1c1457580791c2a245c1e584131be10f2e5ca8aa30b0a1fe47d085250cd62de21d9cb950e0219cc85a8cad231e43ec2a083330e2e29f460481d70796334c3a183b29bff3a840078d6e9a5f36c40068d2e9beb39f40098dca9be33b6400b8e4c98af005c7504aa398ae3e9248bc9171f151c9e8df8727154536ce7be80151b9536ae6b98ac51d491fd63fa8d409aff34d40078e4c91ff23fc6ae4d319aa6003c73e409f9096027a691cfa7002235d2654d0dd1c2931be6a9800d1b95249e4938c6f1b512d665ac8f7c95ab36740098e0094f335d40078ea6921335b432c8d708d371a6c69180131a611a6e006800f1b65091e73a86591ce101fe2d086a8805b1a6c22e8ad5005a381c484807f19522e541ce8107048e07dc53c869b00460f5c18b801d07c20e641a88be7083a0a449284ca9972a091c01681f700fe041c606c1c30bd71c041eb831707c20fa42f54909848e07dc03f81070b261a6a426c873110a2c6234dc02d038738c432c8e34805b2e5401689090d36091c37e845d0cca213458081c304a23bea484c247005a1a6c4844a798d2629e44e049098dfa19945808909201a09440e149099c8e070e4018573201100b65ca807f048e00b4011831700360f84484870122fe070c606490987ae0c5c1f083e903ee1c042f5c351082e4bc48c4402d848e1a6c22e858113c2200c40385eb1212209c463832d09460a9401645eb971e209a2c0c7010aa2470c385872b0b0217ac21f469b8cd6) (ReplayFast.packedGroup 6 0x173c7fc8a6e826700b4213813317721c042c081f70cca114c0768b790a960e4c31e814100ba02144f983bb925a11f42f5843711310506099802d084e2ee4380866516f20e4c29285810776016c0a085ab031a49a4901816f032a27840768be9065a2ca21ddc1330b0209bc07687010cca2de4292854103ee106c1dd45419e1235a484d8e9a877703b4016842717721c043328b790a4a07dc2c4832d0776164c2a08ac5154d15066ae8d751a3634b42c18d40877716241968be9077615042c889050aea2c34730441b805a1c043328b79072618f42f3854b01da114c2138bb9073a106c59c85a9104238a444c8399139210dc23e80c500060b3413c8bea8b230cb45628d751a3634b46b78b491001162678a8efb1da236dc72685838b420e1488f43bb877635722c0c02d084e04cc5dc87010cca114c0768b79107a14941c9863d0b02354c7758dcb1cfa1c049378ac50a120c7c93483070b1e16ac1bd911f1e9116065d782290a52219c8dc876d0d060b0c0eb83130bad15ae18f8b688a272ebc19e8cd8898b19cc5d78cad10ce148c19e8c4688b316841c289fe83bb16841c290f2826704cc22c84c5005a27cc042852500ba3a2c005851303ba15aa204c4631f3507760ee84091f4d0776540832d100e077449182151ade03d46ba456b82661164262802d072615ac3328701005a0e7c2908141031a361a2b5c51302661164262802d072618f42a5862b0cca00b402e8e8b0572095c9688ff9017e0cf464d884725d1144e0998459005a0174745800b13e6292c29c811b0d8e125c38285131f4e2d847cd451388c62d8482c8de3100e231c48644c5805a27cc38085f723862de42f1864b06ee11142e344b186220c0a22cc02d00ba3a2c38084bb0d2a47bc1518d8106ee16bc4e4880b25ee021c2758459227d102676c8fa1100e0cb449180f4837f0cb45b44133805a1c043328b79072609bc0df81f7084e131420481bf04de131438081330cca2de4292804708e2027c1dd8215096220c478744c580f23e7c7cd808b1f1512c61968af5120a21cc4388841123e2ddc07a8ea6877709446b741bf8e0200b4213866516f20e4c28983bb037e10262628c930812050434c44098c7a179c1b18bbb2506146c2a8856b0cf2160420483a705920caa0dfc3bb04de04cc28984b116b200b4380866516f20e4c2928fd91fca3f7c0df86891e9112c67e783bb8266144c01687010cca2de41c9863d0bce1494656831f067a343428084b10aa20eea295cebd158a3c9a0c6c05b0b560e340c681728777130c48292ad0aea14ac5b483ba8aeb338478a45518e02146c18a87228a83403c74490091df62da46ae4513805a106c34c45018cca32b41998c9b03ae0ac461544c39a8e3e847d38ed916d239a21b1c70106c60eca23bc2b118d630aa099c02d08ee2bf434f8525022e04cc2388f8a896f1c0412844719f423e9c5708ed882671a7c3808665026600b429c8497022e149422a8afd149609bc25b8665098609b432e84711e123c3c78a8d2b053e05048be870488e31994196850115c2416c5cc8141250611c46344501a0e2417a261cdb71bc62b846ee44b78cca40248078efb0f7a0cb488e80f50426246c34289030dc61aca23bc02d14961c04332869f0266045c08d8dcb0cca3f3c7be8fe504da19747f08141250639f4238c7050b1e339a08dc4550a721a7c332802d183e02ee1198c91023602ea234cbbb0d311166016805d09761a549218b9f0ef216bc2ba849501ca202a220d1351bb5104e00e8b12837f0e14403893f037d09be01684530cca12ec8b58b9b1f5619442a58c3a846b2f2c8af88e2838b098c96441bf8f7a47320b2c235259105064b0802c82672de42a58541005a44dc26141219fee2c2207cc2131685036e14b849708b102ee05d8050819f32d44a440479ba63e2a016c047019e03e4016842d08263832067c0f9024212dc7688e0b01b600b407780cf024209bc09980f9096e2dbc3fa87d7038a05047a484691a5d048607c84131c16033c20980f91da209bc09980f9005a03bc0e284410fea05043eb870102423d220a0cf791c8e3d42090c46904a23d5207cc047026603e406d826f019e303207cc0db0266033c07c802d01de048434a8d8100ca28345b7837b02ca163c6ff81bf0f0236ec88f8e54824309bc09980cf01f200b407784411bfe048477a8f330b923c02090c0db04de04cc06780f9005a03bc2208dff100621cc44281410bd619141c287812242163c7428d59024217da0a0d0a31ffe343c8144133826600b207cc0db04de033c606802d0e0203e40a041bf850631e43f7414181b609bc067802d038a1c0407782cf01da05042f581bf1afe19142c48470837f1c040cb81bf0c8a0a841c286a9159e45c42c78be9092e49a42fb8059227611ca238c2511df106fe0cb8a79037e0a841288a171d0e356a0dfcfd51c8e40b2067c02d01de036c3398787216a11c460f8baf045214a48dc89e90c7e2e443414047805a11dc2a880db0cca03b42a380cf257e1e9c3ac8601037e45dc969804703e512de01680650d2a036c2dd8c030aea4af42e884b722f2273a23bc5bb00c642e42c8446da45637ec1f98752888303b406d4413805a03bc2dd8c03037a104c95785830a0212b425b8622882700b403181bd180616ec2a0854b139e17c417e84ad09ce)))) (q (q (ReplayFast.packedGroup 6 0x3e9a262cdcf080e38545d88f3c88e314ec401892119d603d221dcf9b1db2351c2388e15181e10ec25bc4b71ef911c62528ad11e7a16ec93485f70a1214949378e6888773e9c76c87071f4a14ec3838fa5100e248c42080f4808710ec6808dc3004a1c040a68fa500863df42628e6880871c046118343037a0ffc1bd8043181e479470a852514a1010e79e834305263e9c1d385b707d63d2c48c8e150086373a21dc09f069300943808251117a3df2048c09103162c5c43d8545095d00967d08f9d004a0d2402343cf8f4e3e221a4ced90a6a0d247cd8c8321aa42b47d3859d11763cf48888325063e42a47be8c0109ea3e921a4ced90a6a0d247be818708e23e9437d8a2b1c2a1fb46e743498a6a30047d283490016000c4038941111a4b7c491869108d60f3c7d343499b9e101c70a87871e79056e0ca9274804b3e747c58349004a0b7c0ad87050fde1bec5668f7c82b700941a482df093e056c70a86d3087515567d384f581163e7a1a4cf9b1f160d240124479987e49da01ec1ab00790d261a4822d0df63df40c38251232613d21a4c9cf05be3df40c384f523260d2479e911510210d2603182df1efa094440385ce85bf0d0c3ab403d823e049c09d803d1cf6156a013c34f05be25cc338802725ea010c1a481ab05a1009e1a78a5b12e500967d08047004a009c24f8f9d1db2027c5164027804a127c7ce8d47004e1c142d68a4116be22fc7d290bd215e10c40158aaf045a3df221dcf7d0aaa273c7b84027804a009c04f8e15142e200c40387f700aa221446391090725009e013815b9efa3e740ad877503a23e9c1bd82538b3626fa0adcf9d093e15544e7843b21a9009e0d5849f004e027c50d40278a4a32744e74025804e094c7cd8f9d1db23cf429a80251efa061c408815b1f4d009676c8f9d004a017c29a8dcf08f2002c4284253804e3e6c129886c92871bec128486d9c2a13d40c38f7d045a295c4e7894284a7094c7ce403b8a4a0d0c5188c8b036e04a401d82130dce2c7410783710c9a0a4c0eb42538852017c004800b1e7a201c40188851022094c7be4811830e1b947d3425380be0d0c1168667195a273c2e740279f36009c12940259a8e385476c84a50049094e1298f9c879f0c7c3114253879e018c76c853508f23df4238829f1f4a3e7c76c8d471cd2198c095865919423e8c18f825288f33e9c76c85351a8e10b460085611f4a1ef473484c302560c7c23c849722be204456192df10da49da23cced91a8e39a40958f9f0cb23e8c37a846b24ee0c1c23c886d039a2b0a27acfa71c2a129415089db045a07447be837b0cc62d9c27a887e804f0f3c4dc8d471f4e385425282a113b61bec1168f7d004e094250bcdc31a8e385425282a103cd26e61e785d7137227d41bf84970aab3df47d3829f13b50ba60d592f7230a0ba4166839707e215524fac429019a06ac03192f7230a020c06f913902d9276e4e78a3b1f49273e7ce85331f4926e621483ba89d713ac5ba918492c3167423341bf8a7606fa4a1c37b14a122b62a988ac925b127c23288bf215e26fc62090a8923707ec50c87b5177d23a68f08a42917b199c61148998df2211e52183d91435210618f88298cce307a405c00f16bd20060ca852514611fbe24f8a410b3a3e1c56689bf0dfe152a3d0c88111820e4a369c34703a21dd41bd87a1137e1b4c2cd8e20822714ec19681128fdb002c12847c9870a1f223d4c667231d1e9e5158e208f4338447c4859b19bd00960128a2c8f0f129415090828eff198c129c763182d009625282a1004a20ec12980ae8ef32d5c4744027894a0a7c1918573117620a401384308ed312941508a3a83cf00340f3469d8d3a35423acc31f0d670a5c9734027804e02ba34ec00f1cf11a268b089468cf31da462846238a6603d22f5c7bb146d0c7633381af068627142eb821125ea27a4168831d072e0bfa2ebc1af068606ac5958a2486ff198c652822103a21d9c3b1837e8b9f194444645c98a762b822dbc4a5199916a625287ec8b4f4a147d24593987e075c19a92768b23476488f4589800622320adc15b14b916062cf911e8aeb167c942454b9f9a0e147a244b1866e12c22a1d13f2309150637a8250898b2d24510447d8e023cf476c8e15168e12941528f8b1b0228341bd858f221505363808553029a141a21bca830356396c21b44538542244221fc59b0f7a45d43d487c8886f17042f4816c8777007c06643b3805a34a21c9d1dd09460a848ab8b6686c72e6459b829f1c7d09be34e8f9e84af166c93641c58b361e820c6c807100600044638885103a029a0bfc05b005a461447180c10366481a0a0c17f1156084c0e2413380a617942f48a1c81771a7c22a853901761d5a08dcd291f3900b621f8b950059045e4868f9e805b1c0401684270cca114c5bc854b072618f408b805d010a27cc099811b177205041dd413381da046a08bc11b005a1c04099866516f2149408b8427177240347528d7304ae3784555831f110a0c1c82b837b128d046e0998d8e822f00b4380866516f20e4c1378453026603b422a811b15fa045c5518fe3031a10dc519901c831b1c049438363076606341cb85430d0d10de01687010cca2de409980ed15460e4c29c84970b6e4a0a20dcd831e4a2b1475d42579b563c4a0a0c54b005a109c9588bb90e0219cc15c8257098a) (q (ReplayFast.packedGroup 6 0x130c76c457196ca3f322afc5371cf23544562831f128232b428787c88987109c06685d7068606ac52d8aca82d705f40b5855f0986385c7dd8f8f0e0a3cfc15083850f061aa45db87bb1dba49047dc44c382fa05ac23b858b098605f22afc16b1f3605f4203800b08ee130e60090d318023e940be8ed90a6e130c37a889d1281130e3398ed90a6e32b418f84c288ef19cc1a18a5314aa1d047b482fe82d705f40b58c0102fe3eec7c78fb90e0a3cfc1c287bd0f064a6414b8a531db905fe60086731b9e27c45cd84bb00be19448e08cad0af60d0c2b8855f08ee1764305860908e505ae0208f9a8107282407a40419802016c21380cd0ce627c45cd84bb0ca247040bf8cad0af601041a1855f0b6a06cc0b5808302dd19f62cd83850dca221442b90f102ae299c07e8b0c8bd30c5461f849104fe46da2dbc2e505a6486c7b48c308a870dec51f44c185721f6c32885948877167488f43398ce206ac1a78c9d06722fba1efc02d1f310d7e016817c864f003c0bc80cb21e62b7c03a42bd8d2a12ec5cf844523d909062f485c082fb03447cc41538a86284a068cfa10063009401880d11b36015c49340d182fa0344018808f004a054c12082bd0e0a3e9c5758ca90ff237c215ec153240a127c7d387010f560c7c1bb864b0a422bac6548df10982202c1af8719154614943a483410bee183c3ee4241804a023c01880d102fa054c215814d1f4e090438285a115d632a49478aa28483002c8da4153a40a09047d382bd0e0a2cec29285f702a637c429d8aa2857b002c21591b484831c041a18fa707fe1eac7d682bd0e0905f6012808f0062002c21588151f3503460188025011e10ac53a4031811e009406883df0e0a00c44598af913e6385c2db8f8111ca19f2018c08f004a03444f98af900620c7c380834308761fdc70b8b8d1f0103460be80d10482023a15eca310a4a2cea120c701087503460be83271f4e1fbc22e82410d32009404787010f560d041cf92a701a21482120c025011e1c043ed83770c960e7c953805d085610b491286c7081a104498282bd0f8a4a8c12085f50b2e02242d980c5099232c46314327804a05f40478fa7064e1fbe38285aba1c601aa193c05d08560024380839f0a4206ac9538a8302da16ac94583c90922454a0bec17d1f35034618a8491236e0c9c06845eb881e17aa0bec02517c6363c04780251b020dec506858f1f4e05f451f43db8cce0f6a3edc2b906ee1eac29091b70c960cf419392d08b6f27cc57c85b70742497452b87da898301841cf8521254e13023edcfb914463b72243c4870fb50f661ec925a8877127c22e843b07b30f6452145eb883a0cd423c45d3835e199c34a8065246e112c106458d84021c242f5886e854b2c9c856408f9f4200947ce808f1f360a9470a858d190625847d389fd1e7916361528e151f363b642c68fa7242a166c7d2897d23ba08b429288bf1efa442456d819524610a967cd849f13e63e9c64192150b363b647d286fb068e07443d5837b0e0a1fbc59d408f9f3a0094214869515f23e9c0478ed90ba60a9470a84a513de167c0408f3d2306276a2e9c0250d2a01947be85d317c63e922e9c32d0d86169e4908622854b1a542e982b914f63e942ca849722463cf2047c02515f23e9c0478e15094a169c7be82a517c6276a2d3caf91f4e1a54600914913b6002c14b85950b4d023e0128af900ca10a4004800b011e2f8c2d3cfa71f3a3cf42cf85a6811f10a403280090d2a0e7c95b81ab02da0e4404792668b1b2be44fe8705025e0c7c4f9858d10220d1c76e8e051daa36642d648118b6e204452085ad1f0e366470f48119c2e3e0451c8fb88b1b2be44fe87050742497452b858c901714ec1968b2714bd1fbe5d191448fdb2d7c38247c98dea3f2a3d4c6f506ed1bf624f880a8d8b198c34245cf8d2a0194206841905a6478a2dbc49f094a385a2c6cee71a223b7223ec49f16bd10ee20a8a1b093e385a1e7c49f14890d2624f8a9a86470c8c72288bb249100960128fa0812331dc28c813b0a8a163203ec42b0cee024421d4025804a011a021c5190d8900960128043069201f41e7849f021a1c1437e8aef1db23df470a82a111be45741bd832107fe22d41a28cdd1f490f3e1a4807d008600941e78e151efa1c0449691e114550f3e70a82a1093e3b647d385b718023e9203ec043004a01f437e8aef0f522bac3e4407d885a010c22e834905aa127c012847d059e1c045ea92050fae0f3c2e782a100fa2f0448d8f86879f1c047c483cf0f4f478449645cf9c3e173c7084349808600941a487a708564a8c49387c9893e23a450d47a788561e9c36988b28f4f1e9c7d38f7d053e24b42e7858f1f4a198c2fb92190a4a21fc523877704991e9e21586d30e0e127c76c8a231f491b4e00590c5217d195e33386568693009421583490016002402989268c3f1ef42d087c88b9f127c14f89368b6f14ec51d4563832e1294150861f0869131693491fb0bed12de2dd85050a0e15e42b18613114511f645e802488e310ac0c18504889b4534058443b80be10ac2dd81ab15e2060c63641618cce2312048c42b0b7602440b04043804a3e6c0218ed90e0210ec0058dcf1c2a0a842268f7d08fa28ac2dd91ce889b373c70a84a51802101c7d28f3d089a337221dcf9b1db210ec25b8c011f4a131400185c308e2) (ReplayFast.packedGroup 6 0x310a05bc0b7048e08c66cf822f8a5a06ca013cb3100b606ac19c834f12e6009c64e822f19f6155c06084c910c2137c2e0871504dd00f602d85d7068600f406692d90caa19241d540b7848e0af460084750ac2300429684750366016c05b8c9104661d5c14b831f0666148c30489270c1634ac98b859b122211146fe40b78a5a11d40d9809f016e34ac29a93170fee1ffc2cd90bd21de42b491a8ecd0a1e42820d9c46b0abe192205bc05b013e11d429686670b6e0a5c1618f091222191c18f8cad041e1954118800903ae007c1c6818905fe05cc0b683c7036602dc04e85e50b81191e29a8cc31bae17a423c8a890cba2fda2f4c3330a4617a40eb45b79802199c973820d13120c7c291833d0a02326c2db90690bd306240b9816d0b1e06541da45b78bd2191c14b85b70a6a24443548dec8c8f199c97389890a4641a429a86468d5337ac68e8b691b59191e222841a8c1724446eb460981ba006442d45e99b0a3c9c75e812b0a6a2b022e2c0dd003201222dbc9111b71091e04782c723ea091c648858b9cde0c7c6a683431dbe2b14600853b1f7d15c629a8a8a848f023c8fa834318020cf418f866d058e26242968c910a46140404f805b1f4a091c68384451dc910de4e58436857b300415e456b84da339a27ccf1b20f241dc5ec8f6c857b373c01f82bd097b4a5c0be44379d56404c6f38f6b20ea05e42b542bd9b9e00fc0688d2908520af421b92a31b9e00fc21480d109f2298221bcdcf003e324414b803f086e0342243c3850d110af633384bd1b9e00fc02f81af068627143ab8cad1fd2007c328848718a2465c15e456b8b3e226a25ecdcf007e12f40be84290a5a4a4c235c667177611ac2afc33d0666140225ecdcf007e034425e8d288a5b199c62945018a46471a25ecdcf007e034453084751b9e00fc0688429097a4a8c27cc6671802196c6c786991ada3a7c82c8f0d0a662eec2b5846a897b199c6e7801f19221d5c97982c30666148c8e3869888ef2ef4342447586861d5c2eb403f8cda00fa013c027067100fe02f84bf058e00fc0c0416382c611d222bc64108ae039438b8050886f196c02389111bb5107e3d6868487870c6c39143b58a6a209201fc0c3007e08321a5c175140e05ba13dc27b0b890af657f845a84f7017c31a84bd228109be0d5805b15060f0c0b74131a34649a205dcbcd040100c6355803107be02ea08bc1950b1e09ea05dcf9d0d5605f405d8131022d05ae34983b4822f02ec355817d084e05ac15e8705022e09bc70a834b23ce2532137c09f16be128c70a41179f36162c05d86950d5605ac0be8f3d0482201c46e92df14ce14b205dcf9d1f161aac0be8117053e107c05d8f9b0a72125c13741178d5605f405d8b2f1ef902ee7c586ab0176045c04f84da822f045c20f86ab017605f47cd809f1efa3014382859d24d9045e20f8f9b1f1611dc7be809f083e1aac05d817d0ce6463c21b84f90946200c57188070ff6221438288c706420e4c08b80551b8511de35580bb083e3e6c23b86ab02fa02ec37f8673231e43ec2808f670a970c5434c44f99c3e022c70c44779f0e28a47c244458a6e2ca44068bd6886f3b747738ed714523b8220fc6ab0176061c7be86ab02fa02ec34883b58dfe0ed2040c42701010af60b580bb02fa0af43828f9b0cca2b2454881c5813e201a041c537010629720b5c0bb02fa01840b581f7038a107c7cd8fa70b3610dc49386af013d10de95c8e14883f0e7c95b85b70801071605d82ab02d607dc030839f02fa109c06681c5086e3e6c7d3841f003e1a647e9854b1db1107e1cf8699077a1bd493d83150f564a9c24883510362454a1dec39f0df63f1c3d592a7068217a2155c64b0c9a0dda0e2c39f15ae1934501416b817605f47be8427236a002c7d3816b04ae3e6a0b5c16b0ce6107c34a8f4d256e108c15586470e2630c41c88cd482d701841cf834314a62b2c15b8a5881773e740b580bb038a0ef47cb8e130b36128c48b8a42877b3df47d3859b1c2a128c9478e4514861bec55141c5808e02ec0b582cf1f4e3df47cd858b12860712120c6f51079071614f817d04a2201c517864d0dea237444e851f09f21ddc11a8bc282d702ec0be816b038a3e2c3828fa71efa1b9488b83bc838b05ac05d8f8b1f4e3df47cd858b161a3cf20b5cf8b02d605f421380cd001602ec0e28477048211142a5cbc71f4911162cd844488ef19bc37d8b6504a23e22222cbd71f0d09067c48cff1f99071676c817d084e02ec0b58f7d08ba0334005829f00e206ac02d8a8302da1114120416b808e05f405d81c502d611dc37d8427019a002c1288f7c88ef3df46c782e98a6e2b820b5ced902fa02ec7cd84bb02d5071621380cd00163eec7c484bb053e05ac774929512863f320b5c9f505d102ee0be816b0176300423b81c51f2e384c7ca8ed7094614dc53f41c598023e9423b8673038a14dc7d3843f170e0dec18f82ff23d23da452a41c59c0a3ba415081c4817705ac2af8f8b02fa15c422e87051e7e19cc6008ac910b202ec2a58e7721e637241ea9146817714dc47c90ef0b6a39e454980bb1aa116d61c292988ae31c1460085711dd23b9c1c2843e8ae319cc56491170686294c65682970dea2e94296455f82d605f43398c01084e033400585b50ae2109c066800b0ce62d9421380cd001619cc05d855e8b6b))) (q (ReplayFast.packedGroup 6 0x962020c05d05720d0c8e28a77040a192c1b78862807704ac08840278076009c576904b006234a401dc02715da00ec02080a30e0a020c4cf8c010ce6037c2ce808f070a32ec564826d10b2445c0ac8ba5032a0a5c529810f087e39546d8853700a6258c54d410fa5021e5206fcebb1d6e3af43de859f0f0616d414b8a531ca1020e013804101461c143398aed0076043c041859d01bd020e6009019203a407c32e901b0dea32b418f834301063bf2087c0170e0a2bb43398bd1002e3004823859f021e3c245eb9044821f0e142cf8c010ce6294c1a18bf3052e0ac423c8ba51106197449d908d147e4222051c0270076043c21380cd008219cc64480a3011d043e013803b15da043c21380cd0016095c0bf867303522cbc6ba41a998024194677831f13861a820bfc4c30cba0ce2087cb2f0082043c8238a99035205fc55441a98082300429681b318bd05fe339853716d20c7c4e18e3a821f130c339865d1e461bd46568333067a111206fc01724d9028e2cd83d4811f196c7634041808205fa01dc02700622bb47d040279802009c818803b004e00f66e08f8c8077009c15e803b007a0b1c8fa808f0e0a2f7c1a180a31d623acc7548e4f0a6e037a051d1f5067a0d0c382831f058e40ec2b580a31e0e037c29b903881bf0e1424988c91536214c46b86a7092e06540638053086d028e8368f171bca33bc6178d76811f00f48fa866d058e262415e80270076023c74c91f5067a016c54b866d058e262400b80a30b36197406f907b0a020bcc10b80c281bf47d419e805b0cda0b1c4c480df0a6e29fc24b865b19da030c28b89d10a0241ca06fd1f5067a0d0c33682c713123c746308500811f0cf41a1831f1d6641fc78f8cef0cba35ec83e92f30a0100f615e80270076023c01e870517be0e1406f8ead1d6216d45db8e4f052e0d0c97340df802e037c1a184f9207216d478340df870a40e481a86b3176d00f604782bd004e00ec01e80df1d5a3ac47548e4f0a6e166c5c39175063e0dec32e83070dea3aba06fc0170146197406f8273045e41ea06fc22f1a29028e32e822f20d5023e15e802700763acc83f8017011e2f7c32e907d17ae271478f408f8cba08bc83e403b9f6239ac0be82c723ea0c7c1a18edb19de32446a44027980200ec802803b1a52009a036c49f0c3d009e15e8027011e3d0479f8e6f1f820b1c8fa838501460d0c19e8c2f00d9028e047858b23e901b688f8dc68077009c15e803b0e0a01b44a8900301be4032036c2bd004e00ec382806d06aa028c2ce810f23ea0c7c0d48d631d2a15c41a18f028353043c8fa831f0cda0b1c355859d014207dc29988f911aa173439a8733068615846618bc5157e0f942bb83650552224c3868886821f037c6b19027002211f206fca41016f127c80440a3a03a407c7ac90850ae900ee15e802706aa01b401d82c70e0a32448fa8343152e0cf418f866d058e330c05b859d0ac2084c18f80df021e06a429a83e3002e15ac05180531b7906a61c2859d1536232447c8bc50aca214c46b81a90d4e33f2087cd971d9e15c479c40df8b3a0c7c355853314822ffc47c8bc5157e125c24e88d511ae173444087350e6619743dd87e307ca15dc1b2832b0ec227dc4928931075244bc54687c705ae20ca05bc0b7083614d479240b7a10a02dc2cf93171e1100ee15e802700da00ec06f87050b3a043c83282111d96005c2b589551bf23cc495183430c9e19546564211893e1e8c8be410f8a66290447c849f11ae220482f87a31749037e7ac80df21223aec2cf80170ad6197498b8ded211a3c9495183430c91037e823859f070a2bec554403b81be1c1405081f7021e084401d8d931906197469e89c51b2900ee2ce801116be1fdc4aa81a5093e10bc40c803b1e6108468518d970dfa3b3a087c59d0a66290447c849f11ae14c444085a30cba196c08783850aca2e94419877d02ae1efc13582650bc20a9a087c1c71d99037e7ac908518b615d46c28ebd016e342418f908f0dea199c65640b78a66361475e8d090a562714847406d804e0af40478f3f058e47d41a18c91013e4c5c9428ee6804f02dc80280df12a201b415e8027016e245c1a74027a582009a036c0b701be245c12382bd007a08c44a8806d021d037e600821123ea0c7c163805b013e02dc15e85d701be408c1378efe81bf47d419e831f0cda0b1c4c48a9700b60eac23584750b360ed40ca8ced017e26f406f85e888eb14d419e831f1d2e35942458445205511ae29a833d063e3a346af848b2036111629685008757175c77d4211816e401415e8211004e027c05b834f9df601b603690028423027c05b82bd0bae158410890172046408474790251ac23bfc29d87bd16d21d645234211821e0844036d24700da40a2108c10f0a6a406480e901f1d1a357c3de8b6902560c7c3338cc3042232b456182c30fb1043e77e8f031e0a485478040b7816e0b1c6488c01013e02dc123810f0bae016c78591f5063e0b1c32d909504df14ec5118c111651043e05b91f5013e2a5c109831f058e091c15e826f069e14d43fb8b29217a06540878cec869f175c02d834f0b36028c726426f813e47d42eb866d058e26241378a968147290c0e38497085e14cc0618d3d0192028a1a7c5d71e7234fc72c8d09067308bc79b426f9e1214d418f805b083611145948523032a) (q (ReplayFast.packedGroup 6 0xb4416b908b094a2e143b98b8285a3424495c90a28567065c083802d085605dc00a801700223b3c12284a10b422df46248b7e848b360c8f38dec845b1c04349812f0d820e8472f89c120ba411438d920483cb06a402c81e51a6e1a5480641e58352403402c842b141a3604032858f06f6196c7b98a730f0106a60bf8059005a14ec116845d094223dc16a88b7224e0a8c3eb82b3035e00b4083853b12fa163c262881724d21f5c38081a9076a005c0f28e93094214ec08387bd054a09145e4810912562aea0d7c7010f5606bc4be42b38a76041c016924f0e0a065c4708b8516fa0c7c3948c4923b62e049348719161d0a8e01682d50a76041c215810d21f61c9c38287eb032e23845c28b7d063e1ca48ed83ff17022c3c38c86670f1a49a2122c4a50f7a2e12116c65b207e016438083db200d08ae01685b914d62d2c34891e5098a4bf42bc86310c6a430a107c66d0e0210ac41f41d38e020d920d7c58f0bee47542cb418f8792075c3d2928a82ff08c402c41118a6e1fdc47987fe81171a542ca85970e260a8a040c6950f510166694805901020444716808b1c6e08b4703853502fe38cc0c78e390b36071c700417f845a381c29a8c83069238e46028e0a811738b4654817f1c66022c71c859b262e381c1a1860705c211e4639408b82fe38cc122808a82ff127c90a8a411c72382c4fe808b9c4e022c71841119802020402c817f0222118c0d78aa31a0a11320d7c4a1002e14d453f8ea682e30e14168411182fe020402c81110cda1a2c8c789e708c61284551816b9de243fc45b858f0b3a247c0e98704822b128433684671b42163c0ca817102ea0f2402a82b3217d04460bf80590102083c0b58111022a283c0d78704822b3c4c1f28f0882230204107816b085a016416a817f002a041c2b083390e0a0c941d1891d21f60c7c199834f0942119c47b8da10b1e22dc0ca8171224e05d41e4811500aa075c09490bf1bc208ac0278110869f421482087af094a269c5344339820e0ce44b087872005083e0408059074227f452b870513ce06be1a7846282ff020402c817f035e083c2258f130686181c170865d08f24182225c44b0686181c17084790d42341471d444b9e2a3414784420f8a6a496c231420b85761a3c2ca41af810201640bf820b010606bc10790411a0a417a107c343094a16a445a89c525ce240c14b8a150d41082e29a810e8107020c78a417f82fe19b48c789e70416496c822420b8fee42f4778846282ff05fc0b5810e82ff0e8452b89e7021f496c20a904080b334a464080590a7a0164881820f068a1bec33880651e9a1a5460b930b060e0dcc609844b04150166040810f02fe0c7434680171546002c214884b124e3a9c02c91e7080e1b0c48b88e7110a078c419417f821e02040bf845e88d335bc3b48d7488bf005c0058aa31d423a9c25284072246239a087c10f08a719b4346842908d10c7633684291b4d06be4e289de821f020408787570686117a087c081021e06bc7508ea71d4a12948918533147639843b482971d120e7c20041af8102043c0d78453063a117e4f3841514c1114e229865d0a66279c4e2906088a710540e3905f0b3e3d7a0d7c0650d2a06bc1c9c9e7114905ae29989e7201a05ac82e433b84da024a0b5c2a1094a295c1bd917110022942040c081002e05ac74c42d18a6e2f3a0b5c081165e212a040cc81252e34a4040816b0d7a095c2d8420f868a1bec97d84d725ce27a416883f907d6114c852408181024a5a0d7c0651e9a199c1a185d3035e0e4c107408182d6020419d444d8d42271478a433b9a521af412b8462810305ac040844d1a51020633986fb01020d1426b92fb0d2a47a452a89e90e820cec229ca35060111362298047089a2a044e28698889b117c226905c88bf201c49185370d7a298434c82a1145e03d437a8a1e88a719cc213869508d10e4e6098a5882d705fc0b5818f1672091481790392002022c8194245a1f61a2c15d83a1224a4964614416b82fe05ac81790352062128c5af845f0fee200c40387052002442444288c705420e4c48880551ba905ae3338b2f02d6463c54082450ff6196c8298ae308a61c146ed805507c505ae0b58dd288bf40bc4fe87ec889b289c82b4445a24614cc24b882e887f340461c443789022d1220dd0ff15450f9677888b503c6011c8088a6087c70c843d043d98942243215cc06505710ed625083d887571d8c379871d191e4bc2134c2691d850ea62508a4486cb10a433688d0869f128454d4339a082412c4b08f0e85af128451e42bd8b4243ca0bbc807117623dc20a908a80eb163c000881d0fee442406581e70156117c0ca807502ee05c215cc68f02f70aec8928fb702f6276413042a98b1e2b1a122cd69208240fc12282a11919029e6e180a71f3d069e06581e7049202ac13381a6854f1fec19092b90946163c2264031806239ca139c5a10ad5099600a8db6848f00546f14231805a4a5a0d4d029205a3a5c0d48f04845f127c61b4217835605b2108c42b0de6195a106c66d1b49081603e84b68353005c833417f8cce2c0a088cbad0419009e34c80270a5a02ca087cb890d31037e0188fa081474a5c7cc403f807e373a047cc831bb9020e7848f0f242a3c4a013c0270083199c02084c100ba0ae453b92d113120cf4635844b03ae19441c58305078e) (ReplayFast.packedGroup 6 0x1bdc345829b0f2207d21d2cfd120910e26888911716310de681b835f8cb240ca1a7c68321f21a1a15dc2bb1c850ae615c90128693424c32c909686731a1c1bc80508647017486442e185c237bc557431d852e2fb2171c303258a0c12170c59b214d0b7e1bd894a85a3459414182370be90aee32c8e488573196480a42b3801a0b7201cc69300710a8e320867883431bbc0d0426b8c8213aa123c02d098909160298a1c845b1ec42a8422b848e3e9a107ca611f41082e00786ac83cb00b497e41d38dde12c2099c0190265071631e85e6835f185439d4027804e01620d4c05718f104561bd89fe821f1bcc08a40a78d1a440201bce15021e3e7402c8f7d006e3e6405380de81b343a46f780d882ff111c06a40a7814e055e34c86f50bdd029e2138699128a03bc34c810f014e3eec7c7829d02fe1c1479f8b41070a28bc442885721e2055c53380fd1cd905fe0778f8f053a03bc37a8fb51cda30846e280550d5e05fc6a540a7814e1c1433581a9122e3e9c5aa8b408353200c4428fa716823e2a053c1a9129a200c40387fb110a231c40f80a683530154357809f0cd62d947d340a7814e3e2a0d1c3a3115d063e55e88dd13b905ae8df846c806f043c01b8f9c82531a34092c661177500de01b80591ef900de34c810f024a063c01b80d10d1612847d2853302d500de01b810f0d3204940c780d10d320164023829d025100de068810f0d3204940c780370f9625f42928b10831f063c0d486f5034506a6068868f094211747d290ff0f523cfa0c7c6ef031e068e7d384a10b3639147c5418f81a21a3c33486ef094211743b1818f06ee3cfc23390fd247a3ba20c7c0d10cd212842cd8a7f08ce149490e8ed88253198437887cb0ec61c243a584970bb5049634c8f9b01a202b633084291ded02ae330868f0e9900e61d088ae806f163c2ce83a50ee100d6292831f000205143fd8321019600d42178039006e07e40948125015500d618f800d0002051406581e7015a07e40ca8d13006905fe555857282ef10ac34681718df23f0a087c02d1f3212e4068810f0293011c347811588564402088c68f2201043e1af8059005a3e64380842b0cc2043c4688f9a821f3df4086c4a10e020c8a057c68d1a6d016602c8e1500b202bc7ce810d00b20f7a086cc01015e01647ce80d10cda308c3808fa5021a3cf408783651f35043e76c8fa50a7603444be85a11b4a3e9a086c0d10cda308c76c853b0e020d947cd88f712fa22d42c788c10a0a3e7c28483d91b8639a4882926f1a8d02be60080ae81630b840eb40af80b2385402c8fa501620164057810d021e1c1468c8f9a821f19b4087868b07461bfc87d918f064a2474953831f1db23e6c08a8110821f3e9c6828f9a821b02bc02c810d1f4e3e6c7cc859b165e027c936410d8162016459c8f98815f02c402c810f015e043416f8ed8821b351c76c83430c0e0b8423c8fa31a1239a2057c10f0a660434058868d0852052415c80af00c629a44468927100d02be2998059015e3cf40b88fa6815f3cec21f80ae8293043c299810d01621a3402c814902ee018c0e2888c82ef3e2c0bb869d02e23cf20bbcbd71e7a167c7d34149857202c2087c059016203bc7cc410d863a02c602c80de815f43647cb405999020164057810d068a0ffc058839705c211e434c40b180b204341a283ff015e02c4121879f0cda1c04625874b0ec61a62086c059015e04340bf810f002e00546d491051095043e38083650e020ed4231410d80b202bc086866d18462a02086c059016202bc0bf81d30e0a0834086853b021d0436336810c821f41941159044821b065c60f831f237a128423140fb8f3a17da058c0af0162374402340b1815e02c4105804681630164057866d184602c408680fb1df619b46118701005a0aec347810f1892470c3ae8b930c1e1662087c02d0bee31d4262410d816202bc0bf80590e0203ec382810d0a4a14ec8e185f70eba163c5c9860f0b32407449e89d4821b083c801925b12fa005c2d08e9681f702bc0e980588163016410680af80b202bc45e8a80815f016438381a9031e05fc02c80af0a4a14ec2fb858f20ba14ec25282a1208a2db40f192b8815f063c0d4805902ee04340a4817f015e41740878015002237748828468815f129415093191152294445a83211102240c05880af0f9e2b4c35c81a304d603ec1c487690eee435482240fb89ba0b8c07d889e82ef06a40c7817f00b21c140bb85250a7617dc2c781af211607944ea41af832e12941508a11172e421a0bbc17f03521c140c7856302ee06ba115c4a1070a2fd20d7d04120be16844be417782fe063c0d487050ac606bc0bb81e5802e3b2a0d7c17f031e06a4382856300b2410425088f723760a8a0d4c18f020e05fc02c802d0352018c2dd85f7098a149440b817506f6294453041a9831e05fc02c81a90a763d8c82e853b15462ec20d4c1a914c212941509319116a0c84440915d15a63dcc3b48f748353041c115418f80b21c1c0bf805903520794116900d020e1c041cf87ab0a420184953833d0d7e06bc29285f70b662ab40c7816c835f06bc822422d80b200b40f282d5035205fc9278705201a065c215822d0fae0acc29291c30bee163c1688015002e00447678245094245145c2837b0ee60f843da8b8285a31f5c0cb88070f02231c1bd83e10f6a))))) (q (q (q (ReplayFast.packedGroup 6 0x416016835e806703fc01980f58d820c5c210403381fe00cc35281c4806703fc01980f503363a8c6968da911b6040207ac03301ea03fa080c70100460f5c18b8003063e0f8414081ff072a084c928827d18fa0ee207ac42b0e0204440cd80f500ca36042248be302020a041ca8de11bbe346c6f18ddd037e49446db827d0b2503d60cd8be908561c0408888070fee1ffc45d88c7124620dc15c9043208e375c8208d6907ae041418f852518f603d478484f920890ae63ff88370ff614c421587010222121c0828525143623dc85684970a5e0ae41bd82bc890f378c0358ddc806703fc3818033038b1c040168ff508423254189830f03ae0e541ff8ad7067e0d042c28c490b5100ce07f803303891086215870102222dec4e041c5838a196474f41c5833611b414781019b0228341bd8d0280671c0c07f8aa7038a066c5f4870302f2179c6608b49100e1fdc41b885510e622ec08285251436496c856849708420ae415e837b02020ffc18f843903fe46bc01986611add108621589f30d9a38ca15cce3920be0b043478420838b066c23640ff81fe3d4c07f84870d4a00b415c819b01fe14742438dcd0b723a2207fc48701fe1a9489440ff81fe121c016819b0ac637540e2903b005a066c2b187010bc1117e1289034838b006c1c281c5205e373c56e8e2a838b3a640bc85a1186a226a07fc4870d4a10ac07f85730bb2117c75c86cd0389117e352801b08561b3422f8ec88bb3066c35285650e0210ac12885b90bb515ce352819b0e02006c2b945b99fea08f406b83090bd115ce8318ddf1d460e145a4911f0ae6168471a8dcf20850716380842b0b721a448f280fb109e07143c740ff890e17642f7801b03361c042158ff5047a035c366830904c617d407f85dc8beb2c546ee45ef8036066c380842b0d9a17d40098ea11442117c45c85ef1d3517d621586cd03361c046ee8a2108be22e46eb85ef981e479456a8525263117662ec84868bd3098c07f45d98bb2066c7fa823d01ae0c2413185e901fe024c75340ff82f233042f387fb106e111c40f909f01fd17a60498de28bb3066c32c890e890f17647a985d9005a121c80045e79982244c41b85250209121e2ec848703362fa421586cd1b9a3a248048cc1106e22cc08290030a4a303c20a8e268bc310ac12886cd2069176e3668df68bb31764243819b17d210ac366870104a2176c82d45dd84a23a822ecc48703362fa42ec410582f2470c2fb85090b1e041436e911e8203040438780fe8bb31c04128842b0d9a0662243c48703362fa440188730c8a0f5c18b831f07c207fc1f483a704260f041d84591853e0f5c18b831f07c242a41bd90c0890f121c0cd8be90b22176c7b04591a162121e0cd8be9090e16442ed8ea288b33a6c22c8e9e8b231764001848703362fa42ed819b17d21ffc41b8803110a377c831859102f20e145d2883316820c24447829704c638d40ca8ab303dd176e401887307ae0c5c18f83e103fe0dec1098cd704c607ba243c19b090e066c5f487fb0a621c0412887030856196422084b120a6029c1c282bd089d17660cd802d08de0c242ec90011ea62fa43808dcd1d1235746608b4902f220dc43980ff020a142493491c30b1e149488f8913176a00cc88645d9804644a4237830903361764243cd2d1d4e36a42438e9e8bb3066c0118be90ffe20dc2ec85919bbe418c87383850b2117660cd8be90ff614c4011819b0bb2373c22084b10cb2077481f45d98e02175e40185730385174e02a801d073e0a048fe87ab258611f41f881d6833700740cd80571d15066e0cd801d004619122ccc6610ea21a1c374845a833700740cd85988b870fac2b8441f8c96107a2dbc701068215aa2c5c58b173104c697181308b33007401680230b320de40e1810d089d082e74c8f070416359a2dac02d06f116c62d4802d189216122d4d2690e6e091a2ccc053003a3a2a2c5c29f1bfd15ee01692f88ae3075c14381648ad70e5c18345659bbe004c75145639baa004c74c455f803608f45fd80d68aa33a740098dd88a3b24546e644c3803608f406b8ff523e6130c46783710fc9125602d80bf0356216a1e8c00f001a36ba1e1cf2f0bfa3cd2154c151038509ae0018001106a063c28782a882a712fc0c0812d04d6054a151c0ef0976176406183f710f909c682c8b65207d099e82f8b652081085e00186f308e206ac2c7813f13fe2f6c1bd821724ce0f441e1410f8d1a043a0d0c6ef0ec6198c133863b0c820a8c2bd8495034227e423942678a3a07ac64c407780063ebc240890d052e474403b421990062214439829f21d62abc517827104ce197c10c8381151914ae40388dd012a2914285850d093a12644764523a0a22ff483245178006170a282c889005d13e62a984eb8de6068428344dd806a2e7226bccb1199647ba262c0611609130e0f891f3119e01220b8c42b02e1108633086e109821b6c28b84210189130621586f9109d12e614180d68963418c32c905889171284251903488fb09f40f882e704b103ae02e80c7017e139407542998532177223acb3f24e111b632c8dda88d741842fe905a88d31f441ac445f909a22e486b8fa8816f02dc801444d850e07c2225c8731b4510fe14f849f16d910be3cd8ae887cb279c27d435986b21e621efc2c9036e02fa1edd05d208a446c82b43d98f96) (q (ReplayFast.packedGroup 6 0xcc74e806301da018c019855100fe1bd418b8033005e03bc0fd83d724f60fa418f8113074e0f041e283b10e3e084c3328aa50eaa19fc0ff8fab088621c425d8525123e38fc3978e4082270c5c93d837b07ae0c7c37a803303f642dc37a810507ae0c5c93d83e9063e03bc6c48e3f0976044c08a8f290bd6284c6269184822b0f5c18b927b07d20dec0838be70f0a335a089c0ef0ab219bc7948e7f173501be21480a680c700cc74e807f005e00cc037801b19b6084c0318dd880df00cc18b86f500de0f5c93d81fb206235ac717831f06f6044c8278ce31e16045485b904a822b376409681530b1e447c7ad41138dea053c086c251209502565f28b1480df0f440098d1e805f00bc807864520060c5c01990050b363a24011927b00360dec6ae8abd11ba24fc0378094805f00bc086925104260f5c18f80230016450a086c31724f60dec011800b1765040618b927b06f60f5c18f87f700eb335c857826321da4942037c50915ca1df2017c06f00ea00bc74d801d01da35a40078151228e38b2037c075005e01fc0378aa681f70a643be406f803a01bc831859b01f6200c0d2884d0a4a054482d8a871c6903ee037800f01da35c2037c0fb00de12c207dc00f01da242203ac44f005e01fc553807501f503f616e905481f7377c8318565084e03ec00d81511c6a03347b081dd0cfa2164407905a81f7418c2cd8ddf19e233d42b281d91ae20acc50282190a4a416c543866b1c6a0f540a840758baa00cc0378de300ea03b46ba40758a1e063c93f88031e8e42bc44289410cca03ec03a8e3881f71494404890b150e238c1338497053e387435c82010df61cb4832402f80fe04042278aa700d203ec81b8cf519e2418c2cd810d0a1a142c07e8a45100e1fec98b81a5093a12644638f110a6623bc0179061119a0744242837b0d4d03f6086859b003a003c07e8d7100fa08f406b828704c610fc44d905b1ec2044c0e1829d09422db2089c0dd05921252086cc9f012a064424b84a111ae003c71a8881118235c4867802f052e11ec41640fb86be143c07d800f0962143c00e8c9f0cb2125c250849f00fa242406b828720a6070c16490ce820301fc2278aa703b2040481b856519ea33c48318ddf0a560b7447841018a1e196448780fb832212c207ac30f23fd01fe019904d00661964824407d861e08ec0f94075853a2d3c03a406f8a1e0642031d27f215e2c6c0ff40338e02066c019810500de018c1cf852100c2334415587ab254e0c5c98281d704fa11f48db81eb09220bac8ea870b18ee1a12037c701074612ac2de8ae71a16480c037406380c61a9403f40638e02018c0168033020a4bc407a92b300f903d6031802d2002018c016803303361c0407a80fb0b6a0c5c0fd8e2a81f711c40d58bdb027d03d63808033020a066c90192f103ee01fc01183d7062e000c55287c5038901fe016806300fb0d7c016903680df016c03f40638e0200cc082819b005a044c03785bb00c617dc9348c1b25e2480c0b7807d096e03d4080900a80fb16ec93485f71a6e1a340318701005a01f408e83d701f61cac8c684d108e503d63808033020a4bc42dd85f701ea04061eb83170e7e1c7a07ac0330b76018c380819b24d2342c1cb85090bee15e42928d370d1a06f401680fb0e5646342398497086a101c45888b5003620d4481845b003600cc42f92550e02040462886c508721b8c8ed81830612364476491911e5d01be0898033033601bc07a900b07ae1a9418b831f07c2043428e900d201202dc801900f240a0a9451185190a4a3bec2fb816902cd0436019819b022601bc07a810d201501be019806f062e1a9401180f50e02066c0fd8591022a38cc82e8d6f208237747508ce31e1e085c829411580de066c01980f5021b0c5c1f083970d4a0f5c0118701020a00b4215866125e2462495981d70202146437592510d0a09e422d863509c24b2c195406f8336044c07a8701006604142b287011bbe410c82a810d090238d4037847124ce163c08a406f80de16a207ac0f5062e00cc380810525e22a92089c7030e0200cc0cd802d0856044c2dd81bd00c6029c2fb926901f6342c60d85250af21cac8c6839708e6125c268843500fa033426188b5096e116c481925502021a1437186450332060e14f86b6822700cc0cd81af049a1c0c21586210cb20a3c1ed9053021a044c902892d038627842c78182849b06bc381803303361c040fb824d00360a4418781eb05724a1c5c88e8085731984016868718ee1662126c7030c8a1c0c019828f021a17cc0e141af8e0603d63808033020a066c016925510be16dc26081d70d2e08dc37580f519561b1400d8765088e116c270870b0a4a06bc21c843306560c1c45a829706f62204126864485231984380810507c2476c1cb81c5066a04040eb86eb19561a142c39286838b326c1a881ef083a0a42082c31325b904060f5823725ba075a07ac46f061e0c4c380842b0b6e075c11b86eb03e232ac36282790eca1c2c1c3832b0be6274a019c02d006603d47ab40ff84fa08dc92840f581fe03d40198f6501fe1c0421581111ebe42c47b0831702020f84439886f06f622e486b85a3020a3d645068be30b1e28fc7b14105893e48bc856403381fe03d401980ff020a066c0168dd51d3240dc81d831719820f8442a837b21e60af42c78a0d205d) (ReplayFast.packedGroup 6 0xbc414386c50d061d945f482510ff6335c6b7888106f6092487b81830e7a0a6c32980ed092e49140a840ed96be3d7a01dc02f012a019c01787750e4a03b4005802f0dfe094401786ff020a00741d1800322ce065448e8309064a0c7c07f8ea1000a002c135803b078503b60178325066e1bfc082818103ae08dc33181f104c60bc414386830e7a00bc192831f01da068c3298b99019a060a0a8c1511d41060e14f811282a3116c31e87b90f26163c0c7846a81ff363432c8d9080cf1b3407f800502a2019c03e818301ad0256019802f012a05e418b81f700460f5c93d839d003a0e640e285eb03ae08dc01786ff02e505e618b8aa510262d7433181510e221f84288410d8cc205e204ac02f00e6025407f80f50326193c37f8033021a035c1318ff5062600cc2a880f5005e00cc951857106c60e6412e419381ae08f400d815508ee157c46990f901d20ce2039c02f012a03fc019807300161bfc0864073812a00bc07f803317ca01ca0aac23703e20bc423b40ff8dfe1b34002807d073a03fc0aa81d681ff198411b8cab0dd62dc43424095805e060404a80d701ea098c14380ff0986064655a81d083070f641cc86df050e1ac41454095812a00cc01786ff00ce002c0864095805e019c0198095209506061cc834121ed019e33186ff0d9a1a2c3e58007000a054414d807d073a0e6417c81d70b961d2c11b86eb0afa1a1403386d682f31bfc3458675004505ce9288cdb04c645640058ab482b316740ac41678dfe0c941d18b2d0345058e4ad830482ab0e6408a4151800a1b3a090c399067e43da08ac68b08d103fe019855080e72c541a4402f80e600bc065c0ff062e1bd41eb927b072a0e2c0eb91890ed60edc98340bb8902093a056c6310c22064c01a407f873e4832039c073003600bc8a48073005e12e4039802f006601fc7a38ff506120e942278aa7088244a441c8cbf20a901fe64a839f00c2334414080ad0ca2165412f83f7174e47fc0eb4073805e045405d869500ca01fc0a8807317c62a9c22084b1121244a42cf8abd223e063c1bd906122de2b5c0e4827d03da07a4326903705fe03bc090407382a200bc08a80bb00ca0a0403f8be900fa058c14b82af0922201c40187fb154e110425889092252070c46e890b10e6207c29888270196079c2cf8a6702f229740aa832703fa1ad42ff849b0ad2143403983ad07060ca20b1c06505024984200827d1f79040e0818d2c82a300bc08a80bb00ca0a0434a8cd105564adc2ca827d07ee075c5d38c3106d20cd41b6871323de058c2748682822b015c1408283003a17448fe91650ca2174c3e082f303ae0e5496180fd87e20c1a05dc07f17d2113c5538441096224242cd818f01f902b61cf87ab254e3092031d1df018900d61cf806102e500be0a886a5005e309c01a806303ee054428e80ad062e1bd401780332002045402f84bb1f5602ec28493070cfe494466d91590782233c1514115a012389c3658b8e817719948028b5b173500d6019806302a20c5c0b3842d0a3a02b40178e89201e40246ae8115201a14cc0df8efb07ae49ec18f837b0c4602ec57d8921052e167c45c8f53086a125c5098034822b0c5c08a416780c6054e0199004822b045458540ad805e02b40a8c0630c8900d66e690091aba389c5c780350829053e1c48dfe80c700bc6138062820735c46b392eb1ae501d6007890880c700bc031810300460c5c93d837b001603bc37a807504a2059c66b4075862e03bc37a862f1bb9018e0318103062e00bc1eb927b063e0dec05690b71d41018e0818063062e49ec1bd83d7063e23ac03a8de280c7040c031802f0066008c00580ad022a0c5c93d837b07ae0c7c0a7807580ea49fa0a7cdd51bba378414f85330175045600d80030341040e5538103005e04540e181410aca004c23641158036373a081c063005e040c08a8ea7029e054414f8be9100e200c3fd8251145e242c439888506421ad437d838106fa0e14557820106ae0a7c62e8da91a5a380475282e9034d05460778ea0829f2fa40a94115805e040c0318115029e03bc0a8814f100e23740fb90631bc635d471c8c651832079c3328a9e82a303bc0a8905e822b2fa40198115005e040c07781f702a60b3c28f882708820a7c3328c21046a22548728bc282a703bc413815184a219448b54115805e040c5f486fb01de0944413411382a20aea081caa7022a002c031802f0066040c0a9880702d2237437d811282d3094482f4153801600cc29e880711ba044e831903b0a1e148a081c15300c60454005802f022605a4001800b023a201c401829f04a221cc44282490ca22abc100826304260c7c0f783090206143c81b81c920c105a60e8837b001605a2081c00b100e000446e883509ee040c292856e82d31bec1288cd71bba059e13a90528227059c089844113c20a7c1748c2120ad059e37d82510225054e03181150006002c01780330a7a059c0a9868d06f2200c4398807111a11040e184dd1211054e3468153025a06047b785e513c609ea0b3c68d100e200c46e887302ce163c0968393207238ac6878f0682cf27741f29036829f004c0078d24823b35bc82d90351a12417208ac02f1b9e2fa41544113921227841bc877920b503b683883ca80c700bc613806300fe00bc01983170dea0f5c93d831f06f601bc85b909880c7))) (q (ReplayFast.packedGroup 6 0x9245b6887f208e485c820414180f205041368f0f1e123c5414f822f21d5052e00289270a9d051600283ba825f3a846b78ce31e1d04766eb892d1bb9010e07d812f252e001403c811d000a249c02d90ab008603b45404043939a016c37980428283001449380ed1b6d04be002801f00f210ac066811d8e0a04746d484591d4d047603c865b1bb640fc2c19058822b41948228de104e63a92089d0ab0cb62a0474f8ce31ad9040e7538d7519c63c5207dc42b048600147cc8025025200147d2842b01f625147d340fb800a39a47cd842b020601a49518d47013e338c76c810d0e0a1684403824f070a24fc52184d5145e03ec66b410d88564a8c02986f3139a06ac09f854d0a8a0bf40708c54820700147348f9b0856370c49385830e0a0eec379800500b627340768ed9008711c40d585b3008603fe17e80e518a903b61968803089609ba06ac42b014d000604a81d30002017c00281870df210ac06a80ed2546249c60d8177029a4c0407f810184a2417c7af833b1bb903fe02f89cd0b7616dc68584ff071a12bc17e81d708e6039427380c305ce0142076c177000a027c37c8251041d035600280a702f902ee0028243014e0092000c00100f210ac00285fd02f9000600080d5017610ac00292a301da1be407f40ed88564a8c1218025208240d482f8ddd002a09b404987050b6e24442468899052e0dec24b84eb07fe471c071919e817703540008243000a03b401280bb10961be412840f9925a478418640bb800a090c0128d6f002202ec8a140d580021be42158243000a009406a92a301f21eca07fc00501f3249c12840d580021be40028243004a1ecc4258250804b00947cc40bb863e1dfa000c0bb0016000c04a80f90002006400280b704da1af41d582bf0126123427e870506f6342a000c09501aa000207cc00b000a3e6c7cf8bd50002200c00c8885100e1fec6e188c7103e01da06ad1a10aa622b40dc814b03562e4a05dc0bb08564312000c0ed000a027c0e98669085607dc06a865b1ada3c3474f8001028a2eec0bf8c8481ab001404f8669085607dc76c8d471cd200040a28bbb0ec6035407c82b88177001449380b70be61c143fd8881017609b441986bc81773e6c7cf80bb1f4d03b610984f118ee326205bc86b1b850256002869880fb0fc43af4075803a3afc143803b03ea08dc8374073850e05941664033893e0a7c019887f117e09244b8846080ab015406e84c722d9019e3798110807308e418c4033a15e42f421885ed03f900be02988a68027319c6b44005805e001457c802f000a1a440098879006600bc002801302f200e434883171fea23fc03380230006403462c900080cf054c01cc0130072002c0804039807200bc00983171fea1bfc66d81f500fa098c0b1828707320c0418f858b020100e6017810d002719145538039003600142148013028219dc0e140138072006c0028429002646042204039807200bc96a800480732a9c0398039012a01d4033811c812b00bc972800480cf136c017403980ce00ba002c02f000a0e8401c8063862e49ea01cc02f0dfe0014349809507420d6405b806300721f7c9168c4e807300bc00280391601018e0318b00816f0fd409740638d260e8437f809506b21b44614825b061e09f4031409586264b6a031c11503ad00e601c8745025d00160029003012a199401780630066001418b8ff5200a23fc4998bd11ea50256019800500c600bc499810d200a05e48019001201a3d4c05b8a4080c70014322403b803a1132002c005020200bc002810d062e3fd437f800b02e601f40fa823704c6058c14481d70732169418f858a800b00bc03380051fea035c07a831304c600ec0c9864b00c602540908102812b03d406b82631156070c11e86090985018e00280f5005e3fd418980670076064c32586ff012a15c41cc829b07ea43da01dc063000a035c1318191005e3fd418980f50075018e01780051fea0c4c07a8063024215c404a4063805e018c03386631fea0c4c07a823d0dfe07dc04a86090ae20b3c0b5839906821f341fe4095921e19642b240639fea0c4c07a8775007706042b884c2800b113c0898095005e019c00280630016000c00e803b005e048403386ff03ee03fc3328547250e1a04410814f04a2175c061849701d9053e16682eb083a08dc23b40ff8dfe094408e80fe822700bc04a8067000a018c0058003003a00ec3b786ff0bad03fe1348eca807700bc0fb8113089e1bfc07f866504a2201c01d4113873a0c9448e83a322ce0c3c1f9835080c70014017806700fa018c090839d03ae08dc0aa81f10c96098c1438be902072ad437f87f121ed018e227807d000a00bc033809500c6040c0898665100e200c426803b959200ea089cb150191040e6ff814f0fea213446e88c70b3a16b408186651541040e081800f1d31018e01786ff020a059c3298063019a00bc37f8251022503fe37f825101930474750406383ee00bc192835108220fc41f9831f07461bfc6ff814f17d20a7c42688c700aa162c100881b0696098c437858f03e20f8c2328213195e125c24f914700c60324105403b9da6398c6a190cb1eed0016227803b005e019c04a80ff0016001437f87250ffe09448778ea1225232e423540ff8076025403e86630e4a00bc03386ff073a1b3c0c081d7046e4c0c0f882630616) (q (ReplayFast.packedGroup 6 0x240435b86e30d0a084c314408394fe4102036c005217e01b432d80710106085489e8e308107077c693407183be3672036c005217e01e421392b5042a01b4038826d0c52417c04983bb1ebd01c600290bf10623772036c65b000a42fc03c866b01de09c2021c001076600ce000803301de010a019c0330087001406f4033800a00040198f9b000a00dc5438525167239a47d38afd09262d5c6a34033800200b40028f9c800300040028037004b0094015c005190d009668b81de800300040129297005600cc6e7800b10622982019c005085204a434c402b88c634a403c802b00da01c402180830066417482f85330b360f9a041c0790106419482f8de30a6609b48758a4f2159020e2cd808f1bc24174136843e8087010c00280832546431c06e864f2156134c2228497230a1c12041c59b000a249c0414091800a1c12038c02b1a5201e4038809120ca417c9088d748123166c048821505c2417429983e6812335cc90a8d6e811f14cc2cd921507cd01c60368d2900f200ac35e800500f201c42cd8083a50a42aa038c0111a461b4c6b9859b0c9e194c29984d3088a13ec24b8fef11ae284c440829703c60922036cd2900f200ac002856100e2020c047809700da00cc82e832d0201023e03c800501760242038c9e700f2023c03892a301b626cc2cd90651e2a0cb4080809681b70d5409980550b8101c64f3807900e2025c78a859b038e393204bca2d0fee4c5c24b8f7b215e3d1c2cd805b03aa4192038c079000a08ac00a826500e23782047c079011e2a04048d31701b6166c1969064811f01e40028011197a348c6b981e108e900ae2318d290056024404b80530df6023c183831f01ca03740198f0f0202040a072c6fb000a03947878d2b053e127c2c6408f80f20dec04780e50066315c07d40e580f2001405d93170b3605a205dc011197a348c6418d6e8123024404bc079000a0dfa048c6fb01220dec183831f012e36dc8b18f0e812f1bec002809106f60c1c18f80f88123001403c806d0122023e78782531e2901b61158015011e0992015c6fb1a5201e412186690056025c110834703a20efc05d80ed00a601b204bc0530df6025c183831f01ca037432d81011e1a040e29a8a2d02b62ca2080c07903c607845cc81ff052e21cc86788b921ae125c41d84650b363c52072c307063e01e442580db13ca34d204bc37b0cb6039486380971e1a03ee5168845145d025e00280171be2037400c866900f2001429a8ea706f6014c2cd8a7f012e125c060882f02ba1c12072c65b01ca3c34923804281cb00446b6404380f21af2015c6690df601e4121800501ca0d1c01580430ec61d2c3e98479047e32aa072c6fb000a03941bd8307063e2a0407cc535124e255498b8b29022e1c12072c00500f2196c78689270121036e29a87f7262e31ec2cd8d7481234c5c246859b1bc501b606e80fa8057088412186fb03a20efc03c834701760dc433480e4804b00041218005004a01b404880f9000a3e747cc8fa5048600947cd8555000a3e6c29984d3092e00ac76c80db2546431c06e864f230a1114382402b8b36001423a8bd71bd2084c223802b0fd2351a048c00500da00041218025012203e6214868d024a333a048c0051f4a3e6c27a80051f363e747cc8fa50a663e9c2cd81a5000a249a038c0050b36249c5eb406d800a0004121802500da14f402980050486009433486fb1f3a3e647cd807104420d1c0e883bf01f2037408080fb0f961d2c1b9809081f7040405d813901f504061648cb681f70e9c0eb82b5156d03e60e8837b000a3e6c12180250cd203e434587750f96027c3828a2f0c862d7a07cc1d104420efc1a380050486009433486fb01da02ea072c14723360392076d19b19e603962a4874e80e319a437d80051f3a3b6429a8071218e03947d38ccf0302037400c805303a6216c109892f117e03b444b82b5238d03b61c783a3084a1f02072c0dd0032014c53f894f092e11ec867882f0182091454282c91e7a057450540718a6a1bec0028d4701ca3e9c04f87f718f624bc18f81f900e20c1a072c0050a6a036e2cd80d5813e0692048cb2503ad01b60028243004a1bec7cc80011f3a370c0368f9b01220d1c0e8837b01aa1dd4382843b1cd103561bd80051b863e9c734892724fe160c51790bd063a3cf205dc919136e0e9a048c0051db202447d3892712aa4c5c79e858f07461dc2048c59b124e4c5a036c4290175010e11081d100860efc13b4043844207440d583bf2411000604a86f3000210ac07d804300da4a8c0878005013e2e2a036c04301f61bcc102806d0de60392036c6f301aa010e07d9297000a10ac02180fb00da1c14951805308c6001404f8079100e196c40187fb118e221429890590b420e1451e80db174901b62158043254603ec03c806d012203b44e6842b2546014c37985eb035604fc292854d0a8a051c17e89b701c20c7c8c28ad9017d03b6081812f053e17243de8f090f4e291a048cd73208a417410a80f880db10ac02192a301f6043408940438de60014493804308be010c002892701f601e437980910e0a045403682512082417c1398ea080db375c6f1806d1bb90396002892700f20402048c6f301f6010c002892700f210ac02d89cd028a052c076814108e206ac048858f0b660bf408e80e504da461405f8497052e) (ReplayFast.packedGroup 6 0x1c00c80bf0c36132432084df09c2469c55b804a812f10ac06d80070032037486780c107ee0b346229185012d039e0738fe709463fb2073c4a509423fca06cc2cf084e10a416a8e231fb23194245898e80db10ac907851f135d013621e80d11efd00f62158427000e030409386130ab500be2158655084e001c32780dd185e02fc02a861d0c2d005621580db084e001c026815d01fe00bc01e801501ba015449a835100da010c06e80550856036c00382cd08320b940ad406d8caa194c156835d060900560008705084e001c329803700da00541f483f104c2370200ac4270856044c2148bdf06aa0c7c6fd8351130200540cb8e2a802b10ac21384291c123c6478b80d9002a3c6a036c0e7022600dc2148705085601b47858e071e2a3c246f883a880db10ac08984291e8e0d5432a864f00da38bc81e84a1032e25744c0816b209d01b6215811308523d1c1aa84270a6a26cc8df85611302065c71690d500da38ca073c113000210ac2148f471c4e401480184671df500f601780ff02ba000402687050caa0c1c1bd80e7007a0404089842b201e389c8028af71df5040632a830705260c0c003813d18d610442e28c2f19f2056a01ec04d005e039c0ae8001084e00f2073c655060e0a4c0038019072a039a017c02f06221a62017c41d02ba10a4026870508561954181830506d20db4017803702260d540808fb3132e261c0ed898a8203044c32a83b90d3103fe026865502c2040419a80ff0605058632a80070ca605841838305067e058c946825e82c301340b08163804a05720b0c00700320e541c580e783ae039c13f87c082bb10ac06d862a82b7037400c87c0827b195409e8303005f00bc1b583690b8900be1f48019140e075c1e0802e827b037400383bf01fe271c65b81d681ff0dc41b785c481370f240174055800e0fc41f980be809b10ac06d804d00aa10f401b4055800219543298377008d013602a841d009a037400c823f09290156026800701ba02fc0d886550032015418292a703ae06241e3802e80ab013400380dd017e1954329837700320e340ae828d005d013632a865306ee013420e8417051a19540ad842b01b6194c1bb841d05960b3402a80dd254e001c00c809b11ea17c40ae80ff027a17144d1840a809b19540ad865306ee10ac06d8019009a0b2c0eb838d0312282c017404d800e10a400c82e701ce0b94026809b14fa23d20adc3f10ad5036e32780da826f0d842418137080a20120acc0590296070a0aac66702aa11dc175922682a719043b691ca82a32ebc19e82ef03ad053e00d8227040e2ebc1a186e723660c1a0a2c673045227ac0a2852882970c5c114852903de1a8c434927a829338e47198e2d242a38da0a2c63f08ed04ce3778aa516ba4b7448e87b6825f003c2878baa8247232c02c4115822a00b421587010266198c53281231c4600140e1812f0ec62f8c0888c17075613ac65482f523aa165c0a2412382460162099c1c302661a94643414783ae462423c41458e0a04540168e331c56051471c4133826600ac71141458b5638b2099c02d00b22ebc09986670452050623b8139239631dc64b413997223a043b6413380b204bc28983d6825f04b47118001000a31c401b412da3720162094c34307ad038e5d7822701c627ea092c62703dd04761cc838f0445045e26c8058822b00b4715811d1c66045c08a805909b232bc4594117822e38b2091c34523e104761068114822f058408ace230227001403c8036821f009c3368c22821b0dc41ba81f2820701940bd4101881e0cd409c812323f2047a07ccd3701f23dac07d8f7280a31c042248c7725da014207dc53b22e503e60328d810c4a18e2076d26106ba45ba020c04100b10396002818681c7216c92f916911b1036e4ab80268177016c06140a7858215b405384bf025a3dbc50040a780ca12fc09682c10f161e2419582f70185025e20e82e70c11024e0d682d2811f14f423140718c6e482c2b682851f79010e00a80010a7a400a00ac0150066010c94b806d8df6275c22e807909e60d5400287050b3a1c9432e865b04aa1a6474f86bd19d2339400b852b038e1d8c38685270eb626d2021c01500661a3c32d8171209100ce00280258002011a00ac6690df600040028037002a010c01289d70d1e482c160805d0ada0f04254837b00da18dc1ca81d7066e1d9c3a7874b0a4a1eec01984f31f763cfc49c406d89e6001401b866900da12fc6e287051e7e447c73640259f1e10a40124043802a13cc00280370cd21bec000845d00e2014c02189d70c6e482c160856d0e0a0a14254837b072a2ccc0eb83370ece1d3c3a585250f7624e47d34083800a011a038c45d09e6001401b86690df6010c4eb868f24160b0402e856d0e0a0f04254837b166601b424b8bd3118621540ac819500e202fc071829480e3001485f8a4280db1e5c36d4043800a3e2a00ac001002900ce421819c804b029c7c74015800a1bec0a48f9c800300cc01280010066010c00a8a4b1096001432d806d01de35b4364820e80db1994425807904e10056019806d00e200540ef8c8080e3367468b807080db0004019804300da01e4002865b1bb6005457e80830d42150482f4083800200cc021806d0d3e149429c84bb092e2bf404180010066010c036865b1bb614e424b84550cca09b414f90eb10fe)))) (q (q (ReplayFast.packedGroup 6 0x1ac4638aeb100d02a602a8fd9093e01547ec8d9b00ae36cc5ee406d9aae3a0c7a78cc91de5015602a806c814b372c88f8e7c81471bcc28c87210afa140a02ac0550081012e1128667009501b60328d9b00d9022e0458fd68137053c07140998452055204bc0051fb1024e21580da811b005408b408b805a3f6c7e7808d01de1a5404b858f173e163c34a8af91fca167c7a4807f0b2a022c2cb82e50125025e04b8c330c55025e2138665012e3f947c18044812f19945018e23012e2dbc6a98c6f1b9603bc7ef80991fc6108c24b81e7100e0a5c49f85430801026634a84271092011204bcf7d0cca452434a865d0cea1bd47f0408d8cca3f3c0468fcf084e015c004801d0c5502366fa8fd9005a3f6c04b8f4913fa023204bc02d17a23f6a046ceed16c5021601b808501bd022600280a280fb16744a48481104501ce7ee807304ea372c35190d080e73f8c02287bd0dea0f5c18b831f24f60dec125887f1106173449d8731085e1dea036cfdd0cb61d0c7be80cb1fc1015687a80650d2a08a408184d700aa47c4092916e80ab199c1148683243e4884266404ba4421a0a024c3c7077e26ea022c7431fc100f619590b3259d00e65b98fea805f075c13f80ec800f001c8f34015a546001e00c80690042193c329842b01b600540ec80050ba2001c207835304720434900803923fe171402482630112023428f920f06ce0dcc85d89751322266c4b589a5130a26c40e585df07ba0b643f38577043604dc3fe80f30fe60ebc66b8fce800f0054002842b01b6109c32984290c9e00f4036802f0ac225940258e23000e14541fb804505aa186c0694045884e194c214864f134e1b840734007802a001421580db0096388c213803d005e25942b0806d1dd6001c00c897f032e01544d380a9014a264c4ac813b07e22674084896d008a07c4044816d1e91015600a804b084e10a400c80550996494c074885c80ab109c214804b111610ac01e802f0ac2036c00a800512ca25fc0368eeb0caa001c329860d0c3226cc03983e9133a04240a1896c8097109c01e842b01b60054002802f12ca15840368655000e194c214804b05920fe41fb83eb00fa0154306807313650156213803d0856036c00a8005005e25942b08eeb01ba01b402a899d00960fdc4bf810912da0b2403e842922d21322025c0dd00da01540508427007a10ac06d8015000a00bc4b2856100d200848678993017a1aac025402f80da00f4003809701ba026405f81b1005d026604b80dd00da015400a8655084e10a432782c907f201f43a9823d10c20cbc3f4409780da195404b813b01f9025e00a80050856036c711806d007a3bac2138429012e026405c87d305aa026a05cce23084e194c214864f01720b54069d155099502e621386530852193c370809b81ce263a04cc42b0caa109c0038653085218cc3ea814312be026404d83f312f6042c4c992d700e6265204dc42b0caa109c327853f07f902661f683e912f604244c64097884e10ac06d8015000a194c2e8803d1c463f3c03686550c9e0a8404b83e907de1d2c3a9857d0aba31d47ef4097802a001421580db0ca6174401e8eeb00da103432a864f0132025c04d86330faa050c05c81b502d502e631880051c4610a42158fcf05421954003865301a60d6c05c858f00e502e60028e23085610a406c80b906a903664c0897712de065c07b8e5c81a7001c329864f02ea18343708fde817303fc080409b802a001401e842b01b601b42138099012e483c00c876301361f0c43a823d094d0266215851f01321d8c04dc6550c9e1aec3a740998856109c5f040978856036c00a80050ca6174401e8eeb00da3f6c21484270856194c3278fd718ca14d43e986e10db226b4445861309c61f0c17e406d8242005201ec015024201b432980150ba2001421580db084e10a4327802107a600f47118097035a06ec1fb83f307f6026c04c86e101ce263c4d58999134e3f3c39682a11ff9026e71181070856109c32984290c9e495c08c89790dc2159c2be80e7135226ac4cc89690e5204d204bc06d0856109c0698097002a001421580db00da00f432985d10c9e0cfc04d813b0dc2036204dc655060d025e036803d24ae0cfc09340738f3205d45a6403d81ba06dc02a8127007a15fc08f406d800e01b406e807307be005400c82870ae2026c0fa407380da01f40258429084e01b403e886101ba194c00a85d10856036c00c80b900e60154093832f047a1fa2039c653002a174421580db00e501f632980150ba2025a036c427085201b416a842b01b6194c00a85d1059e001471180e7131e1c9408381d9004208f401d8983069a0b6410e8999066221da036c01500da01f4090c23d007501f632a84270ca610a4327834d0fa6298c3a9406d82420054002842b01b6194c2e88655000e10a43278b07027615c41fc83f700fa0d343a98557027a05d45a6876300d904f6215800708520d542e0818b02d9048600a839d024215c209dc653002a174421580db160e170a080c00501b103fe21386530852193c3e589a10dc2183426540d387ea034c093813b1251034e1fd83f5023d0266213800708520064265863d09ca137c3a38098817b10ac213856112ca25644ce82db01a60f74448882a8173109c003842907ee02e405e861b039e2284265404b884e10a416a80dd10c2) (q (ReplayFast.packedGroup 6 0xb1c0118025003a324402940258e0202e2011c20d0005007e001866d18461c1c00f83e10046045401f8a97008604742d84023814204b400f80030cda308c3808707004630241b285b080472ac4001401f90520cf4199831303ae1c1c18b8098803b18f431a85c7048d000e00183ff23b600743338c14803b000c8ed801f062e013400e801f808a01e4019401d8006476c03383170045000e00f801d0006019c011c43d01a1007603c80250007007c001805b000a019c7ec86a3062e3f7c05283e1093e0dec7ee84371b95000e002801f0006007401185171fca3f7c03980a4803b007c02d40038e02001400f80790cc60cdc1a0814d1646017c7f0804f005a08f4616823703ae0c4c08283e10d9e02d402a8003003a1d245598525022a1964036402d805a1a1c341834f18ee13b406b845a80bf1c0403c831702660f8404e83a6809f1be421c87650e15007e03c802d117a1c1c19e833301ca016429681d700d60f8460480e3010e0844027822d01461a5c6e7805f095e007c06092f701c2080c22d841e810f1c1c19980e50d3101ae19e83330e0e039402c852d0a96075a033c06b1052019a035c0670e0e019c19980e500b201ac34c804f84663244046833d066614b40eb88bd0e0201e41088c3f045a02cc980845701461a5c0278c1b05f901ae033833d0666039402c852d03ae22f403c806b042206cc61f822d016602d405186971b9e017c257801f01820384043860108e501ae0338333067a039402c852d117a199c0354053818a031c02992e880d704e4380806b194e02ec0458c50817700b463b845b09c213bc31a80bb236101ae23b806b0d0d0396333802d09b208a40a5814080cf00b40338005046205f205cc0b90eb9038e40b91ad048d0376379806f008500ee111803a81b700742fc40d985620b0c0eb40d380962daa065cd450cb6355a05ec0150455029603c8fce80b7001402240438086016c18b83e106f6001409486a50d4601e47e78dcb1aa61a247ee405b8086043c026807900b5013603c80248087013400080430d461a9418b91b91b96354c1f08dbf06f622144a38fdc8087013400080790086016e21e80bc809b013403c8046809b001403c91b91f9d010e3368059058e262454b91f5008610ac066805b0e0e0cf428092f305da0bcc00f80bb017e12d40f2815f2575010e0218005009a02940408fd8814b010c026800500f202940408fce814b010c0268005014a02047a440a5809a010c0408043085625140028fe5070a168435180a481030b1c294404d825a0134021802d00cb00147eb404d80860014026812d1fb101360968043000a388c35186a518de0192021c04d00b2032c02180011c463f6457580658de60ed2021c0cb009a1c1402c80370de601e408a80811f9e01e4016804300ca0ed477e4065900e231c03c8f2d00ca0b5c80e40cb809a00dc03c802d1b8200b4026805900023f5a026c079009a02f40238001087902f67be80011f1502e60168c4903c902d640b81c0813b105c1df83c5154a0b8a026c42b128a1bcc01691f50e0e2a5c29682c7067a01341198c3f238e146c1db89c90e3e19ec04e801f1d1602d406281e519ee1d7205ac0b501e20cac31a9212813b014c49a80c701c2131c0c24081922e0004575407988561c0408880790e0202740408031002e02e4530409d846202060208005005a05f42158701022100f6160805d018e36d401e407980f20254379806f003101e681f865b008200147cd406580f203ec0ef902d203e128444c40198032014634a82410129006600c8041000a12f2017cf6905a5006602080050032020434c40198062010400280d1002e03945f180190d7a1ce469485751b1d006604a842d017a00bc065804103ee173c5f18031000a034400b8695022a493c00c809d0cb603e45404019941a16bc032801900a21224603409d941a16bc09886f515ae0e542f580d303ae122413f809c81a71c042a2813e805f01040028699017a010407286f515ae0e541c5802f083a0c4423c836d028e0edc10f40cb80ca1a5402081f70352328c91991ee805f0e2c1ca802e817b025402086950f5200140688739017a28342c780950dea2b5c020837b00620014068911f10d502f604a86f515ae0dec34a87a90082001406880e50062196c35e87391a5216046ed4095812a0102018c041000a31fc01840a98082001400a892680ab07341f78b210a0d01362818c492329010602680550081022e31a86410af50136001804d008243d45d7828103ae0adc1ca85fb03d2096203ace31209241645a9905280d713b437640558bf20132020c0410099012e02582290cce11dc87c815311a5012e025922121f2472a004c1ab00c21a3c2b682c124160e441cd80eb1572284c31b83cd149a131c0eb816f001248a42e086550bc64aa2026c04d008a01ac02a8fd90dea01d43158023062e30a47f2808b0d1e198433a408b879e3f7a03ac0450016008c575404d809a3f6a035c243011501360268067805a3f5a026c04d0856019c022404d9fbe00b4026806b0e863f8437980551fb201d46fa80b880eb018402a8fd908260a0c8fe9165063601d4168823d073613147118d31052e0a9a035c7431fc201ac7ef80a91e9102e624f8846815301547ec80a90016008a054c5ab11663f92035cfdf00aa1c147ec80a91fca) (ReplayFast.packedGroup 6 0x52c016800b0026034c00f806e802302640eb4005801a00147ee8011012e19647f08c271b96001c00286a5062e354c93d837b0d110046006800500221a8c0224011800a3f7432c8fe10d4a354c0038003000a372c13a90cd08ba3f6c73e807d152a3d2471180151fca3bb428289ff0022483a00ac003000a39f4499891d0ede483c1848cb31dd500461bd8062801b000c00080271ef9000600080068013090c003c0470082001400481570006011c02080050236011c00c8047008200142048023001219940238031008200140428007001a1c145488ac90cb62922006c6f506460174020801d000a07dc1cf85210f564a9c18a8491236e29340618ab9017e2cd48954007808e0104002803708c600440238041000a00dc32d8d6d002a0024023800d00c2001a006c009008e01040028a910e09001e003800c802300440238041000a118c01b40118006011c0208005006e196c008801d00e900560048665001200542598ba0802b000c0238041003a18d431e8009002a170495f8525084e001400b87051e8e00840d2805b0f5e114454e40218012011c020800500ae1abc06a4017808207dc03091b50b2e00d48ea87ab186219440248a6d00fd00562568422801b0144020800503ee0e7c1558059001a0124267916711c647543d5865100fe1654172802e801b01040fb8061073e016402480ad22cd00260238041000a002401b8c810006008400a80470082007401186f5002e275c7a38065001a00cc012862d250a4112012c015008e01040028009006e118c0018021002a011c020801d00461bd400b89d71e8e003400280330942106a010c003002a011c01186f5002e275c020801d1e8e001400480370066023c01088fd13a900860158040802f00540068009008e0104019801d000a009400b8e391c5a38cc6418e072316019465485aa802f011c0208005001200dc0108017006100860018033001a00540238041003a001400480370046009401e8f4700420194316837f1e1100f637a80410f56462c18f8031002e100c5404025802a00340238041000a002401b8033003a0524018801708c629845a986bc804327bc23384a5208100560238019008e02ac011400d800600240238041000a34a401b4009802a00cc0048021008e01040028699000600340238041000a1bd40128f9d01a23e6c7cf89d70085009600186f500d2011c020801d000a0854012920b0ada275c1c583551e8e0a541768987022100960018d29008e0104006801d000a0132011c095008d002600480218046011a004c0150042011c0208005013e000c0238041000a046c00a8047008200cc002803d004a00240688f9b1f4a15b40cf839f012100260018021008200cc00e8005042a42ac34c846308ea067c90a8a8101220024530403d808e0104002803d01be370c7cf807103a623ea01ec047004a0104002886b0d32118c1de81d300ca01c42d5820e804b011c020801d000a3d7200ac033004a017c01e8003008e0104002811b008e008c37d8041003a001400a89d701be01361078463079e1af200ac003008e01040268023003a00147a380650ff64c5c298801521e60dec0e89130802b00540238041000a02da032c04701220102026c0470046005474d804d1b5239842df8e9e807b000c019802500ca017c0238041003a008c6b58d751ad2166c1e78a431ade125c01e4065808e008c02f8041003a00146a38d751ad219746b881d3077a1c1403885ab1add017e02380410152001404f405b800a42fa02cc061008200140fb8c310a422194328807f0daa1652023c04700b2052c3224059800a3f3a01cc39d10ce2ebc87d81d68067000c0198027011200e2029c01b007e026a027c85b00f627ea01dc64f0caa00ec19e8cac80772ebc3018313007500ce1bc814b00c900b6001802c804b009402984d90066014c012804f1fae3f8c00a86a51fc237d46838e7c80a7000c01380331efa00cc21e4025806600940018027019500960198d53009e00cc02080251ace014c02c8533045247c454b831f0686241202cc0811b25014e0298d83093e18148f88bb90d360d0c5168d3c80a735a40298055868647c2029d21500a6000c69f8d3b08fe34ca029c49f17e228b2027c003006600940278d8b1aaa35e46be8027045247c42fc8a970686002c6c490671a71013e0018fdb007f000c013801b01ea089c0a791f710b603640a88208806700cc0018005023500ce0028025081200fc01980890a66001400e80530122167468890ff09f6013c24b88d70b46083c330868f0ada0b0416f4053803a14cc002839f0ada034435e859b038e0132027c005033e02f46ba404d873e15b4018403f8002009401f804d00ba4032026c015000a2a8c0268d9b208a378483282dd20ad0136000900c808716fc382403f800a254c6a7402d89b2009a012c025004600ca012c003004a373c00d80270c55009600180251aa6359c6b58027007e373c33391f11ade002c581831f1006169c6ba4025804a35cc0018dcf1fc6006c013402580024034011c003014e006200fc003004e08a40f991f3175e0bec001802713da0b14058401d93e6044a001c079003a020c001401d8002000e00e800301ba011200ec0030e0220a400e8cc50006007405780430d310076414833d000619b46118707016a007c2298059152e))) (q (ReplayFast.packedGroup 3 0x124c0a580c920c6181436640098012002c22e867315da00e434b80291802012c0084019801e30040058159003200cc12b801b0e0630045d784b1073a051200dcc01175e052c0a2839d20c500664f3925a802f000c02a8baf002a399c74e8f0b1ad62f94555812b110a000c003800b0ff6230440f904908ba036c2478dd9019e06342408f5b02b2259c03b80cc802b2ebc00d82270126014c01f804f0245004e01d89068017002c0a5805513c1002e001814b1802002c008804b074a00b460080131ad23a6c822812f208500466008baf045247c40f7833d06260042009c0ef00de1a34019801f100e14d42c4400b9802) (q (ReplayFast.packedGroup 2 0x14003800b1802015400a8017001235b46b98d35145214dc6ba859b24e2253c46b86a709020e1468d80131a810026003801700aa300400580091d3e3a947268a290a6e3a9c2cd92710566253c46b8da90d4e00ec48383851cc1002600b8055002a3004005800f0032002401989e714361ffc24f90ef1832) (ReplayFast.packedGroup 0 0x4001843d0009000e0038003004d001e0ec8005801a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39329 : (runProg 6 (evenMask 217) (s39329,get4 s39329 0) p39329).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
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
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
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
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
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
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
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
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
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
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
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
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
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
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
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
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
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
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [63] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 53] [63] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [63] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6703 := (m.poolC false [57, 58] [63] 0 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h34 h50 h67 h73 h74 h89 h98 h116 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u25 := (R u89 Z1254 89)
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
  have u52 := (R u116 Z2628 116)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s39329 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z3324,(R (R Z7643 u34 34) u98 98),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4877,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u32 Z1629 32),Z6022,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2407 48),(R (R (R Z7043 u34 34) u74 74) u98 98),(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨Z283,Z3521,(R Z7798 u118 118),Z283⟩,⟨Z1126,Z4992,Z1126,Z1126⟩,⟨Z1934,Z6266,Z1934,Z1934⟩,⟨(R u116 (R Z2675 u114 114) 116),(R Z7220 u74 74),(R u116 (R Z2675 u114 114) 116),(R u116 (R Z2675 u114 114) 116)⟩⟩,⟨⟨(R Z481 u9 9),Z3820,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨(R u89 (R Z1302 u81 81) 89),Z5127,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨(R Z2131 u73 73),Z6586,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨(R u113 (R u89 Z2939 89) 113),Z7339,(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩⟩,⟨⟨Z680,Z4236,Z680,Z680⟩,⟨Z1481,Z5289,Z1481,Z1481⟩,⟨(R u112 Z2279 112),Z6860,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3133,Z7493,Z3133,Z3133⟩⟩⟩,⟨⟨⟨Z141,Z3378,Z7669,Z141⟩,⟨(R Z1015 u52 52),Z4928,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u96 Z1654 96),Z6076,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2457 48),Z7094,(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z300,Z3613,Z7850,Z300⟩,⟨Z1164,Z5014,Z1164,Z1164⟩,⟨Z1990,(R (R Z6362 u34 34) u98 98),Z1990,Z1990⟩,⟨Z2749,(R (R (R Z7253 u34 34) u74 74) u98 98),Z2749,Z2749⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z3856,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨Z1368,Z5173,Z1368,Z1368⟩,⟨(R (R Z2187 u74 74) u98 98),Z6727,(R (R Z2187 u74 74) u98 98),(R (R Z2187 u74 74) u98 98)⟩,⟨(R Z2996 u114 114),(R Z7372 u118 118),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z740,Z4536,Z740,Z740⟩,⟨(R u89 Z1510 89),Z5379,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨Z2315,(R Z6902 u74 74),Z2315,Z2315⟩,⟨Z3166,(R (R Z7527 u34 34) u98 98),Z3166,Z3166⟩⟩⟩,⟨⟨⟨Z180,Z3428,(R (R Z7744 u34 34) u98 98),Z180⟩,⟨Z1036,Z4944,Z1036,Z1036⟩,⟨(R Z1814 u67 67),(R Z6150 u118 118),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u112 Z2481 112),Z7156,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R Z348 u67 67),Z3665,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1190,Z5044,Z1190,Z1190⟩,⟨Z2020,Z6442,Z2020,Z2020⟩,⟨Z2818,(R Z7277 u74 74),Z2818,Z2818⟩⟩,⟨⟨(R Z613 u74 74),Z3874,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u89 Z1399 89),Z5211,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2217,(R (R Z6783 u34 34) u98 98),Z2217,Z2217⟩,⟨Z3037,Z7404,Z3037,Z3037⟩⟩,⟨⟨Z773,Z4750,Z773,Z773⟩,⟨(R u96 Z1547 96),Z5565,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2342,(R Z6941 u118 118),Z2342,Z2342⟩,⟨Z3228,Z7551,Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3455,(R (R Z7766 u34 34) u98 98),(R u65 Z237 65)⟩,⟨(R Z1094 u81 81),Z4969,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z6196 u34 34) u74 74) u98 98),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u116 (R u113 Z2602 113) 116),(R (R (R Z7192 u34 34) u74 74) u98 98),(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩⟩,⟨⟨Z383,Z3710,Z383,Z383⟩,⟨(R u32 Z1218 32),Z5069,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2061 112),(R (R Z6542 u34 34) u98 98),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2839,(R Z7315 u118 118),Z2839,Z2839⟩⟩,⟨⟨Z652,Z4072,Z652,Z652⟩,⟨(R u32 Z1430 32),Z5260,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2239,Z6822,Z2239,Z2239⟩,⟨(R Z3078 u52 52),(R (R Z7450 u34 34) u98 98),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨(R u50 Z899 50),Z4799,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨(R u32 Z1579 32),(R Z5887 u74 74),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2364 48),(R (R Z6999 u34 34) u98 98),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3264,(R (R Z7594 u34 34) u98 98),Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81),Z3328,(R (R Z7648 u34 34) u98 98),(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81)⟩,⟨(R (R Z983 u67 67) u81 81),Z4907,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R u32 Z1636 32),(R Z6035 u74 74),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2411 48),Z7059,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z287,Z3528,Z7812,Z287⟩,⟨Z1138,Z4996,Z1138,Z1138⟩,⟨Z1959,Z6290,Z1959,Z1959⟩,⟨(R u116 (R Z2680 u114 114) 116),(R (R (R Z7228 u34 34) u74 74) u98 98),(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩⟩,⟨⟨Z518,Z3824,Z518,Z518⟩,⟨Z1307,Z5140,Z1307,Z1307⟩,⟨Z2136,Z6614,Z2136,Z2136⟩,⟨Z2959,(R (R Z7354 u34 34) u98 98),Z2959,Z2959⟩⟩,⟨⟨Z705,Z4340,Z705,Z705⟩,⟨(R Z1489 u25 25),Z5298,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R u112 Z2286 112),Z6865,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3147,Z7500,Z3147,Z3147⟩⟩⟩,⟨⟨⟨Z155,Z3388,Z7684,Z155⟩,⟨(R u116 Z1019 116),Z4932,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6094,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2463 48),(R Z7113 u118 118),(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨Z320,Z3617,Z320,Z320⟩,⟨Z1174,Z5018,Z1174,Z1174⟩,⟨Z1998,Z6371,Z1998,Z1998⟩,⟨(R Z2758 u53 53),(R Z7257 u74 74),(R Z2758 u53 53),(R Z2758 u53 53)⟩⟩,⟨⟨Z565,Z3860,Z565,Z565⟩,⟨Z1378,Z5185,Z1378,Z1378⟩,⟨Z2192,Z6741,Z2192,Z2192⟩,⟨Z3006,Z7379,Z3006,Z3006⟩⟩,⟨⟨Z749,Z4640,Z749,Z749⟩,⟨Z1519,Z5430,Z1519,Z1519⟩,⟨Z2327,(R (R (R Z6907 u34 34) u74 74) u98 98),Z2327,Z2327⟩,⟨Z3181,Z7531,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3434,(R (R (R Z7749 u34 34) u98 98) u118 118),(R Z188 u67 67)⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z4948,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1825,Z6166,Z1825,Z1825⟩,⟨(R u112 Z2487 112),Z7167,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z353,Z3671,Z353,Z353⟩,⟨Z1194,Z5057,Z1194,Z1194⟩,⟨Z2024,Z6462,Z2024,Z2024⟩,⟨Z2827,(R Z7287 u74 74),Z2827,Z2827⟩⟩,⟨⟨Z618,Z3878,Z618,Z618⟩,⟨Z1403,Z5225,Z1403,Z1403⟩,⟨Z2225,Z6797,Z2225,Z2225⟩,⟨Z3046,(R (R Z7413 u34 34) u98 98),Z3046,Z3046⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4757,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1557 96),Z5631,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2346,Z6957,Z2346,Z2346⟩,⟨Z3236,Z7563,Z3236,Z3236⟩⟩⟩,⟨⟨⟨Z247,Z3467,Z7772,Z247⟩,⟨Z1099,Z4973,Z1099,Z1099⟩,⟨Z1900,(R Z6206 u74 74),Z1900,Z1900⟩,⟨(R u113 Z2612 113),(R (R (R Z7205 u34 34) u74 74) u98 98),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z392,Z3733,Z392,Z392⟩,⟨(R u96 Z1235 96),Z5077,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2070 112),(R (R (R Z6551 u34 34) u98 98) u118 118),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u116 Z2872 116),Z7319,(R u116 Z2872 116),(R u116 Z2872 116)⟩⟩,⟨⟨Z660,Z4092,Z660,Z660⟩,⟨(R u96 Z1444 96),Z5264,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2243 48),(R (R Z6840 u34 34) u98 98),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u116 Z3092 116),Z7454,(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z921,Z4816,Z921,Z921⟩,⟨(R u96 Z1599 96),(R Z5962 u74 74),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2378 112),Z7009,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7598,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3337,Z7652,(R u1 Z38 1)⟩,⟨(R (R Z988 u67 67) u81 81),Z4916,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨(R u96 Z1645 96),Z6048,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2431 112),Z7082,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z291,Z3536,Z7817,Z291⟩,⟨(R Z1145 u118 118),Z5001,(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨(R Z1974 u118 118),(R (R Z6310 u34 34) u98 98),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u113 Z2724 113),(R (R Z7233 u74 74) u118 118),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3829,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u89 Z1337 89),Z5144,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R Z2158 u34 34),(R Z6682 u118 118),(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z2978,(R (R Z7359 u34 34) u98 98),Z2978,Z2978⟩⟩,⟨⟨Z721,Z4396,Z721,Z721⟩,⟨Z1500,Z5306,Z1500,Z1500⟩,⟨Z2300,Z6878,Z2300,Z2300⟩,⟨Z3153,Z7505,Z3153,Z3153⟩⟩⟩,⟨⟨⟨Z160,Z3397,(R (R Z7734 u34 34) u98 98),Z160⟩,⟨(R u116 Z1024 116),Z4936,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6110,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2472 112),(R (R (R Z7132 u34 34) u98 98) u118 118),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3642,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1180,Z5029,Z1180,Z1180⟩,⟨Z2009,Z6404,Z2009,Z2009⟩,⟨Z2807,(R Z7263 u74 74),Z2807,Z2807⟩⟩,⟨⟨Z580,Z3864,Z580,Z580⟩,⟨Z1385,Z5195,Z1385,Z1385⟩,⟨Z2202,(R Z6762 u74 74),Z2202,Z2202⟩,⟨(R (R Z3021 u51 51) u57 57),Z7393,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z764,Z4664,Z764,Z764⟩,⟨(R u32 Z1523 32),Z5531,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2333,(R Z6913 u74 74),Z2333,Z2333⟩,⟨Z3203,Z7537,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3443,(R (R Z7753 u34 34) u98 98),(R Z192 u67 67)⟩,⟨Z1076,Z4952,Z1076,Z1076⟩,⟨Z1851,(R Z6179 u74 74),Z1851,Z1851⟩,⟨(R u113 Z2515 113),(R Z7180 u74 74),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z372,Z3680,Z372,Z372⟩,⟨Z1198,Z5061,Z1198,Z1198⟩,⟨Z2028,Z6478,Z2028,Z2028⟩,⟨Z2831,(R (R Z7297 u34 34) u98 98),Z2831,Z2831⟩⟩,⟨⟨Z634,Z3883,Z634,Z634⟩,⟨Z1411,Z5234,Z1411,Z1411⟩,⟨Z2230,Z6805,Z2230,Z2230⟩,⟨Z3050,Z7422,Z3050,Z3050⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4767,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1561 96),Z5727,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2350 48),Z6975,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3252,Z7569,Z3252,Z3252⟩⟩⟩,⟨⟨⟨Z267,Z3503,Z7781,Z267⟩,⟨Z1103,Z4978,Z1103,Z1103⟩,⟨Z1918,(R Z6226 u74 74),Z1918,Z1918⟩,⟨(R u113 Z2616 113),(R (R Z7210 u74 74) u118 118),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z405,Z3760,Z405,Z405⟩,⟨(R u96 Z1242 96),Z5097,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2076 112),(R (R Z6557 u34 34) u98 98),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u113 Z2924 113),Z7325,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z667 u73 73),Z4124,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1451 96),Z5268,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2255 48),(R (R Z6845 u34 34) u98 98),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3108,(R Z7469 u118 118),Z3108,Z3108⟩⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z4821,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨(R u96 Z1603 96),Z5978,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2389 112),Z7018,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7605,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3352,Z7663,(R u65 Z62 65)⟩,⟨Z997,Z4924,Z997,Z997⟩,⟨(R u96 Z1649 96),(R (R Z6064 u34 34) u98 98),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2435 112),(R Z7090 u118 118),(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z295,Z3566,Z7829,Z295⟩,⟨Z1149,Z5007,Z1149,Z1149⟩,⟨Z1978,Z6342,Z1978,Z1978⟩,⟨(R u50 Z2745 50),(R (R (R Z7248 u34 34) u74 74) u98 98),(R u50 Z2745 50),(R u50 Z2745 50)⟩⟩,⟨⟨Z545,Z3852,Z545,Z545⟩,⟨Z1348,Z5152,Z1348,Z1348⟩,⟨Z2165,Z6710,Z2165,Z2165⟩,⟨Z2988,Z7363,Z2988,Z2988⟩⟩,⟨⟨Z736,Z4484,Z736,Z736⟩,⟨(R u89 Z1505 89),Z5353,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2311,Z6886,Z2311,Z2311⟩,⟨Z3157,(R (R Z7522 u34 34) u98 98),Z3157,Z3157⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3420,(R (R Z7739 u34 34) u98 98),(R Z164 u3 3)⟩,⟨Z1029,Z4940,Z1029,Z1029⟩,⟨Z1797,(R (R Z6130 u34 34) u98 98),Z1797,Z1797⟩,⟨(R u112 Z2476 112),(R (R Z7136 u34 34) u98 98),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z335,Z3649,Z335,Z335⟩,⟨Z1186,Z5034,Z1186,Z1186⟩,⟨Z2015,Z6418,Z2015,Z2015⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z7269 u74 74),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z599,Z3869,Z599,Z599⟩,⟨Z1394,Z5199,Z1394,Z1394⟩,⟨Z2208,Z6772,Z2208,Z2208⟩,⟨Z3028,Z7397,Z3028,Z3028⟩⟩,⟨⟨Z768,Z4734,Z768,Z768⟩,⟨(R u32 Z1533 32),Z5543,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2338,Z6924,Z2338,Z2338⟩,⟨(R Z3210 u118 118),Z7544,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3449,(R (R (R Z7762 u34 34) u98 98) u118 118),(R u65 Z227 65)⟩,⟨(R Z1089 u81 81),Z4960,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R u116 Z1864 116),(R Z6186 u74 74),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u50 (R u49 Z2527 49) 50),(R Z7187 u74 74),(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩⟩,⟨⟨Z378,Z3703,Z378,Z378⟩,⟨(R u32 Z1206 32),Z5065,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2039 48),(R (R Z6534 u34 34) u98 98),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2835,(R (R Z7310 u34 34) u98 98),Z2835,Z2835⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4028,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1419 32),Z5252,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2235,Z6814,Z2235,Z2235⟩,⟨Z3056,(R (R Z7445 u34 34) u98 98),Z3056,Z3056⟩⟩,⟨⟨Z883,Z4775,Z883,Z883⟩,⟨(R u32 Z1575 32),Z5744,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2360 48),(R (R Z6994 u34 34) u98 98),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3259,(R (R Z7589 u34 34) u98 98),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3510,Z7793,(R Z272 u5 5)⟩,⟨Z1116,Z4983,Z1116,Z1116⟩,⟨Z1923,Z6246,Z1923,Z1923⟩,⟨(R u116 Z2671 116),(R Z7214 u74 74),(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨Z474,Z3764,Z474,Z474⟩,⟨(R u89 Z1281 89),Z5107,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z6566 u34 34) u98 98),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u113 Z2933 113),Z7331,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z676,Z4192,Z676,Z676⟩,⟨(R u96 Z1458 96),Z5277,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2269 112),Z6849,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R (R Z3126 u53 53) u57 57),Z7488,(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z941,Z4854,Z941,Z941⟩,⟨(R u96 Z1607 96),Z5998,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2403 48),Z7032,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3320,Z7617,Z3320,Z3320⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3325,(R (R Z7644 u34 34) u98 98),(R u65 Z20 65)⟩,⟨Z967,Z4878,Z967,Z967⟩,⟨(R u32 Z1632 32),Z6026,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2408 48),(R Z7052 u74 74),(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z284,Z3522,(R Z7808 u118 118),Z284⟩,⟨Z1127,Z4993,Z1127,Z1127⟩,⟨(R Z1946 u34 34),(R Z6274 u118 118),(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u116 (R Z2676 u114 114) 116),(R (R Z7222 u74 74) u118 118),(R u116 (R Z2676 u114 114) 116),(R u116 (R Z2676 u114 114) 116)⟩⟩,⟨⟨(R Z483 u9 9),Z3821,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u89 (R (R Z1304 u73 73) u81 81) 89),Z5133,(R u89 (R (R Z1304 u73 73) u81 81) 89),(R u89 (R (R Z1304 u73 73) u81 81) 89)⟩,⟨(R Z2133 u73 73),Z6594,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨Z2946,Z7341,Z2946,Z2946⟩⟩,⟨⟨Z692,Z4284,Z692,Z692⟩,⟨Z1482,Z5290,Z1482,Z1482⟩,⟨(R u112 Z2280 112),Z6861,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3140,Z7494,Z3140,Z3140⟩⟩⟩,⟨⟨⟨Z152,Z3380,Z7671,Z152⟩,⟨Z1016,Z4929,Z1016,Z1016⟩,⟨(R u96 Z1655 96),(R Z6082 u118 118),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2458 48),(R (R Z7097 u34 34) u98 98),(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z308,Z3614,Z7851,Z308⟩,⟨Z1165,Z5015,Z1165,Z1165⟩,⟨Z1993,(R (R Z6364 u34 34) u98 98),Z1993,Z1993⟩,⟨Z2750,(R (R (R Z7254 u34 34) u74 74) u98 98),Z2750,Z2750⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z3857,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨Z1369,Z5178,Z1369,Z1369⟩,⟨(R (R Z2188 u74 74) u98 98),Z6729,(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,⟨(R Z2997 u114 114),Z7374,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z741,Z4540,Z741,Z741⟩,⟨(R u89 Z1511 89),Z5380,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨Z2316,(R Z6903 u74 74),Z2316,Z2316⟩,⟨Z3167,(R (R Z7528 u34 34) u98 98),Z3167,Z3167⟩⟩⟩,⟨⟨⟨Z181,Z3430,(R (R Z7745 u34 34) u98 98),Z181⟩,⟨Z1042,Z4945,Z1042,Z1042⟩,⟨(R Z1815 u67 67),Z6154,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u112 Z2482 112),(R Z7163 u118 118),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R Z349 u67 67),Z3666,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1191,Z5046,Z1191,Z1191⟩,⟨Z2021,Z6446,Z2021,Z2021⟩,⟨Z2821,(R (R Z7283 u74 74) u118 118),Z2821,Z2821⟩⟩,⟨⟨(R Z614 u74 74),Z3875,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u89 Z1400 89),Z5213,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2218,Z6789,Z2218,Z2218⟩,⟨Z3042,Z7407,Z3042,Z3042⟩⟩,⟨⟨Z774,Z4751,Z774,Z774⟩,⟨(R u96 Z1548 96),Z5571,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2343,(R (R Z6949 u34 34) u98 98),Z2343,Z2343⟩,⟨Z3233,(R Z7557 u118 118),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3456,(R (R Z7767 u34 34) u98 98),(R u65 Z238 65)⟩,⟨Z1095,Z4970,Z1095,Z1095⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z6198 u74 74),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u116 (R u113 Z2603 113) 116),(R Z7198 u74 74),(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩⟩,⟨⟨Z385,Z3716,Z385,Z385⟩,⟨(R u32 Z1221 32),Z5070,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2064 112),(R (R Z6544 u34 34) u98 98),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2840,Z7316,Z2840,Z2840⟩⟩,⟨⟨Z653,Z4076,Z653,Z653⟩,⟨(R u32 Z1431 32),Z5261,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2240,Z6827,Z2240,Z2240⟩,⟨(R u116 Z3080 116),(R (R Z7451 u34 34) u98 98),(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨(R u50 Z902 50),Z4804,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨(R u32 Z1580 32),Z5951,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2375 112),(R (R Z7000 u34 34) u98 98),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7595 u34 34) u98 98),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3331,(R (R Z7649 u34 34) u98 98),Z35⟩,⟨(R Z984 u81 81),Z4910,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u32 Z1642 32),(R Z6036 u74 74),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2428 112),(R (R Z7072 u34 34) u98 98),(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z288,Z3530,Z7813,Z288⟩,⟨Z1142,Z4997,Z1142,Z1142⟩,⟨(R (R Z1971 u98 98) u118 118),Z6294,(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,⟨(R u113 Z2718 113),(R Z7229 u74 74),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z519,Z3825,Z519,Z519⟩,⟨(R Z1328 u25 25),Z5141,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨Z2140,Z6622,Z2140,Z2140⟩,⟨Z2962,(R (R Z7355 u34 34) u98 98),Z2962,Z2962⟩⟩,⟨⟨Z706,Z4352,Z706,Z706⟩,⟨(R u89 Z1497 89),Z5303,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u112 Z2287 112),Z6867,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3150,(R (R Z7502 u34 34) u98 98),Z3150,Z3150⟩⟩⟩,⟨⟨⟨Z157,Z3392,Z7686,Z157⟩,⟨Z1021,Z4933,Z1021,Z1021⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6098,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2466 48),(R (R Z7128 u34 34) u98 98),(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z3618,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨Z1175,Z5019,Z1175,Z1175⟩,⟨Z2002,Z6374,Z2002,Z2002⟩,⟨Z2787,(R (R Z7260 u74 74) u118 118),Z2787,Z2787⟩⟩,⟨⟨Z567,Z3861,Z567,Z567⟩,⟨Z1379,Z5186,Z1379,Z1379⟩,⟨Z2193,Z6747,Z2193,Z2193⟩,⟨Z3009,(R Z7388 u118 118),Z3009,Z3009⟩⟩,⟨⟨Z761,Z4648,Z761,Z761⟩,⟨(R u32 Z1520 32),Z5459,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2328,(R Z6908 u74 74),Z2328,Z2328⟩,⟨Z3182,Z7532,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3436,(R (R Z7750 u34 34) u98 98),(R Z189 u67 67)⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z4949,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1827,(R Z6170 u74 74),Z1827,Z1827⟩,⟨(R u113 Z2511 113),(R Z7176 u74 74),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z354,Z3672,Z354,Z354⟩,⟨Z1195,Z5058,Z1195,Z1195⟩,⟨Z2025,Z6464,Z2025,Z2025⟩,⟨Z2828,(R Z7288 u74 74),Z2828,Z2828⟩⟩,⟨⟨Z621,Z3879,Z621,Z621⟩,⟨Z1404,Z5227,Z1404,Z1404⟩,⟨Z2226,Z6798,Z2226,Z2226⟩,⟨Z3047,Z7415,Z3047,Z3047⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4758,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1558 96),Z5658,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2347,(R (R Z6961 u34 34) u98 98),Z2347,Z2347⟩,⟨Z3248,Z7565,Z3248,Z3248⟩⟩⟩,⟨⟨⟨Z261,Z3498,Z7773,Z261⟩,⟨Z1100,Z4974,Z1100,Z1100⟩,⟨Z1906,(R Z6208 u74 74),Z1906,Z1906⟩,⟨(R u113 Z2613 113),(R Z7206 u74 74),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z401,Z3756,Z401,Z401⟩,⟨(R u96 Z1236 96),Z5078,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2071 112),(R (R (R Z6552 u34 34) u98 98) u118 118),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u116 Z2873 116),(R (R Z7322 u34 34) u98 98),(R u116 Z2873 116),(R u116 Z2873 116)⟩⟩,⟨⟨Z664,Z4096,Z664,Z664⟩,⟨(R u96 Z1445 96),Z5265,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2248 48),(R (R Z6841 u34 34) u98 98),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u116 Z3093 116),(R Z7456 u118 118),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z923,Z4817,Z923,Z923⟩,⟨(R u96 Z1600 96),Z5966,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2385 112),Z7012,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7600 u118 118),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3339,(R Z7655 u118 118),(R u1 Z40 1)⟩,⟨Z989,Z4921,Z989,Z989⟩,⟨(R u96 Z1646 96),Z6050,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2432 112),Z7083,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z292,Z3539,(R Z7823 u118 118),Z292⟩,⟨(R Z1146 u118 118),Z5002,(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨(R (R Z1975 u98 98) u118 118),Z6314,(R (R Z1975 u98 98) u118 118),(R (R Z1975 u98 98) u118 118)⟩,⟨(R u113 Z2725 113),(R Z7234 u74 74),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3830,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u89 Z1338 89),Z5145,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2159,(R Z6686 u118 118),Z2159,Z2159⟩,⟨Z2979,(R (R Z7360 u34 34) u98 98),Z2979,Z2979⟩⟩,⟨⟨(R Z723 u74 74),Z4400,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1502,Z5318,Z1502,Z1502⟩,⟨Z2305,Z6879,Z2305,Z2305⟩,⟨Z3154,Z7508,Z3154,Z3154⟩⟩⟩,⟨⟨⟨Z161,Z3399,(R (R (R Z7736 u34 34) u98 98) u118 118),Z161⟩,⟨(R u116 Z1025 116),Z4937,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6114,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2473 112),(R (R Z7133 u34 34) u98 98),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z329,Z3644,Z329,Z329⟩,⟨Z1181,Z5030,Z1181,Z1181⟩,⟨Z2010,(R (R Z6410 u34 34) u98 98),Z2010,Z2010⟩,⟨(R (R Z2808 u51 51) u53 53),(R Z7264 u74 74),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨Z588,Z3866,Z588,Z588⟩,⟨(R u89 Z1388 89),Z5196,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2203,Z6767,Z2203,Z2203⟩,⟨(R (R Z3023 u51 51) u57 57),Z7394,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z765,Z4676,Z765,Z765⟩,⟨(R u32 Z1530 32),Z5537,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2334,(R Z6915 u74 74),Z2334,Z2334⟩,⟨(R Z3206 u118 118),Z7539,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3445,(R (R (R Z7759 u34 34) u98 98) u118 118),(R u65 Z221 65)⟩,⟨Z1077,Z4956,Z1077,Z1077⟩,⟨(R u116 Z1852 116),(R Z6180 u74 74),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u113 Z2516 113),(R Z7181 u74 74),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z374,Z3684,Z374,Z374⟩,⟨Z1199,Z5062,Z1199,Z1199⟩,⟨Z2029,Z6486,Z2029,Z2029⟩,⟨Z2832,Z7303,Z2832,Z2832⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z3884,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨Z1413,Z5236,Z1413,Z1413⟩,⟨Z2231,(R (R Z6808 u34 34) u98 98),Z2231,Z2231⟩,⟨Z3051,(R (R Z7424 u34 34) u98 98),Z3051,Z3051⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4769,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1572,Z5733,Z1572,Z1572⟩,⟨(R u48 Z2351 48),Z6980,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3255,Z7570,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3505,(R Z7788 u118 118),(R Z268 u5 5)⟩,⟨Z1104,Z4979,Z1104,Z1104⟩,⟨Z1919,(R Z6228 u74 74),Z1919,Z1919⟩,⟨(R u113 Z2617 113),(R Z7211 u74 74),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z470,Z3761,Z470,Z470⟩,⟨(R u96 Z1244 96),Z5103,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2083,(R (R Z6558 u34 34) u98 98),Z2083,Z2083⟩,⟨(R u113 Z2927 113),(R Z7327 u118 118),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z669 u73 73),Z4148,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1452 96),Z5269,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2259 48),(R (R Z6846 u34 34) u98 98),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3109,(R Z7481 u118 118),Z3109,Z3109⟩⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z4822,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R u96 Z1604 96),Z5982,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2390 112),Z7021,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3317,Z7608,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3357,Z7664,(R u65 Z64 65)⟩,⟨Z1010,Z4925,Z1010,Z1010⟩,⟨(R u96 Z1650 96),Z6066,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2436 112),Z7091,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z296,Z3572,Z7831,Z296⟩,⟨Z1159,Z5010,Z1159,Z1159⟩,⟨Z1987,Z6350,Z1987,Z1987⟩,⟨(R u50 Z2746 50),(R (R (R Z7249 u34 34) u74 74) u98 98),(R u50 Z2746 50),(R u50 Z2746 50)⟩⟩,⟨⟨Z548,Z3853,Z548,Z548⟩,⟨Z1351,Z5160,Z1351,Z1351⟩,⟨Z2168,(R (R Z6721 u34 34) u98 98),Z2168,Z2168⟩,⟨Z2991,Z7366,Z2991,Z2991⟩⟩,⟨⟨Z737,Z4488,Z737,Z737⟩,⟨Z1506,Z5368,Z1506,Z1506⟩,⟨Z2312,Z6887,Z2312,Z2312⟩,⟨Z3158,(R (R Z7523 u34 34) u98 98),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3424,(R (R Z7740 u34 34) u98 98),(R Z165 u3 3)⟩,⟨(R u116 Z1030 116),Z4941,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1808,Z6134,Z1808,Z1808⟩,⟨(R u112 Z2477 112),(R Z7147 u118 118),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z336,Z3651,Z336,Z336⟩,⟨Z1187,Z5035,Z1187,Z1187⟩,⟨Z2016,Z6422,Z2016,Z2016⟩,⟨Z2815,(R Z7270 u74 74),Z2815,Z2815⟩⟩,⟨⟨Z600,Z3870,Z600,Z600⟩,⟨Z1395,Z5202,Z1395,Z1395⟩,⟨Z2209,(R Z6774 u118 118),Z2209,Z2209⟩,⟨Z3031,Z7399,Z3031,Z3031⟩⟩,⟨⟨Z769,Z4740,Z769,Z769⟩,⟨(R u32 Z1534 32),Z5561,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2339,Z6928,Z2339,Z2339⟩,⟨Z3211,Z7545,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3451,(R (R Z7763 u34 34) u98 98),(R u65 Z231 65)⟩,⟨(R Z1090 u81 81),Z4966,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R Z1866 u98 98),(R Z6188 u74 74),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u50 (R u49 Z2529 49) 50),(R Z7188 u74 74),(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩⟩,⟨⟨Z379,Z3704,Z379,Z379⟩,⟨(R u32 Z1209 32),Z5066,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2048 48),(R (R Z6535 u34 34) u98 98),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2836,Z7311,Z2836,Z2836⟩⟩,⟨⟨Z646,Z4056,Z646,Z646⟩,⟨(R u32 Z1420 32),Z5253,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2236,Z6817,Z2236,Z2236⟩,⟨(R Z3073 u52 52),(R (R Z7446 u34 34) u98 98),(R Z3073 u52 52),(R Z3073 u52 52)⟩⟩,⟨⟨Z894,Z4778,Z894,Z894⟩,⟨(R u32 Z1576 32),Z5745,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2361 48),(R (R (R Z6996 u34 34) u98 98) u118 118),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3260,(R (R Z7590 u34 34) u98 98),Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z276,Z3512,Z7794,Z276⟩,⟨Z1121,Z4985,Z1121,Z1121⟩,⟨Z1924,(R (R Z6254 u34 34) u98 98),Z1924,Z1924⟩,⟨(R u116 Z2672 116),(R Z7215 u74 74),(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨Z475,Z3778,Z475,Z475⟩,⟨(R u89 Z1284 89),Z5110,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6570,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u113 (R u89 Z2934 89) 113),(R (R Z7333 u34 34) u98 98),(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩⟩,⟨⟨Z677,Z4200,Z677,Z677⟩,⟨Z1466,Z5280,Z1466,Z1466⟩,⟨(R u112 Z2273 112),Z6855,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R (R Z3127 u53 53) u57 57),Z7489,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z4860,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R u96 Z1608 96),Z6002,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2404 48),Z7033,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3321,(R Z7623 u118 118),Z3321,Z3321⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3326,(R (R Z7645 u34 34) u98 98),(R u65 Z23 65)⟩,⟨Z971,Z4904,Z971,Z971⟩,⟨(R u32 Z1633 32),Z6030,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2409 48),Z7054,(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨Z285,Z3524,(R Z7809 u118 118),Z285⟩,⟨Z1129,Z4994,Z1129,Z1129⟩,⟨(R Z1950 u34 34),Z6282,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R u116 (R Z2677 u114 114) 116),(R Z7223 u74 74),(R u116 (R Z2677 u114 114) 116),(R u116 (R Z2677 u114 114) 116)⟩⟩,⟨⟨(R Z484 u9 9),Z3822,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u89 (R (R Z1305 u73 73) u81 81) 89),Z5138,(R u89 (R (R Z1305 u73 73) u81 81) 89),(R u89 (R (R Z1305 u73 73) u81 81) 89)⟩,⟨(R Z2134 u73 73),Z6598,(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨(R u50 Z2957 50),Z7342,(R u50 Z2957 50),(R u50 Z2957 50)⟩⟩,⟨⟨Z693,Z4288,Z693,Z693⟩,⟨Z1486,Z5291,Z1486,Z1486⟩,⟨(R u112 Z2281 112),Z6862,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3145,(R Z7496 u118 118),Z3145,Z3145⟩⟩⟩,⟨⟨⟨Z153,Z3384,Z7672,Z153⟩,⟨Z1017,Z4930,Z1017,Z1017⟩,⟨(R u96 Z1658 96),Z6086,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2459 48),(R Z7102 u118 118),(R u48 Z2459 48),(R u48 Z2459 48)⟩⟩,⟨⟨Z309,Z3615,Z309,Z309⟩,⟨Z1167,Z5016,Z1167,Z1167⟩,⟨Z1996,Z6366,Z1996,Z1996⟩,⟨(R u50 Z2753 50),(R (R (R Z7255 u34 34) u74 74) u98 98),(R u50 Z2753 50),(R u50 Z2753 50)⟩⟩,⟨⟨(R Z563 u67 67),Z3858,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨Z1370,Z5183,Z1370,Z1370⟩,⟨Z2189,Z6730,Z2189,Z2189⟩,⟨Z2999,Z7375,Z2999,Z2999⟩⟩,⟨⟨Z742,Z4596,Z742,Z742⟩,⟨Z1512,Z5391,Z1512,Z1512⟩,⟨Z2318,(R Z6904 u74 74),Z2318,Z2318⟩,⟨Z3175,(R (R Z7529 u34 34) u98 98),Z3175,Z3175⟩⟩⟩,⟨⟨⟨Z184,Z3432,(R (R Z7746 u34 34) u98 98),Z184⟩,⟨Z1044,Z4946,Z1044,Z1044⟩,⟨(R Z1817 u67 67),Z6158,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u112 Z2483 112),(R Z7164 u118 118),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R Z351 u67 67),Z3668,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1192,Z5049,Z1192,Z1192⟩,⟨Z2022,(R (R Z6454 u34 34) u98 98),Z2022,Z2022⟩,⟨Z2822,(R (R Z7285 u74 74) u118 118),Z2822,Z2822⟩⟩,⟨⟨Z616,Z3876,Z616,Z616⟩,⟨(R u89 Z1401 89),Z5217,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2219,Z6793,Z2219,Z2219⟩,⟨Z3043,Z7409,Z3043,Z3043⟩⟩,⟨⟨Z775,Z4754,Z775,Z775⟩,⟨(R u96 Z1549 96),Z5572,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2344,Z6951,Z2344,Z2344⟩,⟨Z3234,(R Z7559 u118 118),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3460,(R (R Z7768 u34 34) u98 98),(R u65 Z239 65)⟩,⟨Z1096,Z4971,Z1096,Z1096⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z6202 u74 74),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u116 (R u113 Z2604 113) 116),(R Z7202 u74 74),(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩⟩,⟨⟨Z386,Z3719,Z386,Z386⟩,⟨(R u96 Z1229 96),Z5071,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2065 112),(R (R (R Z6549 u34 34) u98 98) u118 118),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2865 u52 52),Z7317,(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z654,Z4084,Z654,Z654⟩,⟨(R u32 Z1432 32),Z5262,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2241,Z6828,Z2241,Z2241⟩,⟨(R u116 Z3086 116),(R (R Z7452 u34 34) u98 98),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨(R u50 Z903 50),Z4805,(R u50 Z903 50),(R u50 Z903 50)⟩,⟨(R u32 Z1581 32),Z5954,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2376 112),Z7001,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7596 u34 34) u98 98),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3333,(R (R Z7650 u34 34) u98 98),(R u1 Z36 1)⟩,⟨(R (R Z985 u67 67) u81 81),Z4911,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨(R u96 Z1643 96),Z6042,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2429 112),Z7078,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z289,Z3531,Z7815,Z289⟩,⟨(R Z1143 u118 118),Z4999,(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨(R Z1972 u98 98),Z6298,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u113 Z2719 113),(R Z7230 u74 74),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z522,Z3826,Z522,Z522⟩,⟨Z1333,Z5142,Z1333,Z1333⟩,⟨Z2143,Z6646,Z2143,Z2143⟩,⟨Z2965,(R (R (R Z7357 u34 34) u98 98) u118 118),Z2965,Z2965⟩⟩,⟨⟨Z707,Z4376,Z707,Z707⟩,⟨(R u89 Z1498 89),Z5304,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2292,(R Z6874 u118 118),Z2292,Z2292⟩,⟨Z3151,Z7503,Z3151,Z3151⟩⟩⟩,⟨⟨⟨Z158,Z3394,Z7687,Z158⟩,⟨(R u116 Z1022 116),Z4934,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1765,(R Z6102 u74 74),Z1765,Z1765⟩,⟨(R u48 Z2467 48),(R (R Z7129 u34 34) u98 98),(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z3619,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨Z1177,Z5020,Z1177,Z1177⟩,⟨Z2004,Z6386,Z2004,Z2004⟩,⟨Z2795,(R Z7261 u74 74),Z2795,Z2795⟩⟩,⟨⟨Z573,Z3862,Z573,Z573⟩,⟨Z1380,Z5193,Z1380,Z1380⟩,⟨Z2198,(R (R (R Z6754 u34 34) u74 74) u98 98),Z2198,Z2198⟩,⟨Z3018,(R Z7390 u118 118),Z3018,Z3018⟩⟩,⟨⟨Z762,Z4652,Z762,Z762⟩,⟨(R u32 Z1521 32),Z5501,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2330,(R Z6909 u74 74),Z2330,Z2330⟩,⟨Z3184,(R Z7534 u118 118),Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3437,(R (R Z7751 u34 34) u98 98),(R Z190 u67 67)⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z4950,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R (R Z1844 u34 34) u52 52),(R Z6174 u74 74),(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨(R u113 Z2512 113),(R (R (R Z7178 u34 34) u74 74) u98 98),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z359,Z3675,Z359,Z359⟩,⟨Z1196,Z5059,Z1196,Z1196⟩,⟨Z2026,Z6466,Z2026,Z2026⟩,⟨Z2829,(R Z7289 u74 74),Z2829,Z2829⟩⟩,⟨⟨Z622,Z3880,Z622,Z622⟩,⟨Z1405,Z5230,Z1405,Z1405⟩,⟨Z2228,Z6799,Z2228,Z2228⟩,⟨Z3048,Z7416,Z3048,Z3048⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4760,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1559 96),Z5712,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2348,(R (R Z6972 u34 34) u98 98),Z2348,Z2348⟩,⟨Z3250,Z7566,Z3250,Z3250⟩⟩⟩,⟨⟨⟨Z262,Z3500,Z7774,Z262⟩,⟨Z1101,Z4976,Z1101,Z1101⟩,⟨Z1912,(R (R Z6216 u74 74) u118 118),Z1912,Z1912⟩,⟨(R u113 Z2614 113),(R Z7207 u74 74),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z403,Z3758,Z403,Z403⟩,⟨(R u96 Z1238 96),Z5083,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2073 112),(R (R Z6554 u34 34) u98 98),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2890 u118 118),Z7323,(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨(R Z665 u73 73),Z4100,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1446 96),Z5266,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2249 48),(R (R (R Z6843 u34 34) u98 98) u118 118),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3101,Z7457,Z3101,Z3101⟩⟩,⟨⟨Z926,Z4818,Z926,Z926⟩,⟨(R u96 Z1601 96),Z5970,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2386 112),Z7014,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7601,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3341,Z7657,(R u1 Z41 1)⟩,⟨Z992,Z4922,Z992,Z992⟩,⟨(R u96 Z1647 96),Z6054,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2433 112),(R (R Z7085 u34 34) u98 98),(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z293,Z3543,(R Z7825 u118 118),Z293⟩,⟨(R Z1147 u118 118),Z5004,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R (R Z1976 u98 98) u118 118),Z6322,(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,⟨(R u113 Z2726 113),(R Z7236 u74 74),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3831,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u89 Z1340 89),Z5146,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R Z2161 u34 34),Z6698,(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨Z2984,(R (R Z7361 u34 34) u98 98),Z2984,Z2984⟩⟩,⟨⟨Z724,Z4404,Z724,Z724⟩,⟨(R u89 Z1503 89),Z5332,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨Z2308,Z6881,Z2308,Z2308⟩,⟨Z3155,Z7510,Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3412,(R (R Z7737 u34 34) u98 98),(R Z162 u3 3)⟩,⟨Z1027,Z4938,Z1027,Z1027⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6118,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2474 112),(R (R Z7134 u34 34) u98 98),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z330,Z3645,Z330,Z330⟩,⟨Z1184,Z5031,Z1184,Z1184⟩,⟨Z2013,(R (R Z6412 u34 34) u98 98),Z2013,Z2013⟩,⟨(R (R Z2809 u51 51) u53 53),(R (R Z7267 u74 74) u118 118),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z590,Z3867,Z590,Z590⟩,⟨(R u89 Z1389 89),Z5197,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2204,(R (R Z6769 u34 34) u98 98),Z2204,Z2204⟩,⟨(R (R Z3025 u51 51) u57 57),Z7395,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z766,Z4700,Z766,Z766⟩,⟨(R u32 Z1531 32),Z5540,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2336,(R Z6916 u74 74),Z2336,Z2336⟩,⟨Z3207,(R Z7541 u118 118),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3446,(R (R (R Z7760 u34 34) u98 98) u118 118),(R u65 Z225 65)⟩,⟨Z1082,Z4957,Z1082,Z1082⟩,⟨(R u116 Z1854 116),(R Z6182 u74 74),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u113 Z2518 113),(R Z7184 u74 74),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z375,Z3699,Z375,Z375⟩,⟨Z1200,Z5063,Z1200,Z1200⟩,⟨(R u48 Z2032 48),Z6490,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2833,Z7307,Z2833,Z2833⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z3885,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1414 32),Z5242,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2233,Z6811,Z2233,Z2233⟩,⟨Z3052,Z7432,Z3052,Z3052⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4773,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1573 32),Z5738,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2352 48),(R (R Z6992 u34 34) u98 98),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3256,Z7577,Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3506,(R Z7790 u118 118),(R Z269 u5 5)⟩,⟨Z1105,Z4981,Z1105,Z1105⟩,⟨Z1920,(R Z6230 u74 74),Z1920,Z1920⟩,⟨(R u116 Z2660 116),(R Z7212 u74 74),(R u116 Z2660 116),(R u116 Z2660 116)⟩⟩,⟨⟨Z471,Z3762,Z471,Z471⟩,⟨(R u96 Z1245 96),Z5104,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2084,(R (R Z6559 u34 34) u98 98),Z2084,Z2084⟩,⟨(R u113 (R u89 Z2928 89) 113),Z7328,(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩⟩,⟨⟨(R Z670 u73 73),Z4164,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1456 96),Z5271,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2260 48),(R (R Z6847 u34 34) u98 98),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3115,(R Z7482 u118 118),Z3115,Z3115⟩⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z4825,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨(R u96 Z1605 96),(R (R Z5990 u34 34) u98 98),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2401,(R Z7027 u118 118),Z2401,Z2401⟩,⟨Z3318,Z7611,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3372,Z7665,(R u65 Z67 65)⟩,⟨(R Z1012 u52 52),Z4926,(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨(R u96 Z1652 96),Z6070,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2437 112),Z7092,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z297,Z3589,(R Z7843 u118 118),Z297⟩,⟨Z1160,Z5012,Z1160,Z1160⟩,⟨Z1988,Z6354,Z1988,Z1988⟩,⟨(R u50 Z2747 50),(R (R (R Z7250 u34 34) u74 74) u98 98),(R u50 Z2747 50),(R u50 Z2747 50)⟩⟩,⟨⟨Z557,Z3854,Z557,Z557⟩,⟨(R Z1359 u74 74),Z5166,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R (R Z2184 u74 74) u98 98),Z6723,(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,⟨(R Z2993 u114 114),Z7367,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z738,Z4492,Z738,Z738⟩,⟨Z1508,Z5375,Z1508,Z1508⟩,⟨Z2313,(R (R Z6891 u34 34) u98 98),Z2313,Z2313⟩,⟨Z3163,(R (R Z7524 u34 34) u98 98),Z3163,Z3163⟩⟩⟩,⟨⟨⟨Z178,Z3425,(R (R Z7741 u34 34) u98 98),Z178⟩,⟨(R u116 Z1031 116),Z4942,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1812,Z6138,Z1812,Z1812⟩,⟨(R u112 Z2478 112),(R Z7153 u118 118),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z346,Z3652,Z346,Z346⟩,⟨Z1188,Z5036,Z1188,Z1188⟩,⟨Z2018,(R Z6430 u118 118),Z2018,Z2018⟩,⟨Z2816,(R Z7271 u74 74),Z2816,Z2816⟩⟩,⟨⟨Z611,Z3871,Z611,Z611⟩,⟨(R u89 Z1397 89),Z5203,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2210,Z6777,Z2210,Z2210⟩,⟨Z3032,(R (R Z7401 u34 34) u98 98),Z3032,Z3032⟩⟩,⟨⟨Z771,Z4745,Z771,Z771⟩,⟨(R u32 Z1535 32),Z5563,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2340,Z6930,Z2340,Z2340⟩,⟨Z3222,Z7548,Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3452,(R (R Z7764 u34 34) u98 98),(R u65 Z232 65)⟩,⟨(R Z1091 u81 81),Z4967,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1871,(R (R (R Z6193 u34 34) u74 74) u98 98),Z1871,Z1871⟩,⟨(R u50 (R u49 Z2531 49) 50),(R Z7189 u74 74),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩⟩,⟨⟨Z380,Z3706,Z380,Z380⟩,⟨(R u32 Z1212 32),Z5067,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2050 48),(R (R Z6536 u34 34) u98 98),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2837,Z7312,Z2837,Z2837⟩⟩,⟨⟨Z647,Z4060,Z647,Z647⟩,⟨(R u32 Z1425 32),Z5258,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2237,(R (R Z6819 u34 34) u98 98),Z2237,Z2237⟩,⟨Z3075,(R (R (R Z7448 u34 34) u98 98) u118 118),Z3075,Z3075⟩⟩,⟨⟨Z895,Z4779,Z895,Z895⟩,⟨(R u32 Z1577 32),Z5746,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2362 48),(R (R Z6997 u34 34) u98 98),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3261,(R (R (R Z7592 u34 34) u98 98) u118 118),Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z281,Z3514,Z7795,Z281⟩,⟨Z1122,Z4986,Z1122,Z1122⟩,⟨Z1927,Z6258,Z1927,Z1927⟩,⟨(R u116 Z2673 116),(R (R (R Z7217 u34 34) u74 74) u98 98),(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨Z477,Z3783,Z477,Z477⟩,⟨(R u89 Z1293 89),Z5116,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨Z2110,Z6574,Z2110,Z2110⟩,⟨(R u113 Z2936 113),Z7335,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z678,Z4212,Z678,Z678⟩,⟨Z1475,Z5286,Z1475,Z1475⟩,⟨(R u112 Z2274 112),Z6856,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R Z7491 u34 34) u98 98),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4862,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1624,(R Z6010 u118 118),Z1624,Z1624⟩,⟨(R u48 Z2405 48),Z7036,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3322,Z7628,Z3322,Z3322⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z3327,(R (R (R Z7647 u34 34) u98 98) u118 118),(R u65 Z30 65)⟩,⟨Z980,Z4905,Z980,Z980⟩,⟨(R u32 Z1635 32),(R Z6034 u74 74),(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u48 Z2410 48),(R (R Z7058 u34 34) u98 98),(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨Z286,Z3525,(R Z7810 u118 118),Z286⟩,⟨Z1133,Z4995,Z1133,Z1133⟩,⟨Z1954,Z6286,Z1954,Z1954⟩,⟨(R u116 (R Z2678 u114 114) 116),(R Z7226 u74 74),(R u116 (R Z2678 u114 114) 116),(R u116 (R Z2678 u114 114) 116)⟩⟩,⟨⟨Z512,Z3823,Z512,Z512⟩,⟨(R u89 (R (R Z1306 u73 73) u81 81) 89),Z5139,(R u89 (R (R Z1306 u73 73) u81 81) 89),(R u89 (R (R Z1306 u73 73) u81 81) 89)⟩,⟨(R Z2135 u73 73),Z6602,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z2958,(R (R Z7353 u34 34) u98 98),Z2958,Z2958⟩⟩,⟨⟨Z697,Z4296,Z697,Z697⟩,⟨(R Z1488 u25 25),Z5293,(R Z1488 u25 25),(R Z1488 u25 25)⟩,⟨(R u112 Z2285 112),(R Z6864 u118 118),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3146,Z7499,Z3146,Z3146⟩⟩⟩,⟨⟨⟨Z154,Z3385,Z7683,Z154⟩,⟨Z1018,Z4931,Z1018,Z1018⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6090,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2461 48),(R (R Z7108 u34 34) u98 98),(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z310,Z3616,Z310,Z310⟩,⟨Z1173,Z5017,Z1173,Z1173⟩,⟨Z1997,Z6370,Z1997,Z1997⟩,⟨Z2754,(R (R (R Z7256 u34 34) u74 74) u98 98),Z2754,Z2754⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z3859,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨Z1377,Z5184,Z1377,Z1377⟩,⟨Z2191,(R (R Z6738 u34 34) u98 98),Z2191,Z2191⟩,⟨Z3005,Z7376,Z3005,Z3005⟩⟩,⟨⟨Z747,Z4628,Z747,Z747⟩,⟨Z1516,Z5422,Z1516,Z1516⟩,⟨Z2326,(R Z6905 u74 74),Z2326,Z2326⟩,⟨Z3176,(R (R Z7530 u34 34) u98 98),Z3176,Z3176⟩⟩⟩,⟨⟨⟨Z187,Z3433,(R (R Z7747 u34 34) u98 98),Z187⟩,⟨(R (R Z1063 u5 5) u17 17),Z4947,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1818,Z6162,Z1818,Z1818⟩,⟨(R u112 Z2485 112),(R Z7165 u118 118),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R Z352 u67 67),Z3670,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1193,Z5055,Z1193,Z1193⟩,⟨Z2023,Z6458,Z2023,Z2023⟩,⟨Z2823,(R (R Z7286 u74 74) u118 118),Z2823,Z2823⟩⟩,⟨⟨(R Z617 u74 74),Z3877,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u89 Z1402 89),Z5224,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨Z2224,(R (R Z6796 u34 34) u98 98),Z2224,Z2224⟩,⟨Z3044,Z7410,Z3044,Z3044⟩⟩,⟨⟨Z777,Z4755,Z777,Z777⟩,⟨(R u96 Z1556 96),Z5603,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2345,Z6952,Z2345,Z2345⟩,⟨Z3235,(R Z7560 u118 118),Z3235,Z3235⟩⟩⟩,⟨⟨⟨Z244,Z3465,Z7769,Z244⟩,⟨Z1098,Z4972,Z1098,Z1098⟩,⟨Z1899,(R Z6204 u74 74),Z1899,Z1899⟩,⟨(R u116 (R u113 Z2605 113) 116),(R Z7203 u74 74),(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩⟩,⟨⟨Z391,Z3724,Z391,Z391⟩,⟨(R u96 Z1232 96),Z5072,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2067 112),(R (R (R Z6550 u34 34) u98 98) u118 118),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2866 u52 52),Z7318,(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z658,Z4088,Z658,Z658⟩,⟨(R u96 Z1440 96),Z5263,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2242,(R (R Z6839 u34 34) u98 98),Z2242,Z2242⟩,⟨(R u116 Z3087 116),Z7453,(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨Z920,Z4808,Z920,Z920⟩,⟨(R u32 Z1582 32),Z5958,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2377 112),(R Z7004 u118 118),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7597,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3335,(R (R Z7651 u34 34) u98 98),(R u1 Z37 1)⟩,⟨(R (R Z986 u67 67) u81 81),Z4913,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨(R u96 Z1644 96),Z6046,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2430 112),Z7079,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z290,Z3533,Z7816,Z290⟩,⟨(R Z1144 u118 118),Z5000,(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨(R (R Z1973 u98 98) u118 118),Z6302,(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨(R u113 Z2720 113),(R Z7231 u74 74),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z531,Z3827,Z531,Z531⟩,⟨(R u89 Z1335 89),Z5143,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2146,(R Z6678 u118 118),Z2146,Z2146⟩,⟨(R u50 Z2966 50),(R (R Z7358 u34 34) u98 98),(R u50 Z2966 50),(R u50 Z2966 50)⟩⟩,⟨⟨(R Z720 u74 74),Z4392,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u89 Z1499 89),Z5305,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2295,(R Z6876 u118 118),Z2295,Z2295⟩,⟨Z3152,Z7504,Z3152,Z3152⟩⟩⟩,⟨⟨⟨Z159,Z3395,(R (R Z7733 u34 34) u98 98),Z159⟩,⟨Z1023,Z4935,Z1023,Z1023⟩,⟨Z1770,Z6106,Z1770,Z1770⟩,⟨(R u48 Z2471 48),(R (R Z7130 u34 34) u98 98),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3620,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1178,Z5021,Z1178,Z1178⟩,⟨Z2007,Z6402,Z2007,Z2007⟩,⟨Z2796,(R Z7262 u74 74),Z2796,Z2796⟩⟩,⟨⟨Z579,Z3863,Z579,Z579⟩,⟨(R Z1383 u25 25),Z5194,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨Z2201,(R Z6760 u74 74),Z2201,Z2201⟩,⟨(R (R Z3020 u51 51) u57 57),Z7392,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z763,Z4656,Z763,Z763⟩,⟨(R u32 Z1522 32),Z5524,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2332,(R Z6910 u74 74),Z2332,Z2332⟩,⟨Z3191,Z7535,Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3439,(R (R Z7752 u34 34) u98 98),(R Z191 u67 67)⟩,⟨Z1070,Z4951,Z1070,Z1070⟩,⟨(R u116 Z1850 116),(R Z6178 u74 74),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u113 Z2513 113),(R Z7179 u74 74),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z360,Z3677,Z360,Z360⟩,⟨Z1197,Z5060,Z1197,Z1197⟩,⟨Z2027,(R Z6474 u118 118),Z2027,Z2027⟩,⟨Z2830,(R Z7292 u74 74),Z2830,Z2830⟩⟩,⟨⟨Z628,Z3881,Z628,Z628⟩,⟨Z1406,Z5231,Z1406,Z1406⟩,⟨Z2229,Z6804,Z2229,Z2229⟩,⟨Z3049,(R Z7418 u118 118),Z3049,Z3049⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4763,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1560 96),Z5720,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2349 48),Z6973,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3251,(R (R Z7568 u34 34) u98 98),Z3251,Z3251⟩⟩⟩,⟨⟨⟨Z263,Z3501,Z7775,Z263⟩,⟨Z1102,Z4977,Z1102,Z1102⟩,⟨Z1917,(R Z6218 u74 74),Z1917,Z1917⟩,⟨(R u113 Z2615 113),(R Z7208 u74 74),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z404,Z3759,Z404,Z404⟩,⟨(R u96 Z1241 96),Z5091,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2074 112),(R (R Z6556 u34 34) u98 98),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u113 Z2921 113),Z7324,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z666 u73 73),Z4104,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1450 96),Z5267,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2254 48),(R (R Z6844 u34 34) u98 98),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3105,Z7460,Z3105,Z3105⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z4820,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u96 Z1602 96),Z5974,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2387 112),Z7015,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7603,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3351,Z7660,(R u1 Z43 1)⟩,⟨Z995,Z4923,Z995,Z995⟩,⟨(R u96 Z1648 96),(R (R Z6062 u34 34) u98 98),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2434 112),Z7087,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z294,Z3564,Z7827,Z294⟩,⟨Z1148,Z5006,Z1148,Z1148⟩,⟨Z1977,Z6338,Z1977,Z1977⟩,⟨(R Z2731 u118 118),(R Z7237 u74 74),(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3832,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u89 Z1342 89),Z5147,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R Z2162 u34 34),Z6703,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z2985,Z7362,Z2985,Z2985⟩⟩,⟨⟨Z735,Z4452,Z735,Z735⟩,⟨(R u89 Z1504 89),Z5342,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2310,Z6883,Z2310,Z2310⟩,⟨Z3156,Z7511,Z3156,Z3156⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3417,(R (R Z7738 u34 34) u98 98),(R Z163 u3 3)⟩,⟨(R u116 Z1028 116),Z4939,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1796,Z6122,Z1796,Z1796⟩,⟨(R u112 Z2475 112),(R (R Z7135 u34 34) u98 98),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z334,Z3647,Z334,Z334⟩,⟨Z1185,Z5033,Z1185,Z1185⟩,⟨Z2014,Z6414,Z2014,Z2014⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7268 u74 74),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z591,Z3868,Z591,Z591⟩,⟨(R u89 Z1390 89),Z5198,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2205,Z6771,Z2205,Z2205⟩,⟨Z3026,Z7396,Z3026,Z3026⟩⟩,⟨⟨Z767,Z4733,Z767,Z767⟩,⟨(R u32 Z1532 32),Z5541,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2337,(R (R Z6922 u34 34) u98 98),Z2337,Z2337⟩,⟨(R Z3208 u118 118),Z7542,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3447,(R (R (R Z7761 u34 34) u98 98) u118 118),(R u65 Z226 65)⟩,⟨Z1083,Z4958,Z1083,Z1083⟩,⟨(R u116 Z1863 116),(R Z6184 u74 74),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u114 114),(R Z7186 u74 74),(R (R u113 (R Z2521 u81 81) 113) u114 114),(R (R u113 (R Z2521 u81 81) 113) u114 114)⟩⟩,⟨⟨Z377,Z3701,Z377,Z377⟩,⟨(R u32 Z1203 32),Z5064,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2035 48),(R (R Z6533 u34 34) u98 98),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2834,Z7308,Z2834,Z2834⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z3886,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1418 32),Z5247,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2234,(R Z6813 u118 118),Z2234,Z2234⟩,⟨Z3055,(R (R Z7444 u34 34) u98 98),Z3055,Z3055⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4774,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1574 32),Z5743,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2359 48),(R (R Z6993 u34 34) u98 98),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3258,(R (R Z7588 u34 34) u98 98),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3508,Z7792,(R Z270 u5 5)⟩,⟨Z1114,Z4982,Z1114,Z1114⟩,⟨Z1922,Z6238,Z1922,Z1922⟩,⟨(R u116 Z2664 116),(R Z7213 u74 74),(R u116 Z2664 116),(R u116 Z2664 116)⟩⟩,⟨⟨Z472,Z3763,Z472,Z472⟩,⟨(R u96 Z1247 96),Z5106,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z6560 u34 34) u98 98),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u113 Z2930 113),Z7330,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z671,Z4172,Z671,Z671⟩,⟨(R u96 Z1457 96),Z5272,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2261 48),Z6848,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3121,Z7484,Z3121,Z3121⟩⟩,⟨⟨Z936,Z4843,Z936,Z936⟩,⟨(R u96 Z1606 96),Z5994,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2402 48),Z7031,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3319,Z7616,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u74 74) u98 98),Z3375,Z7666,(R (R Z87 u74 74) u98 98)⟩,⟨(R Z1014 u52 52),Z4927,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u96 Z1653 96),Z6074,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2456 48),Z7093,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z299,Z3594,(R Z7844 u118 118),Z299⟩,⟨Z1161,Z5013,Z1161,Z1161⟩,⟨Z1989,Z6356,Z1989,Z1989⟩,⟨Z2748,(R (R (R (R Z7252 u34 34) u74 74) u98 98) u118 118),Z2748,Z2748⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z3855,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨Z1360,Z5167,Z1360,Z1360⟩,⟨(R (R Z2186 u74 74) u98 98),Z6724,(R (R Z2186 u74 74) u98 98),(R (R Z2186 u74 74) u98 98)⟩,⟨(R Z2994 u114 114),Z7369,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z739,Z4520,Z739,Z739⟩,⟨(R u89 Z1509 89),Z5376,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨Z2314,(R Z6896 u118 118),Z2314,Z2314⟩,⟨Z3164,(R (R (R Z7526 u34 34) u98 98) u118 118),Z3164,Z3164⟩⟩⟩,⟨⟨⟨Z179,Z3427,(R (R (R Z7743 u34 34) u98 98) u118 118),Z179⟩,⟨(R u116 Z1034 116),Z4943,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R Z1813 u67 67),Z6142,(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨(R u112 Z2480 112),Z7154,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨(R Z347 u67 67),Z3663,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1189,Z5042,Z1189,Z1189⟩,⟨Z2019,Z6434,Z2019,Z2019⟩,⟨Z2817,(R Z7274 u74 74),Z2817,Z2817⟩⟩,⟨⟨(R Z612 u74 74),Z3872,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u89 Z1398 89),Z5208,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨Z2212,Z6778,Z2212,Z2212⟩,⟨Z3035,Z7403,Z3035,Z3035⟩⟩,⟨⟨Z772,Z4746,Z772,Z772⟩,⟨(R u96 Z1546 96),Z5564,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2341,(R (R Z6936 u34 34) u98 98),Z2341,Z2341⟩,⟨Z3224,Z7550,Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3454,(R (R Z7765 u34 34) u98 98),(R u65 Z233 65)⟩,⟨(R Z1093 u81 81),Z4968,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1873,(R (R (R Z6194 u34 34) u74 74) u98 98),Z1873,Z1873⟩,⟨(R (R u50 (R Z2548 u34 34) 50) u52 52),(R Z7190 u74 74),(R (R u50 (R Z2548 u34 34) 50) u52 52),(R (R u50 (R Z2548 u34 34) 50) u52 52)⟩⟩,⟨⟨Z382,Z3708,Z382,Z382⟩,⟨(R u32 Z1215 32),Z5068,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2058 112),(R (R Z6538 u34 34) u98 98),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2838,Z7313,Z2838,Z2838⟩⟩,⟨⟨Z648,Z4068,Z648,Z648⟩,⟨(R u32 Z1426 32),Z5259,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2238,Z6821,Z2238,Z2238⟩,⟨(R Z3077 u52 52),(R (R Z7449 u34 34) u98 98),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨(R u50 Z896 50),Z4793,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨(R u32 Z1578 32),Z5883,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2363 48),(R (R Z6998 u34 34) u98 98),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3262,(R (R Z7593 u34 34) u98 98),Z3262,Z3262⟩⟩⟩,⟨⟨⟨Z282,Z3519,Z7796,Z282⟩,⟨Z1124,Z4991,Z1124,Z1124⟩,⟨Z1932,Z6262,Z1932,Z1932⟩,⟨(R u116 Z2674 116),(R Z7219 u74 74),(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R Z480 u9 9),Z3810,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5122,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨Z2130,(R Z6582 u118 118),Z2130,Z2130⟩,⟨(R u113 (R u89 Z2937 89) 113),Z7336,(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩⟩,⟨⟨Z679,Z4232,Z679,Z679⟩,⟨Z1476,Z5287,Z1476,Z1476⟩,⟨(R u112 Z2275 112),(R Z6858 u118 118),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R (R Z3131 u53 53) u57 57),Z7492,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4868,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u32 Z1628 32),Z6014,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2406 48),(R Z7039 u74 74),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3323,Z7629,Z3323,Z3323⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39329 ok39329)
